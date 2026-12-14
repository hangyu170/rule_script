#!/usr/bin/env python3
"""
Auto-sync & merge proxy rules for a forked blackmatrix7/ios_rule_script repository.

Features:
- Discovers upstream URLs, subrules, and excluded rules directly from existing
  rule/<Platform>/<RuleName>/README.md files (plus optional local source/rule/ files).
- Supports scripts/sync_config.json for platform selection, rule whitelist/blacklist,
  extra upstream URLs, and disabled URLs.
- Downloads all unique upstream URLs concurrently with caching & retries.
- Parses Clash YAML, Surge/Loon/Shadowrocket/ACL4SSR .list/.conf, Quantumult X,
  AdGuard/AdBlock, hosts, plain domain/IP lists, and m3u playlists.
- Optimizes rules: deduplication, DOMAIN/DOMAIN-SUFFIX merging, DOMAIN-KEYWORD
  consolidation, and IP-CIDR / IP-CIDR6 collapsing.
- Regenerates exact existing file variants across Clash, Surge, QuantumultX,
  Loon, Shadowrocket, and AdGuard.
- Diff-aware writing: skips updating files whose rules did not actually change
  (ignoring the # UPDATED header), keeping git commits clean.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import datetime
import ipaddress
import json
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Set, Tuple

# Supported rule platforms in blackmatrix7/ios_rule_script
ALL_PLATFORMS = ["Clash", "Surge", "QuantumultX", "Loon", "Shadowrocket", "AdGuard"]

PLATFORM_ALIASES = {
    "clash": "Clash",
    "mihomo": "Clash",
    "openclash": "Clash",
    "surge": "Surge",
    "quantumultx": "QuantumultX",
    "quantumult-x": "QuantumultX",
    "qx": "QuantumultX",
    "quanx": "QuantumultX",
    "loon": "Loon",
    "shadowrocket": "Shadowrocket",
    "sr": "Shadowrocket",
    "adguard": "AdGuard",
    "adg": "AdGuard",
}

# Canonical rule types we track
RULE_TYPE_ORDER = [
    "DOMAIN",
    "DOMAIN-SUFFIX",
    "DOMAIN-KEYWORD",
    "DOMAIN-WILDCARD",
    "IP-CIDR",
    "IP-CIDR6",
    "IP-ASN",
    "PROCESS-NAME",
    "USER-AGENT",
    "URL-REGEX",
]

# Type aliases normalized to canonical Clash/Surge names
TYPE_ALIASES = {
    "DOMAIN": "DOMAIN",
    "HOST": "DOMAIN",
    "DOMAIN-SUFFIX": "DOMAIN-SUFFIX",
    "HOST-SUFFIX": "DOMAIN-SUFFIX",
    "DOMAIN-KEYWORD": "DOMAIN-KEYWORD",
    "HOST-KEYWORD": "DOMAIN-KEYWORD",
    "DOMAIN-WILDCARD": "DOMAIN-WILDCARD",
    "HOST-WILDCARD": "DOMAIN-WILDCARD",
    "IP-CIDR": "IP-CIDR",
    "IP-CIDR6": "IP-CIDR6",
    "IP6-CIDR": "IP-CIDR6",
    "IP-ASN": "IP-ASN",
    "PROCESS-NAME": "PROCESS-NAME",
    "USER-AGENT": "USER-AGENT",
    "URL-REGEX": "URL-REGEX",
}

DOMAIN_RE = re.compile(
    r"^(?:[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?\.)+[a-z0-9][a-z0-9-]{0,61}[a-z0-9]$"
)
ADGUARD_DOMAIN_RE = re.compile(r"^\|\|([a-zA-Z0-9._-]+)\^(?:\$[^\s]*)?$")
URL_RE = re.compile(r"https?://[^\s\)\]>\"']+")
HOST_LINE_RE = re.compile(r"^(?:0\.0\.0\.0|127\.0\.0\.1|::1?)\s+([a-zA-Z0-9._-]+)")
M3U_URL_RE = re.compile(r"^https?://([^/:?#]+)")

USER_AGENT = (
    "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36"
)


@dataclass
class RuleMeta:
    name: str
    sources: List[str] = field(default_factory=list)
    subrules: List[str] = field(default_factory=list)
    excludes: List[str] = field(default_factory=list)
    merge_keyword: bool = False
    strip_ip: bool = False


@dataclass
class RuleSet:
    domains: Set[str] = field(default_factory=set)
    suffixes: Set[str] = field(default_factory=set)
    keywords: Set[str] = field(default_factory=set)
    wildcards: Set[str] = field(default_factory=set)
    ipv4: Set[ipaddress.IPv4Network] = field(default_factory=set)
    ipv6: Set[ipaddress.IPv6Network] = field(default_factory=set)
    asns: Set[str] = field(default_factory=set)
    processes: Set[str] = field(default_factory=set)
    user_agents: Set[str] = field(default_factory=set)
    url_regexes: Set[str] = field(default_factory=set)

    def copy(self) -> "RuleSet":
        return RuleSet(
            domains=set(self.domains),
            suffixes=set(self.suffixes),
            keywords=set(self.keywords),
            wildcards=set(self.wildcards),
            ipv4=set(self.ipv4),
            ipv6=set(self.ipv6),
            asns=set(self.asns),
            processes=set(self.processes),
            user_agents=set(self.user_agents),
            url_regexes=set(self.url_regexes),
        )

    def update(self, other: "RuleSet") -> None:
        self.domains |= other.domains
        self.suffixes |= other.suffixes
        self.keywords |= other.keywords
        self.wildcards |= other.wildcards
        self.ipv4 |= other.ipv4
        self.ipv6 |= other.ipv6
        self.asns |= other.asns
        self.processes |= other.processes
        self.user_agents |= other.user_agents
        self.url_regexes |= other.url_regexes

    def subtract(self, other: "RuleSet") -> None:
        self.domains -= other.domains
        self.suffixes -= other.suffixes
        self.keywords -= other.keywords
        self.wildcards -= other.wildcards
        self.ipv4 -= other.ipv4
        self.ipv6 -= other.ipv6
        self.asns -= other.asns
        self.processes -= other.processes
        self.user_agents -= other.user_agents
        self.url_regexes -= other.url_regexes
        # Also remove domains/suffixes covered by excluded suffixes
        if other.suffixes:
            self.domains = {
                d for d in self.domains if not _domain_covered_by_suffixes(d, other.suffixes)
            }
            self.suffixes = {
                s for s in self.suffixes if not _domain_covered_by_suffixes(s, other.suffixes)
            }

    def is_empty(self) -> bool:
        return self.total_count() == 0

    def counts(self) -> Dict[str, int]:
        raw = {
            "DOMAIN": len(self.domains),
            "DOMAIN-KEYWORD": len(self.keywords),
            "DOMAIN-SUFFIX": len(self.suffixes),
            "DOMAIN-WILDCARD": len(self.wildcards),
            "IP-ASN": len(self.asns),
            "IP-CIDR": len(self.ipv4),
            "IP-CIDR6": len(self.ipv6),
            "PROCESS-NAME": len(self.processes),
            "URL-REGEX": len(self.url_regexes),
            "USER-AGENT": len(self.user_agents),
        }
        return {k: v for k, v in raw.items() if v > 0}

    def total_count(self) -> int:
        return (
            len(self.domains)
            + len(self.suffixes)
            + len(self.keywords)
            + len(self.wildcards)
            + len(self.ipv4)
            + len(self.ipv6)
            + len(self.asns)
            + len(self.processes)
            + len(self.user_agents)
            + len(self.url_regexes)
        )

    def optimize(self, merge_keyword: bool = False) -> None:
        # 1. Consolidate DOMAIN-SUFFIX: drop child suffixes covered by a parent suffix
        if self.suffixes:
            kept_suffixes: Set[str] = set()
            for suf in self.suffixes:
                parts = suf.split(".")
                covered = False
                for i in range(1, len(parts)):
                    parent = ".".join(parts[i:])
                    if parent in self.suffixes:
                        covered = True
                        break
                if not covered:
                    kept_suffixes.add(suf)
            self.suffixes = kept_suffixes

        # 2. Drop DOMAIN entries covered by DOMAIN-SUFFIX
        if self.domains and self.suffixes:
            self.domains = {
                d for d in self.domains if not _domain_covered_by_suffixes(d, self.suffixes)
            }

        # 3. Optional DOMAIN/DOMAIN-SUFFIX consolidation against DOMAIN-KEYWORD
        if merge_keyword and self.keywords:
            kws = [k.lower() for k in self.keywords if k]
            self.domains = {d for d in self.domains if not any(k in d for k in kws)}
            self.suffixes = {s for s in self.suffixes if not any(k in s for k in kws)}

        # 4. Collapse IPv4 and IPv6 CIDRs
        if self.ipv4:
            self.ipv4 = set(ipaddress.collapse_addresses(self.ipv4))
        if self.ipv6:
            self.ipv6 = set(ipaddress.collapse_addresses(self.ipv6))


def _domain_covered_by_suffixes(domain: str, suffixes: Set[str]) -> bool:
    if domain in suffixes:
        return True
    parts = domain.split(".")
    for i in range(1, len(parts)):
        if ".".join(parts[i:]) in suffixes:
            return True
    return False


def _clean_domain(raw: str) -> Optional[str]:
    d = raw.strip().strip("'\"").lower().lstrip(".").rstrip(".")
    if d.startswith("+."):
        d = d[2:]
    elif d.startswith("*."):
        d = d[2:]
    if not d or " " in d or "/" in d or ":" in d:
        return None
    if DOMAIN_RE.match(d):
        return d
    return None


def _parse_cidr(raw: str) -> Optional[ipaddress.IPv4Network | ipaddress.IPv6Network]:
    val = raw.strip().strip("'\"")
    if not val:
        return None
    try:
        if "/" not in val:
            ip = ipaddress.ip_address(val)
            return ipaddress.ip_network(
                f"{ip}/{32 if ip.version == 4 else 128}", strict=False
            )
        return ipaddress.ip_network(val, strict=False)
    except ValueError:
        return None


def _add_rule(rs: RuleSet, rtype: str, value: str) -> None:
    canon = TYPE_ALIASES.get(rtype.strip().upper())
    if not canon:
        return
    val = value.strip().strip("'\"")
    if not val:
        return

    if canon == "DOMAIN":
        d = _clean_domain(val)
        if d:
            rs.domains.add(d)
    elif canon == "DOMAIN-SUFFIX":
        d = _clean_domain(val)
        if d:
            rs.suffixes.add(d)
    elif canon == "DOMAIN-KEYWORD":
        rs.keywords.add(val.lower())
    elif canon == "DOMAIN-WILDCARD":
        rs.wildcards.add(val.lower())
    elif canon in ("IP-CIDR", "IP-CIDR6"):
        net = _parse_cidr(val)
        if isinstance(net, ipaddress.IPv4Network):
            rs.ipv4.add(net)
        elif isinstance(net, ipaddress.IPv6Network):
            rs.ipv6.add(net)
    elif canon == "IP-ASN":
        digits = re.sub(r"^AS", "", val, flags=re.IGNORECASE).strip()
        if digits.isdigit():
            rs.asns.add(digits)
    elif canon == "PROCESS-NAME":
        rs.processes.add(val)
    elif canon == "USER-AGENT":
        rs.user_agents.add(val)
    elif canon == "URL-REGEX":
        rs.url_regexes.add(val)


def parse_rule_text(text: str, source_hint: str = "") -> RuleSet:
    """Parse upstream rule text in Clash YAML, Surge/QX/Loon list, AdGuard, hosts, or plain format."""
    rs = RuleSet()
    if not text:
        return rs

    is_m3u = source_hint.lower().endswith((".m3u", ".m3u8"))
    is_yaml = source_hint.lower().endswith((".yaml", ".yml"))

    for raw_line in text.splitlines():
        line = raw_line.strip().lstrip("\ufeff")
        if not line:
            continue
        # Skip comments
        if line.startswith(("#", ";", "//", "!", "@@")):
            continue
        if line in ("payload:", "rules:", "[Rule]", "[General]"):
            continue
        if is_yaml and line.endswith(":") and not line.startswith("-"):
            continue

        # M3U playlists: extract hostnames from stream URLs
        if is_m3u:
            m = M3U_URL_RE.match(line)
            if m:
                host = m.group(1)
                net = _parse_cidr(host)
                if isinstance(net, ipaddress.IPv4Network):
                    rs.ipv4.add(net)
                elif isinstance(net, ipaddress.IPv6Network):
                    rs.ipv6.add(net)
                else:
                    d = _clean_domain(host)
                    if d:
                        rs.domains.add(d)
            continue

        # Strip inline comments (careful with URL-REGEX)
        if " #" in line and not line.upper().startswith("URL-REGEX"):
            line = line.split(" #", 1)[0].strip()

        # Strip YAML list bullet
        if line.startswith("- "):
            line = line[2:].strip()
        elif line.startswith("-") and len(line) > 1 and line[1] in ("'", '"', " "):
            line = line[1:].strip()

        line = line.strip().strip("'\"")
        if not line:
            continue

        # 1. Typed rule: TYPE,VALUE[,POLICY/no-resolve]
        if "," in line:
            parts = [p.strip() for p in line.split(",")]
            if len(parts) >= 2 and parts[0].upper() in TYPE_ALIASES:
                _add_rule(rs, parts[0], parts[1])
                continue

        # 2. AdGuard syntax: ||example.com^
        m_adg = ADGUARD_DOMAIN_RE.match(line)
        if m_adg:
            d = _clean_domain(m_adg.group(1))
            if d:
                rs.suffixes.add(d)
            continue

        # 3. Hosts file syntax: 0.0.0.0 example.com
        m_host = HOST_LINE_RE.match(line)
        if m_host:
            d = _clean_domain(m_host.group(1))
            if d and d not in ("localhost", "localhost.localdomain"):
                rs.domains.add(d)
            continue

        # 4. Clash domain-set / plain suffix: +.example.com or .example.com
        if line.startswith("+.") or line.startswith(".") or line.startswith("*."):
            d = _clean_domain(line)
            if d:
                rs.suffixes.add(d)
            continue

        # 5. Plain IP / CIDR
        if "/" in line or re.match(r"^\d+\.\d+\.\d+\.\d+$", line) or ":" in line:
            net = _parse_cidr(line)
            if isinstance(net, ipaddress.IPv4Network):
                rs.ipv4.add(net)
                continue
            elif isinstance(net, ipaddress.IPv6Network):
                rs.ipv6.add(net)
                continue

        # 6. Plain domain (e.g. domain-set or plain list)
        d = _clean_domain(line)
        if d:
            rs.domains.add(d)

    return rs


def parse_readme_meta(rule_name: str, readme_path: Path) -> RuleMeta:
    """Parse upstream sources, subrules, excluded rules, and merge flags from README.md."""
    meta = RuleMeta(name=rule_name, strip_ip=("noip" in rule_name.lower()))
    if not readme_path.is_file():
        return meta

    content = readme_path.read_text(encoding="utf-8", errors="ignore")

    if "DOMAIN--SUFFIX与DOMAIN--KEYWORD合并" in content:
        meta.merge_keyword = True
    if "排除相关IP" in content or "不含IP" in content:
        meta.strip_ip = True

    # Parse ## 数据来源 section
    src_match = re.search(
        r"##\s*数据来源\s*\n(.*?)(?:\n##\s|\Z)", content, flags=re.DOTALL
    )
    if src_match:
        for line in src_match.group(1).splitlines():
            stripped = line.strip()
            if stripped.startswith("- "):
                urls = URL_RE.findall(stripped)
                for u in urls:
                    if u not in meta.sources:
                        meta.sources.append(u)

    # Parse ## 子规则/排除规则 section
    sub_match = re.search(
        r"##\s*子规则/排除规则\s*\n(.*?)(?:\n##\s|\Z)", content, flags=re.DOTALL
    )
    if sub_match:
        section = sub_match.group(1)
        mode: Optional[str] = None
        for line in section.splitlines():
            s = line.strip()
            if "已包含以下子规则" in s:
                mode = "sub"
                continue
            if "已排除以下规则" in s:
                mode = "exc"
                continue
            if not mode or not s.startswith("|"):
                continue
            cells = [c.strip() for c in s.strip("|").split("|")]
            for cell in cells:
                if (
                    not cell
                    or cell in ("子规则", "排除规则")
                    or set(cell) <= {"-", ":"}
                ):
                    continue
                if mode == "sub" and cell != rule_name and cell not in meta.subrules:
                    meta.subrules.append(cell)
                elif mode == "exc" and cell != rule_name and cell not in meta.excludes:
                    meta.excludes.append(cell)

    return meta


def discover_rules(repo_root: Path, platforms: List[str]) -> Dict[str, RuleMeta]:
    """Discover all rules across selected platforms and load metadata from README.md."""
    metas: Dict[str, RuleMeta] = {}
    rule_root = repo_root / "rule"
    if not rule_root.is_dir():
        return metas

    # Prefer Clash README as canonical metadata, then other platforms
    ordered_platforms = sorted(
        platforms, key=lambda p: (0 if p == "Clash" else 1, p)
    )
    for plat in ordered_platforms:
        plat_dir = rule_root / plat
        if not plat_dir.is_dir():
            continue
        for entry in sorted(plat_dir.iterdir()):
            if not entry.is_dir():
                continue
            name = entry.name
            if name not in metas:
                metas[name] = parse_readme_meta(name, entry / "README.md")
            elif not metas[name].sources and not metas[name].subrules:
                alt = parse_readme_meta(name, entry / "README.md")
                if alt.sources or alt.subrules or alt.excludes:
                    metas[name] = alt
    return metas


def fetch_url(url: str, timeout: int = 15, retries: int = 2) -> Optional[str]:
    """Fetch URL content with retry and clean error handling."""
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    for attempt in range(retries + 1):
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                if resp.status >= 400:
                    return None
                raw = resp.read()
                return raw.decode("utf-8", errors="ignore")
        except (urllib.error.URLError, TimeoutError, OSError):
            if attempt < retries:
                time.sleep(0.8 * (attempt + 1))
            else:
                return None
    return None


def download_all_sources(
    urls: Iterable[str], max_workers: int = 20, timeout: int = 15
) -> Dict[str, Optional[str]]:
    unique_urls = sorted(set(urls))
    results: Dict[str, Optional[str]] = {}
    if not unique_urls:
        return results

    print(f"[INFO] Downloading {len(unique_urls)} unique upstream URLs (workers={max_workers})...")
    ok = 0
    fail = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as ex:
        fut_map = {ex.submit(fetch_url, u, timeout): u for u in unique_urls}
        for i, fut in enumerate(concurrent.futures.as_completed(fut_map), 1):
            u = fut_map[fut]
            try:
                content = fut.result()
            except Exception:
                content = None
            results[u] = content
            if content is not None:
                ok += 1
            else:
                fail += 1
            if i % 100 == 0 or i == len(unique_urls):
                print(f"[INFO] Progress: {i}/{len(unique_urls)} (ok={ok}, failed={fail})")
    return results


def load_local_sources(repo_root: Path, rule_name: str) -> RuleSet:
    """Load optional custom rules from source/rule/<rule_name>/ if present."""
    rs = RuleSet()
    src_dir = repo_root / "source" / "rule" / rule_name
    if not src_dir.is_dir():
        return rs
    for p in sorted(src_dir.rglob("*")):
        if p.is_file() and p.suffix.lower() in (".list", ".yaml", ".yml", ".txt", ".conf"):
            text = p.read_text(encoding="utf-8", errors="ignore")
            rs.update(parse_rule_text(text, str(p)))
    return rs


def load_existing_rule(repo_root: Path, rule_name: str) -> RuleSet:
    """Load existing rules for a rule_name from Clash/Surge/etc. as fallback or merge base."""
    candidates = [
        repo_root / "rule" / "Clash" / rule_name / f"{rule_name}_Classical.yaml",
        repo_root / "rule" / "Clash" / rule_name / f"{rule_name}.yaml",
        repo_root / "rule" / "Surge" / rule_name / f"{rule_name}_All.list",
        repo_root / "rule" / "Surge" / rule_name / f"{rule_name}.list",
        repo_root / "rule" / "Loon" / rule_name / f"{rule_name}.list",
        repo_root / "rule" / "Shadowrocket" / rule_name / f"{rule_name}.list",
        repo_root / "rule" / "QuantumultX" / rule_name / f"{rule_name}.list",
        repo_root / "rule" / "AdGuard" / rule_name / f"{rule_name}.txt",
    ]
    for p in candidates:
        if p.is_file():
            return parse_rule_text(p.read_text(encoding="utf-8", errors="ignore"), str(p))
    return RuleSet()


# ---------------------------------------------------------------------------
# Formatters & Writers
# ---------------------------------------------------------------------------


def _build_header(
    name: str,
    rs: RuleSet,
    updated: str,
    repo_url: str,
    author: str,
    qx: bool = False,
) -> List[str]:
    lines = [
        f"# NAME: {name}",
        f"# AUTHOR: {author}",
        f"# REPO: {repo_url}",
        f"# UPDATED: {updated}",
    ]
    counts = rs.counts()
    if qx:
        qx_map = {
            "DOMAIN": "HOST",
            "DOMAIN-KEYWORD": "HOST-KEYWORD",
            "DOMAIN-SUFFIX": "HOST-SUFFIX",
            "DOMAIN-WILDCARD": "HOST-WILDCARD",
            "IP-ASN": "IP-ASN",
            "IP-CIDR": "IP-CIDR",
            "IP-CIDR6": "IP6-CIDR",
            "USER-AGENT": "USER-AGENT",
        }
        for k in sorted(counts.keys()):
            if k in qx_map:
                lines.append(f"# {qx_map[k]}: {counts[k]}")
    else:
        for k in sorted(counts.keys()):
            lines.append(f"# {k}: {counts[k]}")
    lines.append(f"# TOTAL: {rs.total_count()}")
    return lines


def _sorted_ipv4(nets: Set[ipaddress.IPv4Network]) -> List[str]:
    return [str(n) for n in sorted(nets, key=lambda x: (int(x.network_address), x.prefixlen))]


def _sorted_ipv6(nets: Set[ipaddress.IPv6Network]) -> List[str]:
    return [str(n) for n in sorted(nets, key=lambda x: (int(x.network_address), x.prefixlen))]


def _classical_entries(
    rs: RuleSet,
    include_domains: bool = True,
    include_ipv4: bool = True,
    include_ipv6: bool = True,
    no_resolve: bool = False,
    include_extended: bool = True,
) -> List[str]:
    out: List[str] = []
    if include_domains:
        for d in sorted(rs.domains):
            out.append(f"DOMAIN,{d}")
        for s in sorted(rs.suffixes):
            out.append(f"DOMAIN-SUFFIX,{s}")
    for k in sorted(rs.keywords):
        out.append(f"DOMAIN-KEYWORD,{k}")
    if include_extended:
        for w in sorted(rs.wildcards):
            out.append(f"DOMAIN-WILDCARD,{w}")
        for ua in sorted(rs.user_agents):
            out.append(f"USER-AGENT,{ua}")
        for rx in sorted(rs.url_regexes):
            out.append(f"URL-REGEX,{rx}")
    suffix = ",no-resolve" if no_resolve else ""
    if include_ipv4:
        for cidr in _sorted_ipv4(rs.ipv4):
            out.append(f"IP-CIDR,{cidr}{suffix}")
    if include_ipv6:
        for cidr in _sorted_ipv6(rs.ipv6):
            out.append(f"IP-CIDR6,{cidr}{suffix}")
    for asn in sorted(rs.asns, key=lambda x: int(x)):
        out.append(f"IP-ASN,{asn}{suffix}")
    for proc in sorted(rs.processes):
        out.append(f"PROCESS-NAME,{proc}")
    return out


def _render_clash_file(
    filename: str,
    rule_name: str,
    rs: RuleSet,
    has_classical_split: bool,
    updated: str,
    repo_url: str,
    author: str,
) -> Optional[str]:
    # Clash does not support USER-AGENT, URL-REGEX, or DOMAIN-WILDCARD
    clash_rs = RuleSet(
        domains=rs.domains,
        suffixes=rs.suffixes,
        keywords=rs.keywords,
        ipv4=rs.ipv4,
        ipv6=rs.ipv6,
        asns=rs.asns,
        processes=rs.processes,
    )
    header = _build_header(rule_name, clash_rs, updated, repo_url, author)
    stem = filename

    if stem == f"{rule_name}_Domain.yaml":
        body = ["payload:"]
        body.extend(f"  - '{d}'" for d in sorted(clash_rs.domains))
        body.extend(f"  - '+.{s}'" for s in sorted(clash_rs.suffixes))
        return "\n".join(header + body) + "\n"

    if stem == f"{rule_name}_Domain.txt":
        body = sorted(clash_rs.domains) + [f".{s}" for s in sorted(clash_rs.suffixes)]
        return "\n".join(header + body) + "\n"

    if stem == f"{rule_name}_Domain_For_Clash.txt":
        body = sorted(clash_rs.domains) + [f"+.{s}" for s in sorted(clash_rs.suffixes)]
        return "\n".join(header + body) + "\n"

    if stem in (f"{rule_name}_IP.yaml", f"{rule_name}_IP_No_IPv6.yaml"):
        no_v6 = "No_IPv6" in stem
        body = ["payload:"]
        body.extend(f"  - '{c}'" for c in _sorted_ipv4(clash_rs.ipv4))
        if not no_v6:
            body.extend(f"  - '{c}'" for c in _sorted_ipv6(clash_rs.ipv6))
        return "\n".join(header + body) + "\n"

    if stem in (f"{rule_name}_IP.txt", f"{rule_name}_IP_No_IPv6.txt"):
        no_v6 = "No_IPv6" in stem
        body = _sorted_ipv4(clash_rs.ipv4)
        if not no_v6:
            body.extend(_sorted_ipv6(clash_rs.ipv6))
        return "\n".join(header + body) + "\n"

    if stem.endswith(".list"):
        no_resolve = "No_Resolve" in stem
        no_v6 = "No_IPv6" in stem
        entries = _classical_entries(
            clash_rs,
            include_domains=True,
            include_ipv4=True,
            include_ipv6=not no_v6,
            no_resolve=no_resolve,
            include_extended=False,
        )
        return "\n".join(header + entries) + "\n"

    if stem.endswith(".yaml"):
        is_classical = "_Classical" in stem
        no_resolve = "_No_Resolve" in stem
        no_v6 = "_No_IPv6" in stem
        # If directory has split files (_Classical.yaml exists), <Name>.yaml contains only non-domain/non-ip rules
        if not is_classical and has_classical_split and stem in (
            f"{rule_name}.yaml",
            f"{rule_name}_No_Resolve.yaml",
            f"{rule_name}_Resolve.yaml",
        ):
            entries = _classical_entries(
                clash_rs,
                include_domains=False,
                include_ipv4=False,
                include_ipv6=False,
                no_resolve=no_resolve,
                include_extended=False,
            )
        else:
            entries = _classical_entries(
                clash_rs,
                include_domains=True,
                include_ipv4=True,
                include_ipv6=not no_v6,
                no_resolve=no_resolve,
                include_extended=False,
            )
        body = ["payload:"] + [f"  - {e}" for e in entries]
        return "\n".join(header + body) + "\n"

    return None


def _render_surge_like_file(
    filename: str,
    rule_name: str,
    rs: RuleSet,
    has_all_split: bool,
    updated: str,
    repo_url: str,
    author: str,
) -> Optional[str]:
    if not filename.endswith(".list"):
        return None
    header = _build_header(rule_name, rs, updated, repo_url, author)

    if filename == f"{rule_name}_Domain.list":
        body = sorted(rs.domains) + [f".{s}" for s in sorted(rs.suffixes)]
        return "\n".join(header + body) + "\n"

    # In blackmatrix7 Surge/Loon/Shadowrocket:
    # *_Resolve.list omits no-resolve; default .list / *_No_Resolve.list includes no-resolve
    if "_No_Resolve" in filename:
        no_resolve = True
    elif "_Resolve" in filename:
        no_resolve = False
    else:
        no_resolve = True

    no_v6 = "_No_IPv6" in filename
    # When <Name>_All.list exists, non-_All .list files contain only non-domain rules
    # (intended to be used alongside <Name>_Domain.list).
    include_domains = (not has_all_split) or ("_All" in filename)
    entries = _classical_entries(
        rs,
        include_domains=include_domains,
        include_ipv4=True,
        include_ipv6=not no_v6,
        no_resolve=no_resolve,
    )
    return "\n".join(header + entries) + "\n"


def _render_qx_file(
    filename: str,
    rule_name: str,
    rs: RuleSet,
    updated: str,
    repo_url: str,
    author: str,
) -> Optional[str]:
    if not filename.endswith(".list"):
        return None
    no_v6 = "_No_IPv6" in filename
    header = _build_header(rule_name, rs, updated, repo_url, author, qx=True)
    out: List[str] = []
    for d in sorted(rs.domains):
        out.append(f"HOST,{d},{rule_name}")
    for s in sorted(rs.suffixes):
        out.append(f"HOST-SUFFIX,{s},{rule_name}")
    for k in sorted(rs.keywords):
        out.append(f"HOST-KEYWORD,{k},{rule_name}")
    for w in sorted(rs.wildcards):
        out.append(f"HOST-WILDCARD,{w},{rule_name}")
    for ua in sorted(rs.user_agents):
        out.append(f"USER-AGENT,{ua},{rule_name}")
    for cidr in _sorted_ipv4(rs.ipv4):
        out.append(f"IP-CIDR,{cidr},{rule_name}")
    if not no_v6:
        for cidr in _sorted_ipv6(rs.ipv6):
            out.append(f"IP6-CIDR,{cidr},{rule_name}")
    for asn in sorted(rs.asns, key=lambda x: int(x)):
        out.append(f"IP-ASN,{asn},{rule_name}")
    return "\n".join(header + out) + "\n"


def _render_adguard_file(
    filename: str,
    rule_name: str,
    rs: RuleSet,
    updated: str,
    repo_url: str,
    author: str,
) -> Optional[str]:
    if not filename.endswith(".txt"):
        return None
    all_domains = sorted(rs.domains | rs.suffixes)
    header = [
        f"! Title: {rule_name}",
        f"! Author: {author}",
        f"! Homepage: {repo_url}",
        f"! Updated: {updated}",
        f"! Total: {len(all_domains)}",
        "",
        "",
    ]
    body = [f"||{d}^" for d in all_domains]
    return "\n".join(header + body) + "\n"


def _strip_timestamp(text: str) -> str:
    return re.sub(
        r"^(?:# UPDATED:|! Updated:).*$", "", text, flags=re.MULTILINE
    )


def write_if_changed(path: Path, new_content: str, dry_run: bool = False) -> bool:
    """Write file only if content changed (ignoring the timestamp header line)."""
    if path.is_file():
        old_content = path.read_text(encoding="utf-8", errors="ignore")
        if _strip_timestamp(old_content) == _strip_timestamp(new_content):
            return False
    if not dry_run:
        with path.open("w", encoding="utf-8", newline="\n") as f:
            f.write(new_content)
    return True


def resolve_rule(
    name: str,
    metas: Dict[str, RuleMeta],
    raw_sets: Dict[str, RuleSet],
    resolved: Dict[str, RuleSet],
    visiting: Set[str],
    repo_root: Path,
) -> RuleSet:
    """Recursively resolve a rule including its subrules and exclusions."""
    if name in resolved:
        return resolved[name]
    if name in visiting:
        return raw_sets.get(name, RuleSet()).copy()

    visiting.add(name)
    meta = metas.get(name, RuleMeta(name=name))
    rs = raw_sets.get(name, RuleSet()).copy()

    # Merge subrules
    for sub in meta.subrules:
        if sub in metas or sub in raw_sets:
            sub_rs = resolve_rule(sub, metas, raw_sets, resolved, visiting, repo_root)
            rs.update(sub_rs)
        else:
            rs.update(load_existing_rule(repo_root, sub))

    # Subtract excluded rules
    for exc in meta.excludes:
        if exc in metas or exc in raw_sets:
            exc_rs = resolve_rule(exc, metas, raw_sets, resolved, visiting, repo_root)
            rs.subtract(exc_rs)
        else:
            rs.subtract(load_existing_rule(repo_root, exc))

    # Strip IP/ASN rules for NoIP rule variants (e.g. ChinaMaxNoIP)
    if meta.strip_ip:
        rs.ipv4.clear()
        rs.ipv6.clear()
        rs.asns.clear()

    rs.optimize(merge_keyword=meta.merge_keyword)
    visiting.remove(name)
    resolved[name] = rs
    return rs


def load_config(config_path: Path) -> dict:
    default = {
        "platforms": ALL_PLATFORMS,
        "include_rules": [],
        "exclude_rules": [],
        "extra_sources": {},
        "disabled_sources": [],
        "merge_with_existing": False,
        "max_workers": 20,
        "timeout": 15,
        "author": "blackmatrix7 (auto-synced)",
        "repo_url": "",
    }
    if config_path.is_file():
        user_cfg = json.loads(config_path.read_text(encoding="utf-8"))
        default.update(user_cfg)
    return default


def main() -> int:
    parser = argparse.ArgumentParser(description="Sync & merge ios_rule_script rules from upstream sources.")
    parser.add_argument("--repo-root", default=".", help="Path to ios_rule_script repository root")
    parser.add_argument("--config", default="scripts/sync_config.json", help="Path to sync config JSON")
    parser.add_argument("--platforms", default="", help="Comma-separated platforms override (e.g. Clash,Surge)")
    parser.add_argument("--rules", default="", help="Comma-separated rule names override (e.g. OpenAI,ChinaMax)")
    parser.add_argument("--dry-run", action="store_true", help="Do not write any files, only print summary")
    args = parser.parse_args()

    repo_root = Path(args.repo_root).resolve()
    cfg = load_config(repo_root / args.config)

    raw_platforms = (
        [p.strip() for p in re.split(r"[,，\s]+", args.platforms) if p.strip()]
        if args.platforms
        else cfg["platforms"]
    )
    platforms: List[str] = []
    for p in raw_platforms:
        canon = PLATFORM_ALIASES.get(p.lower())
        if canon and canon not in platforms:
            platforms.append(canon)
    if not platforms:
        print(
            f"[ERROR] No valid platforms selected from {raw_platforms}. "
            f"Valid options: {', '.join(ALL_PLATFORMS)}",
            file=sys.stderr,
        )
        return 1

    raw_include_rules = (
        [r.strip() for r in re.split(r"[,，]+", args.rules) if r.strip()]
        if args.rules
        else list(cfg.get("include_rules") or [])
    )
    exclude_rules_lower = {r.lower() for r in (cfg.get("exclude_rules") or [])}
    extra_sources: Dict[str, List[str]] = cfg.get("extra_sources") or {}
    disabled_sources: List[str] = cfg.get("disabled_sources") or []
    merge_with_existing: bool = bool(cfg.get("merge_with_existing", False))

    repo_url = cfg.get("repo_url") or (
        f"https://github.com/{os.environ['GITHUB_REPOSITORY']}"
        if os.environ.get("GITHUB_REPOSITORY")
        else "https://github.com/blackmatrix7/ios_rule_script"
    )
    author = cfg.get("author") or "auto-sync"

    # 1. Discover rules
    all_metas = discover_rules(repo_root, ALL_PLATFORMS)
    if not all_metas:
        print(f"[ERROR] No rules found under {repo_root / 'rule'}", file=sys.stderr)
        return 1

    # Filter target rules (case-insensitive)
    include_rules_lower = {r.lower() for r in raw_include_rules}
    target_names = sorted(all_metas.keys())
    if include_rules_lower:
        target_names = [n for n in target_names if n.lower() in include_rules_lower]
    if exclude_rules_lower:
        target_names = [n for n in target_names if n.lower() not in exclude_rules_lower]

    # Expand dependencies (subrules & excludes) so composite rules resolve accurately
    needed_names: Set[str] = set()
    stack = list(target_names)
    while stack:
        cur = stack.pop()
        if cur in needed_names:
            continue
        needed_names.add(cur)
        m = all_metas.get(cur)
        if m:
            for dep in m.subrules + m.excludes:
                if dep in all_metas and dep not in needed_names:
                    stack.append(dep)

    print(
        f"[INFO] Platforms: {platforms} | Target rules: {len(target_names)} "
        f"| Total rules with dependencies: {len(needed_names)}"
    )

    # 2. Collect all unique upstream URLs
    def is_disabled(u: str) -> bool:
        return any(d in u for d in disabled_sources)

    rule_urls: Dict[str, List[str]] = {}
    all_urls: Set[str] = set()
    for name in needed_names:
        meta = all_metas.get(name, RuleMeta(name=name))
        urls = [u for u in meta.sources + extra_sources.get(name, []) if not is_disabled(u)]
        # Deduplicate preserving order
        seen: Set[str] = set()
        deduped = []
        for u in urls:
            if u not in seen:
                seen.add(u)
                deduped.append(u)
        rule_urls[name] = deduped
        all_urls.update(deduped)

    # 3. Download all unique upstream URLs concurrently
    url_cache = download_all_sources(
        all_urls,
        max_workers=int(cfg.get("max_workers", 20)),
        timeout=int(cfg.get("timeout", 15)),
    )

    # 4. Parse raw RuleSets
    raw_sets: Dict[str, RuleSet] = {}
    fallback_count = 0
    for name in needed_names:
        rs = RuleSet()
        # Local source/rule/<name> overrides/additions
        rs.update(load_local_sources(repo_root, name))

        urls = rule_urls.get(name, [])
        fetched_any = False
        for u in urls:
            content = url_cache.get(u)
            if content is not None:
                fetched_any = True
                rs.update(parse_rule_text(content, u))

        if merge_with_existing or (urls and not fetched_any and rs.is_empty()):
            rs.update(load_existing_rule(repo_root, name))
            if urls and not fetched_any:
                fallback_count += 1
        elif not urls and rs.is_empty() and not all_metas.get(name, RuleMeta(name)).subrules:
            # Rule has no external URLs and no subrules (purely handcrafted in repo): keep existing
            rs.update(load_existing_rule(repo_root, name))

        raw_sets[name] = rs

    # 5. Resolve composite rules (subrules + exclusions + optimization)
    resolved: Dict[str, RuleSet] = {}
    for name in target_names:
        resolve_rule(name, all_metas, raw_sets, resolved, set(), repo_root)

    # 6. Write outputs for each platform & existing file variant
    tz_cn = datetime.timezone(datetime.timedelta(hours=8))
    updated = datetime.datetime.now(tz_cn).strftime("%Y-%m-%d %H:%M:%S")

    files_updated = 0
    rules_updated: Set[str] = set()

    for plat in platforms:
        plat_dir = repo_root / "rule" / plat
        if not plat_dir.is_dir():
            continue
        for name in target_names:
            rule_dir = plat_dir / name
            if not rule_dir.is_dir():
                continue
            rs = resolved.get(name)
            if not rs or rs.is_empty():
                continue

            existing_files = sorted(
                p.name for p in rule_dir.iterdir() if p.is_file() and p.name != "README.md"
            )
            has_classical_split = f"{name}_Classical.yaml" in existing_files
            has_all_split = f"{name}_All.list" in existing_files

            for fname in existing_files:
                if plat == "Clash":
                    rendered = _render_clash_file(
                        fname, name, rs, has_classical_split, updated, repo_url, author
                    )
                elif plat in ("Surge", "Loon", "Shadowrocket"):
                    rendered = _render_surge_like_file(
                        fname, name, rs, has_all_split, updated, repo_url, author
                    )
                elif plat == "QuantumultX":
                    rendered = _render_qx_file(fname, name, rs, updated, repo_url, author)
                elif plat == "AdGuard":
                    rendered = _render_adguard_file(fname, name, rs, updated, repo_url, author)
                else:
                    rendered = None

                if rendered is not None:
                    changed = write_if_changed(rule_dir / fname, rendered, dry_run=args.dry_run)
                    if changed:
                        files_updated += 1
                        rules_updated.add(name)

    mode_str = "[DRY-RUN] " if args.dry_run else ""
    print(
        f"[DONE] {mode_str}Updated {files_updated} files across {len(rules_updated)} rules "
        f"(fallback to existing on failed upstream: {fallback_count})."
    )
    if rules_updated and len(rules_updated) <= 30:
        print(f"[INFO] Changed rules: {', '.join(sorted(rules_updated))}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
