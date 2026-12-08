#!/usr/bin/env python3
"""Over-the-wall standalone release tool for dregg-winter-workshop.

Maintains the topological dependency graph across workshop subrepositories,
audits cross-subrepo Cargo dependencies, and exports any subrepository back into
a standalone repository tree (preserving full `git subtree` commit history by
default, restoring `<subrepo>/Cargo.standalone.toml` -> `Cargo.toml`, and
rewriting internal `{ workspace = true }` and cross-subrepo relative `path`
dependencies back to pinned `git = "https://github.com/emberian/<dep>.git"`
revisions). Lean `lakefile.toml` requires of the form `path = "../../<dep>/lean"`
become `git`/`rev`/`subDir` requires, and the sibling `lake-manifest.json` entry
becomes the matching pinned `git` entry.

Examples:
    python3 scripts/release_over_wall.py --list
    python3 scripts/release_over_wall.py --check dreggference
    python3 scripts/release_over_wall.py --export dreggference --out-dir /tmp/dreggference-standalone
    python3 scripts/release_over_wall.py --export panzk --out-dir /tmp/panzk-standalone --pin dsig-v2=<sha>
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tomllib


GITHUB_ORG = "https://github.com/emberian"


@dataclass(frozen=True)
class SubrepoSpec:
    name: str
    upstream_repo: str
    upstream_branch: str
    deps: tuple[str, ...]
    kind: str  # "rust" or "cpp"
    description: str


# Topological order from roots (`qsag`, `dsig-v2`) to leaves (`dreggference`).
SUBREPOS: tuple[SubrepoSpec, ...] = (
    SubrepoSpec(
        name="qsag",
        upstream_repo=f"{GITHUB_ORG}/qsag.git",
        upstream_branch="main",
        deps=(),
        kind="rust",
        description="Zero-dependency no_std post-quantum threshold hash signatures, Hem WHIR aggregation, and Solana SBF treasury",
    ),
    SubrepoSpec(
        name="dsig-v2",
        upstream_repo=f"{GITHUB_ORG}/dsig-v2.git",
        upstream_branch="main",
        deps=(),
        kind="rust",
        description="Zero-knowledge cryptographic spine (Fp61/Ext5/BinExt, WHIR, Ring71/OuterLab, Circle-P256, Keccak-GKR, Twist, Lean 4)",
    ),
    SubrepoSpec(
        name="panzk",
        upstream_repo=f"{GITHUB_ORG}/panzk.git",
        upstream_branch="main",
        deps=("dsig-v2",),
        kind="rust",
        description="Semantic zkVM, VOLEitH, XOR-AND spine coprocessor, ZK WebAuthn passkeys, and PQ zkTLS",
    ),
    SubrepoSpec(
        name="keygate",
        upstream_repo=f"{GITHUB_ORG}/keygate.git",
        upstream_branch="main",
        deps=("dsig-v2",),
        kind="rust",
        description="Capability-membrane secret custody broker and deterministic Solana signing policy engine",
    ),
    SubrepoSpec(
        name="aikwua",
        upstream_repo=f"{GITHUB_ORG}/aikwua.git",
        upstream_branch="main",
        deps=("dsig-v2",),
        kind="rust",
        description="Anti-kleptographic post-quantum meter telemetry over dsig-v2",
    ),
    SubrepoSpec(
        name="dragons-breath",
        upstream_repo=f"{GITHUB_ORG}/dragons-breath.git",
        upstream_branch="main",
        deps=("dsig-v2",),
        kind="rust",
        description="Tensor droplet computing over M31, slashable condensers, TEE triad, and dead-drop PIR",
    ),
    SubrepoSpec(
        name="hfhss",
        upstream_repo=f"{GITHUB_ORG}/hfhss.git",
        upstream_branch="dev",
        deps=("dsig-v2", "panzk"),
        kind="rust",
        description="Confidential AI, Prime-Ozaki-II Matrix-FHE, 3-custodian active MPC, StreamReinsPIRe, and witness encryption",
    ),
    SubrepoSpec(
        name="dark-pouw",
        upstream_repo=f"{GITHUB_ORG}/llama-dark-pouw.git",
        upstream_branch="dark-pouw",
        deps=("hfhss",),
        kind="cpp",
        description="C++/Metal/Vulkan LPN-PoUW worker, StreamReinsPIRe GPU packing, and split client/worker transport (tools/dark-pouw)",
    ),
    SubrepoSpec(
        name="dreggference",
        upstream_repo=f"{GITHUB_ORG}/dreggference.git",
        upstream_branch="main",
        deps=("dsig-v2", "panzk", "hfhss"),
        kind="rust",
        description="Verifiable confidential AI network, zero-alloc Pinocchio Solana SBF programs, SDK, and worker node",
    ),
)

SUBREPO_MAP: dict[str, SubrepoSpec] = {s.name: s for s in SUBREPOS}


def workshop_root() -> Path:
    return Path(__file__).resolve().parent.parent


def load_crate_owner_map(root: Path) -> dict[str, str]:
    """Map internal crate names in root `[workspace.dependencies]` to owning subrepo."""
    root_toml = root / "Cargo.toml"
    if not root_toml.exists():
        return {}
    data = tomllib.loads(root_toml.read_text(encoding="utf-8"))
    ws_deps = data.get("workspace", {}).get("dependencies", {})
    owners: dict[str, str] = {}
    for crate_name, spec in ws_deps.items():
        if isinstance(spec, dict) and "path" in spec:
            rel_parts = Path(spec["path"]).parts
            if rel_parts and rel_parts[0] in SUBREPO_MAP:
                owners[crate_name] = rel_parts[0]
    return owners


def resolve_subtree_recorded_sha(root: Path, subrepo: str) -> str | None:
    """Read the most recent `git-subtree-split` SHA recorded for `subrepo` in git log."""
    proc = subprocess.run(
        [
            "git",
            "-C",
            str(root),
            "log",
            f"--grep=^git-subtree-dir: {subrepo}$",
            "-n",
            "1",
            "--format=%B",
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0 or not proc.stdout:
        return None
    for line in proc.stdout.splitlines():
        if line.startswith("git-subtree-split:"):
            return line.split(":", 1)[1].strip()
    return None


def compute_subtree_split_sha(root: Path, subrepo: str) -> str:
    """Run `git subtree split --prefix=<subrepo>` and return the synthetic commit SHA."""
    proc = subprocess.run(
        ["git", "-C", str(root), "subtree", "split", f"--prefix={subrepo}"],
        capture_output=True,
        text=True,
        check=True,
    )
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    if not lines:
        raise RuntimeError(f"git subtree split produced no SHA for {subrepo}")
    return lines[-1]


def parse_pins(raw_pins: list[str]) -> dict[str, str]:
    pins: dict[str, str] = {}
    for item in raw_pins:
        if "=" not in item:
            raise ValueError(f"Invalid --pin '{item}'; expected <subrepo>=<sha>")
        k, v = item.split("=", 1)
        k = k.strip()
        v = v.strip()
        if k not in SUBREPO_MAP:
            raise ValueError(f"Unknown subrepo '{k}' in --pin; valid: {', '.join(SUBREPO_MAP)}")
        pins[k] = v
    return pins


def resolve_dep_pins(
    root: Path,
    target: SubrepoSpec,
    cli_pins: dict[str, str],
    split_deps: bool = False,
) -> dict[str, str]:
    """Resolve target commit SHAs for all cross-subrepo dependencies."""
    pins: dict[str, str] = dict(cli_pins)
    for dep_name in SUBREPO_MAP:
        if dep_name == target.name or dep_name in pins:
            continue
        if split_deps and dep_name in target.deps:
            pins[dep_name] = compute_subtree_split_sha(root, dep_name)
        else:
            recorded = resolve_subtree_recorded_sha(root, dep_name)
            if recorded:
                pins[dep_name] = recorded
    return pins


def find_cross_subrepo_refs(
    root: Path,
    subrepo: str,
    crate_owners: dict[str, str],
) -> list[tuple[Path, str, str, str]]:
    """Return `(manifest_path, crate_name, owner_subrepo, ref_kind)` across `<subrepo>`."""
    sub_dir = root / subrepo
    refs: list[tuple[Path, str, str, str]] = []
    for manifest in sorted(sub_dir.rglob("Cargo.toml")):
        data = tomllib.loads(manifest.read_text(encoding="utf-8"))
        sections = [
            data.get("dependencies", {}),
            data.get("dev-dependencies", {}),
            data.get("build-dependencies", {}),
            data.get("workspace", {}).get("dependencies", {}),
        ]
        for tgt_cfg in data.get("target", {}).values():
            if isinstance(tgt_cfg, dict):
                sections.extend(
                    [
                        tgt_cfg.get("dependencies", {}),
                        tgt_cfg.get("dev-dependencies", {}),
                        tgt_cfg.get("build-dependencies", {}),
                    ]
                )
        for sec in sections:
            for dep_key, spec in sec.items():
                if not isinstance(spec, dict):
                    continue
                pkg_name = spec.get("package", dep_key)
                if spec.get("workspace") is True:
                    owner = crate_owners.get(pkg_name)
                    if owner and owner != subrepo:
                        refs.append((manifest, dep_key, owner, "workspace"))
                elif "path" in spec:
                    resolved = (manifest.parent / spec["path"]).resolve()
                    try:
                        rel_to_root = resolved.relative_to(root.resolve())
                    except ValueError:
                        continue
                    top = rel_to_root.parts[0] if rel_to_root.parts else ""
                    if top in SUBREPO_MAP and top != subrepo:
                        refs.append((manifest, dep_key, top, f"path:{spec['path']}"))
                elif "git" in spec and spec["git"].startswith(GITHUB_ORG):
                    repo_tail = spec["git"].rstrip("/").split("/")[-1].removesuffix(".git")
                    if repo_tail in SUBREPO_MAP and repo_tail != subrepo:
                        refs.append((manifest, dep_key, repo_tail, f"git:{spec.get('rev', '')[:10]}"))
    return refs


@dataclass(frozen=True)
class LeanRequireRef:
    """A `[[require]]` in a Lean `lakefile.toml` whose `path` points into another subrepo."""

    lakefile: Path
    name: str
    raw_path: str
    owner: str
    sub_dir: str  # directory of the required package inside `owner` ("" for its root)


def iter_lakefiles(sub_dir: Path):
    for lakefile in sorted(sub_dir.rglob("lakefile.toml")):
        if ".lake" not in lakefile.relative_to(sub_dir).parts:
            yield lakefile


def lean_require_owner(root: Path, lakefile: Path, raw_path: str, subrepo: str) -> tuple[str, str] | None:
    """`(owner, sub_dir)` when `raw_path` (relative to `lakefile`) resolves into another subrepo."""
    resolved = (lakefile.parent / raw_path).resolve()
    try:
        rel = resolved.relative_to(root.resolve())
    except ValueError:
        return None
    if not rel.parts or rel.parts[0] not in SUBREPO_MAP or rel.parts[0] == subrepo:
        return None
    return rel.parts[0], "/".join(rel.parts[1:])


def find_cross_subrepo_lean_requires(root: Path, subrepo: str) -> list[LeanRequireRef]:
    refs: list[LeanRequireRef] = []
    for lakefile in iter_lakefiles(root / subrepo):
        data = tomllib.loads(lakefile.read_text(encoding="utf-8"))
        for req in data.get("require", []):
            raw_path = req.get("path")
            if not isinstance(raw_path, str):
                continue
            hit = lean_require_owner(root, lakefile, raw_path, subrepo)
            if hit:
                refs.append(LeanRequireRef(lakefile, req.get("name", ""), raw_path, hit[0], hit[1]))
    return refs


def rewrite_lakefile_for_standalone(
    lakefile: Path,
    refs: list[LeanRequireRef],
    dep_pins: dict[str, str],
) -> int:
    """Replace each `path = "..."` line of `refs` with `git`/`rev`/`subDir`, and the matching
    `type = "path"` entries of the sibling `lake-manifest.json` with pinned `git` entries."""
    by_path = {r.raw_path: r for r in refs if r.lakefile == lakefile}
    if not by_path:
        return 0
    path_re = re.compile(r'^(\s*)path\s*=\s*"([^"]+)"(\s*(?:#.*)?)$')
    out: list[str] = []
    rewritten = 0
    for line in lakefile.read_text(encoding="utf-8").splitlines(keepends=True):
        body = line.rstrip("\r\n")
        m = path_re.match(body)
        ref = by_path.get(m.group(2)) if m else None
        if ref is None:
            out.append(line)
            continue
        indent, eol = m.group(1), line[len(body):]
        out.append(f'{indent}git = "{SUBREPO_MAP[ref.owner].upstream_repo}"{eol or chr(10)}')
        out.append(f'{indent}rev = "{dep_pins[ref.owner]}"{eol or chr(10)}')
        if ref.sub_dir:
            out.append(f'{indent}subDir = "{ref.sub_dir}"{eol or chr(10)}')
        rewritten += 1
    if rewritten != len(by_path):
        raise RuntimeError(f"{lakefile}: expected {len(by_path)} `path =` require lines, rewrote {rewritten}")
    lakefile.write_text("".join(out), encoding="utf-8")

    manifest = lakefile.parent / "lake-manifest.json"
    if manifest.exists():
        data = json.loads(manifest.read_text(encoding="utf-8"))
        by_name = {r.name: r for r in by_path.values()}
        packages = []
        for pkg in data.get("packages", []):
            ref = by_name.get(pkg.get("name")) if pkg.get("type") == "path" else None
            if ref is None:
                packages.append(pkg)
                continue
            rev = dep_pins[ref.owner]
            packages.append(
                {
                    "url": SUBREPO_MAP[ref.owner].upstream_repo,
                    "type": "git",
                    "subDir": ref.sub_dir or None,
                    "scope": pkg.get("scope", ""),
                    "rev": rev,
                    "name": ref.name,
                    "manifestFile": pkg.get("manifestFile", "lake-manifest.json"),
                    "inputRev": rev,
                    "inherited": pkg.get("inherited", False),
                    "configFile": pkg.get("configFile", "lakefile.toml"),
                }
            )
        data["packages"] = packages
        manifest.write_text(json.dumps(data, indent=1) + "\n", encoding="utf-8")
    return rewritten


def format_inline_git_table(git_url: str, rev: str, extra_kv_text: str) -> str:
    """Format `{ git = "...", rev = "...", ... }` preserving extra dependency keys."""
    parts = [f'git = "{git_url}"', f'rev = "{rev}"']
    cleaned_extra = extra_kv_text.strip().strip(",").strip()
    if cleaned_extra:
        parts.append(cleaned_extra)
    return "{ " + ", ".join(parts) + " }"


def rewrite_manifest_for_standalone(
    manifest_path: Path,
    subrepo: str,
    crate_owners: dict[str, str],
    dep_pins: dict[str, str],
    standalone_has_ws_dep: set[str],
    is_root_manifest: bool = False,
) -> int:
    """Rewrite cross-subrepo `{ workspace = true }` and escaping `path = ...` lines in place."""
    lines = manifest_path.read_text(encoding="utf-8").splitlines(keepends=True)
    rewritten = 0
    new_lines: list[str] = []

    # Match `<crate>.workspace = true`
    dotted_re = re.compile(r"^(\s*)([A-Za-z0-9_-]+)\.workspace\s*=\s*true(\s*(?:#.*)?\r?\n?)$")
    # Match `<crate> = { ... }` single-line inline table
    inline_re = re.compile(r"^(\s*)([A-Za-z0-9_-]+)\s*=\s*\{([^}]*)\}(\s*(?:#.*)?\r?\n?)$")

    for line in lines:
        m_dot = dotted_re.match(line)
        if m_dot:
            indent, crate_name, suffix = m_dot.groups()
            owner = crate_owners.get(crate_name)
            if owner and owner != subrepo and crate_name not in standalone_has_ws_dep:
                rev = dep_pins[owner]
                git_url = SUBREPO_MAP[owner].upstream_repo
                new_lines.append(
                    f'{indent}{crate_name} = {{ git = "{git_url}", rev = "{rev}" }}{suffix}'
                )
                rewritten += 1
                continue

        m_inline = inline_re.match(line)
        if m_inline:
            indent, crate_name, body, suffix = m_inline.groups()
            owner = crate_owners.get(crate_name)

            # Case 1: `crate = { workspace = true, ... }`
            if re.search(r"\bworkspace\s*=\s*true\b", body) and owner and owner != subrepo:
                if crate_name not in standalone_has_ws_dep:
                    # Strip `workspace = true` from inline table items
                    items = [it.strip() for it in split_inline_items(body)]
                    kept = [
                        it
                        for it in items
                        if not re.match(r"^workspace\s*=\s*true$", it)
                    ]
                    rev = dep_pins[owner]
                    git_url = SUBREPO_MAP[owner].upstream_repo
                    tbl = format_inline_git_table(git_url, rev, ", ".join(kept))
                    new_lines.append(f"{indent}{crate_name} = {tbl}{suffix}")
                    rewritten += 1
                    continue

            # Case 2: escaping relative `path = "../../<other-subrepo>/..."`
            m_path = re.search(r'\bpath\s*=\s*"([^"]+)"', body)
            if m_path:
                raw_rel = m_path.group(1)
                target_owner = detect_escaping_subrepo(manifest_path.parent, raw_rel, subrepo)
                if target_owner:
                    items = [it.strip() for it in split_inline_items(body)]
                    kept = [
                        it for it in items if not re.match(r'^path\s*=\s*"[^"]+"$', it)
                    ]
                    rev = dep_pins[target_owner]
                    git_url = SUBREPO_MAP[target_owner].upstream_repo
                    tbl = format_inline_git_table(git_url, rev, ", ".join(kept))
                    new_lines.append(f"{indent}{crate_name} = {tbl}{suffix}")
                    rewritten += 1
                    continue

            # Case 3: root `Cargo.standalone.toml` restored to `Cargo.toml` with `[workspace.dependencies]`
            # containing `git = "https://github.com/emberian/<owner>..."` -> refresh `rev` to `dep_pins[owner]`
            if is_root_manifest and owner and owner != subrepo and "git" in body and "rev" in body:
                rev = dep_pins[owner]
                updated_body = re.sub(r'\brev\s*=\s*"[^"]+"', f'rev = "{rev}"', body)
                if updated_body != body:
                    new_lines.append(f"{indent}{crate_name} = {{{updated_body}}}{suffix}")
                    rewritten += 1
                    continue

        new_lines.append(line)

    if rewritten:
        manifest_path.write_text("".join(new_lines), encoding="utf-8")
    return rewritten


def split_inline_items(body: str) -> list[str]:
    """Split top-level comma-separated items inside a TOML inline table."""
    items: list[str] = []
    cur: list[str] = []
    depth = 0
    in_str = False
    escape = False
    for ch in body:
        if escape:
            cur.append(ch)
            escape = False
            continue
        if ch == "\\" and in_str:
            cur.append(ch)
            escape = True
            continue
        if ch == '"':
            in_str = not in_str
            cur.append(ch)
            continue
        if not in_str:
            if ch in "[{":
                depth += 1
            elif ch in "]}":
                depth = max(0, depth - 1)
            elif ch == "," and depth == 0:
                item = "".join(cur).strip()
                if item:
                    items.append(item)
                cur = []
                continue
        cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        items.append(tail)
    return items


def detect_escaping_subrepo(manifest_dir: Path, raw_rel: str, subrepo: str) -> str | None:
    """If `raw_rel` climbs out of the exported subrepo root into `../<dep>/...`, return `<dep>`."""
    parts = Path(raw_rel).parts
    # Look for a `<subrepo_name>` segment after `..` hops
    saw_up = False
    for part in parts:
        if part == "..":
            saw_up = True
            continue
        if saw_up and part in SUBREPO_MAP and part != subrepo:
            return part
        break
    return None


def cmd_list(root: Path) -> int:
    crate_owners = load_crate_owner_map(root)
    print("Dregg Winter Workshop — Topological Release Order")
    print("=" * 78)
    for idx, spec in enumerate(SUBREPOS, 1):
        recorded = resolve_subtree_recorded_sha(root, spec.name) or "unrecorded"
        short_sha = recorded[:10]
        deps_str = ", ".join(spec.deps) if spec.deps else "(root — no internal deps)"
        standalone_manifest = root / spec.name / "Cargo.standalone.toml"
        manifest_state = (
            "Cargo.standalone.toml"
            if standalone_manifest.exists()
            else ("CMakeLists.txt" if spec.kind == "cpp" else "missing Cargo.standalone.toml")
        )
        crate_count = sum(1 for owner in crate_owners.values() if owner == spec.name)
        crates_note = f"{crate_count} ws crates" if spec.kind == "rust" else "C++/GPU subtree"
        print(
            f"{idx:2d}. {spec.name:<16} [{crates_note:<14}] base={short_sha}  deps: {deps_str}"
        )
        print(f"    upstream: {spec.upstream_repo} ({spec.upstream_branch}) | {manifest_state}")
    return 0


def cmd_check(root: Path, subrepo: str, cli_pins: dict[str, str]) -> int:
    if subrepo not in SUBREPO_MAP:
        print(f"error: unknown subrepo '{subrepo}'. Valid: {', '.join(SUBREPO_MAP)}", file=sys.stderr)
        return 2
    spec = SUBREPO_MAP[subrepo]
    sub_dir = root / subrepo
    if not sub_dir.is_dir():
        print(f"error: directory '{sub_dir}' does not exist", file=sys.stderr)
        return 2

    crate_owners = load_crate_owner_map(root)
    pins = resolve_dep_pins(root, spec, cli_pins, split_deps=False)
    recorded_self = resolve_subtree_recorded_sha(root, subrepo) or "unknown"

    print(f"Subrepo:          {spec.name} ({spec.kind})")
    print(f"Upstream target:  {spec.upstream_repo} (branch: {spec.upstream_branch})")
    print(f"Last split base:  {recorded_self}")
    print(f"Topological deps: {', '.join(spec.deps) if spec.deps else '(none)'}")

    if spec.kind == "rust":
        standalone = sub_dir / "Cargo.standalone.toml"
        if not standalone.exists():
            print(f"error: missing {standalone}", file=sys.stderr)
            return 1
        print(f"Standalone TOML:  {standalone.relative_to(root)} (present)")

        refs = find_cross_subrepo_refs(root, subrepo, crate_owners)
        print(f"Cross-repo refs:  {len(refs)} dependency entries to rewrite on standalone export")
        missing_pins: set[str] = set()
        for manifest, crate_name, owner, kind in refs:
            rel_m = manifest.relative_to(root)
            pin_sha = pins.get(owner)
            if not pin_sha:
                missing_pins.add(owner)
            print(
                f"  - {rel_m}: {crate_name} ({kind}) -> {SUBREPO_MAP[owner].upstream_repo} @ {(pin_sha or 'MISSING')[:12]}"
            )
        if missing_pins:
            print(
                f"error: missing target SHAs for upstream subrepos: {', '.join(sorted(missing_pins))}",
                file=sys.stderr,
            )
            return 1
    else:
        cmake = sub_dir / "CMakeLists.txt"
        print(f"Build manifest:   {cmake.relative_to(root)} ({'present' if cmake.exists() else 'missing'})")

    lean_refs = find_cross_subrepo_lean_requires(root, subrepo)
    print(f"Lean requires:    {len(lean_refs)} cross-subrepo `path` requires to pin on standalone export")
    missing_lean = sorted({r.owner for r in lean_refs if r.owner not in pins})
    for r in lean_refs:
        print(
            f"  - {r.lakefile.relative_to(root)}: {r.name} (path:{r.raw_path}) -> "
            f"{SUBREPO_MAP[r.owner].upstream_repo} @ {pins.get(r.owner, 'MISSING')[:12]} subDir={r.sub_dir or '.'}"
        )
    if missing_lean:
        print(f"error: missing target SHAs for Lean requires: {', '.join(missing_lean)}", file=sys.stderr)
        return 1

    print(f"\nSubtree split command:\n  git subtree split --prefix={subrepo}")
    return 0


def cmd_export(
    root: Path,
    subrepo: str,
    out_dir: Path,
    cli_pins: dict[str, str],
    split_deps: bool,
    no_git: bool,
) -> int:
    if subrepo not in SUBREPO_MAP:
        print(f"error: unknown subrepo '{subrepo}'. Valid: {', '.join(SUBREPO_MAP)}", file=sys.stderr)
        return 2
    spec = SUBREPO_MAP[subrepo]
    sub_dir = root / subrepo
    if out_dir.exists():
        print(f"error: output directory '{out_dir}' already exists; pass a fresh path", file=sys.stderr)
        return 2

    crate_owners = load_crate_owner_map(root)
    pins = resolve_dep_pins(root, spec, cli_pins, split_deps=split_deps)
    for dep in spec.deps:
        if spec.kind == "rust" and dep not in pins:
            print(
                f"error: no target SHA known for dependency '{dep}'; pass --pin {dep}=<sha>",
                file=sys.stderr,
            )
            return 1
    lean_refs = find_cross_subrepo_lean_requires(root, subrepo)
    for owner in sorted({r.owner for r in lean_refs if r.owner not in pins}):
        print(f"error: no target SHA known for Lean require on '{owner}'; pass --pin {owner}=<sha>", file=sys.stderr)
        return 1

    out_dir.parent.mkdir(parents=True, exist_ok=True)

    if no_git:
        shutil.copytree(sub_dir, out_dir)
        split_sha = None
    else:
        split_sha = compute_subtree_split_sha(root, subrepo)
        subprocess.run(["git", "init", "-q", "-b", spec.upstream_branch, str(out_dir)], check=True)
        subprocess.run(["git", "-C", str(out_dir), "fetch", "-q", str(root), split_sha], check=True)
        subprocess.run(["git", "-C", str(out_dir), "reset", "-q", "--hard", "FETCH_HEAD"], check=True)

    rewritten_total = 0
    if spec.kind == "rust":
        standalone_src = out_dir / "Cargo.standalone.toml"
        root_cargo = out_dir / "Cargo.toml"
        if not standalone_src.exists():
            raise RuntimeError(f"Missing Cargo.standalone.toml inside exported {subrepo}")
        shutil.move(str(standalone_src), str(root_cargo))

        standalone_data = tomllib.loads(root_cargo.read_text(encoding="utf-8"))
        standalone_ws_deps = set(standalone_data.get("workspace", {}).get("dependencies", {}).keys())

        for manifest in sorted(out_dir.rglob("Cargo.toml")):
            ws_dep_set = set() if manifest == root_cargo else standalone_ws_deps
            rewritten_total += rewrite_manifest_for_standalone(
                manifest_path=manifest,
                subrepo=subrepo,
                crate_owners=crate_owners,
                dep_pins=pins,
                standalone_has_ws_dep=ws_dep_set,
                is_root_manifest=(manifest == root_cargo),
            )

    lean_rewritten = 0
    for lakefile in sorted({r.lakefile for r in lean_refs}):
        exported = out_dir / lakefile.relative_to(sub_dir)
        if not exported.exists():
            raise RuntimeError(f"{exported}: lakefile missing from export")
        moved = [LeanRequireRef(exported, r.name, r.raw_path, r.owner, r.sub_dir) for r in lean_refs if r.lakefile == lakefile]
        lean_rewritten += rewrite_lakefile_for_standalone(exported, moved, pins)

    print(f"Exported '{subrepo}' -> {out_dir}")
    if split_sha:
        print(f"  subtree split SHA: {split_sha}")
    if spec.kind == "rust":
        print("  restored Cargo.standalone.toml -> Cargo.toml")
        print(f"  rewrote {rewritten_total} cross-subrepo dependency entries to pinned git revisions")
        for dep in spec.deps:
            if dep in pins:
                print(f"    {dep}: {SUBREPO_MAP[dep].upstream_repo} @ {pins[dep][:12]}")
    if lean_refs:
        print(f"  rewrote {lean_rewritten} cross-subrepo Lean `path` requires to pinned git revisions")
    return 0


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description="Over-the-wall standalone release exporter for dregg-winter-workshop."
    )
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--list", action="store_true", help="List subrepos in topological release order")
    mode.add_argument(
        "--check",
        nargs="?",
        const="",
        metavar="SUBREPO",
        help="Verify standalone export readiness for SUBREPO (all subrepos if omitted)",
    )
    mode.add_argument("--export", metavar="SUBREPO", help="Export SUBREPO as a standalone repository")

    p.add_argument(
        "--out-dir",
        type=Path,
        help="Destination directory for --export (must not already exist)",
    )
    p.add_argument(
        "--pin",
        action="append",
        default=[],
        metavar="DEP=SHA",
        help="Override upstream revision pin for a dependency subrepo (repeatable)",
    )
    p.add_argument(
        "--split-deps",
        action="store_true",
        help="Compute fresh `git subtree split` SHAs for upstream dependencies instead of last recorded base",
    )
    p.add_argument(
        "--no-git",
        action="store_true",
        help="Export working-tree files only without running `git subtree split`",
    )
    return p


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    root = workshop_root()
    try:
        cli_pins = parse_pins(args.pin)
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    if args.list:
        return cmd_list(root)
    if args.check is not None:
        if args.check:
            return cmd_check(root, args.check, cli_pins)
        result = 0
        for spec in SUBREPOS:
            result |= cmd_check(root, spec.name, cli_pins)
        return result
    if args.export:
        if not args.out_dir:
            print("error: --export requires --out-dir <dir>", file=sys.stderr)
            return 2
        return cmd_export(
            root=root,
            subrepo=args.export,
            out_dir=args.out_dir,
            cli_pins=cli_pins,
            split_deps=args.split_deps,
            no_git=args.no_git,
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
