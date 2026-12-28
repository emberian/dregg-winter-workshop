#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Content-addressed emission for scripts/emit-all. Run at the source root."""
import argparse
import contextlib
import concurrent.futures
import fcntl
import functools
import graphlib
import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib
import zipfile
import zlib
import threading

from registries import ARTIFACTS, sync_ignores, workspace

SCRIPTS = Path(__file__).resolve().parent
ROOT = Path(os.environ.get("EMIT_SOURCE_ROOT", SCRIPTS.parent)).resolve()
STATE = ROOT / "target/emit-all"
RECEIPT = STATE / "inputs.json"
STORE = Path(os.environ.get("EMIT_STORE", Path.home() / ".cache/dww/emission-v1")).absolute()
REMOTE = os.environ.get("EMIT_REMOTE")
PLATFORM = (platform.system(), platform.machine())
CONFIG = ["lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain"]


def say(line):
    print(f"emit-all: {line}", flush=True)


def encode(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":")).encode()


def digest(x):
    return hashlib.sha256(encode(x)).hexdigest()


def sha(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def relative(p):
    path = Path(p)
    if path.is_absolute() or ".." in path.parts or not path.parts or path.as_posix() != p.rstrip("/"):
        raise ValueError(f"invalid artifact path {p!r}")
    return path


def read_record(path):
    try:
        value, checksum = json.loads(path.read_bytes())
        if isinstance(value, dict) and checksum == digest(value):
            return value
    except (ValueError, TypeError, OSError):
        pass
    return {}


def write_record(path, data):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        f.write(encode([data, digest(data)]))
    os.replace(f.name, path)


# The program hash is Lake's. A receipt lets an unbuilt snapshot use that hash
# only while the source files Lake linked are byte-identical to the producer's.
# Never take a .hash left by a previous (possibly failed) build as a fresh build.
@functools.cache
def source(p):
    return sha(p) if Path(p).is_file() else None


def sources(files):
    return digest([(p, source(p)) for p in sorted(files)])


def own(files):
    """Without the sources of Lake packages, which lake-manifest.json pins and only a machine that builds Lean has."""
    return sources(p for p in files if "/.lake/packages/" not in p)


def unchanged(r):
    if r.get("platform") != list(PLATFORM) or not r.get("files"):
        return False
    if sources(r["files"]) == r["inputs"]:
        return True
    packages = {p.partition("/.lake/packages/")[0] + "/.lake/packages" for p in r["files"] if "/.lake/packages/" in p}
    return bool(packages) and not any(Path(p).exists() for p in packages) and own(r["files"]) == r.get("own")


def lake_record(project, target):
    binary = Path(project) / ".lake/build/bin" / target
    if "/" in target:
        package, exe = target.split("/", 1)
        binary = Path(project) / ".lake/packages" / package / ".lake/build/bin" / exe
    if not binary.is_file():
        raise RuntimeError(f"no executable after lake build {target} in {project}")
    try:
        trace = json.loads(Path(f"{binary}.trace").read_bytes())
        output = trace["outputs"]
        if not re.fullmatch("[0-9a-f]{16}", str(output)) or Path(f"{binary}.hash").read_text().strip() != output:
            raise ValueError("no matching executable hash")
        identity = [trace["depHash"], output]
    except (ValueError, KeyError, OSError):
        # Other Lake versions may not carry an executable trace. Hash the
        # executable itself, and ask Lake again next time.
        return dict(artifact=sha(binary))
    files = set()
    projects = {project}
    # Lake writes the executable root's object under build/ir even when
    # lean_exe.srcDir puts that source outside the package directory.
    config = Path(project) / "lakefile.toml"
    roots = {}
    if config.is_file():
        for exe in tomllib.loads(config.read_text()).get("lean_exe", []):
            if exe.get("name") == target and exe.get("srcDir"):
                roots[exe.get("root", target).replace(".", "/")] = exe["srcDir"]
    # Lake 4.37.1, Build/Executable.lean and Build/Common.lean. A fetched
    # (synthetic) trace omits inputs, so cannot attest to a source inventory.
    objects = re.findall(r'"([^"]+?)/\.lake/build/ir/([^"]+)\.c\.o(?:\.export)?"', json.dumps(trace.get("inputs")))
    for base, module in objects:
        try:
            proj = str(Path(base).resolve().relative_to(ROOT))
        except ValueError:
            return dict(artifact=identity)
        folder = roots.get(module, ".") if proj == project else "."
        try:
            name = str((Path(proj) / folder / f"{module}.lean").resolve().relative_to(ROOT))
        except ValueError:
            return dict(artifact=identity)
        if not Path(name).is_file():
            return dict(artifact=identity)
        files.add(name)
        projects.add(proj)
    if not files or trace.get("synthetic"):
        return dict(artifact=identity)
    files.update(f"{p}/{cfg}" for p in projects for cfg in CONFIG)
    return dict(artifact=identity, files=sorted(files), inputs=sources(files), own=own(files), platform=list(PLATFORM))


def executables(job):
    if job["kind"] == "lean":
        return [(job["dir"], job["target"])]
    calls = re.findall(r"(?:cd ([^\s;]+)(?: &&|;) )?lake build -q ((?:[\w/-]+ ?)+)", job["command"])
    return [(os.path.normpath(Path(job["dir"]) / (d or ".")), e) for d, names in calls for e in names.split()]


def batch_timeout(batch, maximum=45 * 60):
    """Bound a project or one producer in the Linux integrator. GNU timeout owns the
    process group so a stuck Lake or Cargo child cannot outlive its job."""
    if not batch or sys.platform != "linux":
        return []
    seconds = min(maximum, max(1, int(os.getenv("EMIT_BATCH_SECONDS", maximum))))
    return ["timeout", "-k", "10", str(seconds)]


def lake_call(d, args, remaining, maximum=45 * 60, **kwargs):
    """Spend one batch budget per project, including failure probes and lazy
    builds on cache misses. Only count time actually spent running Lake."""
    prefix = []
    if remaining is not None:
        seconds = remaining.setdefault(d, min(45 * 60, max(1, int(os.getenv("EMIT_BATCH_SECONDS", 45 * 60)))))
        if seconds < 0.01:
            return 124
        prefix = batch_timeout(True, min(maximum, seconds))
    start = time.monotonic()
    try:
        return subprocess.call([*prefix, "lake", "build", *args], cwd=d, env=lake_env(), **kwargs)
    finally:
        if remaining is not None:
            remaining[d] -= time.monotonic() - start


def build(jobs, old, logs, opts, broken, remaining):
    records, pending, checked = {}, {}, set()
    for j in jobs.values():
        for d, exe in executables(j):
            k = f"{d}:{exe}"
            r = old.get(k, {})
            # A receipt is useful for a hit. If we actually need to run
            # something we always ask Lake to validate or build it first.
            if not opts.check and unchanged(r):
                records[k] = r if "own" in r else r | {"own": own(r["files"])}
            else:
                pending.setdefault(d, set()).add(exe)
    if not opts.no_build:
        for d, names in pending.items():
            try:
                compile_exes(d, sorted(names), logs, remaining)
            except RuntimeError as e:
                if not opts.batch:
                    raise
                say(str(e))
                # A failed project build may still have built other executables.
                # Lake alone decides which ones are usable, never file existence.
                for exe in sorted(names):
                    if lake_call(d, ["--no-build", "-q", exe], remaining, 120,
                                 stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL):
                        broken.add((d, exe))
            for exe in names:
                if (d, exe) not in broken:
                    ident = f"{d}:{exe}"
                    records[ident] = lake_record(d, exe)
                    checked.add(ident)
    # Upgrading a receipt with the local source digest also creates a
    # new dict. Only Lake can tell us an executable was actually built.
    return records, checked


def lake_env():
    """A landing sets GIT_INDEX_FILE to the candidate's index. Lake checks out the packages of a project with Git, and with that index Git took every file
    of trjitt for an untracked one and refused each change of its pin ("external command 'git' exited with code 1", 2026-12-27)."""
    return {k: v for k, v in os.environ.items() if k not in {"GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_COMMON_DIR"}}


def compile_exes(d, names, logs, remaining):
    log = logs / (d.replace("/", "_") + ".build")
    say(f"lake build {' '.join(names)} in {d}")
    with log.open("ab") as f:
        rc = lake_call(d, ["--log-level=error", *names], remaining, stdout=f, stderr=subprocess.STDOUT)
    if rc:
        reason = "timed out" if rc == 124 else "failed"
        raise RuntimeError(f"lake build {reason} in {d} (log {log})\n{log.read_text(errors='replace')[-1500:]}")


@functools.cache
def tree(path):
    p = Path(path)
    if p.is_file():
        return sha(p)
    if not p.is_dir():
        raise FileNotFoundError(path)
    return sources(str(x) for x in p.rglob("*") if x.is_file())


@functools.cache
def rust_inputs(d):
    """Workspace path dependencies are resolved by check-artifacts, including dev builds.
    Generated includes enter separately through the producer edges."""
    root = Path(d)
    files = {"Cargo.lock", "Cargo.toml", "rust-toolchain.toml", ".cargo/config.toml"}
    for parent in (root, *root.parents):
        for name in ("Cargo.toml", "Cargo.lock", "rust-toolchain.toml", ".cargo/config.toml", ".cargo/config"):
            files.add(str(parent / name))
    for base, dirs, names in os.walk(root):
        dirs[:] = [x for x in dirs if x not in (".git", ".lake", "target", "node_modules", "artifacts", "tests", "benches")]
        for name in names:
            p = Path(base) / name
            if name.endswith((".rs", ".c", ".cpp", ".h", ".S", ".ld", ".toml", ".comp", ".glsl")):
                files.add(str(p))
    # lean-c-link inputs named by build.rs live outside the Cargo package.
    script = root / "build.rs"
    if script.exists():
        code = script.read_text()
        projects = [Path(os.path.normpath(root / base)).parent
                    for base in re.findall(r'join\("([\w./-]+/lean)"\)', code)]
        for path in re.findall(r'"([\w./-]+\.lean)"', code):
            for parent in [*projects, *root.parents]:
                if (parent / "lean" / path).exists():
                    files.update([str(parent / "lean" / path), str(parent / "lean/lean-toolchain")])
                    break
            else:
                raise ValueError(f"cannot resolve {path} in {script}")
        if "PanZk/Native/" in code:
            files.update(str(p) for p in Path("panzk/lean/PanZk/Native").rglob("*.lean"))
    return sources(files)


# Arbitrary shell is not a dependency declaration. Only the reviewed command
# forms in this manifest participate. A changed shell program needs a review
# of its reads before it is eligible again.
COMMANDS = {
    "panzk/recorded-directory-children": "c5996ef17868b215ccab2e71",
    "panzk/verifier-directory-children": "4c9546c65518e9744337e98f",
    "panzk/recorded-directory": "603136ac35f3d14932bbef7a",
    "panzk/recorded-lob-personal": "b8fd124cf40508dd3553ec72",
    "panzk/recorded-venue-feeds": "06bb92ca5653b8687ee3f394",
    "panzk/recorded-general-venues": "6fa9141262cf9e5e5c2fb8c0",
    "panzk/verifier-directory": "069bf7b3ad39d8d59ca04a07",
    "panzk/verifier-lob-personal": "bd80fd228795507bec9b6013",
    "panzk/verifier-venue-feeds": "ceb13d308ff910a45b02f9b0",
    "panzk/verifier-general-venues": "7062d1875578aeb9cd184b84",
    "panzk/zklean-slbc-upgrade": "10a6ab548a3423e94bde5de2",
    "panzk/verifier-wallet-authority": "fb60777e26fcefcc9f5e80cb",
    "panzk/recorded-wallet-authority": "9bb73fda1a56d1bd77b07320",
    "dregg/weth-transfer-lean": "8d9249e781d3a97db767ad79",
    "panzk/passkey-wasm": "35ea066d11edc0265aa8f148",
    "panzk/zolean-genesis": "fa2d6ef9a5dd4be6b0deee7d",
    "panzk/zklean-upgrade": "783e7e3f5c78a9e121b9aac4",
    "panzk/zklean-agile": "e2d99e9d04b2b7713c3f8469",
    "panzk/zklean-vaultfloor": "3592f7dfa6294b7a96874fc2",
    "panzk/zklean-word-ratchet": "96e41739c419a8ee795a35fc",
    "panzk/zklean-vkrefine": "291a6675fdc79e0eb406c9ba",
    "panzk/recorded-children": "cd6c12b8718df3cf1f49d466",
    "panzk/recorded-rooms": "d1ceb87b22642177b55a2468",
    "panzk/recorded-custody": "73cdb180bde5a13f79195ede",
    "panzk/recorded-fold": "31538781294037f33db82e24",
    "panzk/verifier-fold": "f16a3d42a63eb077b7ce4b62",
    "panzk/recorded-hiding": "c49b2452a89bac982c8a999d",
    "panzk/verifier-hiding": "412cab27b447ab003559a490",
    "panzk/recorded-320": "f6ccac0b8afaa39e63670372",
    "panzk/verifier320": "d39bbe1265b45d111051ceac",
    "panzk/fold-keys": "20c4a414dee7aedc78a87e7a",
    "panzk/transparent-q22": "af133c5799d0d3568b854662",
    "panzk/transparent-static-reads": "57d6514351fb5a731f08df0a",
    "panzk/recorded-orders": "db9c1f6be74fece4d1340f52",
    "panzk/verifier-orders": "5b9cb888357c9bed009bfb8b",
    "panzk/recorded-contract": "7bfcc9f7a9401b04f9ed9899",
    "panzk/verifier-contract": "ac13fbbffe6be6cd35129f5a",
    "panzk/recorded-sbpf-evidence": "1f4777f51021289a446fbf7a",
    "panzk/verifier-sbpf-evidence": "3cb2e33b34c8448c260d3a2c",
    "panzk/solana-squared-root": "f7964b9e08755972592cc640",
    "panzk/recorded-root": "bc6911a8ef54cab806d3f4eb",
    "panzk/solana-squared-l1-root": "b64758e9e3e2898a20434168",
    "panzk/solana-squared-root-key": "e410d6ae86e866b66a553c4c",
    "panzk/solana-squared-l1": "1c6421549c68bd3361fffe4e",
    "panzk/passkey-vectors": "af78c7487039ebc25264d322",
    "dsig/leaf-buyer-leg": "e266fd17ab1b3c72bf20720d",
    "dsig/keccak-gkr-verdicts": "226f0030de51b01701e08aa3",
    "dsig/batch-rows": "c6da282dcd0bc6ea3f283151",
    "dregg/zku1-sub-kat": "19f644475ab6ab04b954c2ba",
    "dregg/evm-jsp2-fixtures": "2ba7def8bf9f8f7418a4b1f0",
    "dregg/evm-whir-fixtures": "f61eeef4d6f65080614f1120",
    "dregg/flappy-wasm": "2f6b1716591781d3f5661b15",
    "dregg/hfhss-wire-wasm": "538dfb69863199e6b8021f0b",
    "solift/last-proof": "258110c21b965cef5d03807e",
    "consensus/quorum-fixture": "7bea92556a5c2106b13bbacf",
    "hfhss/wire-wasm": "0ac76b339229775f08199c18",
    "dragons/studio-wasm": "2356b2d64abc1e6144991708",
    "dregg/weth-transfer-rs-sbf": "0d9535dd6fb3e1276e2b83ac",
    "dregg/voice-cell-rs-sbf": "811d7dc157230d35fbaf6cd7",
    "panzk/crossing-counter-sbf": "03012e0fd9b1ae4366e17880",
    "dregg/voice-cell-lean": "2f5905823577ebdcd0bc2903",
    "solift/cells": "8b2497677ffebfff5229d8ed",
    "solift/cpi-join-verdicts": "b522471b406193c52e119f28",
    "solift/sbpf-cfg": "4c5a31c2a31b61f118fef5f7",
    "rvlift/guests": "5b6cc950eefd162de8780bdb",
    "rvlift/cfg-guest": "f8a204987ee936db4d713423",
}


@functools.cache
def rust_versions():
    return [subprocess.check_output([tool, "-vV"], timeout=10, text=True) for tool in ("rustc", "cargo")]


def review_fingerprint(job):
    """Existing command pins retain their format. A fragment's annotation
    binds the whole row, including the input jobs and declared outputs."""
    fields = job["row"][2:5] if job["name"] in COMMANDS else job["row"]
    return hashlib.sha256("\t".join(fields).encode()).hexdigest()[:24]


def reviewed_command(job):
    """Allow only the reviewed shell and its declared input families.
    The complete row, including every selector, still enters the job key."""
    name = job["name"]
    d, target, args = job["row"][2:5]
    if name == "panzk/recorded-shapes":
        prefix = "-- @OUT@/panzk/crates/panzk-zkvm/artifacts "
        if (d != "." or target != "cargo run --locked -q --profile test -p panzk-zkvm --example record_shapes"
                or not args.startswith(prefix)):
            return False
        selectors = set(args[len(prefix):].split(" "))
        if not selectors <= {"fp", "verifier", "legs", "general-ladder", "general-dealer", "general-gauge", "root-clearing"}:
            return False
        return ("root-clearing" not in selectors or "panzk/root-clearing-book" in job["deps"]) and (
            not any(s.startswith("general-") for s in selectors) or "panzk/general-venue" in job["deps"])
    if name == "panzk/verifier":
        prefix = """sh -c 'lake build -q panzk-verifier-emit && .lake/build/bin/panzk-verifier-emit "$1" """
        return bool(d == "panzk/lean" and args == "@OUT@/panzk/crates/panzk-zkvm/artifacts/sem_vm/verifier"
                    and "panzk/recorded-shapes" in job["deps"] and target.startswith(prefix)
                    and re.fullmatch(r'''"\$1/[A-Za-z0-9_-]+"(?: "\$1/[A-Za-z0-9_-]+")*' emit''', target[len(prefix):]))
    # A new job can carry its reviewed fingerprint with its declaration.
    # No annotation may override the established checks above or COMMANDS.
    return COMMANDS.get(name, job.get("reviewed")) == review_fingerprint(job)


def key(job, records, results, graph):
    name, cmd = job["name"], job["command"]
    inputs = [1, PLATFORM, job["row"]]
    for d, e in executables(job):
        record = records[f"{d}:{e}"]
        inputs.append(record["artifact"])
        if "zklean" in name or "zolean" in name:
            # These executables import environments at runtime. Two proofs can
            # compile to exactly the same native code.
            if "inputs" not in record:
                raise ValueError("no Lake source inventory for runtime imports")
            inputs.append(record["inputs"])
    for path in sorted(set(re.findall(r"@SRC@/([\w./+-]+)", cmd)) - {"target"}):
        if job["target"] == "zklean-bench-export" and re.search(
                r"(?m)^\s*(?:(?:public|meta)\s+)*import\s", Path(path).read_text()):
            raise ValueError("benchmark imports modules at runtime")
        inputs.append([path, tree(path)])
    # Include transitive feeds too: a consumer can read a grandparent under @OUT@.
    inputs.extend((n, digest(results[n])) for n in sorted(job["before"]))
    if "gzip" in cmd:
        inputs.append(source(shutil.which("gzip") or "gzip"))
    if job["kind"] == "cmd":
        if not reviewed_command(job):
            raise ValueError("unlisted shell or runtime inputs")
        if name == "panzk/zolean-genesis":
            prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=job["dir"], text=True).strip())
            inputs += [sha("scripts/zolean-genesis.sh"), sha(prefix / "bin/con-ron"), sha(prefix / "bin/nanoda_bin")]
        if name == "panzk/passkey-wasm":
            script = sha("panzk/scripts/build_passkey_wasm.sh")
            if script != "199cc9fa24b4e217b75366ae848c630157f4b6c80fcaad11176445ba4822cfaf":
                raise ValueError("review the new passkey wasm build script inputs")
            inputs.append(script)
        if "cargo" in cmd or name == "panzk/passkey-wasm":
            dirs = graph[name]["dirs"]
            if not dirs:
                raise ValueError("unresolved Cargo roots")
            if graph[name]["missing"]:
                raise ValueError("unresolved inputs: " + str(graph[name]["missing"][:3]))
            inputs.append(rust_versions())
            inputs.extend((d, rust_inputs(d)) for d in dirs)
            inputs.extend((p, tree(p)) for p in graph[name]["includes"])
            inputs.append([os.getenv(k) for k in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_BUILD_TARGET")])
            if "riscv-rustc" in cmd:
                inputs.append(sha("scripts/riscv-rustc"))
            if "cargo-build-sbf" in cmd:
                inputs.append(subprocess.check_output(["cargo-build-sbf", "--version"], timeout=10).decode())
            if re.search(r"cargo (?:\+\S+ )?(?:test|bench)\b", cmd):
                roots = re.findall(r"(?:-p|--package) +([\w-]+)", cmd)
                selected = [d for d in dirs if tomllib.loads((Path(d) / "Cargo.toml").read_text()).get("package", {}).get("name") in roots]
                if not roots or len(selected) != len(set(roots)):
                    raise ValueError("unresolved test inputs")
                for d in selected:
                    for sub in ("tests", "benches", "src"):
                        inputs.append(sources(str(p) for p in (Path(d) / sub).rglob("*") if p.is_file()))
    return digest(inputs)


def jobs_of(manifest):
    jobs, owners = {}, {}
    previous = None
    for line in manifest.splitlines():
        if line.startswith("# reviewed-command\t"):
            _, name, fingerprint = line.split("\t")
            if name != previous or jobs[name]["kind"] != "cmd" or not re.fullmatch("[0-9a-f]{24}", fingerprint):
                raise ValueError(f"invalid command review for {name}")
            jobs[name]["reviewed"] = fingerprint
        previous = None
        if not line.strip() or line.startswith(("#", "name\t")):
            continue
        name, kind, d, target, args, outs, cap, after = row = line.split("\t")
        if name in jobs or kind not in ("lean", "cmd") or not outs.split():
            raise ValueError(f"invalid job {name}")
        for o in outs.split():
            relative(o)
            if o in owners:
                raise ValueError(f"duplicate output {o}: {owners[o]} and {name}")
            owners[o] = name
        jobs[name] = dict(name=name, kind=kind, dir=d, target=target, args=args, row=row,
                          command=f"{target} {args}", outputs=outs.split(), cap=int(cap),
                          deps=set(after.split(",")) - {"-"})
        previous = name
    return jobs


def manifest_text():
    override = os.getenv("EMIT_MANIFEST")
    return Path(override).read_text() if override else workspace(ROOT, ARTIFACTS)


def selection(opts, jobs=None, manifest=None):
    if manifest is None:
        manifest = manifest_text()
    if jobs is None:
        jobs = jobs_of(manifest)
    graph, crates = {}, {}
    for j in jobs.values():
        j["feeds"] = j["deps"].copy()
    if opts.crates or opts.run or opts.tests or any(j["kind"] == "cmd" for j in jobs.values()):
        data = json.loads(subprocess.check_output(
            [sys.executable, SCRIPTS / "check-artifacts", "--emit-graph",
             *(["--test-targets"] if getattr(opts, "test_targets", False) else [])],
            input=manifest.encode(), env=os.environ | {"EMIT_MANIFEST": "/dev/stdin"}))
        graph, crates = data["jobs"], data["crates"]
        for n, g in graph.items():
            jobs[n]["deps"].update(g["needs"])
    selected = set()
    for s in opts.jobs:
        matches = {n for n in jobs if s in (n, n.partition("/")[0])}
        if not matches:
            raise ValueError(f"no job matches {s}")
        selected |= matches
    for c in set(opts.crates + opts.tests + opts.run):
        if c not in crates:
            raise ValueError(f"no crate {c}")
        missing = crates[c]["missing"] + (crates[c]["missing_tests"] if c in opts.tests else [])
        if missing:
            raise ValueError(f"{c} includes {missing[0]} but no job declares it")
        selected.update(crates[c]["build"])
        if c in opts.tests:
            selected.update(crates[c]["tests"])
        if c in opts.run:
            undeclared = set(crates[c]["run"]) - jobs.keys()
            if undeclared:
                cargo = Path(crates[c]["dir"]) / "Cargo.toml"
                path = os.getenv("EMIT_MANIFEST") or f"scripts/artifacts.d and {ARTIFACTS}"
                raise ValueError(f"{cargo} ({c}) requests runtime job {sorted(undeclared)[0]} "
                                 f"which {path} does not declare. Check that the crate and emission "
                                 "manifest come from compatible revisions.")
            selected.update(crates[c]["run"])
    if not (opts.jobs or opts.crates or opts.tests or opts.run):
        selected.update(jobs)
    order = list(graphlib.TopologicalSorter({n: j["deps"] for n, j in jobs.items()}).static_order())
    for n in order:
        if n not in jobs:
            raise ValueError(f"undeclared producer {n}")
        j = jobs[n]
        j["before"] = j["deps"].union(*(jobs[b]["before"] for b in j["deps"]))
        j["feeds"] = j["feeds"].union(*(jobs[b]["feeds"] for b in j["feeds"]))
    selected = selected.union(*(jobs[n]["before"] for n in selected))
    return {n: jobs[n] for n in order if n in selected}, graph


def valid_files(job, files):
    """No archive member outside its own declarations. Every output is required."""
    if not isinstance(files, dict):
        return False
    outputs = set(job["outputs"])
    directories = tuple(o for o in outputs if o.endswith("/"))
    for p, h in files.items():
        relative(p)
        if p not in outputs and not p.startswith(directories) or not re.fullmatch("[a-f0-9]{64}", h):
            return False
    return all(any(p.startswith(o) for p in files) if o.endswith("/") else o in files for o in outputs)


def inventory(job, out):
    files = {}
    for o in job["outputs"]:
        p = out / o
        for f in p.rglob("*") if o.endswith("/") else [p]:
            if f.is_symlink():
                raise ValueError(f"symlink output {f}")
            if f.is_file():
                files[str(f.relative_to(out))] = sha(f)
    if not valid_files(job, files):
        raise ValueError(f"missing declared output of {job['name']}")
    return files


def transfer(k, upload=False):
    """rsync writes a sibling then renames it. A network error is a miss."""
    if not REMOTE:
        return
    local, remote = str(STORE / k), f"{REMOTE.rstrip('/')}/{k}"
    pair = [local, remote] if upload else [remote, local]
    try:
        r = subprocess.run(["rsync", "--timeout=30", "--ignore-times", "--chmod=F644",
                            *(["-e", os.environ["EMIT_RSH"]] if os.getenv("EMIT_RSH") else []), *pair],
                           capture_output=True, timeout=90)
        if r.returncode and (upload or b"No such file" not in r.stderr):
            say(f"store transfer unavailable: {r.stderr.decode(errors='replace')[-200:]}")
    except (OSError, subprocess.TimeoutExpired) as e:
        say(f"store transfer unavailable: {e}")


def lookup(job, k, out):
    path = STORE / k
    if not path.exists():
        transfer(k)
    if not path.exists():
        return None
    try:
        with zipfile.ZipFile(path) as z:
            record = json.loads(z.read("index.json"))
            files = record["files"]
            if record["key"] != k or record["checksum"] != digest([k, files]) or not valid_files(job, files):
                raise ValueError("wrong key or inventory")
            if sorted(z.namelist()) != sorted(["index.json", *("files/" + p for p in files)]):
                raise ValueError("unexpected archive members")
            for p, expected in files.items():
                dest = out / p
                dest.parent.mkdir(parents=True, exist_ok=True)
                with z.open("files/" + p) as src, dest.open("xb") as dst:
                    shutil.copyfileobj(src, dst)
                if sha(dest) != expected:
                    raise ValueError(f"SHA-256 mismatch for {p}")
            return files
    except (OSError, KeyError, TypeError, ValueError, RuntimeError, EOFError, zipfile.BadZipFile, zlib.error) as e:
        say(f"corrupt entry {k} for {job['name']}: {e}, remaking")
        shutil.rmtree(out)
        out.mkdir()
        return None


def publish(k, out, files):
    try:
        with tempfile.NamedTemporaryFile(dir=STORE, delete=False) as tmp:
            with zipfile.ZipFile(tmp, "w", zipfile.ZIP_DEFLATED, compresslevel=1) as z:
                z.writestr("index.json", encode(dict(key=k, files=files, checksum=digest([k, files]))))
                for p in files:
                    z.write(out / p, "files/" + p)
        os.chmod(tmp.name, 0o644)
        os.replace(tmp.name, STORE / k)
        transfer(k, upload=True)
    except OSError as e:
        say(f"cache write failed: {e}")
        if "tmp" in locals():
            Path(tmp.name).unlink(missing_ok=True)


def install(out, files, opts):
    changed = 0
    for p, h in files.items():
        dest = ROOT / p
        if dest.is_symlink() or not dest.resolve().is_relative_to(ROOT):
            raise ValueError(f"invalid destination {p}")
        if dest.is_file():
            if sha(dest) == h:
                continue
            if opts.check and p.endswith(".gz"):
                with gzip.open(out / p) as a, gzip.open(dest) as b:
                    if hashlib.file_digest(a, "sha256").digest() == hashlib.file_digest(b, "sha256").digest():
                        continue
        if opts.check:
            print(f"{'DIFFERS' if dest.exists() else 'MISSING'}      {p}")
        else:
            dest.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile(dir=dest.parent, delete=False) as f:
                with (out / p).open("rb") as src:
                    shutil.copyfileobj(src, f)
            os.chmod(f.name, 0o644)
            os.replace(f.name, dest)
            print(f"installed    {p}")
        changed += 1
    return changed


def retire(job, before, files, opts, protected):
    """Only retire files we installed and still own. Nested outputs may have
    changed hands, and a directory can contain tracked files too."""
    prefixes = tuple(o for o in job["outputs"] if o.endswith("/"))
    removed = 0
    for p in sorted(set(before) - set(files)):
        if not p.startswith(prefixes) or p in protected:
            continue
        dest = ROOT / relative(p)
        if not dest.exists():
            continue
        if dest.is_symlink() or not dest.resolve().is_relative_to(ROOT) or sha(dest) != before[p]:
            raise ValueError(f"obsolete generated file has local changes: {p}")
        if opts.check:
            print(f"EXTRA        {p}")
        else:
            dest.unlink()
        removed += 1
    return removed


def execute(job, out, log, deps, batch=False):
    # Staging per producer is important. Several directory outputs surround
    # other jobs' outputs. A shared scratch tree makes their contents depend
    # on the order in which parallel jobs finish.
    for p, origin in deps.items():
        dest = out / p
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(origin / p, dest)
    for o in job["outputs"]:
        dest = out / o
        (dest if o.endswith("/") else dest.parent).mkdir(parents=True, exist_ok=True)
    cmd = job["command"]
    if job["kind"] == "lean":
        binary = ROOT / job["dir"] / ".lake/build/bin" / job["target"]
        cmd = f"lake env {shlex.quote(str(binary))} {job['args']}"
    elif job["target"] == "cargo-build-sbf":
        # The desk pins [build].rustc above the workspace. Let the Solana
        # toolchain choose its rustc for this child, including on a cold miss.
        cmd = "CARGO_BUILD_RUSTC=rustc " + cmd
    cmd = cmd.replace("@SRC@", str(ROOT)).replace("@OUT@", str(out))
    wrap = shlex.split(os.getenv("EMIT_WRAP", "").replace("{cap}", str(job["cap"])))
    with log.open("w") as f:
        print(f"+ {cmd}", file=f, flush=True)
        rc = subprocess.call([*batch_timeout(batch), *wrap, "bash", "-c", cmd], cwd=job["dir"], stdout=f, stderr=subprocess.STDOUT)
    if rc:
        raise RuntimeError(f"exit {rc} (log {log})\n{log.read_text(errors='replace')[-1200:]}")
    return inventory(job, out)


def available():
    if not Path("/proc/meminfo").exists():
        return int(subprocess.check_output(["sysctl", "-n", "hw.memsize"])) >> 30
    limit = int(re.search(r"MemTotal:\s+(\d+)", Path("/proc/meminfo").read_text())[1]) << 10
    for line in Path("/proc/self/cgroup").read_text().splitlines():
        if line.startswith("0::") and not os.getenv("EMIT_WRAP"):
            here = Path("/sys/fs/cgroup") / line[3:].lstrip("/")
            for p in (here, *here.parents):
                f = p / "memory.max"
                if f.exists() and (cap := f.read_text().strip()).isdigit():
                    limit = min(limit, int(cap))
    return max(1, limit >> 30)


def pool_cargo(stage):
    """Use the publisher's Cargo for the emitter process only.

    Both the version query and the actual job must see the same dispatcher.
    It selects the pinned rustc for the workspace and forwards standalone
    manifests, explicit targets and toolchains to rustup.
    """
    sys.dont_write_bytecode = True
    import integrator as I
    selected = I.uniting(ROOT, True)
    if not selected:
        return
    cargo, flags, rustc = selected
    wrapper = stage / "bin/cargo"
    wrapper.parent.mkdir()
    wrapper.write_text(I.EMIT_CARGO.format(src=ROOT, cargo=cargo + flags, rustc=rustc))
    wrapper.chmod(0o755)
    os.environ.setdefault("CARGO_TARGET_DIR", str(ROOT / "target"))
    os.environ["PATH"] = f"{wrapper.parent}:{os.environ['PATH']}"
    os.environ.update({k: v for k, v in I.BUILD_ENV.items() if k.startswith("CARGO_PROFILE_")})


def emit(opts, stage):
    report = os.environ.pop("EMIT_INPUT_REPORT", None)
    # The graph, retirement rules and receipt must all see the same rows,
    # even if another lane edits its fragment while these jobs run.
    manifest = manifest_text()
    all_jobs = jobs_of(manifest)
    jobs, graph = selection(opts, all_jobs, manifest)
    if not os.getenv("EMIT_MANIFEST") and not opts.check:
        sync_ignores(ROOT, manifest)
    if ROOT == Path("/w/dww") and os.getenv("EMIT_SOURCE_ROOT") and any(
            "cargo" in j["command"] or j["name"] == "panzk/passkey-wasm" for j in jobs.values()):
        pool_cargo(stage)
    logs = stage / "logs"
    logs.mkdir()
    old = read_record(RECEIPT)
    owners = {p: n for n, j in all_jobs.items() for p in j["outputs"]}
    broken, failed, deferred, staged = set(), set(), set(), {}
    # Main's own red: what failed in the integrator's pass, by the key of its inputs, and what waits on that ('' for a key). A workspace whose inputs
    # are the same does not run it again and goes on without it. Until 2026-12-27 one red recorder held the pool's base at one commit for two hours,
    # and a base that had it would have stopped every cargo there.
    known, red, keys = old.get("red", {}) if opts.workspace else {}, set(), {}
    remaining = {} if opts.batch else None
    records, checked = build(jobs, old.get("lake", {}), logs, opts, broken, remaining)
    results, entries = {}, {}
    building = threading.Lock()
    sbf = threading.Lock()
    fresh = opts.no_build or opts.check
    if not fresh:
        try:
            STORE.mkdir(parents=True, exist_ok=True)
        except OSError as e:
            say(f"store unavailable, generating locally: {e}")
            fresh = True

    def resolve(job):
        name = job["name"]
        started = time.monotonic()
        k = None
        if not fresh:
            try:
                k = key(job, records, results, graph)
                keys[name] = k
            except (ValueError, OSError, subprocess.SubprocessError) as e:
                say(f"uncached {name}: {e}")
        if k and known.get(name) == k:
            return "red", {}, 0
        prev = old.get("jobs", {}).get(name, {})
        # Cargo incorporates the absolute path of dependencies outside an
        # SBF crate's standalone workspace into their identities. A consumer
        # can request the publisher's build, but its own rebuild is distinct.
        origin = {}
        if k and job["target"] == "cargo-build-sbf":
            source_key = k
            origin["sbf_root"] = prev.get("sbf_root", str(ROOT))
            k = digest([source_key, origin])
        if k and prev.get("key") == k and valid_files(job, prev.get("files")) and all(
                (ROOT / p).is_file() and not (ROOT / p).is_symlink() and sha(ROOT / p) == h
                for p, h in prev["files"].items()):
            return "kept", prev, 0
        out = Path(tempfile.mkdtemp(dir=stage))
        files = lookup(job, k, out) if k else None
        if files is None and origin and origin["sbf_root"] != str(ROOT):
            origin["sbf_root"] = str(ROOT)
            k = digest([source_key, origin])
            files = lookup(job, k, out)
        verdict = "hit"
        if files is None:
            if name in opts.defer:
                return "defer", {}, 0
            if not opts.no_build:
                with building:
                    for d, exe in executables(job):
                        ident = f"{d}:{exe}"
                        if ident not in checked:
                            compile_exes(d, [exe], logs, remaining)
                            current = lake_record(d, exe)
                            records[ident] = current
                            checked.add(ident)
                    # A different producer may have linked a different binary
                    # for these sources. Never publish under its key.
                    if k and executables(job):
                        try:
                            k = key(job, records, results, graph)
                        except (ValueError, OSError, subprocess.SubprocessError) as e:
                            say(f"uncached {name}: {e}")
                            k = None
            feeds = {p: staged.get(n, ROOT) for n in job["feeds"] for p in results[n]}
            # Two SBF variants copy a binary from the same deploy directory.
            # Keep build and copy in a single critical section.
            with sbf if "cargo-build-sbf" in job["command"] else contextlib.nullcontext():
                files = execute(job, out, logs / (name.replace("/", "_") + ".log"), feeds, opts.batch)
            if k:
                publish(k, out, files)
            verdict = "ok"
        changes = install(out, files, opts)
        previous = prev.get("files", {})
        if any(o.endswith("/") for o in job["outputs"]):
            protected = {p for p in previous if owners.get(p, name) != name or
                         any(owners.get(str(d) + "/", name) != name for d in Path(p).parents)}
            changes += retire(job, previous, files, opts, protected)
        if opts.check:
            # A comparison reads the newly generated inputs, even if the
            # corresponding file in the workspace is absent or different.
            staged[name] = out
        elif not opts.keep:
            shutil.rmtree(out)
        say(f"{verdict}   {name} ({time.monotonic()-started:.2f} s)")
        return verdict, dict(key=k, files=files, **origin), changes

    pending, running = dict(jobs), {}
    changed, kept, ran, hits = 0, 0, 0, 0
    mem = available()
    with concurrent.futures.ThreadPoolExecutor(max_workers=opts.j) as pool:
        while pending or running:
            used = sum(jobs[n]["cap"] for n in running.values())
            for n, j in list(pending.items()):
                if len(running) >= opts.j:
                    break
                if j["deps"] & failed or broken.intersection(executables(j)):
                    say(f"FAIL {n} (prerequisite failed)")
                    failed.add(n)
                    del pending[n]
                    continue
                if j["deps"] & red:
                    red.add(n)
                    del pending[n]
                    continue
                if j["deps"] & deferred:
                    deferred.add(n)
                    del pending[n]
                    continue
                if not j["deps"] <= results.keys() or running and used + j["cap"] > mem:
                    continue
                running[pool.submit(resolve, j)] = n
                del pending[n]
                used += j["cap"]
            done, _ = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
            for future in done:
                n = running.pop(future)
                try:
                    verdict, record, changes = future.result()
                except Exception as e:
                    say(f"FAIL {n} (log directory {logs})")
                    if not opts.batch:
                        raise
                    say(str(e))
                    failed.add(n)
                    continue
                if verdict == "defer":
                    deferred.add(n)
                    continue
                if verdict == "red":
                    red.add(n)
                    continue
                entries[n] = record
                results[n] = record["files"]
                changed += changes
                kept += verdict == "kept"
                hits += verdict == "hit"
                ran += verdict == "ok"
    if not (opts.no_build or opts.check):
        # Keep ownership for the next directory reconciliation. A failed
        # or deferred producer has no usable key in this generation.
        previous = {k: (v | {"key": None} if k in failed | deferred else v)
                    for k, v in old.get("jobs", {}).items()}
        # A failure without a key (a program that does not build, inputs that are not known) is not told to others as main's.
        reds = {n: v for n, v in old.get("red", {}).items() if n in all_jobs and n not in entries}
        if opts.batch:
            reds = {n: v for n, v in reds.items() if n not in jobs}
            for n in jobs:                               # in the order of what they wait on
                if n in failed and (keys.get(n) or jobs[n]["deps"] & reds.keys()):
                    reds[n] = "" if jobs[n]["deps"] & failed else keys[n]
        write_record(RECEIPT, dict(manifest=hashlib.sha256(manifest.encode()).hexdigest(),
                                   jobs=previous | entries, lake=old.get("lake", {}) | records, **({"red": reds} if reds else {})))
        if opts.batch:
            write_record(STATE / "pass.json", dict(sha=sha(RECEIPT), completed=sorted(entries),
                                                   failed=sorted(failed), deferred=sorted(deferred)))
    # Only this pass's verified files, never other jobs from the receipt.
    # No comparison for an unknown reader, a producer with an unknown key,
    # a partial selection, or a workspace with no declared artifact inputs.
    if (opts.workspace and report
            and (opts.crates or opts.run or opts.tests) and jobs and entries.keys() == jobs.keys()
            and all(record.get("key") for record in entries.values())):
        with Path(report).open("x") as f:
            f.write(digest(results))
    if red:
        say(f"RED ON MAIN, not run here: {', '.join(sorted(red))}. Their files are older ones or absent, and a test that reads them says nothing of your change")
    say(f"{ran} ran, {hits} restored, {kept} verified in place, {changed} {'different' if opts.check else 'installed'}")
    return int(bool(failed) or opts.check and changed != 0)


def cargo_selection(args):
    args = args[:args.index("--")] if "--" in args else args
    commands = {"check", "build", "test", "bench", "run", "rustc", "clippy", "doc", "rustdoc",
                "b", "c", "t", "r", "nextest", "build-sbf"}
    if not commands.intersection(args) or "--help" in args or "-h" in args:
        return None
    crates, manifest, i = [], None, 0
    while i < len(args):
        arg = args[i]
        if arg in ("-p", "--package", "--manifest-path"):
            i += 1
            if arg == "--manifest-path":
                manifest = Path(args[i]).resolve()
            else:
                crates.append(args[i])
        elif arg.startswith("--manifest-path="):
            manifest = Path(arg.partition("=")[2]).resolve()
        elif arg.startswith("--package=") or arg.startswith("-p") and len(arg) > 2:
            crates.append(arg.partition("=")[2] if arg.startswith("--") else arg[2:])
        i += 1
    if manifest is None:
        manifest = next((d / "Cargo.toml" for d in (Path.cwd(), *Path.cwd().parents) if (d / "Cargo.toml").is_file()), None)
    if not manifest or not manifest.is_relative_to(ROOT):
        return None
    if not crates:
        package = tomllib.loads(manifest.read_text()).get("package")
        if package:
            crates.append(package["name"])
    if "--workspace" in args or "--all" in args or not crates:
        return []
    tests = any(a in {"test", "t", "bench", "nextest", "--all-targets", "--tests", "--examples", "--benches"} or
                a.partition("=")[0] in {"--test", "--bench", "--example"} for a in args)
    run = tests or any(a in ("run", "r") for a in args)
    # An explicit test selection omits examples. The default cargo test
    # compiles them, as do broad and mixed target selectors.
    flags = {a.partition("=")[0] for a in args}
    focused = (tests and flags.intersection({"test", "t", "check", "c", "build", "b"})
               and flags.intersection({"--lib", "--test"})
               and not flags.intersection({"nextest", "--all-targets", "--tests", "--example", "--examples", "--benches"}))
    selection = ["--test-targets"] if focused else []
    return selection + [token for c in crates for flag in (["--tests-for"] if tests else []) + (["--run"] if run else ["--for"])
            for token in (flag, c.split("@")[0])]


def generator_env():
    """The caller's environment without what it asks of its own build.

    Generators run on this machine under the pinned compiler. A wasm build's
    flags, target or panic strategy would stop them or give them other keys.
    """
    env = {k: v for k, v in os.environ.items()
           if k not in {"RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_BUILD_RUSTFLAGS", "CARGO_BUILD_TARGET"}
           and not re.fullmatch(r"CARGO_PROFILE_\w+_PANIC|CARGO_TARGET_\w+_RUSTFLAGS", k)}
    # A private directory under target/ holds none of the generators built here.
    own = env.get("CARGO_TARGET_DIR")
    if own and (ROOT / "target") in Path(own).resolve().parents:
        env["CARGO_TARGET_DIR"] = str(ROOT / "target")
    return env


def guard(args, argv, report=None):
    try:
        selection_ = cargo_selection(args)
        if selection_ is not None:
            cmd = ["bash", str(SCRIPTS / "emit-all"), "--workspace", *selection_]
            limit = os.getenv("EMIT_LIMIT", "120")
            env = generator_env()
            if report:
                env["EMIT_INPUT_REPORT"] = str(report)
            rc = subprocess.call(["timeout", "-k", "5", limit, *cmd], cwd=ROOT, env=env, stdout=sys.stderr)
            if rc:
                raise RuntimeError(f"generation exceeded {limit}s" if rc in (124, 137) else f"generation failed (exit {rc})")
    except (OSError, ValueError, IndexError, RuntimeError) as e:
        reason = f"emission unavailable: {e}. Cargo did not run."
        print(reason, file=sys.stderr)
        if os.getenv("EMIT_BLOCKED"):
            Path(os.environ["EMIT_BLOCKED"]).write_text(reason)
        return 2
    if os.getenv("EMIT_BLOCKED") and os.environ.get("EMIT_DIRECT") == "1":
        Path(os.environ["EMIT_BLOCKED"]).unlink(missing_ok=True)
    if report:
        return 0
    os.execvp(argv[0], argv)


def change_cargo(args, previous):
    """Run a pool job or retain the preceding green after its normal guard.
    Only change.py supplies previous, after checking command and sources.
    """
    STATE.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=STATE) as d:
        report = Path(d) / "inputs"
        status = guard(args, None, report)
        if status:
            return status
        current = report.read_text() if report.is_file() else ""
    # Exactly one control line, including on an unknown selection. The
    # reader rejects duplicates, even if a child prints a matching line.
    key = digest([args, current]) if re.fullmatch(r"[0-9a-f]{64}", current) else "-"
    reuse = previous == key and key != "-"
    print(f"change: cargo inputs {'reuse' if reuse else 'run'} {key}", flush=True)
    if reuse:
        return 0
    os.execvp("cargo", ["cargo", *args])


def verify(expected):
    """Check every installed file against the inventory pinned by the publisher."""
    os.chdir(ROOT)
    manifest = workspace(ROOT, ARTIFACTS)
    receipt = read_record(RECEIPT)
    if not receipt or sha(RECEIPT) != expected or receipt.get("manifest") != hashlib.sha256(manifest.encode()).hexdigest():
        sys.exit("emit-all: inventory or manifest differs from the published generation")
    for n, job in jobs_of(manifest).items():
        if n in receipt.get("red", {}):                  # named as main's own red, with whatever files it had
            continue
        files = receipt.get("jobs", {}).get(n, {}).get("files", {})
        if not valid_files(job, files):
            sys.exit(f"emit-all: incomplete inventory for {n}")
        for path, h in files.items():
            p = ROOT / path
            if not p.is_file() or p.is_symlink() or not p.resolve().is_relative_to(ROOT) or sha(p) != h:
                sys.exit(f"emit-all: missing or damaged {path} ({n})")
    return 0


def main():
    args = sys.argv[1:]
    if args[:1] == ["--verify-files"]:
        return verify(args[1])
    if args[:1] == ["--verify-receipt"]:
        marker = json.loads(Path(args[1]).read_bytes())
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
        if head != marker["commit"]:
            sys.exit(f"emit-all: source {head} differs from emission {marker['commit']}")
        if not marker.get("verified") or marker.get("deferred"):
            sys.exit("emit-all: incomplete emission cannot supply a base")
        return verify(marker["verified"])
    if args[:1] == ["--change-cargo"]:
        return change_cargo(args[2:], args[1])
    if args[:1] == ["--cargo"]:
        return guard(args[1:], ["cargo", *args[1:]])
    if args[:1] == ["--guard-cargo"]:
        os.environ["EMIT_DIRECT"] = "1"
        return guard(json.loads(args[1])[1:], args[3:])
    parser = argparse.ArgumentParser()
    parser.add_argument("jobs", nargs="*")
    parser.add_argument("--for", dest="crates", action="append", default=[])
    parser.add_argument("--run", action="append", default=[])
    parser.add_argument("--tests-for", dest="tests", action="append", default=[])
    parser.add_argument("--test-targets", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("-j", type=int, default=4)
    parser.add_argument("--if-new")
    parser.add_argument("--defer", action="append", default=[])
    for f in ("workspace", "check", "no-build", "keep", "reuse", "batch"):
        parser.add_argument("--" + f, action="store_true")
    opts = parser.parse_intermixed_args(args)
    if opts.defer and not opts.batch or opts.batch and (opts.workspace or opts.check or opts.no_build):
        parser.error("--defer requires --batch, which only supports a normal emission")
    if opts.j < 1 or opts.workspace and (opts.no_build or opts.check):
        parser.error("need positive parallelism and a verified workspace")
    if os.getenv("EMIT_MANIFEST"):
        os.environ["EMIT_MANIFEST"] = str(Path(os.environ["EMIT_MANIFEST"]).resolve())
    os.chdir(ROOT)
    STATE.mkdir(parents=True, exist_ok=True)
    with (STATE / "lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        stage = Path(tempfile.mkdtemp(dir=STATE, prefix="stage."))
        try:
            rc = emit(opts, stage)
        except Exception as e:
            print(f"emit-all: {e}\nscratch root: {stage}", file=sys.stderr)
            return 2 if opts.workspace else 1
        if opts.keep or rc and opts.batch:
            print(f"scratch root: {stage}")
        else:
            shutil.rmtree(stage)
        return rc


if __name__ == "__main__":
    sys.exit(main())
