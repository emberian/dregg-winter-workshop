#!/usr/bin/env bash
# No compilation or fixture generation in a measured invocation. See README.md.
set -euo pipefail
cd "$(dirname "$0")/../../.."
exec python3 - "$@" <<'PY'
import argparse
import csv
import hashlib
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys

columns = "host fixture words twist ands mul bytes cu first second instructions cycles checkout executable source_fields".split()
devices = {"hbox": r"RX 6750 XT", "locke": r"RTX 3080"}
cli = argparse.ArgumentParser()
cli.add_argument("--host", choices=("persvati", *devices), help="logical host for machines using a different hostname")
cli.add_argument("--suite", choices=["all", "mosaic", "rv", "sbpf", "l1", "gpu"], default="all")
cli.add_argument("--self-test", action="store_true", help="exercise parsers without running binaries")
args = cli.parse_args()
node = platform.node().lower().split(".")[0]
host = args.host or {"aleph-desktop": "locke"}.get(node, node)


def need(ok, why):
    if not ok:
        sys.exit(why)


def one(pattern, data):
    found = re.findall(pattern, data, re.M)
    need(len(found) == 1, f"expected one match for {pattern!r}, got {len(found)}")
    return found[0]


def millis(value):
    n, unit = one(r"^([0-9.]+)(ns|µs|us|ms|s)$", value)
    return f"{float(n) * {'ns': 1e-6, 'µs': .001, 'us': .001, 'ms': 1, 's': 1000}[unit]:.4f}"


def interest(text):
    one(r"interest active_twist=40 stack=37 capacity=64 final_reads=2", text)
    words, size, prove, verify = one(
        r"SbpfCfg Hiding\(Everyday80\) cu=264 committed_words=(\d+) proof_bytes=(\d+) "
        r"prover=(\S+) verifier=(\S+)", text)
    return dict(words=words, twist=40, ands=55+64*91+52, mul=64,
                bytes=size, first=millis(prove), second=millis(verify))


def rv(text):
    one(r"43 regions, steps \[114, 148, 144\], 512 RAM slots", text)
    return [dict(twist=count, bytes=one(fr"input {i}: {i+9} public bytes, (\d+) proof bytes", text))
            for i, count in enumerate((268, 454, 352))]


def settlement(text):
    one(r"words=45, andRows=30,", text)
    ms, size, cu = one(r"\| Everyday80 \| 1 \| ([\d.]+) \| (\d+) \| \d+ \| \d+ \| (\d+) \| \d+ \|", text)
    return dict(ands=30, bytes=size, cu=cu, first=ms)


def gpu(text, machine):
    one(r"^GPU: .*" + devices[machine] + r".*sg32=true", text)
    for n in (24, 27):
        c, o = one(fr"^\[BinPcs 2\^{n} Classical128\] parity=EXACT \| commit: CPU=[\d.]+ ms, "
                   r"GPU=([\d.]+) ms .*?\| open: CPU=[\d.]+ ms, GPU=([\d.]+) ms .*?\| total:", text)
        yield f"GPU-{n}", dict(words=2**(n-6), first=c, second=o)


def counts(stderr):
    return {event: one(fr"^(\d+),,[ ]*{event}:u,", stderr) for event in ("instructions", "cycles")}


if args.self_test:
    need(__debug__, "run parser controls with Python assertions enabled")
    assert interest("interest active_twist=40 stack=37 capacity=64 final_reads=2\n"
                    "SbpfCfg Hiding(Everyday80) cu=264 committed_words=8 proof_bytes=9 "
                    "prover=1.2s verifier=930µs")["second"] == "0.9300"
    assert settlement("words=45, andRows=30, | Everyday80 | 1 | 1.25 | 2 | 3 | 4 | 5 | 6 |")["cu"] == "5"
    assert rv("43 regions, steps [114, 148, 144], 512 RAM slots\n" + "".join(
        f"input {i}: {9+i} public bytes, 23 proof bytes\n" for i in range(3)))[2]["twist"] == 352
    assert counts("123,,instructions:u,\n45,,cycles:u,")["instructions"] == "123"
    for h, device in devices.items():
        sample = f"GPU: {device} | sg32=true\n" + "".join(
            f"[BinPcs 2^{n} Classical128] parity=EXACT | commit: CPU=3 ms, GPU=2 ms (kern 1 ms, 1.5x) "
            "| open: CPU=4 ms, GPU=1 ms (kern 1 ms, 4.0x) | total: CPU=7 ms, GPU=3 ms\n" for n in (24, 27))
        assert list(gpu(sample, h))[1][1]["first"] == "2"
        try:
            list(gpu(sample.replace("parity=EXACT", "mismatch"), h))
        except SystemExit:
            continue
        sys.exit("GPU parser accepted missing parity")
    print("benchmark parser controls passed", file=sys.stderr)
    sys.exit(0)

need(host in ("persvati", *devices), f"unsupported benchmark host {host}")
need(args.suite != "gpu" or host in devices, "GPU suite needs hbox or locke")
revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
need(not subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=normal",
                                  "--", "Cargo.toml", "Cargo.lock", "dsig-v2", "solana-lift", "rvlift"]),
     "dirty benchmark inputs")
os.environ.update(LC_ALL="C", DSIG_THREADS="1", RAYON_NUM_THREADS="1", DSIG_HUGE_PAGES="0")
rows = []
target = Path(os.getenv("CARGO_TARGET_DIR", "target")) / "measure"
sbf = Path("dsig-v2/crates/dsig-solana-sbf/target/release")


def binary(var, base, folder=target):
    paths = ([Path(os.environ[var])] if var in os.environ else
             [p for p in (folder / "deps").glob(base + "-*") if p.is_file() and os.access(p, os.X_OK)])
    need(len(paths) == 1, f"set {var} to the single {base} test executable built at {revision}")
    return str(paths[0].resolve(strict=True))


def digest(exe):
    h = hashlib.sha256()
    with open(exe, "rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def execute(exe, *options, test=True):
    before = digest(exe)
    print(node, host, revision, before, exe, *options, file=sys.stderr)
    cmd = [exe, *options]
    if test:
        names = subprocess.check_output([exe, "--list", "--format", "terse"], text=True)
        need(options[0] + ": test" in names.splitlines(), f"test missing from {exe}")
        cmd.extend(["--exact", "--nocapture", "--test-threads=1"])
    if host == "persvati":
        bench = os.getenv("BENCH_MODE") or shutil.which("bench-mode") or "/home/ember/mdpool/trjitt-bench/bin/bench-mode"
        cmd = [bench, "exec", "--cpu", "2", "--", "perf", "stat", "-x,", "-e",
               "instructions:u,cycles:u", "--", *cmd]
    r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, encoding="utf-8")
    print(r.stdout, r.stderr, sep="\n", file=sys.stderr)
    need(r.returncode == 0, f"command failed: {cmd}")
    if test:
        one(r"test result: ok\. 1 passed; 0 failed;", r.stdout)
    need(digest(exe) == before, f"executable changed during run: {exe}")
    return r.stdout, dict(executable=before, **(counts(r.stderr) if host == "persvati" else {}))


def add(name, data, counters):
    # These columns are derived from source fixtures. The tests check the
    # fixtures but do not print these particular counts.
    static = {"Direct": "words+ands+mul", "Virtual": "words+ands+mul", "Stitch": "words+twist+ands+mul",
              "Interest": "ands+mul"}.get(name, "twist" if name.startswith("RV-") else
                                        "words" if name.startswith("GPU-") else "--")
    rows.append(dict(host=host, fixture=name, checkout=revision, source_fields=static, **data, **counters))


if args.suite in ("all", "mosaic"):
    slab = binary("SLAB_TEST", "dsig_slab")
    for test, tag, data in [
        ("virtual_mosaic::tests::committed_words_and_owner_openings", "Virtual", dict(words=64*4, ands=64*2, mul=0)),
        ("skew_mosaic::tests::heterogeneous_book_and_pointer_link", "Stitch", dict(words=128, twist=3, ands=3, mul=0))]:
        _, cost = execute(slab, test)
        if tag == "Virtual":
            # The same test packs both layouts. Attribute its counters once.
            add("Direct", dict(words=64*8, ands=64*2, mul=0), {"executable": cost["executable"]})
        add(tag, data, cost)
if args.suite in ("all", "rv"):
    text, cost = execute(binary("RV_TEST", "rv_cfg"), "cfg_torture_one_elf")
    for i, data in enumerate(rv(text)):
        add(f"RV-{i}", data, cost if i == 0 else {"executable": cost["executable"]})
if args.suite in ("all", "sbpf"):
    text, cost = execute(binary("SBPF_TEST", "sbpf_cfg"), "sbpf_cfg_interest")
    add("Interest", interest(text), cost)
if args.suite in ("all", "l1"):
    text, cost = execute(binary("SBF_TEST", "sbpf_zk_settlement_cu", sbf),
                         "litesvm_sbfv3_sbpf_lifted_settlement_cu_benchmark")
    add("Settle", settlement(text), cost)
if args.suite in ("all", "gpu") and host in devices:
    text, cost = execute(os.getenv("GPU_BENCH", str(target / "examples/binpcs_gpu_bench")),
                         "--section", "binpcs", "--sizes", "24,27", test=False)
    for tag, data in gpu(text, host):
        add(tag, data, cost)
need(subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip() == revision,
     "checkout changed during benchmarks")
out = csv.DictWriter(sys.stdout, fieldnames=columns, delimiter="\t", lineterminator="\n", restval="--")
out.writeheader()
out.writerows(rows)
PY
