#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Run from the repository root on Linux. Each output directory must be fresh.
The RvLift row checks a Lean implication proof in a fixed telescope. It does
not run nanoda, whose RV64GC counts are a separate projection in the paper.
"""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess

GUEST = "rvlift/guests"
TARGET = "riscv64im-succinct-zkvm-elf"
REFERENCE = ["ZkLeanBench.one_add_one", "ZkLeanBench.u64_roundtrip"]


def run(*cmd, cwd=None, **env):
    out = subprocess.check_output(cmd, cwd=cwd, text=True, env=dict(os.environ, **env))
    print(out, end="", flush=True)
    return out


def prepare_rv():
    run("cargo", "test", "--locked", "--release", "--bin", "lean_prop", cwd=GUEST)
    rustc = subprocess.check_output(["scripts/riscv-rustc"], text=True).strip()
    run("cargo", "build", "--locked", "--release", "--target", TARGET, "--bin", "lean_prop",
        cwd=GUEST, RUSTC=rustc)
    run("lake", "build", "-q", "rv-run", "rv-arx", "rv-key", "rv-wit", cwd="rvlift/lean")
    # Use the executable from this invocation, even if the target directory
    # also contains older versions with different feature or toolchain hashes.
    output = subprocess.check_output(["cargo", "test", "--locked", "--profile", "measure",
                                      "-p", "dsig-slab", "--test", "rv_key", "--no-run",
                                      "--message-format=json-render-diagnostics"], text=True)
    return next(o["executable"] for o in map(json.loads, output.splitlines())
                if o.get("executable") and o["target"]["name"] == "rv_key")


def rv(out, trials):
    test = prepare_rv()
    elf = Path(GUEST, "target", TARGET, "release", "lean_prop")
    inp, bad, plan, key, wit = (out / x for x in ("input", "wrong", "plan", "key", "wit"))
    inp.write_bytes(bytes([2, 0, 255, 1, 0, 255, 255, 7]))
    bad.write_bytes(bytes([2, 0, 255, 1, 1, 255, 255, 7]))
    binary = Path("rvlift/lean/.lake/build/bin")
    trace = run(binary / "rv-run", elf, inp)
    steps = int(re.search(r"^instructions (\d+)$", trace, re.M)[1])
    wrong = subprocess.run([binary / "rv-run", elf, bad], text=True, stdout=subprocess.PIPE)
    if wrong.returncode != 1 or "status halted exit 1" not in wrong.stdout:
        raise RuntimeError("expected rejection of the ill-typed g g application")
    run(binary / "rv-arx", "whole", elf, plan, "--input", inp)
    run(binary / "rv-key", elf, plan, key)
    run(binary / "rv-key", "check", elf, plan, key)
    run(binary / "rv-wit", elf, plan, inp, wit)
    if (wit / "output.bin").read_bytes() != b"\1":
        raise RuntimeError("checker did not accept")
    env = dict(RV_KEY=str(key), RV_WIT=str(wit), RV_MODE="hiding", RV_TARGET="standard128",
               RV_DEST="offchain", RV_TRIALS="1")
    rows = []
    for i in range(trials):
        # The driver takes minima within a process, so use one trial per process.
        start = os.getloadavg()[0]
        logs = ""
        for side in ["guest_proves", "guest_receives"]:
            logs += run(test, side, "--exact", "--ignored", "--nocapture", "--test-threads", "1", **env)
            if not re.search(r"test result: ok\. 1 passed", logs.split("running 1 test")[-1]):
                raise RuntimeError(f"no successful {side}")
        times = {k: float(t) * 1000 for k, t in re.findall(r"phase ([a-z-]+) ([0-9.]+)", logs)}
        size, key_size = map(int, re.search(r"^bytes (\d+) (\d+)$", logs, re.M).groups())
        proof = (wit / "guest.proof").read_bytes()
        digest = hashlib.sha256(proof).hexdigest()
        if len(proof) != size or any(r["proof_sha256"] == digest for r in rows):
            raise RuntimeError("proof size mismatch or repeated proof")
        (out / f"trial-{i + 1}.proof").write_bytes(proof)
        rows.append(dict(iter=i + 1, instructions=steps, witness_ms=times["witness"],
                         prove_ms=times["prove"], verify_ms=times["receive-first"],
                         warm_verify_ms=times["receive"], proof_bytes=size, key_bytes=key_size,
                         words=int(re.search(r"key [0-9a-f]+ (\d+) words", logs)[1]),
                         load1=round(start, 3), threads=8, proof_sha256=digest,
                         elf_sha256=hashlib.sha256(elf.read_bytes()).hexdigest()))
    with (out / "rvlift.tsv").open("w") as f:
        writer = csv.DictWriter(f, list(rows[0]), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    return rows


def direct(out, trials):
    exe = "zklean_reproducible_bench"
    run("cargo", "build", "--release", "--locked", "-p", "panzk-zkvm", "--example", exe)
    if os.getloadavg()[0] >= 2:
        raise SystemExit(f"Reference run deferred, one-minute load {os.getloadavg()[0]:.2f}")
    path = out / "reference.tsv"
    run(Path("target/release/examples", exe), "--regime", "cone", "--targets", ",".join(REFERENCE),
        "--env", "cone-only", "--native-targets-only", "--quiet", "--prove", "targets", "--repeat", str(trials),
        "--proof-log", path, "--tsv", out / "native.tsv")
    with path.open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    for name in REFERENCE:
        group = [r for r in rows if r["name"] == name]
        if ([int(r["iter"]) for r in group] != list(range(1, trials + 1))
                or any(r["status"] != "ok" or int(r["threads"]) != 8
                       or not 0 <= float(r["load1"]) < 2 for r in group)):
            raise SystemExit(f"Rejected incomplete or busy run of {name}")
        summary(name, group)


def summary(name, rows):
    print(name, {k: statistics.median(float(r[k]) for r in rows)
                 for k in ("prove_ms", "verify_ms", "proof_bytes")})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["direct", "rv"])
    parser.add_argument("out", type=Path)
    parser.add_argument("--trials", type=int, default=3)
    a = parser.parse_args()
    if a.trials < 3:
        parser.error("at least three trials")
    a.out.mkdir(parents=True)
    os.environ.update(DSIG_THREADS="8", RAYON_NUM_THREADS="8")
    if a.mode == "rv":
        summary("lean_prop", rv(a.out, a.trials))
    else:
        direct(a.out, a.trials)
