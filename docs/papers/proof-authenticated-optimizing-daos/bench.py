#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Cold PrAOD proofs on Linux. First run with --prepare, then --cpu N --out samples.json.

Build time is excluded. Each sample exports Lean proof terms into a new
directory, compiles the derivations and proves with no certificate cache.
The ledger receiver runs in a new process. A sample includes the refusal
checks and the escrow holder's move. All timings in the JSON use microseconds.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import re
import statistics
import subprocess
import tempfile
import threading
import time

ROOT = Path(__file__).resolve().parents[3]
LEAN = ROOT / "panzk/lean"
CASES = {
    "lots": ("zklean-word-ratchet-emit", "word_ratchet::tests::a_bounty_pays_the_finder_that_a_kernel_certificate_names"),
    "wallet": ("zklean-agile-emit", "agile::tests::certified_packed_escrow_upgrade"),
}
GENESIS = {"direct", "direct_admitted"}
DEFER = {"tree", "tree_admitted", "migrate_a_b", "binding_a_b", "binding_b_a", "follows_a_b", "follows_b_a", "pareto_a_b"}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def build(profile):
    subprocess.run(["lake", "build", *(v[0] for v in CASES.values())], cwd=LEAN, check=True)
    command = ["cargo", "test", "--lib", "-p", "panzk-ledger", "--locked", "--no-run",
               "--profile", profile, "--message-format=json-render-diagnostics"]
    stream = subprocess.check_output(command, cwd=ROOT, text=True)
    binaries = [row["executable"] for row in map(json.loads, stream.splitlines())
                if row.get("executable") and row["target"]["name"] == "panzk_ledger" and row["profile"]["test"]]
    require(len(binaries) == 1, "Expected one panzk-ledger library test binary")
    return binaries[0]


def fields(text, tag):
    rows = re.findall(rf"\b{tag} ([^\n]+)", text)
    require(len(rows) == 1, f"Missing or repeated {tag}")
    return dict(item.split("=", 1) for item in rows[0].split() if "=" in item)


def metrics(case, text):
    require("1 passed" in text, "No successful test")
    result = {}

    def record(tag, prefix, keys):
        row = fields(text, tag)
        for name in keys.split():
            result[f"{prefix}_{name}"] = int(row[name])
        return row

    if case == "lots":
        record("LOTS_FACTORY", "factory", "prove_us prepare_us proof_bytes")
        ledger = record("LOTS_LEDGER", "ledger", "verify_us proof_bytes")
        require(result["factory_proof_bytes"] == result["ledger_proof_bytes"], "Proof length mismatch")
        require((ledger["words"], ledger["weights"], ledger["prize"]) == ("8,6", "24,16", "800"), "Wrong ratchet")
    else:
        factory = record("ESCROW_FACTORY", "factory", "prepare_us vmhwm_kib")
        require((factory["source"], factory["constructed"]) == ("cold", "10"), "Warm or incomplete run")
        rows = re.findall(r"ESCROW_SHARD id=(\w+) prove_us=(\d+)", text)
        times = {name: int(us) for name, us in rows}
        require(len(rows) == 10 and set(times) == GENESIS | DEFER, "Wrong shard inventory")
        for name, us in times.items():
            result[f"shard_{name}_us"] = us
        for name, group in (("genesis", GENESIS), ("defer", DEFER)):
            result[f"{name}_prove_us"] = sum(times[k] for k in group)
            row = record("ESCROW_" + name.upper(), name, "proof_bytes verify_us")
            require(int(row["shards"]) == len(group), "Wrong shard count")
        result["certificates_verify_us"] = result["genesis_verify_us"] + result["defer_verify_us"]
        record("ESCROW_SEAL", "ticket", "seal_us")
        ticket = record("ESCROW_TICKET", "ticket", "bytes lock_us open_us")
        require((ticket["threshold"], ticket["members"], ticket["prize"]) == ("3", "4", "400"), "Wrong deferral")
        holder = record("ESCROW_RESULT", "move", "prove_us verify_us proof_bytes leg_bytes vmhwm_kib")
        require((holder["certified"], holder["old_steps"], holder["new_steps"]) == ("true", "650", "646"), "Wrong wallet")
        result["receiver_peak_kib"] = result.pop("move_vmhwm_kib")
    return result


def timed(cmd, cwd, env, log):
    start = time.monotonic_ns()
    with log.open("wb") as out:
        with subprocess.Popen(cmd, cwd=cwd, env=env, stdout=out, stderr=subprocess.STDOUT) as proc:
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
    duration = (time.monotonic_ns() - start) // 1000
    text = log.read_text()
    print(text, flush=True)
    if proc.returncode:
        raise subprocess.CalledProcessError(proc.returncode, cmd)
    return duration, usage.ru_maxrss, text


def sample(case, binary):
    emitter, test = CASES[case]
    with tempfile.TemporaryDirectory(prefix="praod-cold-") as work:
        export = Path(work) / "export"
        export.mkdir()
        env = dict(os.environ, PRAOD_EXPORT=str(export), LEAN_NUM_THREADS="1", RAYON_NUM_THREADS="1", OMP_NUM_THREADS="1")
        for name in ("SSQ_ADMISSIONS", "SSQ_ESCROW_RECEIVER", "SSQ_LOTS_RECEIVER"):
            env.pop(name, None)
        loads = [os.getloadavg()[0]]
        require(loads[0] < 2, f"Host load {loads[0]} is too high for a quiet run")
        stop = threading.Event()

        def observe():
            while not stop.wait(1):
                loads.append(os.getloadavg()[0])

        observer = threading.Thread(target=observe)
        observer.start()
        try:
            start = time.monotonic_ns()
            export_us, export_peak, _ = timed(["lake", "env", f".lake/build/bin/{emitter}", str(export)],
                                              LEAN, env, Path(work) / "export.log")
            run_us, peak, text = timed([binary, "--exact", "solana_squared::" + test, "--ignored",
                                        "--test-threads=1", "--nocapture"], ROOT, env, Path(work) / "proof.log")
            elapsed = (time.monotonic_ns() - start) // 1000
        finally:
            stop.set()
            observer.join()
        loads.append(os.getloadavg()[0])
        return {**metrics(case, text), "export_us": export_us, "export_peak_kib": export_peak,
                "proof_process_us": run_us, "end_to_end_us": elapsed, "peak_kib": max(export_peak, peak),
                "load_max": max(loads), "load_start": loads[0], "load_end": loads[-1]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=("release", "measure"), default="measure")
    parser.add_argument("--prepare", action="store_true", help="build binaries only")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--runs", type=int, default=5)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--case", choices=CASES)
    args = parser.parse_args()
    if args.prepare:
        print(build(args.profile))
        return
    require(args.runs >= 5 and args.out and args.cpu in os.sched_getaffinity(0), "Need --cpu, --out and at least five runs")
    require(not args.out.exists(), "Choose a new result path")
    require(os.getloadavg()[0] < 2, f"Host load {os.getloadavg()[0]} is too high for a quiet run")
    binary = build(args.profile)
    os.sched_setaffinity(0, {args.cpu})
    require(os.sched_getaffinity(0) == {args.cpu}, "CPU affinity not applied")
    data = {"host": platform.node(), "cpu": args.cpu, "profile": args.profile, "binary": Path(binary).name,
            "toolchain": (LEAN / "lean-toolchain").read_text().strip(), "samples": {}, "medians": {}}

    def save():
        args.out.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")

    for case in ([args.case] if args.case else CASES):
        samples = data["samples"][case] = []
        for _ in range(args.runs):
            row = sample(case, binary)
            samples.append(row)
            save()
            require(row["load_max"] < 2, "Load exceeded the limit. Raw sample retained but no median computed")
        data["medians"][case] = {k: statistics.median(s[k] for s in samples) for k in samples[0]}
        save()
    print(json.dumps(data["medians"], indent=2))


if __name__ == "__main__":
    main()
