#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""One CPU, five fresh processes per fixture. Run from the workspace root."""
import argparse
import json
import os
import platform
import re
import statistics
import subprocess
import tempfile
from collections import defaultdict

FIXTURES = [
    ("oblivious-naming", "lib", "directory_arithmetic_costs"),
    ("oblivious-naming", "test", "directory_function_lookup"),
    ("oblivious-naming", "test", "claim_send_and_release"),
    ("wallet-authority", "test", "recovery_proof"),
    ("dsig-realcrypto", "test", "detection_flag"),
    ("dsig-realcrypto", "lib", "empirical_foreign_rates_and_local_intersection"),
    ("oblivious-naming", "test", "lookup_among_1000"),
    ("oblivious-naming", "test", "lookup_among_100000"),
]


def build(crate, kind):
    target = ["--lib"] if kind == "lib" else ["--test", "naming_paper_costs"]
    cmd = ["cargo", "test", "--locked", "--profile", "measure", "-j6",
           "-p", crate, *target, "--no-run", "--message-format=json-render-diagnostics"]
    output = subprocess.check_output(cmd, text=True)
    products = [json.loads(line) for line in output.splitlines()]
    test, = [p for p in products if p.get("executable") and p["profile"]["test"]
             and p["target"]["name"] == (crate.replace("-", "_") if kind == "lib" else "naming_paper_costs")]
    if test["profile"]["debug_assertions"] or test["profile"]["opt_level"] != "3":
        raise RuntimeError(test["profile"])
    print("BUILD", crate, kind, test["executable"], test["profile"], flush=True)
    return test["executable"]


def execute(exe, name, smoke):
    args = [exe, name, "--nocapture", "--test-threads=1"]
    if not name.startswith("empirical_"):
        args.append("--ignored")
    if name.startswith("lookup_"):
        args.append("--exact")
    loads = []

    def sample():
        load = os.getloadavg()[0]
        loads.append(load)
        if not smoke and load >= 2:
            raise RuntimeError(f"discard series, one-minute load {load} >= 2")

    sample()
    with tempfile.TemporaryFile(mode="w+") as log:
        with subprocess.Popen(args, stdout=log, stderr=subprocess.STDOUT) as proc:
            while True:
                try:
                    proc.wait(timeout=1)
                    break
                except subprocess.TimeoutExpired:
                    sample()
            log.seek(0)
            raw = log.read()
            print(raw, flush=True)
            if proc.returncode or "1 passed" not in raw or "debug assertions true" in raw:
                raise RuntimeError(name)
    sample()
    print("LOAD", name, min(loads), max(loads), len(loads), flush=True)
    groups = defaultdict(list)
    for key, value, unit in re.findall(r"COST ([\w.]+) = ([0-9.]+) (\w+)", raw):
        groups[(key, unit)].append(float(value))
    if not groups and not name.startswith("empirical_"):
        raise RuntimeError(f"no measurements for {name}")
    return groups


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    parser.add_argument("--smoke", action="store_true", help="one correctness run, no timing summaries")
    options = parser.parse_args()
    exes = {(c, k): build(c, k) for c, k in dict.fromkeys((c, k) for c, k, _ in FIXTURES)}
    os.environ.update(RAYON_NUM_THREADS="1", OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1")
    os.sched_setaffinity(0, {options.cpu})
    print("HOST", platform.node(), "CPU", os.sched_getaffinity(0), "load", os.getloadavg(),
          "smoke", options.smoke, flush=True)
    results = {}
    for crate, kind, name in FIXTURES:
        series = defaultdict(list)
        for run in range(1 if options.smoke else 5):
            print("RUN", run + 1, name, flush=True)
            samples = execute(exes[crate, kind], name, options.smoke)
            for key, values in samples.items():
                series[key].append(values)
        for (key, unit), runs in series.items():
            if not options.smoke and len(runs) != 5:
                raise RuntimeError(f"incomplete {name} {key}")
            flat = sum(runs, [])
            results[f"{name}/{key}"] = dict(unit=unit, runs=runs, min=min(flat), max=max(flat),
                                            median=statistics.median(map(statistics.median, runs)))
    if not options.smoke:
        print("QUALIFIED", json.dumps(results, sort_keys=True))


if __name__ == "__main__":
    main()
