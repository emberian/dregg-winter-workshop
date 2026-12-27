#!/usr/bin/env python3
"""Measure a prebuilt Linux WFS executable on one quiet CPU."""

import argparse
import csv
import hashlib
import json
from datetime import datetime, timezone
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import tempfile
import threading

HERE = Path(__file__).resolve().parent
HEADERS = {
    "time": "family,n,m,L,rounds,components,local_rounds,method,sample,repetitions,elapsed_ns",
    "size": "family,n,m,L,method,words,public_words,and_rows,reads",
    "applications": ("family,n,herbrand,groundings_per_clause,naive_idb,edb,active,joins,"
                     "edges,components,solver_rounds,method,sample,repetitions,elapsed_ns"),
    "census": "programs,decisions,accepts",
}


def write_csv(path, header, rows):
    with path.open("w", encoding="utf-8", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(header.split(","))
        writer.writerows(rows)


def save_results(lines, dest):
    data = {name: [] for name in HEADERS}
    for name, *row in csv.reader(lines):
        if name not in HEADERS or len(row) != len(HEADERS[name].split(",")):
            raise ValueError(f"unexpected benchmark output: {name}, {row}")
        data[name].append(row)
    if data["census"] != [["41449", "373041", "41449"]]:
        raise ValueError("missing census result")
    for name, header in HEADERS.items():
        write_csv(dest / (name + ".csv"), header, data[name])
    timings = {}
    for *case, method, _, reps, ns in data["time"]:
        key = tuple(case)
        timings.setdefault(key, {}).setdefault(method, []).append(int(ns) / int(reps) / 1000)
    rows = []
    for case, times in timings.items():
        values = [format(median(times[m]), ".3f") for m in ("one", "whole", "scc", "certify", "buckets")]
        rows.append([*case, *values])
    write_csv(dest / "median.csv", "family,n,m,L,rounds,components,local_rounds,one_us,whole_us,scc_us,certify_us,buckets_us", rows)
    write_csv(dest / "generation.csv", "family,n,sample,repetitions,elapsed_ns",
              [[r[0], r[1], *r[-3:]] for r in data["time"] if r[-4] == "buckets"])
    apps = {}
    for *case, method, sample, reps, ns in data["applications"]:
        apps.setdefault((*case, method), []).append(int(ns) / int(reps) / 1000)
    write_csv(dest / "applications-median.csv",
              HEADERS["applications"].split(",sample")[0] + ",median_us",
              [[*key, f"{median(values):.3f}"] for key, values in apps.items()])
    print((dest / "applications-median.csv").read_text(encoding="utf-8"), end="")
    print((dest / "median.csv").read_text(encoding="utf-8"), end="")


def environment(cpu, command, args):
    cpu_name = platform.processor()
    if Path("/proc/cpuinfo").is_file():
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                cpu_name = line.split(":", 1)[1].strip()
                break
    lean = args.lean_version.read_text(encoding="utf-8").strip()
    return {"run": datetime.now(timezone.utc).strftime("WFS-%Y%m%dT%H%M%SZ"),
            "host": platform.node(), "affinity": sorted(os.sched_getaffinity(0)),
            "perf": subprocess.check_output(["perf", "version"], text=True).strip() if args.perf else None,
            "os": platform.platform(), "processor": cpu_name, "cpu": cpu, "lean": lean,
            "max_load": args.max_load, "loads": {}, "benchmark_sha256": sha(command[0]),
            "driver_sha256": sha(__file__)}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def count_batches(build, binary, output, n):
    """A separate, bracketed perf run. Keep setup, warmup and the census out."""
    rows = []
    with tempfile.TemporaryDirectory(prefix="wfs-perf-") as temp:
        ctl, ack, counts = (Path(temp) / name for name in ("ctl", "ack", "counts"))
        os.mkfifo(ctl)
        os.mkfifo(ack)
        with (output / "median.csv").open() as f:
            timings = list(csv.DictReader(f))
        batches = [(row["family"], n, col[:-3], value)
                   for row in timings if int(row["n"]) == n
                   for col, value in row.items() if col.endswith("_us")]
        with (output / "applications-median.csv").open() as f:
            for row in csv.DictReader(f):
                if int(row["n"]) in (512, 4096):
                    batches.append((row["family"], int(row["n"]), row["method"], row["median_us"]))
        for family, n, name, value in batches:
            reps = max(1, min(10000, int(50000 / float(value))))
            cmd = ["perf", "stat", "-D", "-1", "--control", f"fifo:{ctl},{ack}",
                   "-x,", "-o", str(counts), "-e", "instructions:u,cycles:u", "--",
                   binary, "--counter", family, name, str(n), str(reps), str(ctl), str(ack)]
            ns = subprocess.check_output(cmd, cwd=build, text=True, timeout=120).strip()
            events = {}
            for line in csv.reader(counts.read_text().splitlines()):
                if len(line) > 4 and line[2] in ("instructions:u", "cycles:u"):
                    if float(line[4]) < 99.9:
                        raise ValueError("multiplexed counters")
                    events[line[2]] = int(line[0])
            rows.append([family, n, name, reps, int(ns), events["instructions:u"], events["cycles:u"]])
    write_csv(output / "perf.csv", "family,n,method,repetitions,elapsed_ns,instructions_u,cycles_u", rows)


def collect(build, command, args):
    output = args.output.resolve()
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    setup = environment(args.cpu, command, args)

    def boundary(phase):
        if hasattr(os, "getloadavg"):
            loads = os.getloadavg()
            setup["loads"][phase] = loads
            print(setup["run"], phase, loads, flush=True)
            if args.max_load is not None and not loads[0] < args.max_load:
                raise SystemExit(f"One-minute load {loads[0]:.2f} reached the cutoff {args.max_load:g}")

    # Sample the one-minute average between phase boundaries as well.
    stop = threading.Event()

    def sample():
        while not stop.wait(2):
            setup["load_samples"].append(os.getloadavg()[0])

    boundary("start")
    if args.max_load is not None:
        setup["load_samples"] = []
        monitor = threading.Thread(target=sample, daemon=True)
        monitor.start()
    lines = subprocess.check_output(command, cwd=build, text=True).splitlines()
    boundary("timing")
    output.mkdir(parents=True)
    save_results(lines, output)
    example = subprocess.check_output([command[0], "--example"], cwd=build)
    (output / "example.txt").write_bytes(example)
    if args.perf:
        count_batches(build, command[0], output, 64 if args.quick else 4096)
        boundary("counters")
    if args.max_load is not None:
        stop.set()
        monitor.join()
        if any(x >= args.max_load for x in setup["load_samples"]):
            raise SystemExit("One-minute load reached the cutoff during measurement")
    boundary("finish")
    setup["files"] = {p.name: sha(p) for p in sorted(output.iterdir())}
    (output / "environment.json").write_text(json.dumps(setup, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("wfs-results"),
                        help="new directory for raw data and medians")
    parser.add_argument("--cpu", type=int, help="pin the executable to a logical CPU (Linux)")
    parser.add_argument("--quick", action="store_true", help="run only n=64 and the census")
    parser.add_argument("--perf", action="store_true", help="count user instructions and cycles per method at the largest size")
    parser.add_argument("--binary", type=Path, required=True, help="reuse an already built wfs-bench")
    parser.add_argument("--lean-version", type=Path, required=True, help="lean --version output from the build of --binary")
    parser.add_argument("--max-load", type=float, default=2.0, help="require lower one-minute load at phase boundaries and every two seconds")
    args = parser.parse_args()
    if args.cpu is None or not 0 < args.max_load <= 2:
        parser.error("choose an isolated --cpu and a positive load cutoff at most 2")
    if platform.system() != "Linux":
        parser.error("the quiet benchmark requires Linux")
    if args.output.exists():
        parser.error("choose a fresh output directory")
    if args.cpu is not None and (not hasattr(os, "sched_getaffinity")
                                 or args.cpu not in os.sched_getaffinity(0)):
        parser.error("CPU pinning unavailable for selected CPU")
    command = [str(args.binary.resolve())] + (["--quick"] if args.quick else [])
    collect(HERE, command, args)


if __name__ == "__main__":
    main()
