#!/usr/bin/env python3
"""Compile the WFS benchmark with Lake and record timings, sizes and the finite census."""

import argparse
import csv
from datetime import datetime, timezone
import os
from pathlib import Path
import platform
import shutil
from statistics import median
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
HEADERS = {
    "time": "family,n,m,L,rounds,components,local_rounds,method,sample,repetitions,elapsed_ns",
    "size": "family,n,m,L,method,words,public_words,and_rows,reads",
    "census": "programs,decisions,accepts",
}


def lean_root():
    for parent in HERE.parents:
        for root in [parent, parent / "dsig-v2" / "lean"]:
            if (root / "Dsig" / "Logic" / "WfsSingleCheck.lean").is_file():
                return root
    return None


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
        values = [format(median(times[m]), ".3f") for m in ("one", "two", "three", "whole", "scc", "certify", "buckets")]
        rows.append([*case, *values])
    write_csv(dest / "median.csv", "family,n,m,L,rounds,components,local_rounds,one_us,two_us,three_us,whole_us,scc_us,certify_us,buckets_us", rows)
    write_csv(dest / "generation.csv", "family,n,sample,repetitions,elapsed_ns",
              [[r[0], r[1], *r[-3:]] for r in data["time"] if r[-4] == "buckets"])
    print((dest / "median.csv").read_text(encoding="utf-8"), end="")


def environment(build, cpu):
    cpu_name = platform.processor()
    if Path("/proc/cpuinfo").is_file():
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                cpu_name = line.split(":", 1)[1].strip()
                break
    lean = subprocess.check_output(["lean", "--version"], cwd=build, text=True).strip()
    return "\n".join([datetime.now(timezone.utc).isoformat(), platform.platform(),
                      cpu_name, f"pinned CPU: {cpu}", lean,
                      f"load averages before run: {os.getloadavg()}" if hasattr(os, "getloadavg") else "", ""])


def count_batches(build, binary, output, n):
    """A separate, bracketed perf run. Keep setup, warmup and the census out."""
    rows = []
    with tempfile.TemporaryDirectory(prefix="wfs-perf-") as temp:
        ctl, ack, counts = (Path(temp) / name for name in ("ctl", "ack", "counts"))
        os.mkfifo(ctl)
        os.mkfifo(ack)
        with (output / "median.csv").open() as f:
            timings = list(csv.DictReader(f))
        for row in timings:
            if int(row["n"]) != n:
                continue
            for col, value in row.items():
                if not col.endswith("_us"):
                    continue
                name = col[:-3]
                reps = max(1, min(10000, int(50000 / float(value))))
                cmd = ["perf", "stat", "-D", "-1", "--control", f"fifo:{ctl},{ack}",
                       "-x,", "-o", str(counts), "-e", "instructions:u,cycles:u", "--",
                       binary, "--counter", row["family"], name, str(n), str(reps), str(ctl), str(ack)]
                ns = subprocess.check_output(cmd, cwd=build, text=True, timeout=120).strip()
                events = {}
                for line in csv.reader(counts.read_text().splitlines()):
                    if len(line) > 4 and line[2] in ("instructions:u", "cycles:u"):
                        if float(line[4]) < 99.9:
                            raise ValueError("multiplexed counters")
                        events[line[2]] = int(line[0])
                rows.append([row["family"], n, name, reps, int(ns), events["instructions:u"], events["cycles:u"]])
    write_csv(output / "perf.csv", "family,n,method,repetitions,elapsed_ns,instructions_u,cycles_u", rows)


def check_load(limit):
    if limit is not None:
        observed = os.getloadavg()[0]
        if not observed < limit:
            raise SystemExit(f"One-minute load {observed:.2f} reached the cutoff {limit:g}")


def collect(build, command, output, cpu, perf, max_load):
    if cpu is not None:
        os.sched_setaffinity(0, {cpu})
    check_load(max_load)
    setup = environment(build, cpu)
    lines = subprocess.check_output(command, cwd=build, text=True).splitlines()
    setup += f"load averages after timing: {os.getloadavg()}\n" if hasattr(os, "getloadavg") else ""
    check_load(max_load)
    output.mkdir(parents=True)
    save_results(lines, output)
    if perf:
        count_batches(build, command[0], output, 64 if "--quick" in command else 4096)
        check_load(max_load)
        setup += f"load averages after counters: {os.getloadavg()}\n"
    (output / "environment.txt").write_text(setup, encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path, default=lean_root(),
                        help="directory containing lean-toolchain and Dsig/")
    parser.add_argument("--output", type=Path, default=Path("wfs-results"),
                        help="new directory for raw data and medians")
    parser.add_argument("--cpu", type=int, help="pin the executable to a logical CPU (Linux)")
    parser.add_argument("--quick", action="store_true", help="run only n=64 and the census")
    parser.add_argument("--perf", action="store_true", help="count user instructions and cycles per method at the largest size")
    parser.add_argument("--binary", type=Path, help="reuse an already built wfs-bench")
    parser.add_argument("--max-load", type=float, help="require lower one-minute load at phase boundaries")
    args = parser.parse_args()
    if args.max_load is not None and (not hasattr(os, "getloadavg") or not args.max_load > 0):
        parser.error("a positive cutoff and load averages are required for --max-load")
    if not args.lean_root:
        parser.error("supply --lean-root")
    if args.output.exists():
        parser.error("choose a fresh output directory")
    if args.cpu is not None and (not hasattr(os, "sched_getaffinity")
                                 or args.cpu not in os.sched_getaffinity(0)):
        parser.error("CPU pinning unavailable for selected CPU")
    root = args.lean_root.resolve()
    if args.binary:
        command = [str(args.binary.resolve())] + (["--quick"] if args.quick else [])
        return collect(root, command, args.output, args.cpu, args.perf, args.max_load)
    with tempfile.TemporaryDirectory(prefix="wfs-bench-") as temp:
        build = Path(temp)
        for source in (root / "lean-toolchain", HERE / "WfsBench.lean"):
            shutil.copyfile(source, build / source.name)
        shutil.copyfile(HERE / "lakefile.toml.in", build / "lakefile.toml")
        (build / "Dsig").symlink_to(root / "Dsig", target_is_directory=True)
        subprocess.run(["lake", "build", "wfs-bench"], cwd=build, check=True)
        command = [str(build / ".lake" / "build" / "bin" / "wfs-bench")]
        if args.quick:
            command.append("--quick")
        collect(build, command, args.output, args.cpu, args.perf, args.max_load)


if __name__ == "__main__":
    main()
