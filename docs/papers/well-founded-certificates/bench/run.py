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
    "time": "family,n,m,L,rounds,method,sample,repetitions,elapsed_ns",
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
        values = [format(median(times[m]), ".3f") for m in ("one", "two", "three", "direct")]
        rows.append([*case, *values])
    write_csv(dest / "median.csv", "family,n,m,L,rounds,one_us,two_us,three_us,direct_us", rows)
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path, default=lean_root(),
                        help="directory containing lean-toolchain and Dsig/")
    parser.add_argument("--output", type=Path, default=Path("wfs-results"),
                        help="new directory for raw data and medians")
    parser.add_argument("--cpu", type=int, help="pin the executable to a logical CPU (Linux)")
    parser.add_argument("--quick", action="store_true", help="run only n=64 and the census")
    args = parser.parse_args()
    if not args.lean_root:
        parser.error("supply --lean-root")
    if args.output.exists():
        parser.error("choose a fresh output directory")
    if args.cpu is not None and (not hasattr(os, "sched_getaffinity")
                                 or args.cpu not in os.sched_getaffinity(0)):
        parser.error("CPU pinning unavailable for selected CPU")
    root = args.lean_root.resolve()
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
        setup = environment(build, args.cpu)
        if args.cpu is not None:
            os.sched_setaffinity(0, {args.cpu})
        lines = subprocess.check_output(command, cwd=build, text=True).splitlines()
        args.output.mkdir(parents=True)
        save_results(lines, args.output)
        (args.output / "environment.txt").write_text(setup, encoding="utf-8")


if __name__ == "__main__":
    main()
