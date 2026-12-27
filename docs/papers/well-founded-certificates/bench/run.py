#!/usr/bin/env python3
"""Compile the WFS benchmark with Lake and record timings, sizes and the finite census."""

import argparse
import csv
import hashlib
import json
from datetime import datetime, timezone
import os
from pathlib import Path
import platform
import shutil
from statistics import median
import subprocess
import tempfile
import threading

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


def environment(build, cpu, command, args):
    cpu_name = platform.processor()
    if Path("/proc/cpuinfo").is_file():
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                cpu_name = line.split(":", 1)[1].strip()
                break
    lean = (args.lean_version.read_text().strip() if args.lean_version else
            subprocess.check_output(["lean", "--version"], cwd=build, text=True).strip())
    return {"run": datetime.now(timezone.utc).strftime("WFS-%Y%m%dT%H%M%SZ"),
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


def collect(build, command, args):
    output = args.output.resolve()
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    setup = environment(build, args.cpu, command, args)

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
    if args.slab_binary:
        binary = args.slab_binary.resolve()
        setup["slab_sha256"] = sha(binary)
        if args.rust_version:
            setup["rust"] = args.rust_version.read_text().strip()
        setup["slab_threads"] = 1
        with tempfile.TemporaryDirectory(prefix="wfs-export-") as temp:
            subprocess.run([command[0], "--export", temp], cwd=build, check=True)
            hashes = "".join(f"{sha(p)}  {p.name}\n" for p in sorted(Path(temp).iterdir()))
            (output / "slab.txt").write_text(hashes)
            boundary("exports")
            env = dict(os.environ, DSIG_THREADS="1", RAYON_NUM_THREADS="1")
            proofs = subprocess.check_output([binary, temp], cwd=build, env=env)
            (output / "slab.csv").write_bytes(proofs)
            boundary("proofs")
    if args.max_load is not None:
        stop.set()
        monitor.join()
        if any(x >= args.max_load for x in setup["load_samples"]):
            raise SystemExit("One-minute load reached the cutoff during measurement")
    setup["files"] = {p.name: sha(p) for p in sorted(output.iterdir())}
    (output / "environment.txt").write_text(json.dumps(setup, indent=2) + "\n")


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
    parser.add_argument("--slab-binary", type=Path, help="also run the native Rust proof example on the same CPU")
    parser.add_argument("--lean-version", type=Path, help="lean --version output from the build of --binary")
    parser.add_argument("--rust-version", type=Path, help="rustc --version output from the Slab build")
    parser.add_argument("--max-load", type=float, help="require lower one-minute load at phase boundaries and every two seconds")
    args = parser.parse_args()
    if args.max_load is not None and (not hasattr(os, "getloadavg") or not args.max_load > 0):
        parser.error("a positive cutoff and load averages are required for --max-load")
    if args.slab_binary and (args.cpu is None or args.quick):
        parser.error("the proof experiment requires --cpu and the full benchmark")
    if args.rust_version and not args.slab_binary:
        parser.error("--rust-version requires --slab-binary")
    if args.lean_version and not args.binary:
        parser.error("--lean-version requires --binary")
    if not args.lean_root and not (args.binary and args.lean_version):
        parser.error("supply --lean-root")
    if args.output.exists():
        parser.error("choose a fresh output directory")
    if args.cpu is not None and (not hasattr(os, "sched_getaffinity")
                                 or args.cpu not in os.sched_getaffinity(0)):
        parser.error("CPU pinning unavailable for selected CPU")
    root = args.lean_root.resolve() if args.lean_root else HERE
    if args.binary:
        command = [str(args.binary.resolve())] + (["--quick"] if args.quick else [])
        return collect(root, command, args)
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
        collect(build, command, args)


if __name__ == "__main__":
    main()
