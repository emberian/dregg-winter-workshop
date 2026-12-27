#!/usr/bin/env python3
"""Pinned single-core EPYC benchmark driver for all four FixCert pillars.

Pins execution to one logical CPU via os.sched_setaffinity (and logs affinity,
exact /proc/cpuinfo processor model, host load samples at 2s intervals, and
binary/driver SHA-256 digests), collects raw per-sample timing batches (7+
interleaved samples per method), and writes reproducible TSV tables
(raw_samples.tsv, medians.tsv, sizes.tsv, environment.json).
"""

import argparse
import hashlib
import json
import os
import platform
from datetime import datetime, timezone
from pathlib import Path
from statistics import median
import subprocess
import threading


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def cpu_model_name() -> str:
    if Path("/proc/cpuinfo").is_file():
        for line in Path("/proc/cpuinfo").read_text(encoding="utf-8").splitlines():
            if line.startswith("model name"):
                return line.split(":", 1)[1].strip()
    return platform.processor()


def pick_cpu(explicit_cpu: int | None) -> int:
    avail = sorted(os.sched_getaffinity(0))
    if not avail:
        raise SystemExit("No CPUs available in affinity mask")
    if explicit_cpu is not None:
        if explicit_cpu not in avail:
            raise SystemExit(f"CPU {explicit_cpu} not in allowed affinity set {avail}")
        return explicit_cpu
    # Pick the highest-numbered allowed CPU to stay away from CPU 0 interrupts.
    return avail[-1]


def write_tsv(path: Path, header: list[str], rows: list[list[str]]) -> None:
    with path.open("w", encoding="utf-8", newline="\n") as f:
        f.write("\t".join(header) + "\n")
        for row in rows:
            f.write("\t".join(row) + "\n")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, required=True)
    ap.add_argument("--lean-version", type=Path, required=True)
    ap.add_argument("--output", type=Path, required=True)
    ap.add_argument("--cpu", type=int, default=None)
    ap.add_argument("--samples", type=int, default=9)
    ap.add_argument("--target-ms", type=int, default=8)
    ap.add_argument("--quick", action="store_true")
    args = ap.parse_args()

    binary = args.binary.resolve()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)

    cpu = pick_cpu(args.cpu)
    os.sched_setaffinity(0, {cpu})
    pinned = sorted(os.sched_getaffinity(0))

    env_meta = {
        "run": datetime.now(timezone.utc).strftime("FIXCERT-%Y%m%dT%H%M%SZ"),
        "host": platform.node(),
        "os": platform.platform(),
        "processor": cpu_model_name(),
        "cpu": cpu,
        "affinity": pinned,
        "ncpu_online": os.cpu_count(),
        "lean": args.lean_version.read_text(encoding="utf-8").strip(),
        "samples_per_method": args.samples,
        "target_batch_ms": args.target_ms,
        "benchmark_sha256": sha256(binary),
        "driver_sha256": sha256(Path(__file__).resolve()),
        "loads": {},
        "load_samples": [],
    }

    stop = threading.Event()

    def sample_load() -> None:
        while not stop.wait(2.0):
            if hasattr(os, "getloadavg"):
                env_meta["load_samples"].append(list(os.getloadavg()))

    if hasattr(os, "getloadavg"):
        env_meta["loads"]["start"] = list(os.getloadavg())
        print(env_meta["run"], "start", env_meta["host"], env_meta["processor"],
              f"cpu={cpu}", "load=", env_meta["loads"]["start"], flush=True)

    monitor = threading.Thread(target=sample_load, daemon=True)
    monitor.start()

    cmd = [
        str(binary),
        "--samples", str(args.samples),
        "--target-ns", str(args.target_ms * 1_000_000),
    ]
    if args.quick:
        cmd.append("--quick")

    try:
        proc = subprocess.run(cmd, text=True, capture_output=True, check=False)
    finally:
        stop.set()
        monitor.join()

    if hasattr(os, "getloadavg"):
        env_meta["loads"]["finish"] = list(os.getloadavg())
        print(env_meta["run"], "finish", "load=", env_meta["loads"]["finish"], flush=True)

    if proc.returncode != 0:
        print("STDOUT:\n" + proc.stdout)
        print("STDERR:\n" + proc.stderr)
        raise SystemExit(f"Benchmark binary failed with exit code {proc.returncode}")

    raw_rows: list[list[str]] = []
    size_rows: list[list[str]] = []
    info_lines: list[str] = []

    for line in proc.stdout.splitlines():
        parts = line.split("\t")
        tag = parts[0]
        if tag == "TIME":
            # TIME pillar family n aux1 aux2 aux3 method sample reps elapsed_ns
            raw_rows.append(parts[1:])
        elif tag == "SIZE":
            # SIZE pillar family n metric_a_label metric_a metric_b_label metric_b ratio notes
            size_rows.append(parts[1:])
        else:
            info_lines.append(line)

    raw_header = [
        "pillar", "family", "n", "dim1", "dim2", "dim3",
        "method", "sample", "reps", "elapsed_ns", "us_per_call",
    ]
    enriched_raw: list[list[str]] = []
    grouped: dict[tuple[str, ...], list[float]] = {}
    for row in raw_rows:
        pillar, family, n, d1, d2, d3, method, sample, reps, elapsed_ns = row
        us = int(elapsed_ns) / int(reps) / 1000.0
        enriched_raw.append(row + [f"{us:.3f}"])
        grouped.setdefault((pillar, family, n, d1, d2, d3, method), []).append(us)

    median_header = [
        "pillar", "family", "n", "dim1", "dim2", "dim3",
        "method", "samples", "median_us", "min_us", "max_us", "iqr_us",
    ]
    median_rows: list[list[str]] = []
    for key, vals in grouped.items():
        svals = sorted(vals)
        k = len(svals)
        q1 = svals[k // 4]
        q3 = svals[(3 * k) // 4]
        median_rows.append([
            *key,
            str(k),
            f"{median(svals):.3f}",
            f"{svals[0]:.3f}",
            f"{svals[-1]:.3f}",
            f"{(q3 - q1):.3f}",
        ])

    size_header = [
        "pillar", "family", "n", "cert_metric", "cert_val",
        "baseline_metric", "baseline_val", "ratio_or_bound", "notes",
    ]

    write_tsv(output / "raw_samples.tsv", raw_header, enriched_raw)
    write_tsv(output / "medians.tsv", median_header, median_rows)
    write_tsv(output / "sizes.tsv", size_header, size_rows)
    (output / "checks.txt").write_text("\n".join(info_lines) + "\n", encoding="utf-8")

    env_meta["files"] = {
        p.name: sha256(p) for p in sorted(output.iterdir()) if p.is_file() and p.name != "environment.json"
    }
    (output / "environment.json").write_text(json.dumps(env_meta, indent=2) + "\n", encoding="utf-8")

    print("\n=== MEDIANS ===")
    print((output / "medians.tsv").read_text(encoding="utf-8"))
    print("=== SIZES ===")
    print((output / "sizes.tsv").read_text(encoding="utf-8"))


if __name__ == "__main__":
    main()
