"""Run each Linux measurement in a fresh process inside the build cgroup."""
import csv
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
BINARY = ROOT / "target/release/run_scaling_suite"
# HFHSS_CASES=headline measures only the rows that README and the notes quote; the full sweep is the default.
SUBSET = os.getenv("HFHSS_CASES", "full")
# HFHSS_BOX names the machine in the result file. The original sweep ran on hbox (i9-12900) and keeps its checks.
BOX = os.getenv("HFHSS_BOX", "hbox")
RESULT = ROOT / ("results/scaling_hbox.json" if (SUBSET, BOX) == ("full", "hbox") else f"results/validation_{SUBSET}_{BOX}.json")
GROUP = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[1][1:]
HZ = os.sysconf("SC_CLK_TCK")
SAMPLES = 101


def headline_cases():
    for method in ("tm", "m1"):
        for h in (1, 16):
            yield ["matrix", method, 128, h, 16, SAMPLES]
    for t in (64, 256):
        for method in ("full", "adjoint"):
            yield ["epoch", method, t, SAMPLES]
    for batch in (1, 32):
        yield ["network", 16, 0, batch, SAMPLES]
    for mode, cores in (("pubk", 3), ("pubk", 16), ("shk", 3), ("shk", 22)):
        yield ["gdn", mode, 128, 16, 64, cores, 31]


def cases():
    if SUBSET == "headline":
        yield from headline_cases()
        return
    if SUBSET != "full":
        raise SystemExit(f"unknown HFHSS_CASES={SUBSET!r} (full or headline)")
    for d in (32, 64, 128, 256, 512):
        for method in ("tm", "m1", "ozaki", "bsgs", "gemm"):
            yield ["matrix", method, d, 16, 16, SAMPLES]
    for h in (1, 4, 8, 32):
        for method in ("tm", "m1", "ozaki", "bsgs"):
            yield ["matrix", method, 128, h, 16, SAMPLES]
    for t in (1, 4, 16, 64, 256, 1024):
        for method in ("full", "adjoint"):
            yield ["epoch", method, t, SAMPLES]
    for cores in (1, 2, 4, 8, 16, 22):
        for rtt in (0, 250, 5000, 30000):
            for batch in (1, 32):
                yield ["network", cores, rtt, batch, SAMPLES]
    for mode in ("pubk", "shk"):
        for cores in (3, 16, 22):
            yield ["gdn", mode, 128, 16, 64, cores, 31]


def usage():
    with open("/proc/stat") as f:
        ticks = list(map(int, f.readline().split()[1:9]))
    busy = sum(ticks) - ticks[3] - ticks[4]
    ours = int((GROUP / "cpu.stat").read_text().splitlines()[0].split()[1])
    return time.monotonic(), busy / HZ, ours / 1e6


def external(before, after):
    seconds, cpu, ours = (b - a for a, b in zip(before, after))
    return max(0, (cpu - ours) / seconds)


def ready():
    before = usage()
    time.sleep(2)
    return external(before, usage()) <= 0.20


def aggregate_rss():
    total = 0
    for pid in (GROUP / "cgroup.procs").read_text().split():
        if int(pid) == os.getpid():
            continue
        try:
            with open(f"/proc/{pid}/statm") as f:
                total += int(f.read().split()[1]) * os.sysconf("SC_PAGE_SIZE") // 1024
        except (FileNotFoundError, ProcessLookupError):
            pass
    return total


def capture(case):
    if case[0] == "network":
        cores = case[1]
    elif case[0] == "gdn":
        cores = case[5]
    elif case[0] == "matrix":
        cores = 16
    else:
        cores = 1
    cmd = ["taskset", "-c", f"0-{cores-1}", str(BINARY), *map(str, case)]
    first = before = usage()
    peak_other = peak_rss = 0
    with tempfile.TemporaryFile() as out:
        child = subprocess.Popen(cmd, stdout=out)
        while child.poll() is None:
            peak_rss = max(peak_rss, aggregate_rss())
            time.sleep(0.05)
            after = usage()
            if after[0] - before[0] >= 1:
                peak_other = max(peak_other, external(before, after))
                before = after
        if child.returncode:
            raise subprocess.CalledProcessError(child.returncode, cmd)
        out.seek(0)
        row = json.load(out)
    after = usage()
    if after[0] - before[0] >= 0.25:
        peak_other = max(peak_other, external(before, after))
    avg = external(first, after)
    if peak_other > 0.50 or avg > 0.20:
        print(f"Discarding contested capture (external CPU {avg:.2f} mean, {peak_other:.2f} peak)", flush=True)
        return None
    row.update(command=case, external_mean_cores=round(avg, 3),
               external_peak_cores=round(peak_other, 3), sampled_group_rss_kib=peak_rss)
    return row


def save(result):
    RESULT.parent.mkdir(exist_ok=True)
    tmp = RESULT.with_suffix(".tmp")
    tmp.write_text(json.dumps(result, indent=2) + "\n")
    tmp.replace(RESULT)
    if result["rows"]:
        fields = [k for k, v in result["rows"][0].items() if not isinstance(v, list)]
        with RESULT.with_suffix(".csv").open("w", newline="") as f:
            writer = csv.DictWriter(f, fields, extrasaction="ignore", lineterminator="\n")
            writer.writeheader()
            writer.writerows(result["rows"])


def main():
    cpu = next(l.split(":")[1].strip() for l in Path("/proc/cpuinfo").read_text().splitlines() if l.startswith("model name"))
    compiler = subprocess.check_output(["rustc", "+1.99.1", "-V"], text=True).strip()
    cpus = sorted(os.sched_getaffinity(0))
    mem_max = (GROUP / "memory.max").read_text().strip()
    if BOX == "hbox":
        if "i9-12900" not in cpu or cpus != list(range(22)) or mem_max != str(8 << 30):
            raise SystemExit("Expected the i9-12900 build scope with CPUs 0-21 and an 8 GiB cap")
    elif not set(range(22)) <= set(cpus) or mem_max == "max":
        raise SystemExit("Expected CPUs 0-21 in the affinity mask and a finite cgroup memory cap")
    build = json.loads(subprocess.check_output([BINARY, "buildinfo"]))
    worker_build = json.loads(subprocess.check_output([BINARY.with_name("custodian_worker"), "buildinfo"]))
    if worker_build != build:
        raise SystemExit(f"run_scaling_suite and custodian_worker were built differently: {build} vs {worker_build}")
    native_cfg = subprocess.check_output(["rustc", "+1.99.1", "--print", "cfg", "-C", "target-cpu=native"], text=True)
    native = {l.split('"')[1] for l in native_cfg.splitlines() if l.startswith('target_feature="')}
    probed = set(build["probed_features"])
    have = set(build["target_features"])
    problems = []
    if build["target_cpu"] != "native":
        problems.append(f"effective target-cpu is {build['target_cpu']!r}")
    if have != native & probed:
        problems.append(f"compiled-in features differ from this host's native set: "
                        f"missing {sorted(native & probed - have)}, extra {sorted(have - native)}")
    if build["opt_level"] != "3" or build["profile_debug"] not in ("0", "false") or build["debug_assertions"]:
        problems.append(f"profile opt-level {build['opt_level']}, debug {build['profile_debug']}, "
                        f"debug assertions {build['debug_assertions']}")
    if build["codegen_overrides"]:
        problems.append(f"rustflags override codegen behind the profile: {build['codegen_overrides']}")
    if build["rustc"] != compiler:
        problems.append(f"built by {build['rustc']!r}, not {compiler!r}")
    if problems:
        raise SystemExit("Timing runs need a release build with -C target-cpu=native for this host: " + "; ".join(problems))
    disk = subprocess.check_output(["findmnt", "-n", "-o", "FSTYPE", "-T", os.getenv("HFHSS_WAL_DIR", "/var/tmp")], text=True).strip()
    if disk != "ext4":
        raise SystemExit(f"Expected disk-backed ext4 for the WAL, got {disk!r}; point HFHSS_WAL_DIR at an ext4 directory")
    digest = hashlib.sha256(BINARY.read_bytes() + BINARY.with_name("custodian_worker").read_bytes() + Path(__file__).read_bytes()).hexdigest()
    jobs = list(cases())
    if RESULT.exists():
        result = json.loads(RESULT.read_text())
        if result["executable_and_driver_sha256"] != digest:
            raise SystemExit("Existing capture belongs to a different build")
        here = dict(box=BOX, cpu=cpu, cpus=len(os.sched_getaffinity(0)), kernel=platform.release(),
                    memory_limit_bytes=int(mem_max), build=build, compiler=compiler, wal_filesystem=disk,
                    case_set=SUBSET)
        if any(result.get(k) != v for k, v in here.items()):
            raise SystemExit("Existing capture was taken on a different machine or cgroup; refusing to merge rows")
    else:
        live = json.loads(subprocess.check_output([BINARY, "validate"]))
        result = dict(box=BOX, cpu=cpu, cpus=len(os.sched_getaffinity(0)), compiler=compiler, build=build,
                      kernel=platform.release(), wal_filesystem=disk, memory_limit_bytes=int(mem_max), executable_and_driver_sha256=digest, case_set=SUBSET,
                      requested_cases=len(jobs), validation=live, rows=[])
        save(result)
    for case in jobs:
        if any(row["command"] == case for row in result["rows"]):
            continue
        waiting = 0
        while True:
            if ready():
                print("Measuring", *case, flush=True)
                row = capture(case)
                if row is not None:
                    result["rows"].append(row)
                    save(result)
                    break
            if waiting % 10 == 0:
                print("Waiting for idle CPUs", flush=True)
            waiting += 1
            time.sleep(10)
    print("Complete", len(jobs), flush=True)


if __name__ == "__main__":
    main()
