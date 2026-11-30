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


def parse_cpus(spec):
    out = set()
    for part in spec.split(","):
        lo, _, hi = part.partition("-")
        out.update(range(int(lo), int(hi or lo) + 1))
    return sorted(out)


# The benchmark runs only on MEAS, a fixed core set (HFHSS_CPUS; hbox keeps 0-21). Only those cores have to be idle:
# load elsewhere on the box is recorded, never waited on. A case with n threads is pinned to the first n cores of MEAS.
MEAS = parse_cpus(os.getenv("HFHSS_CPUS", "0-21"))
IDLE_MIN = float(os.getenv("HFHSS_IDLE_MIN", "0.97"))  # per-core idle fraction each MEAS core needs before a case
IDLE_WINDOW = 2.0
IDLE_TIMEOUT = float(os.getenv("HFHSS_IDLE_TIMEOUT", "600"))
FOREIGN_MEAN_MAX = 0.10  # cores of foreign CPU on MEAS, mean over a capture
FOREIGN_PEAK_MAX = 0.50  # cores of foreign CPU on MEAS, worst one-second window


def core_ticks():
    ticks = {}
    for line in Path("/proc/stat").read_text().splitlines():
        name, *vals = line.split()
        if name.startswith("cpu") and name != "cpu":
            v = list(map(int, vals[:8]))
            ticks[int(name[3:])] = (sum(v) - v[3] - v[4], sum(v))
    return ticks


def busy_seconds(a, b, cores):
    return sum(b[c][0] - a[c][0] for c in cores) / HZ


def idle_fractions(window=IDLE_WINDOW):
    a = core_ticks()
    time.sleep(window)
    b = core_ticks()
    return {c: round(1 - (b[c][0] - a[c][0]) / max(1, b[c][1] - a[c][1]), 4) for c in MEAS}


def running_on(cores):
    """Runnable tasks whose last CPU is in `cores`: (pid, comm, cpu)."""
    hits = []
    for d in Path("/proc").iterdir():
        if not d.name.isdigit():
            continue
        try:
            raw = (d / "stat").read_text()
        except OSError:
            continue
        comm = raw[raw.index("(") + 1:raw.rindex(")")]
        f = raw[raw.rindex(")") + 2:].split()
        if f[0] == "R" and int(f[36]) in cores and int(d.name) != os.getpid():
            hits.append((int(d.name), comm, int(f[36])))
    return hits


def wait_idle(timeout=IDLE_TIMEOUT):
    """Waits until every MEAS core is idle; returns the per-core idle fractions, or None on timeout."""
    deadline = time.monotonic() + timeout
    while True:
        idle = idle_fractions()
        if all(v >= IDLE_MIN for v in idle.values()):
            return idle
        if time.monotonic() >= deadline:
            return None
        busy = {c: v for c, v in idle.items() if v < IDLE_MIN}
        print(f"Waiting for measurement cores {sorted(busy)} (idle {busy})", flush=True)
        time.sleep(5)


def tree_cpu_seconds(root):
    """CPU seconds of `root` and its live descendants, including descendants they have reaped."""
    children = {}
    stats = {}
    for d in Path("/proc").iterdir():
        if not d.name.isdigit():
            continue
        try:
            raw = (d / "stat").read_text()
        except OSError:
            continue
        f = raw[raw.rindex(")") + 2:].split()
        pid = int(d.name)
        children.setdefault(int(f[1]), []).append(pid)
        stats[pid] = sum(map(int, f[11:15]))
    total, todo = 0, [root]
    while todo:
        pid = todo.pop()
        total += stats.get(pid, 0)
        todo.extend(children.get(pid, []))
    return total / HZ


def pin_self():
    """Keeps this driver off the measurement cores when the affinity mask allows it."""
    outside = sorted(set(os.sched_getaffinity(0)) - set(MEAS))
    os.sched_setaffinity(0, outside or MEAS)
    return outside


def run_pinned(cmd, cores):
    """Runs `cmd` pinned to `cores` (a prefix of MEAS) and returns (stdout, stats). Foreign CPU on MEAS is the busy
    time of the MEAS cores minus the CPU time of the benchmark's own process tree, which is confined to MEAS."""
    assert set(cores) <= set(MEAS)
    cmd = ["taskset", "-c", ",".join(map(str, cores)), *cmd]
    rusage0 = os.times()
    t0 = ticks0 = None
    peak_foreign = peak_rss = 0.0
    with tempfile.TemporaryFile() as out:
        t0, ticks0 = time.monotonic(), core_ticks()
        child = subprocess.Popen(cmd, stdout=out)
        last_t, last_ticks, last_ours = t0, ticks0, 0.0
        while child.poll() is None:
            time.sleep(0.05)
            peak_rss = max(peak_rss, aggregate_rss())
            now = time.monotonic()
            if now - last_t >= 1:
                ticks, ours = core_ticks(), tree_cpu_seconds(child.pid)
                foreign = (busy_seconds(last_ticks, ticks, MEAS) - (ours - last_ours)) / (now - last_t)
                peak_foreign = max(peak_foreign, foreign)
                last_t, last_ticks, last_ours = now, ticks, ours
        t1, ticks1 = time.monotonic(), core_ticks()
        rusage1 = os.times()
        ours_total = (rusage1.children_user + rusage1.children_system) - (rusage0.children_user + rusage0.children_system)
        out.seek(0)
        stdout = out.read()
    if child.returncode:
        raise subprocess.CalledProcessError(child.returncode, cmd)
    mean_foreign = max(0.0, (busy_seconds(ticks0, ticks1, MEAS) - ours_total) / (t1 - t0))
    stats = dict(measurement_cpus=list(cores), foreign_mean_cores=round(mean_foreign, 3),
                 foreign_peak_cores=round(max(0.0, peak_foreign), 3), loadavg=os.getloadavg(),
                 sampled_group_rss_kib=int(peak_rss))
    stats["contested"] = mean_foreign > FOREIGN_MEAN_MAX or peak_foreign > FOREIGN_PEAK_MAX
    return stdout, stats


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


def case_cores(case):
    n = {"network": lambda: case[1], "gdn": lambda: case[5], "matrix": lambda: 16}.get(case[0], lambda: 1)()
    if n > len(MEAS):
        raise SystemExit(f"case {case} needs {n} cores; HFHSS_CPUS has {len(MEAS)}")
    return MEAS[:n]


def capture(case):
    idle = wait_idle()
    if idle is None:
        busy = running_on(set(MEAS))
        raise SystemExit(f"Measurement cores {MEAS} did not go idle within {IDLE_TIMEOUT:.0f} s; running there: {busy[:20]}")
    stdout, stats = run_pinned([str(BINARY), *map(str, case)], case_cores(case))
    if stats["contested"]:
        print(f"Discarding contested capture {stats}", flush=True)
        return None
    row = json.loads(stdout)
    row.update(command=case, pre_case_idle=idle, **{k: v for k, v in stats.items() if k != "contested"})
    return row


SPIN = ["sh", "-c", "for i in 1 2 3 4; do timeout 3 sh -c 'while :; do :; done' & done; wait"]


def intruder(core):
    return subprocess.Popen(["taskset", "-c", str(core), "sh", "-c", "while :; do :; done"])


def self_test_isolation():
    """Tooth for the isolation check. With a busy loop pinned onto a measurement core the harness must refuse to
    start (idle check) and must discard a capture; with it pinned outside the measurement set it must accept."""
    outside = pin_self()
    if not outside:
        raise SystemExit("self-test needs at least one allowed core outside HFHSS_CPUS")
    report = dict(measurement_cpus=MEAS, outside_cpus=outside)
    if wait_idle(timeout=120) is None:
        raise SystemExit("self-test inconclusive: measurement cores not idle before the test")
    work = MEAS[1:5]
    for where, core in (("inside", MEAS[0]), ("outside", outside[0])):
        p = intruder(core)
        try:
            time.sleep(1)
            refused = wait_idle(timeout=10) is None
            _, stats = run_pinned(SPIN, work)
        finally:
            p.kill()
            p.wait()
        report[where] = dict(intruder_cpu=core, idle_check_refused=refused, capture=stats)
        print(where, report[where], flush=True)
        time.sleep(3)
    ok = (report["inside"]["idle_check_refused"] and report["inside"]["capture"]["contested"]
          and not report["outside"]["idle_check_refused"] and not report["outside"]["capture"]["contested"])
    report["passed"] = ok
    print(json.dumps(report), flush=True)
    if not ok:
        raise SystemExit("isolation self-test FAILED: the harness does not separate load on and off its cores")
    return report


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
    elif not set(MEAS) <= set(cpus) or len(MEAS) < 22 or mem_max == "max":
        raise SystemExit(f"Expected HFHSS_CPUS ({MEAS}, at least 22 cores) inside the affinity mask {cpus} "
                         f"and a finite cgroup memory cap")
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
    if set(cpus) - set(MEAS):
        isolation = self_test_isolation()
    else:
        pin_self()
        isolation = dict(skipped="no allowed core outside the measurement set to place the outside intruder on")
    if RESULT.exists():
        result = json.loads(RESULT.read_text())
        if result["executable_and_driver_sha256"] != digest:
            raise SystemExit("Existing capture belongs to a different build")
        here = dict(box=BOX, cpu=cpu, cpus=len(cpus), measurement_cpus=MEAS, kernel=platform.release(),
                    memory_limit_bytes=int(mem_max), build=build, compiler=compiler, wal_filesystem=disk,
                    case_set=SUBSET)
        if any(result.get(k) != v for k, v in here.items()):
            raise SystemExit("Existing capture was taken on a different machine or cgroup; refusing to merge rows")
    else:
        if wait_idle() is None:
            raise SystemExit(f"Measurement cores {MEAS} did not go idle; running there: {running_on(set(MEAS))[:20]}")
        live, _ = run_pinned([str(BINARY), "validate"], MEAS)
        live = json.loads(live)
        result = dict(box=BOX, cpu=cpu, cpus=len(cpus), measurement_cpus=MEAS, isolation_self_test=isolation,
                      idle_min=IDLE_MIN, foreign_limits_cores=[FOREIGN_MEAN_MAX, FOREIGN_PEAK_MAX],
                      compiler=compiler, build=build,
                      kernel=platform.release(), wal_filesystem=disk, memory_limit_bytes=int(mem_max), executable_and_driver_sha256=digest, case_set=SUBSET,
                      requested_cases=len(jobs), validation=live, rows=[])
        save(result)
    for case in jobs:
        if any(row["command"] == case for row in result["rows"]):
            continue
        for attempt in range(20):
            print("Measuring", *case, flush=True)
            row = capture(case)
            if row is not None:
                result["rows"].append(row)
                save(result)
                break
            time.sleep(10)
        else:
            raise SystemExit(f"case {case}: 20 contested captures in a row; not archiving a contested row")
    print("Complete", len(jobs), flush=True)


if __name__ == "__main__":
    import sys
    if sys.argv[1:] == ["--self-test-isolation"]:
        self_test_isolation()
    else:
        main()
