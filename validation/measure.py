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


def clamp_threads(case):
    """Caps a case's thread count at the measurement set's size. Rows are keyed by the requested case and store
    both it (`command_requested`) and what actually ran (`command`)."""
    case = list(case)
    i = {"network": 1, "gdn": 5, "matrix": 4}.get(case[0])
    if i is not None:
        case[i] = min(case[i], len(PRIMARY))
    return case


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


def core_ticks():
    ticks = {}
    for line in Path("/proc/stat").read_text().splitlines():
        name, *vals = line.split()
        if name.startswith("cpu") and name != "cpu":
            v = list(map(int, vals[:8]))
            ticks[int(name[3:])] = (sum(v) - v[3] - v[4], sum(v))
    return ticks


def parse_cpus(spec):
    out = set()
    for part in spec.split(","):
        lo, _, hi = part.partition("-")
        out.update(range(int(lo), int(hi or lo) + 1))
    return sorted(out)


# The benchmark runs only on MEAS, a fixed core set (HFHSS_CPUS; hbox keeps 0-21). Only those cores have to be idle:
# load elsewhere on the box is recorded, never waited on. A case with n threads is pinned to the first n cores of MEAS.
def sibling_group(c):
    """The logical CPUs of the physical core behind CPU c (one element without SMT)."""
    return tuple(parse_cpus(Path(f"/sys/devices/system/cpu/cpu{c}/topology/thread_siblings_list").read_text().strip()))


def busy_fraction_by_core(window=5.0):
    a = core_ticks()
    time.sleep(window)
    b = core_ticks()
    return {c: (b[c][0] - a[c][0]) / max(1, b[c][1] - a[c][1]) for c in b}


def foreign_mean_limit(n):
    """Diffuse foreign CPU allowed on an n-core measurement set, in cores (mean over a capture, and the set's total
    busy load before one): a fixed floor plus 5% of each core for background spread thinly over every core. A single
    foreign thread holding a measurement core is caught separately (HOLDER_MAX), however quiet the rest is."""
    return 0.10 + 0.05 * n


HOLDER_MAX = 0.30  # cores: one foreign thread averaging more than this on the measurement set over a capture contests it
# Foreign threads at nice >= NICED (other lanes' builds run at nice 15 under swarm-build) get about 36/1024 of a core
# against one of our nice-0 threads, so they fill our idle gaps rather than take our time. Their CPU on the measurement
# set is recorded separately and does not contest a capture; the self-test's niced trial checks that the workload
# still gets its CPU next to one.
NICED = 10


def choose_cpus(spec):
    """`auto` adds whole physical cores (all their hardware threads) from the quietest up, by busy fraction over 5 s,
    each thread at least AUTO_IDLE_MIN idle, while the set's total busy load stays within foreign_mean_limit of its
    size, and keeps at least AUTO_OUTSIDE allowed logical CPUs outside for the driver and the box's own work; it exits
    with status 75 (temporary failure) below 5 physical cores.
    `auto:N` takes the N least busy allowed cores. Anything else is an explicit core list."""
    if not spec.startswith("auto"):
        return parse_cpus(spec)
    allowed = sorted(os.sched_getaffinity(0))
    frac = busy_fraction_by_core()
    ranked = sorted(allowed, key=lambda c: (frac[c], c))
    if spec == "auto":
        # whole physical cores only: a case runs on one hardware thread per core and its siblings are watched
        groups = sorted({sibling_group(c) for c in allowed if set(sibling_group(c)) <= set(allowed)},
                        key=lambda g: (sum(frac[c] for c in g), g))
        chosen, total, cap = [], 0.0, len(allowed) - AUTO_OUTSIDE
        for g in groups:
            n = len(chosen) + len(g)
            if n > cap or any(1 - frac[c] < AUTO_IDLE_MIN for c in g) or total + sum(frac[c] for c in g) > foreign_mean_limit(n):
                continue
            chosen += list(g)
            total += sum(frac[c] for c in g)
        if len({sibling_group(c) for c in chosen}) < 5:
            print(f"no quiet core set: {len(chosen)} logical CPUs fit the noise budget; "
                  f"idle fraction by core {dict((c, round(1 - frac[c], 3)) for c in allowed)}", flush=True)
            raise SystemExit(75)
        return sorted(chosen)
    else:
        n = int(spec.partition(":")[2])
        if len(allowed) < n + 1:
            raise SystemExit(f"HFHSS_CPUS={spec}: need {n} measurement cores plus one outside, allowed {allowed}")
    return sorted(ranked[:n])


AUTO_IDLE_MIN = 0.90  # idle fraction a core needs to be chosen by HFHSS_CPUS=auto
AUTO_OUTSIDE = int(os.getenv("HFHSS_AUTO_OUTSIDE", "8"))
# Before a case: no measurement core may be held by a task (idle below CORE_IDLE_MIN; a busy loop drives its core to
# about 0), and the set's total busy load must be within the foreign-mean limit below.
CORE_IDLE_MIN = float(os.getenv("HFHSS_CORE_IDLE_MIN", "0.80"))
MEAS = choose_cpus(os.getenv("HFHSS_CPUS", "0-21"))
# One hardware thread per physical core runs work (PRIMARY); the other threads of those cores (SIBLINGS_OF) are watched:
# a busy SMT sibling slows a core's work even when it takes none of its CPU time (measured in the self-test).
_groups = sorted({tuple(x for x in sibling_group(c) if x in MEAS) for c in MEAS})
PRIMARY = sorted(g[0] for g in _groups)
SIBLINGS_OF = {g[0]: list(g[1:]) for g in _groups}
SMT_SIBLINGS_OUTSIDE_SET = sorted({x for c in MEAS for x in sibling_group(c)} - set(MEAS))
IDLE_WINDOW = 2.0
IDLE_TIMEOUT = float(os.getenv("HFHSS_IDLE_TIMEOUT", "600"))
DEADLINE = time.monotonic() + float(os.getenv("HFHSS_DEADLINE", "5400"))  # whole run, idle waits included
CAPTURE_TIMEOUT = float(os.getenv("HFHSS_CAPTURE_TIMEOUT", "900"))
# Foreign CPU allowed on MEAS, in cores: a fixed floor plus a per-core allowance for the background noise that a
FOREIGN_MEAN_MAX = foreign_mean_limit(len(MEAS))
FOREIGN_PEAK_MAX = 0.50 + 0.08 * len(MEAS)


def busy_seconds(a, b, cores):
    return sum(b[c][0] - a[c][0] for c in cores) / HZ


def idle_fractions(window=IDLE_WINDOW, cores=None):
    """Per measurement core, the fraction of the window not used by un-niced work. CPU of threads at nice >= NICED
    (charged to the core they last ran on) counts as idle, for the reason given at NICED, except on the SMT siblings
    of `cores` (of every primary when `cores` is None), where it counts as busy."""
    watched = watched_for(cores)
    ta, _ = thread_sample()
    a = core_ticks()
    time.sleep(window)
    b = core_ticks()
    tb, _ = thread_sample()
    niced = {}
    for tid, (tgid, ticks, cpu, comm, nice) in tb.items():
        if nice >= NICED and tgid != os.getpid() and cpu not in watched:
            niced[cpu] = niced.get(cpu, 0) + ticks - ta.get(tid, (tgid, ticks))[1]
    return {c: round(1 - max(0, b[c][0] - a[c][0] - niced.get(c, 0)) / max(1, b[c][1] - a[c][1]), 4) for c in MEAS}


def running_on(cores):
    """Runnable threads whose last CPU is in `cores`: (pid, tid, comm, cpu). Diagnostic only."""
    hits = []
    for d in Path("/proc").glob("[0-9]*/task/[0-9]*"):
        try:
            raw = (d / "stat").read_text()
        except OSError:
            continue
        comm = raw[raw.index("(") + 1:raw.rindex(")")]
        f = raw[raw.rindex(")") + 2:].split()
        if f[0] == "R" and int(f[36]) in cores and int(d.parent.parent.name) != os.getpid():
            hits.append((int(d.parent.parent.name), int(d.name), comm, int(f[36])))
    return hits


def watched_for(cores):
    """The SMT siblings, inside the measurement set, of `cores` (of every primary when `cores` is None)."""
    return {x for c in (PRIMARY if cores is None else cores) for x in SIBLINGS_OF.get(c, [])}


def quiet(idle):
    """The pre-case gate: no measurement core held by a task, and the set's total busy load within the limit."""
    return all(v >= CORE_IDLE_MIN for v in idle.values()) and sum(1 - v for v in idle.values()) <= FOREIGN_MEAN_MAX


def wait_idle(timeout=IDLE_TIMEOUT, cores=None):
    """Waits until the measurement set is quiet; returns the per-core idle fractions, or None on timeout."""
    deadline = min(time.monotonic() + timeout, DEADLINE)
    while True:
        idle = idle_fractions(cores=cores)
        if quiet(idle):
            return idle
        if time.monotonic() >= deadline:
            return None
        print(f"Waiting for measurement cores: total busy {sum(1 - v for v in idle.values()):.3f} cores "
              f"(limit {FOREIGN_MEAN_MAX:.3f}), held {sorted(c for c, v in idle.items() if v < CORE_IDLE_MIN)}", flush=True)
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
    """Moves this driver off the measurement cores, so that its own sampling is never charged to them."""
    outside = sorted(set(os.sched_getaffinity(0)) - set(MEAS))
    if not outside:
        raise SystemExit(f"no allowed core outside the measurement set {MEAS} for the driver")
    os.sched_setaffinity(0, outside)
    return outside


def zombie_cpu_seconds(pid):
    """utime + stime + cutime + cstime of an exited, not yet reaped child: its own CPU and every descendant it
    reaped."""
    raw = Path(f"/proc/{pid}/stat").read_text()
    return sum(map(int, raw[raw.rindex(")") + 2:].split()[11:15])) / HZ


def thread_sample():
    """Every thread on the box: tid -> (tgid, cpu ticks, last cpu, comm); and pid -> ppid."""
    threads, parent = {}, {}
    for d in Path("/proc").glob("[0-9]*/task/[0-9]*/stat"):
        try:
            raw = d.read_text()
        except OSError:
            continue
        f = raw[raw.rindex(")") + 2:].split()
        tgid, tid = int(d.parent.parent.parent.name), int(d.parent.name)
        threads[tid] = (tgid, int(f[11]) + int(f[12]), int(f[36]), raw[raw.index("(") + 1:raw.rindex(")")], int(f[16]))
        if tid == tgid:
            parent[tgid] = int(f[1])
    return threads, parent


def tree_pids(root, parent):
    kids = {}
    for pid, pp in parent.items():
        kids.setdefault(pp, []).append(pid)
    out, todo = set(), [root]
    while todo:
        pid = todo.pop()
        out.add(pid)
        todo.extend(kids.get(pid, []))
    return out


def foreign_threads(before, after, ours, dt, sensitive=()):
    """Foreign CPU on the measurement set between two samples, charged to each thread's last core: (the busiest
    un-niced foreign thread as (cores, tid, comm, cpu), total niced foreign cores, total un-niced foreign cores, and
    each un-niced foreign thread's CPU seconds on the set keyed by (tid, comm)).
    A thread absent from `before`, or whose counter went backwards (tid reuse), is charged its whole count. Niced
    threads on a `sensitive` CPU (an SMT sibling of a core the case runs on) count as un-niced."""
    worst, niced, unniced, per = (0.0, None, None, None), 0.0, 0.0, {}
    for tid, (tgid, ticks, cpu, comm, nice) in after.items():
        if tgid in ours or cpu not in MEAS:
            continue
        prev = before.get(tid)
        delta = ticks - prev[1] if prev is not None and prev[0] == tgid and ticks >= prev[1] else ticks
        rate = delta / HZ / dt
        if nice >= NICED and cpu not in sensitive:
            niced += rate
        else:
            unniced += rate
            if delta:
                per[(tid, comm)] = delta / HZ
            if rate > worst[0]:
                worst = (rate, tid, comm, cpu)
    return worst, niced, unniced, per


def window(last, now, last_ticks, ticks, ours_delta, last_threads, threads, mine, sensitive=()):
    """One sampling window of a capture: (diffuse foreign cores after niced, worst thread, niced cores, per-thread
    CPU seconds). Foreign CPU
    on the set that no sampled thread accounts for (threads that ran on a measurement core and moved off before the
    sample, or lived and died inside the window) is charged as one 'unattributed' holder."""
    dt = now - last
    worst, niced, unniced, per = foreign_threads(last_threads, threads, mine, dt, sensitive)
    gross = (busy_seconds(last_ticks, ticks, MEAS) - ours_delta) / dt
    residual = gross - niced - unniced
    if residual > worst[0]:
        worst = (residual, None, "unattributed", None)
    if residual > 0:
        per[(None, "unattributed")] = residual * dt
    return gross - niced, worst, niced, per


def run_pinned(cmd, cores):
    """Runs `cmd` pinned to `cores` (a subset of MEAS) in its own session and returns (stdout, stats). Diffuse foreign
    CPU on MEAS is the busy time of the MEAS cores minus the CPU time of the benchmark's own process tree, which is
    confined to MEAS; the tree's total is read from the exited child before it is reaped. Each second, every thread
    outside that tree (and outside this driver) is charged to the core it last ran on; the busiest one is the
    holder figure."""
    assert set(cores) <= set(MEAS)
    sensitive = watched_for(cores)
    cmd = ["taskset", "-c", ",".join(map(str, cores)), *cmd]
    peak_foreign = peak_rss = 0.0
    with tempfile.TemporaryFile() as out:
        threads0, _ = thread_sample()
        t0, ticks0 = time.monotonic(), core_ticks()
        child = subprocess.Popen(cmd, stdout=out, start_new_session=True)
        last_t, last_ticks, last_ours, last_threads = t0, ticks0, 0.0, threads0
        holder, niced_s, per_thread = (0.0, None, None, None), 0.0, {}
        limit = min(t0 + CAPTURE_TIMEOUT, DEADLINE)
        while True:
            if os.waitid(os.P_PID, child.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT) is not None:
                break
            if time.monotonic() > limit:
                os.killpg(child.pid, 9)
                child.wait()
                raise SystemExit(f"{cmd} exceeded its time limit; killed its process group")
            time.sleep(0.05)
            peak_rss = max(peak_rss, aggregate_rss())
            now = time.monotonic()
            if now - last_t >= 1:
                ticks, ours = core_ticks(), tree_cpu_seconds(child.pid)
                threads, parent = thread_sample()
                mine = tree_pids(child.pid, parent) | {os.getpid()}
                diffuse, worst, niced, per = window(last_t, now, last_ticks, ticks, ours - last_ours, last_threads,
                                                    threads, mine, sensitive)
                holder = max(holder, worst, key=lambda h: h[0])
                for k, v in per.items():
                    per_thread[k] = per_thread.get(k, 0.0) + v
                niced_s += niced * (now - last_t)
                peak_foreign = max(peak_foreign, diffuse)
                last_t, last_ticks, last_ours, last_threads = now, ticks, ours, threads
        t1, ticks1 = time.monotonic(), core_ticks()
        threads, parent = thread_sample()
        ours_total = zombie_cpu_seconds(child.pid)
        if t1 - last_t > 0.05:  # the tail after the last one-second sample
            mine = tree_pids(child.pid, parent) | {os.getpid()}
            diffuse, worst, niced, per = window(last_t, t1, last_ticks, ticks1, ours_total - last_ours, last_threads,
                                                threads, mine, sensitive)
            holder = max(holder, worst, key=lambda h: h[0])
            for k, v in per.items():
                per_thread[k] = per_thread.get(k, 0.0) + v
            niced_s += niced * (t1 - last_t)
            if t1 - last_t >= 0.25:  # shorter tails are too coarse at 100 ticks per second for a peak
                peak_foreign = max(peak_foreign, diffuse)
        child.wait()
        out.seek(0)
        stdout = out.read()
    if child.returncode:
        raise subprocess.CalledProcessError(child.returncode, cmd)
    busy = busy_seconds(ticks0, ticks1, MEAS)
    mean_foreign = (busy - ours_total - niced_s) / (t1 - t0)
    # the sustained holder: the foreign thread with the most CPU on the set over the whole capture, per second of it
    top = max(per_thread.items(), key=lambda kv: kv[1], default=((None, None), 0.0))
    sustained = top[1] / (t1 - t0)
    stats = dict(measurement_cpus=list(cores), watched_smt_siblings=sorted(sensitive), seconds=round(t1 - t0, 3), meas_busy_cpu_s=round(busy, 3),
                 own_cpu_s=round(ours_total, 3), niced_foreign_cpu_s=round(niced_s, 3), foreign_mean_cores=round(mean_foreign, 3),
                 foreign_peak_cores=round(peak_foreign, 3), worst_foreign_thread_cores=round(sustained, 3),
                 worst_foreign_thread=list(top[0]), worst_foreign_thread_one_second=[round(holder[0], 3), *holder[1:]],
                 loadavg=os.getloadavg(),
                 sampled_group_rss_kib=int(peak_rss))
    # a strongly negative figure means our own tree ran off the measurement set: just as untrustworthy
    stats["contested"] = (mean_foreign > FOREIGN_MEAN_MAX or peak_foreign > FOREIGN_PEAK_MAX
                          or mean_foreign < -FOREIGN_MEAN_MAX or sustained > HOLDER_MAX)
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
    n = {"network": lambda: case[1], "gdn": lambda: case[5], "matrix": lambda: case[4]}.get(case[0], lambda: 1)()
    if n > len(PRIMARY):
        raise SystemExit(f"case {case} needs {n} cores; the measurement set has {len(PRIMARY)} physical cores")
    return PRIMARY[:n]


def capture(requested):
    case = clamp_threads(requested)
    idle = wait_idle(cores=case_cores(case))
    if idle is None:
        busy = running_on(set(MEAS))
        raise SystemExit(f"Measurement cores {MEAS} did not go idle within {IDLE_TIMEOUT:.0f} s; running there: {busy[:20]}")
    stdout, stats = run_pinned([str(BINARY), *map(str, case)], case_cores(case))
    if stats["contested"]:
        print(f"Discarding contested capture {stats}", flush=True)
        return None
    row = json.loads(stdout)
    row.update(command=case, command_requested=list(requested), pre_case_idle=idle, **{k: v for k, v in stats.items() if k != "contested"})
    return row


SPIN = ["sh", "-c", "for i in 1 2 3 4; do timeout 3 sh -c 'while :; do :; done' & done; wait"]


def fixed_work(iterations):
    """Four counting loops of a fixed length: their wall time, not their CPU share, is what a slowdown would show in."""
    loop = f"i=0; while [ $i -lt {iterations} ]; do i=$((i+1)); done"
    return ["sh", "-c", f"for i in 1 2 3 4; do sh -c '{loop}' & done; wait"]


def smt_siblings(cores):
    """The other hardware threads, inside the measurement set, of the physical cores behind `cores`."""
    return sorted({x for c in cores for x in SIBLINGS_OF.get(c, [])})


def intruder(core, nice=0):
    return subprocess.Popen(["taskset", "-c", str(core), "nice", "-n", str(nice), "sh", "-c", "while :; do :; done"])


def self_test_isolation():
    """Negative check of the isolation check. Busy loops pinned onto measurement cores, one on a core the workload does
    not use, or one on each of the four cores the workload runs on, must make the idle check refuse and the capture be
    discarded. With no busy loop, and with one on a core outside the measurement set, both must accept. Foreign load
    below FOREIGN_MEAN_MAX is not detected by design; the trials put load well above it."""
    if len(PRIMARY) < 5:
        raise SystemExit(f"self-test needs at least 5 physical measurement cores, have {PRIMARY}")
    outside = pin_self()
    report = dict(measurement_cpus=MEAS, outside_cpus=outside, foreign_limits_cores=[FOREIGN_MEAN_MAX, FOREIGN_PEAK_MAX])
    if wait_idle(timeout=120, cores=PRIMARY[:5]) is None:
        raise SystemExit("self-test inconclusive: measurement cores not idle before the test")
    work = PRIMARY[1:5]
    trials = (("baseline", [], 0), ("inside_unused", [PRIMARY[0]], 0), ("inside_workload", list(work), 0),
              ("inside_workload_niced", list(work), 15), ("outside", [outside[0]], 0))
    want_refuse = {"baseline": False, "inside_unused": True, "inside_workload": True, "inside_workload_niced": False,
                   "outside": False}

    def trial(where, cores, nice):
        procs = [intruder(c, nice) for c in cores]
        try:
            time.sleep(1)
            idle = idle_fractions(cores=work)
            refused = not quiet(idle)
            if refused:
                print(f"  idle gate refused: total busy {sum(1 - v for v in idle.values()):.3f} (limit "
                      f"{FOREIGN_MEAN_MAX:.3f}), held {[c for c, v in idle.items() if v < CORE_IDLE_MIN]}", flush=True)
            _, stats = run_pinned(SPIN, work)
        finally:
            for p in procs:
                p.kill()
                p.wait()
        time.sleep(3)
        return dict(intruder_cpus=cores, intruder_nice=nice, idle_check_refused=refused,
                    intruder_cores_idle=[idle.get(c) for c in cores], capture=stats)

    # Trials that must refuse get one attempt and must refuse it. Trials that must accept get up to five, because the
    # box's own sporadic load (a desktop thread waking for a second) can rightly contest one; every attempt is kept.
    for where, cores, nice in trials:
        attempts = []
        for _ in range(1 if want_refuse[where] else 5):
            attempts.append(trial(where, cores, nice))
            print(where, attempts[-1], flush=True)
            a = attempts[-1]
            if want_refuse[where] or (not a["idle_check_refused"] and not a["capture"]["contested"]):
                break
        report[where] = dict(attempts[-1], attempts=len(attempts), earlier=attempts[:-1])
    ok = all(report[w]["idle_check_refused"] == r and report[w]["capture"]["contested"] == r for w, r in want_refuse.items())
    # nice-15 busy loops on all four workload cores: neither the idle check nor the capture is contested, the loops are
    # recorded as niced foreign CPU, and the workload still gets at least 90% of its CPU next to them
    nt = report["inside_workload_niced"]
    ok = ok and not nt["idle_check_refused"] and not nt["capture"]["contested"]
    ok = ok and nt["capture"]["own_cpu_s"] >= 0.9 * 12 and nt["capture"]["niced_foreign_cpu_s"] > 0
    # the refusals must come from the busy loops' own cores, not from noise elsewhere
    ok = ok and all(v < CORE_IDLE_MIN for w in ("inside_unused", "inside_workload") for v in report[w]["intruder_cores_idle"])
    # the workload really burned its 4 x 3 s, and was counted as ours (not foreign); sharing all four cores with busy
    # loops it gets about half of each
    own_min = {"baseline": 0.8 * 12, "outside": 0.8 * 12, "inside_unused": 0.8 * 12, "inside_workload": 0.35 * 12}
    ok = ok and all(report[w]["capture"]["own_cpu_s"] >= m for w, m in own_min.items())
    ok = ok and all(abs(report[w]["capture"]["foreign_mean_cores"]) <= FOREIGN_MEAN_MAX for w in ("baseline", "outside"))
    # the busy loops show up as foreign: about one core alone, about two when four of them share the workload's cores
    ok = ok and report["inside_unused"]["capture"]["foreign_mean_cores"] >= 0.7
    ok = ok and report["inside_workload"]["capture"]["foreign_mean_cores"] >= 1.0
    # and as holders: a busy loop alone on its core is charged about a full core, sharing one about half
    ok = ok and report["inside_unused"]["capture"]["worst_foreign_thread_cores"] >= 0.7
    ok = ok and report["inside_workload"]["capture"]["worst_foreign_thread_cores"] >= 0.35
    ok = ok and all(report[w]["capture"]["worst_foreign_thread_cores"] <= HOLDER_MAX for w in ("baseline", "outside"))
    # Niced load on a core's own hardware thread is not counted as contention (NICED); on its SMT sibling it is. Time
    # fixed work (calibrated counting loops on the four workload threads) alone, next to nice-15 loops on the same
    # threads, and next to nice-15 loops on their SMT siblings. Same threads: the capture must be accepted and finish
    # within 10% of the time alone (best of three). Siblings: the capture must be refused, and the slowdown is recorded
    # (it is what makes watching them necessary).
    t = time.monotonic()
    subprocess.run(["taskset", "-c", str(work[0]), "sh", "-c", "i=0; while [ $i -lt 200000 ]; do i=$((i+1)); done"],
                   check=True)
    iterations = max(200000, int(200000 * 2.5 / max(0.05, time.monotonic() - t)))
    siblings = smt_siblings(work)
    timing = dict(iterations=iterations, siblings=siblings)
    for where, cores, tries in (("alone", [], 3), ("niced_same_cores", list(work), 3), ("niced_smt_siblings", siblings, 1)):
        best, contested = None, []
        for _ in range(tries):
            procs = [intruder(c, 15) for c in cores]
            try:
                time.sleep(0.5)
                _, stats = run_pinned(fixed_work(iterations), work)
            finally:
                for p in procs:
                    p.kill()
                    p.wait()
            best = stats["seconds"] if best is None else min(best, stats["seconds"])
            contested.append(stats["contested"])
            time.sleep(2)
        timing[where] = best
        timing[where + "_contested"] = contested
    timing["slowdown_same_cores"] = round(timing["niced_same_cores"] / timing["alone"], 3)
    timing["slowdown_smt_siblings"] = round(timing["niced_smt_siblings"] / timing["alone"], 3) if siblings else None
    report["niced_timing"] = timing
    print("niced_timing", timing, flush=True)
    ok = ok and timing["slowdown_same_cores"] <= 1.10 and not all(timing["niced_same_cores_contested"])
    if siblings:
        ok = ok and all(timing["niced_smt_siblings_contested"])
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
    if BOX == "hbox" and os.getenv("HFHSS_CPUS") is None:  # the original whole-scope hbox sweep
        if "i9-12900" not in cpu or not set(range(22)) < set(cpus) or mem_max != str(8 << 30):
            raise SystemExit("Expected the i9-12900 build scope with CPUs 0-21 plus a driver core, and an 8 GiB cap")
    elif not set(MEAS) <= set(cpus) or len(MEAS) < 6 or mem_max == "max":
        raise SystemExit(f"Expected HFHSS_CPUS ({MEAS}, at least 6 cores) inside the affinity mask {cpus} "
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
    isolation = self_test_isolation()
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
        for attempt in range(5):
            if wait_idle() is None:
                raise SystemExit(f"Measurement cores {MEAS} did not go idle; running there: {running_on(set(MEAS))[:20]}")
            live, vstats = run_pinned([str(BINARY), "validate"], PRIMARY)
            if not vstats["contested"]:
                break
            print(f"Discarding contested validate {vstats}", flush=True)
            time.sleep(10)
        else:
            raise SystemExit("validate: 5 contested runs in a row; not archiving it")
        live = dict(json.loads(live), isolation=vstats)
        result = dict(box=BOX, cpu=cpu, cpus=len(cpus), measurement_cpus=MEAS, primary_cpus=PRIMARY,
                      watched_smt_siblings=SIBLINGS_OF, smt_siblings_outside_set=SMT_SIBLINGS_OUTSIDE_SET,
                      isolation_self_test=isolation,
                      core_idle_min=CORE_IDLE_MIN, auto_idle_min=AUTO_IDLE_MIN, foreign_limits_cores=[FOREIGN_MEAN_MAX, FOREIGN_PEAK_MAX], holder_max_cores=HOLDER_MAX,
                      compiler=compiler, build=build,
                      kernel=platform.release(), wal_filesystem=disk, memory_limit_bytes=int(mem_max), executable_and_driver_sha256=digest, case_set=SUBSET,
                      requested_cases=len(jobs), validation=live, rows=[])
        save(result)
    for case in jobs:
        if any(row.get("command_requested", row["command"]) == case for row in result["rows"]):
            continue
        for attempt in range(5):
            print("Measuring", *case, flush=True)
            row = capture(case)
            if row is not None:
                result["rows"].append(row)
                save(result)
                break
            time.sleep(10)
        else:
            raise SystemExit(f"case {case}: 5 contested captures in a row; not archiving a contested row")
    print("Complete", len(jobs), flush=True)


if __name__ == "__main__":
    import sys
    if sys.argv[1:] == ["--self-test-isolation"]:
        self_test_isolation()
    else:
        main()
