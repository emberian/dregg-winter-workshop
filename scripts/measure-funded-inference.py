#!/usr/bin/env python3
"""Measure one private local demo per run, emitting JSON lines without token contents.

Use --synthetic --single for a smoke test, or --registered --tokens 2 with
DREGG_BONSAI_2B_GGUF set to compare the first and second paid steps.
CPU deltas and phase boundaries are sampled. A process that starts and exits
between samples can be missed. Summed RSS can count shared pages twice.
"""
import argparse
from http.client import HTTPConnection
import json
import math
import os
from pathlib import Path
import re
import selectors
import signal
import subprocess
import sys
import tempfile
import time

from funded_build import check_fresh

ROOT = Path(__file__).resolve().parents[1]
EXE = Path(os.getenv("CARGO_TARGET_DIR", ROOT / "target")) / "debug/examples/funded_inference"


def report(**fields):
    print(json.dumps(fields, separators=(",", ":")), flush=True)


def cpu_seconds(value):
    """Darwin MM:SS.hh, Linux [DD-]HH:MM:SS."""
    days, _, clock = value.rpartition("-")
    seconds = 0.0
    for part in clock.split(":"):
        seconds = seconds * 60 + float(part)
    return int(days or 0) * 86400 + seconds


def processes(pid):
    # A private session makes the controller PID both its process group
    # (Darwin) and its session ID (Linux). Never request argument strings.
    out = subprocess.check_output(
        ["ps", "-g", str(pid), "-o", "pid=,ppid=,rss=,time="],
        text=True, env={**os.environ, "LC_ALL": "C"}, timeout=5,
    )
    stats = {}
    for line in out.splitlines():
        child, parent, rss, cpu = line.split()
        child = int(child)
        if child != pid and int(parent) != pid:
            continue
        used = cpu_seconds(cpu)
        if sys.platform.startswith("linux"):
            # Linux ps drops fractional seconds. Keep sub-second worker CPU.
            try:
                fields = Path(f"/proc/{child}/stat").read_text().rsplit(")", 1)[1].split()
                used = (int(fields[11]) + int(fields[12])) / os.sysconf("SC_CLK_TCK")
            except (OSError, ValueError, IndexError):
                pass  # ps saw the process just as it exited.
        stats[child] = (int(rss), used)
    if pid not in stats:
        raise RuntimeError("controller exited during sampling")
    return stats


class Meter:
    def __init__(self, pid, started):
        self.pid, self.started, self.previous = pid, started, {}
        self.phase, self.since = "startup", started
        self.peaks, self.cpu, self.samples = [0, 0, 0], [0.0, 0.0], 0
        self.session_peak, self.next_report = 0, started + 30

    def sample(self):
        stats = processes(self.pid)
        rss = [0, 0]
        for pid, (size, seconds) in stats.items():
            role = int(pid != self.pid)
            rss[role] += size
            self.cpu[role] += max(0, seconds - self.previous.get(pid, (0, 0))[1])
        self.previous = stats
        self.samples += 1
        self.peaks = list(map(max, self.peaks, [*rss, sum(rss)]))
        self.session_peak = max(self.session_peak, sum(rss))
        now = time.monotonic()
        if now >= self.next_report:
            # Keep cold model setup visible even before the local URL exists.
            report(progress=self.phase, elapsed_s=round(now - self.started),
                   controller_kib=rss[0], worker_kib=rss[1] or None,
                   observed_peak_kib=self.session_peak)
            self.next_report = now + 30

    def enter(self, phase):
        if phase == self.phase:
            return
        now = time.monotonic()
        if self.samples:
            report(phase=self.phase, wall_ms=round(1000 * (now - self.since)), samples=self.samples,
                   controller_peak_kib=self.peaks[0], worker_peak_kib=self.peaks[1] or None,
                   combined_peak_kib=self.peaks[2], controller_cpu_s=round(self.cpu[0], 3),
                   worker_cpu_s=round(self.cpu[1], 3) if self.peaks[1] else None)
        self.phase, self.since = phase, now
        self.peaks, self.cpu, self.samples = [0, 0, 0], [0.0, 0.0], 0


def wait_ready(proc, meter, interval, timeout):
    deadline = time.monotonic() + timeout
    with selectors.DefaultSelector() as ready:
        ready.register(proc.stdout, selectors.EVENT_READ)
        while time.monotonic() < deadline:
            meter.sample()
            if ready.select(interval):
                url = proc.stdout.readline().strip()
                match = re.fullmatch(r"http://127\.0\.0\.1:(\d+)/", url)
                if not match:
                    raise RuntimeError("expected a loopback controller URL, check binary and model selection")
                meter.sample()
                return int(match[1])
    raise TimeoutError("model setup timed out")


def exercise(port, meter, args):
    def request(op, version=None, tick=None):
        label = f"{op}.{tick}" if tick else op
        meter.enter(label)
        meter.sample()
        until = time.monotonic() + args.timeout
        path = op
        while True:
            conn = HTTPConnection("127.0.0.1", port, timeout=10)
            try:
                headers = {"Origin": f"http://127.0.0.1:{port}", "X-Workshop": "local"}
                if path != "state":
                    headers["X-Workshop-Version"] = version
                conn.request("GET" if path == "state" else "POST", "/" + path, headers=headers)
                reply = conn.getresponse()
                state = json.load(reply)
            finally:
                conn.close()
            meter.sample()
            if reply.status == 200 and not state.get("error"):
                return state
            if reply.status != 202 or state.get("busy") != op:
                raise RuntimeError(f"{label} refused by controller (HTTP {reply.status})")
            if time.monotonic() >= until:
                raise TimeoutError(f"{label} timed out")
            stage = state["stage"]
            if stage not in ("working", "preparing", "proving", "verifying", "stopping"):
                raise RuntimeError("unknown controller stage")
            meter.enter(label if stage == "working" else f"{label}.{stage}")
            path = "state"  # Never repeat a purchase.
            time.sleep(args.interval)

    measure_lease(request, meter, args)


def measure_lease(request, meter, args, clock=time.monotonic):
    """Account only for distinct accepted draws that survive final collection."""
    state = request("state")
    if state["phase"] != "ready" or state["real2b"] != (not args.synthetic):
        raise RuntimeError("unexpected demo model or API, rebuild the example")
    if state["projections"] != (17 if args.synthetic else 97) or (not args.synthetic and
            state["modelCommitment"] != "24b224a6f503d08ba673e5636604edb6c1148588ed0d000e356dd9decfaa1a8e"):
        raise RuntimeError("unexpected model registration")
    pins = ("modelCommitment", "tier", "projections", "real2b")
    identity = tuple(state[k] for k in pins)
    report(tier=state["tier"], projections=state["projections"], registered=args.registered,
           synthetic=args.synthetic, retry_at=args.retry_at)
    accepted = []

    def transition(op, phase, pending=False, tick=None):
        nonlocal state
        previous = state
        state = request(op, previous["version"], tick)
        if (state["phase"] != phase or state["pending"] != pending or state["interrupted"]
                or tuple(state[k] for k in pins) != identity
                or state["tokens"][:len(accepted)] != accepted
                or len(state["tokens"]) != len(accepted) + int(tick is not None)
                or state["paid"] != 2 * len(state["tokens"])
                or (state["pid"] is not None) != (phase == "live")):
            raise RuntimeError(f"unexpected {op} result or receipt history")

    transition("fund", "live")
    funded = clock()
    acknowledged = []
    for tick in range(1, args.tokens + 1):
        retry = tick == args.retry_at
        pid = state["pid"]
        started = clock()
        transition("drop" if retry else "step", "offline" if retry else "live", retry, tick)
        item = state["tokens"][-1]
        if (item["tick"] != tick or item["bytes"] <= 0
                or not re.fullmatch("[a-f0-9]{64}", item["sha256"])):
            raise RuntimeError("invalid receipt")
        recovery = 0
        if retry:
            interrupted = clock()
            pending = state["tokens"]
            transition("resume", "live", tick=tick)
            if state["tokens"] != pending or state["pid"] == pid:
                raise RuntimeError("resume changed history or failed to replace the worker")
            recovery = clock() - interrupted
        accepted.append(item)
        now = clock()
        acknowledged.append(now)
        report(tick=tick, response_bytes=item["bytes"], setup_ms=item["setupMs"],
               response_ms=item["responseMs"], verification_ms=item["verificationMs"],
               total_ms=item["ms"], retry_ms=round(1000 * recovery),
               acknowledged_at_ms=round(1000 * (now - meter.started)),
               delivery_ms=round(1000 * (now - started)))
    transition("disconnect", "offline")
    collecting = clock()
    transition("collect", "settled")
    finished = clock()
    meter.enter("done")
    if state["recovered"] != 140 - state["paid"]:
        raise RuntimeError("settled balances disagree")
    n = len(accepted)
    elapsed = finished - meter.started
    report(paid=state["paid"], recovered=state["recovered"], observed_peak_kib=meter.session_peak,
           elapsed_ms=round(1000 * elapsed), accepted_tokens=n,
           first_ack_ms=round(1000 * (acknowledged[0] - meter.started)),
           subsequent_mean_ms=round(1000 * (acknowledged[-1] - acknowledged[0]) / (n - 1), 2)
           if n > 1 else None,
           proof_response_bytes_per_token=sum(r["bytes"] for r in accepted) / n,
           funded_to_ack_ms=round(1000 * (acknowledged[-1] - funded)),
           collect_ms=round(1000 * (finished - collecting)),
           last_ack_to_collection_ms=round(1000 * (finished - acknowledged[-1])),
           lease_ms_per_token=round(1000 * elapsed / n, 2),
           lease_tokens_per_second=round(n / elapsed, 9))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--synthetic", action="store_true")
    mode.add_argument("--registered", action="store_true")
    count = parser.add_mutually_exclusive_group()
    count.add_argument("--single", dest="tokens", action="store_const", const=1)
    count.add_argument("--tokens", type=int, choices=range(1, 6))
    parser.set_defaults(tokens=1)
    parser.add_argument("--retry-at", type=int, help="drop payment after this draw and restart before continuing")
    parser.add_argument("--interval", type=float, help="sampling period in seconds")
    parser.add_argument("--timeout", type=int, default=3600, help="per-operation deadline in seconds")
    args = parser.parse_args()
    if args.retry_at is not None and not 1 <= args.retry_at <= args.tokens:
        parser.error("--retry-at must name a requested draw")
    if args.synthetic == ("DREGG_BONSAI_2B_GGUF" in os.environ):
        parser.error("select --synthetic or set DREGG_BONSAI_2B_GGUF, exclusively")
    if args.interval is None:
        args.interval = 0.1 if args.synthetic else 0.5
    if not math.isfinite(args.interval) or not 0.02 <= args.interval <= 10 or args.timeout <= 0:
        parser.error("expected --interval 0.02 to 10 and a positive timeout")
    if not __debug__:
        parser.error("enable assertions for measurement controls")
    check_fresh(ROOT, EXE)
    cmd = [EXE]
    if args.synthetic:
        cmd.append("--synthetic")
    if args.registered:
        cmd.append("--registered")
    with tempfile.TemporaryDirectory() as tmp:
        env = {**os.environ, "TMPDIR": tmp, "DSIG_THREADS": "2"}
        start = time.monotonic()
        with subprocess.Popen(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                              text=True, start_new_session=True) as proc:
            meter = Meter(proc.pid, start)
            try:
                port = wait_ready(proc, meter, args.interval, args.timeout)
                exercise(port, meter, args)
            finally:
                if proc.poll() is None:
                    try:
                        os.killpg(proc.pid, signal.SIGTERM)
                    except ProcessLookupError:
                        pass


if __name__ == "__main__":
    main()
