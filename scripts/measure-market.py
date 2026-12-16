#!/usr/bin/env python3
"""Measure one local service_network purchase on Linux. No child logs are retained.

CPU totals use reaped process-tree rusage. Role CPU (scheduler ticks), concurrent
RSS peaks (shared pages counted per process), and active wall time (union within
one role) are sampled estimates. Short processes may be missed. Role wall times
can overlap. Short voucher-collection workers may exit between polls. Unknown
counts include children seen only before exec (CPU only, no inherited RSS).
The final auditor's response bytes exclude retries and idle replay.
Private accounting only. Neither the bill nor these timings authorize payment.
"""
import argparse
import json
import os
from pathlib import Path
import re
import resource
import runpy
import signal
import subprocess
import tempfile
import threading
import time

FLAGS = {b"--operator": "operator", b"--worker": "worker", b"--continue": "controller",
         b"--audit": "auditor", b"--audit-idle": "auditor"}
HZ = os.sysconf("SC_CLK_TCK")
PAGE_KIB = os.sysconf("SC_PAGE_SIZE") // 1024


class Samples:
    def __init__(self, start):
        self.last = start
        self.count = 0
        self.roles = {name: dict(cpu_ms=0, peak_rss_kib=0, wall_ms=0, processes=0, samples=0)
                      for name in ("controller", "operator", "worker", "auditor", "unknown")}
        self.seen = {}
        self.unresolved = {}

    def finish(self):
        # A child may disappear before its executable was ever observable.
        unknown = self.roles["unknown"]
        unknown["processes"] = len(self.unresolved)
        unknown["cpu_ms"] = sum(self.unresolved.values()) * 1000 / HZ
        expected = {"controller": 2, "operator": 3, "auditor": 2}
        if any(self.roles[name]["processes"] != count for name, count in expected.items()):
            raise MeasurementError("Incomplete controller, operator or auditor samples.")

    def sample(self, root):
        now = time.monotonic()
        pending = [(root, None, os.getpid())]
        visited = set()
        rss = {}
        while pending:
            pid, parent_flag, parent_pid = pending.pop()
            if pid in visited:
                continue
            visited.add(pid)
            path = Path("/proc") / str(pid)
            try:
                # Fields after the parenthesized command begin with field 3 (state).
                fields = (path / "stat").read_bytes().rsplit(b") ", 1)[1].split()
                # Verify parentage across PID reuse, including children
                # that have started a separate session or process group.
                if int(fields[1]) != parent_pid:
                    continue
                key = (pid, fields[19])  # PID and birth tick
                ticks = int(fields[11]) + int(fields[12])
                if key in self.seen:
                    flag, prev = self.seen[key]
                else:
                    flag, prev = None, 0
                    if pid != root:
                        try:
                            with (path / "cmdline").open("rb") as f:
                                argv = f.read(4096).split(b"\0")
                        except PermissionError:
                            argv = []
                        # The second position accommodates a script interpreter in tests.
                        flag = next((a for a in argv[1:3] if a in FLAGS), None)
                        # fork inherits argv and RSS until exec. There are no
                        # recursive participants in this purchase. In particular,
                        # a child of --continue must exec before it becomes a worker.
                        if flag is None or flag == parent_flag:
                            self.unresolved[key] = ticks
                            continue
                    self.unresolved.pop(key, None)
                    self.roles[FLAGS.get(flag, "controller")]["processes"] += 1
                role = FLAGS.get(flag, "controller")
                self.seen[key] = (flag, ticks)
                self.roles[role]["cpu_ms"] += (ticks - prev) * 1000 / HZ
                rss[role] = rss.get(role, 0) + int(fields[21]) * PAGE_KIB
                # A Rust command can be started by any thread. Follow only this
                # purchase's descendants, including workers spawned after resume.
                for task in (path / "task").iterdir():
                    try:
                        pending.extend((int(child), flag, pid) for child in (task / "children").read_bytes().split())
                    except (FileNotFoundError, ProcessLookupError):
                        pass  # thread exited
            except (FileNotFoundError, ProcessLookupError):
                continue  # process exited
        for role, kib in rss.items():
            row = self.roles[role]
            row["wall_ms"] += (now - self.last) * 1000
            row["peak_rss_kib"] = max(row["peak_rss_kib"], kib)
            row["samples"] += 1
        self.count += 1
        self.last = now


class MeasurementError(Exception):
    """Only fixed diagnostics may escape the child-output reader."""


def audit_bytes(pipe, result):
    pattern = rb"fresh audit: ([0-9]{1,18}) response bytes, [0-9]+ pins bytes, ([24]) tokens, ([48]) paid, "
    at_start = True
    try:
        with pipe:
            for chunk in iter(lambda: pipe.readline(4096), b""):
                start, at_start = at_start, chunk.endswith(b"\n")
                if not start:
                    continue  # drain the remainder of a long line
                if chunk.startswith(b"DREGG_COST_V2 "):
                    cost = re.fullmatch(rb"DREGG_COST_V2" + rb" ([0-9]{1,18})" * 6, chunk.rstrip())
                    if cost is None or "cost_v2" in result:
                        result["reader_error"] = True
                        continue
                    fields = ("accepted_a", "accepted_b", "sent_a", "sent_b", "rate_a", "rate_b")
                    result["cost_v2"] = dict(zip(fields, map(int, cost.groups())))
                elif chunk.startswith(b"fresh audit:"):
                    match = re.match(pattern, chunk)
                    if not match or int(match[2]) * 2 != int(match[3]):
                        result["reader_error"] = True
                        continue
                    field = "idle_response_bytes" if match[2] == b"2" else "response_bytes"
                    if result.get(field) is not None:
                        result["reader_error"] = True
                    result[field] = int(match[1])
    except Exception:
        result["reader_error"] = True


def check_measurements(data):
    if data.get("reader_error") or not data["idle_response_bytes"] or not data["response_bytes"]:
        raise MeasurementError("Incomplete or malformed audit stream.")
    cost = data.get("cost_v2")
    if cost and (cost["accepted_a"] != data["idle_response_bytes"]
                 or cost["accepted_a"] + cost["accepted_b"] != data["response_bytes"]
                 or any(cost["sent_" + k] < cost["accepted_" + k] for k in "ab")):
        raise MeasurementError("Reported proof sizes disagree with the audits.")


def child_cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def measure(command, env, folder, interval):
    data = dict(schema="market.process.v1", response_bytes=None, idle_response_bytes=None, interval_ms=interval)
    before = child_cpu()
    start = time.monotonic()
    samples = Samples(start)
    with subprocess.Popen(command, cwd=folder, env=env, start_new_session=True,
                          stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                          stderr=subprocess.DEVNULL) as proc:
        try:
            reader = threading.Thread(target=audit_bytes, args=(proc.stdout, data), daemon=True)
            reader.start()
            while proc.poll() is None:
                samples.sample(proc.pid)
                try:
                    proc.wait(timeout=interval / 1000)
                except subprocess.TimeoutExpired:
                    pass
            elapsed = time.monotonic() - start
            reader.join(timeout=2)
            if reader.is_alive():
                raise MeasurementError("Unfinished audit stream.")
            if data.get("reader_error"):
                raise MeasurementError("Failed to read audit or cost stream.")
            if proc.returncode:
                raise ValueError("purchase failed")
        except BaseException:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            raise
    check_measurements(data)
    samples.finish()
    for row in samples.roles.values():
        for field in ("wall_ms", "cpu_ms"):
            row[field] = round(row[field], 3)
    data.update(roles=samples.roles, samples=samples.count, exit_code=proc.returncode,
                wall_ms=round(elapsed * 1000, 3), cpu_ms=round((child_cpu() - before) * 1000, 3))
    return data


def publish(target, data):
    with tempfile.TemporaryDirectory(dir=target.parent) as scratch:
        stage = Path(scratch) / "report"
        with stage.open("x") as out:
            json.dump(data, out, indent=2)
            out.write("\n")
        stage.chmod(0o600)
        os.link(stage, target)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exe", type=Path, required=True, help="local service_network binary")
    parser.add_argument("--output", type=Path, required=True, help="new private profile JSON")
    parser.add_argument("--bill", type=Path, help="also save the reconciled bill to a new private file")
    parser.add_argument("--tier", choices=["Everyday80", "Standard128"], default="Everyday80")
    parser.add_argument("--registered-local", type=Path, help="pinned model file (default synthetic)")
    parser.add_argument("--interval-ms", type=int, default=10)
    args = parser.parse_args()
    if not 2 <= args.interval_ms <= 1000 or not Path("/proc/thread-self/children").exists():
        parser.error("requires Linux procfs children and a sampling interval of 2–1000 ms")
    if args.bill and args.output.resolve() == args.bill.resolve():
        parser.error("choose separate new files for the bill and measurements")
    if any(os.path.lexists(t) or not t.parent.is_dir() for t in (args.output, args.bill) if t):
        parser.error("choose new files in existing directories")
    buyer = runpy.run_path(str(Path(__file__).with_name("buy-verified-service.py")))
    try:
        with tempfile.TemporaryDirectory() as folder:
            raw = Path(folder) / "audit.json"
            pin = Path(folder) / "order.pin"
            model = "registered" if args.registered_local else "synthetic"
            env = dict(DSIG_THREADS="2", RAYON_NUM_THREADS="2", DREGG_AUCTION_TIER=args.tier,
                       DREGG_SERVICE_BUDGET="20", TMPDIR=folder, DREGG_BILL=str(raw), DREGG_ORDER_PIN=str(pin))
            if args.registered_local:
                env["DREGG_BONSAI_2B_GGUF"] = str(args.registered_local.resolve(strict=True))
            mode = "--registered-local" if args.registered_local else "--synthetic"
            data = measure([args.exe.resolve(strict=True), mode], env, folder, args.interval_ms)
            if raw.is_symlink() or not raw.is_file() or raw.stat().st_size > 16384:
                raise ValueError("missing bill")
            if pin.is_symlink() or not pin.is_file() or pin.stat().st_size != 65:
                raise MeasurementError("Missing local controller pin.")
            order = pin.read_bytes()
            if not re.fullmatch(rb"[0-9a-f]{64}\n", order):
                raise MeasurementError("Malformed local controller pin.")
            bill = buyer["reconcile"](raw.read_bytes(), args.tier, model, order[:64].decode("ascii"))
            for field in ("tier", "model", "purchase_id", "verified_steps"):
                data[field] = bill[field]
        if args.bill:
            publish(args.bill, bill)
        publish(args.output, data)
    except MeasurementError as error:
        parser.exit(1, f"{error}\n")
    except (OSError, ValueError, buyer["Refused"]):
        parser.exit(1, "Local profiling failed. Check executable, model, bill and output destinations.\n")


if __name__ == "__main__":
    main()
