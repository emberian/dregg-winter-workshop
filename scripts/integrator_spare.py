#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""One temporary lb worker for an integrator. No checkout, build or verdict here.

Run serve in a dedicated lb workspace. The originating loop uses relay over
SSH, serially, and owns both the queue and the result. A lost lease is a retry.
"""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import select
import shutil
import socket
import subprocess
import sys
import time
import traceback

BASE = Path(__file__).resolve().parent
SLOTS = Path("/srv/ws/.slots")
ROOTS = {"dregg-burst-1": "/srv/lanes/dww-integ", "dregg-burst-3": "/home/hbox/lanes/dww-integ"}


def accepts(host, root):
    return root in ROOTS.values() if host == "dregg-burst-7" else host in ROOTS and root == ROOTS[host]


def pressure(running=False, need=0):
    if any(any((SLOTS / q).iterdir()) for q in ("q", "qk")):
        return "pool queue"
    if os.getloadavg()[0] >= (45 if running else 37):
        return "load"
    free = next(int(s.split()[1]) for s in Path("/proc/meminfo").read_text().splitlines() if s.startswith("MemAvailable:"))
    if socket.gethostname() == "dregg-burst-7":
        # The parent cap includes ordinary lane jobs. File cache can be reclaimed.
        pool = Path("/sys/fs/cgroup/lbd.slice")
        anon = int(dict(x.split() for x in (pool / "memory.stat").read_text().splitlines())["anon"])
        room = (int((pool / "memory.max").read_text()) - anon) >> 20
        if room < max(4096, need) or free < (max(8192, need) << 10):
            return "memory"
    elif free < (40 if running else 64) << 20:
        return "memory"
    if min(shutil.disk_usage(p).free for p in (BASE, "/")) < 60 << 30:
        return "disk"
    return ""


# Only mounts inside the child's private namespace. Its own PID 1 ends all
# descendants, including subprocesses that make a new process group.
MOUNT = r"""
set -e
base=$1 root=$2 own=$3 shared=$4
ip link set lo up
mount -t tmpfs tmpfs "$5"
mkdir -p "$root"/{batch/src,batch/target/debug,admissions,heavy-bins/"$own"}
bind() {
  mount --bind "$1" "$2"
  mount -o remount,bind,ro "$2"
}
bind "$base/src" "$root/batch/src"
bind "$base/debug" "$root/batch/target/debug"
bind "$base/job" "$root/heavy-bins/$own"
mount --bind "$base/admissions" "$root/admissions"
if [ "$shared" = 1 ]; then bind "$base/src" /w/dww; fi
cd "$CARGO_MANIFEST_DIR"
exec bash -c "$6"
"""


def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()[:20]


def execute(job, conn, output):
    root = job["root"]
    if not accepts(socket.gethostname(), root) or (BASE / "job/tree").read_text() != job["tree"]:
        raise ValueError("wrong batch")
    hashes = "".join(digest(BASE / "job" / n) for n in job["exes"])
    if hashlib.sha256(hashes.encode()).hexdigest()[:20] != job["bins"]:
        raise ValueError("wrong executable")
    reason = pressure()
    if reason:
        return {"retry": reason}
    scratch = BASE / "scratch"
    scratch.mkdir(exist_ok=True)
    env = dict(PATH="/usr/local/bin:/usr/sbin:/usr/bin:/bin", HOME=str(scratch),
               TMPDIR=str(scratch), DSIG_PIN="0", LANG="C.UTF-8")
    env.update(job["env"])
    argv = ["unshare", "--mount", "--propagation", "private", "--net", "--pid", "--fork",
            "--kill-child", "--mount-proc", "bash", "-c", MOUNT, "_", str(BASE), root, job["own"],
            str(int(bool(job["shared"]))), "/srv/lanes" if root.startswith("/srv/") else "/home", job["cmd"]]
    start = time.monotonic()
    cg = Path("/sys/fs/cgroup" + Path("/proc/self/cgroup").read_text().strip().split("::", 1)[1])
    peak = 0
    with subprocess.Popen(argv, stdout=output, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, env=env) as p:
        try:
            while p.poll() is None:
                reason = pressure(True)
                if select.select([conn], [], [], 0.5)[0]:
                    reason = "client gone"
                if time.monotonic() - start > job["limit"]:
                    reason = "time"
                if reason:
                    return {"retry": reason}
                peak = max(peak, int((cg / "memory.current").read_text()) >> 20)
        finally:
            if p.poll() is None:
                p.kill()  # only our live unshare child, which owns this PID namespace
    return {"rc": p.returncode, "secs": round(time.monotonic() - start, 2), "peak": peak}


def reply(c, meta):
    c.sendall(json.dumps(meta).encode() + b"\n")


def claim(primary):
    """SSH stdin stays open for the whole loan. Primary polls every ten seconds."""
    demand = BASE / "primary"
    if primary:
        demand.touch()
    with (BASE / "writer").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return
        if not primary and demand.exists() and time.time() - demand.stat().st_mtime < 25:
            return
        print("ready", flush=True)
        sys.stdin.buffer.read()


def serve():
    if socket.gethostname() not in (*ROOTS, "dregg-burst-7"):
        raise RuntimeError("not a spare worker")
    os.nice(15)
    with (BASE / "lock").open("a") as lock, socket.socket(socket.AF_UNIX) as listener:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        (BASE / "socket").unlink(missing_ok=True)
        listener.bind(str(BASE / "socket"))
        listener.listen(1)
        tree = None
        while True:
            conn, _ = listener.accept()
            with conn:
                try:
                    conn.settimeout(30)
                    job = json.loads(conn.makefile("rb").readline(65536))
                    if "probe" in job:
                        # Invalidate before the writer touches the previous mirror.
                        if (job.get("root"), job["probe"]) != tree:
                            tree = None
                        reply(conn, {"retry": pressure(need=job.get("need", 0)), "tree": tree and tree[1]})
                        continue
                    with (BASE / "last.log").open("w+b") as output:
                        result = execute(job, conn, output)
                        tree = (job["root"], job["tree"])
                        print(time.strftime("%F %T"), job["own"], tree, result, flush=True)
                        reply(conn, result)
                        output.seek(0)
                        with conn.makefile("wb") as stream:
                            shutil.copyfileobj(output, stream)
                except Exception:
                    traceback.print_exc()


def relay():
    with socket.socket(socket.AF_UNIX) as c:
        c.connect(str(BASE / "socket"))
        c.sendall(sys.stdin.buffer.read() + b"\n")
        with c.makefile("rb") as stream:
            shutil.copyfileobj(stream, sys.stdout.buffer)


if __name__ == "__main__":
    {"serve": serve, "relay": relay, "primary": lambda: claim(True), "fallback": lambda: claim(False)}[sys.argv[1]]()
