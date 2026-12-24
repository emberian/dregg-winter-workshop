#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Check your files against origin/main, now, on hbox: no lock, no queue, no tree of your own.

  scripts/check.py lean <file.lean>...                  each file elaborated, what it imports built first
  scripts/check.py cargo <crate> [cargo check args...]  `cargo check -p <crate>` (--lib unless you name targets)
  scripts/check.py test <crate> [lib|test:<n>|bin:<n>] <filters...>     the tests those filters match
  scripts/check.py run '<command>'                      one command in the Rust tree, with the Lean projects' builds
  scripts/check.py status                               the trees, their commits, the checks running

Options, anywhere before a `--`:
  --with <path>        lay your copy of a file or directory over main (repeat it; a path you deleted is removed)
  --as <file> <path>   lay <file> there instead (your version of a file that also holds another lane's edits)
  --patch <file>       apply a patch (-p1) after that
  --at <rev>           against this commit instead of the newest one built
  --mem <GB> (8; tests 12)   --limit <minutes> (10; tests and run 20; at most 60)   --jobs <n> (6)   --lane <name>
What follows `--` goes to the test executable (`-- --nocapture`), or to cargo check.

A generated artifact that main needs and the integrator has not emitted yet is taken from your checkout.
The Lean files you name are laid over main by themselves. The last line says green, red, oom or timeout, the
seconds, and the commit it was against; the exit code is 0 for green alone. A red against a commit that main has
left behind is tried again on the tip of main in the same view, and the second answer is the one that counts.

How. A follower on hbox keeps two trees on the tip of origin/main, one for Rust (src and target) and one for Lean
(src with every project's .lake), on a btrfs image, and takes a read-only snapshot after each step. A check mounts
a private overlay on the newest snapshot, at the tree's own path so that cargo and Lake find everything fresh,
writes your files into it, runs in a cgroup with its own memory cap and time limit, and throws the overlay away.
Nothing it does reaches the tree or another check. Ending this command ends the check.

From a checkout of trjitt the same command (by its path here) checks that repository's Lean: `lean <file>`, and
`run '<command>'` in its tree.

  scripts/check.py deploy | stop [trjitt]        install this on hbox and (re)start the follower; stop it by its PID file
"""
import contextlib
import fcntl
import io
import json
import os
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tarfile
import threading
import time
import traceback
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import integrator as I

BASE = Path("/home/hbox/lanes/dww-check")
CODE = BASE / "code"
# The other repositories it serves, each with a Lean tree alone: where from, what one build makes, the default cap in GB.
OTHERS = {"trjitt": ("https://github.com/emberian/trjitt.git", 20,
                     "Trjitt libleansvm_jit trjitt trjitt-check-env trjitt-emit-direct-rdna2 trjitt-decompile trjitt-slot-spec trjitt-simd8-image trjitt-analyze")}


def serve_repo(name):
    """This process works for one repository: this one (""), or one of OTHERS, whose trees are under its name."""
    global REPO, W, GENS, VIEWS, LOGS
    REPO, W = name, BASE / name if name else BASE
    # What checks write is on the plain disk: overlays take a file system's one rename lock at each copy, and
    # twenty of them on the image stood in line for it behind btrfs's own commits.
    GENS, VIEWS, LOGS = W / "gens", BASE.with_name("dww-check-views") / (name or "workshop"), W / "logs"


serve_repo("")
SLICE, SLICE_GB, FLOOR_GB = "dwwcheck.slice", 80, 25
CARGO = "nightly-2026-09-17-x86_64-unknown-linux-gnu"     # cargo alone; rustc is the pinned one


# ---------------------------------------------------------------------------------------------
# hbox: scopes, snapshots
# ---------------------------------------------------------------------------------------------
def tool_env():
    h = "/home/hbox"
    e = {"HOME": h, "USER": "hbox", "LANG": "C.UTF-8", "TERM": "dumb",
         "PATH": f"{BASE}/bin:" + ":".join(f"{h}/{p}" for p in (".cargo/bin", ".elan/bin", ".local/bin", ".foundry/bin",
                 ".local/share/solana/install/active_release/bin")) + ":/usr/local/bin:/usr/bin:/bin",
         "XDG_RUNTIME_DIR": f"/run/user/{os.getuid()}", "MATHLIB_CACHE_DIR": str(W / "cache/mathlib")}
    return e | I.BUILD_ENV | {"CARGO_TARGET_DIR": str(W / "rust/target")} | I.sbf_env(I.SBF / "current")


def threads(n):
    return {k: str(n) for k in ("CARGO_BUILD_JOBS", "RAYON_NUM_THREADS", "RUST_TEST_THREADS", "LEAN_NUM_THREADS", "DSIG_THREADS")}


def scope(name, mem, limit_s, weight, argv):
    """argv in a scope of the system manager, in the service's own slice. sudo keeps no environment."""
    return ["sudo", "-n", "systemd-run", "--scope", "--quiet", "--collect", f"--unit={name}", f"--slice={SLICE}",
            "-p", f"MemoryMax={mem}G", "-p", "MemorySwapMax=0", "-p", f"CPUWeight={weight}", "-p", f"RuntimeMaxSec={limit_s}",
            "-p", "OOMPolicy=continue", "--", *argv]


def as_user(argv):
    return ["setpriv", f"--reuid={os.getuid()}", f"--regid={os.getgid()}", "--init-groups", *argv]


def cgroup():
    return Path("/sys/fs/cgroup" + Path("/proc/self/cgroup").read_text().strip().split("::")[1])


def free_gb(p):
    v = os.statvfs(p)
    return v.f_bavail * v.f_frsize >> 30


def snapshot(kind, commit, info):
    """A read-only snapshot of a tree, then the older ones nothing uses are dropped."""
    n = f"{kind}-{time.strftime('%m%d%H%M%S')}-{commit[:9]}"
    subprocess.run(["sudo", "-n", "btrfs", "-q", "subvolume", "snapshot", "-r", str(W / kind), str(GENS / n)], check=True, stdout=subprocess.DEVNULL)
    t = GENS / f"{n}.new"
    t.write_text(json.dumps({"commit": commit, "at": time.time(), **info}))
    t.replace(GENS / f"{n}.json")
    for old in sorted(GENS.glob(f"{kind}-*.json"))[:-1]:
        with open(old) as f:
            try:
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                continue                                      # a check is on it
            old.unlink()
            subprocess.run(["sudo", "-n", "btrfs", "-q", "subvolume", "delete", str(old.with_suffix(""))], check=False, stdout=subprocess.DEVNULL)


def newest(kind):
    """The newest snapshot of a tree: (its path, what is known of it, the file whose lock keeps it)."""
    for _ in range(20):
        js = sorted(GENS.glob(f"{kind}-*.json"))
        if js:
            with contextlib.suppress(FileNotFoundError):
                f = open(js[-1])
                fcntl.flock(f, fcntl.LOCK_SH)
                if js[-1].exists():
                    return js[-1].with_suffix(""), json.load(f), f
        time.sleep(0.5)
    raise SystemExit(f"check: there is no {kind} tree yet; `scripts/check.py status`")


# ---------------------------------------------------------------------------------------------
# hbox: one check
# ---------------------------------------------------------------------------------------------
def running(views=None):
    """[(directory, its request)] of the checks alive now; what dead ones left is removed."""
    out = []
    for v in sorted((views or VIEWS).glob("dwwcheck-*")):
        try:
            with open(v / "alive") as f:
                try:
                    fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    out.append((v, json.loads((v / "req.json").read_text())))
                    continue
            subprocess.run(["sudo", "-n", "rm", "-rf", "--one-file-system", str(v)], check=False)
        except (OSError, ValueError):
            pass
    return out


def anon_gb(v):
    try:
        t = Path(f"/sys/fs/cgroup/{SLICE}/{v.name}.scope/memory.stat").read_text()
        return int(re.search(r"^anon (\d+)", t, re.M)[1]) / 2**30
    except OSError:
        return 0.0


CAP = {"quick": 3, "long": 3}                                 # checks at once: a file or a type check; a test or a command


def kind_of(req):
    return "quick" if req["do"] in ("lean", "cargo") else "long"


def usual(kind):
    """The median seconds of the last forty checks of a kind."""
    with contextlib.suppress(OSError):
        rows = [l.split("\t") for l in (LOGS / "checks.tsv").read_text().splitlines()[-200:]]
        t = sorted(int(r[3]) for r in rows if r[2] in ("green", "red") and kind_of({"do": r[7].split()[0]}) == kind)[-40:]
        return t[len(t) // 2] if t else 60
    return 60


def admit(v, req):
    """Wait in line, in the order of arrival, until fewer than CAP checks of this kind run and the box has the memory:
    what is available, with what the ZFS cache would give back, leaves 14 GB (6 for a quick one)."""
    kind, came, said = kind_of(req), time.time(), 0
    req["came"] = came
    (v / "req.json").write_text(json.dumps(req))
    while True:
        with open(BASE / "admit.lock", "a") as f:
            fcntl.flock(f, fcntl.LOCK_EX)
            every = [(x, r) for w in VIEWS.parent.iterdir() for x, r in running(w) if kind_of(r) == kind]
            busy = sum(1 for _, r in every if r.get("began"))
            ahead = sum(1 for x, r in every if not r.get("began") and r.get("came", came) < came and x != v)
            avail = int(re.search(r"MemAvailable: +(\d+)", Path("/proc/meminfo").read_text())[1]) / 2**20
            arc = int(re.search(r"^size +\d+ +(\d+)", Path("/proc/spl/kstat/zfs/arcstats").read_text(), re.M)[1]) / 2**30
            if not ahead and busy < CAP[kind] and avail + max(0, arc - 16) > (6 if kind == "quick" else 14):
                req["began"] = time.time()
                (v / "req.json").write_text(json.dumps(req))
                return
        if time.time() - said > 120:
            said = time.time()
            print(f"check: number {ahead + 1} in line ({busy} running, {CAP[kind]} at once); about {max(1, round((ahead + 1) * usual(kind) / CAP[kind] / 60))} min", flush=True)
        time.sleep(1)


def serve():
    """One request on stdin: a line of JSON, then a tar of its files. stdin stays open while the caller lives."""
    inp = open(0, "rb", buffering=0, closefd=False)
    head = b""
    while not head.endswith(b"\n"):
        head += inp.read(1) or b"\n"
    req = json.loads(head)
    if min(free_gb("/"), free_gb(W)) < FLOOR_GB // (1 if free_gb("/") < FLOOR_GB else 2):
        print(f"check: {free_gb('/')} GB free on / and {free_gb(W)} GB in the image: nothing starts below the floor. Tell ember.")
        return 75
    VIEWS.mkdir(parents=True, exist_ok=True)
    v = VIEWS / f"dwwcheck-{time.strftime('%H%M%S')}-{os.getpid()}"
    new = VIEWS / f".{v.name}"
    new.mkdir()
    alive = open(new / "alive", "w")
    fcntl.flock(alive, fcntl.LOCK_EX)
    (new / "req.json").write_text(json.dumps(req))
    new.rename(v)                                             # seen by others only once it is locked
    with open(v / "files.tar", "wb") as f:
        left = req["tar"]
        while left and (b := inp.read(min(left, 1 << 20))):
            f.write(b)
            left -= len(b)
    if req["found"]:                                          # the follower takes them too, until the integrator has its own
        with tarfile.open(v / "files.tar") as t:
            for m in t:
                if m.name in req["found"] and m.isfile() and (W / "extra" / m.name).resolve().is_relative_to(W / "extra"):
                    (W / "extra" / m.name).parent.mkdir(parents=True, exist_ok=True)
                    (W / "extra" / f"{m.name}.new").write_bytes(t.extractfile(m).read())
                    (W / "extra" / f"{m.name}.new").replace(W / "extra" / m.name)
        (W / "extra").touch()
    for d in ("upper", "work", "tmp"):
        (v / d).mkdir()
    admit(v, req)
    gen, info, keep = newest(req["kind"])
    req |= {"gen": str(gen), "info": info}
    (v / "req.json").write_text(json.dumps(req))
    # Root mounts the overlay in a mount namespace of the scope's own, then becomes this user again.
    inner = 'set -e; mount -t overlay overlay -o "volatile,lowerdir=$1,upperdir=$2/upper,workdir=$2/work" "$3"; '
    if req["do"] == "run" and req["kind"] == "rust" and any(GENS.glob("lean-*.json")):
        # A command may build a Lean program and then test it: the Lean tree's builds appear in the Rust one.
        lean, known, keep_lean = newest("lean")
        for i, d in enumerate(p for p in known["projects"] if (lean / "src" / p / ".lake").is_dir()):
            for x in ("u", "w"):
                (v / f"lake{i}{x}").mkdir()
            at = shlex.quote(str(W / "rust/src" / d / ".lake"))
            inner += (f'install -d -o {os.getuid()} -g {os.getgid()} {at}; mount -t overlay overlay -o '
                      + shlex.quote(f"volatile,lowerdir={lean}/src/{d}/.lake,upperdir={v}/lake{i}u,workdir={v}/lake{i}w") + f' {at}; ')
    inner += 'shift 3; exec "$@"'
    argv = scope(v.name, req["mem"], req["limit"] * 60 + 60, 200 if kind_of(req) == "quick" else 50,
                 ["unshare", "-m", "--propagation", "private", "bash", "-c", inner, "_", str(gen), str(v), str(W / req["kind"]),
                  *as_user(["python3", "-I", str(CODE / "check.py"), "_work", REPO, str(v)])])
    p, hung = subprocess.Popen(argv, stdin=subprocess.DEVNULL, cwd="/", start_new_session=True), []

    def hang_up():
        while inp.read(4096):
            pass
        hung.append(True)
        subprocess.run(["sudo", "-n", "systemctl", "stop", f"{v.name}.scope"], capture_output=True)
    threading.Thread(target=hang_up, daemon=True).start()
    p.wait()
    try:
        res = json.loads((v / "result.json").read_text())
    except (OSError, ValueError):
        res = {"status": "ended by its caller" if hung else "oom" if time.time() - req["began"] < req["limit"] * 60 else "timeout", "secs": round(time.time() - req["began"]), "peak": 0,
               "commit": info["commit"], "rc": 1, "note": "its processes were stopped from outside"}
    if res.get("lost") and not req["found"]:
        print("\x1elost " + json.dumps(res["lost"]), flush=True)     # the caller sends them and asks again
    say(req, res)
    keep.close()
    subprocess.Popen(["sudo", "-n", "rm", "-rf", "--one-file-system", str(v)], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)
    with open(LOGS / "checks.tsv", "a") as f:
        f.write("\t".join(map(str, (time.strftime("%m-%d %H:%M:%S"), req["lane"], res["status"], res["secs"], res["peak"], round(req["began"] - req["asked"]),
                                    res["commit"][:9], req["what"][:120]))) + "\n")
    return 0 if res["status"] == "green" else res["rc"] or 1


def fetch():
    """The newest commit of origin/main. Its history is kept, to say how far main has moved."""
    with I.FETCH, open(W / "fetch.lock", "w") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        I.git("fetch", "-q", "origin", "+refs/heads/main:refs/heads/main")
        return I.git("rev-parse", "refs/heads/main").strip()


def say(req, res):
    info = req["info"]
    behind = f", {res['behind']} behind main" if res.get("behind") else ", the tip of main" if res.get("behind") == 0 else ""
    line = f"check: {res['status']} in {res['secs']} s ({res['peak'] / 1024:.1f} GB) against {res['commit'][:9]}{behind}, with {res.get('laid', 0)} file(s) of yours that differ"
    if res["status"] == "red" and info.get("red"):
        line += f"\ncheck: main itself, at {info['commit'][:9]}, was red in {', '.join(info['red'][:6])}" + (f"; the last main that did is --at {info['good'][:9]}" if info.get("good") else "")
    if res["status"] == "oom":
        line += f"\ncheck: it reached its cap of {req['mem']} GB; --mem raises it"
    if res.get("note"):
        line += f"\ncheck: {res['note']}"
    print(line, flush=True)


def move(src, a, b):
    """The files of `src` from commit a to commit b."""
    d = subprocess.run(["git", "diff", "--binary", "--full-index", "--no-renames", a, b], env=dict(os.environ, GIT_DIR=str(I.GIT)), capture_output=True, check=True).stdout
    if d:
        r = subprocess.run(["git", "apply", "--whitespace=nowarn", "-"], cwd=src, input=d, capture_output=True, env=dict(os.environ, GIT_CEILING_DIRECTORIES=str(src)))
        if r.returncode:
            raise RuntimeError(f"moving the view from {a[:9]} to {b[:9]}: {r.stderr.decode()[-300:]}")


def lay(v, req, src, base):
    """The caller's files over the view; a file already equal keeps its timestamp. How many differ."""
    n = 0
    with tarfile.open(v / "files.tar") as t:
        names = set()
        for m in t:
            to = src / m.name
            if not to.resolve().is_relative_to(src):
                raise RuntimeError(f"{m.name} leaves the tree")
            names.add(m.name)
            if m.isdir():
                continue
            data = m.linkname.encode() if m.issym() else t.extractfile(m).read()
            now = os.readlink(to).encode() if to.is_symlink() else to.read_bytes() if to.is_file() else None
            if now == data and to.is_symlink() == m.issym():
                continue
            n += 1
            to.parent.mkdir(parents=True, exist_ok=True)
            to.unlink(missing_ok=True)
            if m.issym():
                to.symlink_to(m.linkname)
            else:
                to.write_bytes(data)
                to.chmod(m.mode & 0o777)
    for d in req["dirs"]:                                     # what you deleted in a directory you named
        for p in I.git("ls-tree", "-r", "--name-only", base, "--", d).splitlines():
            if p not in names and (src / p).exists():
                (src / p).unlink()
                n += 1
    for p in req["gone"]:
        if (src / p).exists():
            shutil.rmtree(src / p) if (src / p).is_dir() else (src / p).unlink()
            n += 1
    for i, patch in enumerate(req["patches"]):
        r = subprocess.run(["git", "apply", "-p1", "--whitespace=nowarn", "-"], cwd=src, input=patch, text=True, capture_output=True,
                           env=dict(os.environ, GIT_CEILING_DIRECTORIES=str(src)))
        if r.returncode:
            raise RuntimeError(f"patch {i + 1} does not apply: {r.stderr[-300:]}")
        n += 1
    return n


def commands(req, src):
    """[(directory, argv)]: what this request runs."""
    if req["do"] == "run":
        return [(src, ["bash", "-c", req["cmd"]])]
    if req["do"] == "lean":
        out = []
        for f in req["files"]:
            d = Path(f).parent
            while not any((src / d / x).is_file() for x in ("lakefile.lean", "lakefile.toml")):
                if d == d.parent:
                    raise RuntimeError(f"{f} is in no Lake project")
                d = d.parent
            out.append((src / d, ["lake", "--log-level=error", "lean", str(Path(f).relative_to(d))]))
        return out
    if req["do"] == "cargo":
        a = req["args"]
        named = any(x in ("--lib", "--bins", "--tests", "--all-targets", "--examples", "--benches") or re.match(r"--(bin|test|example|bench)(=|$)", x) for x in a)
        return [(src, ["cargo", "check", "--locked", *req["crate"], *([] if named else ["--lib"]), *a])]
    return [(src, ["cargo", "test", "--locked", *req["crate"], *req["target"], *req["args"], "--", *req["filters"], *req["after"]])]


BUILT = []                                                    # cargo compiled something in this attempt


def pass_on(pipe, src, cwd, lost):
    """A command's output to the caller, without cargo's progress and its remarks on the workspace's manifests;
    the files it says it cannot read are put in `lost`, relative to the tree."""
    remark = False
    for b in iter(pipe.readline, b""):
        if re.match(rb"\s+(Compiling|Checking) ", b):
            BUILT.append(True)
        remark = b.strip() != b"" if remark else re.match(rb"warning: (missing `\[lints\]`|unused workspace dependency|.*\(manifest\) generated)", b)
        if remark or re.match(rb"\s+(Compiling|Checking|Blocking|Fresh|Locking|Adding|Running) ", b):
            continue
        sys.stdout.buffer.write(b)
        sys.stdout.buffer.flush()
        for m in re.findall(rb"couldn't read `([^`]+)`: No such file", b):
            q = Path(os.path.normpath(cwd / m.decode(errors="replace")))
            if q.is_relative_to(src) and not q.exists():
                lost.add(str(q.relative_to(src)))


def work(v):
    """Inside the view, as the user. Runs the request, and again at the tip of main when an older commit gave red."""
    v = Path(v)
    req = json.loads((v / "req.json").read_text())
    os.environ.clear()
    os.environ.update(tool_env() | threads(req["jobs"]) | {"TMPDIR": str(v / "tmp")})
    src, t0, at = W / req["kind"] / "src", time.time(), req["info"]["commit"]
    res = {"status": "red", "rc": 1, "commit": at, "peak": 0, "secs": 0, "laid": 0}

    def tip():
        try:
            c = fetch()
            return c, int(I.git("rev-list", "--count", f"{at}..{c}", ok=True).strip() or 0)
        except Exception:
            return at, 0
    try:
        want = req["at"] and I.git("rev-parse", "-q", "--verify", f"{req['at']}^{{commit}}", ok=True).strip()
        if req["at"] and not want:
            raise RuntimeError(f"--at {req['at']}: not a commit of origin/main that this service has seen")
        if want and want != at:
            move(src, at, want)
            at = want
        lost = set()
        for attempt in (1, 2):
            lost.clear()
            BUILT.clear()
            rc, todo = 0, []
            try:
                res["laid"] = lay(v, req, src, at)
                todo = commands(req, src)
            except RuntimeError as e:                         # a patch made against a newer main, a file in a new project
                print(f"check: {e}", flush=True)
                rc = 1
            for cwd, argv in todo:
                print(f"check: {shlex.join(argv)}" + (f"  (in {cwd.relative_to(src)})" if cwd != src else ""), flush=True)
                left = req["limit"] * 60 - (time.time() - t0)
                p = subprocess.Popen(argv, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True)
                t = threading.Thread(target=pass_on, args=(p.stdout, src, cwd, lost), daemon=True)
                t.start()
                try:
                    r = p.wait(max(left, 1))
                except subprocess.TimeoutExpired:
                    os.killpg(p.pid, signal.SIGKILL)
                    p.wait()
                    r = 124
                t.join(5)
                rc = rc or r
                if r == 124:
                    break
            head, behind = tip()
            res |= {"status": "green" if rc == 0 else "timeout" if rc == 124 else "red", "rc": rc if rc > 0 else 128 - rc, "commit": at, "behind": None if req["at"] else behind}
            res["lost"] = sorted(lost)
            if res["status"] == "green" and req["do"] in ("cargo", "test") and res["laid"] and not BUILT:
                res["note"] = ("NOTHING WAS COMPILED: none of your files is part of what this checks, so the answer is main's, not yours"
                               + (" (a #[cfg(test)] module needs `test`, or `cargo <crate> --tests`)" if req["do"] == "cargo" else ""))
            if res["status"] != "red" or lost or attempt == 2 or req["at"] or head == at or req["do"] == "run":
                break
            print(f"check: red against {at[:9]}; main is at {head[:9]} now, trying there", flush=True)
            # The caller's files are put back to the old commit's first, so that the move applies cleanly.
            restore(v, req, src, at)
            move(src, at, head)
            at = head
    except Exception as e:
        res["note"] = str(e)[:500]
    cg = cgroup()
    with contextlib.suppress(OSError, ValueError):
        res["peak"] = int((cg / "memory.peak").read_text()) >> 20
        if res["status"] == "red" and re.search(r"^oom_kill [1-9]", (cg / "memory.events").read_text(), re.M):
            res["status"] = "oom"
    res["secs"] = round(time.time() - t0)
    (v / "result.json").write_text(json.dumps(res))


def restore(v, req, src, at):
    """Undo `lay`: every path it may have touched is the commit's again."""
    paths = set(req["gone"])
    with tarfile.open(v / "files.tar") as t:
        paths |= {m.name for m in t if not m.isdir()}
    for d in req["dirs"]:
        paths |= set(I.git("ls-tree", "-r", "--name-only", at, "--", d).splitlines())
    for p in req["patches"]:
        paths |= {m for m in re.findall(r"^(?:---|\+\+\+) [ab]/(\S+)", p, re.M)}
    for p in paths:
        for q in I.git("ls-tree", "-r", "--name-only", at, "--", p).splitlines():
            blob = subprocess.run(["git", "cat-file", "blob", f"{at}:{q}"], env=dict(os.environ, GIT_DIR=str(I.GIT)), capture_output=True, check=True).stdout
            if (src / q).is_symlink() or not (src / q).is_file() or (src / q).read_bytes() != blob:
                link = I.git("ls-tree", at, "--", q).startswith("120000")
                (src / q).parent.mkdir(parents=True, exist_ok=True)
                (src / q).unlink(missing_ok=True)
                (src / q).symlink_to(blob.decode()) if link else (src / q).write_bytes(blob)
        if not I.oid(at, p) and (src / p).is_file() and not emitted(p):
            (src / p).unlink()


def emitted(p):
    """A generated artifact: Git does not hold it, so the caller's copy stays."""
    return subprocess.run(["grep", "-qxF", p, str(I.LOOP / "outputs")]).returncode == 0


# ---------------------------------------------------------------------------------------------
# hbox: the follower
# ---------------------------------------------------------------------------------------------
STATE = {"good": None, "rust": {}, "lean": {}, "stepped": {}, "tests": 0, "all_at": 0}


LEAVING = []


def log(m):
    with I.LOCK, open(LOGS / "follow.log", "a") as f:
        f.write(time.strftime("%m-%d %H:%M:%S ") + m + "\n")


def keep_state():
    with I.LOCK:
        (W / "state.json.new").write_text(json.dumps(STATE))
        (W / "state.json.new").replace(W / "state.json")


ONE = threading.Lock()                                        # the follower builds one thing at a time


def step(name, cmd, cwd, mem, limit_s, weight=20, env=None, share=None):
    """A follower's build in the service's slice. (exit code, seconds, its log). With `share`, that is called every
    two minutes meanwhile, to snapshot what is built so far: cargo and Lake take a tree caught in the middle of a
    build as they take one after a crash, and build again what was not finished."""
    lg = LOGS / f"{name}.log"
    e = tool_env() | threads(8) | (env or {})
    t0 = time.time()
    while min(free_gb("/"), free_gb(W)) < FLOOR_GB:
        log(f"{name}: waiting, {free_gb('/')} GB free on /, {free_gb(W)} in the image")
        time.sleep(60)
    if LEAVING:
        time.sleep(3600)
    argv = scope(f"dwwfollow-{name}-{os.getpid()}-{int(t0)}", mem, limit_s, weight,
                 as_user(["env", "-i", *(f"{k}={x}" for k, x in e.items()), "bash", "-c", f"cd {shlex.quote(str(cwd))} && {cmd}"]))
    with ONE, open(lg, "w") as out:
        t0 = time.time()
        p = subprocess.Popen(argv, stdout=out, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, start_new_session=True)
        while True:
            try:
                rc = p.wait(120 if share else None)
                break
            except subprocess.TimeoutExpired:
                share()
    if LEAVING:
        time.sleep(3600)                                      # stopped with the follower: not a result
    return rc, round(time.time() - t0), lg


def artifacts(src):
    """The generated files Git does not hold, as the integrator last emitted them; what it has not emitted
    yet, as a caller sent it."""
    with I.stored():
        has = set((I.LOOP / "outputs").read_text().split("\n"))
        for f in (W / "extra").rglob("*"):
            r = str(f.relative_to(W / "extra"))
            if f.is_file():
                if r in has or any(r.startswith(x) for x in has if x.endswith("/")) and (I.ARTS / r).exists():
                    f.unlink()
                elif not (src / r).exists() or (src / r).read_bytes() != f.read_bytes():
                    (src / r).parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(f, src / r)
        mark, now = src.parent / "emitted.json", (I.LOOP / "emitted.json").read_text()
        if not mark.exists() or mark.read_text() != now:      # 59,000 files, a minute to compare
            subprocess.run(["rsync", "-rlc", "--no-times", f"--files-from={I.LOOP / 'outputs'}", f"{I.ARTS}/", f"{src}/"], capture_output=True)
            mark.write_text(now)


def failed(lg):
    return sorted({f"{m[1]} ({m[2] or 'lib'}{' ' + m[3] if m[3] else ''})" for m in I.FAILED.finditer(lg.read_text(errors="replace"))})


def rust_loop():
    src, done = W / "rust/src", None
    while True:
        try:
            c = fetch()
            now = (c, (W / "extra").stat().st_mtime, (I.LOOP / "emitted.json").stat().st_mtime)
            if now == done:
                time.sleep(10)
                continue
            I.checkout(src, c)
            artifacts(src)
            rc, s, lg = step("rust-lib", "cargo check --locked --workspace --lib --keep-going", src, 24, 3600)
            red = failed(lg) or (["the workspace"] if rc else [])
            STATE["good"] = STATE["good"] if red else c
            def share():
                snapshot("rust", c, {"red": red, "good": STATE["good"]})
            share()
            log(f"rust {c[:9]}: libraries {s} s, red {red}")
            # Then the tests' build, which checks start from; every 45 minutes the check of all targets instead, for the verdict.
            if time.time() - STATE["all_at"] > 2700 and STATE["tests"]:
                STATE["all_at"] = time.time()
                rc, s, lg = step("rust-all", "cargo check --locked --workspace --all-targets --keep-going", src, 32, 3600)
                STATE["rust"] = {"status": "red" if rc else "green", "secs": s, "peak": 0, "log": str(lg), "commit": c, "red": failed(lg)}
            else:
                crates = {g["crate"] for g in I.gate_rows(src) if not g.get("bad") and g["target"] == "lib" and not g["features"] and ":" not in g["crate"]}
                bad = set()
                for _ in range(5):
                    rc, s, lg = step("rust-tests", "cargo test --locked --no-run --lib " + " ".join(f"-p {x}" for x in sorted(crates - bad)), src, 40, 5400, share=share)      # each check that runs a test starts from this
                    more = {m[1] for m in I.FAILED.finditer(lg.read_text(errors="replace"))} - bad
                    if not rc or not more:
                        break
                    bad |= more
                STATE["tests"] = {"secs": s, "left out": sorted(bad), "commit": c}
            log(f"rust {c[:9]}: {lg.stem} exit {rc}, {s} s")
            share()
            keep_state()
            done = now
        except Exception:
            log("rust: " + traceback.format_exc()[-1500:])
            time.sleep(30)


def one_project_loop(targets):
    """A repository that is one Lake project: the tip of main built, again and again. A build that has not ended in
    40 minutes is left where it is (Lake keeps each module it finished) and goes on at the newer tip."""
    src, done = W / "lean/src", None
    while True:
        try:
            c = fetch()
            if c == done:
                time.sleep(10)
                continue
            I.checkout(src, c)

            def share():
                snapshot("lean", c, {"red": ["the whole build"] if STATE["lean"].get(".", {}).get("status") == "red" else [], "projects": ["."]})
            share()
            rc, s, lg = step("lean", f"timeout 40m lake build {targets}", src, 32, 3000, share=share, env=threads(4))
            STATE["lean"]["."] = {"status": "green" if rc == 0 else "unfinished" if rc == 124 else "red", "secs": s, "peak": 0, "log": str(lg), "commit": c}
            share()
            log(f"lean {c[:9]}: {STATE['lean']['.']['status']} {s} s")
            keep_state()
            done = None if rc == 124 else c
        except Exception:
            log("lean: " + traceback.format_exc()[-1500:])
            time.sleep(30)


def lean_loop():
    """One Lean project after another, the one longest without a build first, each at the tip of main."""
    src = W / "lean/src"
    while True:
        try:
            if not src.is_dir():
                time.sleep(10)
                continue
            c = fetch()
            I.checkout(src, c)
            artifacts(src)
            todo = []
            for p in I.lean_projects(src):
                old = STATE["lean"].get(p)
                diff = I.changed(old and old["commit"], c)
                if diff is None or any(I.under(x, I.lean_deps(src, p)) for x in diff):
                    todo.append(p)
                else:
                    old["commit"] = c
            if not todo:
                keep_state()
                if json.loads((sorted(GENS.glob("lean-*.json")) or [None])[-1].read_text())["commit"] != c:
                    snapshot("lean", c, {"red": [n for n, x in STATE["lean"].items() if x["status"] != "green"], "projects": I.lean_projects(src)})
                time.sleep(10)
                continue
            p = min(todo, key=lambda n: (STATE["stepped"].get(n, 0), n not in ("dsig-v2/lean", "panzk/lean")))
            STATE["stepped"][p] = time.time()
            d = LOGS / "lean" / f"{time.strftime('%m%d-%H%M%S')}-{c[:9]}"
            d.mkdir(parents=True)
            shutil.copyfile(src / "scripts/hbox_verdict.sh", d / "driver.sh")
            def share():
                snapshot("lean", c, {"red": [n for n, x in STATE["lean"].items() if x["status"] != "green"], "projects": I.lean_projects(src)})
            # The project's own step of the whole-tree verdict: every library and program it declares.
            rc, s, lg = step("lean", f"bash {d}/driver.sh --on-hbox {d} lean:{p}", src, 48, 3 * 3600,
                             env={"HBV_ROOT": str(W / "lean"), "HBV_EMITTED": "1", "HBV_LEAN_THREADS": "8", "SWARM_BUILD_INNER": "1"}, share=share)
            got = I.steps_of(d, c).get(f"lean:{p}") or {"status": "red", "secs": s, "peak": 0, "log": str(lg), "commit": c}
            STATE["lean"][p] = got
            share()
            log(f"lean {c[:9]}: {p} {got['status']} {got['secs']} s, {len(todo) - 1} more to build")
            keep_state()
        except Exception:
            log("lean: " + traceback.format_exc()[-1500:])
            time.sleep(30)


def follow():
    lock = open(W / "follow.lock", "w")
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    if (W / "state.json").exists():
        STATE.update(json.loads((W / "state.json").read_text()))
    os.environ.update({k: x for k, x in tool_env().items() if k in ("PATH", "HOME", "RUSTC")})
    subprocess.run(["sudo", "-n", "systemctl", "set-property", "--runtime", SLICE, f"MemoryMax={SLICE_GB}G", "MemorySwapMax=0", "CPUWeight=30", "CPUQuota=1000%"], check=True)

    def leave(*_):
        LEAVING.append(True)
        for f in subprocess.run(["systemctl", "list-units", "--plain", "--no-legend", f"dwwfollow-*-{os.getpid()}-*"], capture_output=True, text=True).stdout.splitlines():
            subprocess.run(["sudo", "-n", "systemctl", "stop", f.split()[0]])
        os._exit(0)
    signal.signal(signal.SIGTERM, leave)
    for d in GENS.iterdir():                                  # a snapshot the last follower did not live to name
        if d.suffix != ".json" and not d.with_name(d.name + ".json").exists():
            subprocess.run(["sudo", "-n", "btrfs", "-q", "subvolume", "delete", str(d)], stdout=subprocess.DEVNULL)
    log("the follower starts")
    for f, a in [(one_project_loop, (OTHERS[REPO][2],))] if REPO else [(rust_loop, ()), (lean_loop, ())]:
        threading.Thread(target=f, args=a, daemon=True).start()
    while True:
        time.sleep(600)
        for d in (LOGS / "lean").glob("*"):
            if time.time() - d.stat().st_mtime > 2 * 86400:
                shutil.rmtree(d, ignore_errors=True)


def status():
    if REPO:
        print(f"{REPO}:")
    print(f"load {os.getloadavg()[0]:.0f}; free: {free_gb('/')} GB on /, {free_gb(W)} GB in the image")
    for kind in ("rust", "lean"):
        for j in sorted(GENS.glob(f"{kind}-*.json"))[-1:]:
            i = json.loads(j.read_text())
            print(f"{kind} tree: {i['commit'][:9]}, {round((time.time() - i['at']) / 60)} min old" + (f"; red on main: {', '.join(i['red'][:8])}" if i.get("red") else "; all green"))
    print(subprocess.run(["tail", "-n", "4", str(LOGS / "follow.log")], capture_output=True, text=True).stdout, end="")
    for v, r in running():
        print(f"running: {r['lane']}, {round(time.time() - r.get('began', time.time()))} s, {anon_gb(v):.1f} of {r['mem']} GB: {r['what'][:120]}")


# ---------------------------------------------------------------------------------------------
# The caller's side
# ---------------------------------------------------------------------------------------------
SSH = ["ssh", "-o", "ConnectTimeout=10", "-o", "ServerAliveInterval=15", "-o", "ServerAliveCountMax=4", "hbox"]


def ask(argv):
    root, here, repo = Path(__file__).resolve().parent.parent, Path.cwd(), ""
    for d in [Path(x).parent for x in argv if x.startswith("/")] + [here]:      # another repository's checkout
        url = subprocess.run(["git", "-C", str(d), "remote", "get-url", "origin"], capture_output=True, text=True).stdout.strip()
        name = os.path.basename(url).removesuffix(".git")
        if name in OTHERS:
            repo, root = name, Path(subprocess.run(["git", "-C", str(d), "rev-parse", "--show-toplevel"], capture_output=True, text=True, check=True).stdout.strip())
            break

    def rel(p):
        q = Path(os.path.normpath(here / p))
        if not q.is_relative_to(root) or not os.path.lexists(q) and not subprocess.run(["git", "ls-files", "--error-unmatch", str(q)], cwd=root, capture_output=True).returncode == 0:
            q = root / p
        return str(q.relative_to(root))
    after = []
    if "--" in argv:
        after, argv = argv[argv.index("--") + 1:], argv[: argv.index("--")]
    req = {"do": argv[0], "files": [], "dirs": [], "gone": [], "patches": [], "at": "", "kind": "rust", "args": [], "after": after, "found": [], "filters": [], "crate": [], "target": [],
           "lane": os.environ.get("SWARM_LANE", ""), "jobs": 6, "mem": 12 if argv[0] in ("test", "run") else 8, "limit": 20 if argv[0] in ("test", "run") else 10,
           "asked": time.time(), "what": shlex.join(argv), "repo": repo}
    if repo:
        req |= {"kind": "lean", "mem": OTHERS[repo][1], "limit": 30}
        if req["do"] not in ("lean", "run"):
            raise SystemExit(f"check: {repo} has a Lean tree here: `lean <file>` or `run '<command>'`")
    lay_, rest, a = [], [], argv[1:]
    while a:
        x = a.pop(0)
        if x == "--with":
            lay_.append((a.pop(0), None))
        elif x == "--as":
            f = a.pop(0)
            lay_.append((a.pop(0), f))
        elif x == "--patch":
            req["patches"].append(Path(a.pop(0)).read_text())
        elif x in ("--at", "--lane"):
            req[x[2:]] = a.pop(0)
        elif x in ("--mem", "--limit", "--jobs"):
            req[x[2:]] = int(a.pop(0))
        elif x.startswith("-") and req["do"] in ("lean", "run"):
            raise SystemExit(f"check: no option {x} (a `run` sees the Lean projects' builds as it is; `scripts/check.py --help`)")
        else:
            rest.append(x)
    if not rest or req["do"] not in ("lean", "cargo", "test", "run") or req["limit"] > 60 or req["mem"] > 40:
        raise SystemExit(__doc__.split("\nHow.")[0])
    if req["do"] == "lean":
        req["kind"], req["files"] = "lean", [rel(x) for x in rest]
        named = {rel(p) for p, _ in lay_}
        lay_ += [(f, None) for f in req["files"] if f not in named]
    elif req["do"] == "run":
        req["cmd"] = " ".join(rest)
    else:
        c = rest.pop(0)
        req["crate"] = ["--manifest-path", f"{c[5:]}/Cargo.toml"] if c.startswith("path:") else ["-p", c]
        if req["do"] == "cargo":
            req["args"] = rest + after
        else:
            t = rest.pop(0) if rest and re.match(r"(lib$|(test|bin|example):)", rest[0]) else "lib"
            k, _, n = t.partition(":")
            req["target"] = [f"--{k}", *([n] if n else [])]
            while rest:
                x = rest.pop(0)
                if x.startswith("-"):
                    req["args"] += [x] + ([rest.pop(0)] if x in ("--features", "--profile") else [])
                else:
                    req["filters"].append(x)
            if not req["filters"] and k == "lib":
                raise SystemExit("check: name at least one test filter; a crate's whole suite is never run")
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w") as t:
        def put(p, disk):
            t.add(disk, arcname=p, recursive=False)
        for p, disk in lay_:
            p = rel(p)
            d = Path(disk) if disk else root / p
            if d.is_dir() and not disk:
                fs = subprocess.run(["git", "ls-files", "-co", "--exclude-standard", "-z", "--", p], cwd=root, capture_output=True, text=True, check=True).stdout.split("\0")
                for f in sorted({f for f in fs if f and os.path.lexists(root / f)}):
                    put(f, root / f)
                req["dirs"].append(p)
            elif os.path.lexists(d):
                put(p, d)
            elif disk:
                raise SystemExit(f"check: --as: no such file {disk}")
            else:
                req["gone"].append(p)
    lost = send(req, buf.getvalue())
    if isinstance(lost, int):
        return lost
    found = [f for f in lost if (root / f).is_file()]
    if len(found) < len(lost):
        print(f"check: neither main's tree nor this checkout has {', '.join(sorted(set(lost) - set(found))[:5])}: scripts/emit-all writes it")
        return 1
    print(f"check: {len(found)} artifacts main has not emitted yet are sent from this checkout; again with them", flush=True)
    more = io.BytesIO(buf.getvalue())
    with tarfile.open(fileobj=more, mode="a") as t:
        for f in found:
            t.add(root / f, arcname=f)
    return send(req | {"found": found, "asked": time.time()}, more.getvalue())


def send(req, data):
    """One check: its exit code, or the artifacts the tree lacks. stdin stays open: the check ends when this command does."""
    p = subprocess.Popen([*SSH, f"python3 -I {CODE}/check.py _serve {req['repo']}"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    lost = None
    try:
        p.stdin.write(json.dumps(req | {"tar": len(data)}).encode() + b"\n" + data)
        p.stdin.flush()
        for l in iter(p.stdout.readline, b""):
            if l.startswith(b"\x1elost "):
                lost = json.loads(l[6:])
            else:
                sys.stdout.buffer.write(l)
                sys.stdout.buffer.flush()
        return lost or p.wait()
    except (KeyboardInterrupt, BrokenPipeError):
        p.stdin.close()
        return p.wait() or 130


def stop(repo=""):
    w = BASE / repo
    r = subprocess.run([*SSH, f"p=$(cat {w}/follow.pid 2>/dev/null) && ps -o args= -p $p | grep -q 'check.py _follow' && kill $p && while kill -0 $p 2>/dev/null; do sleep 0.3; done && echo stopped $p; true"], capture_output=True, text=True)
    print(r.stdout + r.stderr, end="")


def deploy(repo=""):
    here, w = Path(__file__).resolve().parent, BASE / repo
    subprocess.run([*SSH, f"mkdir -p {CODE} {BASE}/bin {BASE}/.cargo {w}/logs/lean {w}/cache {w}/extra {w}/gens"], check=True)
    subprocess.run(["rsync", "-c", str(here / "check.py"), str(here / "integrator.py"), f"hbox:{CODE}/"], check=True)
    subprocess.run([*SSH, f"python3 -I {CODE}/check.py _setup {repo}"], check=True)
    stop(repo)
    r = subprocess.run([*SSH, f"cd {w} && {{ nohup setsid python3 -I {CODE}/check.py _follow {repo} > {w}/logs/follow.out 2>&1 < /dev/null & echo $! > follow.pid; }}; sleep 2; ps -o pid=,args= -p $(cat follow.pid); cat {w}/logs/follow.out"],
                       capture_output=True, text=True)
    print(r.stdout + r.stderr, end="")


def setup():
    """What the trees need beside themselves: a clone, a cargo that can unite features, its configuration."""
    if not (W / "repo.git").exists():
        url = OTHERS[REPO][0] if REPO else subprocess.run(["git", "--git-dir", str(I.ROOT / "repo.git"), "remote", "get-url", "origin"], capture_output=True, text=True, check=True).stdout.strip()
        subprocess.run(["git", "clone", "-q", "--bare", "--single-branch", "--branch", "main", url, str(W / "repo.git")], check=True)
        subprocess.run(["git", "--git-dir", str(W / "repo.git"), "config", "remote.origin.fetch", "+refs/heads/main:refs/heads/main"], check=True)
    if REPO:
        return
    tc = Path("/home/hbox/.rustup/toolchains")
    (W / "bin/cargo").write_text(f'#!/bin/sh\n# `cargo +toolchain` is rustup\'s; any other call is the cargo that has -Zfeature-unification.\n'
                                 f'case "$1" in +*) exec /home/hbox/.cargo/bin/cargo "$@" ;; esac\nexec {tc}/{CARGO}/bin/cargo "$@"\n')
    (W / "bin/cargo").chmod(0o755)
    pin = re.search(r'channel = "([^"]+)"', I.git("show", "main:rust-toolchain.toml"))[1]
    rustc = tc / f"{pin}-x86_64-unknown-linux-gnu/bin/rustc"
    # Cargo reads this file above both trees. One crate is resolved with the whole workspace's features, so that
    # `-p <crate>` finds what the follower built; the large crates at the top are compiled with little optimisation.
    (W / ".cargo/config.toml").write_text(f'[build]\nrustc = "{rustc}"\n[unstable]\nfeature-unification = true\n[resolver]\nfeature-unification = "workspace"\n'
                                          + "".join(f"[profile.test.package.{c}]\nopt-level = 1\n" for c in I.QUICK))


if __name__ == "__main__":
    cmd, more = sys.argv[1] if len(sys.argv) > 1 else "--help", sys.argv[2:]
    if cmd == "status":
        sys.exit(max(subprocess.run([*SSH, f"python3 -I {CODE}/check.py _status {r}"]).returncode for r in ("", *OTHERS)))
    f = {"_serve": serve, "_work": work, "_follow": follow, "_status": status, "_setup": setup, "deploy": deploy, "stop": stop}.get(cmd)
    if f:
        if cmd.startswith("_"):
            serve_repo(more.pop(0) if more and more[0] in ("", *OTHERS) else "")
            I.GIT = W / "repo.git"
        rc = f(*more)
        sys.stdout.flush()
        os._exit(rc or 0)                                     # not waiting for the thread that listens for a hang-up
    if cmd in ("-h", "--help"):
        print(__doc__.strip())
        sys.exit(0)
    sys.exit(ask(sys.argv[1:]))
