#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Does it check against origin/main? One desk that answers for sixty lanes and two machines.

  scripts/check.py change [land] [FILE...]             check named files or your locked edits, optionally push (change -h)

Engine commands:
  scripts/check.py lean <file.lean>...                  each file elaborated, what it imports built first
  scripts/check.py cargo <crate> [cargo check args...]  `cargo check -p <crate>` (--lib unless you name targets)
  scripts/check.py test <crate> [lib|test:<n>|bin:<n>] <filters...>     the tests those filters match
  scripts/check.py run '<command>'                      one command in the Rust tree, with the Lean projects' builds
  scripts/check.py status | log [n] | show <ticket>     who runs and waits; how the last questions were answered; a kept log

Options, anywhere before a `--`:
  --with <path>        lay your copy of a file or directory over main (repeat it; a path you deleted is removed)
  --as <file> <path>   lay <file> there instead (your version of a file that also holds another lane's edits)
  --patch <file>       apply a patch (-p1) after that
  --at <rev>           against this commit instead of the newest one built
  --later              return at once; the answer comes on the bus
  --again              run it, even when the answer is known or somebody runs the same
  --mem <GB> (8; tests 12)   --limit <minutes> (10; tests and run 20; at most 60)   --jobs <n> (6)   --lane <name>
What follows `--` goes to the test executable (`-- --nocapture`), or to cargo check.
Cargo checks resolve generated inputs after laying your files over the snapshot.
If emission is unavailable, there is no Rust verdict.
The Lean files you name are laid over main by themselves.

Think first: a machine is shared by sixty lanes. Trace the change through its callers, write the whole step, check it
once, and read all of a red before the next. Every log is kept (`show <ticket>`); do not run again to read again.

How a question is answered, the first that fits:
  observed   Your files do not touch what it is about, and the integration cycle has built or run exactly that on this
             code: the answer, with its commit and age. Nothing runs.
  soon       It is about main itself and the tip is not built yet: the answer of the build that is on its way. A test of
             main goes to the integrator, which runs it at the tip.
  shared     Somebody's identical question is waiting or running: one run, both read it.
  together   Several lanes wait for a check or for tests of the same crate and target, and their files do not contradict:
             one build with all of them, all their filters, and each lane's green from its own tests; one with a red test
             runs again by itself. When it does not compile, those whose files the errors name are taken out and go by themselves.
  run        In a private copy-on-write view of the newest snapshot, in turn. Four places are for questions of up to two
             minutes, three for up to ten (four when no short one waits), three for longer ones, by what the question took before; one that outgrows its
             place leaves it to the next and goes on with less of the machine. In each line the shorter go first, the
             lanes named critical (`critical`) have two places of each size to themselves, a lane that asks the same thing over and over last, and a
             minute of waiting counts as a minute less to run, so everybody's turn comes. You are told your place and an
             estimate, and where else to go when that is long.
A lane has one question on one topic in line: asking again with other files takes the older one's place and ends it.
If you leave, the place is kept for fifteen minutes; asking the same again takes it up. `run 'cargo check|test -p ...'` is
read as `cargo` or `test`.

The last line says green, red, oom or timeout, the seconds, and the commit it was against; the exit code is 0 for green
alone. A red against a commit that main has left behind is tried again on the tip of main in the same view, and the
second answer is the one that counts.

The machinery. A follower on hbox keeps two trees on the tip of origin/main, one for Rust (src and target) and one for
Lean (src with every project's .lake), on a btrfs image, one build at a time and below the integrator, and takes a
read-only snapshot as it goes. A run mounts a private overlay on the newest snapshot, at the tree's own path so that
cargo and Lake find everything fresh, writes your files into it, runs in a cgroup with its own memory cap and time limit,
and throws the overlay away. The service as a whole has at most fourteen of hbox's cores, at a lower weight
while the integrator emits, because every batch waits for that.
From a checkout of trjitt the same command (by its path here) checks that repository's Lean: `lean <file>`, and
`run '<command>'` in its tree.

  scripts/check.py rules                give the desk this file, after a trial of it; tickets in line take it up
  scripts/check.py deploy | stop [trjitt | <machine>]      install this on hbox and (re)start the follower; stop it by its PID file
"""
import base64
import concurrent.futures as cf
import contextlib
import fcntl
import hashlib
import io
import json
import os
import queue
import random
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

# hbox serves, with root, snapshots and both trees, and up to a few others beside it, each of one of two kinds, and no key of ours is on either:
# * somebody's desktop (POOL): everything stays in one directory of a user without root, there is a Rust tree alone, and it is fed from the Mac.
# * a server of our own, laid out as hbox is, at the same paths, with both trees. HERE, the file here.json that `deploy <name>` writes there, says so,
#   and how much of it the desk may use; hbox feeds it (push).
# Which they are, how to reach it and its sizes are in SECOND_AT, which is not in this repository, and no question goes there without that.
POOL = next((p for p in Path(__file__).resolve().parents if p.name == "ember-pool"), None)
BASE = POOL / "check" if POOL else Path("/home/hbox/lanes/dww-check")
HERE = json.loads((BASE / "here.json").read_text()) if not POOL and (BASE / "here.json").exists() else {}
SECOND = bool(POOL or HERE)
if SECOND:
    I.ROOT, I.LOOP, I.ARTS, I.SBF = BASE, BASE / "loop", BASE / "artifacts", BASE / "sbf"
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
    GENS, VIEWS, LOGS = W / "gens", BASE.with_name("dww-check-trial" if os.environ.get("CHECK_TRIAL") else "dww-check-views") / (name or "workshop"), W / "logs"


serve_repo("")
SLICE, SLICE_GB, FLOOR_GB = "dwwcheck.slice", HERE.get("slice_gb", 80), 25
CARGO = I.UNITING     # cargo alone; rustc is the pinned one


# ---------------------------------------------------------------------------------------------
# hbox: scopes, snapshots
# ---------------------------------------------------------------------------------------------
def code():
    """Where this copy of the code lives on hbox; the live one unless it is on trial."""
    return Path(__file__).resolve().parent


SYSTEMCTL = ["systemctl", "--user"] if POOL else ["sudo", "-n", "systemctl"]


def wipe(d):
    """The command that removes a directory a view wrote in."""
    return ["bash", "-c", 'chmod -R u+rwX "$1" 2>/dev/null; rm -rf --one-file-system "$1"', "_", str(d)] if POOL else ["sudo", "-n", "rm", "-rf", "--one-file-system", str(d)]


def tool_env():
    if POOL:
        return {"HOME": str(POOL.parent), "USER": POOL.parent.name, "LANG": "C.UTF-8", "TERM": "dumb", "RUSTUP_HOME": str(POOL / "rustup"), "CARGO_HOME": str(POOL / "cargo"), "ELAN_HOME": str(POOL / "elan"),
                "PATH": f"{BASE}/bin:{POOL}/elan/bin:{POOL}/cargo/bin:/usr/local/bin:/usr/bin:/bin", "XDG_RUNTIME_DIR": f"/run/user/{os.getuid()}"} \
            | I.BUILD_ENV | {"CARGO_INCREMENTAL": "1", "CARGO_TARGET_DIR": str(W / "rust/target")} | I.sbf_env(BASE / "sbf/current")
    h = "/home/hbox"
    e = {"HOME": h, "USER": "hbox", "LANG": "C.UTF-8", "TERM": "dumb",
         "PATH": f"{BASE}/bin:" + ":".join(f"{h}/{p}" for p in (".cargo/bin", ".elan/bin", ".local/bin", ".foundry/bin",
                 ".local/share/solana/install/active_release/bin")) + ":/usr/local/bin:/usr/bin:/bin",
         "XDG_RUNTIME_DIR": f"/run/user/{os.getuid()}", "MATHLIB_CACHE_DIR": str(W / "cache/mathlib"),
         # What one view or the follower compiled, by the hash of its inputs, is there for all: eight views were
         # compiling the same module at once. Restored, so that `lake env lean` finds it where it looks.
         "LAKE_ARTIFACT_CACHE": "true", "LAKE_RESTORE_ARTIFACTS": "true", "LAKE_CACHE_DIR": str(BASE / "lakecache")}
    return e | I.BUILD_ENV | {"CARGO_INCREMENTAL": "1", "CARGO_TARGET_DIR": str(W / "rust/target")} | I.sbf_env(BASE / "sbf/current")


def threads(n):
    return {k: str(n) for k in ("CARGO_BUILD_JOBS", "RAYON_NUM_THREADS", "RUST_TEST_THREADS", "LEAN_NUM_THREADS", "DSIG_THREADS")}


def scope(name, mem, limit_s, weight, argv):
    """argv in a scope of the system manager, in the service's own slice. sudo keeps no environment."""
    return [*(["systemd-run", "--user"] if POOL else ["sudo", "-n", "systemd-run"]), "--scope", "--quiet", "--collect", f"--unit={name}", f"--slice={'emberpool.slice' if POOL else SLICE}",
            "-p", f"MemoryMax={mem}G", "-p", "MemorySwapMax=0", "-p", f"CPUWeight={weight}", "-p", f"RuntimeMaxSec={limit_s}",
            "-p", "OOMPolicy=continue", "--", *argv]


NEW_MOUNTS = ["unshare", "-Urm"] if POOL else ["unshare", "-m", "--propagation", "private"]


def as_user(argv):
    if POOL:                                                # root of its own namespace only; outside it is the user
        return argv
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
            subprocess.run(wipe(v), check=False)
        except (OSError, ValueError):
            pass
    return out


def anon_gb(v):
    try:
        t = Path(f"/sys/fs/cgroup/{SLICE}/{v.name}.scope/memory.stat").read_text()
        return int(re.search(r"^anon (\d+)", t, re.M)[1]) / 2**30
    except OSError:
        return 0.0


def size(req):
    """short (two minutes), medium (ten) or long: by what the question is expected to take, and once it runs by how long
    it has. One that outgrows its size leaves its place to the next; it goes on with less of the machine."""
    t = req.get("est", 300)
    if req.get("began"):
        t = max(t if time.time() - req["began"] < 120 else 0, time.time() - req["began"])
    return "short" if t <= 120 else "medium" if t <= 600 else "long"


def places(kind, short_waits=False):
    """How many run at once that have not outgrown their size; one that has holds no place."""
    if POOL:
        return {"short": 2, "medium": 1 if short_waits else 2, "long": 0}[kind]
    if HERE:
        return HERE["places"][kind]
    return {"short": 4, "medium": 3 if short_waits else 4, "long": 3}[kind]


# All that may run at once, those that outgrew their size among them, before one more of this size begins. Nothing bounded that until 2026-12-24:
# 26 ran on fourteen cores, a third of the time some of them stood still for memory, and nine of forty were stopped at their time limit, their work lost.
MOST = HERE.get("most") or {"short": 16, "medium": 13, "long": 12, "critical": 18}

def crowded(running, load=None, cpus=None):
    """On a server that the desk shares with the pool: nothing begins beside what runs while the load is over 0.85 of the threads (30 to 45 on 48 is
    what these machines are to stand at). Four questions run at any load: the desk's slice is bounded by itself ("cpus"), and on 2026-12-27 the pool alone
    held the load at 54, so that 25 stood in line for half an hour behind one."""
    return bool("cpus" in HERE and running >= 4 and (os.getloadavg()[0] if load is None else load) > 0.85 * (cpus or os.cpu_count()))


KEEP_S = 900                                                  # a question whose caller went away keeps its place this long
WEIGHTS = {}                                                  # as the follower last set them
WEIGHT = {"short": 600, "medium": 100, "long": 20}            # the follower's builds, which all share, have 300


def history(hours=24):
    """[(when it ended, lane, status, seconds, question)] of the checks that ran."""
    out = []
    with contextlib.suppress(OSError):
        for l in (BASE / "logs/dispatch.tsv").read_text().splitlines()[-3000:]:
            f = l.split("\t")
            if len(f) >= 9 and time.time() - float(f[0]) < hours * 3600:
                out.append((float(f[0]), f[2], f[4], int(f[5]), f[8]))
    return out


def recognise(cmd):
    """A `run` that is one cargo call on named crates, its output perhaps cut by a filter, as the question it is:
    {do, crate, target, args, filters, after}, or None. Only such a question can be observed, shared, joined or sent on."""
    try:
        lex = shlex.shlex(re.sub(r"^\s*set -\w*o pipefail\s*(;|&&)", "", cmd), posix=True, punctuation_chars=True)
        lex.whitespace_split = True
        w = list(lex)
    except ValueError:
        return None
    cut = next((i for i, x in enumerate(w) if x and set(x) <= set("|;<>&()")), len(w))
    if cut < len(w) and ">" in w[cut] and w[cut - 1] in ("1", "2"):
        cut -= 1
    rest = " ".join(w[cut:])
    if re.search(r"\b(cargo|lake|bash|sh|python3?|cp|mv|rm|cd|env)\b|\$\(", rest) or w[:1] != ["cargo"] or len(w) < 2 or w[1] not in ("check", "test") or "\n" in cmd.strip():
        return None
    crate, target, args, a, tail = [], [], [], w[2:cut], []
    if "--" in a:
        a, tail = a[:a.index("--")], a[a.index("--") + 1:]
    while a:
        x = a.pop(0)
        if x in ("-p", "--package") and a:
            crate.append(a.pop(0))
        elif x in ("--message-format", "-j", "--jobs", "--color") and a:
            a.pop(0)
        elif re.match(r"-j\d+$|--message-format=|--color=", x) or x in ("--locked", "--keep-going", "--no-fail-fast", "-q", "--quiet"):
            pass
        elif x in ("--lib", "--bins", "--tests", "--examples", "--all-targets"):
            target.append(x)
        elif x in ("--test", "--bin", "--example") and a:
            target += [x, a.pop(0)]
        elif x in ("--features", "--profile") and a:
            args += [x, a.pop(0)]
        elif not x.startswith("-") and w[1] == "test":
            tail.insert(0, x)
        else:
            return None
    crate = [y for c in sorted(set(crate)) for y in ("-p", c)]
    if not crate:
        return None
    if w[1] == "check":
        return None if tail else {"do": "cargo", "crate": crate, "target": [], "args": (target or ["--lib", "--bins"]) + args, "filters": [], "after": []}
    filters = [x for x in tail if not x.startswith("-")]
    if not filters or any(x in ("--skip", "--test-threads") for x in tail):
        return None
    return {"do": "test", "crate": crate, "target": target or ["--lib"], "args": args, "filters": filters, "after": [x for x in tail if x.startswith("-")]}


def topic(req):
    """What a lane is asking about, whatever its files say this time: its newer question on it replaces the older."""
    return " ".join([req["do"], *req["crate"], *([] if req["do"] == "cargo" else req["target"] + sorted(req["filters"])), *req["files"], req["cmd"][:200]])


def contents(v, req):
    """{path: hash of what this question puts there}. Two questions go together when no path has two contents."""
    out = {}
    with contextlib.suppress(OSError, tarfile.TarError), tarfile.open(v / "files.tar") as t:
        for m in t:
            if not m.isdir():
                out[m.name] = hashlib.sha256(t.extractfile(m).read() if m.isfile() else m.linkname.encode()).hexdigest()[:16]
    for q in req["patches"]:
        for m in re.findall(r"^\+\+\+ b/(\S+)", q, re.M):
            out[m] = hashlib.sha256(q.encode()).hexdigest()[:16]
    return out | {p: "gone" for p in req["gone"]}


def name_it(req):
    req["question"] = " ".join([req["do"], *req["crate"][1:], *req["target"], *req["filters"], *req["files"], *(x for x in req["args"] if x != "--lib"),
                                req["cmd"][:80].replace("\n", " ").replace("\t", " ")]).strip()


def note_down(req, how, status, secs):
    """One line for each question: when, ticket, lane, how it was answered, status, seconds it ran and waited, why, what."""
    with open(BASE / "logs/dispatch.tsv", "a") as f:
        f.write("\t".join(map(str, (round(time.time()), req["id"], req["lane"] or "-", how, status, secs, max(0, round((req.get("began") or time.time()) - req["came"])),
                                    ",".join(sorted(req.get("why", []))) or "-", req["question"], req["what"][:160].replace("\t", " ").replace("\n", " ")))) + "\n")


def estimate(req, past):
    """Seconds, hopefully: twice the best of this question's last five runs, else what its kind usually takes on a warm
    tree. A hopeful guess costs little, because a run that outgrows its place loses it; a gloomy one keeps a question
    waiting behind scripts. Only a script begins as a long one, when it took long before or its caller allows it to."""
    same = [x[3] for x in past if x[4] == req["question"] and x[2] in ("green", "red", "timeout")][-5:]
    if req["do"] == "run":
        return max(same + [120]) if same and max(same) > 60 else 1200 if req["limit"] >= 45 or re.search(r"lake build(?! +[+@]?\w+\.\w)", req["cmd"]) else 300
    return min(600, max(20, 2 * min(same)) if same else {"lean": 60, "cargo": 90, "test": 240}[req["do"]])


def is_critical(lane):
    f = BASE / "critical"
    return bool(lane) and f.exists() and any(lane.startswith(c) for c in f.read_text().split())


def urgency(req):
    """Smallest goes first. Short questions before long ones, the lanes ember named critical at a quarter of their cost, a
    lane that keeps asking the same thing last; a minute of waiting takes a minute off, so everyone's turn comes."""
    cost = min(req["est"], 1800) * (0.25 if req["critical"] else 1) + (900 if req["again"] >= 3 and not req["critical"] else 0)
    return cost - (time.time() - req["came"]), req["came"]


def put(v, req):
    (v / "req.new").write_text(json.dumps(req))
    (v / "req.new").replace(v / "req.json")


def answer_of(tid):
    with contextlib.suppress(OSError, ValueError):
        return json.loads((BASE / f"answers/{tid}.json").read_text())


def test_inputs():
    """A new Rust snapshot can have the same commit and a newly emitted step book. The SBF
    programs live outside the snapshot and are replaced by rename, even during a long build."""
    generation = max((p.name for p in GENS.glob("rust-*.json")), default="")
    programs = []
    for _, _, so, as_, _ in I.SBF_IMAGES:
        path = BASE / "sbf/current" / (as_ or so)
        with contextlib.suppress(FileNotFoundError):
            st = path.stat()
            programs.append((path.name, st.st_ino, st.st_size, st.st_mtime_ns))
    return generation, programs


def recent(req):
    """The answer this lane had to exactly this question, files and all, in the last twenty minutes; None for a script,
    which may read what has changed since."""
    if req["do"] == "run":
        return None
    for f in sorted((BASE / "answers").glob("*.json"), key=lambda f: -f.stat().st_mtime)[:300]:
        with contextlib.suppress(OSError, ValueError):
            if time.time() - f.stat().st_mtime > 1200:
                break
            a = json.loads(f.read_text())
            if a.get("sum") == req["sum"] and a.get("lane") == req["lane"] and a["status"] in ("green", "red"):
                return a | {"id": f.stem}
    return None


def follow_log(tid, over):
    """Copy a check's log to the caller as it grows, until over() is true."""
    f, last = None, False
    while True:
        if not f:
            with contextlib.suppress(OSError):
                f = open(BASE / f"answers/{tid}.log", "rb")
        if f:
            while b := f.read(1 << 16):
                sys.stdout.buffer.write(b)
                sys.stdout.buffer.flush()
        if last:
            return
        last = over()
        time.sleep(0 if last else 0.3)


def built(proj, f):
    """Whether Lake has built the module of the file `f` in the project at `proj`: a target reaches it. Its trace is under the module's name, which is the file's below some source
    directory. A file that no target has reached since the tree was made has none."""
    parts = Path(f).with_suffix(".trace").parts
    return any((proj / ".lake/build/lib/lean").joinpath(*parts[n:]).exists() for n in range(len(parts)))


def observed(req, mine):
    """What the cycle already knows about a question the caller's files do not touch: (status, commit, when, remark), or
    "soon" when the build of the tip that will answer it is on its way, or None when only a run can tell."""
    crates = req["crate"][1::2] if req["crate"] and req["crate"][0] == "-p" else []
    if req["at"] or req["patches"] or req["after"] or req["do"] not in ("lean", "cargo") or req.get("force"):
        return None
    js = sorted(GENS.glob(f"{req['kind']}-*.json"))
    if not js:
        return None
    try:
        known, tip = json.loads(js[-1].read_text()), I.git("rev-parse", "refs/heads/main").strip()
        if req["do"] == "cargo":
            # A Lean overlay, changed job argument or fixture can change a Rust include
            # without touching a crate directory. Only reuse a matched follower snapshot.
            if mine or known["commit"] != tip or not known.get("matched") or not crates or not all(known.get("closure", {}).get(c) for c in crates):
                return None
            if known["matched"] != json.loads((I.LOOP / "emitted.json").read_bytes()).get("verified"):
                return None
            dirs = sorted({d for c in crates for d in known["closure"][c]})
            if set(req["args"]) - {"--lib"} or any(I.under(p, dirs) for p in mine):
                return None
            hit = [r for r in known["red"] if known["dir"].get(r.split(" ")[0]) in dirs]
            if any(I.under(p, dirs) for p in I.changed(known["commit"], tip) or []):
                return "soon"
            return "red" if hit else "green", known["commit"], known["at"], f"Main is red in {', '.join(hit)}:\n{known['errors']}" if hit else ""
        for f in req["files"]:
            proj = max((q for q in known["projects"] if I.under(f, [q])), key=len, default=None)
            st = known.get("lean", {}).get(proj)
            deps = proj is not None and I.lean_deps(js[-1].with_suffix("") / "src", proj)
            if not st or st["status"] != "green" or any(I.under(p, deps) for p in mine) or I.changed(st["commit"], tip) is None \
                    or any(I.under(p, deps) for p in I.changed(st["commit"], tip)) or not built(js[-1].with_suffix("") / "src" / proj, f[len(proj) + 1:]):
                return None
        return "green", st["commit"], known["at"], ""
    except (KeyError, RuntimeError, IndexError, OSError, ValueError):
        return None


def serve():
    """One question on stdin: a line of JSON, then a tar of its files. stdin stays open while the caller listens."""
    inp, head = open(0, "rb", buffering=0, closefd=False), b""
    while not head.endswith(b"\n"):
        head += inp.read(1) or b"\n"
    req = json.loads(head)
    if min(free_gb("/"), free_gb(W)) < FLOOR_GB // (1 if free_gb("/") < FLOOR_GB else 2):
        print(f"check: {free_gb('/')} GB free on / and {free_gb(W)} GB in the image: nothing starts below the floor. Tell ember.")
        return 75
    VIEWS.mkdir(parents=True, exist_ok=True)
    (BASE / "answers").mkdir(exist_ok=True)
    tid = f"{HERE.get('letter', 'L') if SECOND else ''}{time.strftime('%H%M%S')}-{os.getpid()}"
    v, new = VIEWS / f"dwwcheck-{tid}", VIEWS / f".dwwcheck-{tid}"
    new.mkdir()
    alive = open(new / "alive", "w")
    fcntl.flock(alive, fcntl.LOCK_EX)
    with open(new / "files.tar", "wb") as f:
        left = req["tar"]
        while left and (b := inp.read(min(left, 1 << 20))):
            f.write(b)
            left -= len(b)
    # What is asked, without the content of the files; and with it, by which two callers' questions are the same.
    names, h = [], hashlib.sha256(json.dumps([req[k] for k in ("do", "files", "crate", "target", "args", "filters", "after", "at", "gone", "dirs", "patches", "cmd")]).encode())
    if req["do"] in {"cargo", "test"}:
        h.update(json.dumps(test_inputs()).encode())
    with tarfile.open(new / "files.tar") as t:
        for m in sorted((m for m in t if not m.isdir()), key=lambda m: m.name):
            names.append(m.name)
            h.update(m.name.encode() + b"\0" + (t.extractfile(m).read() if m.isfile() else m.linkname.encode()) + b"\0")
    mine = names + req["gone"] + [m for q in req["patches"] for m in re.findall(r"^\+\+\+ b/(\S+)", q, re.M)]
    req |= {"id": tid, "came": time.time(), "sum": h.hexdigest(), "names": mine, "why": [], "leader": None, "alone": False, "left": None,
            "born": time.time(), "contents": contents(new, req)}
    name_it(req)
    past = history()
    req["again"] = sum(1 for x in past if x[1] == req["lane"] and x[4] == req["question"] and time.time() - x[0] < 1800) if req["lane"] else 0
    req |= {"est": estimate(req, past), "critical": is_critical(req["lane"])}
    with open(BASE / "admit.lock", "a") as f, contextlib.suppress(OSError, ValueError):
        fcntl.flock(f, fcntl.LOCK_EX)
        owed = json.loads((BASE / "owed.json").read_text())   # [[lane, when it had come]]: tickets a fault of the desk ended
        if mine_ := next((x for x in owed if x[0] == req["lane"]), None):
            owed.remove(mine_)
            (BASE / "owed.json").write_text(json.dumps(owed))
            req["came"] = mine_[1]
            print(f"check: this takes the place your lane had since {time.strftime('%H:%M', time.localtime(mine_[1]))}, which a fault of this desk lost", flush=True)
    put(new, req)
    new.rename(v)                                             # seen by others only once it is locked
    before = None if req["force"] or not req["lane"] else recent(req)
    if before:
        print(f"check: you asked exactly this {round((time.time() - before['at']) / 60)} min ago (ticket {before['id']}) and had this answer; --again runs it once more:", flush=True)
        with contextlib.suppress(OSError):
            text = (BASE / f"answers/{before['id']}.log").read_text(errors="replace")
            plain(req, text)                                  # so that this ticket shows it too
            sys.stdout.write(text)
        sys.stdout.flush()
        res = finish(req, before | {"secs": 0, "quiet": True}, "again")
        subprocess.Popen(wipe(v), stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)
        return 0 if res["status"] == "green" else res.get("rc") or 1
    half = [x for x in past if x[1] == req["lane"] and time.time() - x[0] < 1800] if req["lane"] else []
    print(f"check: ticket {tid}; `scripts/check.py show {tid}` prints its log again, now or later", flush=True)
    if req["again"] >= 2:
        print(f"check: {req['lane']} has asked this {req['again']} times in half an hour ({len(half)} checks in all)" + ("; it goes last now" if req["again"] >= 3 and not req["critical"] else "")
              + ". Every log is kept: read the last one whole and trace the change through before the next run.", flush=True)

    return at_the_desk(v, req, alive.fileno())


def resume(v, lock):
    """A waiting ticket after this file was replaced: the same process, place, caller and lock, with the new rules."""
    v = Path(v)
    if os.environ.get("CHECK_TRIAL"):
        print("resumed", flush=True)
    req = json.loads((v / "req.json").read_text())
    req.setdefault("born", req["came"])
    if req["do"] == "run" and (form := recognise(req["cmd"])):
        req |= form | {"cmd": ""}
        name_it(req)
    req["est"] = estimate(req, history())
    req["contents"] = contents(v, req)
    put(v, req)
    return at_the_desk(v, req, int(lock))


def at_the_desk(v, req, lock):
    def hang_up():
        with contextlib.suppress(OSError):
            while os.read(0, 4096):
                pass
        req["left"] = req["left"] or time.time()
    threading.Thread(target=hang_up, daemon=True).start()
    if req.get("marks"):
        print("\x1ewaits", flush=True)
    res = wait_turn(v, req, lock)
    if req.get("marks"):
        print("\x1ebegins", flush=True)
    if isinstance(res, dict):                                 # answered without a run of its own
        say(req, res)
    else:
        res = run_it(v, req)
    subprocess.Popen(wipe(v), stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)
    return 0 if res["status"] == "green" else res.get("rc") or 1


def finish(req, res, how):
    """The answer is kept, under its ticket, for whoever asks again."""
    (BASE / f"answers/{req['id']}.new").write_text(json.dumps(res | {"question": req["question"], "lane": req["lane"], "sum": req["sum"], "at": time.time()}))
    (BASE / f"answers/{req['id']}.new").replace(BASE / f"answers/{req['id']}.json")
    note_down(req, how, res["status"], res["secs"])
    return res


def plain(req, text):
    with open(BASE / f"answers/{req['id']}.log", "a") as f:
        f.write(text + "\n")


def wait_turn(v, req, lock):
    """Until this ticket may run (None), or has an answer (its result)."""
    kind, said, patience, gone, seen, o = size(req), 0, time.time() + 900, False, None, None
    rules = (code() / "check.py").stat().st_mtime
    while True:
        if (code() / "check.py").stat().st_mtime != rules and not req["leader"]:
            time.sleep(1)                                     # the copy may still be under way
            sys.stdout.flush()
            os.set_inheritable(lock, True)
            os.execv(sys.executable, [sys.executable, "-I", str(code() / "check.py"), "_resume", REPO, str(v), str(lock)])
        last = max((x.name for x in GENS.glob(f"{req['kind']}-*.json")), default="")
        if last != seen or o == "soon":                       # the cycle has built something since
            seen, o = last, observed(req, req["names"])
        if o == "soon" and time.time() > patience:
            o = None
        if isinstance(o, tuple):
            st, c, when, remark = o
            text = f"check: {st}, observed: the follower built it at {c[:9]}, {round((time.time() - when) / 60)} min ago, and nothing it is made of has changed on main since. Nothing was run. {remark}"
            print(text, flush=True)
            plain(req, text)
            return finish(req, {"status": st, "secs": 0, "peak": 0, "commit": c, "rc": int(st != "green"), "quiet": True}, "observed")
        with open(BASE / "admit.lock", "a") as f:
            fcntl.flock(f, fcntl.LOCK_EX)
            every = {r["id"]: (x, r) for w in VIEWS.parent.iterdir() for x, r in running(w) if "came" in r and "id" in r}
            mine = json.loads((v / "req.json").read_text())   # a leader, or a newer question of this lane, may have written in it
            req["leader"], req["alone"] = mine["leader"], mine["alone"]
            if mine.get("replaced"):
                print(f"check: not run: {req['lane']} asked about this again, ticket {mine['replaced']}, which has taken over this place in line", flush=True)
                return finish(req, {"status": "replaced", "secs": 0, "peak": 0, "commit": "", "rc": 3, "quiet": True}, "replaced")
            if req["left"] and not gone:                      # so that the others see it
                gone = True
                put(v, req)
            if req["critical"] != is_critical(req["lane"]):   # the list changed while it waited
                req["critical"] = not req["critical"]
                put(v, req)
            others = [r for i, (x, r) in every.items() if i != req["id"]]
            same = [r for r in others if r["sum"] == req["sum"] and r["kind"] == req["kind"] and r.get("repo") == req["repo"] and (r.get("began") or r["came"] < req["came"]) and not r["leader"]]
            # One question of a lane on one topic waits at a time; two asked within a minute are meant to be compared.
            for r in others if req["lane"] else []:
                if r["lane"] == req["lane"] and not r.get("began") and not r.get("replaced") and r["repo"] == req["repo"] and r["sum"] != req["sum"] \
                        and topic(r) == topic(req) and r.get("born", r["came"]) < req["born"] - 60:
                    put(every[r["id"]][0], r | {"replaced": req["id"]})
                    print(f"check: this replaces your ticket {r['id']}, which waited {round((time.time() - r['came']) / 60)} min, and takes its place", flush=True)
                    req["came"] = min(req["came"], r["came"])
                    put(v, req)
            why = ""
            if req["leader"]:
                why = "together"
            elif same and not req.get("force"):
                req["leader"], why = same[0]["id"], "same"
                put(v, req)
            else:
                line = sorted((r for _, r in every.values() if size(r) == kind and not r.get("began") and not r["leader"] and not r.get("replaced") and "born" in r
                               and not (r["left"] and not any(q["leader"] == r["id"] for _, q in every.values())) and r.get("held") != "soon"), key=urgency)
                busy = [r for _, r in every.values() if r.get("began") and size(r | {"began": None}) == kind and size(r) == kind]
                here = places(kind, any(size(r) == "short" and not r.get("began") and not r["leader"] and not r["left"] for _, r in every.values()))
                line = [r for r in line if r["critical"] == req["critical"]]     # those have two places of each size beside the others
                pos = next((i for i, r in enumerate(line) if r["id"] == req["id"]), len(line))
                avail = int(re.search(r"MemAvailable: +(\d+)", Path("/proc/meminfo").read_text())[1]) / 2**20
                # What the checks begun in the last three minutes will take is not taken yet: with 42 of them running, each let in on what was free
                # at that moment, the machine ended two compilers in one minute (2026-12-24 03:43).
                avail -= sum({"short": 1, "medium": 3, "long": 5}[size(r | {"began": None})] for _, r in every.values() if r.get("began") and time.time() - r["began"] < 180)
                # As earlyoom counts it: under 12 GB, with swap full, it ends compilers. What ZFS holds is not free to it.
                # And a view may write 7 GB: on 2026-12-24 those of twenty checks took 47, and / fell from 60 GB free to 41 in half an hour.
                room = free_gb("/") >= FLOOR_GB + 7 and avail > max(0, req["mem"] - 14) + ({"short": 6, "medium": 7, "long": 8} if POOL else {"short": 15, "medium": 19, "long": 24})[kind] + (0 if req["critical"] else claimed()) or bool(os.environ.get("CHECK_TRIAL"))
                run_now = sum(1 for _, r in every.values() if r.get("began"))
                full = run_now >= (MOST["critical"] if req["critical"] else MOST[kind]) or crowded(run_now)
                why = "soon" if o == "soon" else "line" if pos or sum(1 for r in busy if r["critical"] == req["critical"]) >= (2 if req["critical"] else here) or full else "" if room else "memory"
                if os.environ.get("CHECK_TRIAL") and time.time() - req["born"] < 25:
                    why = "line"
                if not why and req["left"]:
                    why = "nobody listens"
                if not why:
                    req["began"] = time.time()
                    # Waiting checks or tests of the same crates and targets, whose files do not contradict, go in the same run.
                    req["with"], every_file = [], dict(req.get("contents", {}))
                    if req["do"] in ("cargo", "test") and not req["alone"] and not req["at"]:
                        for r in sorted((r for _, r in every.values() if not r.get("began") and not r["leader"] and not r.get("replaced")), key=urgency):
                            if r["id"] != req["id"] and all(r[k] == req[k] for k in ("do", "crate", "target", "args", "after", "kind", "repo")) and not r["alone"] \
                                    and not (r["at"] or r["left"]) and "contents" in r and len(req["with"]) < 7 and all(every_file.get(p, h) == h for p, h in r["contents"].items()):
                                every_file |= r["contents"]
                                req["with"].append(r["id"])
                                put(every[r["id"]][0], r | {"leader": req["id"]})
                        if req["with"]:
                            req["mem"], req["limit"] = max(req["mem"], 14), max(req["limit"], 20)
                    put(v, req)
                    return None
                if req.get("held") != why:
                    req["held"] = why
                    put(v, req)
        if why and why not in req["why"]:
            req["why"].append(why)
        if why in ("same", "together"):
            lead = req["leader"]
            def over():
                return answer_of(lead) or not any((w / f"dwwcheck-{lead}").exists() for w in VIEWS.parent.iterdir())
            if why == "same":
                print(f"check: ticket {lead} is asked the same and runs for both; its output:", flush=True)
                follow_log(lead, over)
            else:                                             # its output is not shown: a red there may be another lane's
                print(f"check: goes in one run with other lanes' changes to this crate, ticket {lead}", flush=True)
                mine_ = BASE / f"answers/{lead}.{req['id']}.json"
                while not over() and not mine_.exists():
                    time.sleep(0.5)
                if mine_.exists():
                    res = json.loads(mine_.read_text())
                    if res["status"] in ("green", "red"):
                        text = f"check: {res['status']} in {res['secs']} s against {res['commit'][:9]}, in one run with other lanes' files beside yours (ticket {lead}); if yours need theirs, land after them\n{res['said']}"
                        plain(req, text)
                        print(text, flush=True)
                        return finish(req, res | {"quiet": True}, "together")
            res = answer_of(lead)
            if why == "same" and res and res["status"] in ("green", "red", "timeout", "oom"):
                plain(req, f"check: {res['status']} in {res['secs']} s against {res['commit'][:9]}, by ticket {lead}")
                return finish(req, res | {"quiet": True}, "shared")
            if why == "together":
                print("check: together it did not compile, or a test of yours failed, perhaps for another's files: yours goes by itself now", flush=True)
            req["leader"], req["alone"] = None, req["alone"] or why == "together"
            put(v, req)
            continue
        if req["left"] and time.time() - req["left"] > KEEP_S:
            return finish(req, {"status": "ended by its caller", "secs": 0, "peak": 0, "commit": "", "rc": 1, "quiet": True}, "given up")
        if time.time() - said > 180:
            said = time.time()
            if why == "soon":
                print("check: this is about main itself, and the follower is building the tip now: the answer comes from that build", flush=True)
            else:
                left = sum(min(r["est"], 1800) for r in line[:pos]) + sum(max(20, r["est"] - (time.time() - r["began"])) for r in busy)
                print(f"check: number {pos + 1} of {len(line)} in line ({len(busy)} of {here} {kind} ones running{', the box is short of memory' if why == 'memory' else ''}); about "
                      f"{max(1, round(left / here / 60))} min, then about {max(1, round(req['est'] / 60))} to run. Keeps its place for {KEEP_S // 60} min if you leave: ask the same again to come back to it", flush=True)
                if left / here > 900:
                    print("check: that is long. With --later the answer comes on the bus while you go on. What is pushed is tested soonest: `check.py test <crate> <filters>` without --with asks the "
                          "integrator. A build of your own: ~/swarm/RULES.md says where. Not the Mac: ember works there.", flush=True)
        time.sleep(1.5)


def run_it(v, req):
    for d in ("upper", "work", "tmp"):
        (v / d).mkdir()
    gen, info, keep = newest(req["kind"])
    req |= {"gen": str(gen), "info": info}
    if req["found"]:                                          # the follower takes them too, until the integrator has its own
        with tarfile.open(v / "files.tar") as t:
            for m in t:
                if m.name in req["found"] and m.isfile() and (W / "extra" / m.name).resolve().is_relative_to(W / "extra"):
                    (W / "extra" / m.name).parent.mkdir(parents=True, exist_ok=True)
                    (W / "extra" / f"{m.name}.new").write_bytes(t.extractfile(m).read())
                    (W / "extra" / f"{m.name}.new").replace(W / "extra" / m.name)
        (W / "extra").touch()
    put(v, req)
    # Root mounts the overlay in a mount namespace of the scope's own, then becomes this user again.
    inner = f'set -e; mount -t overlay overlay -o "volatile,{"userxattr," * bool(POOL)}lowerdir=$1,upperdir=$2/upper,workdir=$2/work" "$3"; '
    if req["kind"] == "rust" and any(GENS.glob("lean-*.json")):
        # A command may build a Lean program and then test it: the Lean tree's builds appear in the Rust one.
        lean, known, keep_lean = newest("lean")
        for i, d in enumerate(p for p in known["projects"] if (lean / "src" / p / ".lake").is_dir()):
            for x in ("u", "w"):
                (v / f"lake{i}{x}").mkdir()
            at = shlex.quote(str(W / "rust/src" / d / ".lake"))
            inner += (f'install -d -o {os.getuid()} -g {os.getgid()} {at}; mount -t overlay overlay -o '
                      + shlex.quote(f"volatile,lowerdir={lean}/src/{d}/.lake,upperdir={v}/lake{i}u,workdir={v}/lake{i}w") + f' {at}; ')
    if req["do"] in ("cargo", "test") and info.get("shared"):
        inner += I.cache_mounts(W / "rust/src", Path("/home/hbox")) + " || exit 1; "
    inner += 'shift 3; exec "$@"'
    argv = scope(v.name, req["mem"], req["limit"] * 60 + 60, WEIGHT[size(req | {"began": None})],
                 [*NEW_MOUNTS, "bash", "-c", inner, "_", ":".join(info["layers"]) if POOL else str(gen), str(v), str(W / req["kind"]),
                  *as_user(["python3", "-I", str(code() / "check.py"), "_work", REPO, str(v)])])
    with open(BASE / f"answers/{req['id']}.log", "ab") as out:
        p = subprocess.Popen(argv, stdin=subprocess.DEVNULL, stdout=out, stderr=subprocess.STDOUT, cwd="/", start_new_session=True)
    ended = []

    def over():
        """The run has ended. One whose caller left goes on when little of it is left or someone else waits for it; of one that takes longer
        than it was thought to, nobody knows how much is left."""
        if p.poll() is not None:
            return True
        if req["left"] and not ended and time.time() - req["left"] > 20 and not 0 <= req["est"] - (time.time() - req["began"]) <= 180 \
                and not any(r["leader"] == req["id"] for w in VIEWS.parent.iterdir() for _, r in running(w) if "leader" in r):
            ended.append(True)
            subprocess.run([*SYSTEMCTL, "stop", f"{v.name}.scope"], capture_output=True)
        return False
    try:
        follow_log(req["id"], over)
    except BrokenPipeError:                                   # the caller is gone; the log is kept
        sys.stdout = open(os.devnull, "w")
        while not over():
            time.sleep(1)
    try:
        res = json.loads((v / "result.json").read_text())
    except (OSError, ValueError):
        res = {"status": "ended by its caller" if ended else "oom" if time.time() - req["began"] < req["limit"] * 60 else "timeout", "secs": round(time.time() - req["began"]), "peak": 0,
               "commit": info["commit"], "rc": 1, "note": "its processes were stopped from outside"}
    if res.get("lost") and not req["found"]:
        with contextlib.suppress(OSError, ValueError):
            print("\x1elost " + json.dumps(res["lost"]), flush=True)     # the caller sends them and asks again
    with contextlib.suppress(OSError, ValueError):
        say(req, res)
    keep.close()
    if res.get("lost") and not req["found"]:
        res["status"] = "lacks artifacts"
    return finish(req, res, "run")


def fetch():
    """The newest commit of origin/main. Its history is kept, to say how far main has moved."""
    if SECOND:
        return I.git("rev-parse", "refs/heads/main").strip()
    with I.FETCH, open(W / "fetch.lock", "w") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        I.git("fetch", "-q", "origin", "+refs/heads/main:refs/heads/main")
        return I.git("rev-parse", "refs/heads/main").strip()


def say(req, res):
    if res.get("quiet"):
        return
    info = req["info"]
    behind = f", {res['behind']} behind main" if res.get("behind") else ", the tip of main" if res.get("behind") == 0 else ""
    line = f"check: {res['status']} in {res['secs']} s ({res['peak'] / 1024:.1f} GB) against {res['commit'][:9]}{behind}, with {res.get('laid', 0)} file(s) of yours that differ"
    if res["status"] == "red" and info.get("red"):
        line += f"\ncheck: main itself, at {info['commit'][:9]}, was red in {', '.join(info['red'][:6])}" + (f"; the last main that did is --at {info['good'][:9]}" if info.get("good") else "")
    if res["status"] == "oom":
        line += f"\ncheck: it reached its cap of {req['mem']} GB; --mem raises it"
    if res.get("note"):
        line += f"\ncheck: {res['note']}"
    plain(req, line)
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
PASSED = re.compile(rb"test result: \w+\. (\d+) passed; (\d+) failed")


def pass_on(pipe, src, cwd, lost, keep=None):
    """A command's output to the caller, without cargo's progress and its remarks on the workspace's manifests;
    the files it says it cannot read are put in `lost`, relative to the tree."""
    remark = False
    for b in iter(pipe.readline, b""):
        if re.match(rb"\s+(Compiling|Checking) ", b):
            BUILT.append("built")
        if re.match(rb"running \d+ tests?$", b.strip()):
            BUILT.append("ran")
        if (m := PASSED.match(b)) and int(m[1]) + int(m[2]):
            BUILT.append("ended")
        if re.search(rb"\(signal: (9|15), SIG|exited with code (137|143)", b):
            BUILT.append("killed")                            # by the machine, for memory: no verdict on the code
        if b.startswith(b"error: failed to cache artifact"):
            BUILT.append("collided")                          # with another view that put the same module into Lake's cache: nor is this
        if re.match(rb"error: \S+\.lean:\d+", b):
            BUILT.append("wrong")
        if re.match(rb"(error|warning)", b) or not b.strip():     # a remark ends where the next thing said begins
            remark = re.match(rb"warning: (missing `\[lints\]`|unused workspace dependency)", b)
        if remark or re.match(rb"warning: .*\(manifest\) generated", b) or re.match(rb"\s+(Compiling|Checking|Blocking|Fresh|Locking|Adding|Running) ", b):
            continue
        if keep is not None:
            keep.append(b)
        sys.stdout.buffer.write(b)
        sys.stdout.buffer.flush()
        for m in re.findall(rb"couldn't read `([^`]+)`: No such file", b):
            q = Path(os.path.normpath(cwd / m.decode(errors="replace")))
            if q.is_relative_to(src) and not q.exists():
                lost.add(str(q.relative_to(src)))


def guard_cargo(src, argv, marker, seconds, shared=False):
    """Interpose after overlays, including for cargo calls in a shell command."""
    if REPO:
        return argv
    marker.unlink(missing_ok=True)
    if not os.access(src / "scripts/emit-bin/cargo", os.X_OK) or not all(
            (src / "scripts" / p).is_file() for p in ("emit-all", "emit_cache.py", "check-artifacts")):
        if argv[0] == "cargo" or re.search(r"\bcargo\b", " ".join(argv)):
            marker.write_text("snapshot lacks the generation guard")
            return ["false"]
        return argv
    guard = ["--guard-cargo", json.dumps(argv)] if argv[0] == "cargo" else ["--guard"]
    if argv[0] == "cargo":
        # Only the guard clears this, immediately before executing Cargo.
        marker.write_text("generation guard did not start")
    store = I.ROOTS["hbox"] if I.BOX else I.ROOT
    settings = [f"EMIT_STORE={store}/emit-cache"]
    if not I.BOX and (BASE / "emit-remote.json").is_file():
        remote = json.loads((BASE / "emit-remote.json").read_text())
        settings += [f"EMIT_REMOTE={remote['store']}", f"EMIT_RSH={remote['rsh']}"]
    return ["env", *settings, f"EMIT_BLOCKED={marker}", f"EMIT_LIMIT={max(1, min(2700, int(seconds) - 5))}",
            "bash", str(src / "scripts/emit-all"), *guard, "--", *cargo_args(shared, argv)]


def cargo_args(shared, argv):
    # commands() runs structured check/test requests from the workspace root.
    # Leave shell commands, custom toolchains and working directories alone.
    if not shared or argv[:2] not in (["cargo", "check"], ["cargo", "test"]):
        return argv
    # Under /w/dww Cargo cannot see the desk's parent .cargo/config.toml.
    # It pins rustc and enables workspace feature unification, including alloc.
    cargo = Path("/home/hbox/.rustup/toolchains") / CARGO / "bin/cargo"
    return ["bash", "-c", I.CACHE_BUILD, "_", str(cargo), argv[1], "--config", str(W / ".cargo/config.toml"), *argv[2:]]


def work(v):
    """Inside the view, as the user. Runs the request, and again at the tip of main when an older commit gave red."""
    v = Path(v)
    req = json.loads((v / "req.json").read_text())
    os.environ.clear()
    os.environ.update(tool_env() | threads(req["jobs"]) | {"TMPDIR": str(v / "tmp")})
    src, t0, at = W / req["kind"] / "src", time.time(), req["info"]["commit"]
    SNAPSHOT[:] = req["info"]["layers"] if POOL else [req["gen"]]
    res = {"status": "red", "rc": 1, "commit": at, "peak": 0, "secs": 0, "laid": 0}

    def tip():
        try:
            c = fetch()
            return c, int(I.git("rev-list", "--count", f"{at}..{c}", ok=True).strip() or 0)
        except Exception:
            return at, 0
    try:
        want = req["at"] and I.git("rev-parse", "-q", "--verify", f"{req['at']}^{{commit}}", ok=True).strip()
        # Whoever lands a change asks about its parent seconds after that was pushed, and main comes to this machine by a feed.
        until = time.time() + 90
        while req["at"] and not want and time.time() < until:
            time.sleep(3)
            want = I.git("rev-parse", "-q", "--verify", f"{req['at']}^{{commit}}", ok=True).strip()
        if req["at"] and not want:
            raise RuntimeError(f"--at {req['at']}: not a commit of origin/main that this service has seen")
        if want and want != at:
            move(src, at, want)
            at = want
        lost = set()
        if req.get("with") and joint(v, req, src, at, res, t0):
            return
        killed = collided = 0
        for attempt in range(1, 8):
            lost.clear()
            BUILT.clear()
            res.pop("note", None)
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
                marker = v / "emit-blocked"
                argv = guard_cargo(src, argv, marker, left, req["info"].get("shared"))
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
                if marker.is_file():
                    res.update(status="emission unavailable", rc=2, commit=at, note=marker.read_text()[:500])
                    return
                rc = rc or r
                if r == 124:
                    break
            head, behind = tip()
            res |= {"status": "green" if rc == 0 else "timeout" if rc == 124 else "red", "rc": rc if rc >= 0 else 128 - rc, "commit": at, "behind": None if req["at"] else behind}
            res["lost"] = sorted(lost)
            if res["status"] == "green" and req["do"] == "test" and "ran" in BUILT and "ended" not in BUILT:
                res |= {"status": "no-test-matched", "rc": 1, "note": f"no test ran: nothing in {' '.join(req['crate'] + req['target'])} that is not ignored has {' or '.join(req['filters'])} in its name"}
                break
            if res["status"] == "green" and req["do"] in ("cargo", "test") and res["laid"] and "built" not in BUILT:
                res["note"] = ("NOTHING WAS COMPILED: none of your files is part of what this checks, so the answer is main's, not yours"
                                   + (" (a #[cfg(test)] module needs `test`, or `cargo <crate> --tests`)" if req["do"] == "cargo" else ""))
            if "collided" in BUILT and "wrong" not in BUILT and res["status"] == "red" and collided < 3 and (req["do"] != "run" or re.match(r"(cd \S+ && )?lake build [^;&|]*$", req["cmd"].strip())):
                collided += 1
                print("check: another check put the same module into Lake's cache at the same moment; this is no verdict. Again, with what is built", flush=True)
                restore(v, req, src, at)
                continue
            if "killed" in BUILT and res["status"] == "red":
                res |= {"status": "stopped by the machine", "note": "it ran out of memory and ended the compiler: this says nothing about your files"}
                if killed < 2 and req["do"] != "run":
                    killed += 1
                    print("check: the machine was out of memory and ended the compiler; this is no verdict. Again when there is room", flush=True)
                    while int(re.search(r"MemAvailable: +(\d+)", Path("/proc/meminfo").read_text())[1]) / 2**20 < (8 if POOL else 22) and time.time() - t0 < req["limit"] * 60 - 120:
                        time.sleep(5)
                    restore(v, req, src, at)
                    continue
                break
            if res["status"] != "red" or lost or "ran" in BUILT or attempt - collided >= 4 or req["at"] or head == at or req["do"] == "run":
                break
            print(f"check: red against {at[:9]}; main is at {head[:9]} now, trying there", flush=True)
            # The caller's files are put back to the old commit's first, so that the move applies cleanly.
            restore(v, req, src, at)
            move(src, at, head)
            at = head
    except Exception as e:
        res["note"] = str(e)[:500]
    finally:
        ending(v, res, t0)


def joint(v, req, src, at, res, t0):
    """Several tickets in one run: all files laid, all filters asked, and each ticket's verdict read from its own tests.
    When it does not compile, the tickets whose files the errors name are taken out and the rest tried again. Writes
    the others' answers; true when this ticket has its own too, else it goes on by itself."""
    all_ = {req["id"]: (v, req)}
    for i in req["with"]:
        x = v.parent / f"dwwcheck-{i}"
        with contextlib.suppress(OSError, ValueError):
            r, own = json.loads((x / "req.json").read_text()), v / f"with-{i}"
            own.mkdir(exist_ok=True)                          # a ticket that has its answer removes its directory, and its files are still to be taken out of the tree
            shutil.copyfile(x / "files.tar", own / "files.tar")
            all_[i] = (own, r)

    def tell(i, status, said=""):
        ans = {"status": status, "said": said, "secs": round(time.time() - t0), "peak": 0, "commit": at, "rc": 2 if status == "emission unavailable" else int(status != "green")}
        if i == req["id"]:
            res.update({"status": status, "rc": ans["rc"], "note": "in one run with other lanes' files; if yours need theirs, land after them. " + said})
        else:
            t = BASE / f"answers/{req['id']}.{i}.new"
            t.write_text(json.dumps(ans))
            t.replace(t.with_suffix(".json"))
        return i == req["id"]
    try:
        for x, r in all_.values():
            res["laid"] += lay(x, r, src, at)
    except RuntimeError as e:
        print(f"check: {e}: each goes by itself", flush=True)
        for x, r in all_.values():
            restore(x, r, src, at)
        return False
    here, done = dict(all_), False
    for _ in range(3):
        print(f"check: one run for {', '.join(r['lane'] or 'a lane' for _, r in here.values())}", flush=True)
        ask_ = req | {"filters": sorted({f for _, r in here.values() for f in r["filters"]})}
        cwd, argv = commands(ask_, src)[0]
        print(f"check: {shlex.join(argv)}", flush=True)
        if req["do"] == "test":
            argv = [*argv[:3], "--no-fail-fast", *argv[3:]]
        marker = v / "emit-blocked"
        argv = guard_cargo(src, argv, marker, req["limit"] * 60 - (time.time() - t0), req["info"].get("shared"))
        p = subprocess.Popen(argv, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        said = []
        pass_on(p.stdout, src, cwd, set(), said)
        rc, text = p.wait(), b"".join(said).decode(errors="replace")
        if marker.is_file():
            for i in here:
                done |= tell(i, "emission unavailable", marker.read_text()[:500])
            return done
        end = {m[1]: m[2] for m in re.finditer(r"^test (\S+)(?: - should panic)? \.\.\. (?:.*?)(ok|FAILED|ignored)\b", text, re.M)}
        if rc == 0 and req["do"] == "cargo":
            for i in here:
                done |= tell(i, "green")
            return done
        if req["do"] == "test" and re.search(r"^running \d+ test", text, re.M):
            out = {m[1]: m[2] for m in re.finditer(r"^---- (\S+) stdout ----\n(.*?)(?=^---- |^failures:|\Z)", text, re.M | re.S)}
            for i, (_, r) in here.items():
                ran = {n: e for n, e in end.items() if any(f in n for f in r["filters"]) and e != "ignored"}
                bad = [n for n, e in ran.items() if e == "FAILED"]
                if not ran or bad and len(here) > 1 or rc and not bad and any(e == "FAILED" for e in end.values()) is False:
                    continue                                  # nothing of its own ended, the run broke, or a test failed that another's files may have broken: by itself
                done |= tell(i, "red" if bad else "green", f"{len(ran) - len(bad)} of {len(ran)} of your tests passed" + "".join(f"\nFAILED {n}\n{out.get(n, '')[-2500:]}" for n in bad[:6]))
            break
        named = {m for b in re.split(r"\n(?=error|warning)", "\n" + text) if b.startswith("error") for m in re.findall(r"--> ([^\s:]+):\d+", b)}
        blamed = [i for i, (_, r) in here.items() if named & set(r.get("contents", {}))]
        if not blamed or len(blamed) == len(here):
            break
        print(f"check: the errors are in files of {', '.join(here[i][1]['lane'] or 'a lane' for i in blamed)}; the others go on without them", flush=True)
        for i in blamed:
            restore(*here.pop(i), src, at)
        for x, r in here.values():                            # a file they had in common is back
            lay(x, r, src, at)
        if len(here) == 1 and req["id"] in here:
            break
    if not done:
        print("check: now with this caller's files alone", flush=True)
        for x, r in all_.values():
            restore(x, r, src, at)
        for i in req["with"]:                                 # those without an answer do not wait for this one's
            if not (BASE / f"answers/{req['id']}.{i}.json").exists():
                tell(i, "by itself")
    return done


def ending(v, res, t0):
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
        if not I.oid(at, p) and not I.git("ls-tree", "-r", "--name-only", at, "--", p).strip():      # new, or generated, which Git does not hold
            was = next((x for g in SNAPSHOT if (x := Path(g) / "src" / p).is_file()), None)
            if was and (not (src / p).is_file() or (src / p).read_bytes() != was.read_bytes()):
                (src / p).parent.mkdir(parents=True, exist_ok=True)
                (src / p).unlink(missing_ok=True)
                (src / p).write_bytes(was.read_bytes())
            elif not was and (src / p).is_file():
                (src / p).unlink()


SNAPSHOT = []                                                 # where the view's tree lies as it was before any question's files: its generated files are taken from there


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


def emitting():
    """The integrator's emission, for which every batch waits, is running."""
    try:
        return "emit" in json.loads((I.LOOP / "now.json").read_text())["now"].get("lean", ["", ""])[1]
    except (OSError, ValueError):
        return False


def step(name, cmd, cwd, mem, limit_s, weight=300, env=None, share=None, shared=False):
    """A follower's build in the service's slice. (exit code, seconds, its log). With `share`, that is called every
    two minutes meanwhile, to snapshot what is built so far: cargo and Lake take a tree caught in the middle of a
    build as they take one after a crash, and build again what was not finished."""
    lg = LOGS / f"{name}.log"
    e = tool_env() | threads(5 if emitting() else HERE.get("threads", 8)) | (env or {})
    t0 = time.time()
    while min(free_gb("/"), free_gb(W)) < FLOOR_GB:
        log(f"{name}: waiting, {free_gb('/')} GB free on /, {free_gb(W)} in the image")
        time.sleep(60)
    call = ["bash", "-c", f"cd {shlex.quote(str(cwd))} && {cmd}"]
    if shared:
        call = cargo_args(True, shlex.split(cmd))
    argv = as_user(["env", "-i", *(f"{k}={x}" for k, x in e.items()), *call])
    if shared:
        argv = [*NEW_MOUNTS, "bash", "-c", I.cache_mounts(cwd, Path(e["HOME"])) + ' && exec "$@"', "_", *argv]
    argv = scope(f"dwwfollow-{name}-{os.getpid()}-{int(t0)}", mem, limit_s, weight, argv)
    while not SECOND and int(re.search(r"MemAvailable: +(\d+)", Path("/proc/meminfo").read_text())[1]) / 2**20 < 20 + claimed():
        time.sleep(5)                                         # under 12 the machine ends compilers, the lanes' first
    while REPO and emitting():                                # the other repository's builds do not start beside an emission
        time.sleep(10)
    with open(lg, "w") as out:
        if LEAVING:                                           # one that waited for its turn does not start on the way out
            time.sleep(3600)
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


def emitted_commit():
    """Followers build exactly the generation that arrived under store.lock."""
    with I.stored(read=True):
        record = json.loads((I.LOOP / "emitted.json").read_text())
        if not record.get("verified"):
            raise RuntimeError("waiting for the first verified emission")
        return record["commit"]


def artifacts(src, expected=None):
    """The generated files Git does not hold, as the integrator last emitted them; what it has not emitted
    yet, as a caller sent it."""
    with I.stored(read=True):
        if expected and json.loads((I.LOOP / "emitted.json").read_text())["commit"] != expected:
            raise RuntimeError("new emission during checkout, taking it on the next pass")
        has = set((I.LOOP / "outputs").read_text().split("\n"))
        sent = [f for f in (W / "extra").rglob("*") if f.is_file()]
        # A file that has been committed since a caller sent it is Git's: the old copy was laid over it in every tree (rollup_anchors.txt, 2026-12-26).
        kept = set(I.git("ls-files", "-z", "--", *(str(f.relative_to(W / "extra")) for f in sent), tree=src).split("\0")) if sent else set()
        for f in sent:
            r = str(f.relative_to(W / "extra"))
            if r in kept or r in has or any(r.startswith(x) for x in has if x.endswith("/")) and (I.ARTS / r).exists():
                f.unlink()
            elif not (src / r).exists() or (src / r).read_bytes() != f.read_bytes():
                (src / r).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(f, src / r)
        mark, now = src.parent / "emitted.json", (I.LOOP / "emitted.json").read_text()
        if not mark.exists() or mark.read_text() != now:
            I.copy_new(I.LOOP / "outputs", I.ARTS, src, json.loads(mark.read_text()).get("rev") if mark.exists() else None)
        if expected:
            pinned = json.loads(now)["verified"]
            verify = ["python3", "scripts/emit_cache.py", "--verify-files", pinned]
            if subprocess.run(verify, cwd=src).returncode:
                # A prior interrupted copy or damage of the same size can
                # escape the incremental copy. Repair from the locked source.
                I.copy_new(I.LOOP / "outputs", I.ARTS, src, None)
                subprocess.run(verify, cwd=src, check=True)
        mark.write_text(now)
        return json.loads(now).get("verified")


def failed(lg):
    return sorted({f"{m[1]} ({m[2] or 'lib'}{' ' + m[3] if m[3] else ''})" for m in I.FAILED.finditer(lg.read_text(errors="replace"))})


def rust_loop():
    src, done = W / "rust/src", None
    while True:
        try:
            fetch()
            c = emitted_commit()
            shared = not POOL and not REPO and I.share_rust(BASE)
            now = (c, (W / "extra").stat().st_mtime, (I.LOOP / "emitted.json").stat().st_mtime, shared)
            if now == done or heard_of() and time.time() - STATE.get("rust_at", 0) < 1200:      # on hbox once in 20 minutes: what is asked here needs hbox itself, and a red goes on at the tip
                time.sleep(10)
                continue
            STATE["rust_at"] = time.time()
            I.checkout(src, c)
            verified = artifacts(src, c)
            rc, s, lg = step("rust-lib", "cargo check --locked --workspace --lib --keep-going", src, 24, 3600, weight=2000, shared=shared)
            red = failed(lg) or (["the workspace"] if rc else [])
            STATE["good"] = STATE["good"] if red else c
            ws = I.Workspace.of(src, "Cargo.toml", c)
            info = {"matched": verified, "shared": shared, "red": red, "good": STATE["good"], "closure": {n: ws.closure(n) for n in ws.member}, "dir": {n: ws.dir(i) for n, i in ws.member.items()},
                    "errors": "\n".join(re.findall(r"^error.*\n.*-->.*", lg.read_text(errors="replace"), re.M)[:20])}

            def share():
                snapshot("rust", c, info)
            share()
            log(f"rust {c[:9]}: libraries {s} s, red {red}")
            # Then the tests' build, which checks start from; every 45 minutes the check of all targets instead, for the verdict.
            # Both are the second machine's when it is there: most tests are asked of it, and the verdict reads its check. Here then once in 45 minutes
            # the tests' build, 16 minutes of most of these cores, so that what is asked here does not start from an old one.
            if heard_of() and time.time() - STATE.get("tests_at", 0) < 2700:
                keep_state()
                done = now
                continue
            if not heard_of() and time.time() - STATE["all_at"] > 2700 and STATE["tests"]:
                STATE["all_at"] = time.time()
                rc, s, lg = step("rust-all", "cargo check --locked --workspace --all-targets --keep-going", src, 32, 3600, weight=50, shared=shared)
                STATE["rust"] = {"status": "no-artifact-yet" if rc and I.only_lacks(lg) else "red" if rc else "green", "secs": s, "peak": 0, "log": str(lg), "commit": c, "red": failed(lg)}
            else:
                crates = {g["crate"] for g in I.gate_rows(src) if not g.get("bad") and g["target"] == "lib" and not g["features"] and ":" not in g["crate"]}
                # Cargo ends the whole build at the first crate that does not compile, so what is made of a broken library is left out with it. Until
                # 2026-12-26 only the crate itself was: one new file that no emission had written yet, and no test was built on any machine.
                def without(names):
                    dirs = {info["dir"][n] for n in names if n in info["dir"]}
                    return names | {n for n in crates if dirs & set(info["closure"].get(n, []))}
                bad = without({x.split(" ")[0] for x in red if x.endswith("(lib)")})
                for _ in range(5):
                    rc, s, lg = step("rust-tests", "cargo test --locked --no-run --lib " + " ".join(f"-p {x}" for x in sorted(crates - bad)), src, 40, 5400, weight=1000, share=share, shared=shared)      # each check that runs a test starts from this
                    more = {m[1] for m in I.FAILED.finditer(lg.read_text(errors="replace"))} - bad
                    if not rc or not more:
                        break
                    bad |= without(more)
                STATE["tests"], STATE["tests_at"] = {"secs": s, "left out": sorted(bad), "commit": c}, time.time()
            log(f"rust {c[:9]}: {lg.stem} exit {rc}, {s} s")
            # Nothing had cleared this target: on 2026-12-24 it held 2,377 incremental states, 24 of one crate, and the image had grown to 112 GB.
            if time.time() - STATE.get("cleared", 0) > 3600:
                STATE["cleared"] = time.time()
                I.clear_stale(ws.member, [W / "rust/target"], 2, 3, 3, united=True)
            share()
            keep_state()
            done = now
        except Exception:
            log("rust: " + traceback.format_exc()[-1500:])
            time.sleep(30)


def one_pass(stage, commit):
    """Inside a mount namespace, over the layers so far: bring the tree to the commit and build."""
    os.environ.update(tool_env() | threads(5))
    I.git("config", "core.checkStat", "minimal")              # a file in another layer has another inode
    src = W / "rust/src"
    src.mkdir(exist_ok=True)
    I.checkout(src, commit)
    artifacts(src, commit)
    if stage == "lib":
        cmd, name = "cargo check --locked --workspace --lib --keep-going", "rust-lib"
    else:
        crates = sorted({g["crate"] for g in I.gate_rows(src) if not g.get("bad") and g["target"] == "lib" and not g["features"] and ":" not in g["crate"]})
        cmd, name = "cargo test --locked --no-run --lib " + " ".join(f"-p {x}" for x in crates), "rust-tests"
    with open(LOGS / f"{name}.log", "w") as out:
        rc = subprocess.run(["bash", "-c", cmd], cwd=src, stdout=out, stderr=subprocess.STDOUT).returncode
    ws, lg = I.Workspace.of(src, "Cargo.toml", commit), LOGS / f"{name}.log"
    (W / "pass.json").write_text(json.dumps({"rc": rc, "red": failed(lg) or (["the workspace"] if rc else []), "closure": {n: ws.closure(n) for n in ws.member}, "dir": {n: ws.dir(i) for n, i in ws.member.items()},
                                             "errors": "\n".join(re.findall(r"^error.*\n.*-->.*", lg.read_text(errors="replace"), re.M)[:20])}))


def layer_loop():
    """The second machine's snapshots: each pass writes in a new overlay layer over the earlier ones, and the layer is
    never written again. After a dozen they are copied into one."""
    layers, done = W / "layers", {}
    layers.mkdir(exist_ok=True)

    def inside(stack, top, argv, name):
        for x in ("u", "w"):
            (top / x).mkdir(parents=True)
        inner = 'set -e; mount -t overlay overlay -o "volatile,userxattr,lowerdir=$1,upperdir=$2/u,workdir=$2/w" "$3"; shift 3; exec "$@"'
        with open(LOGS / f"{name}.out", "w") as out:
            return subprocess.run(scope(f"dwwfollow-{name}-{os.getpid()}-{int(time.time())}", 14, 7200, 1000, [*NEW_MOUNTS, "bash", "-c", inner, "_", ":".join(stack), str(top), str(W / "rust"), *argv]),
                                  stdout=out, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL).returncode
    lib, born = {}, (CODE / "check.py").stat().st_mtime
    while True:
        try:
            if (CODE / "check.py").stat().st_mtime != born:
                time.sleep(2)
                os.execv(sys.executable, [sys.executable, "-I", str(CODE / "check.py"), "_follow"])
            fetch()
            c = emitted_commit()
            mark = (c, (I.LOOP / "emitted.json").read_text(), (W / "extra").stat().st_mtime)
            stage = "lib" if done.get("lib") != mark else "tests" if done.get("tests") != mark else None
            if not stage or min(free_gb("/"), free_gb(W)) < 60:
                time.sleep(10)
                continue
            js = sorted(GENS.glob("rust-*.json"))
            stack = json.loads(js[-1].read_text())["layers"] if js else []
            if not stack:
                (layers / "empty").mkdir(exist_ok=True)
                stack = [str(layers / "empty")]
            stamp = time.strftime("%m%d%H%M%S")
            t0, top = time.time(), layers / stamp
            (W / "pass.json").unlink(missing_ok=True)
            inside(stack, top, ["python3", "-I", str(CODE / "check.py"), "_pass", stage, c], f"rust-{stage}")
            got = json.loads((W / "pass.json").read_text())
            stack = [str(top / "u"), *stack]
            if len(stack) > 12:
                flat = layers / f"{stamp}f"
                (flat / "u").mkdir(parents=True)
                inside(stack, layers / f"{stamp}t", ["cp", "-a", f"{W}/rust/.", f"{flat}/u/"], "flatten")
                stack = [str(flat / "u")]
            if stage == "lib":
                lib = {k: got[k] for k in ("red", "closure", "dir", "errors")}
                STATE["good"] = STATE["good"] if got["red"] else c
            n = GENS / f"rust-{stamp}-{c[:9]}.json"
            n.with_suffix(".new").write_text(json.dumps({"commit": c, "at": time.time(), "layers": stack, "matched": True, "good": STATE["good"], "tests": done.get("tests") is not None or stage == "tests", **(lib or got)}))
            n.with_suffix(".new").replace(n)
            done[stage] = mark
            log(f"rust {c[:9]}: {stage} exit {got['rc']}, {round(time.time() - t0)} s, {len(stack)} layers, red {got['red'][:6]}")
            keep_state()
            for old in sorted(GENS.glob("rust-*.json"))[:-1]:
                with open(old) as f, contextlib.suppress(BlockingIOError):
                    fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    old.unlink()
            used = {Path(x).parent.name for j in GENS.glob("rust-*.json") for x in json.loads(j.read_text())["layers"]}
            for d in layers.iterdir():
                if d.name not in used and d.name != "empty":
                    subprocess.run(wipe(d))
        except Exception:
            log("rust: " + traceback.format_exc()[-1500:])
            time.sleep(60)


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
            rc, s, lg = step("lean", f"timeout 40m lake build {targets}", src, 40, 3000, share=share, env=threads(6))
            STATE["lean"]["."] = {"status": "green" if rc == 0 else "unfinished" if rc == 124 else "red", "secs": s, "peak": 0, "log": str(lg), "commit": c}
            share()
            log(f"lean {c[:9]}: {STATE['lean']['.']['status']} {s} s")
            keep_state()
            done = None if rc == 124 else c
        except Exception:
            log("lean: " + traceback.format_exc()[-1500:])
            time.sleep(30)


LEAN_GB = HERE.get("lean_gb", 48)                            # of one project's build


def heard_of():
    """The states that hbox has had in the last ten minutes of the other machines that are servers of ours and have both trees (push)."""
    return [] if SECOND or REPO else [f for f in BASE.glob("*-state.json") if time.time() - f.stat().st_mtime < 600]


def built_there():
    """The Lean projects that another machine of the desk has built: hbox, which is for what it alone can do, does not build those (one takes up to
    48 GB). None when no such machine has been heard of for ten minutes (push)."""
    with contextlib.suppress(OSError, ValueError, KeyError):
        if known := heard_of():
            return {p for f in known for p in json.loads(f.read_text())["lean"]}
    return set()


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
                if diff is None or old["status"] == "oom" or any(I.under(x, I.lean_deps(src, p)) for x in diff):      # ended for memory: no verdict yet
                    todo.append(p)
                else:
                    old["commit"] = c
            there = built_there()
            todo = [p for p in todo if p not in there]        # with nothing left the sources of the tip are still snapshot below
            if todo and all(STATE["lean"].get(n, {}).get("status") == "oom" and time.time() - STATE["stepped"].get(n, 0) < 600 for n in todo):
                time.sleep(10)                                # only what the machine had no room for a moment ago
                continue
            if not todo:
                keep_state()
                if json.loads((sorted(GENS.glob("lean-*.json")) or [None])[-1].read_text())["commit"] != c:
                    snapshot("lean", c, {"red": [n for n, x in STATE["lean"].items() if x["status"] != "green"], "projects": I.lean_projects(src), "lean": STATE["lean"]})
                time.sleep(10)
                continue
            # The two most others and most checks import come round half an hour sooner; one that is not green, an hour, so that its fix
            # is seen, but not again within ten minutes.
            def turn(n):
                at = STATE["stepped"].get(n, 0)         # one that never had a turn has the next
                bad = STATE["lean"].get(n, {}).get("status", "green") != "green" and time.time() - at > 600
                return at - 1800 * (n in ("dsig-v2/lean", "panzk/lean")) - 3600 * bad
            p = min(todo, key=turn)
            STATE["stepped"][p] = time.time()
            d = LOGS / "lean" / f"{time.strftime('%m%d-%H%M%S')}-{c[:9]}"
            d.mkdir(parents=True)
            shutil.copyfile(src / "scripts/hbox_verdict.sh", d / "driver.sh")
            def share():
                snapshot("lean", c, {"red": [n for n, x in STATE["lean"].items() if x["status"] != "green"], "projects": I.lean_projects(src), "lean": STATE["lean"]})
            # The project's own step of the whole-tree verdict: every library and program it declares.
            for again in range(3):
                rc, s, lg = step("lean", f"bash {d}/driver.sh --on-hbox {d} lean:{p}", src, LEAN_GB, 3 * 3600,
                                 env={"HBV_ROOT": str(W / "lean"), "HBV_EMITTED": "1", "HBV_LEAN_THREADS": str(HERE.get("threads", 8)), "HBV_LEAN_MEM": f"{LEAN_GB}G", "SWARM_BUILD_INNER": "1"}, share=share)
                said = "".join(f.read_text(errors="replace") for f in d.glob("lean_*.log"))
                ended = re.search(r"exited with code (143|137)", said) and not re.search(r"^error: \S+\.lean:\d+", said, re.M)
                collided = "error: failed to cache artifact" in said and not re.search(r"^error: \S+\.lean:\d+", said, re.M)
                if not (ended and again < 1 or collided):
                    break                                     # else the machine ended a compiler for memory, or a check cached the same module: again
            got = I.steps_of(d, c).get(f"lean:{p}") or {"status": "red", "secs": s, "peak": 0, "log": str(lg), "commit": c}
            if ended and got["status"] == "red":
                got["status"] = "oom"                         # no verdict on the project
            STATE["lean"][p] = got
            share()
            # What only a built project shows, a step of its own: the checks have the build already. A few minutes, so not after every one.
            if got["status"] == "green" and time.time() - STATE.setdefault("read", {}).get(p, {}).get("at", 0) > 3 * 3600:
                (d / "read").mkdir()
                step("read", f"bash {d}/driver.sh --on-hbox {d}/read read:{p}", src, 16, 3600, env={"HBV_ROOT": str(W / "lean"), "HBV_EMITTED": "1", "SWARM_BUILD_INNER": "1"})
                if f"read:{p}" in (seen := I.steps_of(d / "read", c)):
                    STATE["read"][p] = seen[f"read:{p}"] | {"at": time.time()}
            log(f"lean {c[:9]}: {p} {got['status']} {got['secs']} s, {len(todo) - 1} more to build")
            keep_state()
        except Exception:
            log("lean: " + traceback.format_exc()[-1500:])
            time.sleep(30)


def follow():
    VIEWS.mkdir(parents=True, exist_ok=True)
    lock = open(W / "follow.lock", "w")
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    if (W / "state.json").exists():
        STATE.update(json.loads((W / "state.json").read_text()))
    os.environ.update({k: x for k, x in tool_env().items() if k in ("PATH", "HOME", "RUSTC")})
    subprocess.run([*SYSTEMCTL, "set-property", "--runtime", *(["emberpool.slice", "MemoryMax=20G", "CPUQuota=1000%", "CPUWeight=20"] if POOL else [SLICE, f"MemoryMax={SLICE_GB}G", "MemorySwapMax=0", *([f"CPUQuota={HERE['cpus']}00%", f"CPUWeight={HERE.get('weight', 100)}"] if "cpus" in HERE else [])])], check=True)

    def leave(*_):
        LEAVING.append(True)
        for f in subprocess.run([*SYSTEMCTL, "list-units", "--plain", "--no-legend", f"dwwfollow-*-{os.getpid()}-*"], capture_output=True, text=True).stdout.splitlines():
            subprocess.run([*SYSTEMCTL, "stop", f.split()[0]])
        os._exit(0)
    signal.signal(signal.SIGTERM, leave)
    for d in GENS.iterdir():                                  # a snapshot the last follower did not live to name
        if d.suffix != ".json" and not POOL and not d.with_name(d.name + ".json").exists():
            subprocess.run(["sudo", "-n", "btrfs", "-q", "subvolume", "delete", str(d)], stdout=subprocess.DEVNULL)
    log("the follower starts")
    for f, a in [(layer_loop, ())] if POOL else [(one_project_loop, (OTHERS[REPO][2],))] if REPO else [(rust_loop, ())] + [(lean_loop, ())] * HERE.get("lean", True):      # without a Lean tree it bids on no question that needs one (quote)
        threading.Thread(target=f, args=a, daemon=True).start()
    last, swept = None, 0
    while True:
        now = emitting()                                      # then the service gives way
        if now != last and not REPO and not SECOND:
            last = now
            subprocess.run(["sudo", "-n", "systemctl", "set-property", "--runtime", SLICE, f"CPUWeight={60 if now else 100}", "CPUQuota=1400%"])
        if not REPO:                                          # a check that outgrew its place goes on with less of the machine
            every = [(x, r) for w in VIEWS.parent.iterdir() for x, r in running(w)]
            for x, r in every:
                if r.get("began"):
                    # A test that takes long is slower than hoped, not a script; and one that others wait for counts for each.
                    n = min(2000, (WEIGHT[size(r)] if r["do"] == "run" else max(WEIGHT[size(r)], 80)) * (1 + sum(1 for _, q in every if q.get("leader") == r.get("id"))) * (4 if r.get("critical") else 1))
                    if WEIGHTS.get(x.name) != n:
                        WEIGHTS[x.name] = n
                        subprocess.run([*SYSTEMCTL, "set-property", "--runtime", f"{x.name}.scope", f"CPUWeight={n}"], capture_output=True)
        time.sleep(10)
        if time.time() - swept < 600:
            continue
        swept = time.time()
        for d in (BASE / "answers").glob("*"):
            if time.time() - d.stat().st_mtime > 3 * 86400:
                d.unlink(missing_ok=True)
        if not REPO and not POOL:                             # the Lean cache, a second copy of what the trees hold: the newest 6 GB
            size_ = 0
            for st, f in sorted(((f.stat(), f) for f in (BASE / "lakecache").rglob("*") if f.is_file()), key=lambda x: -x[0].st_mtime):
                size_ += st.st_size
                if size_ > 6 << 30:
                    f.unlink(missing_ok=True)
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
    rs = [r for _, r in running() if "id" in r]
    for r in sorted((r for r in rs if r.get("began")), key=lambda r: r["began"]):
        print(f"running {r['id']}: {r['lane']}, {round(time.time() - r['began'])} s of about {r['est']}: {r['what'][:100]}" + (f" (with {len(r['with'])} others)" if r.get("with") else ""))
    for r in sorted((r for r in rs if not r.get("began")), key=urgency):
        print(f"waiting {r['id']}: {r['lane']}, {round(time.time() - r['came'])} s, for {'ticket ' + r['leader'] if r['leader'] else r.get('held') or 'its turn'}: {r['what'][:100]}")


def show(tid):
    if not (BASE / f"answers/{tid}.log").exists():
        print(f"check: no log of {tid} here", file=sys.stderr)
        return 4
    sys.stdout.write((BASE / f"answers/{tid}.log").read_text(errors="replace"))


def dispatch_log(n="40"):
    """The last questions: how each was answered, how long it waited and for what; then the last day in sums."""
    rows = [l.split("\t") for l in (BASE / "logs/dispatch.tsv").read_text().splitlines()]
    print("ended     ticket          how         status      ran s  waited s  for            lane: question")
    for f in rows[-int(n):]:
        print(f"{time.strftime('%H:%M:%S', time.localtime(float(f[0])))}  {f[1]:14}  {f[3]:10}  {f[4]:10}  {f[5]:>5}  {f[6]:>8}  {f[7]:13}  {f[2]}: {f[9][:90]}")
    day = [f for f in rows if time.time() - float(f[0]) < 86400]
    for how in sorted({f[3] for f in day}):
        w = sorted(int(f[6]) for f in day if f[3] == how)
        print(f"{how}: {len(w)} in a day, median wait {w[len(w) // 2]} s, longest {w[-1]} s")


def critical(*lanes):
    """The lanes whose questions go first (by prefix); without names, print them; `none` clears."""
    f = BASE / "critical"
    if lanes:
        f.write_text("" if lanes == ("none",) else "\n".join(lanes) + "\n")
    print(f.read_text() if f.exists() else "")


# ---------------------------------------------------------------------------------------------
# The caller's side
# ---------------------------------------------------------------------------------------------
SSH = ["ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=10", "-o", "ServerAliveInterval=15", "-o", "ServerAliveCountMax=4", "hbox"]


BUS = Path.home() / ".dww-xbus"


HOSTS = {"hbox": [*SSH, f"python3 -I {BASE}/code/check.py"]}
# {"ssh": the login there, "in": what enters the system with the trees, "at": their directory}, or a list of such, each with its "name" (one without is
# `second`) and, in "here", the "letter" its tickets begin with. Without the file hbox is alone.
# Of a server of our own also "here": its sizes (HERE; "cpus": the threads that all of the desk may use there, for the machine has other tenants, and "weight" beside theirs of 100), "mem", "limit", "jobs": the most a question may ask there, and the build jobs it has; and
# "from_hbox": {"ssh": the login as hbox reaches it, "key": the file on hbox that opens it}, for hbox to feed it.
SECOND_AT = Path(os.environ.get("CHECK_SECOND") or Path.home() / "swarm/check-second.json")
THERE = {}                                                    # name -> what the file says of it
if sys.platform == "darwin" and SECOND_AT.exists():     # who asks is on the Mac
    said_ = json.loads(SECOND_AT.read_text())
    for m_ in said_ if isinstance(said_, list) else [said_]:
        THERE[m_.get("name", "second")] = m_
        HOSTS[m_.get("name", "second")] = ["ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=6", "-o", "ServerAliveInterval=15", "-o", "ServerAliveCountMax=4", "-o", "LogLevel=ERROR", m_["ssh"], f"{m_['in']} python3 -I {m_['at']}/code/check.py"]


def ours(host):
    """A machine beside hbox that is a server of our own, with both trees."""
    return "here" in THERE.get(host, {})


def on(host, *args, **kw):
    """One command of the desk on a machine; its arguments are plain words."""
    if host not in HOSTS:
        sys.exit(f"check: there is no {host} machine: {SECOND_AT} would say where")
    return subprocess.run([*HOSTS[host][:-1], " ".join([HOSTS[host][-1], *args])], **kw)


def tell(host, *args, **kw):
    """The same for one that is to answer within a minute: its exit code, 255 when the machine does not."""
    try:
        rc = on(host, *args, timeout=60, **kw).returncode
    except subprocess.TimeoutExpired:
        rc = 255
    if rc == 255:
        print(f"check: {host} does not answer", file=sys.stderr, flush=True)
    return rc


def lean_is_old(req, state):
    """Whether hbox leaves a question to another machine that can answer it: its Lean trees are far behind, and all but a plain cargo command may
    build in them. On 2026-12-27 ten questions at once compiled panzk/lean there nearly from nothing, ended after 45 minutes without an answer,
    and by their load kept the follower from ever renewing the tree. What no other machine can answer still comes to hbox."""
    return req["do"] != "cargo" and time.time() - state.get("stepped", {}).get("panzk/lean", 0) > 12 * 3600


def quote(line):
    """What a question would wait and take here, for the caller to choose a machine: base64 of its JSON in, JSON out."""
    req = {"kind": "rust"} | json.loads(base64.b64decode(line))
    name_it(req)
    req["est"] = estimate(req, history())
    kind, rs = size(req), [r for w in VIEWS.parent.iterdir() for _, r in running(w) if "born" in r]
    same = sum(1 for r in rs if size(r) == kind)
    js = sorted(GENS.glob(f"{req['kind']}-*.json"))
    age = I.git("rev-list", "--count", f"{json.loads(js[-1].read_text())['commit']}..refs/heads/main").strip() if js else ""
    ahead = sum(min(r["est"], 1800) for r in rs if size(r) == kind and not r.get("began")) + sum(max(30, r["est"] - time.time() + r["began"]) for r in rs if size(r) == kind and r.get("began"))
    n = places(kind)
    lg = LOGS / "rust-tests.log"
    built = SECOND and js and lg.exists() and "Executable unittests" in lg.read_text(errors="replace") and lg.stat().st_mtime < json.loads(js[-1].read_text())["at"]
    if HERE and (W / "state.json").exists():                  # once built, the tree has it whatever is being built again now
        built = built or json.loads((W / "state.json").read_text()).get("tests")
    if SECOND and req["do"] == "test" and not (built or js and json.loads(js[-1].read_text()).get("tests")):
        n = 0                                                 # its test build is not there yet: a test would compile everything
    if HERE and js and (req["kind"] == "lean" or re.search(r"\blake\b|emit-all|scripts/|\b(ba)?sh ", req["cmd"])):
        at = sorted(GENS.glob("lean-*.json"))                 # nor does it bid on a Lean project that it has not built once
        known = json.loads(at[-1].read_text()) if at else {"projects": [], "lean": {}}
        asked = {max((q for q in known["projects"] if I.under(f, [q])), key=len, default=None) for f in req["files"]} if req["kind"] == "lean" \
            else {p for p in known["projects"] if re.search(rf"\b{re.escape(p)}(?![\w/-])", req["cmd"])} or set(known["projects"]) or {None}
        n = n if all(p in known["lean"] for p in asked) else 0
    if not HERE and not POOL and (W / "state.json").exists() and lean_is_old(req, json.loads((W / "state.json").read_text())):
        n = 0
    print(json.dumps({"wait": 1e9 if not n or not js else 0 if same < n else ahead / n, "est": req["est"], "behind": age, "mine": any(topic(r) == topic(req) and r["lane"] == req["lane"] for r in rs),
                      "busy": len(rs) + max(0, round(os.getloadavg()[0] - 0.75 * os.cpu_count()))}))      # what its other tenants run counts too


def can_move(req, host):
    """What another machine can answer. A desktop: a question of cargo's with a modest cap (a limit given out of caution is cut to half an hour
    there). A server of our own: every question on this repository but one for a GPU, and of the scripts those that only call cargo and Lake. One
    that has hbox's programs at hbox's paths ("tools") takes every script that names, itself or in a script of ours that it calls, nothing of the GPU or /tank."""
    if req["repo"] or req["at"] and not ours(host) or req["mem"] > THERE[host].get("mem", 16):
        return False
    if not ours(host):
        return req["do"] in ("cargo", "test")
    if "vulkan" in " ".join([*req["args"], *req["crate"], req["cmd"]]).lower():
        return False
    if req["do"] == "run" and THERE[host].get("tools"):
        here = Path(__file__).resolve().parent.parent
        text = req["cmd"] + "".join(f.read_text(errors="replace") for x in set(re.findall(r"[\w./-]+\.(?:sh|py|mjs)\b", req["cmd"])) if (f := here / x).is_file())
        return not re.search(r"/tank|/srv/|\b(sudo|ssh|rsync)\b|vulkan|\bGPU\b|/home/(?!hbox/(lanes/dww-|\.cargo|\.local|\.elan|\.rustup|\.foundry))", text, re.I)
    return req["do"] != "run" or not re.search(r"/tank|/home/|/srv/|~|\$[({H]|`|\b(cargo|lake) \+|\b(sudo|ssh|git|curl)\b", req["cmd"]) \
        and all(re.match(r"(cd|cargo|lake|echo|set|grep|tail|head)\b", x.strip()) for x in re.split(r"&&|\|\||[;|\n]", req["cmd"]) if x.strip())


def choose(req):
    """The machine for a question: hbox unless the other answers clearly sooner. A line it already has for the same topic decides first."""
    can = [h for h in THERE if can_move(req, h) and h != req.get("from")]
    if not can:
        return "hbox"
    q = base64.b64encode(json.dumps({k: req[k] for k in ("do", "kind", "crate", "target", "args", "filters", "files", "cmd", "limit", "lane", "after")}).encode()).decode()
    got, came = {}, queue.Queue()

    def one(h):
        try:                                                  # no pipe for stderr: what a login goes through holds it open after the ssh is ended
            came.put((h, json.loads(on(h, "_quote", q, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, timeout=12).stdout)))
        except (subprocess.TimeoutExpired, ValueError):
            came.put((h, None))
    for h in ["hbox", *can]:                                  # daemons: the answer does not wait for a machine that is away
        threading.Thread(target=one, args=(h,), daemon=True).start()
    until, to = None, None
    while len(got) <= len(can):
        try:
            h, b = came.get(timeout=None if until is None else max(0, until - time.time()))
        except queue.Empty:
            break
        got[h] = b
        to = placed(req, got)
        if to and all(h in got for h in ["hbox", *can]):
            break
        until = until or (time.time() + 3 if to else None)    # the others may have an earlier turn, or this lane's line; a machine that is away has neither
    to, wait = placed(req, got) or ("hbox", 0)
    if wait > 600:                                            # better than a check here, and a script, which may build for half an hour, waits whatever it takes
        print(f"check: about {round(wait / 60)} min of waiting for a script; `lb run --lane <you> -- '<command>'` (~/swarm/bin/lb) begins at once", flush=True)
    return to


def placed(req, got):
    """The machine by the quotes that have come, and the wait there when it is a server of ours that hbox's quote does not change; None while it takes hbox's, which has not come."""
    # Of those that have room now or will soonest, one where this lane has asked the same before, and then the one with the fewest questions.
    said = sorted((b["wait"], not b["mine"], b.get("busy", 0), h) for h, b in got.items() if h != "hbox" and b and b["wait"] < 1e8)
    if said:
        wait, others, busy, h = said[0]
        a = got.get("hbox")
        # hbox takes what it could begin at once, where it is clearly the quieter one and its tree is of today: on 2026-12-26 it stood at load 0 of 24
        # beside servers at 70 to 107 of 48, which carry the pool of `lb` as well.
        if a and a["wait"] == 0 and others and not req.get("moving") and (wait > 0 or busy > a.get("busy", 0) + 8) and int(a.get("behind") or 0) <= 80:
            return "hbox", 0
        if wait == 0 and (ours(h) or req.get("moving")):      # at once there, whatever place it has here
            return h, 0
        if ours(h) and wait <= (7200 if req["do"] == "run" else 600) and not req.get("moving"):     # hbox is for what it alone can do: ten minutes of waiting there are
            return h, wait
    if "hbox" not in got:
        return None
    a = got["hbox"]
    if not said or req.get("moving") or a and a["mine"]:
        return "hbox", 0
    return (h if not a or not others or (wait <= a["wait"] + 60 if ours(h) else a["wait"] > wait + 45) else "hbox"), 0


def push(name="second"):
    """hbox's part of another machine that is a server of ours (feeds-<name>.json says where): main as soon as it has moved, the artifacts of each
    emission, the Solana programs; and back from there each answer with its log, and what its follower built, so that nothing is there alone."""
    to = json.loads((BASE / f"feeds-{name}.json").read_text())
    far, sh, sent, emitted = f"{to['ssh']}:{to['at']}", f"ssh -i {to['key']} -o BatchMode=yes -o ConnectTimeout=10 -o ServerAliveInterval=15 -o ServerAliveCountMax=4", None, None
    lock = open(BASE / f"push-{name}.lock", "w")
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)

    def copy(*a):
        r = subprocess.run(["rsync", "-a", "--timeout=120", "-e", sh, *map(str, a)], capture_output=True, text=True, timeout=1800)
        if r.returncode not in (0, 23, 24):                   # a file that went away meanwhile
            raise RuntimeError(f"rsync {a[-1]}: {r.stderr.strip()[-300:]}")
    while True:
        try:
            tip = fetch()
            if tip != sent:
                r = subprocess.run(["git", "push", "-q", f"{far}/repo.git", "+refs/heads/main:refs/heads/main"], env=dict(os.environ, GIT_DIR=str(W / "repo.git"), GIT_SSH_COMMAND=sh),
                                   capture_output=True, text=True, timeout=1200)
                if r.returncode:
                    raise RuntimeError("git push: " + r.stderr.strip()[-300:])
                sent = tip
            copy("--delete", f"{BASE}/sbf/current/", f"{far}/sbf/current/")
            now = (I.LOOP / "emitted.json").read_text()
            if now != emitted:
                with I.stored(read=True):
                    now = (I.LOOP / "emitted.json").read_text()
                    copy("-Rc", "--delete", "--delay-updates", f"--rsync-path=flock {to['at']}/store.lock rsync",
                         f"{I.ROOT}/./artifacts", f"{I.ROOT}/./loop/outputs", f"{I.ROOT}/./loop/emitted.json", f"{far}/")
                emitted = now
                print(time.strftime("%m-%d %H:%M:%S"), f"fed {tip[:9]}, artifacts of {json.loads(now).get('commit', '')[:9]}", flush=True)
            copy(f"--include={to.get('letter', 'L')}*", "--exclude=*", f"{far}/answers/", f"{BASE}/answers/")
            copy(f"{far}/state.json", f"{BASE}/{name}-state.json")
            os.utime(BASE / f"{name}-state.json")              # when it was heard of (built_there)
            copy("--exclude=follow.*", f"{far}/logs/", f"{BASE}/logs/{name}/")
        except Exception as e:
            print(time.strftime("%m-%d %H:%M:%S"), repr(e)[:400], flush=True)
            time.sleep(30)
        time.sleep(10)


FED = BUS / "checks/fed"                                      # what the second machine has been given


def head_of_feed():
    r = I.git("rev-parse", "-q", "--verify", "refs/heads/main", ok=True).strip() if (W / "repo.git").exists() else ""
    print(r or "none")


def take_feed():
    """A tar on stdin: a Git bundle, and files under artifacts/, sbf/ and loop/ to be put in place."""
    for d in (W / "in", I.LOOP, I.ARTS, I.SBF / "current"):
        d.mkdir(parents=True, exist_ok=True)
    with I.stored(), tarfile.open(fileobj=sys.stdin.buffer, mode="r|") as t:
        for m in t:
            if m.isfile() and (BASE / m.name).resolve().is_relative_to(BASE) and m.name.split("/")[0] in ("in", "artifacts", "sbf", "loop"):
                to = BASE / m.name
                to.parent.mkdir(parents=True, exist_ok=True)
                with open(f"{to}.new", "wb") as f:
                    shutil.copyfileobj(t.extractfile(m), f)
                os.replace(f"{to}.new", to)
    if not (W / "repo.git").exists():
        subprocess.run(["git", "init", "-q", "--bare", str(W / "repo.git")], check=True)
    b = W / "in/bundle"
    if b.exists():
        I.git("fetch", "-q", str(b), "+refs/remotes/origin/main:refs/heads/main")
        b.unlink()
    print("fed", I.git("rev-parse", "refs/heads/main")[:9])


def feed_once():
    root = Path(__file__).resolve().parent.parent
    def git(*a, **kw):
        return subprocess.run(["git", *a], cwd=root, capture_output=True, **kw)
    git("fetch", "-q", "origin", "main")
    tip = git("rev-parse", "refs/remotes/origin/main", text=True).stdout.strip()
    # What enters that system may say something of its own before the answer, and in UTF-16.
    has = re.search(r"\b([0-9a-f]{40}|none)\s*$", on("second", "_head", capture_output=True, text=True, errors="replace", timeout=60).stdout)
    if not has:
        return "does not answer"
    has = has[1]
    FED.mkdir(parents=True, exist_ok=True)
    known = json.loads((FED / "files.json").read_text()) if (FED / "files.json").exists() and has != "none" else {}
    emitted = subprocess.run([*SSH, f"cat {I.ROOTS['hbox']}/loop/emitted.json"], capture_output=True, text=True).stdout
    now, send_ = dict(known), []

    def new(base, at):
        for f in base.rglob("*"):
            if f.is_file() and now.get(k := f"{at}/{f.relative_to(base)}") != (sig := f"{f.stat().st_size} {f.stat().st_mtime_ns}"):
                now[k] = sig
                send_.append((f, k))
    new(BUS / "integrator/sbf", "sbf/current")           # what the integrator built last (scripts/integrator.py, programs())
    if emitted and emitted != known.get("emitted"):
        subprocess.run(["rsync", "-a", f"hbox:{I.ROOTS['hbox']}/loop/outputs", f"hbox:{I.ROOTS['hbox']}/loop/emitted.json", f"{FED}/"], check=True, capture_output=True)
        new(BUS / "integrator/relay", "artifacts")
        send_ += [(FED / "outputs", "loop/outputs"), (FED / "emitted.json", "loop/emitted.json")]
        now["emitted"] = emitted
    if has != tip:
        b = FED / "bundle"
        ok = has != "none" and not git("cat-file", "-e", has).returncode
        r = git("bundle", "create", str(b), "refs/remotes/origin/main", *([f"^{has}"] if ok else []))
        if r.returncode:
            return "bundle: " + r.stderr.decode()[-200:]
        send_.append((b, "in/bundle"))
    if not send_:
        return ""
    p = subprocess.Popen([*HOSTS["second"][:-1], f"{HOSTS['second'][-1]} _feed"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    # Whatever goes wrong here, the connection ends: the far side holds its store's lock while it reads. On 2026-12-24 a file that vanished under
    # its feet left one open, and for an hour every later feed waited behind it, while that machine answered from a tree of 04:38.
    late = threading.Timer(1200, p.kill)
    late.start()
    try:
        with tarfile.open(fileobj=p.stdin, mode="w|") as t:
            for f, k in send_:
                t.add(f, arcname=k)
        p.stdin.close()
        out = p.stdout.read().decode()
        if p.wait() or "fed" not in out:
            return "not taken: " + out[-200:]
    finally:
        late.cancel()
        p.kill()
    (FED / "files.json").write_text(json.dumps(now))
    return f"{out.strip()}, {len(send_)} files"


def feed(what="once"):
    """The Mac's part of the second machine: main and the artifacts, every half minute. `feed start` detaches it (72 h, PID file)."""
    if what == "start":
        FED.mkdir(parents=True, exist_ok=True)
        p = subprocess.Popen([sys.executable, __file__, "feed", "loop"], stdin=subprocess.DEVNULL, stdout=open(FED / "feed.log", "a"), stderr=subprocess.STDOUT, start_new_session=True)
        (FED / "feed.pid").write_text(str(p.pid))
        print(f"feeding, pid {p.pid}, log {FED}/feed.log")
        return
    end = time.time() + (72 * 3600 if what == "loop" else 0)
    while True:
        try:
            r = feed_once()
        except Exception as e:
            r = repr(e)[:300]
        if r:
            print(time.strftime("%m-%d %H:%M:%S"), r, flush=True)
        if time.time() > end:
            return
        time.sleep(30)


def lane_here():
    """The caller's lane: SWARM_LANE, or its scratch directory's name (TMPDIR=~/claude-tmp/<lane>)."""
    m = re.search(r"/claude-tmp/([^/]+)", os.environ.get("TMPDIR", ""))
    return os.environ.get("SWARM_LANE") or (m[1] if m else "")


def lane_ended(argv):
    """A function that says whether the lane that asks has ended ten minutes ago: its process, by the PID file its launcher keeps, was there when
    it asked and is not now. The question then answers nobody: on 2026-12-24 six such ran for half an hour each on a machine at load 180."""
    at, since = Path.home() / ".svm-xbus/fable-lanes", [None]
    names = [argv[argv.index("--lane") + 1]] if "--lane" in argv[:-1] else []
    names += [lane_here(), *re.findall(r"/claude-tmp/([\w.-]+)/", " ".join(argv))]

    def alive(f):
        try:
            os.kill(int(f.read_text()), 0)
            return True
        except (OSError, ValueError):
            return False
    f = next((f for n in names if n and alive(f := at / f"{n}.pid")), None)

    def ended():
        since[0] = None if not f or alive(f) else since[0] or time.time()
        return bool(since[0]) and time.time() - since[0] > 600
    return ended


def later(argv):
    """Ask in the background; the answer goes to the lane on the bus."""
    lane = argv[argv.index("--lane") + 1] if "--lane" in argv else lane_here()
    if not lane:
        raise SystemExit("check: --later needs --lane <you>, to know whom to tell")
    d = BUS / "checks"
    d.mkdir(exist_ok=True)
    lg = d / f"{lane}-{time.strftime('%m%d-%H%M%S')}-{os.getpid()}.log"
    tell = ("import os,subprocess,sys; from pathlib import Path; lg,lane=sys.argv[1],sys.argv[2]; me=f'check-desk-{os.getpid()}'; "
            "env={**os.environ,'CLUSTERVISION_HOME':os.path.expanduser('~/.clustervision'),'CLUSTERVISION_CACHE':os.path.expanduser('~/Library/Caches/clustervision')}; "
            "subprocess.run(sys.argv[3:], stdout=open(lg,'w'), stderr=subprocess.STDOUT); "
            "t=[l for l in Path(lg).read_text(errors='replace').splitlines() if l.startswith('check:')][-1:]; "
            "msg=(' '.join(t) or 'check: no answer')[:500] + ' Log: ' + lg; "
            "subprocess.run(['cv','bus','join',me,'check.py --later notifier','--channel','dww','--pid',str(os.getpid())],env=env,capture_output=True); "
            "subprocess.run(['cv','bus','say',lane,msg,'--channel','dww','--as',me,'--pid',str(os.getpid())],env=env,capture_output=True); "
            "subprocess.run(['cv','bus','done','sent','--channel','dww','--as',me,'--pid',str(os.getpid())],env=env,capture_output=True)")
    subprocess.Popen([sys.executable, "-c", tell, str(lg), lane, sys.executable, __file__, *argv],
                     stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)
    print(f"check: asked; the answer comes to {lane} on the bus, the output is in {lg}")


def of_main(root, crate, target, filters):
    """A test of main itself: from the integrator's last batch when that ran it on this code, else run by the
    integrator, on the tip and a warm build."""
    def git(*a):
        return subprocess.run(["git", *a], cwd=root, capture_output=True, text=True).stdout
    for h in I.ROOTS:
        try:
            gates = json.loads((BUS / f"integrator/{h}/state.json").read_text())["gates"].values()
        except (OSError, ValueError, KeyError):
            continue
        for g in gates:
            f = g["line"].split("\t")
            # Every test these filters match, one of the gate's filters matches too.
            if len(f) == 8 and f[1] == crate and f[2] == target and f[3] == "-" and g["status"] == "green" and not g.get("older") and g["commit"] \
                    and (f[4] == "-" or all(any(x in y for x in f[4].split()) for y in filters)):
                moved = git("diff", "--name-only", g["commit"], "origin/main").split()
                if git("cat-file", "-t", g["commit"]).strip() == "commit" and not any(not re.search(r"\.(md|txt|tsv|py|sh)$", x) or x.startswith("scripts/artifacts") for x in moved):
                    print(f"check: green, observed: the integrator ran it on {h} at {g['commit'][:9]} (gate {f[0]}: {f[4]}); no code has changed on main since. Nothing was run. Log {h}:{g['log']}")
                    return 0
    me = f"check-desk-{os.getpid()}"
    asked = f"'{me} {crate} {target} {' '.join(filters)}' on "
    cv_env = {**os.environ, "CLUSTERVISION_HOME": str(Path.home() / ".clustervision"), "CLUSTERVISION_CACHE": str(Path.home() / "Library/Caches/clustervision")}
    subprocess.run(["cv", "bus", "join", me, "check.py main request", "--channel", "dww", "--pid", str(os.getpid())], env=cv_env, capture_output=True)
    ts = f"{int(time.time() * 1000)}-{os.getpid()}"           # two lanes asked in one millisecond, and one file had half of each
    d = I.ROOTS[I.THE_LIGHT] / "loop/requests"
    r = subprocess.run([*SSH[:-1], I.THE_LIGHT, f"cat > {d}/{ts}.new && mv {d}/{ts}.new {d}/{ts}.json"], text=True,
                       input=json.dumps((rq := {"lane": me, "crate": crate, "target": target, "filters": " ".join(filters)}) | {"known": I.known(rq)}))
    if r.returncode:
        subprocess.run(["cv", "bus", "done", "the integrator is unreachable", "--channel", "dww", "--as", me, "--pid", str(os.getpid())], env=cv_env, capture_output=True)
        raise SystemExit(f"check: the integrator on {I.THE_LIGHT} does not answer; --again runs it on hbox")
    print(f"check: a test of main itself: asked of the integrator, which runs it on {I.THE_LIGHT} at the tip with its next batch", flush=True)
    t0 = said = time.time()
    try:
        while time.time() - t0 < 1800:
            w = subprocess.run(["cv", "bus", "wait", "--for", "30s", "--direct", "--json", "--channel", "dww", "--as", me, "--pid", str(os.getpid())],
                               env=cv_env, capture_output=True, text=True)
            with contextlib.suppress(ValueError, KeyError):
                for m in json.loads(w.stdout or "{}").get("messages") or []:
                    body = str(m.get("body", ""))
                    if asked in body or m.get("from") == "integrator":
                        print("check: " + body)
                        return 0 if re.search(r": green (\(in part on .*?\) )?in \d+s", body) else 1
            if time.time() - said > 180:
                said = time.time()
                print(f"check: still with the integrator, {round((said - t0) / 60)} min", flush=True)
    finally:
        subprocess.run(["cv", "bus", "done", "closed", "--channel", "dww", "--as", me, "--pid", str(os.getpid())], env=cv_env, capture_output=True)
    raise SystemExit("check: no answer in 30 minutes; ~/.dww-xbus/integrator/verdict.txt says what it does. --again runs it on hbox")


def clashes(root, own):
    """Started beside a question about Lean files: does one of these, laid over main, declare a name that another module of its library has, or import
    a module that nobody has? Each file is green alone then, and what imports both does not build."""
    p = subprocess.Popen([sys.executable, str(root / "scripts/check_lean_names.py"), "origin/main", "--with", *own], cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL) if own else None

    def say():
        found = [l for l in p.communicate()[0].splitlines() if l.split(": imports ")[0] in own or set(l.partition(": declared in ")[2].split(", ")) & set(own)] if p else []
        for l in found:
            print(f"check: red with main: {l}: alone each file is green, and what imports the library does not build", flush=True)
        return int(bool(found))
    return say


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
           "lane": lane_here(), "force": False, "cmd": "", "jobs": 6, "mem": 12 if argv[0] in ("test", "run") else 8, "limit": 20 if argv[0] in ("test", "run") else 10,
           "asked": time.time(), "what": shlex.join(argv), "repo": repo}
    if repo and THERE:
        raise SystemExit(f"check: {repo} is checked on the 48-core boxes, not here (hbox is for what it alone can do): lb check --lane <you> <file.lean>..., or lb run --lane <you> -- '<command>' (~/swarm/bin/lb)")
    if repo:
        req |= {"kind": "lean", "mem": OTHERS[repo][1], "limit": 30}
        if req["do"] not in ("lean", "run"):
            raise SystemExit(f"check: {repo} has a Lean tree here: `lean <file>` or `run '<command>'`")
    lay_, rest, a = [], [], argv[1:]
    while a:
        x = a.pop(0)
        if x == "--again":
            req["force"] = True
        elif x == "--with":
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
        raise SystemExit(__doc__.split("\nThink first")[0])
    if req["do"] == "lean":
        req["kind"], req["files"] = "lean", [rel(x) for x in rest]
        named = {rel(p) for p, _ in lay_}
        lay_ += [(f, None) for f in req["files"] if f not in named]
    elif req["do"] == "run":
        req["cmd"] = " ".join(rest)
        form = None if repo else recognise(req["cmd"])
        if form:
            req |= form | {"cmd": ""}
            print(f"check: read as `{shlex.join([form['do'], *form['crate'][1::2], *form['target'], *form['args'], *form['filters'], *form['after']])}`: such a question can be answered from the cycle or shared", flush=True)
            if form["do"] == "test" and len(form["crate"]) == 2 and len(form["target"]) <= 2 and not (lay_ or req["patches"] or req["at"] or form["args"] or form["after"] or req["force"]):
                return of_main(root, form["crate"][1], ":".join(x.removeprefix("--") for x in form["target"]), form["filters"])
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
            if not (lay_ or req["patches"] or req["at"] or req["args"] or after or req["force"]) and req["crate"][0] == "-p":
                return of_main(root, c, t, req["filters"])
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
    say = clashes(root, [rel(p) for p, disk in lay_ if req["do"] == "lean" and not repo and not disk and p.endswith(".lean") and (root / rel(p)).is_file()])
    lost = send(req, buf.getvalue())
    if isinstance(lost, int):
        return lost or say()
    if os.environ.get("DWW_PINNED_CHANGE") == "1":
        raise SystemExit("check: builder lacks generated inputs: " + ", ".join(sorted(lost)[:5]))
    found = [f for f in lost if (root / f).is_file()]
    if len(found) < len(lost):
        print(f"check: neither main's tree nor this checkout has {', '.join(sorted(set(lost) - set(found))[:5])}: scripts/emit-all writes it")
        return 1
    print(f"check: {len(found)} artifacts main has not emitted yet are sent from this checkout; again with them", flush=True)
    more = io.BytesIO(buf.getvalue())
    with tarfile.open(fileobj=more, mode="a") as t:
        for f in found:
            t.add(root / f, arcname=f)
    return send(req | {"found": found, "asked": time.time()}, more.getvalue()) or say()


# What a red says when the machine lacks something, not the code: a toolchain, a program, a library, a file outside the tree.
BARE = re.compile(rb"is not installed|command not found|no such command|No such file or directory \(os error 2\)|linker `[^`]*` not found|unable to find library|cannot find -l")


def last_line(argv):
    """The exit code of a question. However it ended, one fixed line closes what it says, for whoever waits on a log:
    `check: END green|red|no-verdict exit <code>`."""
    try:
        rc = ask(argv)
    except SystemExit as e:
        rc = e.code or 0
    except KeyboardInterrupt:
        rc = 130
    if not isinstance(rc, int):                               # words, or files that the tree still lacks: nothing was judged
        print(rc, file=sys.stderr, flush=True)
        rc, how = 1, "no-verdict"
    else:
        how = "green" if rc == 0 else "red" if 0 < rc < 124 and rc != 3 else "no-verdict"      # 101 is cargo's; 3: another question took its place; from 124: time, a signal, the connection
    with contextlib.suppress(BrokenPipeError):
        print(f"check: END {how} exit {rc}", flush=True)
    return rc


def send(req, data):
    """One check: its exit code, or the artifacts the tree lacks. stdin stays open: the check ends when this command does."""
    host = req.get("host") or choose(req)
    if host != "hbox":
        there = THERE[host]
        req |= {"limit": min(req["limit"], there.get("limit", 30)), "mem": min(req["mem"], there.get("mem", 14)), "jobs": max(req["jobs"], there.get("jobs", 0))}
        print(f"check: asked on {host}, where the line is shorter", flush=True)
    req |= {"host": host, "marks": True}
    p = subprocess.Popen([*HOSTS[host][:-1], f"{HOSTS[host][-1]} _serve {req['repo']}"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    lost, bare, waits, moved, gone, ended = None, False, threading.Event(), [], threading.Event(), lane_ended(sys.argv[1:])

    def nobody_reads():
        while p.poll() is None:
            if ended():
                gone.set()
                p.terminate()
            time.sleep(30)
    threading.Thread(target=nobody_reads, daemon=True).start()

    def look_elsewhere():
        """While it waits: when another machine would take it at once, it goes there; its place here lapses by itself."""
        while waits.wait() or True:
            time.sleep(random.uniform(35, 65))
            if p.poll() is not None:
                return
            if waits.is_set() and (to := choose(req | {"moving": True, "from": host})) != "hbox" and waits.is_set():
                moved.append(to)
                p.terminate()
                return
    if not req.get("stays") and any(can_move(req, h) for h in THERE if h != host):
        threading.Thread(target=look_elsewhere, daemon=True).start()
    try:
        try:
            p.stdin.write(json.dumps(req | {"tar": len(data)}).encode() + b"\n" + data)
            p.stdin.flush()
        except BrokenPipeError:                                 # the connection dropped before the question was over there: ssh ends with 255, and it is asked again below
            with contextlib.suppress(BrokenPipeError):
                p.stdin.close()
        for l in iter(p.stdout.readline, b""):
            if l.startswith(b"\x1elost "):
                lost = json.loads(l[6:])
            elif l == b"\x1ewaits\n":
                waits.set()
            elif l == b"\x1ebegins\n":
                waits.clear()
            else:
                bare = bare or b"couldn't read `" not in l and bool(BARE.search(l))      # a file of the tree that no emission has written is on no machine
                sys.stdout.buffer.write(l)
                sys.stdout.buffer.flush()
        p.wait()
        if gone.is_set():
            print("check: the lane that asked has ended: this is taken back", flush=True)
            return 1
        if moved:
            print(f"check: {moved[0]} is free, so this goes there", flush=True)
            return send(req | {"host": moved[0]}, data)
        if p.returncode == 255 and req.get("tries", 0) < 20:    # the connection, not the check
            print("check: the connection dropped; asking again, which takes up the same place or its answer", flush=True)
            time.sleep(20)
            return send(req | {"tries": req.get("tries", 0) + 1, "host": "hbox" if req.get("stays") else None}, data)      # the machine may be gone: chosen again
        if host != "hbox" and p.returncode and bare and not lost and tell("hbox", "_head", stdout=subprocess.DEVNULL):
            print("check: that may be that machine's, which may lack a program or a file that hbox has; hbox is away, so ask again when it answers", flush=True)
        elif host != "hbox" and p.returncode and bare and not lost:
            print("check: that may be that machine's, which may lack a program or a file that hbox has: asked there, and its answer is the one that counts", flush=True)
            return send(req | {"host": "hbox", "stays": True}, data)      # and is not taken away from there again
        return lost or p.returncode
    except (KeyboardInterrupt, BrokenPipeError):
        p.stdin.close()
        return p.wait() or 130


def stop(repo=""):
    w = BASE / repo
    r = subprocess.run([*SSH, f"p=$(cat {w}/follow.pid 2>/dev/null) && ps -o args= -p $p | grep -q 'check.py _follow' && kill $p && while kill -0 $p 2>/dev/null; do sleep 0.3; done && echo stopped $p; true"], capture_output=True, text=True)
    print(r.stdout + r.stderr, end="")


def claimed():
    """GB that the integrator's next heavy proof waits for, beyond the 12 that every start here leaves (integrator.py, claim()). It asks only when
    none has begun for 20 minutes, and for 15 at most."""
    if SECOND:
        return 0
    try:
        w = json.loads((I.ROOT / "loop/wants.json").read_text())
        return max(0, w["gb"] - 12) if time.time() < w["until"] else 0
    except (OSError, ValueError, KeyError):
        return 0


def rules():
    """Put this file at the desk without touching the follower. Waiting tickets take it up at once, so it is tried first:
    names, and from a copy beside the live one, a ticket that waits, is resumed and is answered."""
    here = Path(__file__).resolve().parent
    subprocess.run(["uvx", "ruff", "check", "--quiet", "--select", "F821,F811,E9", str(here / "check.py")], check=True)
    subprocess.run(["rsync", "-c", str(here / "check.py"), str(here / "integrator.py"), str(here / "registries.py"), f"hbox:{BASE}/code.next/"], check=True)
    if I.THE_BOX:
        # Use the same host and already-installed identity as the artifact
        # relay. No private keys are transferred to any other desk.
        peer = I.THE_BOX
        cfg = {"store": f"{peer['from']}:{I.ROOTS['hbox']}/emit-cache",
               "rsh": shlex.join(["ssh", "-i", peer["key"], "-o", "BatchMode=yes", "-o", "ConnectTimeout=5"])}
        subprocess.run([*SSH, f"cat > {BASE}/emit-remote.new && mv {BASE}/emit-remote.new {BASE}/emit-remote.json"],
                       input=json.dumps(cfg), text=True, check=True)
    subprocess.run([*SSH, f"python3 -I {BASE}/code.next/check.py _trial && cp -p {BASE}/code.next/*.py {BASE}/ && mv {BASE}/registries.py {CODE}/registries.py && mv {BASE}/integrator.py {CODE}/integrator.py && mv {BASE}/check.py {CODE}/check.py && echo the desk has them"], check=True)


def trial():
    """Every path a waiting ticket takes, with this copy of the code: in line, resumed, replaced, then run."""
    global CODE
    CODE = Path(__file__).resolve().parent
    os.environ["CHECK_TRIAL"] = "1"
    serve_repo("")                                            # the trial's own views
    def ask_it(lane, files=(), **q):
        buf = io.BytesIO()
        with tarfile.open(fileobj=buf, mode="w") as t:
            for name, more in files:
                m = tarfile.TarInfo(name)
                data = subprocess.run(["git", "cat-file", "blob", f"main:{name}"], env=dict(os.environ, GIT_DIR=str(W / "repo.git")), capture_output=True, check=True).stdout + more
                m.size, m.mode = len(data), 0o644
                t.addfile(m, io.BytesIO(data))
        req = {"files": [], "dirs": [], "gone": [], "patches": [], "at": "", "kind": "rust", "args": [], "after": [], "filters": [], "crate": [], "target": [], "cmd": "",
               "found": [], "lane": lane, "force": False, "jobs": 6, "mem": 4, "limit": 3, "asked": time.time(), "what": "trial", "repo": "", "tar": len(buf.getvalue())} | q
        p = subprocess.Popen([sys.executable, "-I", str(CODE / "check.py"), "_serve"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        p.stdin.write(json.dumps(req).encode() + b"\n" + buf.getvalue())
        p.stdin.flush()
        threading.Timer(300, p.kill).start()                  # 50 s on a quiet machine; at a load of 150 it took over 100, and good code was refused
        return p
    d, once = "dsig-v2/crates/dsig-field/src/", f"\n// {time.time()}\n".encode()      # new files each time, or the last trial's answer comes
    test = {"do": "test", "crate": ["-p", "dsig-field"], "target": ["--lib"]}
    then = test_inputs()
    ps = [ask_it("trial-wait", do="run", cmd="echo trial-$((40+2))"),
          ask_it("trial-a", [(d + "duplex.rs", once)], filters=["duplex"], **test), ask_it("trial-b", [(d + "merkle.rs", once)], filters=["merkle"], **test),
          ask_it("trial-c", [(d + "dcbor.rs", once + b"pub fn no() -> u8 { \"x\" }\n")], filters=["dcbor"], **test),
          ask_it("trial-d", [(d + "duplex.rs", once)], filters=["no_test_has_this_name"], **test)]
    late = time.time() + 20                                   # each is held in line for 25 s, and resumed in between; at a load of 80 some were not there after four
    while sum(1 for _, q in running() if "born" in q) < len(ps) and time.time() < late:
        time.sleep(0.5)
    time.sleep(2)
    os.utime(CODE / "check.py")
    with cf.ThreadPoolExecutor(len(ps)) as ex:
        outs = [o.decode() for o in ex.map(lambda p: p.stdout.read(), ps)]
    rcs = [p.wait() for p in ps]
    for _ in range(5):                                        # a repeat has the answer it had, unless a snapshot came since the last asking began: then it is asked once more
        now = test_inputs()
        p = ask_it("trial-a", [(d + "duplex.rs", once)], filters=["duplex"], **test)
        out = p.stdout.read().decode()
        if "asked exactly this" in out or test_inputs() == then:
            break
        then = now
    outs.append(out)
    ok = rcs[0] == 0 and all(x in outs[0] for x in ("trial-42", "in line", "resumed")) and rcs[1] == rcs[2] == 0 and rcs[3] != 0 \
        and "error[E0308]" in outs[3] and sum("of your tests passed" in o for o in outs[1:3]) == 2 \
        and rcs[4] != 0 and "no-test-matched" in outs[4] and "asked exactly this" in outs[5] and ("of your tests passed" in outs[5] or "test result: ok. " in outs[5] and " 0 passed" not in outs[5]) and p.wait() == 0
    out = "\n----\n".join(o[-1800:] for o in outs)
    print("trial: " + ("good" if ok else "FAILED\n" + out))
    return 0 if ok else 1


def start():
    """On the second machine: what the trees need, then the follower as a unit of the user's own manager."""
    for d in ("bin", ".cargo", "gens", "extra", "answers", "logs/lean", *(["rust"] if POOL else []), "loop", "in"):
        (W / d).mkdir(parents=True, exist_ok=True)
    setup()
    if HERE:
        for k in ("rust", "lean"):
            if not (W / k).exists():
                subprocess.run(["sudo", "-n", "btrfs", "-q", "subvolume", "create", str(W / k)], check=True)
                subprocess.run(["sudo", "-n", "chown", f"{os.getuid()}:{os.getgid()}", str(W / k)], check=True)
            (W / k / "src").mkdir(exist_ok=True)
    u = "dwwcheck-follower"
    subprocess.run(["systemctl", "--user", "stop", u], capture_output=True)
    subprocess.run(["systemctl", "--user", "reset-failed", u], capture_output=True)
    subprocess.run(["systemd-run", "--user", "--quiet", "--collect", f"--unit={u}", *(["--slice=emberpool.slice"] if POOL else []), "python3", "-I", str(CODE / "check.py"), "_follow"], check=True)
    time.sleep(2)
    print(subprocess.run(["systemctl", "--user", "is-active", u], capture_output=True, text=True).stdout.strip())


def start_push(name):
    """(Re)start on hbox what feeds another machine of our own; it returns when main is there."""
    there = THERE[name]
    subprocess.run([*SSH, f"cat > {BASE}/feeds-{name}.json"], input=json.dumps(there["from_hbox"] | {"at": there["at"], "letter": there["here"].get("letter", "L")}).encode(), check=True)
    stop_push(name)
    subprocess.run([*SSH, f"cd {BASE} && {{ nohup setsid timeout 72h python3 -I {CODE}/check.py _push {name} > {BASE}/logs/push-{name}.log 2>&1 < /dev/null & echo $! > push-{name}.pid; }}"], check=True)
    for _ in range(120):
        if on(name, "_head", capture_output=True, text=True).stdout.strip() not in ("", "none") \
                and not subprocess.run([*HOSTS[name][:-1], f"test -s {there['at']}/loop/emitted.json"]).returncode:
            return
        time.sleep(5)
    sys.exit(f"check: nothing has come there: hbox:{BASE}/logs/push-{name}.log")


def stop_push(name):
    r = subprocess.run([*SSH, f"p=$(cat {BASE}/push-{name}.pid 2>/dev/null) && ps -o args= -p $p | grep -q 'check.py _push' && kill -- -$p && echo stopped $p; true"], capture_output=True, text=True)
    print(r.stdout + r.stderr, end="")


def deploy(repo=""):
    here, w = Path(__file__).resolve().parent, BASE / repo
    if repo and repo not in OTHERS:
        subprocess.run(["uvx", "ruff", "check", "--quiet", "--select", "F821,F811,E9", str(here / "check.py")], check=True)
        tar = subprocess.run(["tar", "-C", str(here), "-cf", "-", "registries.py", "integrator.py", "check.py"], capture_output=True, check=True, env=dict(os.environ, COPYFILE_DISABLE="1")).stdout
        if repo not in THERE:
            sys.exit(f"check: {SECOND_AT} would say where {repo} is")
        cmd, there = HOSTS[repo][:-1], THERE[repo]
        # On a machine of our own the new copy first takes a question through the line by itself, as on hbox: a copy that fell over there had
        # stopped every question of two desks (2026-12-27).
        new = "code.next" if ours(repo) else "code"
        subprocess.run([*cmd, f"{there['in']} mkdir -p {there['at']}/code {there['at']}/{new}"], check=True)
        subprocess.run([*cmd, f"{there['in']} tar -xmf - -C {there['at']}/{new}"], input=tar, check=True)
        if ours(repo):
            subprocess.run([*cmd, f"cat > {there['at']}/here.json; test -d {there['at']}/repo.git || git init -q --bare {there['at']}/repo.git"], input=json.dumps(there["here"]).encode(), check=True)
            subprocess.run([*cmd, f"cd {there['at']} && python3 -I code.next/check.py _trial && mv code.next/registries.py code.next/integrator.py code.next/check.py code/"], check=True)
            start_push(repo)
        else:
            print(feed_once() or "it has the newest")
        on(repo, "_start", check=True)
        return
    subprocess.run([*SSH, f"mkdir -p {CODE} {BASE}/code.next {BASE}/bin {BASE}/.cargo {w}/logs/lean {w}/cache {w}/extra {w}/gens"], check=True)
    rules()
    subprocess.run([*SSH, f"python3 -I {CODE}/check.py _setup {repo}"], check=True)
    stop(repo)
    r = subprocess.run([*SSH, f"cd {w} && {{ nohup setsid python3 -I {CODE}/check.py _follow {repo} > {w}/logs/follow.out 2>&1 < /dev/null & echo $! > follow.pid; }}; sleep 2; ps -o pid=,args= -p $(cat follow.pid); cat {w}/logs/follow.out"],
                       capture_output=True, text=True)
    print(r.stdout + r.stderr, end="")


def setup():
    """What the trees need beside themselves: a clone, a cargo that can unite features, its configuration."""
    if not (W / "repo.git").exists() and not SECOND:
        url = OTHERS[REPO][0] if REPO else subprocess.run(["git", "--git-dir", str(I.ROOT / "repo.git"), "remote", "get-url", "origin"], capture_output=True, text=True, check=True).stdout.strip()
        subprocess.run(["git", "clone", "-q", "--bare", "--single-branch", "--branch", "main", url, str(W / "repo.git")], check=True)
        subprocess.run(["git", "--git-dir", str(W / "repo.git"), "config", "remote.origin.fetch", "+refs/heads/main:refs/heads/main"], check=True)
    if REPO:
        return
    tc = POOL / "rustup/toolchains" if POOL else Path("/home/hbox/.rustup/toolchains")
    (W / "bin/cargo").write_text(f'#!/bin/sh\n# `cargo +toolchain` is rustup\'s; any other call is the cargo that has -Zfeature-unification.\n'
                                 f'case "$1" in +*) exec {POOL / "cargo/bin/cargo" if POOL else "/home/hbox/.cargo/bin/cargo"} "$@" ;; esac\nexec {tc}/{CARGO}/bin/cargo "$@"\n')
    (W / "bin/cargo").chmod(0o755)
    pin = re.search(r'channel = "([^"]+)"', I.git("show", "main:rust-toolchain.toml"))[1]
    rustc = tc / f"{pin}-x86_64-unknown-linux-gnu/bin/rustc"
    # Cargo reads this file above both trees. One crate is resolved with the whole workspace's features, so that
    # `-p <crate>` finds what the follower built. Let the workspace manifest set the same package
    # optimisation levels for this snapshot as for the batch and pool.
    (W / ".cargo/config.toml").write_text(f'[build]\nrustc = "{rustc}"\n[unstable]\nfeature-unification = true\n[resolver]\nfeature-unification = "workspace"\n'
                                          + (f'[env]\nGLSLANG = "{W}/tools/g14/glslang:{W}/tools/g16/glslang"\nGLSLC = "{W}/tools/bin/glslc"\n' if POOL else ""))


if __name__ == "__main__":
    cmd, more = sys.argv[1] if len(sys.argv) > 1 else "--help", sys.argv[2:]
    if cmd == "change":
        import change
        sys.exit(change.main(more))
    if cmd in ("show", "log", "critical"):
        at_ = next((h for h, t in THERE.items() if cmd == "show" and more and more[0].startswith(t.get("here", {}).get("letter", "L"))), None)
        rc = tell(at_, "_show", *more, stderr=subprocess.DEVNULL) if at_ else 1
        rc = rc and tell("hbox", f"_{cmd}", *more)       # hbox has a copy of the others' logs
        for h_ in filter(ours, THERE):
            if cmd == "log":
                print(f"== {h_}", flush=True)
                tell(h_, "_log", *more)
            if cmd == "critical" and more:
                tell(h_, "_critical", *more, stdout=subprocess.DEVNULL)
        sys.exit(rc)
    if "--later" in more:
        later([cmd, *(x for x in more if x != "--later")])
        sys.exit(0)
    if cmd == "status":
        def state(at):
            try:
                r = on(at[0], "_status", at[1], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, timeout=10)
            except subprocess.TimeoutExpired:
                return "unreachable (timed out)\n"
            return r.stdout + ("unreachable\n" if r.returncode == 255 else f"failed, exit {r.returncode}\n" if r.returncode else "")
        places_ = [("hbox", ""), *(("hbox", o) for o in OTHERS), *((h, "") for h in THERE)]
        with cf.ThreadPoolExecutor(len(places_)) as ex:       # all at once: one that is away holds up none
            for (h, r), said in zip(places_, ex.map(state, places_), strict=True):
                print(f"== {h} {r}\n{said}", end="", flush=True)
        sys.exit(0)
    f = {"_serve": serve, "_resume": resume, "_work": work, "_follow": follow, "_status": status, "_setup": setup, "_show": show, "_log": dispatch_log, "_critical": critical, "_trial": trial, "_pass": one_pass, "_quote": quote, "_feed": take_feed, "_head": head_of_feed, "_start": start, "_push": push, "feed": feed, "rules": rules, "deploy": deploy, "stop": stop}.get(cmd)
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
    sys.exit(last_line(sys.argv[1:]))
