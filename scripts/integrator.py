#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""The batch integrator: origin/main built once per batch, with every registered test run in that build.

  scripts/integrator.py deploy [host] [now]   install the loop on both machines (or one); it takes over when the slow
                                        gates that run have ended, or, with `now`, at once
  scripts/integrator.py stop [host]     stop them by their PID files, with what they run
  scripts/integrator.py mac             the Mac's side (runs on)
  scripts/integrator.py show            the verdict of both
  scripts/integrator.py run             the loop itself, on one of the machines

One loop, and parts of the work that a machine has by its name or by its file loop/role (ROLE): hbox's, which a server of ours may have but for the GPU
and /tank (`box`, `gpu`), and forge's, the light gates, which a server may have too (`light`):

* hbox, thread lean: in a Lean tree of the loop's own, for the newest commit, builds the emitters and runs
  the jobs of scripts/artifacts.d whose emitter, arguments or inputs changed, and stores the artifacts
  with their commit. Nothing else runs in that thread, so a commit's emission starts when the last one ends, and no
  heavy gate starts beside it without room for both. When main has not moved: the check of the GPU paths, at most every six hours. The Lean
  projects and the check of the whole workspace are built by the follower of scripts/check.py; the verdict reads them there.
* forge, or the server with its part, thread batch: checks out the commit the artifacts are of (aim), builds the SBF programs whose sources
  changed and every test the light gates name, in one cargo call for each feature set, and runs each
  executable once for all the gates that name its tests, when it or its data changed. The tests see a
  snapshot of the tree and of the executables (View), so while they run the loop builds what lanes ask for. A target that does
  not compile costs its own gates only; for a library, the files its errors name (then its crate's
  directory) come from the last commit in which it compiled, and the verdict names each substitution.
  After a batch, one of these when it is an hour old: the checks of the standalone workspaces, the wasm crates
  and the odd feature sets.
* hbox, thread batch: the same for the gates of class heavy, those that need the GPU or data of hbox's
  /tank (a program of the loop's Lean tree goes to forge with the artifacts) and those that need more memory
  than forge has. Either machine builds one of its feature sets after a batch.
* hbox, threads away: slow gates of panzk-zkvm, the dsig crates and the network's node on a third machine (AWAY), which builds nothing: it gets the
  executables and the batch's tree, and a mount shows them there at the paths they were compiled with. Which machine, and how much of it, is in
  loop/away.json on hbox when that file is there.
* both, slow workers: gates of over 90 seconds and the heavy ones, as memory allows, from hard links to their
  executables, Solana programs and batch's tree (keep_tree), beside the batches.
* the Mac: carries requests from the bus (`test <crate> [target] <filters...>`, one run in the next batch)
  and hbox's artifacts to forge, and writes one verdict of both, by cause, to ~/.dww-xbus/integrator.
"""
import concurrent.futures as cf
import contextlib
import fcntl
import hashlib
import itertools
import json
import os
import re
import shlex
import shutil
import signal
import socket
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
import traceback
from collections import Counter
from pathlib import Path

ROOTS = {"hbox": Path("/home/hbox/lanes/dww-integ"), "dregg-forge": Path("/srv/lanes/dww-integ")}
FORGE = socket.gethostname() == "dregg-forge"
HERE = Path(__file__).resolve().parent               # a loop's file lies in its own root; scripts/check.py, which reads this one too, names its root itself
# Both the Mac and the build hosts invoke the script with python3 -I.
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import registries

ROOT = HERE.parent if HERE.name == "loop" else ROOTS["dregg-forge" if FORGE else "hbox"]
LOOP = ROOT / "loop"
# hbox's part may be divided between a server of ours, laid out at the same paths, and hbox, which then keeps what it alone can do: the gates of its GPU
# and of data on its /tank. The file loop/role of each says which: `box <name>` or `gpu`; without one hbox does all. The Mac knows the server by BOX_AT:
# {"ssh": its login, "from": its login as hbox and forge reach it, "key": the file on them that opens it}. Without that file there is none.
ROLE, _, NAME = ((LOOP / "role").read_text().strip() if (LOOP / "role").exists() else "").partition(" ")
# Forge's part, the light gates, may be a server's too: `light <name>`, at forge's paths, as root. It does what forge does without the limits that forge has
# for its size and its public services. LIGHT_AT says where it is, as BOX_AT does: {"ssh", "from": the emitting server's login as this one reaches it, "key"}.
BOX, GPU, LIGHT_BOX = ROLE == "box", ROLE == "gpu", ROLE == "light"
LIGHT_PART = FORGE or LIGHT_BOX
BOX_AT = Path.home() / "swarm/integrator-box.json"
THE_BOX = json.loads(BOX_AT.read_text()) if sys.platform == "darwin" and BOX_AT.exists() else None
LIGHT_AT = Path.home() / "swarm/integrator-light.json"
A_LIGHT = json.loads(LIGHT_AT.read_text()) if sys.platform == "darwin" and LIGHT_AT.exists() else None
THE_LIGHT = A_LIGHT["ssh"] if A_LIGHT else "dregg-forge"      # who has the light gates, takes the requests and builds the Solana programs
if THE_BOX:
    ROOTS[THE_BOX["ssh"]] = ROOTS["hbox"]
if A_LIGHT:
    ROOTS[THE_LIGHT] = ROOTS.pop("dregg-forge")
GIT = ROOT / "repo.git"
GATE = ROOT / "batch"                                # src, target: the batches' own
LEAN = Path("/tank/lanes/dww-integ-loop")            # src, logs, cache: the loop's own Lean tree, on hbox
ARTS = ROOT / "artifacts"                            # the last emitted artifacts, as a tree
SBF = ROOT / "sbf"
HEAVY_BINS = ROOT / "heavy-bins"
TREES = ROOT / "trees"                               # a batch's tree for each batch that a queued gate is of
FLOOR_GB = 10 if FORGE else 30                       # no step starts with less free on /
BUILD_FLOOR_GB = 10 if FORGE else 40                 # nor a build of tests: hbox's last gigabytes are for the emission and other lanes
LIGHT_JOBS, LIGHT_S, MERGED_S = 5 if FORGE else 11 if LIGHT_BOX else 4, 300, 240 if LIGHT_PART else 1500      # one gate's limit; of one executable for all its gates
LIGHT_CAP_GB, GPU_CAP_GB = 16, 48
MEM_SUM = 5 if FORGE else LIGHT_CAP_GB if LIGHT_BOX else 100 if BOX else GPU_CAP_GB                         # GB: the most one light run may have; on forge a gate that needs more goes to hbox (`elsewhere`)
ASKED_GB = 10                                        # and a lane's request, which nothing else can run
PART = 20                                            # gates of one executable in one run
# GB: what the light runs beside each other needed last time, together. Not on forge: there each start asks the machine itself (step_once), and a run
# that held its share while it waited for room kept every smaller one out, with 14 GB free.
MEM_CHARGE = 1000 if FORGE else 72 if LIGHT_BOX else MEM_SUM
SLICE = "dwwinteg.slice"
FORGE_SLOW_GB = 5                                    # the most a slow gate may have there, for it runs beside the batches: one with 6 GB kept a build waiting for ten minutes
FORGE_LEAVE_GB = 8                                   # what stays free on forge, a shared machine with public services, whatever runs here
FORGE_HAS_GB = 13                                    # what it has when nothing of this loop runs, a little less. A run that waited for 14 could not begin,
                                                     # and until 2026-12-24 every one that had passed 3 GB did: it stood in line until its batch was over
LAG_S = 9000                 # an emission takes 50 minutes when all of it is made anew. At 2,700 s its artifacts were given up on just before they came: 534 gates red for files that nobody had made yet (2026-12-28)
BATCH_S = 480                                        # a batch that has tested for so long, and as long as it was built, gives way to the newest commit
BUILD_MEM, BUILD_JOBS = ("11G", 6) if FORGE else ("64G", 24) if LIGHT_BOX else ("64G", 20) if BOX else ("48G", 14)
SLOW_S = 90                                          # a light gate that took longer leaves the batches
HEAVY_GUESS, HEAVY_S = 9000, 90 * 60                 # MiB of a heavy gate that has not run
WIDE_S = 1200 if BOX else 3600                                    # hbox starts a batch this often while heavy gates wait
ALONE_S = 5400                                       # forge builds the standalone workspaces at most this often: minutes, while requests wait
FEATURES_S = 4 * 3600                                # gates of a feature set are built this often
# No machine-wide sccache server. CACHE_BUILD starts one inside the scope on opted-in hosts.
# Only the crates of QUICK on the light builder compile incrementally (build() says so for each), where an edit in a large crate then rebuilds
# the parts it touches. On hbox the two targets held 47 GB of such state on a disk with 41 left. Without rustc's crate-local thin LTO, whose
# promoted symbols incremental objects failed to link against on 2026-12-17 ("undefined hidden symbol anon.*.llvm").
BUILD_ENV = {**({} if LIGHT_PART else {"CARGO_INCREMENTAL": "0"}), "RUSTC_WRAPPER": "", "CARGO_TERM_COLOR": "never",
             "CARGO_PROFILE_DEV_DEBUG": "0", "CARGO_PROFILE_TEST_DEBUG": "0",
             "CARGO_PROFILE_DEV_LTO": "off", "CARGO_PROFILE_TEST_LTO": "off"}

SBF_IMAGES = [  # variable, manifest directory, file cargo writes, file in sbf/current, extra arguments
    ("DREGG_PROGRAM_SO", "dreggference/crates/dreggference-program", "dreggference_program.so", None, ""),
    ("DSIG_SOLANA_SBF_SO", "dsig-v2/crates/dsig-solana-sbf", "dsig_solana_sbf.so", None, "--arch v3 -- --locked"),
    ("SOLANA_SQUARED_SBF_SO", "dsig-v2/crates/solana-squared-sbf", "solana_squared_sbf.so", None, "--arch v3 -- --locked"),
    # The vault in Rust that checks last proofs itself. SOLANA_SQUARED_LAST_PROOF_SO is another program: the verifier beside the vault that Lean
    # writes (solana-squared-node's vault_program), and a network that found this one under that name would put a vault at its verifier's address.
    ("SOLANA_SQUARED_SBF_LAST_PROOF_SO", "dsig-v2/crates/solana-squared-sbf", "solana_squared_sbf.so",
     "solana_squared_sbf_last_proof.so", "--arch v3 --features last-proof -- --locked"),
    ("SOLANA_SQUARED_CALLER_SO", "dsig-v2/crates/solana-squared-caller-sbf", "solana_squared_caller_sbf.so", None, "--arch v3 -- --locked"),
    ("DREGG_COL_DISPUTE_SO", "dreggference/crates/dreggference-col-dispute", "dreggference_col_dispute.so", None, ""),
    ("WETH_RS_SO", "dreggference/crates/weth-transfer-rs", "weth_transfer_rs.so", None, "--arch v3 -- --locked"),
    ("VOICE_RS_SO", "dreggference/crates/voice-cell-rs", "voice_cell_rs.so", None, "--arch v3 -- --locked"),
]

# Compile checks of feature sets no gate and no whole-workspace check turns on (scripts/fast_gate.sh).
FEATURE_CHECKS = [
    ("cargo:panzk-zkvm without features", "cargo check --locked -p panzk-zkvm --no-default-features"),
    ("cargo:panzk-zkvm with cap-fold alone", "cargo check --locked -p panzk-zkvm --no-default-features --features cap-fold"),
    ("cargo:dark-pouw without its shaders", "cargo check --locked -p dark-pouw --no-default-features --lib"),
    ("cargo:dreggference-wire with its vector features", "cargo check --locked -p dreggference-wire --all-targets --features row-lab,evm-fixtures"),
]

# ---------------------------------------------------------------------------------------------
# State: one JSON file, one lock
# ---------------------------------------------------------------------------------------------
LOCK = threading.RLock()
S = {"gates": {}, "arts": {}, "artlog": [], "artseq": 0, "sbf": {}, "good": {}, "lean": {}, "emit": {},
     "emitted": None, "batches": [], "cargo_at": {}, "head": None,
     "seen": [], "locks": {}, "wide": {}, "stepped": {}, "built": {}, "elsewhere": [], "need": {}, "copied": None, "broken": {}, "fits": {}, "alone": None, "runs": {}, "census": None, "findings": None, "unbuilt": [], "large": {}, "home": [], "sent": [], "sums": {}, "then": []}
KIDS = set()                 # process groups of running steps
NOW = {}                     # thread -> what it is doing


@contextlib.contextmanager
def stored(read=False):
    """Held while the stored artifacts are written or, by any number at once, read: by this process, the check desk or the Mac's relay."""
    with open(ROOT / "store.lock", "w") as f:
        fcntl.flock(f, fcntl.LOCK_SH if read else fcntl.LOCK_EX)
        yield


SAVED = [0.0]


def save(every=0):
    """Write the state, unless that was done less than `every` seconds ago."""
    with LOCK:
        if time.time() - SAVED[0] < every:
            return
        SAVED[0] = time.time()
        t = LOOP / "state.json.new"
        t.write_text(json.dumps(S))
        t.replace(LOOP / "state.json")


def log(msg):
    with LOCK, open(LOOP / "runner.log", "a") as f:
        f.write(time.strftime("%m-%d %H:%M:%S ") + msg + "\n")


def doing(who, what):
    NOW[who] = (time.strftime("%H:%M:%S"), what)
    write_verdict()


def sha(data):
    return hashlib.sha256(data if isinstance(data, bytes) else data.encode()).hexdigest()[:20]


def file_sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        while b := f.read(1 << 20):
            h.update(b)
    return h.hexdigest()[:20]


# ---------------------------------------------------------------------------------------------
# Git: one bare clone, an index per tree
# ---------------------------------------------------------------------------------------------
def git(*a, tree=None, inp=None, ok=False):
    env = dict(os.environ, GIT_DIR=str(GIT))
    if tree:
        env |= {"GIT_WORK_TREE": str(tree), "GIT_INDEX_FILE": str(GIT / f"index.{sha(str(tree))}")}
    # A View's links change the ctime of every file, which would have Git read all of them again.
    r = subprocess.run(["git", "-c", "core.trustctime=false", *a], env=env, cwd=tree or GIT, input=inp, capture_output=True, text=True, timeout=1800)
    if r.returncode and not ok:
        raise RuntimeError(f"git {' '.join(a)[:200]}: {r.stderr[-500:]}")
    return r.stdout


FETCH = threading.Lock()


def fetch():
    """The newest commit of origin/main."""
    with FETCH:
        git("fetch", "-q", "--depth=1", "origin", "main")
        c = git("rev-parse", "FETCH_HEAD").strip()
        git("update-ref", f"refs/seen/{c}", c)       # keeps its trees
    with LOCK:
        S["head"] = c
        if c not in S["seen"]:
            S["seen"] = S["seen"][-2000:] + [c]
    return c


def history():
    """A second clone with all of main's history, for the checks of what the documentation cites: the first has no commit that no batch was of."""
    h = ROOT / "history.git"
    if not h.exists():
        new = ROOT / "history.new"
        shutil.rmtree(new, ignore_errors=True)
        subprocess.run(["git", "clone", "-q", "--bare", "--single-branch", "--branch", "main", git("remote", "get-url", "origin").strip(), str(new)], check=True, capture_output=True, timeout=1200)
        new.rename(h)
    subprocess.run(["git", "--git-dir", str(h), "fetch", "-q", "origin", "main:main"], check=True, capture_output=True, timeout=600)
    return h


DIFFS = {}


def changed(a, b):
    """Paths that differ between two commits; None when a is unknown (everything may have changed)."""
    if a == b:
        return []
    if not a or subprocess.run(["git", "cat-file", "-e", f"{a}^{{commit}}"], env=dict(os.environ, GIT_DIR=str(GIT)),
                               capture_output=True).returncode:
        return None
    if (a, b) not in DIFFS:
        if len(DIFFS) > 500:
            DIFFS.clear()
        DIFFS[a, b] = git("diff", "--name-only", "--no-renames", a, b).splitlines()
    return DIFFS[a, b]


def oid(commit, path):
    return git("rev-parse", "-q", "--verify", f"{commit}:{path.rstrip('/')}", ok=True).strip()


def ensure(commit):
    """The commit is here, also when the other machine chose it."""
    if subprocess.run(["git", "cat-file", "-e", f"{commit}^{{commit}}"], env=dict(os.environ, GIT_DIR=str(GIT)), capture_output=True).returncode:
        with FETCH:
            git("fetch", "-q", "--depth=1", "origin", commit)
            git("update-ref", f"refs/seen/{commit}", commit)


def checkout(tree, commit):
    """Make every tracked file of `tree` that of `commit` and remove untracked files Git does not
    ignore. A file whose bytes are already right keeps its timestamp."""
    ensure(commit)
    git("read-tree", "--reset", commit, tree=tree)
    git("update-index", "-q", "--really-refresh", tree=tree, ok=True)
    bad = git("diff-files", "--name-only", "-z", tree=tree)
    if bad:
        git("checkout-index", "-f", "-q", "-z", "--stdin", tree=tree, inp=bad)
    clean = ("clean", "-ffdq", "-e", "target", "-e", ".lake")
    # These trees share a bare mirror. They have no .git/info/exclude, and the
    # relay does not recopy an unchanged generation. Ignore this commit's outputs
    # for this clean alone. Other desk repositories and older trees have no pieces.
    if (tree / "scripts/artifacts.d").is_dir():
        table = registries.at(GIT, commit, registries.ARTIFACTS)
        parse_jobs(table, historical=commit != S.get("head"))
        with tempfile.NamedTemporaryFile(mode="w", dir=GIT) as excludes:
            excludes.writelines("/" + o + "\n" for o in registries.outputs(table))
            excludes.flush()
            git("-c", "core.excludesFile=" + excludes.name, *clean, tree=tree)
    else:
        git(*clean, tree=tree)


# ---------------------------------------------------------------------------------------------
# Steps
# ---------------------------------------------------------------------------------------------
def copy_new(lst, base, to, since):
    """Bring the files that `lst` names (files, and directories with a slash) from `base` to `to`: those written there after `since`, and those that
    `to` lacks or has in another size. Returns the paths that were written. To read all 59,000 on both sides, as before, took a quarter of an hour
    on hbox's busy disk, with the store locked."""
    todo = []
    for o in filter(None, lst.read_text().split("\n")):
        at = base / o
        for f in at.rglob("*") if at.is_dir() else [at]:
            if not f.is_file():                      # a directory, or what a job that failed did not write
                continue
            st, there = f.stat(), to / f.relative_to(base)
            if not since or st.st_mtime > since - 60 or not there.exists() or there.stat().st_size != st.st_size:
                todo.append(str(f.relative_to(base)) + "\n")
    r = subprocess.run(["rsync", "-lci", "--no-times", "--files-from=-", f"{base}/", f"{to}/"], input="".join(todo), capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError(f"the artifacts were not copied to {to}: {r.stderr[-300:]}")
    return [l.split(" ", 1)[1] for l in r.stdout.splitlines() if l.startswith(">f")]


def free_gb():
    v = os.statvfs("/")
    return v.f_bavail * v.f_frsize >> 30


UNITS = itertools.count(1)


def available_gb():
    return int(re.search(r"MemAvailable: +(\d+)", Path("/proc/meminfo").read_text())[1]) >> 20


STARTING, STARTED = threading.Lock(), []     # (when, GB, scope) of the steps that run on forge
AHEAD = {}                   # scope -> (since when, whether a build or a request) it waits for memory on forge. The first of them keeps others from beginning
TOP_S = 240                  # a build or a request claims without a break for so long: runs of the batch took what came free, and a lane's question stood for 13 minutes
CLAIMS = 45, 120             # for the first 45 of every 120 seconds: a claim of 6 GB can be half a gigabyte short for minutes, with one small test running
SMALL_GB = 1                 # and nothing that takes no more than this waits for them: on 2026-12-24 a dozen requests in a row held a batch to ten gates in six minutes
GAVE_WAY = set()             # scopes the guard ended, not a limit of their own
LIGHT = set()                # scopes of the batch's own runs that have begun on forge: LIGHT_JOBS at most. One that waits for memory holds no place:
                             # on 2026-12-24 five that wanted 6 GB each stood in all five, with three hundred small gates behind them
PRESSING = threading.local()  # .on in a thread whose run has a gate that is not green: it claims its memory as a request does. Else the small ones always
                             # find room before it, and what is red is not judged again for hours


class TimeUp(Exception):
    """The batch's time ran out while a run of it waited for memory."""


def ahead(since=None):
    """The first of what waits claims what comes free: before a gate that is green, or before one that is not and waits `since` then. First are builds
    and requests, then what is not green, the longest waiting before the others. STARTING is held."""
    if not AHEAD:
        return False
    at, top = min(AHEAD.values(), key=lambda x: (not x[1], x[0]))
    waited = time.time() - at
    return (top or since is None or at < since) and (top and waited < TOP_S or waited % CLAIMS[1] < CLAIMS[0])


def guard():
    """forge's other tenants grow after a step of this loop has begun. Where less than 4 GB are available twice in six seconds, the youngest
    step ends and waits for its turn again (step). Not a moving MemoryHigh: without swap a group over it frees nothing, it only stands
    still with all it holds (half of five minutes on 2026-12-24)."""
    cg, short = Path("/sys/fs/cgroup") / SLICE, 0
    while True:
        time.sleep(3)
        try:
            avail = int(re.search(r"MemAvailable: +(\d+)", Path("/proc/meminfo").read_text())[1]) >> 10       # MiB
            short = short + 1 if avail < 4 << 10 else 0
            scopes = sorted(cg.glob("dwwinteg-*.scope"), key=lambda x: int(x.stem.rsplit("-", 1)[1]))
            if short >= 2 and scopes:
                GAVE_WAY.add(scopes[-1].name)
                mine = int((cg / "memory.current").read_text()) >> 20
                (scopes[-1] / "cgroup.kill").write_text("1")
                log(f"guard: {avail} MB available on the machine, {mine} in use by this loop: {scopes[-1].name} ends and waits")
                short = 0
        except (OSError, TypeError):                 # no slice, or a scope that ended meanwhile
            pass


def step(who, name, cmd, logf, mem, limit, cwd, env=None, slot=None, jobs=8, weight=None, takes=None):
    """step_once, again for as long as the guard ended it for other tenants of forge: a build each time with half the jobs, down to
    two, and once 3 GB more are available than it began with, so that a large crate is not begun and lost over and over."""
    more = 0
    while True:
        unit = f"dwwinteg-{os.getpid()}-{next(UNITS)}.scope"
        res = step_once(who, name, cmd, logf, mem, limit, cwd, env, slot, jobs, weight, unit, more, takes)
        if unit not in GAVE_WAY:
            return res
        GAVE_WAY.discard(unit)
        jobs, more = max(2, jobs // 2), 3 if name == "build" else 0


def step_once(who, name, cmd, logf, mem, limit, cwd, env, slot, jobs, weight, unit, more, takes):
    """Run a bash command under swarm-build (in a reserved build slot when one is named, at
    another CPU weight than a lane's 50 when one is given). Returns (rc, seconds, peak MiB, killed at its cap)."""
    floor = BUILD_FLOOR_GB if name == "build" else FLOOR_GB
    was = NOW.get(who)
    while free_gb() < floor:
        doing(who, f"waiting: {free_gb()} GB free on /, floor {floor}")
        time.sleep(60)
    while not FORGE and name == "build" and available_gb() < BUILD_ROOM_GB:
        BUSY.discard("the build")                    # until it begins, the slow gates do not wait for it
        doing(who, f"waiting for memory to build ({available_gb()} GB available, {BUILD_ROOM_GB} wanted)")
        time.sleep(20)
    if not FORGE and name == "build" and HOLDS[0]:
        BUSY.add("the build")
    # forge has 30 GB, of which a RAM disk and three build slots of other lanes may take all: on 2026-12-24 at 00:10 it stood still, and the
    # services on it, with this loop's 20. Nothing starts there without FORGE_LEAVE_GB beside what it is likely to take. A gate's cap is a
    # third over what it needed last; a request says what it `takes`; of a build that is not known, and 3 are asked for. What the steps begun in the last half
    # minute will take is not taken yet, so it counts as gone: a batch's tests and the requests after a build all start in one second.
    if FORGE:
        cap = int(mem.rstrip("G"))
        own = min(6, takes or -(-cap * 3 // 4)) if name == "gate" else min(3, cap)
        while True:
            with STARTING:
                STARTED[:] = [x for x in STARTED if time.time() - x[0] < 30]
                avail, want = available_gb() - sum(gb for _, gb, _ in STARTED), min(FORGE_HAS_GB, FORGE_LEAVE_GB + own + more)
                top = who in ("batch", "requests")
                asked = top or getattr(PRESSING, "on", False)
                if avail >= want and (top or own <= SMALL_GB or not ahead(AHEAD.get(unit, (time.time(),))[0] if asked else None)) and (who != "tests" or len(LIGHT) < LIGHT_JOBS):
                    STARTED.append((time.time(), own, unit))
                    if who == "tests":
                        LIGHT.add(unit)
                    AHEAD.pop(unit, None)
                    break
                if asked:
                    AHEAD.setdefault(unit, (time.time(), top))
            if who == "tests":                       # its line in the verdict says how many gates are to go
                if not getattr(PRESSING, "required", False) and TESTS[0].over():
                    AHEAD.pop(unit, None)
                    raise TimeUp
            else:
                doing(who, f"waiting: {avail} GB of memory to give on the machine, {want} wanted")
            time.sleep(2 if asked else 10)
    if was and who != "tests" and NOW.get(who) != was and not was[1].startswith("waiting"):      # it waited, and now runs: say again what it does
        doing(who, was[1])
    logf.parent.mkdir(parents=True, exist_ok=True)
    inner = ('echo 0 > /proc/self/oom_score_adj; cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup); '
             + (f'systemctl {"" if LIGHT_PART else "--user "}set-property --runtime "${{cg##*/}}" CPUWeight={weight}; ' if weight else "") + 'bash -c "$1"; rc=$?; '
             'cat "$cg/memory.peak" > "$2.peak" 2>/dev/null; grep "^oom_kill " "$cg/memory.events" > "$2.oom" 2>/dev/null; '
             # What the command left running (a test's servers, when it was stopped) is in this step's own scope and nowhere
             # else. Any other group, as a login session's, is left alone.
             'case "${cg##*/}" in run-*.scope|dwwinteg-*.scope) for p in $(cat "$cg/cgroup.procs"); do '
             '[ "$p" = $$ ] || kill -9 "$p" 2>/dev/null; done ;; esac; exit $rc')
    argv = ["swarm-build", "bash", "-c", inner, "_", cmd, str(logf)]
    if LIGHT_PART:
        # swarm-build needs root's user manager, which ends with the last login there. The same scope from the
        # system manager, in a slice of the loop's own whose limit covers all of it (run() sets it).
        argv = ["systemd-run", "--scope", "--quiet", f"--unit={unit}", f"--slice={SLICE}", "-p", f"MemoryMax={mem}", "-p", "MemorySwapMax=0", "-p", "CPUWeight=50",
                "--", "nice", "-n", "15"] + argv[1:]
    if slot:
        argv = [f"{os.environ['HOME']}/.local/bin/swarm-slot", "--lane", "integrator", "--slot", slot, "--jobs", str(jobs * 2 if BOX and jobs < 16 else jobs)] + argv
    e = dict(os.environ, SWARM_MEM_MAX=mem, **({"SWARM_BUILD_INNER": "1"} if LIGHT_PART else {}), **(env or {}))
    t0 = time.time()
    with open(logf, "w") as out:
        p = subprocess.Popen(argv, cwd=cwd, env=e, stdout=out, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL,
                             start_new_session=True)
        KIDS.add(p.pid)
        try:
            rc = p.wait(limit)
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, signal.SIGTERM)
            try:
                p.wait(20)
            except subprocess.TimeoutExpired:
                os.killpg(p.pid, signal.SIGKILL)
                p.wait()
            rc = 124
        KIDS.discard(p.pid)
    with STARTING:
        STARTED[:] = [x for x in STARTED if x[2] != unit]
        LIGHT.discard(unit)
    if LIGHT_PART and rc == 124:                          # stopped before it could clear its scope
        subprocess.run(["systemctl", "stop", unit], capture_output=True)
    peak, oom = 0, False
    try:
        peak = int(Path(f"{logf}.peak").read_text()) >> 20
        oom = bool(re.search(r"oom_kill [1-9]", Path(f"{logf}.oom").read_text()))
    except (OSError, ValueError):
        oom = rc not in (0, 124)             # the scope was stopped whole, before it could write these
    for x in ("peak", "oom"):
        Path(f"{logf}.{x}").unlink(missing_ok=True)
    return rc, round(time.time() - t0), peak, oom or rc in (137, 143)


# ---------------------------------------------------------------------------------------------
# Cargo: which directories a crate is built from
# ---------------------------------------------------------------------------------------------
class Memory:
    """What runs beside each other needed the last time (3 GB when one has not run) stays within MEM_CHARGE together. A run's own
    cap is a third more than that; one stopped at its cap runs again with more, up to MEM_SUM. Peaks seldom meet, and where they do the slice
    has the last word."""

    def __init__(self):
        self.free, self.cv = MEM_CHARGE, threading.Condition()
        self.waiting = []

    def run(self, key, go, guess=2300):
        """`go(cap)` with a cap in GB, until it is not stopped for memory or had MEM_SUM. `guess` is the MiB of one that has not run."""
        need = S["need"].get(key, guess)
        cap = min(MEM_SUM, max(1, -(-need * 4 // 3072)))
        while True:
            charge = min(cap, max(1, -(-need // 1024)))
            with self.cv:
                # Once a worker has taken a gate, let it accumulate its share. Otherwise
                # a stream of small tests can keep a 48 GB network waiting indefinitely.
                ticket = object()
                self.waiting.append(ticket)
                self.cv.wait_for(lambda: self.waiting[0] is ticket and self.free >= charge)
                self.waiting.pop(0)
                self.free -= charge
                self.cv.notify_all()
            try:
                res = go(f"{cap}G")
            finally:
                with self.cv:
                    self.free += charge
                    self.cv.notify_all()
            if res["status"] != "oom" or cap == MEM_SUM:
                break
            if not LIGHT_PART:                       # its slow loop asks first whether the machine has the room for more
                S["need"][key] = min(MEM_SUM, cap * 2) * 1024
                return res
            cap = min(MEM_SUM, cap * 3)
            need = cap * 1024
        if res["status"] == "oom":
            S["need"][key] = MEM_SUM * 1024
        elif res["peak"]:                            # a run that was stopped has none
            # It comes down slowly: the parts of one executable's gates share a key, and the smallest must not set the largest one's cap.
            S["need"][key] = max(res["peak"], 300, min(S["need"].get(key, 0), MEM_SUM * 1024 * 3 // 4) * 9 // 10)
        return res


MEMORY = Memory()


class Workspace:
    """`cargo metadata` of one manifest of a tree, resolved once per lock file and manifests."""
    cache = {}

    def __init__(self, src, manifest):
        self.src, self.manifest = src, manifest
        def ask(*locked):
            return subprocess.run(["cargo", "metadata", *locked, "--format-version", "1", "--manifest-path", str(src / manifest)],
                                  cwd=src, capture_output=True, text=True, timeout=600)
        r = ask("--locked")
        S["locks"].pop(manifest, None)
        if r.returncode and "lock file" in r.stderr:      # resolve it in this tree and say so: one lock must not stop every gate
            r = ask()
            S["locks"][manifest] = time.strftime("%m-%d %H:%M")
        if r.returncode:
            raise RuntimeError(f"cargo metadata {manifest}: {r.stderr[-600:]}")
        m = json.loads(r.stdout)
        self.pkg = {p["id"]: p for p in m["packages"]}
        self.member = {self.pkg[i]["name"]: i for i in m["workspace_members"]}
        self.root = self.pkg.get(m["resolve"].get("root") or "")
        self.deps = {n["id"]: n["deps"] for n in m["resolve"]["nodes"]}

    @classmethod
    def of(cls, src, manifest, commit):
        k = (str(src), manifest)
        key = (commit,)
        if k not in cls.cache or cls.cache[k][0] != key:
            cls.cache[k] = (key, cls(src, manifest))
        return cls.cache[k][1]

    def dir(self, pid):
        d = Path(self.pkg[pid]["manifest_path"]).parent
        return str(d.relative_to(self.src)) if d.is_relative_to(self.src) else None

    def closure(self, name=None):
        """Repository directories of a package and of everything it is built from."""
        start = self.member[name] if name else self.root["id"]
        seen, todo = {start}, [(start, True)]
        while todo:
            x, top = todo.pop()
            for d in self.deps.get(x, []):
                if not top and all(k["kind"] == "dev" for k in d["dep_kinds"]):
                    continue
                if d["pkg"] not in seen:
                    seen.add(d["pkg"])
                    todo.append((d["pkg"], False))
        return sorted({d for d in map(self.dir, seen) if d is not None})


def under(path, dirs):
    return any(path == d or path.startswith(d + "/") or d == "." for d in dirs)


# ---------------------------------------------------------------------------------------------
# Lean thread: artifacts, Lean projects, whole-workspace checks
# ---------------------------------------------------------------------------------------------
def lean_deps(src, proj):
    """A Lake project's directory and those its manifest names by path, relative to the tree."""
    out = {proj}
    try:
        for d in re.findall(r'"dir": *"([^"]*)"', (src / proj / "lake-manifest.json").read_text()):
            q = (src / proj / d).resolve()
            if q.is_relative_to(src.resolve()):
                out.add(str(q.relative_to(src.resolve())))
    except OSError:
        pass
    return sorted(out)


# Tests that read every Rust file of the repository, so that any of them is their data; one reads the table of artifacts too.
READS_ALL_RUST = {"test:slab_law1_ast_gate", "test:law1_ast_gate"}


def lean_projects(src):
    r = subprocess.run("git ls-files | grep -E '(^|/)lakefile\\.(lean|toml)$'", shell=True, text=True, capture_output=True, cwd=src,
                       env=dict(os.environ, GIT_DIR=str(GIT), GIT_WORK_TREE=str(src), GIT_INDEX_FILE=str(GIT / f"index.{sha(str(src))}")))
    return sorted({os.path.dirname(x) for x in r.stdout.split() if os.path.dirname(x)})


def check_count(name, count, previous):
    """An empty or truncated registry must not discard the last good generation or the gates' history."""
    if not count or 2 * count < previous:
        raise RuntimeError(f"{name} registry has {count} rows, previously {previous}: not taken")


def art_jobs(src):
    return parse_jobs(registries.workspace(src, registries.ARTIFACTS))


def parse_jobs(table, *, historical=False):
    jobs = []
    for l in table.splitlines():
        if not l.strip() or l.startswith("#") or l.startswith("name\t"):
            continue
        f = (l.split("\t") + ["", "", "", "", "", "", "", "-"])[:8]
        jobs.append(dict(zip(("name", "kind", "dir", "target", "args", "outputs", "cap", "after"), f), row=l))
    # A published generation must not shrink unexpectedly. An explicit
    # historical query has no such relation to the current generation.
    if historical:
        check_count("artifact", len(jobs), 0)
        return jobs
    old = S.get("emitted") or {}
    previous = old.get("job_count", 0)
    if old and "job_count" not in old:  # first publication after upgrading the loop
        receipt = ARTS / "target/emit-all/inputs.json"
        if receipt.is_file():
            previous = len(emission_record(receipt.read_bytes())["jobs"])
    check_count("artifact", len(jobs), previous)
    return jobs


# The jobs call cargo for a crate each; every call had other features, and so its own build of most of what is under it.
EMIT_CARGO = """#!/bin/bash
# About the workspace, the cargo that unites its features; any other call is rustup's. A program of a workspace of its own is run from a target of its
# own, which no clearing touches: one crate of the last proof takes rustc fourteen minutes, and all others stood at the lock of their common target.
case " $* " in " run "*" --manifest-path "*) CARGO_TARGET_DIR=$CARGO_TARGET_DIR-own exec "$HOME/.cargo/bin/cargo" "$@" ;; esac
case " $* " in " +"*|*" --manifest-path "*|*" --target "*) ;;
  *) [ "$PWD" = "{src}" ] && RUSTC={rustc} exec {cargo} "$@" ;;
esac
exec "$HOME/.cargo/bin/cargo" "$@"
"""


# The batch does not read these. Hits are still available immediately.
LATER_JOBS = {"dregg/evm-block26651203", "panzk/passkey-wasm", "dregg/flappy-wasm", "dregg/hfhss-wire-wasm",
              "hfhss/wire-wasm", "dragons/studio-wasm"}


FEW = 10                     # only for verifying a pool base. Independent integrator gates can still run.


def emission_record(raw):
    data, checksum = json.loads(raw)
    if hashlib.sha256(json.dumps(data, sort_keys=True, separators=(",", ":")).encode()).hexdigest() != checksum:
        raise RuntimeError("damaged emission record")
    return data


def publish_emission(src, commit, directory, secs, failed=None, deferred=()):
    """Stage one complete copy before swapping it under the relay lock.
    Only an emission with nothing left to do gets a verified marker. The batch can also use a
    partial pass with named exceptions borrowed from the preceding publication."""
    receipt = "target/emit-all/inputs.json"
    raw = (src / receipt).read_bytes()
    manifest = emission_record(raw)
    table = registries.workspace(src, registries.ARTIFACTS)
    if manifest["manifest"] != hashlib.sha256(table.encode()).hexdigest():
        raise RuntimeError("the emitter inventory belongs to a different manifest")
    failed = failed or {}
    omitted = set(failed) | set(deferred)
    jobs = parse_jobs(table)
    inventory = {p: h for j in jobs if j["name"] not in omitted
                 for p, h in manifest["jobs"][j["name"]]["files"].items()}
    paths = set(inventory)
    carry = set()
    for j in jobs:
        if j["name"] in omitted:
            for o in j["outputs"].split():
                p = ARTS / o
                carry.update(str(f.relative_to(ARTS)) for f in (p.rglob("*") if o.endswith("/") else [p]) if f.is_file())
    carry -= paths
    # An old binary may survive a failed build. Neither it nor an absent
    # emitter belongs in the rsync list for this generation.
    paths |= {lean_exe_path(*x) for x in gate_lean_exes(src, light=True)} - omitted
    paths.add(receipt)
    outputs = "".join(f"{p}\n" for p in sorted(paths))
    listing = "".join(f"{p}\n" for p in sorted(paths | carry))
    if directory != LOOP:
        (directory / "outputs").write_text(listing)
    ARTS.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT, prefix="publish-") as tmp:
        prepared = Path(tmp) / "next"
        prepared.mkdir()
        # Reuse unchanged files without touching the reader's generation.
        r = subprocess.run(["rsync", "-rlic", "--files-from=-", f"--link-dest={ARTS}", f"{src}/", f"{prepared}/"],
                           input=outputs, capture_output=True, text=True, check=True)
        wrote = sum(line.startswith(">f") and not line.endswith(" " + receipt) for line in r.stdout.splitlines())
        for path in carry:
            (prepared / path).parent.mkdir(parents=True, exist_ok=True)
            os.link(ARTS / path, prepared / path)
        # Verify the staged bytes before taking away the last publication.
        # A workspace file can change between emission and the rsync.
        if (prepared / receipt).read_bytes() != raw:
            raise RuntimeError("emitter inventory changed while publishing")
        for path, expected in inventory.items():
            p = prepared / path
            if not p.is_file() or p.is_symlink() or not p.resolve().is_relative_to(prepared):
                raise RuntimeError(f"invalid staged emission path {path}")
            with p.open("rb") as f:
                if hashlib.file_digest(f, "sha256").hexdigest() != expected:
                    raise RuntimeError(f"staged emission SHA-256 mismatch for {path}")
        old = S["emitted"] or {}
        prior = LOOP / "outputs"
        changed = wrote or not prior.exists() or prior.read_text() != listing
        stamp = time.time()
        marker = {"commit": commit, "at": stamp, "secs": secs, "job_count": len(jobs),
                  "rev": stamp if changed or not old.get("rev") else old["rev"]}
        if omitted:
            marker.update(failed=sorted(failed), deferred=sorted(deferred), carried=len(carry))
        # A few failures that the receipt names do not make a generation useless: every reader knows them for main's own (emit_cache, "red").
        if not deferred and len(failed) < FEW and {j["name"] for j in jobs} & set(failed) <= manifest.get("red", {}).keys():
            marker["verified"] = hashlib.sha256(raw).hexdigest()
        (LOOP / "outputs.new").write_text(listing)
        (LOOP / "emitted.new").write_text(json.dumps(marker))
        with stored():
            last_list = LOOP / "outputs"
            if last_list.exists():
                os.link(last_list, Path(tmp) / "old-list")
            previous = Path(tmp) / "previous"
            ARTS.rename(previous)
            try:
                prepared.rename(ARTS)
                (LOOP / "outputs.new").replace(LOOP / "outputs")
                (LOOP / "emitted.new").replace(LOOP / "emitted.json")
            except BaseException:
                if ARTS.exists():
                    ARTS.rename(prepared)
                previous.rename(ARTS)
                if (Path(tmp) / "old-list").exists():
                    (Path(tmp) / "old-list").replace(last_list)
                else:
                    last_list.unlink(missing_ok=True)
                raise
            with LOCK:
                S.update(emitted=marker, emit=failed)
            if failed:
                (LOOP / "emit-failed.new").write_text(json.dumps(failed))
                (LOOP / "emit-failed.new").replace(LOOP / "emit-failed.json")
            else:
                (LOOP / "emit-failed.json").unlink(missing_ok=True)
        save()
    return wrote


def emit(commit):
    """The same job selection and input hashes as a clone and the desk."""
    src, d = LEAN / "src", LOOP / "logs" / f"emit-{time.strftime('%m%d-%H%M%S')}-{commit[:9]}"
    if tree_gb(ROOT / "target-head") > 8:            # this thread's own target: no cargo works in it now
        ws = Workspace.of(src, "Cargo.toml", commit)
        clear_stale(ws.member, [ROOT / "target-head"], 0, 2, 1, united=bool(uniting(src, True)), also={t["name"] for i in ws.member.values() for t in ws.pkg[i]["targets"]})
    # Lake programs used directly by gates are outside the emission manifest.
    exes = {}
    for proj, n in gate_lean_exes(src):
        exes.setdefault(proj, dict())[n] = 1
    env = BUILD_ENV | {"EMIT_STORE": str(ROOT / "emit-cache"), "CARGO_TARGET_DIR": str(ROOT / "target-head"), "LEAN_NUM_THREADS": "20" if BOX else "8"}
    unite = uniting(src, True)
    if unite:
        (LOOP / "emit-bin").mkdir(exist_ok=True)
        (LOOP / "emit-bin/cargo").write_text(EMIT_CARGO.format(src=src, cargo=unite[0] + unite[1], rustc=unite[2]))
        (LOOP / "emit-bin/cargo").chmod(0o755)
        env["PATH"] = f"{LOOP}/emit-bin:{os.environ['PATH']}"
    secs = 0
    failed = {}
    for proj, targets in exes.items():
        label = f"build-{proj.replace('/', '_')}"
        doing("lean", f"{label} at {commit[:9]}")
        lg = d / f"{label}.log"
        command = "lake build -q --log-level=error " + " ".join(targets)
        deadline = time.monotonic() + 45 * 60
        rc, s, _, _ = step("lean", label, command, lg, BUILD_MEM, 45 * 60, src / proj, env, "integ-lean", weight=400)
        secs += s
        for target in targets:
            path = lean_exe_path(proj, target)
            present = (src / path).is_file()
            if present and not rc:
                continue
            # Probe surviving targets against the original project deadline.
            left = int(deadline - time.monotonic())
            if present and rc != 124 and left > 0:
                check = f"{label}-{target}"
                status, elapsed, _, _ = step("lean", check, f"lake build -q --no-build {target}", d / f"{check}.log",
                                              BUILD_MEM, min(120, left), src / proj, env, "integ-lean", weight=400)
                secs += elapsed
                if not status:
                    continue
            failed[path] = {"log": str(lg), "commit": commit, "since": S["emit"].get(path, {}).get("since", commit)}
    names = {j["name"] for j in art_jobs(src)}
    for label in ("emit", "later"):
        # Only a cache miss on a long job goes to the second pass. Never copy
        # old bytes from the mutable producer tree after a failed process.
        doing("lean", f"{label} at {commit[:9]}")
        report = src / "target/emit-all/pass.json"
        report.unlink(missing_ok=True)
        lg = d / f"{label}.log"
        args = ["bash", "scripts/emit-all", "--batch", "-j", "12" if BOX else "6"]
        if label == "emit":
            for n in sorted(LATER_JOBS & names):
                args.extend(["--defer", n])
        else:
            args.extend(sorted(deferred))
        rc, s, _, _ = step("lean", label, shlex.join(args), lg, BUILD_MEM, 3 * 3600, src, env, "integ-lean", weight=400)
        secs += s
        if rc not in (0, 1) or not report.is_file():
            raise RuntimeError(f"emission interrupted at {commit[:9]} ({lg})")
        part = emission_record(report.read_bytes())
        if (part["sha"] != hashlib.sha256((src / "target/emit-all/inputs.json").read_bytes()).hexdigest()
                or bool(rc) != bool(part["failed"])
                or not (names if label == "emit" else deferred) <= set(part["completed"] + part["failed"] + part["deferred"])):
            raise RuntimeError(f"incomplete emission report at {commit[:9]} ({lg})")
        deferred = set(part["deferred"])
        # Deferral is not a successful retry. Keep the original failure
        # through a restart or another failure in the later pass.
        failed.update({n: S["emit"][n] for n in deferred if n in S["emit"]})
        for n in part["completed"]:
            failed.pop(n, None)
        for n in part["failed"]:
            failed[n] = {"log": str(lg), "commit": commit, "since": S["emit"].get(n, {}).get("since", commit)}
        doing("lean", f"storing the artifacts of {commit[:9]}")
        wrote = publish_emission(src, commit, d, secs, failed.copy(), deferred)
        log(f"{label} {commit[:9]}: {wrote} files new, {len(failed)} failed, {len(deferred)} deferred, {secs}s")
        if not deferred:
            break


BUSY = set()                 # what the slow loops give way to: hbox's build of a whole batch, which replaces what they have queued
HOLDS = [False]              # whether the build that runs is one. That of a feature set is not: three proofs in line stood still for a quarter of an hour at each
BUILD_ROOM_GB = 26           # GB available before a build of tests starts on hbox
EMIT_GB = 12                 # GB: what a second slow gate leaves free on hbox beside that, for an emission
EMITTING = threading.Event()
BUILDING = threading.Event()   # a build of tests: minutes that a new version of this loop waits for


def lean_loop():
    while True:
        try:
            # A new version takes over once the slow gates that run have ended, up to 90 minutes: the emission goes on until then. On 2026-12-26 it stood still for
            # half an hour of that, and the light gates met artifacts of an hour ago: 89 of them did not build.
            if NEXT.exists() and not RUNNING:
                doing("lean", "begins nothing: a new version of this loop takes over")
                time.sleep(10)
                continue
            c = fetch()
            e, src = S["emitted"], LEAN / "src"
            # A job that failed runs again with the next commit's emission, or after a while: it may have been ended for want of memory.
            if (e and e["commit"] == c and (e.get("verified") and not S["emit"] and (S["lean"] or BOX)
                                         or S["emit"] and time.time() - e["at"] < 600)):
                doing("lean", "idle")
                time.sleep(30)
                continue
            c = fetch()
            doing("lean", f"checking out {c[:9]}")
            checkout(src, c)
            EMITTING.set()
            try:
                emit(c)
            finally:
                EMITTING.clear()
            if fetch() == c:
                cargo_checks(c, "lean")
        except Exception:
            log("lean: " + traceback.format_exc()[-1500:])
            doing("lean", "failed; see runner.log")
            time.sleep(60)


CHECKS = Path("/home/hbox/lanes/dww-check")          # the trees scripts/check.py keeps on the tip of main


def followed():
    """What the follower of scripts/check.py last built: each Lean project, and the whole workspace's type check.
    They are built there once, for the checks and for this verdict."""
    st = json.loads((CHECKS / "state.json").read_text())
    for f in CHECKS.glob("*-state.json"):            # the desk's other machines that hold the Lean projects too: of each, and of the workspace's check, the build begun last. Their logs are copied here
        try:
            two = json.loads(f.read_text())
        except (OSError, ValueError):
            continue
        logs = f"{CHECKS}/logs/{f.name.removesuffix('-state.json')}/"
        later = {p for p, at in two.get("stepped", {}).items() if at > st["stepped"].get(p, 0)}
        for part in ("lean", "read"):
            for p, x in two.get(part, {}).items():
                if p not in st.get(part, {}) or p in later and x["status"] != "oom":
                    st.setdefault(part, {})[p] = x | {"log": x["log"].replace(f"{CHECKS}/logs/", logs)}
                    st["stepped"][p] = max(st["stepped"].get(p, 0), two.get("stepped", {}).get(p, 0))
        if two.get("rust") and two.get("all_at", 0) > st.get("all_at", 0):
            st["rust"], st["all_at"] = two["rust"] | {"log": two["rust"]["log"].replace(f"{CHECKS}/logs/", logs)}, two["all_at"]
    got = {f"lean:{p}": x for p, x in st["lean"].items()} | {f"read:{p}": x for p, x in st.get("read", {}).items()} | ({"cargo:workspace": st["rust"]} if st["rust"] else {})
    for n, g in got.items():
        if S["lean"].get(n, {}).get("log") != g["log"] or S["lean"][n]["commit"] != g["commit"]:
            note({n: g}, g["commit"])
    with LOCK:
        for k in [k for k in S["lean"] if k.startswith("lean:") and k not in got]:
            del S["lean"][k]
        S["unbuilt"] = [p for p in lean_projects(LEAN / "src") if f"lean:{p}" not in got]


# `cargo:vulkan` is checked on the server that has the light gates, in a thread beside its tests. In the emission's loop it ran only when main had not moved
# during an emission, which on 2026-12-26 was never: a red of 09:26 was not looked at again all day. A machine that does all of hbox's part still has it there.
CHECK_STEPS = ("cargo:standalone", "cargo:wasm", "cargo:features", *(["cargo:vulkan"] if LIGHT_BOX else [])) if LIGHT_PART else () if BOX or GPU else ("cargo:vulkan",)
CHECK_ROOT = GATE if LIGHT_PART else LEAN                 # the tree they read: its src is at the commit
CHECK_TARGET = GATE / "target-checks" if LIGHT_PART else ROOT / "target-head"


def renew(src, c, compiled):
    """Give the files of the snapshot `src` that differ between `c` and any commit in `compiled` a new copy with the present time. The snapshot keeps the
    times of the loop's tree. That may have been brought to `c` while a check of an older commit still compiled, and cargo, which compares times,
    then takes the old crate for the new one. The loop's own tree shares the inodes and must not be touched."""
    names = set()
    for old in compiled:
        diff = changed(old, c)
        names.update(git("ls-tree", "-r", "--name-only", c).splitlines() if diff is None else diff)
    for n in names:
        p = src / n
        if p.is_file() and not p.is_symlink():
            tmp = p.with_name(p.name + ".renewed")
            shutil.copyfile(p, tmp)
            shutil.copymode(p, tmp)
            tmp.replace(p)
    return names


def cargo_checks(c, who, view=None):
    """The step of CHECK_STEPS longest without a result, when one is due: hourly on forge, beside its loop; every six hours on hbox (a red one after a quarter), where
    the emission waits for it, a quarter of an hour. True when one ran."""
    inside = view.inside if view else lambda cmd, cwd: cmd
    src, sel = CHECK_ROOT / "src", []
    for n in CHECK_STEPS:
        old = S["cargo_at"].get(n, [None, 0])            # the commit, when, and whether it was green
        wait = (300 if LIGHT_PART else 900) if not (old + [True])[2] else 3600 if LIGHT_PART else 6 * 3600      # one that is red is seen again soon after its fix
        diff = changed(old[0], c)
        if time.time() - old[1] > wait and (diff is None or any(re.search(r"\.rs$|Cargo\.(toml|lock)$", x) for x in diff)):
            sel.append(n)
    if not sel:
        return False
    # The step longest without a result goes first, so that a moving main does not starve the later ones.
    sel = sorted(sel, key=lambda n: S["stepped"].get(n, 0))[:1]
    S["stepped"][sel[0]] = time.time()
    run = f"{time.strftime('%Y%m%d-%H%M%S')}-{c[:9]}"
    d = LOOP / "logs" / f"checks-{run}" if LIGHT_PART else LEAN / "logs" / run
    d.mkdir(parents=True)
    (d / "rev").write_text(f"integrator {c}\n")
    doing(who, f"checking {sel[0]} at {c[:9]}")
    if view:                                             # the steps share one target: what a crate there was compiled from is of the last commit of one of them
        renew(view.at / "src", c, {S["cargo_at"].get(n, [None])[0] for n in CHECK_STEPS} - {c})
    if sel == ["cargo:features"]:
        got = {n: check(n, inside(cmd, src), c, src, d / f"{re.sub(r'[^a-z0-9]+', '_', n)}.log", who, {"CARGO_TARGET_DIR": str(CHECK_TARGET)})
               for n, cmd in FEATURE_CHECKS}
    else:
        # The emitted artifacts are there already. On forge this step's scope holds the whole driver, on hbox each step inside has its own.
        env = {"HBV_ROOT": str(CHECK_ROOT), "HBV_TARGET": str(CHECK_TARGET), "CARGO_BUILD_JOBS": "6" if FORGE else "12" if LIGHT_BOX else "4", "HBV_LEAN_THREADS": "4", "HBV_EMITTED": "1", "CARGO_INCREMENTAL": "0"}
        shutil.copyfile(src / "scripts/hbox_verdict.sh", d / "driver.sh")
        step(who, "checks", inside(f"{'' if LIGHT_PART else 'env -u SWARM_BUILD_INNER '}bash {d}/driver.sh --on-hbox {d} {sel[0]}", src), d / "driver.log",
             "8G" if FORGE else "32G" if LIGHT_BOX else BUILD_MEM, 3600, src, env, "integ-checks" if LIGHT_PART else "integ-lean", 6 if FORGE else 12 if LIGHT_BOX else 8)
        got = steps_of(d, c)
    note(got, c)
    S["cargo_at"][sel[0]] = [c, time.time(), all(g["status"] == "green" for g in got.values())]
    log(f"checks {c[:9]}: " + " ".join(f"{n}={g['status']}/{g['secs']}s" for n, g in got.items()))
    save()
    return True


def steps_of(d, c):
    """The finished steps of a hbox_verdict.sh run in `d` at commit `c`."""
    got = {}
    for l in (d / "verdict.tsv").read_text().splitlines():
        n, st, s, pk, lg = l.split("\t")
        if st != "skipped":
            got[n] = {"status": st, "secs": int(s), "peak": int(pk), "log": str(d / lg), "commit": c}
    return got


def only_lacks(lg):
    """Every error of a cargo log is a generated file that is not there: the emission of this commit is still to come. That the file is one
    that something emits is the step `generated files`."""
    said = [e for e in re.findall(r"^error(?:\[\w+\])?: (.*)", lg.read_text(errors="replace"), re.M) if not re.match(r"could not compile|aborting|build failed", e)]
    return bool(said) and all(re.search(r"couldn't read .*No such file", e) for e in said)


def check(name, cmd, c, src, lg, who, env, mem="24G"):
    """One command whose exit code is its verdict."""
    rc, s, pk, oom = step(who, name, cmd, lg, mem, 3600, src, env)
    return {"status": "oom" if oom else "timeout" if rc == 124 else "no-artifact-yet" if rc and only_lacks(lg) else "red" if rc else "green", "secs": s, "peak": pk, "log": str(lg), "commit": c}


def note(got, c):
    """Record check results by name, keeping since when each has not been green."""
    with LOCK:
        for n, g in got.items():
            old = S["lean"].get(n, {})
            g["at"] = time.time()
            g["since"] = old.get("since", c) if g["status"] != "green" and old.get("status", "green") != "green" else c
            S["lean"][n] = g


# ---------------------------------------------------------------------------------------------
# Gates
# ---------------------------------------------------------------------------------------------
def row(line, gid):
    return dict(zip(("lane", "crate", "target", "features", "filters", "class", "env", "args"), ("" if x == "-" else x for x in line.split("\t"))), id=gid, line=line)


def gate_rows(src, asked=True):
    """The rows of the gate registry and, unless `asked` is false, the requests that wait."""
    rows = []
    for l in registries.workspace(src, registries.GATES).splitlines():
        if not l.strip() or l.startswith("#"):
            continue
        f = l.split("\t")
        if len(f) != 8:
            rows.append({"id": sha(l), "line": l, "bad": f"{len(f)} columns, not 8", "lane": f[0], "crate": f[1] if len(f) > 1 else ""})
            continue
        rows.append(row(l, sha(l)))
    check_count("gate", len(rows), S.get("rows", 0))
    for p in sorted((LOOP / "requests").glob("*.json")) if asked else []:
        try:
            r = json.loads(p.read_text())
            r["lane"], r["crate"], r["target"], r["filters"]
        except FileNotFoundError:                    # taken this moment by another thread
            continue
        except (ValueError, KeyError, TypeError) as x:      # one broken file stopped every batch on 2026-12-24
            (LOOP / "broken").mkdir(exist_ok=True)
            p.replace(LOOP / "broken" / p.name)
            log(f"request {p.name} cannot be read and is set aside: {x}")
            continue
        rows.append({"features": "", "env": "", "args": "", "class": "light", **r, "id": f"rq-{p.stem}", "request": str(p),
                     "line": " ".join((r["lane"], r["crate"], r["target"], r["filters"]))})
    return rows


# What runs the tests of a `tree:` line, by its target: a shell command for the line's filters and arguments, and how many tests its
# output says passed, and what names one that failed. Each fails by itself when a test does; a run of none is no green either.
# The packages that the nearest lock file names, here or up to three directories above, are fetched once, without running a script of theirs, and kept
# beside the tools. Where there is none nothing is fetched.
PACKAGES = ('for L in . .. ../.. ../../..; do [ ! -f $L/package-lock.json ] || { M=%s/npm-$(sha256sum $L/package-lock.json | cut -c1-16); [ -d "$M" ] || { N="$M.$$"; mkdir "$N" && '
            'cp $L/package.json $L/package-lock.json "$N" && (cd "$N" && npm ci --ignore-scripts --no-audit --no-fund) && { mv -T "$N" "$M" 2>/dev/null || rm -rf "$N"; }; } && '
            'ln -sfn "$M/node_modules" $L/node_modules; break; }; done && ' % shlex.quote(str(ROOT / "tools")))
RUNNERS = {
    "browser": (lambda f, a: PACKAGES + "bash ../../scripts/browser-gate.sh " + shlex.join(f + a), r"^\S+ pass (\d+)$", r"^✖ ([^\n(]+)"),
    "node": (lambda f, a: PACKAGES + "node --test " + " ".join(f + a), r"^\S+ pass (\d+)$", r"^✖ ([^\n(]+)"),
    "forge": (lambda f, a: " ".join(["forge test -j 4", *(["--match-contract", shlex.quote(f"^({'|'.join(f)})$")] if f else []), *a]), r"(\d+) tests? passed", r"^\[FAIL[^\n]*\] (\w+)\("),
    "tsc": (lambda f, a: PACKAGES + "node node_modules/typescript/bin/tsc --noEmit && echo 1 project checked", r"^(\d+) project checked$", r"^(\S+\.tsx?\(\d+,\d+\)): error"),
}


def resolve(src, commit, g):
    """The manifest, package and cargo targets a gate names: g['ws'], g['pid'], g['targets'].

    A line whose crate is `tree:<dir>[,<dir>...]` is not cargo's: its target names one of RUNNERS, which runs in the first directory
    when a file of any of them has changed."""
    if g["crate"].startswith("tree:"):
        dirs = g["crate"][5:].split(",")
        if g["target"] not in RUNNERS:
            raise KeyError(f"no runner {g['target']}: {', '.join(RUNNERS)}")
        if not (src / dirs[0]).is_dir():
            raise KeyError(f"no directory {dirs[0]}")
        cmd = RUNNERS[g["target"]][0](g["filters"].split(), g["args"].split())
        return g | {"manifest": "", "pid": None, "targets": [], "dir": dirs[0], "name": g["target"], "closure": dirs, "sources": [], "cmd": cmd}
    path = g["crate"].startswith("path:")
    g["manifest"] = f"{g['crate'][5:]}/Cargo.toml" if path else "Cargo.toml"
    ws = Workspace.of(src, g["manifest"], commit)
    if path:
        g["pid"] = ws.root["id"]
    elif g["crate"] in ws.member:
        g["pid"] = ws.member[g["crate"]]
    else:
        raise KeyError(f"no crate {g['crate']} in the workspace")
    # cargo refuses the whole call when one target in it wants a feature that is not given: on 2026-12-24 one row made 433 gates red.
    ts, lacks = [], {}
    for t in ws.pkg[g["pid"]]["targets"]:
        need = set(t.get("required-features") or []) - set(g["features"].replace(",", " ").split())
        ts.append(t) if not need else lacks.setdefault(t["name"], need)
    kind, _, name = (g["target"] or "all").partition(":")

    def is_kind(t, k):
        return any("lib" in x or x == "proc-macro" for x in t["kind"]) if k == "lib" else k in t["kind"]
    if kind == "all":
        g["targets"] = [(k, t["name"]) for t in ts if t["test"] for k in ("lib", "bin", "test") if is_kind(t, k)]
    else:
        g["targets"] = [(kind, t["name"]) for t in ts if is_kind(t, kind) and (kind == "lib" or t["name"] == name)]
    if not g["targets"] and name in lacks:
        raise KeyError(f"{g['target']} of {g['crate']} wants the feature {', '.join(sorted(lacks[name]))}, which its row does not give")
    if not g["targets"]:
        raise KeyError(f"{g['crate']} has no target {g['target']}")
    g["dir"] = ws.dir(g["pid"])
    g["name"] = ws.pkg[g["pid"]]["name"]
    g["closure"] = ws.closure(None if path else g["crate"])
    g["sources"] = [t["src_path"] for t in ts if (("lib" if is_kind(t, "lib") else t["kind"][0]), t["name"]) in g["targets"]]
    return g


# The crates at the top of the workspace, large and changed by almost every commit. The test profile of Cargo.toml compiles
# them with little optimisation; forge compiles them, and no others, incrementally.
QUICK = ("panzk-zkvm", "panzk-programs", "panzk-tibe", "panzk-contracts", "panzk-samasika", "panzk-notes", "panzk-ledger", "panzk-orders", "panzk-vm", "panzk-sequencing", "dreggference-node", "dreggference-sdk", "solana-squared-web", "solana-squared-book", "solana-squared-prover-market", "solana-squared-rehearsal", "solana-squared-runtime", "solana-squared-node", "dreggference-lease", "dreggference-wire")
# Cargo compiles a crate with the features of what it is called for, so every call named every crate, and one lane's question about one library built
# the tests of all sixty. This cargo has -Zfeature-unification: the features are the whole workspace's whatever is asked for. The compiler stays the
# pinned one. (scripts/check.py does the same for the desk.)
UNITING = "nightly-2026-09-17-x86_64-unknown-linux-gnu"


def uniting(src, here=LIGHT_PART):
    """(cargo, its flags, rustc) for calls about the workspace, on forge and in the emission, or None where that cargo is not installed."""
    tc = Path(os.environ["HOME"]) / ".rustup/toolchains"
    pin = re.search(r'channel *= *"([^"]+)"', (src / "rust-toolchain.toml").read_text()) if (src / "rust-toolchain.toml").exists() else None
    rustc = tc / f"{pin[1] if pin else ''}-x86_64-unknown-linux-gnu/bin/rustc"
    if not here or not (tc / UNITING / "bin/cargo").exists() or not rustc.exists():
        return None
    return str(tc / UNITING / "bin/cargo"), " -Zfeature-unification --config 'resolver.feature-unification=\"workspace\"'", str(rustc)


# Shared by scripts/cargo_unified.py, the desk and the light batch. Setting
# CARGO_INCREMENTAL to either 0 or 1 would override the per-package settings.
UNIFIED_PROFILE = [arg for mode in ("dev", "test")
                   for key in ["incremental=false", *(f"package.{c}.incremental=true" for c in QUICK)]
                   for arg in ("--config", f"profile.{mode}.{key}")]


# An operator opts in per machine with shared-rust in the service root.
# Remove it to disable sharing on the next build. The desk snapshots the
# choice alongside its target. A batch records the path for queued tests.
# One socket per invocation. rustc runs in the server's namespace and cgroup, so a
# machine-wide server could compile the other ticket's files. Match lbd's CPU partition.
# Pass target and actual concurrency to Cargo as options. sccache 0.10 keys
# even on CARGO_BUILD_JOBS. Keep the pool's value for build scripts and rustc.
CACHE_BUILD = r"""
set -eu
cd /w/dww
jobs=$CARGO_BUILD_JOBS
target=$CARGO_TARGET_DIR
unset CARGO_TARGET_DIR CARGO_TERM_COLOR CARGO_INCREMENTAL
export CARGO_BUILD_JOBS=8 CARGO_HOME=/root/.cargo
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
sc=/opt/sccache/sccache
cpu=$(grep -m1 "^flags" /proc/cpuinfo | cut -d: -f2 | tr " " "\n" | sed "/^$/d" | LC_ALL=C sort -u | md5sum | cut -c1-8)
case "$cpu" in ""|d41d8cd9) cpu=$(hostname);; esac
dir=$(mktemp -d /dev/shm/dww-cache.XXXXXXXX)
export SCCACHE_REDIS_ENDPOINT=tcp://127.0.0.1:6390 SCCACHE_REDIS_KEY_PREFIX=lb-$cpu
# Linking test harnesses can take longer than the default idle timeout.
# Keep counters through the two-hour batch limit. finish stops the server.
export SCCACHE_SERVER_UDS=$dir/sock SCCACHE_IDLE_TIMEOUT=7200 SCCACHE_IGNORE_SERVER_IO_ERROR=1
cg=/sys/fs/cgroup$(cut -d: -f3- /proc/self/cgroup)
before=$(awk '$1=="usage_usec" {print $2}' "$cg/cpu.stat")
finish() {
    if [[ -S $SCCACHE_SERVER_UDS ]]; then
        "$sc" --show-stats 2>/dev/null | awk '
          /^Cache hits +[0-9]/ {h=$3}
          /^Cache misses +[0-9]/ {m=$3}
          /^Non-cacheable calls/ {n=$3}
          /^Cache (write|read) errors/ {e+=$4}
          END {printf "sccache %s hits, %s misses, %s uncacheable, %d errors\n", h,m,n,e}' >&2 || :
        "$sc" --stop-server >/dev/null 2>&1 || :
        rm -f "$SCCACHE_SERVER_UDS"
    fi
    rmdir "$dir" 2>/dev/null || :
    awk -v b="$before" '$1=="usage_usec" {printf "Build CPU %.3fs\n", ($2-b)/1e6}' "$cg/cpu.stat" >&2 || :
}
trap finish EXIT
# sccache 0.10 creates a second Unix socket under TMPDIR during startup.
# A long ticket path can exceed sun_path. Leave Cargo's TMPDIR alone.
if timeout 3 bash -c 'exec 3<>/dev/tcp/127.0.0.1/6390 && printf "PING\r\n" >&3 && read -t 2 -u 3 p && [[ $p == +PONG* ]]' 2>/dev/null &&
   TMPDIR="$dir" "$sc" --start-server >/dev/null 2>&1; then
    if [[ -n ${RUSTC_WRAPPER:-} ]]; then export DWW_SCCACHE=$sc; else export RUSTC_WRAPPER=$sc; fi
else
    echo "Shared cache unavailable, compiling locally" >&2
fi
cargo=$1; verb=$2; shift 2
opts=()
if [[ $cargo == cargo ]]; then
    # The heavy builder uses ordinary Cargo, no QUICK incremental state.
    # Match ordinary pool builds without changing feature resolution.
    unset CARGO_PROFILE_DEV_LTO CARGO_PROFILE_TEST_LTO
    export CARGO_INCREMENTAL=0
else
    opts+=(@PROFILE@)
fi
for a in "$@"; do
    case "$a" in
        --) break ;;
        -j*|--jobs|--jobs=*) jobs= ;;
        --target-dir|--target-dir=*) target= ;;
    esac
done
[[ -z $jobs ]] || opts+=(-j "$jobs")
[[ -z $target ]] || opts+=(--target-dir "$target")
"$cargo" "$verb" "${opts[@]}" "$@"
""".replace("@PROFILE@", shlex.join(UNIFIED_PROFILE))


def share_rust(root):
    """Opt in one service on one machine. Remove the switch for the next build."""
    return ((root / "shared-rust").is_file() and Path("/w/dww").is_dir()
            and os.access("/opt/sccache/sccache", os.X_OK))


def cache_mounts(src, home):
    """Only inside a private mount namespace. At the pool registry path show
    the caller's own Cargo files, never the host root user's home."""
    cmd = f"mount --bind {shlex.quote(str(src))} /w/dww"
    if str(home) != "/root":
        cmd += (" && mount -t tmpfs -o size=64k,mode=755 tmpfs /root && mkdir /root/.cargo"
                f" && mount --bind {shlex.quote(str(home / '.cargo'))} /root/.cargo")
    return cmd


def cache_batch(cmd, src):
    """Keep the caller's environment across sudo, and drop privileges before Cargo."""
    mounts = cache_mounts(src, Path.home())
    run = shlex.join(["bash", "-c", CACHE_BUILD, "_"]) + " " + cmd
    if os.getuid() == 0:
        return f"exec unshare -m --propagation private bash -c {shlex.quote(mounts + ' && exec ' + run)}"
    mounts += f' && exec setpriv --reuid {os.getuid()} --regid {os.getgid()} --init-groups env -i "$@"'
    return f'mapfile -d "" E < <(env -0); exec sudo -n unshare -m --propagation private bash -c {shlex.quote(mounts)} _ "${{E[@]}}" bash -c {shlex.quote(run)}'


# The rustc of a batch. cargo starts nothing new after a compile error and has no --keep-going for tests; but
# nothing is built from a test harness, so when one does not compile, this leaves a file with the errors where
# its executable would be and lets cargo go on. build() reads and removes it, so that the next build tries again.
# A lint a crate denies is a warning here: the check of the whole workspace refuses it, and the tests still run.
LEAF_MARK = b"#!/bin/false not compiled\n"
LEAF_RUSTC = """#!/bin/bash
rustc=$1; shift
# Use a strict cache entry only if it compiled. On failure, the same
# compiler and lint cap as the ordinary batch decide. Never cache harnesses.
if [[ -n $DWW_SCCACHE && " $* " != *" --test "* && " $* " != *" incremental="* ]]; then
    case " $* " in
        *" --cap-lints "*|*" --cap-lints="*) exec "$DWW_SCCACHE" "$rustc" "$@" ;;
    esac
    diag=$(mktemp "${SCCACHE_SERVER_UDS%/*}/diag.XXXXXXXX") || exit 1
    trap 'rm -f "$diag"' EXIT
    "$DWW_SCCACHE" "$rustc" "$@" 2>"$diag"; rc=$?
    if [ "$rc" != 1 ]; then cat "$diag" >&2; exit "$rc"; fi
    rm -f "$diag"
    trap - EXIT
fi
case " $* " in *" --cap-lints "*|*" --cap-lints="*) ;; *) set -- "$@" --cap-lints warn ;; esac
case " $* " in *" --test "*) ;; *) exec "$rustc" "$@" ;; esac
name= dir= extra= prev=
for a in "$@"; do
  case $prev in --crate-name) name=$a ;; --out-dir) dir=$a ;; esac
  case $a in extra-filename=*) extra=${a#extra-filename=} ;; esac
  prev=$a
done
err=$(mktemp); trap 'rm -f "$err"' EXIT
"$rustc" "$@" 2> "$err"; rc=$?
cat "$err" >&2
[ "$rc" = 1 ] && [ -n "$name" ] && [ -n "$dir" ] || exit "$rc"
rm -f "$dir/$name$extra"          # links to the last one that compiled stay what they are
{ echo '#!/bin/false not compiled'; cat "$err"; } > "$dir/$name$extra"; chmod +x "$dir/$name$extra"
exit 0
"""


def not_compiled(exe):
    """The errors a harness did not compile with, when `exe` is LEAF_RUSTC's file; which is then removed."""
    try:
        with open(exe, "rb") as f:
            if f.read(len(LEAF_MARK)) != LEAF_MARK:
                return None
            lines = f.read().decode(errors="replace").splitlines()
    except OSError:
        return "its executable is gone"
    os.unlink(exe)
    out = []
    for l in lines:
        try:
            e = json.loads(l)
        except ValueError:
            continue
        if e.get("level") == "error" and e.get("rendered") and "aborting due to" not in e["message"]:
            out.append(" ".join(re.sub(r"\x1b\[[0-9;]*m", "", e["rendered"]).split("\n")[:2]).strip())
    return " | ".join(out[:2])[:400] + (f" and {len(out) - 2} more" if len(out) > 2 else "") or "rustc failed without an error message"


FAILED = re.compile(r"could not compile `([\w-]+)`(?: \((lib test|lib|bin|test|example|build script|bench)(?: \"([^\"]+)\")?(?: test)?\))?")


def build(src, commit, gates, d, crates, ws, last):
    """Every executable the gates need, one cargo call for each manifest and feature set. `crates` are
    all workspace crates the gates file names: the call without features always selects the same ones,
    because Cargo unites the features of the crates it is called for, and another selection is another
    build of most of the workspace.

    A test harness that does not compile costs only its own gates (LEAF_RUSTC). A binary or example that
    does not is left out and the rest built again; for a library the caller first tries other files, and in
    its `last` round the crate and all that is built from it are left out.

    Returns {(package id, features, kind, name): executable}, what did not compile under the same keys,
    {crate: kinds that failed} for libraries, and the packages that compiled."""
    groups, exe, err, libs, compiled = {}, {}, {}, {}, set()
    shared = share_rust(ROOT)
    unite = uniting(src)
    for g in gates:
        if g.get("cmd"):
            continue
        own = g["features"] or g["manifest"] == "Cargo.toml" and g["crate"] not in crates and not unite      # a request for another crate
        groups.setdefault((g["manifest"], g["features"], g["crate"] if own else ""), []).append(g)

    def target_of(man):
        """A library that is also a cdylib has no hash in its file's name: built by its own workspace and by one that depends on it, in one
        target, each writes over the other's, and the second then links two builds of what is under it. Such a workspace has its own target."""
        if man == "Cargo.toml":
            return GATE / "target"
        root = Workspace.of(src, man, commit).root
        both = any({"cdylib", "rlib"} <= set(t["crate_types"]) or {"cdylib", "lib"} <= set(t["crate_types"]) for t in root["targets"]) if root else False
        return GATE / (f"target-own/{Path(man).parent.name}" if both else "target-standalone")

    def group(n, man, feat, one, gs):
        what = man if man != "Cargo.toml" else one or f"{len(crates)} crates"
        want = {tuple(t) for g in gs for t in g["targets"]}
        same = unite if man == "Cargo.toml" and not feat else None
        pick = [one] if one else sorted(({g["crate"] for g in gs} if same and all(g.get("request") for g in gs) else crates | {g["crate"] for g in gs})
                                        if man == "Cargo.toml" else [])
        what = f"{len(pick)} crates" if pick and not one else what
        said, secs, peak, jobs = {}, 0, 0, BUILD_JOBS if man == "Cargo.toml" else 6 if FORGE else 16 if LIGHT_BOX else 4
        # Six compilers took 11 GB, and the tests beside them stood waiting for memory; but a build keeps its number to its end, and with few
        # tests left three compilers went on alone for ten minutes on a machine half idle.
        if FORGE and testing() and TESTS[0].left[0] > 200:
            jobs = 3

        def leave_out(c, kind, name):
            """Without this target; for a library, without its crate and, unless only its tests fail, what is built from it."""
            nonlocal pick, want
            if kind in ("test", "bin", "example", "bench"):
                want.discard((kind, name))
                return
            gone = {x for x in pick if x == c or c in ws.member and ws.dir(ws.member[c]) in ws.closure(x)} if kind != "lib test" else {c}
            pick = [x for x in pick if x not in gone]
            # A test that only a crate left out has must not be named either: cargo then refuses the whole call. On 2026-12-24 one struct field missing
            # in one crate so made 582 gates red.
            want &= {tuple(t) for g in gs if g["name"] in pick for t in g["targets"]}
            for x in gone:
                said.setdefault((x, "lib", ""), said[(c, kind, name)])

        # What did not compile before does not now unless something it is built from changed.
        for key, b in list(S["broken"].items()):
            c, kind, name = key.split("|")
            if man == "Cargo.toml" and not one and not feat and c in ws.member:
                diff = changed(b["commit"], commit)
                if diff is not None and not any(under(p, ws.closure(c)) for p in diff) and (b["arts"] == S["copied"]):
                    said[(c, kind, name)] = b["err"]
                    leave_out(c, kind, name)
                else:
                    S["broken"].pop(key, None)
        for k in range(12):
            sel = [x for c in pick for x in ("-p", c)] if man == "Cargo.toml" else ["--manifest-path", man]
            sel += ["--lib"] if any(t[0] == "lib" for t in want) else []
            sel += [x for t in sorted(want) if t[0] != "lib" for x in (f"--{t[0]}", t[1])] + (["--features", feat] if feat else [])
            lg = d / f"build-{n}.{k}.log"
            doing("batch", f"building {what}{' with ' + feat if feat else ''} at {commit[:9]}{f', again without {len(said)} that failed' if said else ''}")
            cached = shared and man == "Cargo.toml" and not feat and (not LIGHT_PART or bool(same))
            quick = "" if cached or man != "Cargo.toml" or not LIGHT_PART else " --config profile.test.incremental=false" + "".join(
                f" --config profile.test.package.{c}.incremental=true" for c in QUICK if c in ws.member)
            cmd = f"{same[0] if same else 'cargo'} test{same[1] if same else ''}{quick} --locked --no-run --timings --message-format=json-render-diagnostics " + " ".join(map(shlex.quote, sel)) + f" > {lg}.json"
            # Queue the compiled path even when Redis is unavailable. An
            # executable can outlive both this checkout and the opt-in switch.
            for g in gs:
                g["shared_rust"] = cached
            if cached:
                cmd = cache_batch(cmd, src)
            rc, s, pk, killed = step("batch", "build", cmd, lg, BUILD_MEM, 2 * 3600, src,
                                BUILD_ENV | {"RUSTC_WRAPPER": str(LOOP / "rustc-leaf"), "CARGO_TARGET_DIR": str(target_of(man)), **({"RUSTC": same[2]} if same else {})},
                                "integ-build" if man == "Cargo.toml" else "integ-build2", jobs, weight=(100 if testing() else 400) if LIGHT_PART else 250)
            secs, peak = secs + s, max(peak, pk)
            if not Path(f"{lg}.json").exists():
                raise RuntimeError("cargo did not start: " + lg.read_text(errors="replace")[-300:])
            for l in open(f"{lg}.json", errors="replace"):
                if not l.startswith("{"):
                    continue
                e = json.loads(l)
                if e.get("reason") == "compiler-artifact":
                    # metadata was queried outside this invocation's private mount.
                    if cached:
                        e["package_id"] = host_package_id(e["package_id"], src)
                    ks = e["target"]["kind"]
                    kind = "lib" if any("lib" in x or x == "proc-macro" for x in ks) else ks[0]
                    compiled.add(e["package_id"])
                    if e.get("executable") and (e["profile"]["test"] or kind in ("test", "bench")):
                        key = (e["package_id"], feat, kind, e["target"]["name"])
                        why = not_compiled(e["executable"])
                        if why:
                            err[key] = {"log": str(lg), "note": why}
                        else:
                            exe[key] = e["executable"]
            if rc == 0:
                break
            text = lg.read_text(errors="replace")
            # Out of memory, its own or the machine's, whose guard ends the largest compiler: what was compiled stays, the rest with fewer at once. It
            # is no compile error: on 2026-12-24 a library was put down as not compiling because rustc had been ended.
            if killed and jobs > 2 or k < 6 and re.search(r"\(signal: (9|15), SIG", text):
                jobs = max(2, jobs // 2)
                time.sleep(0 if killed else 60)
                continue
            blocks = [b.strip() for b in re.split(r"\n(?=error|warning)", "\n" + text) if b.strip().startswith("error")]
            blocks = [b for b in blocks if "could not compile" not in b.split("\n")[0]]
            new = {(m[1], m[2] or "lib", m[3] or "") for m in FAILED.finditer(text)} - said.keys()
            if not new:                       # not a compile error (the lock file, a timeout, memory): nothing to leave out
                said[("", "", "")] = {"log": str(lg), "note": f"cargo exit {rc}: " + " ".join(text.strip().split("\n")[-3:])[:300]}
                break
            stop = False
            for c, kind, name in new:
                here = ws.dir(ws.member[c]) if man == "Cargo.toml" and c in ws.member else os.path.dirname(man)
                mine = [b for b in blocks if f"--> {here}/" in b or f"--> {here}/".replace(os.path.dirname(man) + "/", "") in b] or blocks
                said[(c, kind, name)] = {"log": str(lg), "note": " | ".join(" ".join(b.split("\n")[:2]).strip() for b in mine[:2])[:400]}
                if kind in ("test", "bin", "example", "bench"):
                    leave_out(c, kind, name)
                else:
                    libs.setdefault(c, set()).add(kind)
                    if not last or man != "Cargo.toml" or one:
                        stop = True
                        continue
                    leave_out(c, kind, name)
                if man == "Cargo.toml" and not one and not feat:
                    S["broken"][f"{c}|{kind}|{name}"] = {"commit": commit, "arts": S["copied"], "err": said[(c, kind, name)]}
            if stop or not want or man == "Cargo.toml" and not pick:
                break
        with open(d / "times", "a") as f:
            f.write(f"build-{n}\t{what}\t{feat or '-'}\trc {rc}\t{secs}s\t{peak}M\t{k + 1} calls\n")
        for g in gs:
            for t in g["targets"]:
                key = (g["pid"], feat) + tuple(t)
                if key not in exe and key not in err:
                    err[key] = (said.get((g["name"], t[0], t[1])) or said.get((g["name"], "lib test", "")) or said.get((g["name"], "lib", ""))
                                or next(iter(said.values()), {"log": str(lg), "note": f"not built; cargo exit {rc}"}))

    # The workspace and the standalone workspaces beside each other: two targets, so two locks.
    todo = [(n, *k, gs) for n, (k, gs) in enumerate(sorted(groups.items()))]
    with cf.ThreadPoolExecutor(2) as ex:
        halves = [[t for t in todo if (t[1] == "Cargo.toml") == w] for w in (True, False)]
        for f in [ex.submit(lambda h: [group(*t) for t in h], h) for h in halves]:
            f.result()
    return exe, err, libs, compiled


def error_files(d):
    """Files the compile errors of this build point at, relative to the tree."""
    out = set()
    for lg in d.glob("build-*.log"):
        for b in re.split(r"\n(?=error|warning)", "\n" + lg.read_text(errors="replace")):
            if b.startswith("error"):
                out |= {m for m in re.findall(r"--> ([^\s:]+):\d+:\d+", b) if not m.startswith("/")}
    return out


CAP_GB = 55 if FORGE else 120 if LIGHT_BOX else 25     # what this loop's root may hold; it had grown from 36 to 89 GB on forge in one night. Its 63 crates fill 49: at 45 each clearing took what the next build wanted


def tree_gb(p=ROOT):
    return int(subprocess.run(["du", "-s", "-BG", str(p)], capture_output=True, text=True).stdout.split("G")[0] or 0)


def clear_stale(names, targets, idle, keep, age, united=False, also=()):
    """What cargo and rustc wrote in `targets` for versions of our crates (`names`) that nothing builds any more: incremental state that no build
    touched for `idle` hours, and of each crate the files beyond its newest `keep` versions when they are older than `age` hours. What was still
    wanted is built again. What a View or a queued gate needs it has under links of its own.

    UNITING's cargo has a directory for each thing it builds, debug/build/<crate>/<hash>, and leaves debug/deps to the other cargo. Where the
    workspace is built by it (`united`), only a feature set, every four hours, writes in deps, so of our crates and their other targets (`also`)
    nothing older than three is kept there: 23 GB lay there from before the change, and 22 in the new place that no clearing looked at."""
    now, ours = time.time(), {n.replace("-", "_") for n in {*names, *also}}
    for t in targets:
        for x in (t / "debug/incremental").glob("*"):
            if now - x.stat().st_mtime > idle * 3600:
                shutil.rmtree(x, ignore_errors=True)
        by = {}
        for f in (t / "debug/deps").glob("*"):
            m = re.match(r"(?:lib)?(.+?)-([0-9a-f]{16})(\..*)?$", f.name)
            if m and m[1] in ours:
                by.setdefault(m[1], {}).setdefault(m[2], []).append(f)
        for v in by.values():
            for fs in sorted(v.values(), key=lambda fs: -max(f.stat().st_mtime for f in fs))[0 if united else keep:]:
                if now - max(f.stat().st_mtime for f in fs) > (3 if united else age) * 3600:
                    for f in fs:
                        f.unlink()
        made = {}                                    # (crate, what one directory of it has built) -> [(when, directory)]
        for n in names:
            for x in (t / "debug/build" / n).glob("*"):
                if re.fullmatch(r"[0-9a-f]{16}", x.name):
                    fs = [f for sub in ("out", "fingerprint") for f in (x / sub).glob("*")]
                    what = tuple(sorted(f.name.replace(f"-{x.name}", "") for f in fs if f.parent.name == "out" and f.suffix != ".d")) or tuple(sorted(f.name for f in fs))
                    made.setdefault((n, what), []).append((max([f.stat().st_mtime for f in fs] + [x.stat().st_mtime]), x))
        for v in made.values():
            for at, x in sorted(v, reverse=True)[keep:]:
                if now - at > age * 3600:
                    shutil.rmtree(x, ignore_errors=True)


def keep_small(ws):
    """Bring this loop's root under CAP_GB, the least wanted first. Called by the batch thread before its build, when no cargo works in its targets."""
    was = tree_gb()
    if was <= CAP_GB:
        return
    names, also = ws.member, {t["name"] for i in ws.member.values() for t in ws.pkg[i]["targets"]}
    side = [GATE / "target-standalone", *(GATE / "target-own").glob("*")]
    for idle, keep, age in ((3, 4, 6), (1, 3, 1), (0, 2, 0.5), (0, 1, 0.5)):
        clear_stale(names, [GATE / "target"], idle, keep, age, united=bool(uniting(GATE / "src")), also=also)
        clear_stale(names, side, idle, keep, age)
        if tree_gb() <= CAP_GB:
            break
    else:
        for t in side + ([] if CHECKING[0] and CHECKING[0].is_alive() or not LIGHT_PART else [CHECK_TARGET]):
            shutil.rmtree(t, ignore_errors=True)
            if tree_gb() <= CAP_GB:
                break
    log(f"cleared builds that are gone: {was} GB before, {tree_gb()} now, {CAP_GB} allowed; {free_gb()} GB free on /")


def own_target(p, dr):
    """Whether `p`, a file of the crate in `dr`, is of a target beside the library: a test, a bench, an example or a program."""
    at = Path(p).parts if dr == "." else Path(p).relative_to(dr).parts
    return at[:1] in (("tests",), ("benches",), ("examples",)) or at[:2] == ("src", "bin")


def heal(src, commit, libs, ws, d, rnd, swaps):
    """Take what keeps a library from compiling from the last commit it compiled in. True when
    something was substituted, so another build is worth it. A test, bench, example or program that
    the older commit did not have yet is left as it is: only the library goes back."""
    did = False
    files = error_files(d)
    for name, kinds in libs.items():
        if not kinds & {"lib", "lib test", "build script"} or name not in ws.member:
            continue
        good, dr = S["good"].get(name), ws.dir(ws.member[name])
        if not good or good == commit:
            continue
        # Never a manifest: the lock file is the new commit's, and an older manifest beside it stops every crate.
        diff = [p for p in (changed(good, commit) or []) if under(p, [dr]) and not p.endswith("Cargo.toml")]
        todo = [p for p in diff if p in files] if rnd == 0 else diff
        for p in todo or diff:
            if (p, good) in swaps:
                continue
            blob = oid(good, p)
            if blob:
                (src / p).parent.mkdir(parents=True, exist_ok=True)
                (src / p).unlink(missing_ok=True)      # a new file: a View has the old one
                (src / p).write_bytes(subprocess.run(["git", "cat-file", "blob", blob], env=dict(os.environ, GIT_DIR=str(GIT)),
                                                     capture_output=True, check=True).stdout)
            elif own_target(p, dr):
                # It stays: a gate may name it, and cargo ends at a target it does not find, for every gate of the call.
                # Against the older library it compiles, or it costs its own gates only.
                continue
            else:
                (src / p).unlink(missing_ok=True)
            swaps[(p, good)] = name
            did = True
    return did


# The programs of RUNNERS, released binaries by their digests, in a directory of the loop's own: (names, digest, address, where they are in it).
TOOLS = [
    ("node npm", "382e7f8a496c242fcfa2063d23d7904cb5b0629a6cb059e26548f047511e41ae", "https://nodejs.org/dist/v26.15.1/node-v26.15.1-linux-x64.tar.xz", "node-v26.15.1-linux-x64/bin"),
    ("forge", "cf7e688ed0c4c48adffca788b496076e31060b67ac5afe1e43dbb5499c20c88b",
     "https://github.com/foundry-rs/foundry/releases/download/v1.7.1/foundry_v1.7.1_linux_amd64.tar.gz", "."),
]


def tools():
    """Fetch what is missing of TOOLS. Without one its gates are red and say that the command is not found."""
    at = ROOT / "tools"
    at.mkdir(exist_ok=True)
    for names, digest, url, where in TOOLS:
        have = at / f"{names.split()[0]}-{digest[:16]}.d"
        try:
            if not have.exists():
                got, new = at / f"{have.name}.download", have.with_suffix(".new")
                subprocess.run(["curl", "-fsSL", "--max-time", "600", "-o", str(got), url], check=True, capture_output=True)
                if hashlib.sha256(got.read_bytes()).hexdigest() != digest:
                    raise ValueError(f"{url} has another digest than TOOLS says")
                shutil.rmtree(new, ignore_errors=True)
                with tarfile.open(got) as t:
                    t.extractall(new, filter="data")
                got.unlink()
                new.replace(have)
            for n in names.split():
                (at / n).unlink(missing_ok=True)
                (at / n).symlink_to(Path(have.name) / where / n)
        except (OSError, ValueError, tarfile.TarError, subprocess.CalledProcessError) as x:
            log(f"tools: {names}: {x!r}")


def sbf_env(at):
    """What tests are told of this machine: the Solana programs, and the directory of the kernel certificates that several
    of them need. One takes minutes and ten gigabytes to prove, and whoever reads one from there checks it first."""
    return {v: str(at / (as_ or so)) for v, _, so, as_, _ in SBF_IMAGES} | {"SSQ_ADMISSIONS": str(ROOT / "admissions")}


def sbf_build(src, commit, d):
    (SBF / "current").mkdir(parents=True, exist_ok=True)
    for gone in set(S["sbf"]) - {v for v, *_ in SBF_IMAGES}:        # a variable that was renamed: its last answer is of no program any more
        S["sbf"].pop(gone)
    for var, md, so, as_, extra in SBF_IMAGES:
        old = S["sbf"].get(var, {})
        out = SBF / "current" / (as_ or so)
        try:
            if not (src / md / "Cargo.toml").exists():
                S["sbf"].pop(var, None)
                continue
            try:
                ws = Workspace.of(src, f"{md}/Cargo.toml", commit)
                dirs = ws.closure(None if ws.root else Path(md).name)
            except (RuntimeError, KeyError):
                dirs = [md]
            key = sha("".join(oid(commit, x) for x in dirs) + oid(commit, "Cargo.lock") + extra)
            if old.get("key") == key and old.get("status") == "green" and out.is_file():
                continue
            doing("batch", f"building the program {as_ or so} at {commit[:9]}")
            nxt = SBF / "next"
            shutil.rmtree(nxt, ignore_errors=True)
            nxt.mkdir()
            lg = d / f"sbf-{var}.log"
            tool = f"{os.environ['HOME']}/.local/share/solana/install/active_release/bin/cargo-build-sbf"
            rc, s, _, _ = step("batch", "sbf", f"{tool} --manifest-path {md}/Cargo.toml --sbf-out-dir {nxt} {extra}", lg, "16G", 3600,
                               src, {"CARGO_TARGET_DIR": str(GATE / "target"), "CARGO_TERM_COLOR": "never"}, "integ-build", 10)
            ok = rc == 0 and (nxt / so).exists()
            with LOCK:
                if ok and (not out.exists() or file_sha(out) != file_sha(nxt / so)):
                    shutil.copyfile(nxt / so, out.with_suffix(".new"))
                    out.with_suffix(".new").replace(out)
                    S["artseq"] += 1
                    S["artlog"].append([S["artseq"], f"sbf:{var}"])
                S["sbf"][var] = {"key": key, "status": "green" if ok else "red", "commit": commit, "log": str(lg), "secs": s,
                                 "since": old.get("since", commit) if old.get("status") == "red" else commit}
        except Exception as e:
            with LOCK:
                S["sbf"][var] = dict(status="red", commit=commit, log=str(LOOP / "runner.log"), secs=0,
                                      since=old.get("since", commit) if old.get("status") == "red" else commit)
            log(f"sbf {md}: {e}")


PANIC = re.compile(r"thread '([^']*)'[^\n]*panicked at ([^\n]+)\n([^\n]*)(?:\n +left: ([^\n]*)\n +right: ([^\n]*))?")


def whys(text, src):
    """Attribute libtest failures by name. Keep crashes outside completed tests."""
    out = {}
    # One gate may run several binaries. A panic hook prints even when
    # a passing test catches a panic on a separately named thread.
    for run in re.split(r"(?=^==== \S+$|^running \d+ tests?$)", text, flags=re.M):
        end = re.search(r"^test result: (?:ok|FAILED)\. \d+ passed; (\d+) failed;", run, re.M)
        body = run[:end.start()] if end else run
        failed = set(re.findall(r"^    (\S+)$", body.rpartition("\nfailures:\n")[2], re.M))
        complete = end and run.startswith("running ") and int(end[1]) == len(failed)
        meant = set(re.findall(r"\btest (\S+) - should panic \.\.\.", body)) - failed
        for m in PANIC.finditer(run):
            if m.start() < len(body) and (m[1] in meant or (complete and m[1] not in failed)):
                continue
            msg = m[3].strip() + (f" ({m[4].strip()[:60]} / {m[5].strip()[:60]})" if m[4] else "")
            out.setdefault(m[1], [m[1], m[2].strip().rstrip(":").replace(str(src) + "/", ""), msg[:300]])
        if complete:
            for name in sorted(failed):
                out.setdefault(name, [name, "", "no panic message"])
        # A stack overflow aborts the runner without invoking the panic hook.
        for m in re.finditer(r"^thread '([^']+)'[^\n]* has overflowed its stack\nfatal runtime error: ([^\n]+)", run, re.M):
            out[m[1]] = [m[1], "", m[2].strip()[:300]]
    return list(out.values())


def cause(why):
    """What two failures share when one thing is behind both: the error value a test unwrapped, without
    numbers, or else the line that failed."""
    _, place, msg = why
    m = re.search(r"on an `Err` value: (.*)", msg)
    return re.sub(r"0x[0-9a-f]+|[0-9a-f]{12,}|\d+", "#", re.sub(r"/\S*/", "", m[1]))[:110] if m else re.sub(r":\d+$", "", place)


def host_package_id(pid, src):
    prefix = "path+file:///w/dww"
    if pid.startswith((prefix + "/", prefix + "#")):
        return "path+" + src.as_uri() + pid[len(prefix):]
    return pid


def test_alias(src, shared):
    # env!("CARGO_MANIFEST_DIR") survives inside a test executable, even
    # one queued before rollback. Point it at the same snapshot as the gate.
    return f"mount --bind {shlex.quote(str(src))} /w/dww && " if shared else ""


class View:
    """The batch's tree, executables and Solana programs as they are now, in hard links, mounted for a test over the paths
    the tests were compiled with. What replaces a file there afterwards makes a new one and leaves the link alone: git, rsync,
    cargo and sbf_build all do. For the light part only, whose loop is root and may mount."""

    def __init__(self, name):
        self.at, debug = GATE / "views" / name, GATE / "target/debug"
        shutil.rmtree(self.at, ignore_errors=True)
        for d in ("debug/deps", "debug/examples", "sbf"):
            (self.at / d).mkdir(parents=True)
        subprocess.run(["cp", "-al", GATE / "src", self.at / "src"], check=True)
        for x in debug.iterdir():                            # as what build scripts wrote (OUT_DIR), which a test may read
            if x.is_dir() and x.name not in ("deps", "examples", "incremental", ".fingerprint"):
                subprocess.run(["cp", "-al", x, self.at / "debug"], check=True)
        for d in ("", "deps", "examples"):
            for x in os.scandir(debug / d) if (debug / d).is_dir() else []:
                if x.is_file(follow_symlinks=False) and (not d or "." not in x.name):
                    os.link(x.path, self.at / "debug" / d / x.name)
        for x in (SBF / "current").glob("*.so"):
            os.link(x, self.at / "sbf" / x.name)

    def exe(self, x):
        """Where the snapshot has an executable, for a caller outside the mount."""
        x = Path(x)
        return str(self.at / "debug" / x.relative_to(GATE / "target/debug")) if x.is_relative_to(GATE / "target/debug") else str(x)

    def inside(self, cmd, cwd, shared=False):
        mount = (test_alias(self.at / "src", shared) + f"mount --bind {self.at}/src {GATE}/src && mount --bind {self.at}/debug {GATE}/target/debug && cd {shlex.quote(str(cwd))} "
                 '&& exec bash -c "$1"')
        return f"exec unshare -m bash -c {shlex.quote(mount)} _ {shlex.quote(cmd)}"

    def drop(self):
        shutil.rmtree(self.at, ignore_errors=True)


TREE_LOCK = threading.Lock()


def keep_tree(name, view=None):
    """A batch's tree, and the programs its tests start, for the gates it queues: they run hours later, beside batches of other commits, and a test reads
    its data when it runs. Until 2026-12-24 they read the tree of whatever batch had come since: a proof under keys of one commit was checked with
    those of the next. Hard links, as a View's; the Solana programs are kept beside the executables (queue)."""
    with TREE_LOCK:
        if not (TREES / name).exists():
            tree_of(name, view)


def tree_of(name, view):
    at, new = TREES / name, TREES / f"{name}.new"
    debug = view.at / "debug" if view else GATE / "target/debug"
    shutil.rmtree(new, ignore_errors=True)
    for d in ("build", "deps", "examples"):
        (new / "debug" / d).mkdir(parents=True)
    subprocess.run(["cp", "-al", (view.at if view else GATE) / "src", new / "src"], check=True)
    for d in ("", "examples"):
        for x in os.scandir(debug / d) if (debug / d).is_dir() else []:
            if x.is_file(follow_symlinks=False) and "." not in x.name and not re.search(r"-[0-9a-f]{16}$", x.name):
                os.link(x.path, new / "debug" / d / x.name)
    new.rename(at)


def drop_trees():
    """The trees that no queued or running gate is of any more."""
    used = {f.read_text() for f in HEAVY_BINS.glob("*/tree")}
    for t in TREES.glob("*"):
        if t.name not in used and time.time() - t.stat().st_mtime > 900:
            shutil.rmtree(t, ignore_errors=True)


def enter(tree, cmd, cwd, shared=False):
    """`cmd` with a kept tree mounted over the paths its executables were compiled with. hbox's loop is not root there: sudo mounts, and then the
    command is this user's again, with the environment it had."""
    debug = GATE / "target/debug"
    mounts = test_alias(tree / "src", shared) + " && ".join([f"mount --bind {tree}/src {GATE}/src"] + [f"mount --bind {debug}/{d} {tree}/debug/{d}" for d in ("build", "deps")]
                         + [f"mount --rbind {tree}/debug {debug}", f"cd {shlex.quote(str(cwd))}"])
    if LIGHT_PART:
        return f"exec unshare -m bash -c {shlex.quote(mounts + ' && exec bash -c "$1"')} _ {shlex.quote(cmd)}"
    mounts += f' && exec setpriv --reuid {os.getuid()} --regid {os.getgid()} --init-groups env -i "$@"'
    return f'mapfile -d "" E < <(env -0); exec sudo -n unshare -m bash -c {shlex.quote(mounts)} _ "${{E[@]}}" bash -c {shlex.quote(cmd)}'


def ran_of(text):
    """The tests that a run's output says ran, without the ignored ones; None when no test harness printed it."""
    if not re.search(r"^running \d+ tests?$", text, re.M):
        return None
    # Not anchored: a test may print without a newline before its line.
    return {m[1] for m in re.finditer(r"\btest (\S+)(?: - should panic)? \.\.\. ?(ignored\b)?", text) if not m[2]}


def unmet(filters, args, ran):
    """What a gate's line asks for that did not run: its filters that no test `ran` answers to (renamed, moved, deleted or ignored
    since), or any test at all. A green with such a filter would be a green of less than the line says."""
    miss = [f for f in filters.split() if not any(f == n if "--exact" in args.split() else f in n for n in ran)]
    return f"no test ran for: {' '.join(miss)}" if miss else "" if ran else "no test ran"


# {"ssh": its login, "at": the directory there that is this loop's, "gb": of all runs there together, "loops": how many at once, "threads": of each}.
# persvati's slice for all lanes has 41 GB.
AT_AWAY = {"ssh": "persvati", "at": "/home/ember/mdpool/dww-heavy", "gb": 36, "loops": 2, "threads": 8} | (json.loads((LOOP / "away.json").read_text()) if (LOOP / "away.json").exists() else {})
AWAY, AWAY_AT, AWAY_GB = AT_AWAY["ssh"], AT_AWAY["at"], AT_AWAY["gb"]
AWAY_LOST = [0.0]            # when it last did not answer
AWAY_OWN = {}                # what runs there: directory of HEAVY_BINS -> GB
AWAY_TREE = threading.Lock()   # held while a tree is sent
# A run there takes one of the machine's build slots, in turn with the lanes, and ends when this loop's connection does: its input is held open.
# Its last line says how it ended, what memory it took, and whether it was stopped for that.
AWAY_SH = r"""#!/bin/bash
exec 3<&0
SWARM_MEM_MAX=$2G ~/.local/bin/swarm-slot --lane integrator --limit $(($3 + 5)) bash -c '
timeout --foreground "$2m" bash "$1"; rc=$?; cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
printf "\n@@ %s %s %s\n" $rc "$(cat $cg/memory.peak)" "$(grep "^oom_kill " $cg/memory.events | cut -d" " -f2)"' _ "$1" "$3" 3<&- < /dev/null &
p=$!
( cat <&3 > /dev/null; kill -TERM $p ) 2> /dev/null &
w=$!
wait $p; rc=$?
kill $w 2> /dev/null
# Out of memory, systemd stops the whole group, with the line above unwritten. 124 and 75 are the slot's own: its time limit, and a full disk.
case $rc in 0|75|124) ;; *) printf "\n@@ 137 0 1\n" ;; esac
"""


class Lost(Exception):
    """A run on AWAY that came to no end of its own: no connection, no slot, no room."""


def away(cmd, inp=None, timeout=60):
    try:
        r = subprocess.run(["ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=10", "-o", "ServerAliveInterval=15", "-o", "ServerAliveCountMax=4", AWAY, cmd],
                           input=inp or "", capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        raise Lost(f"{cmd[:80]}: no answer in {timeout} s")
    if r.returncode:
        raise Lost(f"{cmd[:80]}: {r.stderr.strip()[-200:]}")
    return r.stdout


def to_away(*a):
    r = subprocess.run(["rsync", "-az", "--compress-choice=zstd", "--compress-level=1", "--timeout=300", *map(str, a)], capture_output=True, text=True)
    if r.returncode not in (0, 24):                  # 24: a file went away while it was sent
        raise Lost(f"rsync {a[-1]}: {r.stderr.strip()[-200:]}")


def run_gate(src, g, exes, mem, limit, lg, who, threads, sbf=SBF / "current", view=None, takes=None, at_once=None, on=None, tree=None, spare=None):
    env = {"RUST_TEST_THREADS": str(at_once or threads), "RAYON_NUM_THREADS": str(threads), "DSIG_THREADS": str(threads),
           "CARGO_MANIFEST_DIR": str(src / g["dir"]), "CARGO_PKG_NAME": g["name"], "RUST_BACKTRACE": "1",
           "CARGO_TARGET_DIR": str(GATE / "target")} | sbf_env(sbf)
    row = re.sub(r"/home/(ember/mdpool|hbox/lanes)/dww-integ/", f"{ROOT}/", in_tree(g["env"], src))
    row = row.replace(f"{SBF / 'current'}/", f"{sbf}/")
    env |= dict(x.split("=", 1) for x in shlex.split(row) if "=" in x)
    cmd = "rc=0; " + "".join(f"echo '==== {Path(e).name}'; {shlex.quote(e)} {' '.join(map(shlex.quote, g['filters'].split() + g['args'].split()))} || rc=$?; "
                             for e in exes) + "exit $rc"
    if g.get("cmd"):
        cmd = f"cd {shlex.quote(str(src / g['dir']))} && {g['cmd']}"
    if g.get("target") == "browser":
        # The browser worker’s slow queue retains both the source tree and this batch's SBF images.
        env |= {"BROWSER_TOOLS": str(ROOT / "tools/browser"), "BROWSER_STAGE": str(tree / "browser"),
                "SOURCE_REPO": str(GIT), "SOURCE_COMMIT": g["commit"], "CARGO_TARGET_DIR": str(GATE / "target/browser")}
    shared = g.get("shared_rust", False)
    if view:
        cmd = view.inside(cmd, src / g["dir"], shared)
    if tree and not on:
        cmd = enter(tree, cmd, src / g["dir"], shared)
    if spare:
        rc, s, pk, oom = spare.execute(g, env, cmd, limit, lg)
    elif on:                                         # a directory of AWAY_AT/run with the executables and Solana programs. A mount shows all at the paths of this machine
        # Each has a network of its own, loopback alone: two gates of the node's process tests took one port, and one was red for that.
        alias = f"--bind {AWAY_AT}/trees/{tree.name}/src /w/dww " if shared else ""
        go = (f"exec bwrap --unshare-pid --unshare-net --dev-bind / / --proc /proc --tmpfs /home --bind /home/ember /home/ember --dir {GATE} {alias}--bind {AWAY_AT}/trees/{tree.name}/src {GATE}/src --bind {AWAY_AT}/trees/{tree.name}/debug {GATE}/target/debug --bind {AWAY_AT}/run {HEAVY_BINS} "
              f"--bind {AWAY_AT}/admissions {ROOT}/admissions --die-with-parent --chdir {shlex.quote(str(src / g['dir']))} env TMPDIR={AWAY_AT}/tmp "
              + " ".join(shlex.quote(f"{k}={v}") for k, v in env.items()) + f" bash -c {shlex.quote(cmd)}\n")
        away(f"cat > {AWAY_AT}/run/{on}/go.sh", go)
        cmd = (f"ssh -o BatchMode=yes -o ServerAliveInterval=15 -o ServerAliveCountMax=8 {AWAY} bash {AWAY_AT}/away.sh {AWAY_AT}/run/{on}/go.sh {mem.rstrip('G')} {limit // 60} "
               "< <(sleep infinity)")
        _, s, _, _ = step(who, "gate", cmd, lg, "1G", limit + 3600, LOOP, {})
        end = re.findall(r"^@@ (\d+) (\d*) (\d*)$", lg.read_text(errors="replace"), re.M)
        if not end:
            raise Lost(f"no end of the run in {lg}")
        rc, pk, oom = int(end[-1][0]), int(end[-1][1] or 0) >> 20, end[-1][2] not in ("", "0") or end[-1][0] == "137"
    else:
        rc, s, pk, oom = step(who, "gate", cmd, lg, mem, limit, src / g["dir"], env, takes=takes)
    text = lg.read_text(errors="replace")
    st = "oom" if oom else "timeout" if rc == 124 else "red" if rc else "green"
    # A command can run a Rust fixture (the web build does). Its filters
    # name scripts and must be judged by its own runner, not by libtest.
    ran = None if g.get("cmd") else ran_of(text)
    if g.get("cmd") and st == "green" and not sum(map(int, re.findall(RUNNERS[g["target"]][1], text, re.M))):
        st = "no-test-matched"
    miss = unmet(g["filters"], g["args"], ran) if st == "green" and ran is not None else ""
    if miss:
        st = "no-test-matched"
    fails = list(dict.fromkeys(re.findall(RUNNERS[g["target"]][2] if g.get("cmd") else r"^test (\S+) \.\.\. FAILED", text, re.M)))
    note = miss or " ".join(fails[:4]) + (f" and {len(fails) - 4} more" if len(fails) > 4 else "")
    why = whys(text, src) if st != "green" else []
    if why:
        note += " [" + " ".join(filter(None, (why[0][1], why[0][2][:160]))) + "]"
    elif st != "green" and not PANIC.search(text):
        # Commands can also report a panic without a libtest thread prefix.
        p = re.search(r"panicked at ([^\n]+)\n([^\n]*)", text)
        if p:
            note += f" [{p[1].strip().removeprefix(str(src) + '/')} {p[2].strip()[:160]}]"
    return {"status": st, "secs": s, "peak": pk, "log": str(lg), "note": note.strip(), "why": why}



def lagging(g, res, behind):
    """A red that says only that an artifact is missing or is not the one the code pins, on artifacts older than the code, is no verdict yet. Nor is
    one of a gate whose row names artifacts, as the vault program that Lean writes, whose sources have changed since they were emitted (`waits`). That
    is so until an emission of the gate's commit or a later one is here: when it has left them as they were the red `stands` (confirm).
    It is named in the verdict, with since when, and is red as soon as it says so of the artifacts of its own commit."""
    if not behind or res["status"] != "red":
        return
    if g.get("waits") and not S["gates"].get(g["id"], {}).get("stands"):
        res.update(status="no-artifact-yet", waits=g["waits"], note=f"red with {g['waits'][0]} older than its sources. {res['note']}")
    elif g.get("absent") and any(re.search(r"No such file|NotFound", w[2]) for w in res.get("why") or []):
        res.update(status="no-artifact-yet", waits=g["absent"], note=f"red without {g['absent'][0]}, which no emission has written yet. {res['note']}")
    elif res.get("why") and all(re.search(r"SHA-256 mismatch|digest pin mismatch|is not the book the Lean sources define|artifacts/.*No such file", w[2]) for w in res["why"]):
        res["status"] = "no-artifact-yet"


def likely(gs):
    """MiB that one run of these gates will take: the most that the last run of one of them did."""
    return max([S["need"].get(g["id"], 0) if len(gs) == 1 else 0 for g in gs] + [S["gates"].get(g["id"], {}).get("took") or S["gates"].get(g["id"], {}).get("peak") or 0 for g in gs]) or 2300


def in_turn(work, one, workers, fits):
    """one((n, w)) for each w of `work`, by so many threads, each taking the first that fits now: a large one waiting for its memory does not
    hold what is small behind it. On hbox, after twelve have passed the first one, it is next, whatever fits. Not on forge, where a large one has room
    only when no build runs, and all stood still for it: there the small ones come to their end first. With nothing running it need not fit."""
    todo, pick, running, passed = list(enumerate(work)), threading.Lock(), [0], [0]

    def worker():
        while True:
            with pick:
                if not todo:
                    return
                k = next((k for k, (_, w) in enumerate(todo[:1] if passed[0] >= 12 and not FORGE else todo) if fits(w)), None if running[0] else 0)
                if k is not None:
                    item = todo.pop(k)
                    passed[0] = passed[0] + 1 if k else 0
                    running[0] += 1
            if k is None:
                time.sleep(1)
                continue
            try:
                one(item)
            except Exception:
                log("gate: " + traceback.format_exc()[-1500:])
            finally:
                with pick:
                    running[0] -= 1
    ts = [threading.Thread(target=worker, daemon=True) for _ in range(workers)]
    for x in ts:
        x.start()
    for x in ts:
        x.join()


def room_for(gs):
    gb = min(MEM_SUM, likely(gs) // 1024 + 1)
    if FORGE:
        with STARTING:
            if gb > SMALL_GB and ahead() or len(LIGHT) >= LIGHT_JOBS:
                return False
            if available_gb() - sum(x for at, x, _ in STARTED if time.time() - at < 30) < min(FORGE_HAS_GB, FORGE_LEAVE_GB + gb):
                return False
    return MEMORY.free >= gb


FIRST_NETWORK = "directory-settlement"


def every_batch(g):
    """These rows exercise settlement. Reusing a green or replacing a waiting run can hide
    an entire broken release. Their feature builds follow the same commit."""
    return not g.get("request") and (
        g.get("target") == "test:custody_live_batch"
        or g.get("lane") in (FIRST_NETWORK, "directory-l1-proof", "credential-door", "deployed-programs"))


def goes_slow(g):
    return not g.get("request") and (
        not LIGHT_PART or g["target"] == "browser" or g["class"] == "heavy"
        or not every_batch(g) and S["gates"].get(g["id"], {}).get("slow"))


def gate_order(x, commit, required=False, queued_at=0):
    """Use the revision we can actually run. A newer head alone cannot repair an old binary."""
    if x.get("status") == "red" and commit and x.get("commit") != commit:
        return (-1, x.get("ranat", 0))
    if required:
        return (0, queued_at)
    return (1 if not x or x.get("status") == "never-run" else 2, x.get("ranat", 0))


def light_order(gs, commit=None):
    rank = min(gate_order(S["gates"].get(g["id"], {}), commit, every_batch(g)) for g in gs)
    return (not any(g["lane"] == FIRST_NETWORK for g in gs), *rank, -len(gs))


def slow_order(x, first=()):
    j = x["queued"]
    rank = gate_order(x, j.get("commit"), every_batch(j), j.get("queued_at", 0))
    return (*rank, not any(word in x["line"] for word in first))


def needs_run(g, old, commit):
    """Changed inputs and explicit requests still count on a retry of the same commit."""
    if every_batch(g) or not old or old.get("exe") != g["sha"] or g.get("request"):
        return True
    if old["status"] == "red":
        return old["commit"] != commit
    return old["status"] != "green" and not old.get("queued")


def mergeable(g):
    return not every_batch(g) and len(g["exes"]) == 1 and not g.get("request") and set(g["args"].split()) <= {"--nocapture"}


def run_merged(src, gs, lg, who, view):
    """One run of one executable for all the gates `gs` that name tests of it, so that a test two lanes
    name runs once and setup the tests share is made once. Returns {gate id: result} for each gate all of
    whose tests came to an end; a gate missing there has to be run by itself. So does one with a failed test
    whose output is not there: the harness prints that after the last test, and a run killed before it has none."""
    g0 = gs[0]
    discover = [view.exe(g0["exes"][0]), "--list", "--format", "terse"]
    if g0.get("shared_rust"):
        discover = ["bash", "-c", view.inside(shlex.join(discover), src / g0["dir"], True)]
    names = subprocess.run(discover, cwd=src / g0["dir"], capture_output=True, text=True, timeout=120,
                           env=dict(os.environ, CARGO_MANIFEST_DIR=str(src / g0["dir"]))).stdout
    names = [l[:-6] for l in names.splitlines() if l.endswith(": test")]
    want = {g["id"]: {n for n in names if not g["filters"] or any(f in n for f in g["filters"].split())} for g in gs}
    filters = [] if any(not g["filters"] for g in gs) else sorted({f for g in gs for f in g["filters"].split()})
    # What these gates need, not what the hungriest of the executable's does: at 6 GB for each part of a library only one ran at a time.
    key, tries = "part " + sha(" ".join(sorted(g["id"] for g in gs))), []
    guess = likely(gs)
    with LOCK:
        for k in [k for k in S["need"] if k.startswith("part ")][:-1000]:
            del S["need"][k]

    def go(cap):
        """Four tests at once; two after the memory ran out, now or the last time, and on forge of an executable that once took over 3 GB."""
        tries.append(cap)
        few = len(tries) > 1 or S["need"].get(key, 0) >= MEM_SUM * 1024 * 3 // 4
        return run_gate(src, g0 | {"filters": " ".join(filters), "args": ""}, g0["exes"], cap, MERGED_S, lg, who, 2 if few else 4, view.at / "sbf", view,
                        at_once=2 if FORGE and max(S["large"].get(name, 0), guess) > 3 << 10 else None)
    name = f"{g0['name']} {g0['targets'][0]}"
    res = MEMORY.run(key, go, guess)
    with LOCK:
        S["large"][name] = max(S["large"].get(name, 0), guess, res["peak"] or 0)
    if res["status"] == "oom" and len(tries) == 1:       # it had all the memory at once: again, two at a time
        res = MEMORY.run(key, go, guess)
    text = lg.read_text(errors="replace")
    # Not anchored: a test may print without a newline before its line. A test that runs its own binary
    # again prints the child's line first; the last one counts.
    end = {m[1]: m[2] for m in re.finditer(r"\btest (\S+)(?: - should panic)? \.\.\. (ok|FAILED|ignored)\b", text)}
    long = set(re.findall(r"^test (\S+) has been running for over 60 seconds", text, re.M))
    said = {m[1]: m[2] for m in re.finditer(r"^---- (\S+) stdout ----\n(.*?)(?=^---- |^failures:|\Z)", text, re.M | re.S)}
    out = {}
    for g in gs:
        mine = want[g["id"]]
        # Its own test kept the run to its limit, or it stood behind one that did and has had no verdict for an hour: to the slow loop. Such a gate
        # was to run by itself after that, and by then the batch's time was up: 21 of them had no verdict for two hours, in five batches.
        was = S["gates"].get(g["id"], {})
        stale = was.get("status") not in ("green", "red") or time.time() - was.get("ranat", 0) > 3600
        if res["status"] == "timeout" and ((mine & long) - end.keys() or stale and not mine <= end.keys()):
            out[g["id"]] = {k: res[k] for k in ("status", "secs", "peak", "log")} | {"note": "", "why": []}
            continue
        if not mine <= end.keys() or any(end[n] == "FAILED" and n not in said for n in mine):
            continue
        bad = sorted(n for n in mine if end[n] == "FAILED")
        note = " ".join(bad[:4]) + (f" and {len(bad) - 4} more" if len(bad) > 4 else "")
        why = [w for n in bad for w in (whys(said.get(n, ""), src) or [[n, "", "no panic message"]])[:1]]
        p = next((m for n in bad if (m := re.search(r"panicked at ([^\n]+)\n([^\n]*)", said.get(n, "")))), None)
        if p:
            note += f" [{p[1].strip().removeprefix(str(src) + '/')} {p[2].strip()[:160]}]"
        miss = "" if bad else unmet(g["filters"], g["args"], {n for n in mine if end[n] != "ignored"})
        note = note or miss
        out[g["id"]] = {"status": "red" if bad else "no-test-matched" if miss else "green", "secs": res["secs"], "peak": res["peak"],
                        "log": str(lg), "note": note, "why": why, "long": bool(mine & long)}
    return out


def run_shared(src, gs, lg, who, view):
    """run_merged, in halves when the whole run does not fit in memory; the size that fitted is kept."""
    key = f"{gs[0]['name']} {gs[0]['targets'][0]} {gs[0]['env']}"
    size = S["fits"].get(key, len(gs))
    out = {}
    for n in range(0, len(gs), size):
        part = gs[n:n + size]
        if len(part) < 2:
            continue
        try:
            got = run_merged(src, part, lg.with_name(f"{lg.stem}-{n}{lg.suffix}"), who, view)
            if not got and len(part) > 3:
                S["fits"][key] = max(2, min(S["fits"].get(key, len(part)), len(part)) // 2)
                half = len(part) // 2
                for k, h in enumerate((part[:half], part[half:])):
                    got = got | run_merged(src, h, lg.with_name(f"{lg.stem}-{n}-{k}{lg.suffix}"), who, view)
        except TimeUp:                               # what has ended counts; the caller leaves the rest to the next batch
            return out
        out |= got
    return out


def never(g, c, bid):
    return {"line": g["line"], "lane": g["lane"], "status": "never-run", "commit": None, "since": c, "sincebatch": bid, "exe": None,
            "seq": 0, "secs": 0, "peak": 0, "note": "", "log": ""}


def older(g, commit, behind, outputs, swaps):
    """What a result of this gate at `commit` is not about: what was taken from an older commit among the things it reads.
    A green with such a remark is a green of that mixture and not of the commit, and is counted apart from the greens."""
    said = [f"{n}'s code of {at[:9]}" for n, at in sorted({(n, at) for (p, at), n in swaps.items() if under(p, g["closure"])})]
    if behind and (lean_exes(g["env"]) or any(under(o, g["closure"]) for o in outputs)):
        said.append(f"artifacts of {behind[:9]}")
    return ", ".join(said)


def vouch(x, g, commit, seq):
    """The gate's record x is green at `commit`. With the artifacts of that commit it is `sure`. With older ones it waits among the claims until an
    emission of that commit or a later one is here: when that wrote no file the gate reads, those it ran on were the commit's (confirm)."""
    if not g.get("older"):
        x["sure"], x["claims"] = [commit, time.time()], []
    elif g["older"].startswith("artifacts of"):          # and no code of another commit
        x["claims"] = (x.get("claims") or [])[-11:] + [[commit, seq, time.time()]]


def confirm(good):
    e, ct = S["emitted"], {}
    if not e:
        return

    def when(c):
        if c not in ct:
            ct[c] = int(git("show", "-s", "--format=%ct", c, ok=True).strip() or 1 << 60)      # one that is not here any more is after everything
        return ct[c]
    ensure(e["commit"])
    end, last = when(e["commit"]), {}
    with LOCK:
        for g in good:
            x, k = S["gates"].get(g["id"], {}), tuple(g["closure"])
            if x.get("waits") and when(x["commit"]) <= end and not any(n > x["seq"] and any(p == w or p.startswith(w.rstrip("/") + "/") for w in x["waits"]) for n, p in S["artlog"]):
                x.update(status="red", stands=True, waits=[])
            if not x.get("claims"):
                continue
            if k not in last:                            # the last time a file under the crate's directories was new
                last[k] = next((n for n, p in reversed(S["artlog"]) if under(p, k)), 0)
            ok = [y for y in x["claims"] if y[1] >= last[k] and when(y[0]) <= end]
            if ok:
                x["sure"] = [ok[-1][0], ok[-1][2]]
            x["claims"] = [y for y in x["claims"] if when(y[0]) > end]


CUT = ("oom", "timeout")     # a run with one of these did not come to an end of its own


def begins(gid, commit, cap):
    """A slow gate starts. What became of the start is kept beside the gate's last ended run, over a restart of this loop and
    over a row that leaves the gates file and comes back: a gate that was tried six times is not one that nobody has tried."""
    with LOCK:
        x = S["runs"].setdefault(gid, {"last": None, "cut": []})
        if x.get("now"):                             # the same run again with more, after its cap ended it
            x["cut"] = (x["cut"] + [[*x["now"][:2], f"out of memory at {x['now'][2]}"]])[-20:]
        x["now"] = [time.time(), commit, cap]


def ends(gid, commit, res):
    with LOCK:
        x = S["runs"].setdefault(gid, {"last": None, "cut": []})
        at, _, cap = x.pop("now", None) or [time.time(), commit, ""]
        if res["status"] in CUT:
            x["cut"] = (x["cut"] + [[at, commit, f"out of memory at {cap or 'its cap'}" if res["status"] == "oom" else f"out of time after {res['secs']} s"]])[-20:]
        else:
            x["last"], x["cut"] = {"status": res["status"], "commit": commit, "at": time.time(), "secs": res["secs"], "log": res["log"]}, []


def tried(x):
    """An entry of S["runs"] in words: the starts since the last run that ended, and that run."""
    n, last = {}, x["last"]
    for _, _, how in x["cut"]:
        n[how] = n.get(how, 0) + 1
    return "; ".join(([f"{len(x['cut'])} starts since {time.strftime('%m-%d %H:%M', time.localtime(x['cut'][0][0]))} came to no end ("
                       + ", ".join(f"{how}{f' {k} times' if k > 1 else ''}" for how, k in n.items()) + ")"] if x["cut"] else [])
                     + ([f"runs now with {x['now'][2]}"] if x.get("now") else [])
                     + [f"last ended {last['status']} at {last['commit'][:9]}, {time.strftime('%m-%d %H:%M', time.localtime(last['at']))}, {last['log']}" if last else "never ended"])


def record(g, res, commit, batch, exesha, seq, begun=None):
    with LOCK:
        if not g.get("request") and res["status"] in ("green", "red", *CUT):
            ends(g["id"], commit, res)
        old = S["gates"].get(g["id"], {})
        if begun and old.get("begun", 0) > begun:    # a later batch has judged it already
            return
        bad = res["status"] != "green"
        keep = bad and old.get("status", "green") != "green"
        S["gates"][g["id"]] = {"line": g["line"], "lane": g["lane"], "commit": commit, "batch": batch, "exe": exesha, "seq": seq,
                               "slow": old.get("slow", False), "queued": False, "took": res.get("peak") or old.get("took") or old.get("peak") or 0,      # known also while it does not compile
                               "since": old.get("since", commit) if keep else commit,
                               "sincebatch": old.get("sincebatch", batch) if keep else batch, "ranat": time.time(), "begun": begun or 0, "older": g.get("older", ""), **res}
        # A build error in this batch must neither cancel older runnable settlement
        # tests nor turn green when one of those finishes.
        if every_batch(g) and exesha is None:
            S["gates"][g["id"]].update(queued=old.get("queued", False), begun=time.time())
        if bad and old.get("stands"):
            S["gates"][g["id"]]["stands"] = True
        if not bad:
            S["gates"][g["id"]] |= {k: old[k] for k in ("sure", "claims") if old.get(k)}
            vouch(S["gates"][g["id"]], g, commit, seq)
        if g.get("request"):
            (LOOP / "replies").mkdir(exist_ok=True)
            (LOOP / "replies" / Path(g["request"]).name).write_text(json.dumps(
                {"lane": g["lane"], "ask": g["line"], "commit": commit, "older": g.get("older", ""), **res}))
            Path(g["request"]).unlink(missing_ok=True)
            S["gates"].pop(g["id"], None)


def network_build_error(g):
    """The names test opens a per-leg vault with no private pool. A previous
    program can still be on disk if this batch failed to build the vault."""
    if g["lane"] != FIRST_NETWORK:
        return None
    var = "SOLANA_SQUARED_SBF_SO"
    result = S["sbf"].get(var, {})
    if result.get("status") != "green" or not Path(sbf_env(SBF / "current")[var]).is_file():
        return dict(status="build-red", secs=0, peak=0, log=result.get("log", ""),
                    note=f"The batch did not build {var} for the names network")
    return None


def browser_programs(g):
    """A failed build may have left an older image at the same path."""
    if g["filters"].endswith(("demo-journeys.test.mjs", "stranger-proof-trade-walk.mjs", "frozen-network.mjs")):
        needs = ("SOLANA_SQUARED_SBF_SO", "DSIG_SOLANA_SBF_SO")
    elif g["filters"].endswith("frozen-escape-journey.mjs"):
        needs = ("DSIG_SOLANA_SBF_SO",)
    else:
        return ""
    for var in needs:
        if S["sbf"].get(var, {}).get("status") != "green":
            return f"waiting for the batch to build {var}"
    return ""


def browser_need():
    """Activate a worker by linking tools/browser to its tested Playwright installation.
    The browser cache can be beside the package or in the gate user's normal location."""
    at = ROOT / "tools/browser"
    if not (at / "node_modules/playwright/index.mjs").is_file():
        return f"no Playwright at {at}/node_modules/playwright/index.mjs"
    cache = at / "browsers"
    if not cache.is_dir():
        cache = Path.home() / ".cache/ms-playwright"
    manifest = at / "node_modules/playwright-core/browsers.json"
    try:
        revs = {b["name"]: b["revision"] for b in json.loads(manifest.read_text())["browsers"]}
    except (OSError, ValueError, KeyError, TypeError):
        return f"cannot read Playwright browser revisions from {manifest}"
    for name, binaries in (("chromium", ("chrome",)), ("chromium-headless-shell", ("chrome-headless-shell", "headless_shell"))):
        if name not in revs:
            return f"no {name} revision in {manifest}"
        directory = cache / f"{name.replace('-', '_')}-{revs[name]}"
        if not any(p.is_file() and os.access(p, os.X_OK) for binary in binaries for p in directory.glob(f"*/{binary}")):
            return f"no executable {name} in {directory}"
    return ""


def plain_heavy(g):
    """Heavy, and in need of nothing that only one machine has: a path outside the tree, a feature set, a tree or workspace of its own, a browser."""
    return g["class"] == "heavy" and not g.get("request") and "=/" not in g["env"] and not g["features"] and not on_gpu(g["line"]) \
        and g["target"] != "browser" and not g["crate"].startswith(("tree:", "path:"))


def share(g):
    return int(hashlib.sha256(g["id"].encode()).hexdigest(), 16) % 2


NEEDS_A_USER = {"dark-fhe-active"}          # it tests what a directory refuses, and the loop of the light gates is root's


def lent(g):
    """Every second plain one goes to the machine of the light gates. On 2026-12-27 some 210 stood in line on the box of the heavy ones at its load
    limit for hours, and the other was half idle. Check the destination's cap on every host. The light
    server has no away worker and only_away excludes oversized rows before their first run."""
    return (plain_heavy(g) and share(g) == 0 and g["crate"] not in NEEDS_A_USER
            and says(g["env"], 0) <= LIGHT_CAP_GB * 1024)


# Of the other half hbox takes these. The tests of the node and of the runtime stay on the box: with them a target is 100 GB, more than hbox's disk has.
HBOX_CRATES = {"panzk-ledger", "panzk-zkvm", "panzk-vm", "dsig-agg", "dark-pcg-custody", "dsig-realcrypto", "dsig-binfield"}


def for_hbox(g):
    """It needs hbox's memory, its GPU, data of its /tank, or for its build the shader compiler that is only there."""
    return g["class"] == "heavy" and not lent(g) or on_gpu(g["line"]) or len(on_tank(g["env"])) > len(lean_exes(g["env"])) or "vulkan" in g["features"]


def only_hbox(g):
    """Of what forge cannot run, what no other machine of ours can: it needs the GPU, or data of hbox's /tank. The drivers of the GPU's crates are there too."""
    data = [x for x in shlex.split(g["env"]) if "/tank/" in x and f"{LEAN}/src/" not in x]      # also a list of directories, of which another machine of ours has the second
    return on_gpu(g["line"]) or bool(data) or "vulkan" in g["features"] or (
        plain_heavy(g) and share(g) == 1 and g["crate"] in HBOX_CRATES and says(g["env"], 0) <= GPU_CAP_GB * 1024)


RED_S = 3600                 # what is built apart, and seldom, is built again this soon while a gate of it is not green


def not_green(gid):
    return S["gates"].get(gid, {}).get("status") not in ("green", "never-run", None)


def followups(gates, commit):
    """Build each settlement feature set separately on the commit of this batch.
    Keep the work in S["then"] across a graceful restart, ahead of age-based rotation."""
    features = sorted({f"{g['crate']} {g['features']}" for g in gates if g["features"] and every_batch(g)})
    required = [["settlement", commit, k] for k in features]
    return ["checks", *required, "alone", "features"] if LIGHT_PART else required


def due_set():
    """The feature set of this machine's gates that is longest due: FEATURES_S after its last build, or RED_S when one of its gates is
    not green, and then before all others: also before one that was never built."""
    sets = {}
    for g in gate_rows(GATE / "src"):
        if g.get("features") and not g.get("request") and for_hbox(g) != LIGHT_PART and not (BOX and only_hbox(g) or GPU and not only_hbox(g)):
            k = f"{g['crate']} {g['features']}"
            sets[k] = min(sets.get(k, FEATURES_S), RED_S if not_green(g["id"]) else FEATURES_S)
    late = {k: time.time() - S["wide"].get(k, 0) - wait for k, wait in sets.items()}
    k = max(sorted(late), key=lambda k: (late[k] > 0 and sets[k] == RED_S, late[k]), default=None)
    return k if k and late[k] > 0 else None


def rev():
    """When a stored artifact last changed."""
    return S["emitted"] and (S["emitted"].get("rev") or S["emitted"]["at"])


def lacks(commit, but=()):
    """What the commit declares in the artifact registry and the store does not have, those of jobs that failed too: a crate that reads one
    of these does not compile, and on hbox that is known only after a quarter of an hour of building. Not those of the jobs `but`."""
    jobs = parse_jobs(registries.at(GIT, commit, registries.ARTIFACTS), historical=True)
    return [o for job in jobs if job["name"] not in but for o in job["outputs"].split() if not (ARTS / o).exists()]


def whole(pick):
    """The newest commit with all of its declared artifacts in the store: `pick`, or the one they are of, or none."""
    if not lacks(pick):
        return pick
    # Allow missing files only for the named failed jobs: the live custody test, of a feature set, had no run for hours for two red recorders (2026-12-27).
    e = S["emitted"]
    red = {*S["emit"], *e.get("failed", ())} if e else set()
    if e:
        ensure(e["commit"])                      # hbox's mirror is shallow
    return e["commit"] if e and not lacks(e["commit"], red) else None


AIM = [None]                 # the commit that the light part would judge now


def needs_emission(diff):
    return diff is None or any(x.endswith(".lean") or registries.matches(x, registries.ARTIFACTS) for x in diff)


def aim(tip):
    """The commit whose light gates are to be judged: the one the stored artifacts are of, when Lean has changed since or `tip` declares files that are not
    here. Until 2026-12-26 it was always the tip, and 33 of 38 reds were of tests newer than their artifacts, which says nothing about main. When no
    emission has ended for LAG_S it is the tip all the same."""
    e = S["emitted"]
    if LIGHT_PART and e and e["commit"] != tip and time.time() - e["at"] < LAG_S:
        ensure(e["commit"])
        diff = changed(e["commit"], tip)
        if needs_emission(diff) or lacks(tip):
            tip = e["commit"]
    AIM[0] = tip
    return tip


def batch_loop():
    last, tested, first = S["batches"][-1]["commit"] if S["batches"] else None, None, True
    then = S["then"]                                 # what follows the last batch, over a restart too: three restarts in a row once cost the standalone workspaces their turn
    while True:
        try:
            if NEXT.exists():                        # a new version takes over once the tests of the last batch have ended
                doing("batch", "begins nothing: a new version of this loop takes over")
                time.sleep(5)
                continue
            # Always the newest commit; when its artifacts are not emitted yet, the last ones, and what fails
            # then is reported as such.
            pick = fetch()
            if (LIGHT_PART or GPU) and (LOOP / "emitted.json").exists():        # the relay brought the artifacts of the machine that emits
                S["emitted"] = json.loads((LOOP / "emitted.json").read_text())
            tip, pick = pick, aim(pick)
            reqs = list((LOOP / "requests").glob("*.json"))
            # While a batch's tests run, requests have builds of their own, and once more before the next batch, which needs what they build and
            # takes ten minutes more. Those that come then it takes with it, so that no number of them keeps main from being judged. (One for
            # a standalone workspace has its round beside the tests: its build has nothing in common with the batch's.)
            if reqs and (testing() or pick == last or not S["emitted"] or LIGHT_PART and first):
                first = testing()
                batch(tip, asked=True)
                continue
            # After the workspace's batch, beside its tests: the hourly checks. Then the standalone workspaces' batch.
            if then and then[0] == "checks":
                then.pop(0)
                if not (CHECKING[0] and CHECKING[0].is_alive()):      # minutes: in a thread, over a snapshot of its own
                    checkout(GATE / "src", pick)
                    CHECKING[0] = threading.Thread(target=checks_in, args=(pick, View("checks")), daemon=True)
                    CHECKING[0].start()
                continue
            if testing():
                doing("batch", "waiting for requests, or for the tests to end")
                TESTS[0].join(5)
                continue
            if then and isinstance(then[0], list):
                _, at, k = then[0]
                ensure(at)
                if batch(at, wide=k):
                    S["wide"][k] = time.time()
                    then.pop(0)
                continue
            if then and then[0] == "features":                   # one set after each batch
                then.pop(0)
                k = due_set()
                if k and batch(pick, wide=k):
                    S["wide"][k] = time.time()          # after it: one that a restart cut short, or that was left for a newer commit, is still due
                continue
            if then:
                then.pop(0)
                diff = changed(S["alone"], pick) if S["alone"] else None
                if time.time() - max((b["at"] for b in S["batches"] if b["id"].endswith("s")), default=0) > (RED_S if any(not_green(k) and x["line"].split("\t")[1].startswith("path:") for k, x in S["gates"].items()) else ALONE_S) and (diff is None or any(x.endswith((".rs", ".toml", ".lock")) for x in diff)) and batch(pick, alone=True):
                    S["alone"] = pick
                continue
            if S["emitted"] and rev() != tested:
                last, tested = None, rev()                       # new artifacts: the same commit again
            pinned = (LOOP / "pin").exists()     # one batch now, on the commit it names or, when it is empty, on the newest
            if pinned:
                pick, last = (LOOP / "pin").read_text().strip() or pick, None
                (LOOP / "pin").unlink()
            began = max((b["at"] for b in S["batches"] if not b.get("wide")), default=0)
            waits = not LIGHT_PART and not pinned and any(g.get("queued") for g in S["gates"].values()) and time.time() - began < WIDE_S
            if not LIGHT_PART and not pinned and (waits or pick == last):
                # Nothing new, or the heavy gates of the last batch still run: one feature set, the one longest without a build.
                k = due_set()
                at = whole(pick) if k else None
                if at:
                    ensure(at)
                    if batch(at, wide=k):
                        S["wide"][k] = time.time()
                    continue
            if waits:
                doing("batch", "idle: the heavy gates of the last batch still run")
                time.sleep(20)
                continue
            # A proof here takes a quarter of an hour and reads the artifacts: hbox builds the commit they are of, not one whose books are to come.
            if not LIGHT_PART and not pinned and S["emitted"] and pick and pick != last:
                e = S["emitted"]
                ensure(e["commit"])
                diff = changed(e["commit"], pick)
                if needs_emission(diff) or lacks(pick):
                    red = {*S["emit"], *e.get("failed", ())}          # a machine that does not emit knows them from the marker alone
                    # Failed jobs keep only their own readers from an answer: one red recorder had held back every heavy gate for an hour (2026-12-27).
                    if e["commit"] != last and not lacks(e["commit"], red):
                        pick = e["commit"]
                    elif time.time() - began < 3 * 3600:
                        doing("batch", f"waiting for the emission: the artifacts of {pick[:9]} are not there yet ({len(lacks(pick))} files missing, {len(red)} jobs failed in the last one)")
                        time.sleep(20)
                        continue
            if not pick or pick == last:
                doing("batch", "idle: main has not moved" if pick == tip else f"idle: no newer artifacts than those of {pick[:9]}")
                time.sleep(10)
                continue
            first = True
            if batch(pick):
                last = pick
        except Exception:
            log("batch: " + traceback.format_exc()[-2500:])
            doing("batch", "failed; see runner.log")
            time.sleep(60)


def batch(c, wide=None, asked=False, alone=False):
    try:
        return batch_of(c, wide, asked, alone)
    finally:
        BUSY.discard("the build")


def batch_of(c, wide, asked, alone):
    src, t0 = GATE / "src", time.time()
    bid = time.strftime("%m%d-%H%M%S" if asked else "%m%d-%H%M") + ("f" if wide else "r" if asked else "s" if alone else "")
    d = LOOP / "logs" / f"{bid}-{c[:9]}"
    d.mkdir(parents=True, exist_ok=True)
    t = {}
    doing("batch", f"checking out {c[:9]}")
    drop_trees()
    checkout(src, c)
    arts = S["emitted"]["commit"] if S["emitted"] else None
    unavailable = set((S["emitted"] or {}).get("failed", []))
    new = []
    if S["copied"] != rev():
        with stored(read=True):
            now = rev()
            new = copy_new(LOOP / "outputs", ARTS, src, S["copied"])
        S["copied"] = now
    for f in (ROOT / "first-copies").rglob("*") if (ROOT / "first-copies").is_dir() else []:
        to = f.relative_to(ROOT / "first-copies")
        if f.is_file() and not (ARTS / to).exists() and not ((src / to).exists() and file_sha(src / to) == file_sha(f)):
            (src / to).parent.mkdir(parents=True, exist_ok=True)
            (src / to).unlink(missing_ok=True)
            shutil.copyfile(f, src / to)
    behind = None                            # the artifacts' commit, when Lean changed since
    if arts and arts != c:
        ensure(arts)
        if needs_emission(changed(arts, c)):
            behind = arts
    if new:
        with LOCK:
            S["artseq"] += 1
            S["artlog"] = (S["artlog"] + [[S["artseq"], p] for p in new])[-20000:]
    t["checkout"] = time.time() - t0
    sbf_build(src, c, d)
    t["sbf"] = time.time() - t0 - sum(t.values())
    good, bad, rows = [], [], gate_rows(src, asked or not LIGHT_PART or c == S["head"])      # a lane asks about the tip
    S["rows"] = sum(1 for g in rows if not g.get("request"))
    for g in rows:
        if g.get("bad"):
            bad.append((g, g["bad"]))
            continue
        try:
            good.append(resolve(src, c, g))
        except Exception as x:
            bad.append((g, str(x).strip("'\"")[:300]))
    ids = {g["id"] for g in good} | {g["id"] for g, _ in bad}
    with LOCK:
        for k in [k for k in S["gates"] if k not in ids]:
            del S["gates"][k]
    for g, why in bad if LIGHT_PART else []:
        record(g, {"status": "bad-row", "note": why, "log": "", "secs": 0, "peak": 0}, c, bid, None, 0)
    # A feature set rebuilds its crate and dependencies in a separate batch.
    # Schedule settlement features every time and the others by age.
    # hbox takes what needs its memory, its GPU or its /tank; forge the rest.
    away = set(json.loads((LOOP / "extra.json").read_text())) if (LOOP / "extra.json").exists() else set(S["elsewhere"])
    # A browser can be on either side of the pool. Only enable the tools link on the
    # chosen worker. The light loop keeps a waiting record if no worker has it.
    browsers = [g for g in good if g["target"] == "browser"]
    good = [g for g in good if g["target"] != "browser"]
    missing_browser = browser_need() if browsers else ""
    big = [g for g in good if (for_hbox(g) or g["id"] in away) and not g.get("request")]
    good = [g for g in good if g not in big] if LIGHT_PART else [g for g in big if not (BOX and only_hbox(g) or GPU and not only_hbox(g))]
    if LIGHT_PART or not missing_browser:
        good.extend(browsers)
    with LOCK:
        mine = {g["id"] for g in good} | {g["id"] for g, _ in bad if LIGHT_PART}
        for k in [k for k in S["gates"] if k not in mine]:
            del S["gates"][k]
        for g in good:                       # in the verdict from the start, whenever its feature set is built
            if g["features"] and not g.get("request"):
                S["gates"].setdefault(g["id"], never(g, c, bid))
    confirm(good)
    crates = {g["crate"] for g in good if g["manifest"] == "Cargo.toml" and not g.get("request")}
    following = None if wide or alone or asked else followups(good, c)
    good = [g for g in good if g.get("request")] if asked else [
        g for g in good if (not (wide or alone or g["crate"].startswith("path:")) if g.get("request") else (f"{g['crate']} {g['features']}" if g["features"] else None) == wide
                            and (not LIGHT_PART or g["crate"].startswith("path:") == alone))]
    swaps, ws = {}, Workspace.of(src, "Cargo.toml", c)
    if time.time() - S.get("cleared", 0) > 1200:
        S["cleared"] = time.time()
        doing("batch", "measuring what this loop holds, and clearing what is gone")
        keep_small(ws)
    rnd = 0
    while True:
        HOLDS[0] = not LIGHT_PART and not wide
        if HOLDS[0]:
            BUSY.add("the build")
        BUILDING.set()
        try:
            exe, err, libs, compiled = build(src, c, good, d, crates, ws, rnd == 2)
        finally:
            BUILDING.clear()
        if rnd == 2 or not libs:
            break
        tip = fetch() if asked else aim(fetch())     # what a lane asked is of the tip, and is never left for the older commit that the batches judge
        moved = changed(c, tip) if tip != c else []
        # A required feature build is tied to a specific batch. Report its compile
        # failure there even when a newer commit has changed the failing library.
        if not (wide and any(map(every_batch, good))) and any(under(p, ws.closure(n)) for n in libs if n in ws.member for p in moved or []):
            log(f"batch {bid} {c[:9]}: left for {tip[:9]}, which changes {', '.join(sorted(libs))}, not compiling here")
            return
        healed = heal(src, c, libs, ws, d, rnd, swaps)
        for f in d.glob("build-*"):
            f.rename(d / f"round{rnd}-{f.name}")
        rnd = rnd + 1 if healed else 2
    with LOCK:
        for n, i in ws.member.items():
            if i in compiled and n not in libs and not any(k.startswith(n + "|lib") for k in S["broken"]) and not any(under(p, [ws.dir(i)]) for p, _ in swaps):
                S["good"][n] = c
    t["build"] = time.time() - t0 - sum(t.values())
    # What has to run: gates whose executable changed, or whose data did (files in the crate's
    # directories that are not Rust or Lean, artifacts, SBF programs), or that never ran.
    run, seq, shas = [], S["artseq"], {}
    outputs = [o for j in art_jobs(src) for o in j["outputs"].split()] if behind else []
    moved = changed(arts, c) or [] if behind else []
    absent = [o for o in outputs if not (src / o).exists()]          # declared by this commit, and not emitted yet
    aged = {o for j in art_jobs(src) for o in j["outputs"].split() if any(under(p, lean_deps(src, j["dir"])) and p.endswith(".lean") for p in moved)} if behind else set()
    for g in good:
        if g["target"] == "browser":
            # Never replace a queued, coherent run with a mixture while waiting for the next emission.
            reason = missing_browser
            if not reason and says(g["line"], 0) > MEM_SUM << 10:
                reason = f"browser gate needs more than this worker's {MEM_SUM} GB limit"
            if not reason and arts != c:
                reason = "waiting for the batch of the emitted artifacts"
            elif not reason and swaps:
                reason = "waiting for a batch without source substitutions"
            if not reason:
                reason = browser_programs(g)
            if reason:
                with LOCK:
                    old = S["gates"].setdefault(g["id"], never(g, c, bid))
                    if not old.get("queued") and old["status"] == "never-run":
                        old["note"] = reason
                continue
        if error := network_build_error(g):
            record(g, error, c, bid, None, 0)
            continue
        ks = [(g["pid"], g["features"]) + tuple(x) for x in g["targets"]]
        miss = [k for k in ks if k not in exe]
        if miss:
            e = err.get(miss[0], {"log": "", "note": "not built"})
            lag = arts != c and re.search(r"couldn't read .*No such file", e["note"])      # its emitter ran at an older commit
            record(g, {"status": "no-artifact-yet" if lag else "build-red", "secs": 0, "peak": 0, **e}, c, bid, None, 0)
            continue
        g["exes"] = [exe[k] for k in ks]
        with LOCK:                                   # the error it had is gone, and it has no other result yet
            x = S["gates"].get(g["id"], {})
            if x.get("status") == "build-red":
                x.update(status="compiles-again", why=[], log="", note=f"compiles again since {bid}, and has not run yet")
        g["older"] = older(g, c, behind, outputs, swaps)
        named = {os.path.normpath(os.path.join(g["dir"], v.split("=", 1)[1])) for v in shlex.split(g["env"]) if "=" in v}
        g["absent"] = [o for o in absent if under(o.rstrip("/"), g["closure"])][:9]
        # A crate whose tests run a Solana program that Lean writes has it in its own directory, and names it nowhere.
        g["waits"] = sorted(o for o in aged if o in named or o.endswith(".so") and under(o, [g["dir"]]) or g.get("cmd") and under(o.rstrip("/"), g["closure"]))
        lack = [n for p, n in lean_exes(g["env"])
                if lean_exe_path(p, n) in unavailable or LIGHT_PART and not (src / lean_exe_path(p, n)).is_file()]
        if lack:
            record(g, {"status": "no-artifact-yet", "secs": 0, "peak": 0, "log": "", "note": f"the artifacts here, of {(arts or 'no commit')[:9]}, have no Lean program {', '.join(lack)}: the next emission of a commit with this gate brings it"}, c, bid, None, 0)
            continue
        used = g["exes"] + [x for x in (in_tree(x, src) for x in on_tank(g["env"])) if Path(x).is_file()]
        for x in used:
            if x not in shas:
                shas[x] = file_sha(x)
        g["bins"] = sha("".join(shas[x] for x in g["exes"]))              # what the slow loop finds again in its hard links; `sha` has the Lean programs of the row too
        g["sha"] = sha("".join(shas[x] for x in used) + ("".join(oid(c, x) for x in g["closure"]) if g.get("cmd") else ""))
        old = S["gates"].get(g["id"])
        stale = needs_run(g, old, c)
        if not stale:
            diff = changed(old["commit"], c)
            stale = (diff is None or g["target"] in READS_ALL_RUST and any(
                p.endswith(".rs") or registries.matches(p, registries.ARTIFACTS) for p in diff) or any(
                under(p, g["closure"]) and (g.get("cmd") or not re.search(r"\.(rs|lean|md)$|Cargo\.toml$", p)) for p in diff))
        if not stale:
            art = {p for n, p in S["artlog"] if n > old["seq"]}
            sb = any(p.startswith("sbf:") for p in art) and any(re.search(r'[A-Z]_SO\b', Path(x).read_text(errors="replace")) for x in g["sources"])
            stale = sb or any(under(p, g["closure"]) for p in art)
        if stale:
            run.append(g)
        elif not old.get("queued"):
            with LOCK:
                old["commit"], old["seq"], old["older"] = c, seq, g["older"]
                if old["status"] == "green":
                    inputs = "command and tracked trees" if g.get("cmd") else "executable and tracked inputs"
                    old["skipped"] = f"skipped in {bid}, unchanged {inputs} (last run {old.get('batch', '?')})"
                    vouch(old, g, c, seq)
    slow = [g for g in run if goes_slow(g)]
    asks = [g for g in run if g.get("request")]
    light = [g for g in run if g not in slow and g not in asks]
    light.sort(key=lambda g: (S["gates"].get(g["id"], {}).get("status") == "green",
                              -S["gates"].get(g["id"], {}).get("secs", 60)))
    if slow:
        keep_tree(f"{bid}-{c[:9]}")
    with LOCK:
        for g in slow:
            S["gates"].setdefault(g["id"], never(g, c, bid))
            S["gates"][g["id"]]["queued"] = queue(g, c, bid, seq, behind)
            if g["target"] == "browser" and S["gates"][g["id"]]["status"] == "never-run":
                S["gates"][g["id"]]["note"] = ""
    # Only now may the slow gates go on: the build has replaced what they had queued.
    BUSY.discard("the build")
    save()
    if asks:
        # From hard links, each in a thread: a request may name a test of many minutes, and the batches go on beside it.
        runs, seen = [], View(f"{bid}-asked")
        for g in asks:
            with LOCK:
                j = queue(g, c, bid, seq, behind) | {"request": g["request"], "known": g.get("known", 0)}
                RUNNING.add(j["own"])
            Path(g["request"]).replace(Path(g["request"]).with_suffix(".taken"))
            runs.append(threading.Thread(target=answer, args=(j, d / f"request-{len(runs)}-{g['name']}.log", seen), daemon=True))
            runs[-1].start()
        threading.Thread(target=lambda: ([x.join() for x in runs], seen.drop()), daemon=True).start()
        log(f"requests {bid} {c[:9]}: {len(runs)} started after {round(time.time() - t0)}s")
    if asked:
        save()
        return True
    # The light gates run in a view, in a thread of their own, which ends the batch: the loop builds for requests meanwhile.
    if LIGHT_PART and not wide and not alone:             # what is read of the sources alone, once, where the newest commit is
        doing("batch", f"checking the spec locks and the generated files of {c[:9]}")
        past = history()
        reads = {"lean spec lock": ("spec lock", "python3 scripts/check_lean_spec_lock.py --check", "spec-lock", "1G"),
                 "tests in no gate": ("census", f"python3 scripts/gate_census.py --json > {d}/census.json", "census", "1G"),
                 "generated files": ("check-artifacts", f"GIT_DIR={GIT} python3 scripts/check-artifacts {c}", "check-artifacts", "1G")} \
            | {name: (prog, f"GIT_DIR={past} python3 scripts/{prog}.py {c}", prog, "3G")
               for name, prog in (("names cited across Lean and Rust", "check_cited_names"), ("names declared twice in a Lean library", "check_lean_names"), ("what the Manual cites", "check_manual_sources"), ("documentation", "check_docs"))}
        with cf.ThreadPoolExecutor(1 if FORGE else len(reads)) as ex:
            got = {n: ex.submit(check, prog, cmd, c, src, d / f"{lg}.log", "batch", {}, gb) for n, (prog, cmd, lg, gb) in reads.items()}
            note({n: f.result() for n, f in got.items()}, c)
        try:
            S["census"] = {n: {"tests": x["tests"], "ignored": x["ignored"], "unreached": len(x["unreached"])}
                           for n, x in json.loads((d / "census.json").read_text())["crates"].items() if x["tests"]}
        except (OSError, ValueError, KeyError):          # the step above is red then, and names its log
            pass
        S["findings"] = dict(Counter(l.split("\t")[-1].partition(":")[0].partition(" [")[0] for f in (src / "scripts/lean_known_findings").glob("*.tsv") for l in f.read_text().splitlines()))
    together, single = {}, []
    for g in light:
        together.setdefault((g["sha"], g["env"]), []).append(g) if mergeable(g) else single.append([g])
    # A shared invocation takes the priority of the first gate it can answer.
    # One executable's gates in parts of PART beside each other: the largest has some four hundred tests, and a run does four at once.
    parts = [gs[n::-(-len(gs) // PART)] for gs in together.values() for n in range(-(-len(gs) // PART))]
    work = sorted(parts + single, key=lambda gs: light_order(gs, c))
    left, dropped, view, begun = [len(light)], [0], View(bid) if light else None, [time.time()]
    most = max(BATCH_S, t["build"])

    def over():
        """The batch's time is up and the newest commit is waiting, or a new version of this loop: a green gate that has not run leads the next batch. One
        that is not green has five minutes more, and then goes to the slow loop: it is never left without a run (queue_up)."""
        return LIGHT_PART and not asked and time.time() - begun[0] > most + 300 * getattr(PRESSING, "on", False) and (AIM[0] != c or NEXT.exists())

    def queue_up(gs):
        """Of gates whose turn did not come, those that are not green, to the slow loop. On 2026-12-24 twenty-two that a repaired crate had kept from
        compiling were built in six batches in a row, and stood as not compiled for three hours."""
        bad = [g for g in gs if S["gates"].get(g["id"], {}).get("status") != "green"]
        if bad:
            keep_tree(f"{bid}-{c[:9]}", view)
        with LOCK:
            for g in bad:
                S["gates"].setdefault(g["id"], never(g, c, bid))["queued"] = queue(g, c, bid, seq, behind, view)
            left[0] -= len(gs)
            dropped[0] += len(gs) - len(bad)

    def pressing(gs):
        return any(S["gates"].get(g["id"], {}).get("status") != "green" for g in gs)

    def one(i_gs):
        i, gs = i_gs
        got = {}
        required = any(map(every_batch, gs))
        PRESSING.required = required
        PRESSING.on = required or pressing(gs)
        if not required and over():
            queue_up(gs)
            return
        if len(gs) > 1:
            got = run_shared(src, gs, d / f"run-{i:03d}-{Path(gs[0]['exes'][0]).name}.log", "tests", view)
        for n, g in enumerate(gs):
            res = got.get(g["id"])
            try:                             # one by one takes minutes; the newest commit's batch goes first
                # localnet_up waits up to 360s for the directory and prints the nodes' logs on failure.
                limit = BATCH_S if g["lane"] == FIRST_NETWORK else LIGHT_S
                res = res or (required or not over()) and MEMORY.run(
                    g["id"], lambda cap: run_gate(src, g, g["exes"], cap, limit, d / f"gate-{i:03d}-{n}-{g['name']}.log", "tests", 4, view.at / "sbf", view),
                    says(g["line"], 2300) if required else 2300)
            except Exception as error:
                if isinstance(error, TimeUp) and not required:
                    queue_up([g])
                    continue
                if not required:
                    raise
                log("settlement: " + traceback.format_exc()[-1500:])
                res = dict(status="red", secs=0, peak=0, note=f"worker error: {error}"[:240],
                           log=str(LOOP / "runner.log"), why=[])
            if not res:
                queue_up([g])
                continue
            if not required and res["status"] in CUT and not g.get("request") and not (LIGHT_PART and res["status"] == "oom"):
                keep_tree(f"{bid}-{c[:9]}", view)
            long = res.pop("long", False) or res["status"] in ("oom", "timeout") or (g["id"] not in got and res["secs"] > SLOW_S)
            with LOCK:
                if not required and res["status"] == "oom" and LIGHT_PART and not g.get("request"):      # hbox has the memory
                    S["elsewhere"].append(g["id"])
                    S["gates"].pop(g["id"], None)
                    left[0] -= 1
                    continue
                if long and not required:
                    S["gates"].setdefault(g["id"], never(g, c, bid))["slow"] = True
                if not required and res["status"] in CUT and not g.get("request"):
                    ends(g["id"], c, res)
                    S["gates"][g["id"]]["queued"] = queue(g, c, bid, seq, behind, view)
                else:
                    if g["older"]:
                        res["note"] = f"WITH {g['older']}, and the rest of {c[:9]}. " + res["note"]
                    if behind and res["status"] != "green":
                        res["behind"] = behind
                        lagging(g, res, behind)
                    record(g, res, c, bid, g["sha"], seq, t0)
                tests.required.discard(g["id"])
                left[0] -= 1
            save(every=15)                   # who reads the state has each result while the batch still runs
            doing("tests", f"testing {c[:9]}: {left[0]} of {len(light)} light gates to go, in {len(work)} runs")

    def finish():
        doing("tests", f"testing {c[:9]}: {len(light)} light gates in {len(work)} runs")
        try:
            # When its time is up, one() leaves what it is given to the next batch: that needs no memory.
            in_turn(work, one, 4 * LIGHT_JOBS if FORGE else LIGHT_JOBS, lambda gs: gs[0]["lane"] == FIRST_NETWORK or over() or FORGE and pressing(gs) and len(LIGHT) < LIGHT_JOBS or room_for(gs))
        finally:
            view and view.drop()
        t["tests"] = time.time() - t0 - sum(t.values())
        with LOCK:
            S["batches"] = (S["batches"] + [{"id": bid, "commit": c, "arts": arts, "at": time.time(), "secs": round(time.time() - t0),
                                             "stages": {k: round(v) for k, v in t.items()}, "ran": len(light), "runs": len(work), "slow": len(slow), "wide": wide or alone, "dropped": dropped[0],
                                             "red": sum(1 for g in light if S["gates"].get(g["id"], {}).get("status") not in ("green", None)),
                                             "swaps": [[p, g_, n] for (p, g_), n in swaps.items()], "dir": str(d)}])[-300:]
        log(f"batch {bid} {c[:9]}: {round(time.time() - t0)}s {t} light {len(light)} slow {len(slow)} swaps {len(swaps)}")
        save()
        doing("tests", "idle")
    tests = threading.Thread(target=finish, daemon=True)
    tests.left, tests.over = left, over
    tests.required = {g["id"] for g in light if every_batch(g)}
    if following is not None:
        S["then"][:] = following
    TESTS[0] = tests
    tests.start()
    return True


def checks_in(c, view):
    try:
        cargo_checks(c, "checks", view)
    except Exception:
        log("checks: " + traceback.format_exc()[-1500:])
    finally:
        view.drop()
        doing("checks", "idle")


CHECKING = [None]            # the thread of the hourly checks
TESTS = [None]               # the thread that tests the last batch


STRAGGLERS = 4               # so few gates left do not hold the next batch: they end in the snapshot they began in


def testing():
    t = TESTS[0]
    return bool(t and t.is_alive() and (t.left[0] > STRAGGLERS or t.required))


RUNNING = set()              # directories of HEAVY_BINS in use
BEGUN = []                   # when a slow gate began, the GB it is known to need, and its directory in RUNNING until it has ended


def queue(g, c, bid, seq, behind=None, view=None):
    """What the slow loop needs to run a gate later: its description and hard links to its executables and
    to the Solana programs of the same commit, which stay as they are when the next batch replaces the
    names in the target and in sbf/current. LOCK is held."""
    old = S["gates"].get(g["id"], {}).get("queued")
    # A cold page can span several batches. Once one browser gate has
    # begun building it, let the waiting siblings use it too. A gate already
    # running can queue a new revision, which settled() retains separately.
    if g.get("target") == "browser" and old and old["own"] not in RUNNING and (TREES / old["tree"] / "browser").is_dir():
        return old
    required = every_batch(g)
    own = f"{g['id']}-{g['sha']}"
    if required:
        # Even identical test executables can launch different node binaries or read
        # different programs. Keep each batch's links until that run has ended.
        own += f"-{bid}-{time.time_ns()}"
    if not required and old and old.get("own") and old["own"] != own and old["own"] not in RUNNING:
        shutil.rmtree(HEAVY_BINS / old["own"], ignore_errors=True)
    if own not in RUNNING:                           # else its directory stays what it runs with; settled() then drops this entry, whose executable is the same
        (HEAVY_BINS / own).mkdir(parents=True, exist_ok=True)
        for x in g["exes"]:
            to = HEAVY_BINS / own / Path(x).name
            if not to.exists():
                os.link(view.exe(x) if view else x, to)
        shutil.rmtree(HEAVY_BINS / own / "sbf", ignore_errors=True)
        (HEAVY_BINS / own / "sbf").mkdir()
        for x in (view.at / "sbf" if view else SBF / "current").glob("*.so"):
            os.link(x, HEAVY_BINS / own / "sbf" / x.name)
        (HEAVY_BINS / own / "tree").write_text(f"{bid}-{c[:9]}")
    job = {"tree": f"{bid}-{c[:9]}"} | {k: g[k] for k in ("exes", "sha", "dir", "name", "env", "filters", "args", "lane", "line", "id")} | {k: g.get(k, "") for k in ("crate", "target", "cmd", "bins", "shared_rust")} | {"commit": c, "batch": bid, "seq": seq, "own": own, "behind": behind, "waits": g.get("waits", []), "absent": g.get("absent", []), "older": g.get("older", "")}
    if required:
        job["queued_at"] = time.time()
        if old:
            old.setdefault("following", []).append(job)
            return old
    return job


def pending(g):
    head = g.get("queued")
    return [head, *head.get("following", [])] if head else []


def after_run(now, j):
    jobs = [q for q in pending(now) if q["own"] != j["own"]]
    if not jobs:
        return False
    head, *rest = jobs
    if rest:
        head["following"] = rest
    return head


def may_name(rq, f):
    """Whether a request names tests of the gate whose line has the fields `f`."""
    want, has = rq["filters"].split(), [] if f[4] == "-" else f[4].split()
    return f[1:3] == [rq["crate"], rq["target"]] and (not want or not has or any(a in b or b in a for a in want for b in has))


def asked_gb(rq, rows):
    """GB a request is likely to take: the most that a gate took whose tests it may name, here or on hbox (`known`, which the Mac writes in it);
    4 when one of the gates file's `rows` that it may name is heavy and has run nowhere; or else 3."""
    most = rq.get("known") or 0

    def same(f):
        return may_name(rq, f)
    for x in S["gates"].values():
        if same(x["line"].split("\t")):
            most = max(most, x.get("peak") or 0)
    if not rq.get("known") and any(same(r["line"].split("\t")) and r.get("class") == "heavy" for r in rows if not r.get("request") and not r.get("bad")):
        most = max(most, 4 << 10)
    return -(-most // 1024) or 3


def answer(j, lg, view):
    """Run one request, queued as `j`, and leave its reply."""
    exes = [str(HEAVY_BINS / j["own"] / Path(x).name) for x in j["exes"]]
    try:
        # Beside the sum of the batch's runs (MEMORY): it neither waits for them nor they for it. The slice bounds both.
        res = run_gate(GATE / "src", j, exes, f"{ASKED_GB if FORGE else MEM_SUM}G", HEAVY_S // 6, lg, "requests", 4, HEAVY_BINS / j["own"] / "sbf", view,
                       asked_gb(j, gate_rows(GATE / "src", asked=False)))
        if j["behind"] and res["status"] != "green":
            res["note"] = f"(on artifacts of {j['behind'][:9]}) " + res["note"]
    except Exception:
        log("request: " + traceback.format_exc()[-1500:])
        res = {"status": "not run", "secs": 0, "peak": 0, "log": str(lg), "note": "the loop failed; see its runner.log"}
    record(j, res, j["commit"], j["batch"], j["sha"], j["seq"])
    Path(j["request"]).with_suffix(".taken").unlink(missing_ok=True)
    shutil.rmtree(HEAVY_BINS / j["own"], ignore_errors=True)
    with LOCK:
        RUNNING.discard(j["own"])
    if not list((LOOP / "requests").glob("*.taken")):
        doing("requests", "idle")


def on_gpu(line):
    return "DSIG_VULKAN_REQUIRE_GPU=1" in line


def on_tank(env):
    """The variables that are paths of hbox's /tank. A list of directories that has another beside it is read where it is found."""
    return [m[1] for m in (re.fullmatch(r"[^=]+=(/tank/[^:]+)", x) for x in shlex.split(env)) if m]


def lean_exes(env):
    """Those of them that are programs of the loop's Lean tree, as (project, executable)."""
    of = re.compile(re.escape(f"{LEAN}/src/") + r"(.+)/\.lake/build/bin/([\w-]+)")
    return [(m[1], m[2]) for m in map(of.fullmatch, on_tank(env)) if m]


def lean_exe_path(proj, name):
    return f"{proj}/.lake/build/bin/{name}"


def gate_lean_exes(src, light=False):
    """The (project, executable) pairs of the loop's Lean tree that gates run, or that forge's gates run: `emit` builds them
    with the emitters, so that a batch of a commit has the commit's, and stores those of forge with the artifacts."""
    return sorted({x for g in gate_rows(src) if not g.get("bad") and not (light and for_hbox(g)) for x in lean_exes(g["env"])})


def in_tree(env, src):
    """A gate's environment, or a path of it, on this machine: forge has the programs of the loop's Lean tree at the same place in the batch's."""
    return env.replace(f"{LEAN}/src/", f"{src}/") if LIGHT_PART else env


NEXT = LOOP / "next.py"      # a version of this file that waits to take over


WANT = {"until": 0, "gid": None, "begun": time.time()}


def claim(gid, gb):
    """On hbox the check desk starts at 15 to 24 GB available and a heavy proof at 33 or more, so the desk always came first and proofs waited
    for hours. When no slow gate has begun for 20 minutes, the first in the line claims what it needs for at most 15: the desk leaves that much
    alone (scripts/check.py, claimed()). Then half an hour goes by before the next claim. LOCK is not held."""
    now = time.time()
    with LOCK:
        if now < WANT["until"] + 1800 or now - max(WANT["begun"], BEGUN[-1][0] if BEGUN else 0) < 1200:
            return
        WANT.update(until=now + 900, gid=gid)
        (LOOP / "wants.new").write_text(json.dumps({"gb": gb, "until": now + 900, "gate": S["gates"][gid]["line"]}))
        (LOOP / "wants.new").replace(LOOP / "wants.json")
    log(f"claims {gb} GB for {S['gates'][gid]['line'].replace(chr(9), ' ')[:110]}")


def settled(gid, j, res):
    """A slow gate has come to its end: its result, and what a newer build has queued of it meanwhile."""
    shutil.rmtree(HEAVY_BINS / j["own"], ignore_errors=True)
    with LOCK:
        RUNNING.discard(j["own"])
        now = S["gates"].get(gid)
        if now is not None:
            newer = after_run(now, j)
            if j.get("behind") and res["status"] != "green":
                res["behind"] = j["behind"]
                lagging(j, res, j["behind"])
            # Pending settlement jobs from before queued_at predate any new build result.
            begun = j.get("queued_at", 1 if every_batch(j) else None)
            record(j, res, j["commit"], j["batch"], j["sha"], j["seq"], begun)
            S["gates"][gid].update(queued=newer, ranat=time.time())
    save()


def says(line, guess):
    """MiB that a slow gate which has not run is likely to take: what its row says (GATE_GB=28 in the column of variables), or the guess. Without that a
    gate of 27 GB was stopped at 12, and again at 24, and its first verdict took a day."""
    m = re.search(r"\bGATE_GB=(\d+)", line)
    return int(m[1]) * 1024 if m else guess


# Temporary workers. The extra lease on the large worker is shared by both roles.
def spare_candidate(x, need, cap=32):
    j = x.get("queued")
    if not j or not j.get("exes") or j.get("cmd") or j.get("request") or every_batch(j):
        return False
    g = row(j["line"], j["id"])
    # run_gate rewrites these to the snapshot in job/sbf. All other absolute paths stay home.
    g["env"] = re.sub(r"=/home/(?:ember/mdpool|hbox/lanes)/dww-integ/sbf/current/[-.\w]+\.so(?=\s|$)", "=snapshot", g["env"])
    return (g["class"] in ("heavy", "light") and plain_heavy(g | {"class": "heavy"})
            and g["crate"] not in NEEDS_A_USER and "/tank/" not in g["line"]
            and max(need, x.get("peak") or 0, says(g["env"], 0)) <= cap * 1024)


def spare_pick(retry, now, cap=32):
    """Called under LOCK. A job whose older executable is in use stays put."""
    ready = [(*slow_order(x), k)
             for k, x in S["gates"].items() if x.get("queued") and retry.get(k, 0) <= now
             and not any(r.startswith(k + "-") for r in RUNNING) and spare_candidate(x, S["need"].get(k, 0), cap)]
    return S["gates"][min(ready)[-1]]["queued"] if ready else None


class Spare:
    def __init__(self, box, host):
        self.name = f"dregg-burst-{box}"
        self.at = f"/srv/ws/dww/lanes/integ-spare-{box}/.lb/spare"
        self.host = host
        self.shared = box == 7
        self.cap = 160 if self.shared else 32
        self.ssh = (["sudo", "-n"] if BOX else []) + [
            "ssh", "-i", "/root/.ssh/pool", "-o", "BatchMode=yes", "-o", "StrictHostKeyChecking=yes",
            "-o", "ConnectTimeout=8", "-o", "ServerAliveInterval=10", "-o", "ServerAliveCountMax=3"]

        if self.shared and (LOOP / "spare7.hosts").is_file():
            self.ssh += ["-o", f"UserKnownHostsFile={LOOP / 'spare7.hosts'}"]

    @contextlib.contextmanager
    def claim(self):
        """One SSH session holds the writer lock across probe, transfers and execution."""
        if not self.shared:
            yield
            return
        role = "primary" if BOX else "fallback"
        with subprocess.Popen([*self.ssh, self.host, "python3", "-I", f"{self.at}/worker.py", role],
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE) as writer:
            try:
                if writer.stdout.readline() != b"ready\n":
                    raise Lost("worker reserved or unavailable")
                yield
            finally:
                writer.stdin.close()

    def call(self, data, timeout=20):
        r = subprocess.run([*self.ssh, self.host, "python3", "-I", f"{self.at}/worker.py", "relay"],
                           input=json.dumps(data).encode(), capture_output=True, timeout=timeout)
        head, sep, out = r.stdout.partition(b"\n")
        if r.returncode or not sep:
            raise Lost(f"no reply from {self.name} {r.stderr[-200:]!r}")
        answer = json.loads(head)
        if answer.get("retry"):
            raise Lost(answer["retry"])
        return answer, out

    def send(self, tree, j, previous):
        # The mirror is private to this worker. --delete keeps the files
        # visible to a gate exactly those in the batch, including removals.
        def sync(args, target):
            r = subprocess.run(["rsync", "-azc", "--no-owner", "--no-group", "--timeout=90",
                                "--compress-choice=zstd", "--compress-level=1", "-e", shlex.join(self.ssh),
                                *args, f"{self.host}:{self.at}/{target}"], capture_output=True, timeout=600)
            if r.returncode:
                raise Lost(f"snapshot transfer failed {r.returncode}: {r.stderr[-180:]!r}")

        if previous != tree.name:
            for part in ("src", "debug"):
                sync(["--delete", f"{tree / part}/"], f"{part}/")
            sync(["--update", ROOT / "admissions"], "")
        sync(["--delete", f"{HEAVY_BINS / j['own']}/"], "job/")

    def execute(self, j, env, cmd, limit, lg):
        answer, out = self.call(dict(root=str(ROOT), own=j["own"], tree=j["tree"], shared=j.get("shared_rust"),
                                     exes=[Path(x).name for x in j["exes"]], bins=j.get("bins") or j["sha"],
                                     env=env, cmd=cmd, limit=limit), timeout=limit + 60)
        lg.write_bytes(out)
        if answer["rc"] == 0 and not re.search(rb"^test result: ok\. [1-9]\d* passed", out, re.M):
            raise Lost("missing test summary")
        return answer["rc"], answer["secs"], answer["peak"], False


def spare_loop(shared=False):
    who = "spare7" if shared else "spare"
    config = LOOP / f"{who}.json"
    if not config.is_file():
        return
    opts = json.loads(config.read_text())
    dest = Spare(7 if shared else 3 if BOX else 1, opts["ssh"])
    retry = {}
    while config.exists() and time.time() < opts["until"] and not NEXT.exists():
        taken = None
        pause = 10
        lease = contextlib.ExitStack()
        try:
            with LOCK:
                j = spare_pick(retry, time.time(), dest.cap)
            if not j:
                doing(who, f"{dest.name} idle")
                time.sleep(20)
                continue
            lease.enter_context(dest.claim())
            gid = j["id"]
            need = max(S["need"].get(gid, 0), says(j["line"], 0), S["gates"].get(gid, {}).get("peak") or 0)
            info, _ = dest.call({"probe": j["tree"], "root": str(ROOT), "need": need})
            with LOCK:
                if NEXT.exists() or j is not S["gates"].get(gid, {}).get("queued") or any(r.startswith(gid + "-") for r in RUNNING):
                    continue
                taken = j["own"]
                RUNNING.add(taken)
                AWAY_OWN[taken] = 0
            here = HEAVY_BINS / taken
            exes = [str(here / Path(x).name) for x in j["exes"]]
            if sha("".join(map(file_sha, exes))) != (j.get("bins") or j["sha"]):
                raise Lost("local binary changed")
            doing(who, f"to {dest.name} {j['batch']} {j['line'].replace(chr(9), ' ')[:120]}")
            dest.send(TREES / j["tree"], j, info["tree"])
            if NEXT.exists() or not config.exists() or time.time() >= opts["until"]:
                return
            lg = LOOP / "logs/slow" / f"{time.strftime('%m%d-%H%M%S')}-{j['name']}-{gid[:6]}-{dest.name}.log"
            heavy = j["line"].split("\t")[5] == "heavy"
            begins(gid, j["commit"], f"{dest.cap}G on {dest.name}")
            log(f"spare start {dest.name} {gid} {j['tree']} {j['lane']} {j['crate']} {j['filters'][:100]}")
            save()
            res = run_gate(GATE / "src", j, exes, f"{dest.cap}G", HEAVY_S if heavy else HEAVY_S // 2, lg, who,
                           8 if heavy else 4, here / "sbf", spare=dest)
            # A machine-specific failure must be reproduced at home.
            if res["status"] != "green":
                raise Lost(f"{res['status']} on spare, retry at home {lg}")
            with LOCK:
                settled(gid, j, res | {"on": dest.name})
                AWAY_OWN.pop(taken, None)
                taken = None
            log(f"spare green {dest.name} {gid} {j['tree']} {j['lane']} {j['crate']} {res['secs']}s {lg}")
            pause = 0
        except Exception as exc:
            if taken:
                retry[gid] = time.time() + (180 if str(exc) in ("pool queue", "load") else 3600)
                log(f"spare retry {dest.name} {gid} {str(exc)[:300]}")
            doing(who, f"{dest.name} waiting: {str(exc)[:120]}")
        finally:
            lease.close()
            if taken:
                with LOCK:
                    AWAY_OWN.pop(taken, None)
                    if taken in RUNNING:
                        RUNNING.remove(taken)
                        run = S["runs"].get(gid, {})
                        attempt = run.pop("now", None)
                        if attempt:
                            run["cut"] = (run["cut"] + [[*attempt[:2], "returned from spare worker"]])[-20:]
        time.sleep(pause)
    doing(who, f"{dest.name} lease ended")


def for_away(gid):
    """A slow gate that another machine can run: without the GPU and without data of hbox's /tank, of crates whose tests start no program but the
    workspace's own, which go there with the tree. Where the other machine is no larger than persvati, only what is of class heavy."""
    f = S["gates"][gid]["line"].split("\t")
    return (f[1] in ("panzk-zkvm", "panzk-programs", "panzk-tibe", "panzk-contracts", "panzk-samasika", "panzk-notes", "panzk-ledger", "panzk-orders", "panzk-vm", "panzk-sequencing", "solana-squared-web", "solana-squared-book", "solana-squared-prover-market", "solana-squared-rehearsal", "solana-squared-runtime", "solana-squared-node", "dreggference-sdk", "dreggference-node") or f[1].startswith("dsig-")) and (f[5] == "heavy" or AWAY_GB > MEM_SUM) and "vulkan" not in f[3] \
        and not on_gpu(S["gates"][gid]["line"]) and "/tank/" not in f[6] and gid not in S["home"]


def only_away(gid):
    """It is not for this machine's slow loops: its row says that it needs more than any run may have here, or the other machine is larger and has
    answered for the last quarter of an hour. Both once took from the same line, and a proof held five of hbox's cores beside an idle place there."""
    return says(S["gates"][gid]["line"], 0) > MEM_SUM << 10 or not FORGE and AWAY_GB > MEM_SUM and ROLE == "" and time.time() - AWAY_LOST[0] > 900 and for_away(gid)


def away_loop(who):
    """Use the local ordering for jobs that fit AWAY. Recheck machine-specific failures here."""
    while True:
        gid = j = None
        try:
            if NEXT.exists():
                doing(who, "begins nothing: a new version of this loop takes over when the gates that run have ended")
                time.sleep(20)
                continue
            first = [x for x in (LOOP / "first").read_text().splitlines() if x.strip()] if (LOOP / "first").exists() else []

            def own(k):
                """GB it may have: a third more than it needed, or where that is not known 24, and no more than half of what there is."""
                need = max(S["gates"][k].get("peak") or 0, S["need"].get(k, 0)) or says(S["gates"][k]["line"], 0)
                return min(AWAY_GB, need * 4 // 3072 + 1 if need else min(AWAY_GB // 2, 24))
            with LOCK:
                q = sorted((*slow_order(S["gates"][k], first), -own(k), k) for k in S["gates"]
                           if S["gates"][k].get("queued") and for_away(k) and not any(r.startswith(f"{k}-") for r in RUNNING))
                room = AWAY_GB - sum(AWAY_OWN.values())
                gid = next((x[-1] for x in q if own(x[-1]) <= room), None)
                if gid:
                    j, gb = S["gates"][gid]["queued"], own(gid)
                    RUNNING.add(j["own"])
                    AWAY_OWN[j["own"]] = gb
            if not gid:
                doing(who, f"waiting: {room} GB of {AWAY_GB} to give on {AWAY}, {len(q)} in the queue" if q else "idle")
                time.sleep(20)
                continue
            what = j["line"].replace("\t", " ")[:130]
            doing(who, f"to {AWAY}: {what}")
            here, there = HEAVY_BINS / j["own"], f"{AWAY_AT}/run/{j['own']}"
            away(f"mkdir -p {AWAY_AT}/{{trees,run,bins,tmp,admissions}} {there}/sbf && cat > {AWAY_AT}/away.sh", AWAY_SH)
            tree = TREES / j["tree"]
            with AWAY_TREE:                          # what differs from the last one sent, over a slow link; the rest are hard links there too
                if tree.name not in S["sent"]:
                    used = {f.read_text() for f in HEAVY_BINS.glob("*/tree")}
                    gone = [t for t in S["sent"][:-1] if t not in used]
                    away(f"mkdir -p {AWAY_AT}/trees/{tree.name} && cd {AWAY_AT}/trees && rm -rf {' '.join(gone) or '-'}", timeout=300)
                    for d in ("src", "debug"):
                        to_away("--delete", "--exclude", "/target", "--exclude", ".lake", *([f"--link-dest={AWAY_AT}/trees/{S['sent'][-1]}/{d}/"] if S["sent"] else []),
                                f"{tree}/{d}/", f"{AWAY}:{AWAY_AT}/trees/{tree.name}/{d}/")
                    S["sent"] = [t for t in S["sent"] if t not in gone] + [tree.name]
            to_away("--update", f"{ROOT}/admissions/", f"{AWAY}:{AWAY_AT}/admissions/")
            for x in j["exes"]:                      # one executable is of many gates, and is sent once
                n = Path(x).name
                at = f"{AWAY_AT}/bins/{file_sha(here / n)}"
                away(f"mkdir -p {at}")
                to_away(here / n, f"{AWAY}:{at}/{n}")
                away(f"ln -f {at}/{n} {there}/{n} && touch {at}")
            to_away(f"{here}/sbf/", f"{AWAY}:{there}/sbf/")
            away(f"find {AWAY_AT}/bins {AWAY_AT}/tmp -mindepth 1 -maxdepth 1 -mtime +0 -exec rm -rf {{}} +")
            doing(who, f"on {AWAY} with {gb} GB: {what} ({len(q)} in the queue)")
            lg = LOOP / "logs/slow" / f"{time.strftime('%m%d-%H%M%S')}-{j['name']}-{gid[:6]}-away.log"
            begins(gid, j["commit"], f"{gb}G on {AWAY}")
            save()
            res = run_gate(GATE / "src", j, [str(here / Path(x).name) for x in j["exes"]], f"{gb}G", HEAVY_S, lg, who, AT_AWAY["threads"], here / "sbf", on=j["own"], tree=tree)
            with contextlib.suppress(Lost):
                to_away("--update", f"{AWAY}:{AWAY_AT}/admissions/", f"{ROOT}/admissions/")
            if res["status"] == "oom":               # with more the next time, and here when it had all there is
                ends(gid, j["commit"], res)
                with LOCK:
                    S["need"][gid] = min(max(MEM_SUM, AWAY_GB), gb * 2) * 1024
                    if gb >= AWAY_GB:
                        S["home"].append(gid)
            elif res["status"] == "red" and re.search(r"No such file|not found|SIGILL|Illegal instruction|Permission denied|vulkan", lg.read_text(errors="replace")):
                log(f"{AWAY}: {what} is red there in a way that may be the machine's, so it runs here: {lg}")
                with LOCK:
                    ends(gid, j["commit"], res | {"status": "timeout"})
                    S["home"].append(gid)
            else:
                if res["status"] in ("green", "red") and res["peak"]:
                    with LOCK:                       # an estimate from a run that was stopped once kept 29 GB for a test of 0.3
                        S["need"][gid] = max(res["peak"], 300)
                settled(gid, j, res | {"on": AWAY})
        except Lost as x:
            log(f"{AWAY}: {x}")
            if "no end of the run" not in str(x):        # else it answers, and that one run was lost
                AWAY_LOST[0] = time.time()
            with LOCK:
                now = S["runs"].get(gid, {}).pop("now", None)
                if now:
                    S["runs"][gid]["cut"] = (S["runs"][gid]["cut"] + [[*now[:2], f"{AWAY} was lost"]])[-20:]
                    if sum(how.endswith("was lost") for _, _, how in S["runs"][gid]["cut"]) > 1:
                        S["home"].append(gid)
            doing(who, f"{AWAY} does not answer, or gave no end: {str(x)[:150]}")
            time.sleep(120)
        except Exception:
            log(f"{who}: " + traceback.format_exc()[-1500:])
            time.sleep(60)
        finally:
            if j:
                with LOCK:
                    RUNNING.discard(j["own"])
                    AWAY_OWN.pop(j["own"], None)
                with contextlib.suppress(Lost):
                    away(f"rm -rf {AWAY_AT}/run/{j['own']}")


def crowded(beside, heavy, load=None, cpus=None, begun=None):
    """On the servers that the pool, the desk and this loop share: nothing is begun beside what runs while the load is over 0.85 of the threads
    (30 to 45 on 48 is what these machines are to stand at), and heavy gates begin twenty seconds apart, for the load shows a new one late.
    With nothing of ours running one gate begins at any load."""
    if not (BOX or LIGHT_BOX) or not beside:
        return False
    load, cpus = os.getloadavg()[0] if load is None else load, cpus or os.cpu_count()
    last = max((x[0] for x in (BEGUN if begun is None else begun)), default=0)
    return load > 0.85 * cpus or heavy and time.time() - last < 20


def slow_fits(q, own, room, now):
    """Give a waiting settlement room to start before smaller jobs refill it.
    After five minutes, reserve ten minutes in each quarter hour. Leave a
    window for other tests if this host never regains the requested space."""
    ordered = sorted(q)
    ordinary, queued_at, *_ = ordered[0]
    if not ordinary and queued_at and (now - queued_at) % 900 >= 300 and now >= queued_at:
        ordered = ordered[:1]
    return [x for x in ordered if own(x[-1]) <= room]


def slow_loop(who, heavy):
    """Runs queued gates: those of class heavy, or the others. Each worker has one at a time; what the workers of a machine run beside
    each other fits its memory (MEMORY). Lines of loop/first break ties between rows with equal priority."""
    while True:
        taken = None
        try:
            if NEXT.exists():
                doing(who, "begins nothing: a new version of this loop takes over when the gates that run have ended")
                time.sleep(20)
                continue
            first = [x for x in (LOOP / "first").read_text().splitlines() if x.strip()] if (LOOP / "first").exists() else []
            with LOCK:                               # not one that still runs from an older build
                q = [(*slow_order(S["gates"][k], first), k) for k in S["gates"] if S["gates"][k].get("queued")
                     and not any(r.startswith(f"{k}-") for r in RUNNING) and not only_away(k) and (S["gates"][k]["line"].split("\t")[5:6] == ["heavy"] and not on_gpu(S["gates"][k]["line"])) == heavy]
                # Do not park the other slow workers on the same build lock. Once the page exists,
                # its callers can run alongside the network journey.
                if any("\tbrowser\t" in g["line"] and any(r.startswith(k + "-") for r in RUNNING)
                       for k, g in S["gates"].items()):
                    q = [item for item in q if "\tbrowser\t" not in S["gates"][item[-1]]["line"]
                         or (TREES / S["gates"][item[-1]]["queued"]["tree"] / "browser/site").is_dir()]
            if not q:
                doing(who, "idle")
                time.sleep(20)
                continue
            # On hbox, whose guard ends compilers when a tenth of the memory is left, the first gate in the line that fits: it leaves 12 GB
            # for that, and beside another gate the room of an emission too while one runs. What the gates begun in the last minutes will
            # take is not taken yet.
            beside, avail = len(RUNNING - AWAY_OWN.keys()), 999 if FORGE else available_gb()
            if crowded(beside, heavy):
                doing(who, f"waiting: load {os.getloadavg()[0]:.0f} ({len(q)} in the queue)")
                time.sleep(15)
                continue
            spare = 12 + (EMIT_GB if beside and EMITTING.is_set() else 0) + (EMIT_GB if BUILDING.is_set() else 0) + sum(gb for at, gb, one in BEGUN if time.time() - at < 300 and one in RUNNING)

            def own(k):
                return (max(S["gates"].get(k, {}).get("peak", 0), S["need"].get(k, 0)) or says(S["gates"].get(k, {}).get("line", ""), HEAVY_GUESS)) // 1024 + 1
            now = time.time()
            if now < WANT["until"]:                  # what gathers now is for one gate
                fits = [x for x in q if x[-1] == WANT["gid"] and own(x[-1]) + spare <= avail]
            else:
                fits = slow_fits(q, own, avail - spare, now)
            if not fits and not FORGE and "the build" not in BUSY and now >= WANT["until"]:
                claim(min(q)[-1], own(min(q)[-1]) + spare)
            if "the build" in BUSY or not fits:
                doing(who, f"waiting for {'the build' if 'the build' in BUSY else 'memory'} ({avail} GB available, {own(min(q)[-1]) + spare} wanted by the first of {len(q)} in the queue)")
                time.sleep(10)
                continue
            gid = fits[0][-1]
            own_gb = own(gid)
            with LOCK:
                j = S["gates"].get(gid, {}).get("queued")
                if not j or j["own"] in RUNNING or not FORGE and len(RUNNING - AWAY_OWN.keys()) != beside:         # another worker took one meanwhile
                    continue
                RUNNING.add(j["own"])
                taken = j["own"]
                BEGUN[:] = BEGUN[-20:] + [(time.time(), own_gb, j["own"])]
                if WANT["gid"] == gid and time.time() < WANT["until"]:
                    WANT["until"] = time.time()
                    (LOOP / "wants.json").unlink(missing_ok=True)
            PRESSING.on = S["gates"].get(gid, {}).get("status") != "green"
            exes = [str(HEAVY_BINS / j["own"] / Path(x).name) for x in j["exes"]]
            if not j.get("cmd") and (not all(map(os.path.exists, exes)) or sha("".join(map(file_sha, exes))) != (j.get("bins") or j["sha"])):
                with LOCK:
                    RUNNING.discard(j["own"])
                    current = S["gates"].get(gid)
                    if current:
                        current.update(queued=after_run(current, j), exe=None, note="its executable was replaced; the next batch queues it again")
                continue
            doing(who, f"{j['line'].replace(chr(9), ' ')[:140]} ({len(q)} in the queue)")
            lg = LOOP / "logs/slow" / f"{time.strftime('%m%d-%H%M%S')}-{j['name']}-{gid[:6]}.log"
            def go(cap):
                begins(gid, j["commit"], cap)
                save()
                return run_gate(GATE / "src", j, exes, cap, HEAVY_S if heavy or j.get("target") == "browser" else HEAVY_S // 2, lg, who, 6 if heavy else 4, HEAVY_BINS / j["own"] / "sbf",
                                takes=min(FORGE_SLOW_GB, S["gates"].get(gid, {}).get("peak", 0) // 1024 + 1) if FORGE else None, tree=TREES / j["tree"])
            res = go(f"{FORGE_SLOW_GB}G") if FORGE else MEMORY.run(gid, go, says(j["line"], HEAVY_GUESS if heavy else 2300))
            if LIGHT_PART and res["status"] == "oom" and not every_batch(j) and j.get("target") != "browser":  # the other worker may have no browser
                ends(gid, j["commit"], res)
                shutil.rmtree(HEAVY_BINS / j["own"], ignore_errors=True)
                with LOCK:
                    RUNNING.discard(j["own"])
                    S["elsewhere"].append(gid)
                    S["gates"].pop(gid, None)
                save()
                continue
            if not FORGE and res["status"] == "oom" and res["peak"] < MEM_SUM * 1000 and S["need"].get(gid, 0) < MEM_SUM * 1024:
                ends(gid, j["commit"], res)
                with LOCK:                               # it stays queued, with what it needs now known better
                    RUNNING.discard(j["own"])
                    S["gates"][gid]["ranat"] = time.time()
                save()
                continue
            settled(gid, j, res)
        except Exception:
            # An exception after selection must not strand this gate or block a
            # graceful restart. Only release the job this worker actually took.
            with LOCK:
                if taken is not None and taken in RUNNING:
                    RUNNING.remove(taken)
                    run = S["runs"].get(gid, {})
                    attempt = run.pop("now", None)
                    if attempt:
                        run["cut"] = (run["cut"] + [[*attempt[:2], "worker error, see runner.log"]])[-20:]
            log("slow: " + traceback.format_exc()[-1500:])
            time.sleep(30)


# ---------------------------------------------------------------------------------------------
# The verdict
# ---------------------------------------------------------------------------------------------
def owner(who):
    """The lane named as a red's fixer, and whether it has ended: the name of one that has made a red look owned that nobody had."""
    try:
        os.kill(int((HOME / f".svm-xbus/fable-lanes/{who}.pid").read_text()), 0)
    except ProcessLookupError:
        return f"none yet ({who} has ended)"
    except (OSError, ValueError):                    # a note, or a lane started another way
        pass
    return who


def repo():
    """The loop's mirror, or on the Mac the checkout this file lies in."""
    return GIT if GIT.is_dir() else HERE.parent


def repo_git(*a):
    r = subprocess.run(["git", "-C", str(repo()), *a], capture_output=True, text=True, timeout=120)
    return r.stdout if r.returncode in (0, 1) else ""


COVER = {}


def cannot_run(rev):
    """The rows `#cannot-run` of a commit's gate list, of tests that are in no gate because no machine of ours can run them, with the reason."""
    if rev not in COVER:
        try:
            rows = registries.at(repo(), rev, registries.GATES).splitlines()
        except subprocess.CalledProcessError:       # the Mac may not yet have fetched the loop's tip
            return []
        if not rows:
            return []
        COVER.clear()
        COVER[rev] = [l.split("\t")[1:] for l in rows if l.startswith("#cannot-run\t")]
    return COVER[rev]


def census_lines(got):
    """What no gate reaches (scripts/gate_census.py), for the verdict: a green one says nothing about these."""
    if not got:
        return []
    n = {c: x["unreached"] for c, x in got.items() if x["unreached"]}
    return [f"Tests in no gate: {sum(n.values())} of {sum(x['tests'] for x in got.values())}, and {sum(x['ignored'] for x in got.values())} ignored that no gate asks for (scripts/gate_census.py <crate> names them). "
            + ", ".join(f"{c} {k} of {got[c]['tests']}" for c, k in sorted(n.items(), key=lambda x: -x[1])[:25]) + (f", and {len(n) - 25} crates with fewer" if len(n) > 25 else "")]


def findings_line(got):
    """What the audit of statements found and somebody listed (scripts/lean_known_findings): a green audit says only that there is no other."""
    said = [("to prove", "premises that a theorem of ours has to give and none does"), ("trust", "that trust something outside"), ("cited", "that a paper proves"), ("vacuous", "statements that say nothing yet"), ("unread", "that nobody has read")]
    return [f"Findings of the statement audit that are listed and not repaired: {', '.join(f'{got[w]} {what}' for w, what in said if got.get(w))} (scripts/lean_known_findings)."] if got else []


MUTANTS_STALE_S = 48 * 3600
MUTANTS_MAX_LINES = 10


def _mut_int(val):
    if isinstance(val, bool):
        return 0
    try:
        return max(0, int(val))
    except (TypeError, ValueError, OverflowError):
        return 0


def _mut_ts(val):
    """Parse a Unix timestamp in seconds (accepting milliseconds > 1e11); return None if invalid."""
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        return None
    try:
        v = float(val)
    except OverflowError:
        return None
    if v != v or v in (float("inf"), float("-inf")) or v <= 0:
        return None
    return v / 1000.0 if v > 1e11 else v


def _mut_clean(val, limit=160):
    s = " ".join(str(val if val is not None else "").split())
    return s[:limit]


def read_mutants(path=None):
    """Read the Mac-side mutant sweep summary if present. Never raises or shells out."""
    p = Path(path) if path is not None else (ST / "mutants.json")
    label = "~/.dww-xbus/integrator/mutants.json" if path is None else str(p)
    try:
        text = p.read_text()
        mtime = p.stat().st_mtime
    except FileNotFoundError:
        return {"missing": True, "label": label}
    except Exception:
        return {"error": True, "label": label}
    try:
        return _parse_mutants(json.loads(text), mtime, label)
    except Exception:
        return {"error": True, "label": label}


def _parse_mutants(raw, mtime, label):
    if isinstance(raw, list):
        raw_areas = raw
    elif isinstance(raw, dict):
        raw_areas = raw.get("areas", [raw])
    else:
        return {"error": True, "label": label}
    if not isinstance(raw_areas, list) or not all(isinstance(s, dict) for s in raw_areas):
        return {"error": True, "label": label}
    top_at = _mut_ts(raw.get("at")) if isinstance(raw, dict) else None
    top_commit = _mut_clean(raw.get("commit", ""), 64) if isinstance(raw, dict) else ""
    best_at, best_commit = None, ""
    summaries = []
    for s in raw_areas:
        s_at = _mut_ts(s.get("at"))
        s_commit = _mut_clean(s.get("commit", ""), 64)
        if s_at is not None and (best_at is None or s_at >= best_at):
            best_at = s_at
            best_commit = s_commit
        raw_res = s.get("results")
        res = []
        if isinstance(raw_res, list):
            for r in raw_res:
                if not isinstance(r, dict):
                    continue
                res.append({
                    "id": _mut_clean(r.get("id", "?"), 32) or "?",
                    "sev": _mut_clean(r.get("sev", "?"), 16) or "?",
                    "status": _mut_clean(r.get("status", ""), 32),
                    "path": _mut_clean(r.get("path", "?"), 120) or "?",
                    "line": _mut_clean(r.get("line", "?"), 16) or "?",
                    "fn": _mut_clean(r.get("fn", "?"), 64) or "?",
                    "impact": _mut_clean(r.get("impact", ""), 160),
                })
        entry = {
            "area": _mut_clean(s.get("area", "?"), 32) or "?",
            "total_mutants": _mut_int(s.get("total_mutants", 0)),
            "killed": _mut_int(s.get("killed", 0)),
            "timeouts": _mut_int(s.get("timeouts", 0)),
            "crashed": _mut_int(s.get("crashed", 0)),
            "stale": _mut_int(s.get("stale", 0)),
            "compile_errors": _mut_int(s.get("compile_errors", 0)),
            "no_gate": _mut_int(s.get("no_gate", 0)),
            "results": res,
        }
        if "error" in s and s["error"]:
            entry["error"] = _mut_clean(s["error"], 160)
        summaries.append(entry)
    at = best_at if best_at is not None else (top_at if top_at is not None else mtime)
    commit = best_commit or top_commit
    return {"summaries": summaries, "at": at, "commit": commit, "label": label}


def mutants_lines(info, tip="", now=None):
    """Render concise mutant-sweep verdict lines for the Mac side only.

    A missing, unreadable, malformed, or stale (>48h) file costs the verdict exactly one line.
    Never raises, so it cannot interfere with verdict.txt writes.
    """
    if info is None:
        return []
    label = _mut_clean(info.get("label") or "~/.dww-xbus/integrator/mutants.json", 160) if isinstance(info, dict) else "~/.dww-xbus/integrator/mutants.json"
    try:
        if not isinstance(info, dict):
            return [f"Mutants: malformed report ({label})."]
        if info.get("missing"):
            return [f"Mutants: no run yet ({label})."]
        if info.get("error"):
            return [f"Mutants: could not read {label}."]
        summaries = info.get("summaries") or []
        if not isinstance(summaries, list) or not summaries:
            return [f"Mutants: empty report ({label})."]
        now_t = time.time() if now is None else float(now)
        at_v = _mut_ts(info.get("at"))
        age_s = max(0.0, now_t - (at_v if at_v is not None else now_t))
        total = sum(_mut_int(s.get("total_mutants", 0)) for s in summaries if isinstance(s, dict))
        killed = sum(_mut_int(s.get("killed", 0)) for s in summaries if isinstance(s, dict))
        alive_items = [
            r for s in summaries if isinstance(s, dict)
            for r in (s.get("results") if isinstance(s.get("results"), list) else ())
            if isinstance(r, dict) and r.get("status") == "ALIVE"
        ]
        commit = _mut_clean(info.get("commit", ""), 64)
        at_s = f" at {commit[:9]}" if commit else ""
        if age_s > MUTANTS_STALE_S:
            hours = round(age_s / 3600)
            return [f"Mutants: last run{at_s} is {hours}h old ({killed} of {total} killed, {len(alive_items)} alive; {label})."]
        if at_v is not None and at_v > now_t + 300:
            age_tag = "clock ahead"
        else:
            age_tag = f"{round(age_s / 60)}m ago" if age_s < 3600 else f"{round(age_s / 3600)}h ago"
        drift = " (not main's tip)" if commit and tip and commit[:9] != tip[:9] else ""
        areas_s = ", ".join(f"{_mut_clean(s.get('area', '?'), 32)} {_mut_int(s.get('killed', 0))}/{_mut_int(s.get('total_mutants', 0))}" for s in summaries if isinstance(s, dict))
        extras = []
        for key, name in (("timeouts", "timed out"), ("crashed", "crashed"), ("stale", "stale"), ("compile_errors", "compile errors"), ("no_gate", "no-gate")):
            n = sum(_mut_int(s.get(key, 0)) for s in summaries if isinstance(s, dict))
            if n:
                extras.append(f"{n} {name}")
        errs = [s for s in summaries if isinstance(s, dict) and s.get("error")]
        if errs:
            extras.append(f"{len(errs)} area errors")
        extra_s = (", " + ", ".join(extras)) if extras else ""
        lines = [f"Mutants ({commit[:9] + ', ' if commit else ''}{age_tag}{drift}): {killed} of {total} killed, {len(alive_items)} alive{extra_s} ({areas_s})."]
        sev_rank = {"S0": 0, "S1": 1, "S2": 2, "S3": 3, "S4": 4}
        ordered = sorted(
            alive_items,
            key=lambda x: (sev_rank.get(_mut_clean(x.get("sev", "S9"), 16), 9), _mut_clean(x.get("id", ""), 32)),
        )
        for r in ordered[:MUTANTS_MAX_LINES]:
            lines.append(
                f"  ALIVE [{_mut_clean(r.get('sev', '?'), 16)}] {_mut_clean(r.get('id', '?'), 32)} "
                f"{_mut_clean(r.get('path', '?'), 120)}:{_mut_clean(r.get('line', '?'), 16)} "
                f"({_mut_clean(r.get('fn', '?'), 64)}): {_mut_clean(r.get('impact', ''), 160)}"
            )
        if len(ordered) > MUTANTS_MAX_LINES:
            lines.append(f"  ... and {len(ordered) - MUTANTS_MAX_LINES} more living mutants in {label}")
        return lines
    except Exception:
        return [f"Mutants: malformed report ({label})."]


def render(states, mutants=None):
    """The verdict of one machine's state or of both: {machine: (state, what its threads do, load, free GB)}."""
    o, g, lean, emit_, sbf_, locks, emits = [], {}, {}, {}, {}, {}, "hbox"
    heads = [st["head"] for st, *_ in states.values() if st.get("head")]
    o.append(f"Written {time.strftime('%m-%d %H:%M:%S %Z')}. origin/main is {(heads or ['?'])[-1][:9]}.")
    tip = (heads or [""])[-1]
    for h, (st, now, load, free) in states.items():
        for k, x in st["gates"].items():
            if k in g and "\tbrowser\t" in x["line"] and x["status"] == "never-run" and not x.get("queued"):
                continue  # another worker already has this row
            g[k] = x | {"host": h}
        lean |= {k: x | {"host": h} for k, x in st["lean"].items() if x.get("at", 0) >= lean.get(k, {}).get("at", 0)}      # both machines have some
        if h != "dregg-forge" and st.get("role") not in ("gpu", "light"):
            emit_, sbf_, emits = st["emit"], st["sbf"], h
        locks |= st["locks"]
        b = next((b for b in reversed(st["batches"]) if not b.get("wide")), None)
        if b:
            o.append(f"{h}, load {load:.0f}, {free} GB free. Last batch {b['id']}: {b['commit'][:9]}, artifacts of {str(b['arts'])[:9]}, {b['secs']}s ("
                     + ", ".join(f"{k} {v}s" for k, v in b["stages"].items()) + f"), {b['ran']} gates in {b.get('runs', b['ran'])} runs, {b.get('dropped', 0)} of them left to the next, {b['slow']} queued for the slow loop.")
            n = repo_git("rev-list", "--count", f"{b['commit']}..{tip}").strip()
            o.append(f"  that batch ended {round((time.time() - b['at']) / 60)} min ago; main has gone {n or '?'} commits further.")
            o += [f"  substituted: {p} from {at[:9]}, because {n} did not compile" for p, at, n in b["swaps"]]
        o.append(f"  {h} now: " + "; ".join(f"{k} (since {v[0]}): {v[1]}" for k, v in sorted(now.items())))
    # A gate without a verdict that was begun is told from one that nobody has tried.
    runs = {k: x for st, *_ in states.values() for k, x in st.get("runs", {}).items() if x["cut"] or x["last"] or x.get("now")}
    for k, x in g.items():
        if x["status"] == "never-run" and k in runs:
            x["status"] = "no-end-yet"
    cnt = {}
    for x in g.values():
        cnt[x["status"]] = cnt.get(x["status"], 0) + 1
    o.append(f"Gates: {len(g)}; " + ", ".join(f"{k} {v}" for k, v in sorted(cnt.items())) + f"; {sum(1 for x in g.values() if x.get('queued'))} waiting in the slow loops.")
    skipped = {k: x["skipped"] for k, x in g.items() if x.get("skipped") and x["status"] == "green" and not x.get("queued")}
    o.append(f"Gates skipped on unchanged inputs at their latest decision: {len(skipped)}. Reasons and last runs in verdict-detail.txt.")
    ages = sorted((time.time() - x["sure"][1]) / 60 for x in g.values() if x["status"] == "green" and x.get("sure"))
    o.append(f"Of the green ones {len(ages)} are known to be green with the artifacts of their own commit" + (f", half of them seen so in the last {ages[len(ages) // 2]:.0f} minutes, nine in ten in {ages[len(ages) * 9 // 10]:.0f}" if ages else "")
             + f"; {cnt.get('green', 0) - len(ages)} are green so far in part on older ones, until the emission of a commit they ran at is here.")
    o += census_lines(next((st["census"] for st, *_ in states.values() if st.get("census")), None))
    o += findings_line(next((st["findings"] for st, *_ in states.values() if st.get("findings")), None))
    o += mutants_lines(mutants, tip)
    o += [f"Cannot run anywhere of ours, so unproved: {' '.join(x[1:-1])} ({x[0]}): {x[-1]}" for x in (cannot_run(tip) if tip else [])]
    unbuilt = sorted({p for st, *_ in states.values() for p in st.get("unbuilt", [])})
    if unbuilt:
        o.append(f"Lean projects that have not been built whole: {', '.join(unbuilt)}")
    for m, at in sorted(locks.items()):
        o.append(f"Cargo.lock behind its manifests, resolved in the loop's tree only ({at}): {m}")
    open_ = [(k, x) for k, x in g.items() if x["status"] in ("never-run", "no-end-yet", *CUT)]
    if open_:
        o.append("Gates without a verdict on the code they wait to run (lane, crate, target, filters: what became of their starts):")
        for k, x in sorted(open_, key=lambda kx: (kx[1]["status"] == "never-run", kx[1]["line"])):
            fields = x["line"].split("\t")[:5]
            if len(fields) == 5 and fields[2] == "browser":
                fields[1] = fields[1].split(",")[0]
            label = " ".join(" ".join(f for f in fields if f != "-").split())[:150]
            why = tried(runs[k]) if k in runs else "queued" if x.get("queued") else x.get("note") or "not begun"
            o.append(f"  {label} on {x['host']}: {why}")
    red = [x for x in g.values() if x["status"] not in ("green", "never-run", "no-end-yet", "no-artifact-yet")]
    wait = [x for x in g.values() if x["status"] == "no-artifact-yet"]
    if wait:
        o.append(f"{len(wait)} gates wait for the artifacts of their commit (a file or a pinned digest newer than the last emission), and run again with them:")
        o += [f"  {' '.join(f for f in x['line'].split(chr(9))[:5] if f != '-')[:130]}: since {x['sincebatch']} ({str(x['since'])[:9]}); {x['note'][:160]}" for x in sorted(wait, key=lambda x: str(x["sincebatch"]))]
    by, late = {}, sum(1 for x in red if x.get("behind"))
    for x in red:                                # the gates by what is behind them
        for w in x.get("why") or [["", "", x["note"] or x["status"]]]:
            k = cause(w) if w[1] else re.sub(r"\s+", " ", w[2])[:150]
            c = by.setdefault(k, {"tests": set(), "gates": set(), "x": x, "w": w})
            c["tests"].add(w[0])
            c["gates"].add(" ".join(x["line"].split("\t")[:3]))
    try:
        fixers = json.loads((ST / "fixers.json").read_text())      # on the Mac: {part of a cause or test name: lane}
    except (OSError, ValueError):
        fixers = {}
    steps = [(n, x) for n, x in sorted(lean.items()) if x["status"] not in ("green", "no-artifact-yet")]
    o += [f"Waits for the artifacts of its commit: {n}, at {x['commit'][:9]}  {x['host']}:{x['log']}" for n, x in sorted(lean.items()) if x["status"] == "no-artifact-yet"]
    progs = [(n, x) for n, x in sorted(sbf_.items()) if x["status"] == "red"]
    o.append(f"Not green: {len(steps)} whole-project steps, {len(emit_)} emit jobs, {len(progs)} programs, and {len(red)} gates with {len(by)} causes; {late} of the gates ran on artifacts older than their commit.")
    o += [f"  {x['status']} since {x['since'][:9]}: {n}, at {x['commit'][:9]}, {x['secs']}s  {x['host']}:{x['log']}" for n, x in steps]
    o += [f"  emit red since {x['since'][:9]}: {n}  {emits}:{x['log']}" for n, x in sorted(emit_.items())]
    o += [f"  program red since {x['since'][:9]}: {n}  {x['log']}" for n, x in progs]
    if by:
        o.append("Causes (tests, gates, since; what failed and where; the first test, gates, its log):")
    for k, c in sorted(by.items(), key=lambda kc: -len(kc[1]["tests"])):
        x, w = c["x"], c["w"]
        o.append(f"  {len(c['tests'])} tests, {len(c['gates'])} gates, {x['status']} since {x['sincebatch']} ({str(x['since'])[:9]}), last run at {str(x['commit'])[:9]}{' on artifacts of ' + x['behind'][:9] if x.get('behind') else ''}: {w[2][:200]} [{w[1]}]")
        who = sorted({owner(f) for key, f in fixers.items() if key in k or key in w[2] or any(key in t for t in c["tests"])
                      or any(key == f"lane:{n.split()[0]}" for n in c["gates"])})      # who reads all the reds of a lane's gates
        o.append(f"      fixer: {', '.join(who) or 'none yet'}; {w[0] or x['status']}; " + ", ".join(sorted(c["gates"])[:3]) + f"; {x['host']}:{x['log']}")
    old = min((x for x in red if x.get("ranat")), key=lambda x: x["ranat"], default=None)
    if old:
        n = repo_git("rev-list", "--count", f"{old['commit']}..{tip}").strip() if tip and old.get("commit") else ""
        o.insert(1, f"The oldest result that is not green is {(time.time() - old['ranat']) / 60:.0f} minutes old and {n or '?'} commits behind main: {old['status']}, {' '.join(f for f in old['line'].split(chr(9))[:5] if f != '-')[:120]}"
                 + f", on {old['host']}{', waiting in its slow loop' if old.get('queued') else ''}. {sum(time.time() - x.get('ranat', 0) > 3600 for x in red)} of {len(red)} are older than an hour.")
    det = ["status\tcommit\tran on older\tsecs\tpeak MiB\tslow\thost\tgate\tdecision"]
    for k, x in sorted(g.items(), key=lambda pair: -pair[1]["secs"]):
        decision = "queued" if x.get("queued") else skipped.get(k, "-")
        det.append(f"{x['status']}\t{str(x['commit'])[:9]}\t{x.get('older') or '-'}\t{x['secs']}\t{x['peak']}\t{'slow' if x.get('slow') else ''}\t{x['host']}\t" + " ".join(x["line"].split("\t")) + "\t" + decision)
    return "\n".join(o) + "\n", "\n".join(det) + "\n"


def write_verdict():
    with LOCK:
        me = "dregg-forge" if FORGE else NAME or "hbox"
        now = {"load": os.getloadavg()[0], "free": free_gb(), "now": NOW}
        (LOOP / "now.json").write_text(json.dumps(now))
        for name, text in zip(("verdict.txt", "verdict-detail.txt"), render({me: (S, NOW, now["load"], now["free"])})):
            t = LOOP / f"{name}.new"
            t.write_text(text)
            t.replace(LOOP / name)


def prune_logs():
    """My own logs: batches and slow runs older than two days, except those a red still names. And kept certificates after a
    month, so that each is proved again now and then."""
    for f in (ROOT / "admissions").glob("*"):
        if time.time() - f.stat().st_mtime > 30 * 86400:
            f.unlink(missing_ok=True)
    keep = {x.get("log", "") for x in S["gates"].values()} | {x["log"] for x in S["emit"].values()} | {x["log"] for x in S["sbf"].values()}
    for f in list((LOOP / "logs").glob("*")) + list((LOOP / "logs/slow").glob("*")):
        if f.name != "slow" and time.time() - f.stat().st_mtime > 2 * 86400 and not any(k.startswith(str(f)) for k in keep):
            shutil.rmtree(f, ignore_errors=True) if f.is_dir() else f.unlink(missing_ok=True)


def ready_to_take_over():
    """Test the pending version in the same isolation as run. A bad next.py must not leave the workers paused."""
    try:
        subprocess.run([sys.executable, "-I", "-B", str(NEXT), "_trial"], timeout=30,
                       capture_output=True, text=True, check=True)
    except (OSError, subprocess.SubprocessError) as e:
        log(f"refusing handover: {e} {str(getattr(e, 'stderr', ''))[-500:]}")
        NEXT.replace(LOOP / "rejected.py")
        return False
    return True


def run():
    # deps and build: enter() mounts them, and UNITING's cargo makes no deps, which on a new machine was red for forty gates.
    for p in (LOOP / "logs/slow", LOOP / "requests", LOOP / "replies", GATE / "src", GATE / "target/debug/deps", GATE / "target/debug/build"):
        p.mkdir(parents=True, exist_ok=True)
    lock = open(LOOP / "run.lock", "w")
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)      # one loop
    if (LOOP / "state.json").exists():
        S.update(json.loads((LOOP / "state.json").read_text()))
    for x in S["runs"].values():
        if x.get("now"):
            at, c, _ = x.pop("now")
            x["cut"] = (x["cut"] + [[at, c, "stopped with this loop"]])[-20:]
    for k in [k for k, x in S["runs"].items() if max([a for a, _, _ in x["cut"]] + [(x["last"] or {}).get("at", 0)]) < time.time() - 30 * 86400]:
        del S["runs"][k]
    S["role"] = ROLE
    if BOX:
        (LEAN / "logs").mkdir(parents=True, exist_ok=True)
        S["lean"] = {}                                   # told by hbox, where the desk's machines bring what they built
    if GPU:
        S["emit"] = {}
    if BOX or GPU:                                       # what the other of the two runs from now on is not told, queued or run here
        for k in [k for k, x in S["gates"].items() for f in [x["line"].split("\t")] if len(f) < 8 or only_hbox(row(x["line"], k)) != GPU]:
            del S["gates"][k]
    mine = [] if LIGHT_PART else [d for d in sorted((LEAN / "logs").iterdir())[-30:] if (d / "verdict.tsv").exists() and (d / "rev").read_text().startswith("integrator ")]
    if mine:                                              # a pass the last loop did not live to record
        d = mine[-1]
        c = (d / "rev").read_text().split()[1]
        note({n: g for n, g in steps_of(d, c).items() if S["lean"].get(n, {}).get("log") != g["log"]}, c)
    S["wide"] = S["wide"] or {}
    for k in [k for k in S["lean"] if not LIGHT_PART and not re.match(r"cargo:workspace$|lean:|read:" if BOX or GPU else r"cargo:(workspace$|vulkan)|lean:|read:", k)]:      # the light part's
        del S["lean"][k]
    (LOOP / "rustc-leaf").write_text(LEAF_RUSTC)
    (LOOP / "rustc-leaf").chmod(0o755)
    for f in (LOOP / "requests").glob("*.taken"):         # the last loop did not live to answer these
        f.replace(f.with_suffix(".json"))
    HEAVY_BINS.mkdir(exist_ok=True)
    TREES.mkdir(exist_ok=True)
    S["sent"] = S["sent"] if isinstance(S["sent"], list) else ["seed"]
    if S.get("away", "persvati") != AWAY:                 # another machine has none of the trees, and says anew what it cannot run
        S.update(sent=[], home=[])
    S["away"] = AWAY
    shutil.rmtree(GATE / "views", ignore_errors=True)
    kept = {j["own"] for g in S["gates"].values() for j in pending(g)}
    for f in HEAVY_BINS.iterdir():
        if f.name not in kept:
            shutil.rmtree(f, ignore_errors=True)
    for g in S["gates"].values():
        while g.get("queued") and not (TREES / g["queued"].get("tree", "-")).is_dir():
            g.update(queued=after_run(g, g["queued"]), exe=None)
    if LIGHT_PART:                                         # tools of its own, nothing of root's
        os.environ["HOME"] = str(ROOT / "home")
        shutil.rmtree(ROOT / "tmp", ignore_errors=True)
        (ROOT / "tmp").mkdir()
        os.environ["TMPDIR"] = str(ROOT / "tmp")           # its /tmp is memory
        subprocess.run(["systemctl", "stop", SLICE], check=True)      # what the last loop left in it; this process is not in it
        # No MemoryHigh: over it, and without swap, the steps stand still with all they hold, and none of them ends (guard's comment). On
        # 2026-12-26 a build of 63 crates and two slow gates held 13.1 GB of 12 for an hour. The cap ends one, which then runs again with more.
        subprocess.run(["systemctl", "set-property", "--runtime", SLICE, f"MemoryMax={'14G' if FORGE else '120G'}", "MemoryHigh=infinity", "MemorySwapMax=0", *(["CPUWeight=400"] if LIGHT_BOX else [])], check=True)
    threading.Thread(target=tools, daemon=True).start()
    os.environ["PATH"] = f"{ROOT}/tools:" + ":".join(f"{os.environ['HOME']}/{p}" for p in (".cargo/bin", ".elan/bin", ".local/bin", ".foundry/bin",
                                  ".local/share/solana/install/active_release/bin")) + ":" + os.environ["PATH"]

    def leave(*_):                                        # stopping the loop stops what it started
        if LOCK.acquire(timeout=5):                       # and keeps every result it has
            save()
        for k in list(KIDS):
            try:                                          # with all in its own scope: a test's servers have groups of their own
                cg = Path("/sys/fs/cgroup" + Path(f"/proc/{k}/cgroup").read_text().strip().split("::", 1)[1])
                if re.fullmatch(r"(run-|dwwinteg-).*\.scope", cg.name):
                    (cg / "cgroup.kill").write_text("1")
                    continue
            except (OSError, IndexError):
                pass
            try:
                os.killpg(k, signal.SIGTERM)
            except OSError:
                pass
        os._exit(0)
    signal.signal(signal.SIGTERM, leave)
    if not LIGHT_PART:                                    # earlyoom ended this loop on 2026-12-24 at 18:40. A step sets its own score back (step_once)
        subprocess.run(["sudo", "-n", "choom", "-n", "-800", "-p", str(os.getpid())], capture_output=True)
    log("loop starts")
    loops = [(batch_loop, ()), (slow_loop, ("slow", False))]
    if LIGHT_BOX or BOX:
        loops.extend([(spare_loop, ()), (spare_loop, (True,))])
    if LIGHT_PART:
        threading.Thread(target=guard, daemon=True).start()
    for f, a in loops + [(slow_loop, (f"slow{i}", False)) for i in ((2,) if FORGE else (2, 3, 4))] + [(slow_loop, (w, True)) for w in (("heavy", "heavy2") if LIGHT_BOX else ())] if LIGHT_PART else loops + [(slow_loop, (w, True)) for w in ("heavy", "heavy2")] if GPU \
            else loops + [(lean_loop, ()), (slow_loop, ("slow2", False))] + [(slow_loop, (f"heavy{i or ''}", True)) for i in (0, 2, 3, 4, 5, 6)] if BOX \
            else loops + [(lean_loop, ())] + [(slow_loop, (f"heavy{i or ''}", True)) for i in (0, 2, 3)] + [(away_loop, (f"away{i or ''}",)) for i in (0, *range(2, AT_AWAY["loops"] + 1))]:
        threading.Thread(target=f, args=a, daemon=True).start()
    while True:
        for _ in range(120):
            time.sleep(30)
            if NEXT.exists() and not RUNNING and not EMITTING.is_set() and not BUILDING.is_set() and not (TESTS[0] and TESTS[0].is_alive()):      # nothing slow is lost
                if not ready_to_take_over():
                    continue
                log("a new version takes over")
                NEXT.replace(LOOP / "integrator.py")
                subprocess.Popen(["bash", "-c", "sleep 3; " + start_line(LOOP)], start_new_session=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                leave()
            if not LIGHT_PART and not BOX:                      # an emission takes minutes; the follower's builds end meanwhile
                try:
                    followed()
                    save(every=20)
                except (OSError, ValueError, KeyError) as x:
                    log(f"the follower's state: {x!r}")
        prune_logs()


# ---------------------------------------------------------------------------------------------
# The Mac's side
# ---------------------------------------------------------------------------------------------
HOME = Path(os.path.expanduser("~"))
ST = HOME / ".dww-xbus/integrator"
ME = "integrator"
STILL_S = 3600                                       # without a finished batch while main moves: said on the bus, once in as long
NAMES = ("integrator", ME, "opus-integration-cycle-3", "opus-integration-cycle-2", "opus-integration-cycle", "opus-batch-integrator")      # what lanes write to


def ssh(host, cmd, inp=None, timeout=120):
    return subprocess.run(["ssh", "-o", "ConnectTimeout=10", "-o", "ServerAliveInterval=15", "-o", "ServerAliveCountMax=3", host, cmd],
                          input=inp, capture_output=True, text=True, timeout=timeout)


def start_line(lp):
    return f"cd {lp} && rm -f stopped && {{ nohup setsid timeout 72h python3 -I {lp}/integrator.py run > {lp}/run.out 2>&1 < /dev/null & echo $! > pid; }}"


def stop(*hosts):
    for h in hosts or ROOTS:
        lp = ROOTS[h] / "loop"
        ssh(h, f"touch {lp}/stopped")                 # so that revive() leaves it alone
        r = ssh(h, f"p=$(cat {lp}/pid 2>/dev/null) && ps -o args= -p $p | grep -q 'integrator.py run' && kill -- -$p && echo {h}: stopped $p; true")
        print(r.stdout + r.stderr, end="")


def deploy(*hosts):
    """A loop that runs begins no slow gate any more, ends those it has, and then starts this version: a restart that cut them short lost
    the longest tests, which are the ones of the vault's money, 27 times on 2026-12-23. With `now` it is stopped at once."""
    now, hosts = "now" in hosts, [h for h in hosts if h != "now"]
    # One committed revision for all hosts and both files. The checkout has other lanes' half-written lines.
    rev = subprocess.check_output(["git", "rev-parse", "origin/main"], cwd=HERE, text=True).strip()
    reader, code = (subprocess.check_output(["git", "show", f"{rev}:scripts/{name}.py"], cwd=HERE, text=True)
                    for name in ("registries", "integrator"))
    for h in hosts or ROOTS:
        lp = ROOTS[h] / "loop"
        # An older loop accepts next.py without a trial. Install its dependency first and test both here.
        ssh(h, f"mkdir -p {lp} && cd {lp} && cat > registries.new && "
               f"echo '{hashlib.sha256(reader.encode()).hexdigest()}  registries.new' | sha256sum -c - && "
               "mv registries.new registries.py", reader).check_returncode()
        ssh(h, f"cd {lp} && cat > integrator.new && "
               f"echo '{hashlib.sha256(code.encode()).hexdigest()}  integrator.new' | sha256sum -c - && "
               "python3 -I -B integrator.new _trial", code).check_returncode()
        if not now and ssh(h, f"p=$(cat {lp}/pid 2>/dev/null) && ps -o args= -p $p | grep -q 'integrator.py run' && grep -q next.py {lp}/integrator.py").returncode == 0:
            ssh(h, f"mv {lp}/integrator.new {lp}/next.py").check_returncode()
            print(f"{h}: takes over when the gates that run have ended (up to {HEAVY_S // 60} min); `deploy {h} now` cuts them short")
            continue
        stop(h)
        ssh(h, f"rm -f {lp}/next.py && mv {lp}/integrator.new {lp}/integrator.py").check_returncode()
        r = ssh(h, start_line(lp) + f"; sleep 3; echo {h}: $(ps -o pid=,args= -p $(cat pid)); cat run.out")
        print(r.stdout + r.stderr, end="")


def cv_bus(*a):
    env = {**os.environ, "CLUSTERVISION_HOME": str(HOME / ".clustervision"), "CLUSTERVISION_CACHE": str(HOME / "Library/Caches/clustervision")}
    return subprocess.run(["cv", "bus", *a], env=env, capture_output=True, text=True, timeout=60)


def bus(*a):
    if a and a[0] == "send" and len(a) >= 4:
        _, _, to, text = a[:4]
        return cv_bus("say", to, text, "--channel", "dww", "--as", ME, "--pid", str(os.getpid())).stdout
    return cv_bus(*a, "--channel", "dww", "--as", ME, "--pid", str(os.getpid())).stdout


ASK = re.compile(r"^test\s+(path:[\w./-]+|[\w-]+)(?:\s+(lib|all|(?:test|bin|example|bench):[\w-]+))?((?:\s+[\w:.-]+)*)\s*$")


def relay():
    """Artifacts that hbox emitted, to forge, when they are newer than forge's: the files, then the
    marker that names their commit, under the store lock of each side."""
    a, b = ROOTS["hbox"], ROOTS[THE_LIGHT]
    if THE_BOX:                                      # hbox and forge fetch them themselves, from the server that emits
        want = ssh(THE_BOX["ssh"], f"cat {a}/loop/emitted.json").stdout
        for h, r in ROOTS.items() if want else []:
            if h == THE_BOX["ssh"] or want == ssh(h, f"cat {r}/loop/emitted.json 2>/dev/null").stdout:
                continue
            at = A_LIGHT if h == THE_LIGHT and A_LIGHT else THE_BOX
            t0, sh = time.time(), f"ssh -i {at['key']} -o BatchMode=yes -o StrictHostKeyChecking=accept-new"
            there = f"-e {shlex.quote(sh)} {at['from']}:{a}"
            # Take the marker, inventory and files in the same sender lock.
            # The earlier probe (want) may already refer to a previous generation.
            fetch_ = (f"rsync -aRc --delete --delay-updates --compress-choice=zstd --compress-level=1 -z --timeout=600 "
                      f"--rsync-path={shlex.quote(f'flock -s -w 500 {a}/store.lock rsync')} "
                      f"{there}/./artifacts :{a}/./loop/outputs :{a}/./loop/emitted.json {r}/")
            got = ssh(h, f"mkdir -p {r}/artifacts && flock -x -w 500 {r}/store.lock bash -c {shlex.quote(fetch_)}", timeout=3600)
            with open(ST / "mac.log", "a") as g:
                g.write(time.strftime("%m-%d %H:%M:%S ") + f"the artifacts of {json.loads(want)['commit'][:9]} to {h} in {time.time() - t0:.0f}s: {'taken' if not got.returncode else got.stderr[-200:]}\n")
        return
    want = ssh("hbox", f"cat {a}/loop/emitted.json").stdout
    if not want or want == ssh(THE_LIGHT, f"cat {b}/loop/emitted.json 2>/dev/null").stdout:
        return
    keep = ST / "relay"
    keep.mkdir(exist_ok=True)
    t0 = time.time()
    for src, dst, far, how in ((f"hbox:{a}/artifacts/", f"{keep}/", a, "-s"), (f"{keep}/", f"{THE_LIGHT}:{b}/artifacts/", b, "-x")):
        subprocess.run(["rsync", "-a", "--delete", "--timeout=600", f"--rsync-path=mkdir -p {far}/artifacts && flock {how} -w 500 {far}/store.lock rsync", src, dst],
                       check=True, capture_output=True, timeout=3600)
    ssh(THE_LIGHT, f"cat > {b}/loop/outputs", ssh("hbox", f"cat {a}/loop/outputs").stdout)
    ssh(THE_LIGHT, f"cat > {b}/loop/emitted.new && mv {b}/loop/emitted.new {b}/loop/emitted.json", want)
    with open(ST / "mac.log", "a") as g:
        g.write(time.strftime("%m-%d %H:%M:%S ") + f"relayed the artifacts of {json.loads(want)['commit'][:9]} in {time.time() - t0:.0f}s\n")


def first_copies():
    """Artifacts that hbox has not emitted yet (their emitters are new), from this checkout, where the lane
    that added them emitted them; forge uses each only while hbox's store has none."""
    repo, b = Path(__file__).resolve().parent.parent, ROOTS[THE_LIGHT]
    outs = subprocess.run(["bash", "scripts/emit-all", "--outputs"], cwd=repo, capture_output=True, text=True, timeout=120).stdout.split()
    new = [o for o in outs if not (ST / "relay" / o).exists() and (repo / o).exists()]
    (ST / "first-copies").write_text("".join(o + "\n" for o in new))
    if new:
        subprocess.run(["rsync", "-rl", "--checksum", "--timeout=60", f"--files-from={ST / 'first-copies'}", f"{repo}/", f"{THE_LIGHT}:{b}/first-copies/"],
                       check=True, capture_output=True, timeout=600)


def program_host(states):
    """Use one complete set of Solana programs. Either the light or the heavy batch can be hours behind the other.
    The head a machine fetched says nothing about what it built. Each batch checks every image, including the
    ones it reused, whose individual build commits can be much older."""
    host = commit = None
    for h, (st, *_) in states.items():
        if not st["batches"] or any(st["sbf"].get(v, {}).get("status") != "green" for v, *_ in SBF_IMAGES):
            continue
        c = st["batches"][-1]["commit"]
        if not commit or c != commit and repo_git("merge-base", commit, c).strip() == commit:
            host, commit = h, c
    return host


PROGRAM_SOURCE = None                                # (host, batch commit), set by mac after reading the machines' states


def programs():
    """Relay the programs to the check desk, whose feed takes them to the other machines."""
    source = PROGRAM_SOURCE
    if not source:
        return
    host, commit = source
    # A newer builder may go red or disappear. A late batch can finish behind one already served.
    # Keep the desk's programs until a complete set advances them on main.
    mark = ST / "sbf-commit"
    last = mark.read_text().strip() if mark.exists() else None
    if last and (last == commit or repo_git("merge-base", last, commit).strip() != last):
        return
    keep = ST / "sbf"
    keep.mkdir(exist_ok=True)
    far = "/home/hbox/lanes/dww-check/sbf/current/"
    for src, dst in ((f"{host}:{ROOTS[host]}/sbf/current/", f"{keep}/"), (f"{keep}/", f"hbox:{far}")):
        subprocess.run(["rsync", "-ac", "--delete", "--timeout=60", f"--rsync-path=mkdir -p {dst.split(':')[-1] if ':' in dst else '/tmp'} && rsync", src, dst], check=True, capture_output=True, timeout=300)
    mark.with_suffix(".new").write_text(commit)
    mark.with_suffix(".new").replace(mark)


def named_by_format():
    """main has the reader that takes a kept certificate only when it accepts it, under a name made of all it was made from: one of an
    older proof format is then never taken for a current one."""
    return not subprocess.run(["git", "cat-file", "-e", "origin/main:panzk/crates/panzk-vm/src/zolean/kept.rs"],
                              cwd=Path(__file__).resolve().parent, capture_output=True).returncode


def admissions():
    """The kernel certificates either machine has proved, to the other: one takes minutes and ten gigabytes, and its reader checks it."""
    keep = ST / "admissions"
    keep.mkdir(exist_ok=True)
    far = [f"{h}:{r}/admissions/" for h, r in ROOTS.items()]
    for src, dst in [(f, f"{keep}/") for f in far] + [(f"{keep}/", f) for f in far]:
        subprocess.run(["rsync", "-rtu", "--timeout=60", src, dst], check=True, capture_output=True, timeout=900)


def relay_loop():
    at = 0
    while True:
        try:
            if time.time() - at > 300 and named_by_format():
                at = time.time()
                admissions()
            programs()
            relay()
            first_copies()
        except Exception as x:
            with open(ST / "mac.log", "a") as g:
                g.write(time.strftime("%m-%d %H:%M:%S ") + "relay: " + repr(x)[:300] + "\n")
        time.sleep(15)


def replies(h):
    """The state of one machine, and the answers it has for lanes."""
    (ST / h).mkdir(exist_ok=True)
    lp = ROOTS[h] / "loop"
    subprocess.run(["rsync", "-a", "--timeout=20", "-e", "ssh -o ConnectTimeout=10", f"{h}:{lp}/state.json", f"{h}:{lp}/now.json", f"{h}:{lp}/runner.log", f"{ST / h}/"],
                   capture_output=True, timeout=40, check=True)
    for n in ssh(h, f"ls {lp}/replies", timeout=30).stdout.split():
        r = json.loads(ssh(h, f"cat {lp}/replies/{n}", timeout=30).stdout)
        msg = f"integrator: '{r['ask']}' on {r['commit'][:9]}: {r['status']}{' (in part on ' + r['older'] + ')' if r.get('older') else ''} in {r['secs']}s. {r['note'][:300]} log {h}:{r['log']}"
        if r.get("ask_seq"):
            cv_bus("reply", str(r["ask_seq"]), msg, "--channel", "dww", "--as", ME, "--pid", str(os.getpid()))
        else:
            bus("send", ME, r["lane"], msg)
        ssh(h, f"rm -f {lp}/replies/{n}", timeout=30)


def revive(h):
    """A loop writes now.json at least every half minute. When it has not for ten, and nobody stopped it, its process is looked for, and started when it
    is gone. The verdict does not show that: this side goes on writing it from the last state."""
    lp = ROOTS[h] / "loop"
    if time.time() - (ST / h / "now.json").stat().st_mtime < 600:
        return
    r = ssh(h, f"cd {lp} && [ ! -e stopped ] && ! ps -o args= -p $(cat pid) | grep -q 'integrator.py run' && echo gone").stdout.strip()
    if r == "gone":
        ssh(h, start_line(lp))
        bus("send", ME, "all", f"integrator: the loop on {h} had ended by itself some ten minutes ago or more, and is started again. Its queue and results are kept; what ran is run again.")
        time.sleep(30)


def known(rq):
    """MiB that the gates of hbox took whose tests a request may name; 0 when they have not run."""
    try:
        return max([x.get("peak") or 0 for x in json.loads((ST / "hbox/state.json").read_text())["gates"].values()
                    if x["status"] in ("green", "red") and may_name(rq, x["line"].split("\t"))], default=0)
    except (OSError, ValueError):
        return 0


def mac():
    """Every 20 seconds: requests from the bus to forge, artifacts from hbox to forge, replies and one
    verdict of both machines back."""
    global PROGRAM_SOURCE
    ST.mkdir(parents=True, exist_ok=True)
    cv_bus("join", ME, f"batch integrator on {', '.join(ROOTS)}", "--channel", "dww", "--pid", str(os.getpid()))
    threading.Thread(target=relay_loop, daemon=True).start()
    posted, warned, inbox, away, owed = None, 0, ROOTS[THE_LIGHT] / "loop/requests", {}, []
    if (ST / "owed.json").exists():
        owed = json.loads((ST / "owed.json").read_text())
    while True:
        try:
            ib = cv_bus("inbox", "--json", "--channel", "dww", "--as", ME, "--pid", str(os.getpid()))
            msgs = (json.loads(ib.stdout).get("messages") or []) if ib.returncode == 0 and ib.stdout.strip().startswith("{") else []
            for e in msgs:
                if e.get("kind") in ("say", "ask") and e.get("from") != ME and (e.get("to") in (None, ME) or e.get("to") in NAMES):
                    txt = str(e.get("body", ""))
                    m = ASK.match(" ".join(txt.split()))
                    if m:
                        rq = {"lane": e["from"], "crate": m[1], "target": m[2] or "lib", "filters": " ".join(x for x in m[3].split() if x != "-")}
                        if e.get("kind") == "ask" and e.get("seq"):
                            rq["ask_seq"] = e["seq"]
                        if not rq["filters"] and rq["target"] in ("lib", "all"):
                            err_msg = "integrator: name at least one test filter; I do not run a crate's whole suite."
                            if rq.get("ask_seq"):
                                cv_bus("reply", str(rq["ask_seq"]), err_msg, "--channel", "dww", "--as", ME, "--pid", str(os.getpid()))
                            else:
                                bus("send", ME, e["from"], err_msg)
                            continue
                        rq["known"] = known(rq)
                        owed.append((int(time.time() * 1000), rq))
                    elif e.get("to") is not None:
                        with open(ST / "messages.txt", "a") as g:
                            g.write(f"{e.get('at')} {e['from']}: {txt}\n")
            (ST / "owed.json").write_text(json.dumps(owed))
            while owed and time.time() > away.get(THE_LIGHT, 0):      # kept until forge has them
                ts, rq = owed[0]
                try:
                    name = f"{inbox}/{ts}-{sha(json.dumps(rq))[:8]}"      # two lanes may ask in one millisecond
                    if ssh(THE_LIGHT, f"cat > {name}.new && mv {name}.new {name}.json", json.dumps(rq), timeout=30).returncode:
                        raise RuntimeError("request not delivered")
                except Exception:
                    away[THE_LIGHT] = time.time() + 120
                    break
                owed.pop(0)
            (ST / "owed.json").write_text(json.dumps(owed))
            states = {}
            for h in (THE_LIGHT, *(h for h in ROOTS if h != THE_LIGHT)):
                try:
                    if time.time() > away.get(h, 0):
                        replies(h)
                        revive(h)
                except Exception as x:                       # one machine that does not answer does not silence the other
                    away[h] = time.time() + 120
                    with open(ST / "mac.log", "a") as g:
                        g.write(time.strftime("%m-%d %H:%M:%S ") + f"{h}: {x!r}"[:300] + "\n")
                if (ST / h / "state.json").exists() and (ST / h / "now.json").exists():
                    n = json.loads((ST / h / "now.json").read_text())
                    states[h] = (json.loads((ST / h / "state.json").read_text()), n["now"], n["load"], n["free"])
            host = program_host(states)
            PROGRAM_SOURCE = (host, states[host][0]["batches"][-1]["commit"]) if host else None
            if THE_LIGHT in states:                     # gates that needed more memory than a light run may have
                for h in set(ROOTS) - {THE_LIGHT}:
                    ssh(h, f"cat > {ROOTS[h]}/loop/extra.json", json.dumps(states[THE_LIGHT][0]["elsewhere"]))
            for name, text in zip(("verdict.txt", "verdict-detail.txt"), render(states, mutants=read_mutants())):
                (ST / f"{name}.new").write_text(text)
                (ST / f"{name}.new").replace(ST / name)
            b = next((b for b in reversed(states.get(THE_LIGHT, ({"batches": []},))[0]["batches"]) if not b.get("wide")), None)
            if b and b["id"] != posted:
                if posted is not None:
                    gates = [x for st, *_ in states.values() for x in st["gates"].values()]
                    new = [x for x in gates if x["status"] not in ("green", "never-run", "no-end-yet", "no-artifact-yet") and x["sincebatch"] == b["id"]]
                    head = next(l for l in render(states)[0].splitlines() if l.startswith("Not green:"))
                    if new:
                        bus("send", ME, "all", (f"integrator batch {b['id']} on {b['commit'][:9]}, {b['secs'] // 60} min {b['secs'] % 60} s. {head} {len(new)} gates newly red: "
                                                + "; ".join(" ".join(x["line"].split("\t")[1:3]) + " " + x["note"][:70] for x in new[:4]))[:740] + " ~/.dww-xbus/integrator/verdict.txt")
                posted = b["id"]
            tip = states.get(THE_LIGHT, ({},))[0].get("head")
            if b and tip and b["commit"] != tip and time.time() - b["at"] > STILL_S and time.time() - warned > STILL_S:
                warned = time.time()
                bus("send", ME, "all", f"integrator: {THE_LIGHT} has ended no batch for {round((time.time() - b['at']) / 60)} minutes and main has moved. The verdict is of {b['commit'][:9]}.")
        except Exception as x:
            with open(ST / "mac.log", "a") as g:
                g.write(time.strftime("%m-%d %H:%M:%S ") + repr(x)[:400] + "\n")
        time.sleep(20)


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    if cmd in ("run", "deploy", "stop", "mac"):
        globals()[cmd](*sys.argv[2:])
    elif cmd == "_trial":
        if Path(registries.__file__).resolve() != HERE / "registries.py":
            sys.exit("missing registries.py beside integrator.py")
        # An older module might import but lack the reader the loop needs.
        if not all(hasattr(registries, n) for n in ("GATES", "ARTIFACTS", "workspace", "at", "matches", "outputs")):
            sys.exit("incompatible registries.py")
    elif cmd == "show":
        print((ST / "verdict.txt").read_text(), end="")
    else:
        sys.exit(__doc__)
