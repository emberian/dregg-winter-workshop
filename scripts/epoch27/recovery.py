#!/usr/bin/env python3
"""Buyer-local crash and handoff exercise for the 27B nine-position fixture.

Run python3 -B scripts/epoch27/recovery.py --check [--index PATH].
This exercises SQLite durability with synthetic verified-output digests. It
never opens a seed file, dispatches real queries, or authorizes payments.
A real adapter must supply trusted replay and verified output commitments.
"""
import argparse
import hashlib
import json
import os
import secrets
import signal
import sqlite3
import subprocess
import sys
import tempfile
from contextlib import contextmanager
from dataclasses import dataclass, field
from pathlib import Path

from plan import BONSAI, CAP, KSK, read_index

MODEL = "e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431"
# Disjoint half-open intervals, prefill followed by four dependent decode passes.
WINDOWS = ((0, 5), (5, 1), (6, 1), (7, 1), (8, 1))
MATRICES, WIDTH, GROUP = len(BONSAI), 128, 16
END = len(WINDOWS) * MATRICES


def digest(*parts):
    return hashlib.sha256(json.dumps(parts, separators=(",", ":")).encode()).hexdigest()


class Refused(Exception):
    pass


def require(ok):
    if not ok:
        raise Refused("stale, invalid or exhausted buyer state")


def slot(position):
    turn, matrix = divmod(position, MATRICES)
    off, rows = WINDOWS[turn]
    return matrix // WIDTH, matrix, off, rows


def job_id(request):
    # In deployment use a local, salted request commitment; never send this
    # value or the private checkpoints to the worker.
    return digest("epoch27-recovery-v1", MODEL, BONSAI, WINDOWS, WIDTH, GROUP,
                  "Everyday80", "13" * 32, "ColMaxNorm7/10/ChunkBuf8", request)


@contextmanager
def write(db):
    db.execute("BEGIN IMMEDIATE")
    try:
        yield
        db.execute("COMMIT")
    except BaseException:
        if db.in_transaction:
            db.execute("ROLLBACK")
        raise


def connect(path, job, create=False):
    # Missing state is never silently bootstrapped by recovery.
    if create:
        os.close(os.open(path, os.O_CREAT | os.O_EXCL | os.O_RDWR, 0o600))
    db = sqlite3.connect(path.as_uri() + "?mode=rw", uri=True, isolation_level=None)
    db.execute("PRAGMA synchronous=FULL")
    db.execute("PRAGMA fullfsync=ON")
    if create:
        db.executescript("""
        CREATE TABLE state(id INTEGER PRIMARY KEY CHECK(id=1), job TEXT, owner INTEGER,
                           cursor INTEGER, checkpoint TEXT, grant TEXT);
        CREATE TABLE owner(id INTEGER PRIMARY KEY, worker TEXT,
                           capability_hash TEXT UNIQUE, retired TEXT);
        CREATE TABLE burned(fingerprint TEXT PRIMARY KEY, owner INTEGER);
        CREATE TABLE verified(stop INTEGER PRIMARY KEY, owner INTEGER,
                              checkpoint TEXT, publication TEXT);
        """)
        db.execute("INSERT INTO state VALUES(1,?,0,0,?,NULL)", (job, digest(job)))
    if db.execute("SELECT job FROM state WHERE id=1").fetchone() != (job,):
        db.close()
        raise Refused("wrong job")
    return db


def head(db):
    return db.execute("SELECT owner,cursor,checkpoint FROM state WHERE id=1").fetchone()


@dataclass(frozen=True)
class Owner:
    generation: int
    capability: str = field(repr=False)


def takeover(db, expected, replayed, worker, fresh):
    """Claim fresh key0/key1 and verifier generation before sending anything.

    Fingerprints denote actual independently generated material, supplied by
    the trusted buyer. They must not be made fresh by relabeling old secrets.
    """
    old, cursor, checkpoint = expected
    require(worker and len(fresh) == 3 and cursor < END and replayed == checkpoint)
    require(all(isinstance(f, str) and len(f) == 64 for f in fresh))
    with write(db):
        require(head(db) == expected)
        if old:
            db.execute("UPDATE owner SET retired=COALESCE(retired,'handoff') WHERE id=?", (old,))
        gen = old + 1
        capability = secrets.token_hex(32)
        db.execute("INSERT INTO owner VALUES(?,?,?,NULL)", (gen, worker, digest(capability)))
        try:
            db.executemany("INSERT INTO burned VALUES(?,?)", [(f, gen) for f in fresh])
        except sqlite3.IntegrityError as exc:
            raise Refused("reused key or probe generation") from exc
        db.execute("UPDATE state SET owner=?,grant=NULL WHERE id=1", (gen,))
    return Owner(gen, capability)


def reserve(db, client):
    """A committed grant exclusively consumes this group, including unsent rows."""
    # Only the live process can issue a new group. On restart the owner
    # number and capability hash on disk cannot revive the old generation.
    gen = client.generation
    token = secrets.token_hex(16)
    with write(db):
        owner, pos, checkpoint = head(db)
        require(gen == owner and pos < END and pos % GROUP == 0)
        require(db.execute("UPDATE state SET grant=? WHERE id=1 AND grant IS NULL "
                           "AND owner IN (SELECT id FROM owner WHERE retired IS NULL "
                           "AND capability_hash=?)",
                           (digest(token), digest(client.capability))).rowcount == 1)
    return Grant(gen, token, pos, checkpoint)


class Grant:
    """One in-memory linear owner. A restart never rehydrates this object."""
    def __init__(self, gen, token, start, checkpoint):
        self.gen, self.token, self.start, self.root = gen, token, start, checkpoint
        self.pos, self.pending = start, None

    def issue(self):
        require(self.token and self.pending is None and self.pos < self.start + GROUP)
        self.pending = (self.gen, digest(self.token), self.pos, *slot(self.pos))
        return self.pending

    def accepted(self, request, new_root):
        # Only the trusted client calls this after verification/decryption of
        # the original pending object. The digest is local, never worker input.
        require(request is not None and self.pending == request)
        self.root, self.pending = new_root, None
        self.pos += 1

    def commit(self, db, publication=None):
        require(self.token and self.pos == self.start + GROUP and self.pending is None)
        require(bool(publication) == (self.pos % MATRICES == 0))
        with write(db):
            require(db.execute("UPDATE state SET cursor=?,checkpoint=?,grant=NULL "
                               "WHERE owner=? AND cursor=? AND grant=? "
                               "AND owner IN (SELECT id FROM owner WHERE retired IS NULL)",
                               (self.pos, self.root, self.gen, self.start, digest(self.token))).rowcount == 1)
            db.execute("INSERT INTO verified VALUES (?,?,?,?)",
                       (self.pos, self.gen, self.root, publication))

    def reject(self, db):
        # The old verifier and both keys stay burned. Even if this write
        # fails, the outstanding grant prevents a second allocation.
        token, self.token, self.pending = self.token, None, None
        with write(db):
            require(db.execute("UPDATE owner SET retired='rejected' WHERE id=? "
                               "AND id IN (SELECT owner FROM state WHERE grant=?)",
                               (self.gen, digest(token))).rowcount == 1)


# Deterministic private replay oracle for the scheduler, independent of
# provider, encryption keys, retry count and signed response encoding.
JOB = job_id("fixed nine-position fixture")


def step(root, pos):
    return digest(root, pos, slot(pos), BONSAI[pos % MATRICES])


def replay(end):
    root = digest(JOB)
    for pos in range(end):
        root = step(root, pos)
    return root


def fresh():
    return tuple(secrets.token_hex(32) for _ in range(3))


def finish(db, grant):
    while grant.pos < grant.start + GROUP:
        grant.accepted(grant.issue(), step(grant.root, grant.pos))
    grant.commit(db, grant.root if grant.pos % MATRICES == 0 else None)


def refuse(fn):
    try:
        fn()
    except Refused:
        return
    raise AssertionError("expected refusal")


def crash(path, mode):
    db = connect(path, JOB)
    old, pos, _ = head(db)
    gen = takeover(db, head(db), replay(pos), "crash-worker", fresh())
    require(gen.generation == old + 1)
    grant = reserve(db, gen)
    if mode == "after-send":
        for _ in range(5):
            grant.accepted(grant.issue(), step(grant.root, grant.pos))
        grant.issue()  # delivery ambiguous; no new checkpoint
    if mode == "after-commit":
        finish(db, grant)  # delivery ACK lost after durable commit
    os.kill(os.getpid(), signal.SIGKILL)


def check(index):
    require(not index or read_index(index) == BONSAI)
    require(WIDTH % GROUP == 0 and MATRICES == 2 * WIDTH)
    # Verify every row of every matrix, including the five-row first call.
    cells = set()
    budget = [KSK, KSK]
    for p in range(END):
        shard, i, off, count = slot(p)
        budget[shard] += count * BONSAI[i][0]
        for t in range(off, off + count):
            require((shard, i, t) not in cells and t < 64)
            cells.add((shard, i, t))
    require(max(budget) <= CAP)
    # Every possible ambiguous position has an aligned recovery frontier.
    for p in range(END):
        start = p - p % GROUP
        require(slot(p)[0] == slot(start)[0] and p // MATRICES == start // MATRICES)
        require(1 <= p + 1 - start <= GROUP)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp).resolve() / "buyer.sqlite"
        db = connect(path, JOB, True)
        keys = fresh()
        gen = takeover(db, head(db), replay(0), "first", keys)
        for _ in range(3):
            finish(db, reserve(db, gen))
        require(head(db)[1] == 48)
        db.close()
        refuse(lambda: connect(path, job_id("other buyer")))
        for mode, expected in [("after-grant", 48), ("after-send", 48), ("after-commit", 64)]:
            proc = subprocess.run([sys.executable, "-B", __file__, "--crash", str(path), mode])
            require(proc.returncode == -signal.SIGKILL)
            db = connect(path, JOB)
            old, pos, checkpoint = head(db)
            require(pos == expected and checkpoint == replay(pos))
            require(db.execute("SELECT worker FROM owner WHERE id=?", (old,)).fetchone()
                    == ("crash-worker",))
            leaked_hash, = db.execute("SELECT capability_hash FROM owner WHERE id=?", (old,)).fetchone()
            refuse(lambda: reserve(db, Owner(old, leaked_hash)))
            db.close()

        db = connect(path, JOB)
        before = head(db)
        refuse(lambda: takeover(db, before, replay(63), "replacement", fresh()))
        for idx in range(3):
            reused = list(fresh())
            reused[idx] = keys[idx]
            refuse(lambda: takeover(db, before, replay(64), "replacement", reused))
        require(head(db) == before)
        old = takeover(db, before, replay(64), "old", fresh())
        stale = reserve(db, old)
        old_query = stale.issue()
        stale.accepted(old_query, step(stale.root, stale.pos))
        peer = connect(path, JOB)
        refuse(lambda: takeover(peer, before, replay(64), "late recovery", fresh()))
        refuse(lambda: reserve(peer, old))
        next_owner = takeover(peer, head(peer), replay(64), "other", fresh())
        refuse(lambda: finish(db, stale))
        bad = reserve(peer, next_owner)
        for _ in range(GROUP):
            bad.accepted(bad.issue(), step(bad.root, bad.pos))
        old_token = bad.token
        bad.reject(peer)
        refuse(lambda: reserve(peer, next_owner))
        refuse(lambda: bad.issue())
        bad.token = old_token  # even a stale copy of the original grant must fail
        refuse(lambda: bad.commit(peer))
        gen = takeover(peer, head(peer), replay(64), "replacement", fresh())
        grant = reserve(peer, gen)
        grant.issue()
        refuse(lambda: grant.accepted(old_query, grant.root))
        refuse(lambda: grant.issue())
        grant.accepted(grant.pending, step(grant.root, grant.pos))
        finish(peer, grant)
        refuse(lambda: grant.commit(peer))
        require(head(peer)[1] == 80)
        while head(peer)[1] < END:
            finish(peer, reserve(peer, gen))
        require(head(db)[2] == replay(END))
        require(db.execute("SELECT count(*) FROM owner WHERE retired IS NULL").fetchone() == (1,))
        require(db.execute("SELECT count(*) FROM burned").fetchone() == (3 * gen.generation,))
        refuse(lambda: reserve(db, gen))
        refuse(lambda: takeover(db, head(db), replay(END), "late", fresh()))
        rows = db.execute("SELECT stop,publication FROM verified ORDER BY stop").fetchall()
        require([stop for stop, _ in rows] == list(range(GROUP, END + 1, GROUP)))
        require([v for _, v in rows if v] == [replay(p) for p in range(MATRICES, END+1, MATRICES)])
        db.close()
        peer.close()
    return dict(calls=END, unique_live_matrix_slots=len(cells), coefficients_per_key=budget,
                group_size=GROUP, groups=len(rows), publications=len(WINDOWS),
                crash_modes=3, restart_cursors=[48, 48, 64], old_owners_fenced=True,
                owner_generations=gen.generation, model="synthetic replay over real shapes")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true", required="--crash" not in sys.argv)
    p.add_argument("--index", type=Path)
    p.add_argument("--crash", nargs=2, help=argparse.SUPPRESS)
    args = p.parse_args()
    if args.crash:
        crash(Path(args.crash[0]), args.crash[1])
    else:
        print(json.dumps(check(args.index), indent=2))
