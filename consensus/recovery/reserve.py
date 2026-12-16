"""One operator's durable local lamport reservations.

Enroll once with Book(path, scope=..., capacity=...). Reopen with
Book.open_existing on recovery. All contenders must use the *same*
rollback-protected database on a private filesystem with SQLite locking
and durable sync. Copies cannot coordinate. There are no timeouts on holds.

The caller chooses stable, scoped job IDs, authenticates commitments and
terminal receipts, and reconciles committed effects after a lost reply.
A replay confirms the earlier decision; it never grants another spend.
No signatures, custody, balance observations or chain writes happen here.
"""

import sqlite3
from contextlib import closing, contextmanager
from pathlib import Path


def _lamports(n):
    # SQLite INTEGER is signed. Keep all 64 bits and do exact math in Python.
    if type(n) is not int or not 0 <= n < 2**64:
        raise ValueError("expected u64 lamports")
    return n.to_bytes(8, "big")


def _label(s):
    if type(s) is not str or not s:
        raise ValueError("expected nonempty identifier")
    return s


class Book:
    def __init__(self, path, *, scope, capacity, _create=True):
        self._uri = Path(path).resolve().as_uri()
        self.scope = _label(scope)
        self.capacity = capacity
        _lamports(capacity)
        with self._transaction(enroll=_create):
            pass

    @classmethod
    def open_existing(cls, path, *, scope, capacity):
        """Never recreate a missing book on restart."""
        return cls(path, scope=scope, capacity=capacity, _create=False)

    @contextmanager
    def _transaction(self, *, enroll=False):
        uri = self._uri + ("?mode=rwc" if enroll else "?mode=rw")
        with closing(
            sqlite3.connect(uri, uri=True, timeout=10, isolation_level=None)
        ) as db:
            db.execute("PRAGMA synchronous=EXTRA")
            # Cover lookup, admission and mutation with one writer lock.
            # Never hold this lock during an external action.
            db.execute("BEGIN IMMEDIATE")
            try:
                if (
                    enroll
                    and not db.execute("SELECT 1 FROM sqlite_master LIMIT 1").fetchone()
                ):
                    db.execute("""CREATE TABLE capital (
                        id INTEGER PRIMARY KEY CHECK(id=1),
                        scope TEXT NOT NULL, capacity BLOB NOT NULL,
                        free BLOB NOT NULL CHECK(length(free)=8 AND free<=capacity)
                    )""")
                    db.execute("""CREATE TABLE holds (
                        job TEXT PRIMARY KEY NOT NULL, commitment TEXT NOT NULL,
                        amount BLOB NOT NULL CHECK(length(amount)=8),
                        receipt TEXT UNIQUE, retired BLOB,
                        CHECK((receipt IS NULL)=(retired IS NULL)),
                        CHECK(length(retired)=8 AND retired<=amount)
                    )""")
                    cap = _lamports(self.capacity)
                    db.execute(
                        "INSERT INTO capital VALUES(1,?,?,?)", (self.scope, cap, cap)
                    )
                row = db.execute(
                    "SELECT scope, capacity FROM capital WHERE id=1"
                ).fetchone()
                if row != (self.scope, _lamports(self.capacity)):
                    raise ValueError("book configuration mismatch")
                yield db
                db.commit()
            finally:
                if db.in_transaction:
                    db.rollback()

    @staticmethod
    def _free(db):
        (raw,) = db.execute("SELECT free FROM capital WHERE id=1").fetchone()
        return int.from_bytes(raw, "big")

    def available(self):
        """Advisory snapshot. Only reserve can allocate these funds."""
        with self._transaction() as db:
            return self._free(db)

    def reserve(self, job, commitment, amount):
        _label(job)
        _label(commitment)
        value = _lamports(amount)
        if amount == 0:
            raise ValueError("empty reservation")
        with self._transaction() as db:
            prior = db.execute(
                "SELECT commitment, amount, receipt FROM holds WHERE job=?", (job,)
            ).fetchone()
            if prior is not None:
                if prior == (commitment, value, None):
                    return "replay"
                raise ValueError(
                    "closed reservation" if prior[2] else "conflicting reservation"
                )
            free = self._free(db)
            if free < amount:
                raise ValueError("insufficient capacity")
            db.execute(
                "INSERT INTO holds VALUES(?,?,?,NULL,NULL)", (job, commitment, value)
            )
            db.execute(
                "UPDATE capital SET free=? WHERE id=1", (_lamports(free - amount),)
            )
            return "reserved"

    def bind_pair(self, first, second, *, previous):
        """Replace one open maximum with two fixed holds in one transaction.

        Only the trusted controller may narrow an assignment, after checking
        that its new branch is sufficient and before funding either job.
        A replay can confirm open holds. It cannot revive a retired job.
        """
        a, ca, amount_a = first
        b, cb, amount_b = second
        for value in (a, ca, b, cb):
            _label(value)
        old, x, y = map(_lamports, (previous, amount_a, amount_b))
        if a == b or not 0 < amount_a <= previous or not amount_b:
            raise ValueError("invalid pair")
        with self._transaction() as db:
            db.execute("""CREATE TABLE IF NOT EXISTS paired (
                job TEXT PRIMARY KEY, peer TEXT NOT NULL, prior BLOB
            )""")
            holds = dict((j, (c, amt, receipt)) for j, c, amt, receipt in db.execute(
                "SELECT job, commitment, amount, receipt FROM holds WHERE job IN (?,?)", (a,b)
            ))
            history = db.execute(
                "SELECT job, peer, prior FROM paired WHERE job IN (?,?)", (a,b)
            ).fetchall()
            if history:
                if (set(history) == {(a,b,old), (b,a,None)}
                        and holds == {a: (ca,x,None), b: (cb,y,None)}):
                    return "replay"
                raise ValueError("conflicting or closed pair")
            if holds != {a: (ca, old, None)}:
                raise ValueError("changed original hold")
            remaining = self._free(db) + previous - amount_a - amount_b
            if remaining < 0:
                raise ValueError("insufficient capacity")
            db.execute("UPDATE holds SET amount=? WHERE job=?", (x,a))
            db.execute("INSERT INTO holds VALUES(?,?,?,NULL,NULL)", (b, cb, y))
            db.executemany("INSERT INTO paired VALUES(?,?,?)", [(a,b,old), (b,a,None)])
            db.execute("UPDATE capital SET free=? WHERE id=1", (_lamports(remaining),))
            return "bound"

    def release(self, job, commitment, receipt, *, retired=0):
        """Return only the verified reusable portion. Retire sunk fees and
        inaccessible balances permanently. No positive earnings are added.
        """
        _label(job)
        _label(commitment)
        _label(receipt)
        loss = _lamports(retired)
        with self._transaction() as db:
            prior = db.execute(
                "SELECT commitment, amount, receipt, retired FROM holds WHERE job=?",
                (job,),
            ).fetchone()
            if prior is None or prior[0] != commitment:
                raise ValueError("unknown reservation or commitment mismatch")
            if prior[2] is not None:
                if prior[2:] == (receipt, loss):
                    return "replay"
                raise ValueError("conflicting release")
            if loss > prior[1]:
                raise ValueError("retired exceeds reservation")
            if db.execute("SELECT 1 FROM holds WHERE receipt=?", (receipt,)).fetchone():
                raise ValueError("receipt already used")
            free = self._free(db) + int.from_bytes(prior[1], "big") - retired
            db.execute(
                "UPDATE holds SET receipt=?, retired=? WHERE job=?",
                (receipt, loss, job),
            )
            db.execute("UPDATE capital SET free=? WHERE id=1", (_lamports(free),))
            return "released"
