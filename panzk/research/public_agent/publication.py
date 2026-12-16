"""One ordered public head per scope on a shared, durable local database.

Any executor may propose a successor. Before letting it reach publish,
the trusted transition checker must bind scope and genesis, verify the
revision, prior digest, evidence and authorizations, and derive the exact
bounded next-state bytes. Only that checker may write the database.
Execution of external effects needs its own idempotent settlement rule.

This models an external ordering service with one canonical, rollback-
protected database. Independent copies can fork. The checksum detects
accidental damage. A reader must authenticate its source of current heads.

Like AnchorPortalHost, all contenders name the same predecessor. Storing
the live state with its predecessor makes immediate retries recoverable.
Older proposals fail closed after the next advance. The history archive
can be maintained independently of this one-row-per-scope live store.
"""

import hashlib
import sqlite3
from contextlib import closing, contextmanager
from pathlib import Path


def digest(state: bytes) -> str:
    """Digest of exact application bytes. Slot identity also includes scope and revision."""
    if not isinstance(state, bytes):
        raise TypeError("state must be bytes")
    h = hashlib.sha256(b"public-agent/state/v1\0")
    h.update(state)
    return h.hexdigest()


def _tag(scope: str, genesis: bytes, revision: bytes, prior: bytes, head: str) -> bytes:
    # The last 105 bytes are fixed width, including a separate presence bit.
    return hashlib.sha256(
        b"public-agent/publication/v1\0" + scope.encode() + genesis + revision
        + bytes([bool(prior)]) + prior.ljust(32, b"\0") + bytes.fromhex(head)
    ).digest()


@contextmanager
def _store(path: Path, scope: str, *, create=False, write=False):
    if not isinstance(scope, str) or not scope:
        raise ValueError("missing scope")
    path = Path(path).absolute()
    if create:
        path.parent.mkdir(parents=True, exist_ok=True)
    # Even readers can recover a hot rollback journal after a crashed writer.
    uri = path.as_uri() + ("?mode=rwc" if create else "?mode=rw")
    with closing(sqlite3.connect(uri, uri=True, timeout=30, isolation_level=None)) as db:
        if write:
            db.execute("PRAGMA synchronous=EXTRA")
            if db.execute("PRAGMA journal_mode").fetchone()[0] != "delete":
                raise RuntimeError("expected SQLite rollback journal in DELETE mode")
            # Acquire the write reservation before checking the predecessor.
            db.execute("BEGIN IMMEDIATE")
        try:
            yield db
            if write:
                db.commit()
        except BaseException:
            db.rollback()
            raise


def _current(db, scope):
    row = db.execute(
        "SELECT genesis,revision,prior,state,tag FROM publication WHERE scope=?", (scope,)
    ).fetchone()
    if row is None:
        raise KeyError(scope)
    genesis, encoded, prior, state, tag = row
    if not all(isinstance(x, bytes) for x in row) or len(genesis) != 32 or len(encoded) != 8:
        raise ValueError("invalid publication fields")
    revision = int.from_bytes(encoded, "big")
    head = digest(state)
    if (len(prior) != (32 if revision else 0)
            or (revision == 0 and head != genesis.hex())
            or tag != _tag(scope, genesis, encoded, prior, head)):
        raise ValueError("damaged publication")
    return revision, head, state, prior.hex(), genesis


def initialize(path: Path, scope: str, genesis: bytes) -> None:
    """Enroll once. An exact retry even after an advance preserves the current head."""
    head = digest(genesis)
    origin = bytes.fromhex(head)
    with _store(path, scope, create=True, write=True) as db:
        db.execute("""
            CREATE TABLE IF NOT EXISTS publication (
                scope TEXT PRIMARY KEY, genesis BLOB NOT NULL, revision BLOB NOT NULL,
                prior BLOB NOT NULL, state BLOB NOT NULL, tag BLOB NOT NULL
            ) WITHOUT ROWID
        """)
        try:
            current = _current(db, scope)
        except KeyError:
            tag = _tag(scope, origin, bytes(8), b"", head)
            db.execute("INSERT INTO publication VALUES(?,?,?,?,?,?)",
                       (scope, origin, bytes(8), b"", genesis, tag))
        else:
            if current[4] != origin:
                raise ValueError("scope already has a different genesis")


def read(path: Path, scope: str) -> tuple[int, str, bytes]:
    """Read one complete revision, lowercase digest and state from a single snapshot."""
    with _store(path, scope) as db:
        return _current(db, scope)[:3]


def replies(path: Path, scope: str, pin: str) -> dict[int,bytes]:
    """Public archive, independent of compact-state liveness. Validate before use."""
    with _store(path,scope) as db:
        db.execute("BEGIN")
        if _current(db,scope)[1] != pin:
            raise ValueError("stale archive read")
        if not db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='replies'").fetchone():
            return {}
        return dict(db.execute("SELECT id,record FROM replies WHERE scope=? ORDER BY id",(scope,)))


def publish(path: Path, scope: str, revision: int, expected: str, next_state: bytes,
            *, replies_by_id: dict[int,bytes] | None = None) -> str:
    """Compare and advance. On uncertain I/O, retry exactly or read the live head."""
    if type(revision) is not int or not 0 <= revision < 2**64:
        raise ValueError("invalid publication revision")
    next_head = digest(next_state)
    with _store(path, scope, write=True) as db:
        live, head, state, prior, origin = _current(db, scope)
        if live == revision + 1 and prior == expected and state == next_state:
            for i,record in (replies_by_id or {}).items():
                if db.execute("SELECT record FROM replies WHERE scope=? AND id=?", (scope,i)).fetchone() != (record,):
                    raise ValueError("inconsistent reply on retry")
            return "retry"
        if (live, head) != (revision, expected):
            return "conflict"
        if live == 2**64 - 1:
            raise OverflowError("publication revision exhausted")
        if replies_by_id:
            # The application chooses the logical IDs. Any collision aborts
            # both the state advance and all sibling inserts.
            db.execute("""CREATE TABLE IF NOT EXISTS replies(
                scope TEXT NOT NULL, id INTEGER NOT NULL, record BLOB NOT NULL,
                PRIMARY KEY(scope,id)) WITHOUT ROWID""")
            db.executemany("INSERT INTO replies VALUES(?,?,?)",
                           [(scope,i,record) for i,record in replies_by_id.items()])
        encoded = (live + 1).to_bytes(8, "big")
        parent = bytes.fromhex(head)
        tag = _tag(scope, origin, encoded, parent, next_head)
        db.execute(
            "UPDATE publication SET revision=?,prior=?,state=?,tag=? WHERE scope=?",
            (encoded, parent, next_state, tag, scope),
        )
        return "won"
