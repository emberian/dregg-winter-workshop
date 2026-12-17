"""Pinned private observer of the local D12 writer, never a consensus oracle.

The signer reads an order's ordered D12 ledger under the writer's shared
directory lock. The operator checks the attestation against its OWN private
reservation. A path, channel opening, voucher or ledger is never an RPC body.
"""
import fcntl
import hashlib
import os
from pathlib import Path
import secrets
import stat
import struct
import subprocess
import tempfile
import time

QUERY = struct.Struct("<8s32sQ32s32sI32sB32s")
SEEN = struct.Struct("<8s32sQI32s32s32s32s")
Q = b"DRGOBS01"
R = b"DRGSEEN1"
# Retained means a historical collection with a reserved exit. It must
# never be presented to a client expecting a public withdrawal receipt.
Q_RETAIN = b"DRGOBSR1"
R_RETAIN = b"DRGSEENR"
DOMAIN = b"dreggference/private-witness/v1"
FINAL = b"dreggference/encrypted-final/v1"
ZERO = bytes(32)
WINDOW = 30
CHAIN = bytes([2])*32 + bytes([1])*32 + bytes([3])*32
ASSET = bytes([9])*32


def require(test, reason):
    if not test:
        raise ValueError(reason)


def digest(*parts):
    return hashlib.sha256(b"".join(parts)).digest()


def _read(path, size, *, maximum=False, skip=0):
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as src:
        m = os.fstat(fd)
        require(stat.S_ISREG(m.st_mode) and m.st_size <= size + skip and
                (maximum or m.st_size == size + skip), "bad observer record")
        src.seek(skip)
        data = src.read(size + 1)
        require(len(data) == m.st_size - skip, "observer record changed")
        return data


def _openssl(*args):
    proc = subprocess.run(["openssl", *args], stdin=subprocess.DEVNULL,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=5)
    require(proc.returncode == 0, "observer signature or key rejected")
    return proc.stdout


def generate(private_pem, public_pem):
    """Create a fresh private test identity. Provision its public PEM separately."""
    private = _openssl("genpkey", "-algorithm", "ED25519")
    with os.fdopen(os.open(private_pem, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600), "wb") as f:
        f.write(private)
        f.flush()
        os.fsync(f.fileno())
    public = _openssl("pkey", "-in", private_pem, "-pubout")
    with Path(public_pem).open("xb") as f:
        f.write(public)
        f.flush()
        os.fsync(f.fileno())


def _signature(key, statement, sig=None):
    # Ed25519 needs a seekable input in OpenSSL 3. Only public verification
    # material and a domain-separated signed statement enter the tempdir.
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "statement"
        path.write_bytes(DOMAIN + statement)
        if sig is None:
            return _openssl("pkeyutl", "-sign", "-rawin", "-inkey", key, "-in", path)
        public = Path(tmp) / "public"
        public.write_bytes(key if isinstance(key, bytes) else _read(key, 256, maximum=True))
        signature = Path(tmp) / "sig"
        signature.write_bytes(sig)
        _openssl("pkeyutl", "-verify", "-rawin", "-pubin", "-inkey", public,
                 "-in", path, "-sigfile", signature)


def _address(word):
    chars = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
    text = ""
    n = int.from_bytes(word, "big")
    while n:
        n, digit = divmod(n, 58)
        text = chars[digit] + text
    return "1" * (len(word) - len(word.lstrip(b"\0"))) + text


def _contract(reservation, acceptance, leaf):
    require(reservation[:11] == b"DRGHLD01\1\0\0" and reservation[43:75] == leaf
            and reservation[115:123] == b"DRGASK01", "wrong lease")
    ticks, rate = struct.unpack_from("<IQ", reservation, len(reservation)-20)
    require(ticks in (1, 2, 3, 5) and rate == 2 and reservation[251:283] == ASSET
            and reservation[315:347] == reservation[-52:-20], "unexpected service terms")
    return digest(reservation, acceptance), ticks


def _job(job, payout):
    root = Path(job)
    leaf = bytes.fromhex(root.name)
    require(len(leaf) == 32 and root.name == leaf.hex(), "wrong leaf path")
    # Seek over the private channel secret and salt.
    pin, index = struct.unpack("<32sI", _read(root / "channel", 36, skip=56))
    require(pin == _read(root / "activation.pin", 32), "changed activation pin")
    binding, capacity = _contract(_read(root / "reservation", 4199),
                                  _read(root / "acceptance", 2420), leaf)
    credit = _read(root / "credit", 33)
    tick = credit[32]
    require(credit[:32] == leaf and tick <= min(4, capacity) and bool(tick) == payout,
            "inconsistent lease progress")
    voucher = b""
    if payout:
        voucher = _read(root / "earned", 108)
        require(voucher[:8] == b"DTIK0001" and int.from_bytes(voucher[72:76], "little") == tick,
                "different earned tick")
    return (pin, leaf, index, binding, tick, digest(voucher)), voucher


def request(job, phase):
    """Use retain for an operator's claim-only receipt, payout for immediate cash.
    Both refer to the first accepted channel spend, even after later exits.
    """
    require(phase in ("activate", "payout", "retain"), "unknown observation")
    values, _ = _job(job, phase != "activate")
    return QUERY.pack(Q_RETAIN if phase == "retain" else Q, secrets.token_bytes(32), int(time.time()), *values)


def _query(data):
    require(len(data) == QUERY.size, "bad observation length")
    magic, nonce, issued, pin, leaf, index, binding, tick, frame = QUERY.unpack(data)
    require((magic == Q or (magic == Q_RETAIN and tick)) and ZERO not in (nonce, leaf, pin, binding) and tick <= 4 and
            bool(tick) == (frame != digest(b"")) and index < 8192, "malformed challenge")
    require(-3 <= time.time() - issued <= WINDOW, "stale observation challenge")
    return pin, leaf, index, binding, tick, frame


def funding(query):
    return _query(query)[0].hex()


def _snapshot(ledger, pin):
    raw = _read(ledger / ("market-ledger-" + _address(pin)), 8 << 20, maximum=True)
    reserved = raw[:8] == b"DRGPLD02"
    require((reserved or raw[:8] == b"DRGPLD01") and raw[8:104] == CHAIN
            and digest(b"DREGGFI/SOLANA-D12/LEDGER/v1", raw) == pin,
            "wrong deployment or snapshot")
    pos = 168

    def take(length):
        nonlocal pos
        pos += length
        require(pos <= len(raw), "truncated snapshot")
        return raw[pos-length:pos]

    def number(limit):
        n = int.from_bytes(take(4), "little")
        require(n <= limit, "ledger table too large")
        return n

    def table(width, limit):
        rows = [take(width) for _ in range(number(limit))]
        keys = [row[:32] for row in rows]
        require(keys == sorted(set(keys)), "noncanonical ledger table")
        return {row[:32]: row[32:] for row in rows}

    leaves = [take(32) for _ in range(number(8192))]
    spent = set(table(32, 16384))
    locks = set(table(32, len(leaves)//2))
    assets = table(40, 1024)
    refunds = table(40, min(len(leaves), 2048))
    memos = []
    for _ in range(number(min(len(leaves), 2048))):
        raw_frame = take(number(2136))
        part = None
        if len(raw_frame) == 2136 and raw_frame[:9] == b"DRGJSM03\0":
            part = raw_frame[9]
        inner = raw_frame[10:] if part is not None else raw_frame
        require(len(inner) == 2126 and inner[:8] == b"DRGDISC2"
                and inner[-516:-512] == struct.pack("<I", 512)
                and part in (None, 0, 1), "malformed delivery")
        require(bool(memos and memos[-1][0] == 0) == (part == 1), "wrong frame order")
        memos.append((part, digest(raw_frame)))
    require(not memos or memos[-1][0] != 0, "unpaired delivery")
    tickets = table(64, len(refunds)) if reserved else {}
    require(bool(tickets) == reserved and ZERO not in tickets.values()
            and tickets.keys() <= refunds.keys()
            and len(leaves) + 3*len(tickets) <= 8192
            and len(spent) + 2*len(tickets) <= 16384, "invalid exit reservation")
    require(pos == len(raw) and ASSET in assets and ZERO not in spent | locks
            and ZERO not in leaves and refunds.keys() <= spent and len(refunds) <= len(memos),
            "inconsistent ledger tables")
    refs = [struct.unpack("<II", value) for value in refunds.values() if value != b"\xff"*8]
    require(len({i for i, _ in refs}) == len({j for _, j in refs}) == len(refs)
            and all(i < len(leaves) and j < len(memos) and
                    (memos[j][0] is None or (i > 0 and memos[j][0] == 1)) for i, j in refs),
            "bad refund placement")
    return leaves, spent, locks, assets, refunds, memos, tickets


def _debit(before, after):
    require(before.keys() == after.keys() and
            all(after[k] == value for k, value in before.items() if k != ASSET),
            "unrelated asset change")
    return int.from_bytes(before[ASSET], "little") - int.from_bytes(after[ASSET], "little")


def _tickets(old, current):
    """Verify the SDK reservation state machine on each private order append.
    The host authenticates the ticket owner and the proofs. The observer
    cannot derive an operator's opening or independently verify a signature
    from a commitment to its key and effect alone.
    """
    leaves, spent, locks, assets, refunds, memos, tickets = current
    added = tickets.keys() - old[6].keys()
    removed = old[6].keys() - tickets.keys()
    require(all(tickets[k] == old[6][k] for k in tickets.keys() & old[6].keys())
            and len(added) + len(removed) <= 1, "replaced exit reservation")
    if added:
        nf, = added
        n = len(leaves)-len(old[0])
        require(n in (1, 2) and locks == old[2] and assets == old[3]
                and spent - old[1] == {nf} and refunds.keys() - old[4].keys() == {nf}
                and [kind for kind, _ in memos[len(old[5]):]] == ([None] if n == 1 else [0, 1])
                and refunds[nf] == (b"\xff"*8 if n == 1 else struct.pack("<II", len(old[0])+1, len(old[5])+1)),
                "wrong reserved collection")
    if removed:
        require(len(leaves) == len(old[0])+3 and len(spent - old[1]) == 2
                and locks == old[2] and refunds == old[4] and memos == old[5]
                and _debit(old[3], assets) > 0, "wrong reserved exit")


def _history(ledger, pins, funding_pin, leaf, index, nf, tick, capacity, *, retain=False):
    old, terminal, funded = None, ZERO, False
    # Refuse oversized archives instead of holding the writer lock
    # indefinitely. This service uses a dedicated order ledger.
    budget = 128 << 20
    for pin in pins:
        budget -= (ledger / ("market-ledger-" + _address(pin))).lstat().st_size
        require(budget >= 0, "observer replay limit")
        current = _snapshot(ledger, pin)
        leaves, spent, locks, assets, refunds, memos, tickets = current
        if old:
            require(len(leaves) > len(old[0]) and leaves[:len(old[0])] == old[0]
                    and old[1] <= spent and old[2] <= locks and old[3].keys() <= assets.keys()
                    and old[4].items() <= refunds.items() and memos[:len(old[5])] == old[5],
                    "replacement of existing ledger history")
            _tickets(old, current)
        else:
            require(not tickets, "missing retained predecessor")
        if pin == funding_pin:
            require(index + 3 == len(leaves) and leaves[index] == leaf and nf not in spent
                    and (not old or index >= len(old[0])), "funding leaf or position mismatch")
            funded = True
        if nf in spent and terminal == ZERO:
            require(funded and tick and old and nf in refunds, "spent before admission")
            deliveries = 1 if tick == capacity else 2
            refund = b"\xff"*8 if deliveries == 1 else struct.pack("<II", len(old[0])+1, len(old[5])+1)
            require((nf in tickets) == retain and refunds[nf] == refund
                    and len(spent - old[1]) == (1 if retain else 3)
                    and len(leaves) == len(old[0]) + deliveries + (0 if retain else 3)
                    and [m[0] for m in memos[len(old[5]):]] == ([None] if deliveries == 1 else [0, 1])
                    and len(refunds) == len(old[4])+1
                    and locks == old[2] and _debit(old[3], assets) == (0 if retain else tick*2),
                    "wrong first spend effect")
            terminal = pin
        old = current
    require(funded, "missing funding checkpoint")
    return terminal


def _retain(directory, name, data):
    path = directory / name
    with tempfile.NamedTemporaryFile(dir=directory, delete=False) as out:
        out.write(data)
        out.flush()
        os.fsync(out.fileno())
    os.replace(out.name, path)


def _observe(ledger, state, query):
    pin, leaf, index, binding, tick, _ = _query(query)
    head = _read(ledger / "market-head", 32 * 8194, maximum=True)
    raw = head[:-32]
    require(raw and not len(raw) % 32 and digest(b"DREGGFI/LOCAL-MARKET/HEAD/v1", raw) == head[-32:],
            "bad market history")
    pins = [raw[i:i+32] for i in range(0, len(raw), 32)]
    require(len(set(pins)) == len(pins) and pin in pins, "not ordered")
    anchor = state / "anchor"
    require(anchor.exists() or not any(state.iterdir()), "lost observer checkpoint")
    if anchor.exists():
        count, committed = struct.unpack("<I32s", _read(anchor, 36))
        require(0 < count <= len(pins) and digest(raw[:32*count]) == committed,
                "observer detected rollback or fork")

    ref = _address(leaf)
    grant = _read(ledger / ("r1-grant-" + ref), 8481)
    nf = grant[45:77]
    identity = grant[77:166]
    reservation = grant[-4199:]
    grant_hash = digest(grant)
    job_hash, capacity = _contract(reservation, grant[166:2586], leaf)
    require(grant[2650:2682] == reservation[283:315] and grant[:9] == b"DRGR1G01\1" and grant[9:41] == pin and
            int.from_bytes(grant[41:45], "little") == index and nf != ZERO and
            digest(b"private-suffix-operator/v1", identity) == reservation[11:43]
            and identity[57:] == reservation[-84:-52] and binding == job_hash
            and tick <= min(4, capacity), "grant differs from operator request")
    final = ledger / ("r1-final-" + ref)
    if tick:
        seal = _read(final, 2452)
        final_hash = seal[:32]
        require(final_hash != ZERO and any(seal[32:]), "invalid payment decision")
    else:
        require(not final.exists(), "lease already finalized")
        seal, final_hash = b"", ZERO

    previous = state / ref
    if previous.exists():
        retained = _read(previous, 64)
        require(retained[:32] == grant_hash and retained[32:] in (ZERO, digest(seal)),
                "grant or payment decision changed")

    retain = query[:8] == Q_RETAIN
    terminal = _history(ledger, pins, pin, leaf, index, nf, tick, capacity, retain=retain)
    _retain(state, "anchor", struct.pack("<I32s", len(pins), digest(raw)))
    _retain(state, ref, grant_hash + (digest(seal) if seal else ZERO))
    return SEEN.pack(R_RETAIN if retain else R, digest(query), int(time.time()), len(pins), pins[-1], grant_hash,
                     final_hash, terminal)


def respond(ledger, state, private_pem, query):
    """For one order, preserve a single state directory across all observations."""
    ledger, state = Path(ledger), Path(state)
    _query(query)
    state.mkdir(mode=0o700, exist_ok=True)
    require(state.resolve() != ledger.resolve(), "observer state must be independent")
    flags = os.O_DIRECTORY | os.O_RDONLY | os.O_NOFOLLOW
    s = os.open(state, flags)
    try:
        require(os.fstat(s).st_uid == os.geteuid() and not os.fstat(s).st_mode & 0o077, "private observer state required")
        fcntl.flock(s, fcntl.LOCK_EX)
        l = os.open(ledger, flags)
        try:
            # Observe a single writer state. Never hold the market lock across
            # a signer subprocess or network IO. Retry a busy writer externally.
            fcntl.flock(l, fcntl.LOCK_SH | fcntl.LOCK_NB)
            statement = _observe(ledger, state, query)
            os.fsync(s)
        finally:
            os.close(l)
    finally:
        os.close(s)
    sig = _signature(private_pem, statement)
    require(len(sig) == 64, "expected Ed25519 signature")
    return statement + sig


def verify(public_pem, query, reply, job=None):
    """Only verify a newly issued local request, never a peer-supplied challenge."""
    values = _query(query)
    tick = values[4]
    require(len(reply) == SEEN.size + 64, "wrong receipt length")
    statement, sig = reply[:-64], reply[-64:]
    _signature(public_pem, statement, sig)
    magic, challenge, observed, height, head, grant, final, terminal = SEEN.unpack(statement)
    retain = query[:8] == Q_RETAIN
    require(magic == (R_RETAIN if retain else R) and challenge == digest(query) and 0 < height <= 8193
            and -3 <= time.time() - observed <= WINDOW and ZERO not in (head, grant),
            "invalid or stale witness")
    if job is not None:
        current, voucher = _job(job, tick != 0)
        require(values == current, "operator evidence changed")
    if tick:
        require(job is not None, "payout verification requires the retained voucher")
        require(final == digest(FINAL, grant, voucher), "voucher does not match final decision")
    else:
        require(final == ZERO and terminal == ZERO, "closed before service")
    return dict(height=height, head=head.hex(), tick=tick, spent=terminal != ZERO,
                retained=retain and terminal != ZERO,
                terminal=terminal.hex() if terminal != ZERO else None)
