"""Append-only public agent history and locally extendable inclusion witnesses.

Follows the peak order and carry rule in panzk-zkvm/src/mmr.rs. This
version uses its own SHA-256 domain and binds the absolute leaf index.
The caller supplies application-scoped canonical record bytes and pins the
expected head independently. A root alone cannot recover a missing record.
"""

from hashlib import sha256
from hmac import compare_digest


_DOMAIN = b"PanZK/public-agent/history/v1\x00"
LIMIT = 1 << 64


def _number(n, maximum=LIMIT):
    if type(n) is not int or not 0 <= n <= maximum:
        raise ValueError("invalid history position")
    return n


def _digest(text):
    if type(text) is not str or len(text) != 64:
        raise ValueError("expected a SHA-256 hex digest")
    raw = bytes.fromhex(text)
    if raw.hex() != text:
        raise ValueError("noncanonical digest")
    return raw


def _digests(values, size):
    if type(values) is not list or len(values) != size:
        raise ValueError("wrong history proof or frontier length")
    return [_digest(value) for value in values]


def _leaf(index, record):
    if type(record) is not bytes:
        raise ValueError("expected canonical record bytes")
    # The record is the only variable-width field, always last.
    h = sha256(_DOMAIN + b"L" + index.to_bytes(8, "big"))
    h.update(record)
    return h.digest()


def _node(height, left, right):
    return sha256(_DOMAIN + b"N" + bytes([height]) + left + right).digest()


def _bag(count, peaks):
    # Nine bytes allow the final count 2**64. Peak heights are exactly the
    # set bits of count in descending order, so no explicit shape is needed.
    return sha256(_DOMAIN + b"R" + count.to_bytes(9, "big") + b"".join(peaks)).digest()


def _frontier(state):
    if type(state) is not dict or state.keys() != {"count", "peaks"}:
        raise ValueError("invalid history checkpoint")
    count = _number(state["count"])
    peaks = _digests(state["peaks"], count.bit_count())
    if len(set(peaks)) != len(peaks):
        raise ValueError("duplicate peaks")
    return count, peaks


def initial():
    return {"count": 0, "peaks": []}


def root(state):
    return _bag(*_frontier(state)).hex()


def _push(count, peaks, record, index=None, path=None, *, tracked=None):
    """Merge the new leaf into a private frontier and update retained paths."""
    if count == LIMIT:
        raise OverflowError("history exhausted")
    carry = _leaf(count, record)
    height = 0
    while count >> height & 1:
        left = peaks.pop()
        # At height h, the rightmost 2**h leaves form carry. Its left
        # neighbour is a complete subtree ending just before that interval.
        width = 1 << height
        if index is not None and index >= count + 1 - 2 * width:
            path.append(left if index >= count + 1 - width else carry)
        height += 1
        if tracked:
            for ordinal, siblings in tracked.items():
                if ordinal >= count + 1 - 2 * width:
                    siblings.append(left if ordinal >= count + 1 - width else carry)
        carry = _node(height, left, carry)
    peaks.append(carry)
    return count + 1


def append(state, record):
    """Return a new checkpoint without reading earlier records or mutating state."""
    count, peaks = _frontier(state)
    count = _push(count, peaks, record)
    return {"count": count, "peaks": [p.hex() for p in peaks]}


def _locate(count, index):
    _number(index, _number(count) - 1)
    offset = 0
    rank = 0
    for height in range(count.bit_length() - 1, -1, -1):
        width = 1 << height
        if count & width:
            if index < offset + width:
                return rank, height
            offset += width
            rank += 1
    raise AssertionError("validated index outside history")


def _proof(count, index, path, peaks):
    rank, height = _locate(count, index)
    assert len(path) == height
    return {"path": [p.hex() for p in path],
            "peaks": [p.hex() for i, p in enumerate(peaks) if i != rank]}


def new_witness(state, record):
    """Witness for the new record at the head returned by append(state, record)."""
    count, peaks = _frontier(state)
    path = []
    length = _push(count, peaks, record, count, path)
    return _proof(length, count, path, peaks)


def prove(records, index):
    """Make an inclusion witness from an archive using at most 64 peaks."""
    _locate(len(records), index)
    peaks, path = [], []
    for count, record in enumerate(records):
        _push(count, peaks, record, index if count >= index else None, path)
    return _proof(len(records), index, path, peaks)


def _branch(index, record, path):
    acc = _leaf(index, record)
    yield acc
    # Each peak starts at a multiple of its width. The low bits of the
    # absolute index therefore give the directions, bottom-up.
    for i, sibling in enumerate(path):
        left, right = (sibling, acc) if index >> i & 1 else (acc, sibling)
        acc = _node(i + 1, left, right)
        yield acc


def _open(root_hex, count, index, record, proof):
    expected = _digest(root_hex)
    rank, height = _locate(count, index)
    if type(proof) is not dict or proof.keys() != {"path", "peaks"}:
        raise ValueError("invalid history proof")
    path = _digests(proof["path"], height)
    peaks = _digests(proof["peaks"], count.bit_count() - 1)
    if len(set(path + peaks)) != len(path) + len(peaks):
        raise ValueError("duplicate history siblings")
    acc = list(_branch(index, record, path))[-1]
    peaks.insert(rank, acc)
    if not compare_digest(expected, _bag(count, peaks)):
        raise ValueError("history root mismatch")
    return peaks, path


def verify(root_hex, count, index, record, proof):
    """Authenticate exactly one answer against the caller's pinned count and root."""
    try:
        _open(root_hex, count, index, record, proof)
    except ValueError:
        return False
    return True


def project_path(root_hex, count, index, donor, donor_record, donor_proof):
    """Project one current opening to the upper siblings for another index.

    The wire contains the shared path from the fork up, then all other
    peaks. Its length determines the fork. No donor payload is required
    at the receiver. For a fixed head and target, shorter projections
    are suffixes of longer ones.
    """
    peaks, fresh = _open(root_hex, count, donor, donor_record, donor_proof)
    rank, _ = _locate(count, index)
    if index == donor:
        suffix = fresh
    elif _locate(count, donor)[0] == rank:
        fork = (donor ^ index).bit_length() - 1
        sibling = list(_branch(donor, donor_record, fresh[:fork]))[-1]
        suffix = [sibling] + fresh[fork + 1:]
    else:
        suffix = []
    return b"".join(suffix + peaks[:rank] + peaks[rank + 1:])


def try_graft(old_root, old_count, index, record, proof, root_hex, count, wire):
    """Attempt a renewal with untrusted advice and independent old and new heads.

    Only a verified opening is a positive result. None could mean stale
    siblings, insufficient information or dishonest advice. It cannot
    establish that a receipt is absent or that an archive is unavailable.
    """
    old_peaks, path = _open(old_root, old_count, index, record, proof)
    _digest(root_hex)
    _, height = _locate(count, index)
    if count < old_count:
        raise ValueError("receipt count rollback")
    other = count.bit_count() - 1
    if (type(wire) is not bytes or len(wire) % 32 or
            not other <= len(wire) // 32 <= other + height):
        raise ValueError("invalid projected path length")
    fork = height + other - len(wire) // 32
    # Below the fork we only have the old opening. While a former
    # right peak grows leftward its old frontier supplies those siblings.
    old_rank, _ = _locate(old_count, index)
    while len(path) < fork:
        if (index >> len(path)) & 1 == 0:
            return None
        old_rank -= 1
        path.append(old_peaks[old_rank])
    hashes = [item.hex() for item in path[:fork]]
    hashes.extend(wire[i:i+32].hex() for i in range(0, len(wire), 32))
    candidate = {"path": hashes[:height], "peaks": hashes[height:]}
    return candidate if verify(root_hex, count, index, record, candidate) else None


def graft(old_root, old_count, index, record, proof,
          root_hex, count, donor, donor_record, donor_proof):
    """Use two checked receipts. This establishes membership, never continuity."""
    wire = project_path(root_hex, count, index, donor, donor_record, donor_proof)
    return try_graft(old_root, old_count, index, record, proof, root_hex, count, wire)


def advance(root_hex, count, index, record, proof, suffix):
    """Authenticate an old witness and roll it forward using only appended records.

    Verify the result against the independently accepted new head before
    using it. This function does not decide which suffix is authoritative.
    """
    peaks, path = _open(root_hex, count, index, record, proof)
    for item in suffix:
        count = _push(count, peaks, item, index, path)
    return _proof(count, index, path, peaks)
