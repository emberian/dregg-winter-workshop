"""Shared SDW1 fixture controls for the compact and folded readers."""
import struct


def changed_sibling(data):
    # SDW1, three nodes, two intermediate states. Skip the four
    # length-prefixed reductions to the original Slab opening.
    bad = bytearray(data)
    if bad[:8] != b"SDW1" + bytes(4):
        raise ValueError("expected SDW1")
    at = 8 + 2 * 32

    def count():
        nonlocal at
        n, = struct.unpack_from("<Q", bad, at)
        at += 8
        return n

    for _ in range(4):
        n = count()
        at += n
    n = count()
    end = at + n
    if bad[at:at+8] != b"SPO2" + bytes(4):
        raise ValueError("expected Slab opening")
    at += 8 + 48
    if count() != 0:
        raise ValueError("unexpected claim batch")
    for stride in [64 * 40, 80, 80, 48, 40]:
        n = count()
        at += n * stride
    if count() != 2:
        raise ValueError("expected two stages")
    for stride in [8, 40]:
        n = count()
        at += n * stride
    if not count() or at + 48 > end:
        raise ValueError("expected lower path sibling")
    bad[at] ^= 1
    return bad
