"""Shared SDW1 and SFR2 fixture controls for the compact and folded readers."""
import struct


def changed_sibling(data, *, three_stage=False):
    # SDW1, three nodes, two intermediate states. Skip the four
    # length-prefixed reductions to the original Slab opening.
    bad = bytearray(data)
    at = 8 + 2 * 32
    if three_stage:
        if bad[:8] != b"SFR2" + bytes(4) or bad[at:at+8] != b"SDF2" + bytes(4):
            raise ValueError("expected folded join")
        at += 8
    elif bad[:8] != b"SDW1" + bytes(4):
        raise ValueError("expected SDW1")

    def count():
        nonlocal at
        n, = struct.unpack_from("<Q", bad, at)
        at += 8
        return n

    for _ in range(3 if three_stage else 4):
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
    if count() != (3 if three_stage else 2):
        raise ValueError("wrong number of stages")
    for stride in [8, 40]:
        n = count()
        at += n * stride
    if not count() or at + 48 > end:
        raise ValueError("expected lower path sibling")
    bad[at] ^= 1
    return bad
