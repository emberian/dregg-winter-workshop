"""Checks for sha256_bqs: the system accepts exactly the honest witness's
local neighbourhood that it should, against hashlib.  Run: python3 test_sha256_bqs.py"""
import hashlib
import os
import random
import struct
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sha256_bqs as S  # noqa: E402


def honest_witness_satisfies_for_random_messages():
    rng = random.Random(1)
    for length in (0, 1, 31, 32, 54, 55):
        msg = bytes(rng.randrange(256) for _ in range(length))
        b = S.build(hashlib.sha256(msg).digest(), length, msg)
        assert S.check(b, b.w), length


def statement_shape_does_not_depend_on_message_or_digest():
    a = S.build(hashlib.sha256(b"x" * 55).digest(), 55, b"x" * 55)
    b = S.build(hashlib.sha256(b"other").digest(), 55)  # no witness tracked
    assert S.stats(a) == S.stats(b)


def flipped_digest_bit_rejects_honest_witness():
    msg = b"y" * 55
    d = bytearray(hashlib.sha256(msg).digest())
    for byte in (0, 17, 31):
        dd = bytearray(d)
        dd[byte] ^= 0x10
        b = S.build(bytes(dd), 55, msg)              # witness from the true msg
        assert not S.check(b, b.w), byte


def every_single_wire_flip_breaks_some_constraint():
    """No unknown is free: flipping any one bit of the honest witness violates
    a constraint that mentions it (catches unconstrained wires and encodings
    whose fresh bits are not determined by their inputs)."""
    msg = b"z" * 55
    b = S.build(hashlib.sha256(msg).digest(), 55, msg)
    touches = [[] for _ in range(b.n + 1)]
    for k, (prods, rhs) in enumerate(b.cons):
        ws = set(rhs.t)
        for x, y in prods:
            ws |= set(x.t) | set(y.t)
        for i in ws:
            touches[i].append(k)

    def holds(k, w):
        prods, rhs = b.cons[k]
        return sum(x.ev(w) * y.ev(w) for x, y in prods) % S.Q == rhs.ev(w) % S.Q

    w = list(b.w)
    for i in range(1, b.n + 1):
        assert touches[i], f"wire {i} is in no constraint"
        w[i] ^= 1
        assert not all(holds(k, w) for k in touches[i]), f"wire {i} flip undetected"
        w[i] ^= 1


def wrong_message_fails_for_other_digest():
    m1, m2 = b"a" * 55, b"b" * 55
    b = S.build(hashlib.sha256(m1).digest(), 55, m2)
    assert not S.check(b, b.w)


if __name__ == "__main__":
    for t in (honest_witness_satisfies_for_random_messages,
              statement_shape_does_not_depend_on_message_or_digest,
              flipped_digest_bit_rejects_honest_witness,
              every_single_wire_flip_breaks_some_constraint,
              wrong_message_fails_for_other_digest):
        t()
        print("ok", t.__name__)
    print(S.stats(S.build(hashlib.sha256(b"").digest(), 55)))
