"""Price a possible new frame for the archived 32-call payment. No proof changes."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from struct import unpack_from

FRAME = Path(__file__).resolve().parents[2] / "dreggference/web/src/flows/payment-32.ssp1"
PIN = "953ccf80397683168058723be68eb1ec2ffff6d1a99cdce111a95771d2a5eaa5"
Q = 116


def maximum(height, distinct):
    """Sharp for exactly this many distinct leaves, not an upper bound on draws."""
    if not 0 < distinct <= 1 << height:
        raise ValueError("bad leaf count")
    k = (distinct - 1).bit_length()
    return (1 << k) - distinct + distinct * (height - k)


def siblings(height, indices):
    live = set(indices)
    count = 0
    for _ in range(height):
        count += sum((i ^ 1) not in live for i in live)
        live = {i // 2 for i in live}
    assert live == {0}
    return count


def variable_bytes(q0, q1, s0, s1):
    # Each distinct first-stage value supplies one second-stage symbol.
    assert 0 < q1 <= q0 <= min(Q, 16 * q1)
    return 64 * 8 * q0 + 40 * (16 * q1 - q0) + 48 * (s0 + s1)


def ceiling():
    # Compare every possible pair of distinct counts, including repeated draws.
    return max((variable_bytes(q0, q1, maximum(19, q0), maximum(15, q1)), q0, q1)
               for q0 in range(1, Q + 1)
               for q1 in range((q0 + 15) // 16, q0 + 1))


def archived(frame):
    # Independent counted-wire audit of this one pinned capture. Trust
    # comes from the native verifier, not this length calculation.
    assert sha256(frame).hexdigest() == PIN
    word = lambda at: unpack_from("<Q", frame, at)[0]
    assert frame[8:16] == b"SSP1" + bytes(4)
    assert frame[160:168] == b"SPO2" + bytes(4) and word(216) == 0
    assert not any(frame[8 + word(0):])
    pos = 224
    for count, stride in ((1, 64 * 40), (22, 80), (10, 80), (1, 48), (4097, 40)):
        assert word(pos) == count
        pos += 8 + count * stride
    assert word(pos) == 2
    pos += 8
    counts = []
    for stride in [8, 40, 48] * 2:
        counts.append(word(pos))
        pos += 8 + counts[-1] * stride
    assert pos + 16 == 160 + word(152) and word(pos + 8) == 0
    base, ext0, s0, base1, ext, s1 = counts
    assert not ext0 and not base1 and base % 64 == 0
    q0 = base // 64
    assert (ext + q0) % 16 == 0
    q1 = (ext + q0) // 16
    assert s0 <= maximum(19, q0) and s1 <= maximum(15, q1)
    return word(0), variable_bytes(q0, q1, s0, s1), (q0, q1, s0, s1)


def main():
    for h in range(5):
        leaves = range(1 << h)
        for q in range(1, len(leaves) + 1):
            assert maximum(h, q) == max(siblings(h, ids) for ids in combinations(leaves, q))
    top, q0, q1 = ceiling()
    # One representative in every six-bit prefix, plus a second in 52
    # prefixes. Both stages attain their separate maxima simultaneously.
    spread = [(i * 2 + j) << 12 for i in range(64) for j in range(1 + (i < 52))]
    for draws in [spread, [0] * Q, list(range(Q)), [0, 1, 15, 16] * 29]:
        a = set(draws)
        b = {i >> 4 for i in a}
        size = variable_bytes(len(a), len(b), siblings(19, a), siblings(15, b))
        assert size <= top and (draws != spread or size == top)
    frame = FRAME.read_bytes()
    proof, variable, counts = archived(frame)
    fixed = proof - variable
    old = 8 + fixed + Q * (64 * 8 + 16 * 40 + (19 + 15) * 48)
    assert old == len(frame)
    print(f"observed {counts=} proof={proof} fixed={fixed}")
    print(f"maximum distinct=({q0},{q1}) siblings=({maximum(19,q0)},{maximum(15,q1)})")
    print(f"old frame={old} candidate={8+fixed+top} saved={old-8-fixed-top}")


if __name__ == "__main__":
    main()
