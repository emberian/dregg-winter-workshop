"""Exhaust the scalar fold in GF(32)/GF(2) and count Quarter pad dimensions."""


def mul(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & 32:
            a ^= 0b100101  # z^5 + z^2 + 1
    return out


def fold(d, b, s):
    return d ^ mul(s, d ^ b)


def check():
    field = range(32)
    for s in range(1, 32):
        assert {mul(s, b) for b in field} == set(field)
        inv = next(i for i in field if mul(s, i) == 1)
        for d in field:
            # Nonzero scalar functional on one coefficient, normalized to 1.
            assert sum((d ^ mul(s, b)) == d for b in field) == 1
            for b in field:
                y = fold(d, b, s)
                assert mul(inv, y ^ mul(1 ^ s, d)) == b
    # Fix both claim discrepancies before drawing the extra challenge.
    assert max(sum(fold(d, b, s) == 0 for s in range(2, 32))
               for d in range(1, 32) for b in field) == 1
    print("GF(32): uncorrected 1/32, recovery 31/31 multipliers, "
          "at most 1/30 interior challenges cancel a false data claim")
    for data, pads, blind, width in [(24, 72, 8, 456), (18, 57, 5, 424)]:
        free = data * (pads - 56) + (blind - 5) * (width - 56)
        print(f"{data}+{blind} rows: {free} K words after samples and projection")
    minimum = 128 - 56 - 2 * 5
    assert minimum > 18
    print(f"conditional one-row lane image >= {minimum * 64} bits, "
          f"new free pads <= {18 * 64} bits")


if __name__ == "__main__":
    check()
