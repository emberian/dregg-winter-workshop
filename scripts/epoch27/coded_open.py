#!/usr/bin/env python3
"""Open-weight projection check. Exact arithmetic and storage counts, no timing claims."""
import json
import math
from fractions import Fraction

from plan import BONSAI

Q = (1 << 58) - 9 * (1 << 28) + 1


def evaluate(coeffs, x, p):
    y = 0
    for c in reversed(coeffs):
        y = (x * y + c) % p
    return y


def product(x, w, p):
    assert len(x) == len(w)
    return [sum(a * b for a, b in zip(x, col)) % p for col in zip(*w)]


def test():
    # A maximum-root nonzero residual polynomial of degree seven.
    p = 257
    error = [1]
    for root in range(7):
        error = [(a - root * b) % p for a, b in zip([0] + error, error + [0])]
    assert sum(evaluate(error, t, p) == 0 for t in range(32)) == 7

    w = [[(i * 3 + j) % 11 for j in range(8)] for i in range(8)]
    x = list(range(8))
    y = product(x, w, p)
    wrong = [(a + b) % p for a, b in zip(y, error)]

    def accepted(x, y):
        return sum(evaluate(y, t, p) ==
                   sum(a * evaluate(row, t, p) for a, row in zip(x, w)) % p
                   for t in range(32))

    assert accepted(x, y) == 32
    assert accepted(x, wrong) == 7
    # Omitting a square gate leaves both products valid in isolation.
    wrong_final = product(y, w, p)
    assert accepted(y, wrong_final) == 32
    assert product([a*a % p for a in y], w, p) != wrong_final
    assert (2**128 - 1) // ((Q - 1)**2) == 4096
    assert (2**127 - 1) // ((Q - 1)*2**63) == 64


def costs():
    matrices = BONSAI + ((5120, 248320),)
    # Adjacent rows of one committed trace share challenges. Each sampled
    # symbol is compared individually. No field-weighted sparse sum.
    samples = 64
    raw = sum(k*n for k, n in matrices)
    projected = samples * sum(k for k, n in matrices)
    assert len(matrices) == 257 and raw == 25_598_361_600
    return dict(
        fixed_one_bad_response_at_1pct_audit_miss=0.99,
        bad_responses_for_99pct_detection=math.ceil(math.log(.01) / math.log(.99)),
        one_of_2309_bad_rows_check_64_miss=float(Fraction(2309-samples, 2309)),
        rs4_bound_for_one_fixed_bad_row=f"< 2^-{2*samples}",
        raw_matrix_entries=raw, encoded_residues=4*raw,
        encoded_u64_GiB=4*raw*8/2**30,
        selected_columns_u64_MiB=projected*8/2**20,
        selected_columns_58bit_bytes=projected*58//8,
    )


if __name__ == "__main__":
    test()
    print(json.dumps(costs(), indent=2))
