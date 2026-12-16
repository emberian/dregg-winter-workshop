#!/usr/bin/env python3
"""Small M31 Prony locator for *authenticated* local transition residuals.

This is an algebra harness, not a proof that a prover's syndromes describe
the committed model execution. Run: python3 scripts/epoch27/trajectory_locator.py
"""

import json
import random
from pathlib import Path

P = (1 << 31) - 1
ROWS = 16                 # prompt + answer-input positions in seam fixture
LAYERS = 64
G = 7
S = 4
ROOT = Path(__file__).resolve().parents[2]


def inv(x):
    if x % P == 0:
        raise ValueError("singular field matrix")
    return pow(x, P - 2, P)


def node(row, layer):
    if not (0 <= row < ROWS and 0 <= layer < LAYERS):
        raise ValueError("coordinate outside pinned schedule")
    # q_tl = alpha^t beta^l, alpha=G, beta=G^ROWS.
    return pow(G, row + ROWS * layer, P)


DOMAIN = {(row, layer): node(row, layer)
          for layer in range(LAYERS) for row in range(ROWS)}
assert len(set(DOMAIN.values())) == ROWS * LAYERS, "node collision"


def moments(residual, count):
    """Direct row scan; coefficients are signed integers reduced into M31."""
    out = [0] * count
    for coord, coefficient in residual.items():
        q = DOMAIN[coord]
        power = 1
        for k in range(count):
            out[k] = (out[k] + coefficient * power) % P
            power = power * q % P
    return out


def solve(matrix, rhs):
    """Square field Gaussian elimination; None denotes rank deficiency."""
    n = len(rhs)
    a = [[x % P for x in row] + [rhs[i] % P]
         for i, row in enumerate(matrix)]
    for col in range(n):
        pivot = next((r for r in range(col, n) if a[r][col]), None)
        if pivot is None:
            return None
        a[col], a[pivot] = a[pivot], a[col]
        scale = inv(a[col][col])
        a[col] = [x * scale % P for x in a[col]]
        for r in range(n):
            if r != col:
                scale = a[r][col]
                a[r] = [(x - scale * y) % P
                        for x, y in zip(a[r], a[col])]
    return [row[-1] for row in a]


def locate(syndrome, budget=S):
    """Recover <=budget locations and amplitudes from exactly 2*budget moments.

    Returns None if no sparse explanation exists. A returned explanation is
    algebraic only: arbitrary dense errors can share a short syndrome.
    """
    if len(syndrome) != 2 * budget:
        raise ValueError("need exactly 2s moments")
    syndrome = [x % P for x in syndrome]
    if not any(syndrome):
        return {}
    for degree in range(1, budget + 1):
        # Q(X)=c0+c1 X+...+X^degree annihilates the node sequence.
        matrix = [[syndrome[i + j] for j in range(degree)]
                  for i in range(degree)]
        rhs = [-syndrome[i + degree] for i in range(degree)]
        coeffs = solve(matrix, rhs)
        if coeffs is None:
            continue
        if any((syndrome[k + degree] +
                sum(coeffs[j] * syndrome[k + j] for j in range(degree))) % P
               for k in range(2 * budget - degree)):
            continue
        roots = [coord for coord, q in DOMAIN.items()
                 if (pow(q, degree, P) +
                     sum(c * pow(q, j, P) for j, c in enumerate(coeffs))) % P == 0]
        if len(roots) != degree:
            continue
        amplitudes = solve([[pow(DOMAIN[coord], k, P) for coord in roots]
                            for k in range(degree)], syndrome[:degree])
        if amplitudes is None or any(a == 0 for a in amplitudes):
            continue
        answer = dict(zip(roots, amplitudes))
        if moments(answer, 2 * budget) == syndrome:
            return answer
    return None


def validate(candidate, extra_moments, direct_residual=None):
    """Extra independent identities; direct oracle is available only locally."""
    if candidate is None:
        return False
    if moments(candidate, 2 * S + len(extra_moments))[2 * S:] != extra_moments:
        return False
    if direct_residual is not None:
        actual = {coord: value % P for coord, value in direct_residual.items()
                  if value % P}
        return candidate == actual
    return True


def run():
    fixture = json.loads((ROOT / "docs/notes/trajectory-seam.json").read_text())
    bad = fixture["per_layer"]["one_bad"]
    assert len(bad) == LAYERS and [(i, x) for i, x in enumerate(bad) if x] == [(37, 6)]
    # The JSON records counts, not the six residual vectors. Use their exact
    # support (absolute positions 10..15) with synthetic nonzero amplitudes.
    seam = {(row, 37): row - 8 for row in range(10, 16)}
    assert len(seam) == 6 and all(seam.values())
    cases = {
        "single_layer37_row": {(10, 37): 9},
        "four_locations": {(10, 37): 9, (15, 37): -3,
                           (4, 2): 17, (0, 63): 5},
    }
    for name, residual in cases.items():
        m = moments(residual, 12)
        got = locate(m[:8])
        assert got == {c: v % P for c, v in residual.items()}
        assert validate(got, m[8:], residual)
        print(f"{name}: located={sorted(got)} validated=True")

    rng = random.Random(20261216)
    coordinates = list(DOMAIN)
    for size in range(S + 1):
        for _ in range(12):
            residual = {c: rng.randrange(1, P)
                        for c in rng.sample(coordinates, size)}
            m = moments(residual, 12)
            got = locate(m[:8])
            assert got == residual and validate(got, m[8:], residual)
    print("random_sparse: 60 cases, support 0..4, recovered and validated")

    dense_m = moments(seam, 12)
    dense_guess = locate(dense_m[:8])
    assert not validate(dense_guess, dense_m[8:], seam)
    six_guess = locate(dense_m, budget=6)
    assert six_guess == seam
    print(f"fixture_support_six_rows: s=4_candidate={dense_guess is not None} validated=False")
    print("fixture_support_six_rows: s=6_located=True using_twelve_moments=True")

    # Nine nonzero coordinates admit a nonzero vector annihilating eight
    # moments. This defeats any accept rule based on the 2s values alone.
    coords = [(row, 37) for row in range(9)]
    v = solve([[pow(DOMAIN[c], k, P) for c in coords[:8]]
               for k in range(8)], [-pow(DOMAIN[coords[8]], k, P)
                                    for k in range(8)])
    invisible = dict(zip(coords, v + [1]))
    assert all(invisible.values())
    hidden = moments(invisible, 9)
    assert hidden[:8] == [0] * 8 and hidden[8] != 0
    assert locate(hidden[:8]) == {} and not validate({}, hidden[8:])
    print("eight_moment_kernel: invisible=True ninth_moment_detects=True")

    # A fixed channel scalar u=(1,1) loses vector residual (1,-1).
    assert (1 + (P - 1)) % P == 0
    print("fixed_channel_fold: (1,-1) dot (1,1)=0")

    # Reduction is not an injective encoding of unbounded real/integer errors.
    assert moments({(10, 37): P}, 8) == [0] * 8
    assert moments({(10, 37): -2}, 8) == moments({(10, 37): P - 2}, 8)
    print("field_wrap: coefficient_P_vanishes=True")


if __name__ == "__main__":
    run()
