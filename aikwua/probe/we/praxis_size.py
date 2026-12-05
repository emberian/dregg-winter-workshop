"""Ciphertext size and cost of Praxis (ePrint 2026/2971) for a BQS of a given
shape, from Proposition 5.7 and Section 6.3, at the Table 4 parameters.

The formulas are transcribed from the paper; `paper_check()` reproduces the
paper's own numbers at its statement (N = 391,693, n_c = 1,694, F_max = 2,047)
before anything else is trusted.
"""
from math import log2

# Table 4 (lambda = 100).
D_R, K_ROWS = 64, 71
N_FORMS = (K_ROWS + 1) * D_R          # n = 4608
K1, K2 = 192, 12
J, JP = 11, 11                        # quotient / remainder chunks
G = 1736375024658487


def shape(N, nc, fmax):
    nu = 1 << fmax.bit_length()       # least power of two above F_max (2,047 -> 2^11)
    nc = -(-nc // JP) * JP            # pad with tautologies so J' | n_c
    D = N + 2 + nu * nc
    delta = -(-(D + 4) // J)
    n1 = (2 * K1 + 1) * (N + 1) + delta + (nu - 1) * nc // JP
    n2 = 6 * K2 * (N + 1) + 3 * K2 + 3 * N_FORMS // 2 * (J + JP) + 13 * N_FORMS - 8
    return {"N": N, "n_c": nc, "nu": nu, "D": D, "n1_G1": n1, "G2": 2 * n2}


def ciphertext_bytes(s):
    """Point-compressed: 32 B per G1, 64 B per G2, plus one GT element (384 B).
    (The paper's Koshelev batch compression is about 1% smaller; see paper_check.)"""
    return 32 * s["n1_G1"] + 64 * s["G2"] + 384


def search_mults(N):
    """Expected multiplications of the search: 6 per candidate, candidates
    ~ 2^29.4 at N = 391,693, scaling as N^(1/4) (Corollary 5.8)."""
    return 6 * 2 ** 29.4 * (N / 391693) ** 0.25


def enc_mults(s, nnz):
    """Section 6.3: one fixed-base scalar multiplication per group element
    (11 affine additions of 6 mults in G1, 10 of 15 in G2, inversions amortised)
    plus about one mult per nonzero coefficient of the system."""
    return s["n1_G1"] * 11 * 6 + s["G2"] * 10 * 15 + nnz


def paper_check():
    s = shape(391693, 1694, 2047)
    assert s["D"] == 3861007            # Table 4: D = N + 2 + nu n_c
    assert -(-(s["D"] + 4) // J) == 351001  # Table 4: J Delta = D + 4
    lg1, lg2 = log2(s["n1_G1"]), log2(s["G2"])
    gib = ciphertext_bytes(s) / 2 ** 30
    # Paper: 2^27.2 elements of G1, 2^25.8 of G2, 7.88 GiB (Section 6.3).
    assert abs(lg1 - 27.2) < 0.05 and abs(lg2 - 25.8) < 0.05, (lg1, lg2)
    assert abs(gib - 7.88) / 7.88 < 0.03, gib
    # Paper: encryption ~2^34.2 mults with ~2^30.0 nonzero coefficients.
    em = log2(enc_mults(s, 2 ** 30))
    assert abs(em - 34.2) < 0.3, em
    return {"log2_G1": lg1, "log2_G2": lg2, "GiB": gib, "log2_enc_mults": em}


if __name__ == "__main__":
    import json
    import os
    import sys
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    print("paper statement:", json.dumps(paper_check()))
    import sha256_bqs as S
    import hashlib
    b = S.build(hashlib.sha256(b"").digest(), 55)
    st = S.stats(b)
    for k in (1, 2, 4, 8, 20, 45):
        # k independent compressions: unknowns, constraints and nonzeros add.
        N, nc, nnz = k * st["unknowns"], k * st["constraints"], k * st["nonzeros"]
        s = shape(N, nc, st["fmax"])
        print(json.dumps({"compressions": k, **s,
                          "GiB": round(ciphertext_bytes(s) / 2 ** 30, 3),
                          "log2_enc_mults": round(log2(enc_mults(s, nnz)), 2),
                          "log2_search_mults": round(log2(search_mults(N)), 2)}))
