#!/usr/bin/env python3
"""Route F (commit, then masked linear fingerprint) on a toy instance: n = 3f+1, degree 2f.

A fingerprint in K = GF(3329^m) of a share vector over GF(3329) is m independent GF(3329)-linear
fingerprints, and a degree-2f polynomial over K is m polynomials over GF(3329); the script uses that form.

Cases:
  1 everyone honest                      -> all fingerprints lie on one degree-2f polynomial, every release verifies
  2 corrupt j posts a wrong fingerprint  -> the n fingerprints are not on one degree-2f polynomial (detected)
  3 corrupt j committed a wrong share    -> posts the true fingerprint, then cannot open: release rejected
  4 f corrupt validators, seeing the honest fingerprints first, post fingerprints on a second polynomial
    through f+1 honest points -> two (2f+1)-subsets are each consistent: the test alone cannot say who lied
"""
import hashlib, random

Q = 3329


def ev(coefs, x):
    acc = 0
    for c in reversed(coefs):
        acc = (acc * x + c) % Q
    return acc


def interp_eval(pts, x0):
    tot = 0
    for j, (xj, yj) in enumerate(pts):
        num = den = 1
        for i, (xi, _) in enumerate(pts):
            if i != j:
                num = num * (x0 - xi) % Q
                den = den * (xj - xi) % Q
        tot = (tot + yj * num * pow(den, -1, Q)) % Q
    return tot


def on_one_poly(pts, deg):
    base = pts[: deg + 1]
    return all(interp_eval(base, x) == y for x, y in pts[deg + 1:])


def leaf(j, sigma, mu):
    return hashlib.shake_256(repr((j, sigma, mu)).encode()).digest(16)


def main(f=5, dim=24, m=4, seed=3):
    rng = random.Random(seed)
    n, D = 3 * f + 1, 2 * f
    xs = list(range(1, n + 1))
    S = [[rng.randrange(Q) for _ in range(D + 1)] for _ in range(dim)]          # share polynomials, one per coordinate
    Mk = [[rng.randrange(Q) for _ in range(D + 1)] for _ in range(m)]           # mask polynomials (random secret)
    sigma = {j: tuple(ev(S[i], j) for i in range(dim)) for j in xs}
    mu = {j: tuple(ev(Mk[k], j) for k in range(m)) for j in xs}
    corrupt = xs[-f:]

    def fp(rho, sg, mk):
        return tuple((sum(r * s for r, s in zip(rho[k], sg)) + mk[k]) % Q for k in range(m))

    def verify(j, sg, commit, rho, psi):
        mk = tuple((psi[j][k] - sum(r * s for r, s in zip(rho[k], sg))) % Q for k in range(m))   # mu is recomputed, not sent
        return leaf(j, sg, mk) == commit[j]

    def consistent(psi, subset=None):
        js = subset or xs
        return all(on_one_poly([(j, psi[j][k]) for j in js], D) for k in range(m))

    # --- commitments are fixed before the challenge
    commit = {j: leaf(j, sigma[j], mu[j]) for j in xs}
    bad_sigma = dict(sigma)
    j3 = corrupt[0]
    bad_sigma[j3] = tuple((v + 1) % Q for v in sigma[j3])
    commit3 = dict(commit); commit3[j3] = leaf(j3, bad_sigma[j3], mu[j3])
    rho = [[rng.randrange(Q) for _ in range(dim)] for _ in range(m)]            # challenge, drawn after the commitments
    psi = {j: fp(rho, sigma[j], mu[j]) for j in xs}

    print(f"n={n} f={f} D={D}, share dimension {dim}, fingerprint field GF(3329^{m})")
    print("case 1: consistent:", consistent(psi), "| all honest releases verify:", all(verify(j, sigma[j], commit, rho, psi) for j in xs))

    psi2 = dict(psi); psi2[j3] = tuple((v + 7) % Q for v in psi[j3])
    print("case 2: one wrong fingerprint -> consistent:", consistent(psi2))

    print("case 3: wrong share committed, true fingerprint posted -> consistent:", consistent(psi),
          "| release of the committed (wrong) share verifies:", verify(j3, bad_sigma[j3], commit3, rho, psi),
          "| release of the true share verifies:", verify(j3, sigma[j3], commit3, rho, psi))
    # forging: find a wrong share with the same fingerprint AFTER seeing rho -> the hash check stops it
    forged = list(sigma[j3]); forged[0] = (forged[0] + 1) % Q
    print("        a share changed after the challenge verifies:", verify(j3, tuple(forged), commit, rho, psi))

    # case 4: framing. Corrupt validators put their fingerprints on the polynomial through f+1 honest points and f arbitrary values.
    H1 = xs[: f + 1]
    psi4 = dict(psi)
    for k in range(m):
        pts = [(j, psi[j][k]) for j in H1] + [(j, rng.randrange(Q)) for j in corrupt]
        vals = {j: y for j, y in pts}
        for j in corrupt:
            tup = list(psi4[j]); tup[k] = vals[j]; psi4[j] = tuple(tup)
    setA = [j for j in xs if j not in corrupt]                                   # the 2f+1 honest
    setB = H1 + corrupt                                                          # f+1 honest + f corrupt
    print("case 4: all n consistent:", consistent(psi4), "| honest (2f+1) subset consistent:", consistent(psi4, setA),
          "| f+1 honest + f corrupt subset consistent:", consistent(psi4, setB), "-> needs the dealers' anchors to attribute")


if __name__ == "__main__":
    main()
