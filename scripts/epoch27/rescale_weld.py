"""Exact scalar constraints for C127 relinearization followed by rescale.

Independent sampler using the same prime search as Chain::rns30. A is the
d0 or d1 tensor component. U is one accumulated QP key-switch component,
including the special primes. After inverse transforms, each coefficient
satisfies S * tmp + D = U (mod Q), where S is the special-prime product.
The implementation adds A and rescales by R, the product of the top one
or two data primes. Thus D+S*E+S*R*V = U+S*A on the survivors. D and E use
a separate canonical centered digit for each dropped limb, not one centered
CRT remainder. For the proof they may be reused in all equations.

This tests scalar constraints and counts logical residues in the synthetic
stack benchmark. It does not prove that NTT wires carry these coefficients,
test ciphertext generation, or establish proof time or memory usage.
"""

from math import isqrt, prod
from random import Random

rand = Random(20261216)
B = 32512


def primes(n, count):
    s = 2 * 127 * n
    u = ((1 << 30) - 1) // s * s + 1
    out = []
    while len(out) < count:
        if all(u % d for d in range(2, isqrt(u) + 1)):
            out.append(u)
        u -= s
    return out


def centered(x, p):
    return (x + p // 2) % p - p // 2


def exact_range(x, p):
    h = (p - 1) // B
    assert p == 1 + h * B and h <= 33000
    assert B + h + 1 <= 65536  # one tagged low/high table, per prime
    high, low = divmod(x + p // 2, B)
    return 0 <= low < B and 0 <= high <= h and (high != h or low == 0)


def digits(u, ps):
    P = prod(ps)
    d = [centered(u[p] * pow(P // p, -1, p), p) for p in ps]
    return d, sum((P // p) * di for p, di in zip(ps, d))


def verify(U, A, V, Ss, Rs, Qs, ad, bd, strict=True):
    S, R = prod(Ss), prod(Rs)
    D = sum((S // s) * d for s, d in zip(Ss, ad))
    E = sum((R // r) * d for r, d in zip(Rs, bd))
    if not all(
        exact_range(d, p) if strict else -(1 << 29) <= d < 1 << 29
        for d, p in zip(ad + bd, Ss + Rs)
    ):
        return False
    if not all((U[s] - D) % s == 0 for s in Ss):
        return False
    if not all((U[r] + S * A[r] - D - S * E) % r == 0 for r in Rs):
        return False
    return all((U[q] + S * A[q] - D - S * E - S * R * V[q]) % q == 0 for q in Qs)


regimes = [
    (1024, 10, 1, 1, [(10, 128), (8, 128), (6, 128)]),
    (2048, 18, 3, 1, [(18, 4), (17, 16), (15, 64), (13, 4), (12, 16), (10, 64)]),
    (2048, 18, 3, 2, [(18, 128), (14, 128), (10, 128)]),
]


def differential():
    for n, l, k, drop, blocks in regimes:
        ps = primes(n, l + k)
        for p in ps:
            for d in [-(p // 2) - 1, -(p // 2), 0, p // 2, p // 2 + 1]:
                assert exact_range(d, p) == (abs(d) <= p // 2)
        multioff = 0
        cases = 0
        relaxed = 0
        forced = 0
        for lvl, channels in blocks:
            Ss, Rs, Qs = ps[l:], ps[lvl - drop : lvl], ps[: lvl - drop]
            S, R = prod(Ss), prod(Rs)
            for _ in range(256):
                # Independent uniform residues describe one CRT coefficient.
                U = {p: rand.randrange(p) for p in Qs + Rs + Ss}
                A = {p: rand.randrange(p) for p in Qs + Rs}
                ad, D = digits(U, Ss)
                # Two-stage coefficient implementation.
                T = {p: ((U[p] - D) * pow(S, -1, p) + A[p]) % p for p in Qs + Rs}
                bd, E = digits(T, Rs)
                V = {p: (T[p] - E) * pow(R, -1, p) % p for p in Qs}
                assert verify(U, A, V, Ss, Rs, Qs, ad, bd)
                assert not verify(
                    U, A, {**V, Qs[0]: (V[Qs[0]] + 1) % Qs[0]}, Ss, Rs, Qs, ad, bd
                )
                if D + S * E != centered(D + S * E, S * R):
                    multioff += 1
                cases += 1
            # Force top boundary b_0=floor(r_0/2). The alternative b'_0=b_0-r_0
            # passes a relaxed signed-30-bit bound and changes every output by +1.
            if k > 1:
                # D/S ≈ 1.5. Force E/R≈0.5 for one drop or ≈1 for two.
                for s in Ss:
                    U[s] = (s // 2) * (S // s) % s
                ad, D = digits(U, Ss)
                for r in Rs:
                    A[r] = ((r // 2) * (R // r) - (U[r] - D) * pow(S, -1, r)) % r
                T = {p: ((U[p] - D) * pow(S, -1, p) + A[p]) % p for p in Qs + Rs}
                bd, E = digits(T, Rs)
                assert D + S * E != centered(D + S * E, S * R)
                forced += 1
            r = Rs[0]
            A[r] = (A[r] + ((r // 2) - bd[0]) * (R // r)) % r
            T = {p: ((U[p] - D) * pow(S, -1, p) + A[p]) % p for p in Qs + Rs}
            bd, E = digits(T, Rs)
            V = {p: (T[p] - E) * pow(R, -1, p) % p for p in Qs}
            assert bd[0] == r // 2 and verify(U, A, V, Ss, Rs, Qs, ad, bd)
            bd[0] -= r
            V1 = {q: (v + 1) % q for q, v in V.items()}
            assert verify(U, A, V1, Ss, Rs, Qs, ad, bd, strict=False)
            assert not verify(U, A, V1, Ss, Rs, Qs, ad, bd)
            relaxed += 1
        if k == drop == 1:
            assert multioff == 0
        else:
            assert forced == len(blocks)
        saved = sum(2 * 18 * n * nc * lvl for lvl, nc in blocks)
        fwd = sum(2 * 18 * n * nc * (lvl - drop) for lvl, nc in blocks)
        print(
            n,
            l,
            k,
            drop,
            "coeffs",
            cases,
            "joint_center_errors",
            multioff,
            "forced_center_errors",
            forced,
            "strict_negative",
            relaxed,
            "elided_residues",
            saved,
            "MiB",
            saved * 4 / 2**20,
            "fwd_lanes",
            fwd,
            "fwd_ring_transforms",
            fwd // (18 * n),
        )


f = 127 * 2**54 + 1


# Publicly choose a scaling unit lambda per prime in a setup pass.
# Centering each coefficient of that scaled equation keeps the exact lift
# inside the 61-bit proof field. A field check implies integer equality
# only together with the asserted bounds on all operands and the quotient.
def equation(Ss, Rs, Qs, q):
    S, R = prod(Ss), prod(Rs)
    terms = [(1, q // 2)]
    if q not in Ss:
        terms.append((S, q // 2))
    if q in Qs:
        terms.append((-S * R, q // 2))
    terms.extend((-S // s, s // 2) for s in Ss)
    terms.extend((-S * R // r, r // 2) for r in Rs)
    return terms


def select(terms, q, max_lam):
    M, lam = min(
        (sum(abs(centered(c * v, q)) * h for v, h in terms), c)
        for c in range(1, max_lam + 1)
    )
    b = (M // q).bit_length() + 1
    return M, lam, b


def verify_lift(terms, q, max_lam, values):
    M, c, b = select(terms, q, max_lam)
    assert M + q * 2 ** (b - 1) < f and 1 <= c < q
    lhs = sum(centered(c * v, q) * x for (v, h), x in zip(terms, values, strict=True))
    assert all(abs(x) <= h for (_, h), x in zip(terms, values, strict=True))
    assert abs(lhs) <= M
    k = (lhs * pow(q, -1, f)) % f
    k = centered(k, f)
    return -(2 ** (b - 1)) <= k < 2 ** (b - 1)


def forge(terms, q):
    M, c, b = select(terms, q, 1)
    assert c == 1 and b == 32 and M + q * 2 ** (b - 1) >= f
    co = [centered(v, q) for v, h in terms]
    # Set every variable but U to a signed endpoint that maximizes LHS.
    vals = [0] + [h if a >= 0 else -h for a, (_, h) in zip(co[1:], terms[1:])]
    subtotal = sum(x * y for x, y in zip(co, vals))
    vals[0] = centered(f - subtotal, q)
    lhs = subtotal + vals[0]
    k = (lhs - f) // q
    assert -(2 ** (b - 1)) <= k < 2 ** (b - 1) and lhs - q * k == f
    assert lhs % q != 0
    assert not verify_lift(terms, q, 2, vals)
    assert not verify_lift(terms, q, 256, vals)
    return vals, k


def bridge():
    for n, l, k, drop, blocks in regimes:
        ps = primes(n, l + k)
        for MAX in [1, 2, 256]:
            worst = 0
            bits = wrap = 0
            for lvl, channels in blocks:
                Ss, Rs, Qs = ps[l:], ps[lvl - drop : lvl], ps[: lvl - drop]
                S, R = prod(Ss), prod(Rs)
                for q in Qs + Rs + Ss:
                    terms = equation(Ss, Rs, Qs, q)
                    M, _c, b = select(terms, q, MAX)
                    bits = max(bits, b)
                    worst = max(worst, (M + q * 2 ** (b - 1)) / f)
                    if M + q * 2 ** (b - 1) >= f:
                        assert q in Qs
                        vals, quotient = forge(terms, q)
                        wrap += 1
                        # Any choice of a,b can be completed to a valid ModDown source.
                        # Construct the CRT residues giving this exact witness, leave only
                        # the targeted output coefficient inconsistent.
                        u, a, v = vals[:3]
                        ad, bd = vals[3 : 3 + k], vals[3 + k :]
                        D = sum(d * (S // p) for d, p in zip(ad, Ss))
                        E = sum(d * (R // p) for d, p in zip(bd, Rs))
                        U = {p: D % p for p in Ss}
                        A = {p: 0 for p in Qs + Rs}
                        A[q] = a % q
                        U.update({p: (D + S * E) % p for p in Qs + Rs})
                        U[q] = u % q
                        V = {p: 0 for p in Qs}
                        V[q] = v % q
                        assert not verify(U, A, V, Ss, Rs, Qs, ad, bd)
                        V[q] = ((U[q] + S * A[q] - D - S * E) * pow(S * R, -1, q)) % q
                        assert verify(U, A, V, Ss, Rs, Qs, ad, bd)
                        if wrap == 1:
                            print(
                                "witness",
                                n,
                                lvl,
                                drop,
                                q,
                                "values",
                                vals,
                                "bad_quotient",
                                quotient,
                                "correct_V",
                                centered(V[q], q),
                            )
                    if MAX != 1:
                        for _ in range(4):
                            xs = [0] + [rand.randint(-h, h) for v, h in terms[1:]]
                            xs[0] = centered(
                                -sum(v * x for (v, h), x in zip(terms, xs)), q
                            )
                            assert verify_lift(terms, q, MAX, xs)
                            xs[0] = centered(xs[0] + 1, q)
                            assert not verify_lift(terms, q, MAX, xs)
            print(
                n,
                l,
                k,
                drop,
                "max_lambda",
                MAX,
                "max_signed_quotient_bits",
                bits,
                "bad_fields",
                wrap,
                "max_relative_p61_residual",
                round(worst, 5),
            )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    differential()
    bridge()
