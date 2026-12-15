"""Small scalar oracle for the two-sign StreamReinsPIRe chain. Run with Python 3.9+."""
from random import Random

q = 288230373735792641
n, ell, z = 64, 8, 256
m, ni = n // 2, pow(n, -1, q)
psi = next(x for g in range(2, q)
           if pow(x := pow(g, (q - 1) // (2 * n), q), n, q) == q - 1)
roots = [pow(psi, i, q) for i in range(2 * n)]
rng = Random(475)
I = range(n)


def random_poly():
    return [rng.randrange(q) for _ in I]


def center(x):
    return (x + q // 2) % q - q // 2


def digits(x):
    ds = []
    for _ in range(ell - 1):
        d = (x + z // 2) % z - z // 2
        ds.append(d)
        x = (x - d) // z
    return ds + [x]


def combine(terms):
    return [sum(xs) % q for xs in zip(*terms)]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b)) % q


def permute(f, scale, offset=0):
    out = [0] * n
    for i, x in enumerate(f):
        j = (scale * i + offset) % (2 * n)
        out[j % n] = (x if j < n else -x) % q
    return out


def mul(a, b):
    out = [0] * n
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[(i + j) % n] += x * y if i + j < n else -x * y
    return [v % q for v in out]


def ntt(a):
    return [sum(x * roots[(2*s+1)*j % (2*n)] for j, x in enumerate(a)) % q for s in I]


def split_ntt(a):
    # Reference two-dimensional DFT, including the mixed-radix twiddle.
    t = n // 32
    out = [0] * n
    for h in range(t):
        u = 2*h + 1
        low = [sum(a[32*g+b] * roots[32*g*u % (2*n)] for g in range(t))
               * roots[u*b % (2*n)] % q for b in range(32)]
        for v in range(32):
            out[h+t*v] = sum(x * roots[2*t*v*b % (2*n)] for b, x in enumerate(low)) % q
    return out


def check(basis):
    lo, hi = digits(q // 2 - q), digits(q // 2)
    assert lo != hi and all(-128 <= d <= 127 for d in lo + hi)
    assert sum((x-y) * z**l for l, (x, y) in enumerate(zip(hi, lo))) == q
    # Start after mask_spectra, before division by n. Test arbitrary F_i.
    F = [random_poly() for _ in I]
    a, K = [[random_poly() for _ in range(ell)] for _ in range(2)]
    rho = [int(i == 17) for i in I] if basis else random_poly()
    rp = [ni*x % q for x in reversed(ntt(rho))]
    adj = [[0]*n for _ in range(ell)]
    outputs = []
    for sign in (1, -1):
        aa, kk = [[permute(p, sign) for p in arr] for arr in (a, K)]
        A = C = [0]*n
        steps = {}
        for k in reversed(range(m)):
            h = pow(5, -k, 2*n)
            U = combine(permute(f, sign, i*h) for i, f in enumerate(F))
            U = [x*ni % q for x in U]
            D = list(zip(*(digits(center(x)) for x in permute(A, 5))))
            A = combine([U] + [mul(d, b) for d, b in zip(D, aa)])
            C = combine([permute(C, 5)] + [mul(d, b) for d, b in zip(D, kk)])
            steps[k] = (U, D)
            for l, d in enumerate(D):
                dh = split_ntt(d)
                assert dh == ntt(d)
                for s in I:
                    r = (2*s+1)*h % (2*n) // 2
                    adj[l][s if sign == 1 else n-1-s] += rp[r]*dh[s]
        outputs.append(C)
        # Only the final mask A and digits survive. Contract the substituted
        # system against independent coefficient challenges at every step.
        lhs, rhs, prev = 0, 0, None
        for k in range(m):
            U, D = steps[k]
            target = A if k == 0 else permute(prev, pow(5, -1, 2*n))
            lam = random_poly()
            lhs += dot(lam, target)
            rhs += dot(lam, U)
            rhs += sum(dot(d, mul(permute(b, -1), lam)) for d, b in zip(D, aa))
            prev = [sum(x*z**l for l, x in enumerate(col)) % q for col in zip(*D)]
        assert not any(prev) and (lhs - rhs) % q == 0
    c = [[sum(x * roots[(2*s+1)*j % (2*n)] for s, x in enumerate(v)) % q
          for j in I] for v in adj]
    probe = dot(rho, combine(outputs))
    assert probe == sum(dot(x, y) for x, y in zip(K, c)) % q
    norm = sum(center(x)**2 for poly in c for x in poly)
    if basis:
        assert norm <= ell*n*(128*n)**2 < q
    norm %= q
    assert norm == n * sum(dot(v, reversed(v)) for v in adj) % q
    print(f"basis={basis}, n={n}, both signs, substituted equations, split NTT, adjoint={probe}, "
          f"quadratic form={norm} mod q")
    print(f"distinct decompositions mod q at q//2: {hi}, {lo}")


if __name__ == "__main__":
    check(False)
    check(True)
