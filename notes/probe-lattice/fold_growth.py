# Empirical growth of one arity-4 fold z = sum_b x^(3-b) u_b in Z[X]/(X^64+1), x with 16 +-1 coeffs,
# u_b uniform balanced base-2^13 digits. Measures ||z||_2/||u_b||_2 and max|z| / max|u|.
import numpy as np
rng = np.random.default_rng(1)
D = 64
def mul(a, b):
    c = np.convolve(a, b)
    out = c[:D].copy(); out[:len(c)-D] -= c[D:]
    return out
def chal():
    x = np.zeros(D, dtype=np.int64); idx = rng.choice(D, 16, replace=False)
    x[idx] = rng.choice([-1, 1], 16); return x
ratios2, ratiosinf, pw = [], [], [[], [], [], []]
for t in range(400):
    x = chal(); p = [np.eye(1, D, 0, dtype=np.int64)[0]]
    for k in range(3): p.append(mul(p[-1], x))
    for k in range(4): pw[k].append(np.sum(p[k]**2))
    u = rng.integers(-4095, 4097, size=(4, D))
    z = sum(mul(p[3-b], u[b]) for b in range(4))
    ratios2.append(np.linalg.norm(z) / np.linalg.norm(u[0])); ratiosinf.append(np.abs(z).max() / 4096)
print("E||x^k||^2 k=0..3:", [float(np.mean(v)) for v in pw], "(16^k:", [16**k for k in range(4)], ")")
print("l2 growth mean %.1f  (log2 %.2f); max-abs growth mean %.1f, max %.1f (worst case 4369)" % (
    np.mean(ratios2), np.log2(np.mean(ratios2)), np.mean(ratiosinf), np.max(ratiosinf)))
