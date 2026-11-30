# Honest growth of one fold z = sum_b x^(a-1-b) u_b, per ring as lab.rs / labrador.rs fold:
#   X^64+1: arity 4, x has 16 coefficients +-1, u_b uniform balanced base-2^13 digits (|d| <= 2^12);
#   Phi_71: arity 3, x has 34 coefficients in {+-1, +-2}, u_b uniform base-2^15 digits (|d| <= 2^14).
# Prints E||x^k||^2, the l2 growth ||z||_2 / ||u_0||_2 and the max-abs growth max|z| / max|u|,
# against the worst-case l_inf factor the verifier allows today.
import numpy as np
rng = np.random.default_rng(1)

def mul64(a, b):
    c = np.convolve(a, b); out = c[:64].copy(); out[:len(c) - 64] -= c[64:]; return out

def mul71(a, b):
    # a, b in Z[X]/Phi_71 with 70 coefficients: multiply mod X^71 - 1, then X^70 = -(1 + .. + X^69)
    c = np.convolve(np.append(a, 0), np.append(b, 0)); r = c[:71].copy(); r[:len(c) - 71] += c[71:]
    return r[:70] - r[70]

RINGS = {
    "X^64+1": dict(D=64, mul=mul64, arity=4, w=16, coefs=[-1, 1], half=4096, worst=1 + 16 + 16**2 + 16**3),
    "Phi_71": dict(D=70, mul=mul71, arity=3, w=34, coefs=[-2, -1, 1, 2], half=1 << 14, worst=1 + 136 + 136**2),
}
for name, R in RINGS.items():
    D, mul, a = R["D"], R["mul"], R["arity"]
    pw, l2, mx = [[] for _ in range(a)], [], []
    for _ in range(400):
        x = np.zeros(D, dtype=np.int64); idx = rng.choice(D, R["w"], replace=False)
        x[idx] = rng.choice(R["coefs"], R["w"])
        p = [np.eye(1, D, 0, dtype=np.int64)[0]]
        for _ in range(a - 1): p.append(mul(p[-1], x))
        for k in range(a): pw[k].append(np.sum(p[k] ** 2))
        u = rng.integers(-R["half"] + 1, R["half"] + 1, size=(a, D))
        z = sum(mul(p[a - 1 - b], u[b]) for b in range(a))
        l2.append(np.linalg.norm(z) / np.linalg.norm(u[0])); mx.append(np.abs(z).max() / R["half"])
    print(f"{name}: E||x^k||^2 = {[round(float(np.mean(v)), 1) for v in pw]}; "
          f"l2 growth 2^{np.log2(np.mean(l2)):.2f}; max-abs growth mean 2^{np.log2(np.mean(mx)):.2f}, "
          f"worst sample 2^{np.log2(np.max(mx)):.2f}; worst case allowed 2^{np.log2(R['worst']):.2f}")
