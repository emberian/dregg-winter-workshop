# Probability that a uniformly sampled committee of size c (without replacement from n) contains
# at least ceil(c/3) corrupted members when the chain has f corrupted validators (static corruption).
from math import comb, ceil
def p_bad(n, f, c):
    k0 = ceil(c / 3)
    tot = comb(n, c)
    return sum(comb(f, k) * comb(n - f, c - k) for k in range(k0, min(c, f) + 1)) / tot
for n, f in ((2000, 666), (2000, 500), (2000, 400)):
    for c in (100, 200, 400):
        print(f"n={n} f={f} committee c={c}: Pr[>= c/3 corrupted] = {p_bad(n, f, c):.3e}")
from math import comb as C
print("PRSS keys per party: n=16,t=5:", C(15,5), " n=100,t=33:", f"{C(99,33):.2e}")
