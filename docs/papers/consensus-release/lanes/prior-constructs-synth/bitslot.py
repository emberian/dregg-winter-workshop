# "Bit-slot dealing": each coefficient of s and e is (sum of S dealt bits) - S/2, bits from S distinct dealers,
# XOR-ed with beacon bits. Stock ML-KEM-768 encapsulation (CBD_2 coins, du=10, dv=4, q=3329).
# (1) exact decryption-failure probability per ciphertext by convolution (same method as the Kyber failure script)
# (2) residual secret seen by a coalition that dealt a fraction phi of the slots.
import numpy as np, math
q = 3329; n = 256; k = 3
def law_binom_centered(S):
    return {i - S//2: math.comb(S, i)/2**S for i in range(S+1)}
def cbd(eta): return law_binom_centered(2*eta) if True else None
def conv(a, b):
    r = {}
    for x, px in a.items():
        for y, py in b.items(): r[x+y] = r.get(x+y, 0) + px*py
    return r
def prod(a, b):
    r = {}
    for x, px in a.items():
        for y, py in b.items(): r[x*y] = r.get(x*y, 0) + px*py
    return r
def to_arr(d):
    lo, hi = min(d), max(d); a = np.zeros(hi-lo+1); 
    for x, pr in d.items(): a[x-lo] = pr
    return a, lo
def conv_pow(d, e):
    a, lo = to_arr(d); res, rlo = np.array([1.0]), 0
    while e:
        if e & 1: res, rlo = np.convolve(res, a), rlo + lo
        a, lo = np.convolve(a, a), 2*lo; e >>= 1
    return res, rlo
def compress_err(d):   # law of Decompress(Compress(x)) - x for uniform x mod q
    r = {}
    for x in range(q):
        y = ((x << d) + q//2)//q % (1 << d)
        z = (y*q + (1 << (d-1))) >> d
        e = (z - x + q//2) % q - q//2
        r[e] = r.get(e, 0) + 1/q
    return r
r_law = cbd(2); e1_law = conv(cbd(2), compress_err(10)); e2_law = conv(cbd(2), compress_err(4))
def failure(key_law):
    t1 = prod(key_law, r_law)        # e_key * r
    t2 = prod(key_law, e1_law)       # s_key * (e1 + du rounding)
    A, la = conv_pow(t1, n*k); B, lb = conv_pow(t2, n*k); C, lc = to_arr(e2_law)
    T = np.convolve(np.convolve(A, B), C); lo = la + lb + lc
    xs = np.arange(len(T)) + lo
    pf = T[np.abs(xs) > q//4].sum()
    return pf * n
print("(1) per-ciphertext decryption failure with stock ML-KEM-768 Encaps")
print(f"    CBD_2 key (FIPS 203): 2^{math.log2(failure(cbd(2))):.1f}   (published: 2^-164)")
for S in (4, 6, 8, 10, 12, 14, 16):
    print(f"    S={S:2d} bits per coefficient (variance {S/4}): 2^{math.log2(failure(law_binom_centered(S))):.1f}")
print("(2) residual per-coefficient secret for a coalition that dealt a fraction phi of the slots (S bits from distinct dealers)")
for S in (8, 12, 16):
    for phi, name in ((1/3, "f"), (2/3, "2f")):
        ps = [math.comb(S, j)*(1-phi)**j*phi**(S-j) for j in range(S+1)]   # j unknown bits
        var = sum(p*j/4 for j, p in enumerate(ps))
        geo = math.exp(sum(p*math.log(math.sqrt(j/4)) for j, p in enumerate(ps) if j > 0)/(1-ps[0]))
        print(f"    S={S:2d} coalition {name:2s}: fully known coefficients {100*ps[0]:.2f}%, mean variance {var:.2f} (CBD_2 = 1.00), geometric-mean sigma of the rest {geo:.2f}")
