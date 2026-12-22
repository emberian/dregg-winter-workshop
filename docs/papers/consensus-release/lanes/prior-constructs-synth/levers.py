# Three levers on projection-proved dealer contributions (TSKE numbers from pqtr-tske.md sections 2.2-3):
# honest contribution norm 45.3, proven 311.1 (slack 6.87 = 2 * sqrt(128/26) * 1.55), capacity 10867 at
# tau(2^-128)=13.78, q = 638977.
import math
from math import lgamma, log, exp, sqrt
def logbinom_cdf(k, n):   # log2 P[Bin(n,1/2) <= k]
    logs = [lgamma(n+1)-lgamma(i+1)-lgamma(n-i+1) - n*log(2) for i in range(k+1)]
    mx = max(logs); return (mx + log(sum(exp(l-mx) for l in logs)))/log(2)
def worst_rows(rows, bits):  # largest k with P[Bin(rows,1/2) <= k] <= 2^-bits
    k = 0
    while logbinom_cdf(k+1, rows) <= -bits: k += 1
    return k
print("(1) projection test: worst-case vector has ||Rx||^2 = Bin(rows,1/2) * const; tail factor = sqrt((rows/2)/k)")
for rows in (64, 128, 256, 384):
    out = []
    for bits in (128, 64, 40):
        k = worst_rows(rows, bits)
        out.append(f"2^-{bits}: k={k}, factor={'inf' if k==0 else round(sqrt(rows/2/k),2)}")
    print(f"  rows={rows}: " + "; ".join(out))
def tau(bits):  # two-sided Gaussian tail 2*exp(-t^2/2) = 2^-bits
    return sqrt(2*(bits+1)*log(2))
print("(2) tau for decryption-failure target: ", {b: round(tau(b),2) for b in (128, 64, 40)}, "(TSKE uses 13.78 for 2^-128)")
k128 = worst_rows(256,128); k40 = worst_rows(256,40)
slack128 = 6.87
slack40 = slack128 * sqrt(k128/k40)
print(f"(3) slack with a chain coin (one attempt, 2^-40): {slack40:.2f} instead of {slack128}")
honest = 45.3; cap128 = 10867.0; q0 = 638977
print("(4) required key-norm capacity / what the current q gives, by n (all validators deal):")
print("    n     f | aligned,2^-128,FS (today) | relaxed delta 2^-40 | + chain-coin slack | + beacon signs      | q needed (bits) today -> all three")
for n in (100, 200, 400, 1000, 2000):
    f = (n-1)//3
    hon = sqrt(n-f)*honest
    g128 = slack128*honest; g40 = slack40*honest
    need_today = f*g128 + hon                      # in 2^-128 units (tau 13.78)
    # express everything as required q relative to q0: q ~ capacity_needed * tau / (cap128*13.78) * q0
    def qneed(norm, t): return q0 * norm * t / (cap128*13.78)
    a = qneed(need_today, 13.78)
    b = qneed(need_today, tau(40))
    c = qneed(f*g40 + hon, tau(40))
    # beacon signs: P[|sum eps x_c| >= (1+u) sqrt(f) g] <= exp(-u^2/2); take u with exp(-u^2/2)=2^-41
    u = sqrt(2*41*log(2))
    signed = min(f, (1+u)*sqrt(f))*g40 + hon
    d = qneed(signed, tau(40))
    print(f"  {n:5d} {f:4d} | {need_today:9.0f} (q 2^{math.log2(a):.1f}) | q 2^{math.log2(b):.1f} | q 2^{math.log2(c):.1f} | norm {signed:8.0f}, q 2^{math.log2(d):.1f} | {math.log2(a):.1f} -> {math.log2(d):.1f}")
