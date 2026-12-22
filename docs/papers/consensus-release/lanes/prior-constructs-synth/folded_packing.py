# Folded Reed-Solomon release: privacy threshold reachable with f bundle errors, by the
# Guruswami-Wang linear-algebraic list decoder. n validators, each holds a bundle of m evaluations
# of a polynomial of degree < K; w secret slots; privacy c = floor((K-w)/m); honest agreement t = n-f.
# Decoding condition (interpolation degrees chosen as in GW): unknowns (D+1)s + D + K > n(m-s+1) and
# t(m-s+1) > D + K - 1.
def best_K(n, f, m, s):
    t = n - f
    cons = n * (m - s + 1)
    best = 0
    lo, hi = 1, t * m
    for K in range(hi, 0, -1):
        # smallest D with (D+1)*(s+1) + K - 1 > cons
        D = max(0, -(-(cons - K + 2) // (s + 1)) - 1)
        while (D + 1) * (s + 1) + K - 1 <= cons: D += 1
        if t * (m - s + 1) > D + K - 1:
            return K, D
    return 0, 0
# Folded sharing as packing: w secret coordinates in one polynomial, bundle of m evaluations per validator.
# privacy c = floor((K-w)/m) with K the largest degree bound decodable with f wrong bundles (same condition
# as folded_params.py). Release share for an ML-KEM-768 secret key (768 coordinates) = 768/w * m field elements.
def cfg(n, m, w, pts_limit=None):
    f = (n - 1) // 3
    best = None
    for s in range(1, min(m, 24) + 1):
        K, D = best_K(n, f, m, s)
        c = (K - w) // m if K >= w else -1
        if best is None or c > best[0]: best = (c, s, K)
    c, s, K = best
    elems = (768 // w) * m
    ok = "" if pts_limit is None else (" fits GF(3329)" if n * m + w <= pts_limit else " needs GF(3329^2) points")
    print(f"n={n:4d} f={f:3d} m={m:3d} w={w:3d}: privacy {c:4d} ({c/f:.2f} f), release share {elems:4d} elements = {elems*1.5:6.0f} B (unpacked 1152 B){ok}")
print("ML-KEM-768 secret key, robust against f wrong shares, no commitments:")
for n, m, w in ((100, 24, 256), (100, 16, 128), (100, 64, 768), (100, 64, 256), (400, 64, 768), (2000, 64, 768), (2000, 32, 768), (2000, 128, 768)):
    cfg(n, m, w, 3328)
