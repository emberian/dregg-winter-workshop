"""Size model of the LaBRADOR part of an OuterLab71 opening (see notes/compress.md)."""
# Opening size for a 2^20-bit bit column under the present protocol shape (tiers, then
# commit-and-fold with block commitments sent every round), in two rings.
from math import ceil, log2
def model(n, kappa_t, kappa_l, lanes, k1, kw, arity, limbs, final_bits, d0=32, d1=4, d2=128):
    ring_b = n * 61 / 8
    com_b = kappa_l * ring_b
    u2 = 6 * kappa_t * d0 + kappa_t
    z1 = lanes * 6 * kappa_t * d1 * k1
    w = lanes * d2 * kw
    n0 = u2 + z1 + w
    best = None
    for stop in range(16, 2000):
        nn, rounds, widths = n0, 0, []
        while True:
            bw = ceil(nn / arity); widths.append(bw); rounds += 1
            if bw <= stop: break
            nn = limbs * bw
        commits = arity * rounds
        cross = lanes * (2 * arity - 2) * rounds
        fin = widths[-1] * n * final_bits / 8
        total = commits * com_b + cross * ring_b + fin
        if best is None or total < best[0]:
            best = (total, rounds, commits * com_b, cross * ring_b, fin, n0)
    return best
for label, args in [
    ("X^64+1, as shipped (rank 12, 3 lanes)", (64, 12, 12, 3, 3, 4, 4, 2, 26)),
    ("Phi_71, rank 9 tiers, rank 12 LaBRADOR, 1 lane, arity 3", (70, 9, 12, 1, 2, 2, 3, 2, 30)),
]:
    t, r, c, x, f, n0 = model(*args)
    print(f"{label}: witness {n0} rings, {r} rounds; commitments {c/1024:.1f} + cross {x/1024:.1f} + final {f/1024:.1f} = {t/1024:.1f} KiB")

# The same with LaBRADOR's outer commitment: each round sends one rank-kappa_o commitment to the
# base-2^11 digits of its block commitments (6 digits per 61-bit coefficient) instead of the block
# commitments themselves, and those digits join the next round's witness.
def model_outer(n, kappa_t, kappa_l, kappa_o, lanes, k1, kw, arity, limbs, final_bits, d0=32, d1=4, d2=128):
    ring_b = n * 61 / 8
    n0 = (6 * kappa_t * d0 + kappa_t) + lanes * 6 * kappa_t * d1 * k1 + lanes * d2 * kw
    best = None
    for stop in range(8, 2000):
        nn, rounds, widths = n0, 0, []
        while True:
            bw = ceil(nn / arity); widths.append(bw); rounds += 1
            if bw <= stop or rounds > 40: break
            nn = limbs * bw + 6 * arity * kappa_l
        if bw > stop: continue
        sent = rounds * kappa_o + lanes * (2 * arity - 2) * rounds
        fin = widths[-1] * n * final_bits / 8
        total = sent * ring_b + fin
        if best is None or total < best[0]:
            best = (total, rounds, sent * ring_b, fin, widths[-1])
    return best
t, r, s, f, bw = model_outer(70, 9, 12, 12, 1, 2, 2, 3, 2, 30)
print(f"Phi_71 + outer commitments: {r} rounds, sent {s/1024:.1f} + final {f/1024:.1f} ({bw} rings) = {t/1024:.1f} KiB")
t, r, s, f, bw = model_outer(64, 12, 12, 12, 3, 3, 4, 4, 2, 26)
print(f"X^64+1 + outer commitments: {r} rounds, sent {s/1024:.1f} + final {f/1024:.1f} ({bw} rings) = {t/1024:.1f} KiB")
