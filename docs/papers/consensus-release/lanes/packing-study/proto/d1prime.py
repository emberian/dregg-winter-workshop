import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
# D1': PRF-compressed dealing. The dealer and each of the first `free` recipients (cyclically after the dealer)
# derive that recipient's share from a pairwise key; only the remaining recipients get an explicit message.
# python3 -I d1prime.py
from core import *
import hmac
def prf(key, label):
    return int.from_bytes(hmac.new(key, label.encode(), hashlib.sha3_256).digest()[:8], "big") % q
def deal_compressed(P, dealer, keys, label, d, zero_slots):
    """degree-d sharing; zero_slots=True fixes all l slot values to 0, otherwise the slots are whatever the
    PRF-defined shares imply (uniform). Returns (shares, explicit recipient list)."""
    fixed = P.l if zero_slots else 0
    free = d + 1 - fixed
    order = [(dealer + 1 + k) % P.n for k in range(P.n)]          # dealer itself is last
    fr = order[:free]; ex = order[free:]
    xs = (P.be if zero_slots else []) + [P.al[j] for j in fr]
    vals = ([0] * P.l if zero_slots else []) + [prf(keys[frozenset((dealer, j))], f"{label}/{dealer}") for j in fr]
    full = interp(xs, vals, P.al)
    return full, [j for j in ex if j != dealer]
for n, l in ((31, 4), (100, 12)):
    P = Params(n, l); g = random.Random(5)
    keys = {frozenset((i, j)): g.randbytes(32) for i in range(n) for j in range(i)}
    ex_x = ex_o = 0
    for dealer in range(n):
        x, e1 = deal_compressed(P, dealer, keys, "x/0", P.D, False)
        o, e2 = deal_compressed(P, dealer, keys, "o/0", 2 * P.D, True)
        assert P.deg_ok(x, P.D) and P.deg_ok(o, 2 * P.D) and not any(P.slots_of(o, 2 * P.D))
        ex_x += len(e1); ex_o += len(e2)
    print(f"n={n} l={l}: explicit shares per dealt sharing: x {ex_x / n:.1f} of {n} (n-D-1={n - P.D - 1}), "
          f"zero-mask {ex_o / n:.1f} of {n} (n-2D-1+l={n - 2 * P.D - 1 + l}); "
          f"per extracted row per party: x {ex_x / n / (n - P.f):.3f}, mask {ex_o / n / (n - P.f):.3f} elements (plain: {n / (n - P.f):.3f} each)")
