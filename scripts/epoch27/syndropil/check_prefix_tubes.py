"""Check the Lean Tube premises independently on the two replay archives."""
import json
from collections import Counter

import observable_budget as obs
from prefix_receipt import covers


def check_row(row, prefix):
    # Build a full enclosure, including upper bounds for the dropped ranks.
    # Check both signs at every free rank, including the wrap from 127 to 0.
    k = len(prefix) + 1
    lo = hi = [0]*128
    w = row.rank
    for t in range(15):
        new_lo, new_hi = [0]*128, row.cap[:128]
        for i, u in enumerate(row.u):
            j = (i + 1) % 128
            if i < k:
                if i == k-1:
                    x = row.cap[k] if t else 0
                    l, h = -x, x
                elif prefix[i] < 0:
                    l, h = -hi[j], -lo[j]
                else:
                    l, h = lo[j], hi[j]
                new_lo[i] = max(0, 128*u+l//2)
                new_hi[i] = max(0, 128*u+h//2)
            for s in ((prefix[i],) if i < len(prefix) else (-1,1)):
                for old in (lo[j],hi[j]):
                    value = max(0, 256*u+s*old)//2
                    assert new_lo[i] <= value <= new_hi[i]
        lo, hi = new_lo, new_hi
    rival = max(hi[:w]+hi[w+1:])
    if lo[w] > rival + 4:
        return "separated"
    # Zero residual is a separate sufficient condition outside the gap theorem.
    if lo == hi and lo[w] > rival:
        for i, u in enumerate(row.u):
            for s in ((prefix[i],) if i < len(prefix) else (-1,1)):
                if 2*lo[i] != max(0, 256*u+s*lo[(i+1)%128]):
                    return None
        return "zero"
    return None


def main():
    data = json.loads(obs.FIXTURE.read_text())
    for seed in [1, 2]:
        rows = [obs.Decision(i,r,tuple(u)) for i,r,*u in data[f"v{seed}_id_rank_features"]]
        candidates, _, pending, _ = obs.classify(rows)
        assert not pending
        for p in candidates:
            if not all(covers(row,p,True) for row in rows):
                continue
            counts = Counter()
            for row in rows:
                how = check_row(row,p)
                assert (how is not None) == row.finite_accepts(p)
                counts[how or "enumerated"] += 1
            assert sum(counts.values())==64
            print("release",seed,"prefix length",len(p),dict(counts))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("requires enabled assertions")
    main()
