#!/usr/bin/env python3
"""Exhaustive search over adversarial schedules of ONE Tendermint height (arXiv:1807.04938, Algorithm 1).

Question: if an honest validator attaches its release share to a non-nil PRECOMMIT, how many honest shares can
the adversary collect for a value that is NOT decided, under different bindings of the share?

  binding 'hX'   : share of the key for (height, outcome)       -> pooled across all rounds of the height
  binding 'hrX'  : share of the key for (height, round, value)  -> counted per round
  binding 'h'    : share of an outcome-independent key for height h ("height reached") -> any non-nil precommit

Model (n = 3f+1, honest H = 2f+1, Byzantine Z = f):
  * The adversary is the proposer of every live round (pre-GST it can let honest-led rounds time out with no
    proposal, and it leads every n-th round).  It may re-propose a value with any valid round vr for which a
    polka exists; it always uses the largest such vr, which is never worse for it (line 29 is monotone in vr).
  * Per round it picks the set S of honest processes that receive the proposal (and the vr prevotes) before
    timeoutPropose; each p in S prevotes by lines 22-33, every other honest process prevotes nil (line 59).
  * Byzantine processes prevote the proposed value (prevoting never locks and is never slashable across rounds).
  * If >= 2f+1 prevotes for the value exist (a polka), the adversary picks the set T of honest processes that see
    the polka while step = prevote; they lock and precommit the value (lines 36-41).  Everyone else precommits nil.
  * Byzantine processes precommit only to complete the decision of the target value w (they withhold otherwise).
  * The run must end with w decided (2f+1 precommits for w in one round) and the other value u never decided.
State is canonicalised on the relative order of rounds, so the search is exact for the given number of rounds.
"""
import sys
from functools import lru_cache
from itertools import combinations

U, W = 'u', 'w'   # u = the value whose key the adversary wants; w = the value that gets decided


def search(f, R, equivocate=False):
    H = 2 * f + 1
    Q = 2 * f + 1
    honest = range(H)

    # state: locks tuple of (val or None, round or -1); maxpolka dict for u,w; exposure info
    best = {'hX': (-1, None), 'hrX': (-1, None), 'h': (-1, None)}

    def subsets(xs):
        xs = list(xs)
        for k in range(len(xs) + 1):
            for c in combinations(xs, k):
                yield c

    seen = set()

    def canon(r, locks, mp, expU, per_round_max, any_nonnil):
        return (r, locks, mp, expU, per_round_max, any_nonnil)

    sys.setrecursionlimit(10000)

    def rec(r, locks, mp, expU, per_round_max, any_nonnil, trace):
        key = (r, locks, mp, expU, per_round_max, any_nonnil)
        if key in seen:
            return
        seen.add(key)
        if r == R:
            return
        for val in (U, W):
            vr = mp[0] if val == U else mp[1]
            for S in subsets(honest):
                prev_for = []
                for p in S:
                    lv, lr = locks[p]
                    if vr == -1:
                        ok = lr == -1 or lv == val
                    else:
                        ok = lr <= vr or lv == val
                    if ok:
                        prev_for.append(p)
                if len(prev_for) + f < Q:
                    continue          # no polka this round; such a round changes nothing relevant
                # polka for val at round r
                mp2 = (r, mp[1]) if val == U else (mp[0], r)
                for T in subsets(honest):
                    if val == U and len(T) >= Q:
                        continue      # honest alone would decide u: forbidden
                    locks2 = list(locks)
                    for p in T:
                        locks2[p] = (val, r)
                    locks2 = tuple(locks2)
                    tr = trace + [(r, val, vr, tuple(S), tuple(prev_for), tuple(T))]
                    if val == W and len(T) + f >= Q:
                        # w decided in round r (Byzantine precommit w to complete it)
                        score = {'hX': len(expU), 'hrX': per_round_max, 'h': len(any_nonnil | set(T))}
                        for k in score:
                            if score[k] > best[k][0]:
                                best[k] = (score[k], tr)
                        continue
                    expU2 = expU | frozenset(T) if val == U else expU
                    prm = max(per_round_max, len(T)) if val == U else per_round_max
                    ann = any_nonnil | frozenset(T)
                    rec(r + 1, locks2, mp2, expU2, prm, ann, tr)

    init_locks = tuple((None, -1) for _ in honest)
    rec(0, init_locks, (-1, -1), frozenset(), 0, frozenset(), [])
    return best


def show(f, R):
    best = search(f, R)
    n = 3 * f + 1
    print(f"f={f} n={n} honest={2*f+1} rounds<={R}")
    for k, (score, tr) in best.items():
        what = {'hX': 'distinct honest that precommitted u (key per (h, outcome))',
                'hrX': 'max honest precommits for u in ONE round (key per (h, round, value))',
                'h': 'distinct honest with a non-nil precommit (key per height only)'}[k]
        print(f"  {k:4s} {what}: {score}  -> adversary holds {score + f} shares (breaks thresholds <= {score + f})")
        if tr:
            for (r, val, vr, S, pv, T) in tr:
                print(f"       round {r}: propose {val} vr={vr}; got proposal {list(S)}; prevoted {val}: {list(pv)}; precommitted {val}: {list(T)}")


if __name__ == '__main__':
    # (2, 7) did not finish within 600 s on the Mac; the 6-round pattern it would find is replayed for all f in
    # tendermint_six_rounds.py.  The 'h' line only counts honest validators with any non-nil precommit.
    for f, R in ((1, 4), (1, 6), (1, 8), (2, 5)):
        show(f, R)
        sys.stdout.flush()
