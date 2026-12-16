"""Compile sparse monitors for ONE change to an otherwise faithful run.

Uses the same field as ports.py. Synthetic, public signals. No untrusted
reports are accepted as evidence. The tests have the correct final pair.
Run with python3 -B scripts/epoch27/one_seam.py.
"""
import json
from collections import Counter
from itertools import product
import numpy as np

from ports import F, P, columns


def rank(a):
    return len(columns(a)[0])


def compile_signal(maps):
    """Include the terminal view as the final map, with no cut after it.

    P = future output map. R = future register contribution. The executable
    plan only contains pairs (register coordinate, state coordinate).
    """
    final_width = maps[-1].shape[0]
    p = np.eye(final_width, dtype=F)
    r = np.empty((0, final_width), dtype=F)
    plan, losses = [], []
    for a in reversed(maps):
        assert a.dtype == F and a.ndim == 2 and a.shape[0] == p.shape[1]
        assert a.min(initial=0) >= 0 and a.max(initial=0) < P
        assert a.shape[0]*(P-1)**2 < 2**63
        p, r = (p @ a) % P, (r @ a) % P
        pivots, free, _ = columns(a)
        keep, redundant, _ = columns(np.vstack([p, r]).T)
        assert len(keep) == len(pivots)
        loss = a.shape[1] - sum(j < final_width for j in keep)
        losses.append(loss)
        spare = [j-final_width for j in redundant if j >= final_width]
        extra = max(0, len(free)-len(spare))
        if extra:
            spare.extend(range(len(r), len(r)+extra))
            r = np.vstack([r, np.zeros((extra, a.shape[1]), dtype=F)])
        writes = list(zip(spare[:len(free)], free, strict=True))
        for dst, src in writes:
            r[dst, src] = (r[dst, src]+1) % P
        assert rank(np.vstack([p, r])) == a.shape[1]
        plan.append(writes)
    assert len(r) == max(losses)
    return list(reversed(plan)), p, r


def run(maps, plan, width, x, changes=()):
    changes = dict(changes)
    tag = np.zeros(width, dtype=F)
    for i, (a, writes) in enumerate(zip(maps, plan, strict=True)):
        if i in changes:
            x = (x+changes[i]) % P
        for dst, src in writes:
            tag[dst] = (tag[dst]+x[src]) % P
        x = (a @ x) % P
    return np.concatenate([x, tag])


def linear_check(maps, rng):
    plan, p, r = compile_signal(maps)
    x = rng.integers(P, size=maps[0].shape[1], dtype=F)
    expected = np.concatenate([p @ x, r @ x]) % P
    assert np.array_equal(run(maps, plan, len(r), x), expected)
    # Independent rank check through every suffix. Above, pivot selection
    # used only uncoded prefix rows. Here evaluate the actual emitted taps.
    output = np.eye(maps[-1].shape[0], dtype=F)
    regs = np.zeros((len(r), len(output)), dtype=F)
    for a, writes in reversed(list(zip(maps, plan, strict=True))):
        output = output @ a % P
        regs = regs @ a % P
        for dst, src in writes:
            regs[dst, src] = (regs[dst, src]+1) % P
        assert rank(np.vstack([output, regs])) == a.shape[1]
        assert len(writes) == a.shape[1] - rank(a)
    for i, a in enumerate(maps):
        error = rng.integers(P, size=a.shape[1], dtype=F)
        error[0] = 1
        assert not np.array_equal(run(maps, plan, len(r), x, [(i,error)]), expected)
    return dict(cuts=len(maps), state=maps[0].shape[1], terminal=len(p),
                register=len(r), additions=sum(map(len, plan)))


def double_control():
    # Two substitutions can cancel. An identity edge also illustrates the
    # general lower bound: e before a step and -Ae after it leave only B e.
    a = np.diag([1, 1, 0]).astype(F)
    plan, _, r = compile_signal([a, a])
    assert len(r) == 1
    x = np.array([7, 3, 1], dtype=F)
    for error in [np.array([0,0,1], dtype=F), np.array([1,0,0], dtype=F)]:
        y = run([a,a], plan, 1, x)
        z = run([a,a], plan, 1, x, [(0,error), (1,-error)])
        assert np.array_equal(y,z)


def ladder_check():
    # A single scalar inventory k in [0,C]. Signed d is requested, while
    # the metered transfer is clip(k+d)-k. A side register sums the latter.
    # Every suffix is monotone, so its output fibers are contiguous.
    count = splices = lost = 0
    widths = Counter()
    cap = 5
    for requests in product((-4, -1, 0, 1, 4), repeat=4):
        def replay(k, start):
            gross = 0
            for d in requests[start:]:
                new = min(cap, max(0, k+d))
                gross += new-k
                k = new
            return k, gross
        rows = [[replay(k,i) for k in range(cap+1)] for i in range(len(requests)+1)]
        m = max(max(Counter(y for y,_ in row).values()) for row in rows)
        for row in rows:
            assert len(set((y,z%m) for y,z in row)) == cap+1
            for a, b in product(row, repeat=2):
                if a == b:
                    continue
                splices += 1
                lost += a[0] == b[0]
        if m > 1:
            assert any(len(set((y,z%(m-1)) for y,z in row)) < cap+1 for row in rows)
        widths[m] += 1
        count += 1
    return dict(paths=count, substitutions=splices, invisible_at_endpoint=lost,
                register_alphabets=dict(sorted(widths.items())))


def histories(cap, depth):
    """Enumerate every locally legal choice to move or stay, even when wrong."""
    for start in range(cap+1):
        for directions in product((-1, 1), repeat=depth):
            truth = start
            for d in directions:
                truth = min(cap, max(0, truth+d))
            for moves in product((0, 1), repeat=depth):
                x, work, errors = start, 0, 0
                for d, move in zip(directions, moves):
                    y = x + d*move
                    if not 0 <= y <= cap:
                        break
                    errors += y != min(cap, max(0, x+d))
                    work += (2*x+1 - (2*cap+1)*(x+1-y) if d > 0 else
                             1-2*x - (y+1-x))
                    x = y
                else:
                    loss = x*x - start*start - work
                    assert (loss == 0) == (errors == 0)
                    assert 2*abs(x-truth) <= loss <= 2*cap*depth
                    yield x, truth, loss, errors


def tube_check():
    # Compare all pairs, with and without subsequent integer score edits.
    small = list(histories(4, 3))
    wrong_same_end = sum(x == t and e > 0 for x,t,_,e in small)
    assert wrong_same_end
    counts = Counter()
    for (x, t, a, _), (y, u, b, _) in product(small, repeat=2):
        win = int(y > x)
        threshold = abs(y-x) + (win == 0)
        for allowance in range(3):
            # Check both extreme edits. For two alternatives the winning
            # condition is monotone in the relative edit.
            certain = all(int(u+d > t) == win for d in (-allowance, allowance))
            certified = threshold > (a+b)//2 + allowance
            assert not certified or certain
            counts["accepted" if certified else "unknown"] += 1
            counts["accepted_inexact"] += int(certified and a+b > 0)
            counts["conservative"] += int(certain and not certified)
    # With no movement in a +1,-1 pair and C=3, starting at 1, two
    # false refusals return to 1. Defect 6 would vanish modulo 3.
    assert (1, 1, 6, 2) in set(histories(3, 2))
    return dict(local_histories=len(small), inexact_same_terminal=wrong_same_end, **counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("requires assertions")
    rng = np.random.default_rng(734)
    n = 64
    same = np.eye(n, dtype=F)
    same[-1, -1] = 0
    shift = np.eye(n, k=1, dtype=F)
    demo = [rng.integers(P, size=(n, n), dtype=F) for _ in range(n)]
    for a in demo:
        a[-1] = (a[0] + a[1]) % P
    results = {"repeat": linear_check([same]*n, rng),
               "rotate": linear_check([shift]*n, rng),
               "dense": linear_check(demo, rng)}
    for _ in range(80):
        dims = rng.integers(1, 10, 9)
        maps = [rng.integers(P, size=(b, a), dtype=F)
                for a,b in zip(dims,dims[1:])]
        linear_check(maps, rng)
    double_control()
    results.update(rectangular_chains=80, two_change_collisions=2,
                   ladder=ladder_check(), tube=tube_check())
    print(json.dumps(results, indent=2))
