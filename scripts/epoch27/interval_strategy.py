"""Exact cost of deciding a greedy token from closed independent intervals.

Run this file for exhaustive combinatorial controls. Pass --emit to produce
a derivative of the 27B sampler harness for the same real readout inputs.
See docs/notes/interval-strategy.md. The counts exclude the dense head.
"""

import itertools
import sys
from pathlib import Path


def emit():
    base = Path(__file__).with_name("certified_sample.rs").read_text()
    marker = "                // A global sampled winner"
    if base.count(marker) != 1:
        raise ValueError("expected the audited rank() interface")
    # Retain the oracle and all its sampler checks; add costs of both masks.
    print(
        base.split(marker)[0]
        + r"""
                let c = win[0];
                let key = |v: f32, j: usize| Key(f64::from(v) + f64::from(q) / 65536.0 * gumbels[j], j);
                let low=key(bounds[c].0,c);
                let actual=key(logits[c],c);
                let mut take=usize::from(key(bounds[c].1,c)>low);
                let mut skip=0;
                let mut feasible=true;
                for j in 0..N {
                    if j==c {continue;}
                    let hi=key(bounds[j].1,j);
                    let value=key(logits[j],j);
                    assert!(value<actual);
                    if hi>actual {
                        assert!(key(bounds[j].0,j)<hi);
                        take+=1;
                    }
                    if hi>low {
                        feasible &= value<low;
                        skip+=1;
                    }
                }
                let opt=if feasible {take.min(skip)}else{take};
                assert!(opt<=opened.len() && opened.len()<=opt+1);
                println!("{use_energy},{row},{q},{take},{skip},{feasible},{opt},{}",opened.len());
            }
        }
    }
    Ok(())
}
"""
    )


if __name__ == "__main__" and "--emit" in sys.argv:
    emit()
    raise SystemExit


def key(values, i):
    return values[i], -i


def masks(lo, hi, true, winner):
    # The verifier obtains true[winner] only on the first branch. Other
    # values are inspected only for members of the respective mask.
    others = [j for j in range(len(lo)) if j != winner]
    need = {winner} if lo[winner] != hi[winner] else set()
    need.update(j for j in others if key(hi, j) > key(true, winner))
    skip = {j for j in others if key(hi, j) > key(lo, winner)}
    if any(key(true, j) > key(lo, winner) for j in skip):
        skip = None
    if any(j != winner and key(true, j) > key(true, winner) for j in need):
        need = None
    return need, skip


def certified(lo, hi, true, opened, winner):
    # Check a supplied certificate against the worst completion for winner.
    v = key(true if winner in opened else lo, winner)
    return all(
        i == winner or key(true if i in opened else hi, i) < v for i in range(len(lo))
    )


def policy(lo, hi, true, costs):
    """Return costs of both policies after their common mandatory prefix.

    Results are (leader-first total, others-first total, C, S, mandatory).
    If already decided, the conventions C=S=1 make the formulas uniform.
    """
    lower = list(lo)
    upper = list(hi)
    paid = 0
    ids = range(len(lo))
    while True:
        b = max(ids, key=lambda j: key(lower, j))
        rivals = [i for i in ids if i != b and key(upper, i) > key(lower, b)]
        if not rivals:
            assert b == max(ids, key=lambda j: key(true, j))
            return paid, paid, 1, 1, paid
        j = max(ids, key=lambda i: key(upper, i))
        if j == b:
            break
        assert lower[j] != upper[j]
        paid += costs[j]
        lower[j] = upper[j] = true[j]
    c = costs[b]
    s = sum(costs[j] for j in rivals)
    assert c > 0 and s > 0 and lower[b] != upper[b]
    lead = paid + c
    best = key(true, b)
    for j in sorted(rivals, key=lambda i: key(upper, i), reverse=True):
        if key(upper, j) < best:
            break
        lead += costs[j]
        best = max(best, key(true, j))
    assert best == max(key(true, j) for j in ids)
    other = paid + s
    if max(key(true, j) for j in rivals) > key(lower, b):
        other += c
    else:
        assert b == max(ids, key=lambda j: key(true, j))
    return lead, other, c, s, paid


def exhaustive():
    n = 3
    ids = range(n)
    states = list(itertools.combinations_with_replacement(range(4), 3))
    subsets = [{i for i in ids if mask >> i & 1} for mask in range(1 << n)]
    schedules = list(itertools.product((1, 2, 5), repeat=n))
    tested = impossible = 0
    for cells in itertools.product(states, repeat=n):
        lo, true, hi = zip(*cells, strict=True)
        w = max(ids, key=lambda j: key(true, j))
        valid = [o for o in subsets if certified(lo, hi, true, o, w)]
        for claim in ids:
            choices = [o for o in masks(lo, hi, true, claim) if o is not None]
            if claim != w:
                assert not choices
                impossible += 1
            else:
                assert set(map(frozenset, choices)) <= set(map(frozenset, valid))
                assert all(any(m <= o for m in choices) for o in valid)
        for costs in schedules:
            opt = min(sum(costs[i] for i in o) for o in valid)
            first, other, c, s, prefix = policy(lo, hi, true, costs)
            assert min(first, other) == opt
            assert (first if c <= s else other) <= 2 * opt
            # Randomness chooses only an order. Compare exact expectations.
            assert (first * s * s + other * c * c) <= (
                opt * (s * s + c * c) + (opt - prefix) * s * c
            )
            if costs == (1, 1, 1):
                assert first <= opt + 1
            tested += 1
    for truth, outcome in (((2, 0), (2, 1)), ((4, 2), (1, 2))):
        assert policy((1, 0), (4, 3), truth, (1, 1))[:2] == outcome
    print(
        f"boxes_with_realization={len(states) ** n} weighted_tests={tested} wrong_claims_rejected={impossible} tight_pair=pass"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    exhaustive()
