# Which detours could change a dispatch?

Run `python3 -B docs/notes/epoch-mpc/market_tube.py`. This is a cleartext
experiment on [the permit market](hidden_elimination.py). One owner per
layer chooses a transition and consumes permits. The route starts and ends
at state zero and spends at most the budget. An owner quotes one cost per
transition, **shared** across all possible incoming permit balances.

## A barrier for the entire allocation

Unroll vertices as (layer, state, permits already spent), joining every
valid end to a common sink. Freeze an approximate value h with zero
terminal values. For every arc e from u to v with certified integer menu
interval [l, b], the local residual lies in

    [l + h(v) − h(u), b + h(v) − h(u)].

Here h is the Bellman solution on the initial lower endpoints. Every
outgoing row therefore has minimum lower residual zero. Path residuals
sum to cost minus h(start). Tightening the intervals preserves these
identities without refitting h. A crude sufficient gap at the first solve
is a second distinct path's lower residual strictly exceeding the sum of
widths on the optimistic winner x. Long shared subpaths can spoil this test.

Instead evaluate [the hostile corner](refine_plan.py) at x, using upper
costs on its menu entries and lower costs elsewhere. This simultaneously
minimizes every competitor's advantage expressed as cost(y) − cost(x).
A shared entry cancels even if the two arcs start at different permit
balances. A correlated model can exclude that corner, in which case the
test remains sufficient.

Every competing route splits at shared vertices into excursions off x.
The hostile difference adds across them, including the secondary rank.
A negative lexicographic total requires at least one negative excursion.
Conversely any such excursion can replace its segment of x on its own.
A backward min-plus pass stops at first reunion and returns the most
dangerous excursion **per departure**. No negative pair certifies x.
Overlapping alternatives need never be taken jointly.

To reproduce the dispatcher on ties, encode the boundary digits
`state * (budget + 1) + cumulative_spend` in radix
`states * (budget + 1)` (at least two). Compare the final boundary
first, then the split points in preorder of the actual reduction tree.
At the first difference, the left endpoint is fixed by an earlier digit
or the initial state. Thus cumulative spend orders the left child's usage
correctly. Each digit is additive across disjoint segments. Python's
rank integers grow linearly in route length in bits.

Recompute x at the current lower endpoints after each batch. Any winning
hostile excursion must differ on some uncertain **incumbent** entry.
Otherwise it would already beat x at those lower endpoints. Reveal the
union of these incumbent entries, optionally adding the challengers'
differing entries. Each batch resolves at least one cost permanently.
The stopping rule certifies the action vector. Exact total, prices,
payments and individual incentives are separate questions.

## What the scans bought

Each uncertain entry is in a bucket of d consecutive integer ticks.
Dense costs are uniform in 0 through 1,000. The sparse fixture reproduces
the dispatcher's seeded offers with exact idle and blocked entries.
Two states and two permits throughout this table. Cells give exact menu
entries read / adaptive batches for this algorithm.

| Owners | Book | d | Uncertain | Incumbent only | Both |
|---:|---|---:|---:|---:|---:|
| 512 | dense | 4 | 6,144 | 15 / 1 | 30 / 1 |
| 4,096 | dense | 4 | 49,152 | 123 / 2 | 196 / 1 |
| 4,096 | dense | 16 | 49,152 | 1,747 / 4 | 3,870 / 2 |
| 4,096 | sparse | 4 | 8,178 | 247 / 4 | 735 / 1 |
| 512 | all zero | 4 | 6,144 | 512 / 1 | 1,535 / 1 |

The 4,096-layer graph has 98,274 arcs. Budget one full graph pass to
build h and two per solve, including the last solve. For dense d=4 this
gives 687,918 arc slots versus 491,370. The script counts scan capacity,
excluding traceback, rank bit complexity, input quantization and test
oracles. It generates bounds from exact data. Savings require independently
cheap trustworthy bounds and relatively expensive exact queries.
Every reported path is checked against the sequential objective and a
separate balanced reduction at exact costs and at the final hostile corner.
Ninety small cases also run exhaustive search and the shared dispatcher.

## What overlap cannot diagnose

* In a 64-owner two-corridor fixture, raising one last-row cost by one tick
  flips **every** action. Only the first departure threatens. The same
  overlap and request occur when the actual cost stays zero.
* On 64 zero-cost layers with no permits, h is exact and every true
  Bellman defect vanishes. Bounds [0,1] still give 63 threatening departures.
  Incumbent-only opens 64 entries, both sides 190. All 64 incumbent
  queries are necessary under independent boxes because any unqueried
  winner entry could rise alone and lose to a bypass.
* Smoothing changes the objective. With weights 2^(-cost), soft value
  lies between hard minimum minus log₂(number of routes) and hard minimum.
  In the three-owner control one first move has completion costs 0,100,100,
  another 1,1,1. The latter has more mass despite losing the hard decision.
  Even a zero soft Bellman defect leaves this entropy bias.
* Two books have identical buckets, path, cost 18 and batch sizes 3,2,2.
  Their last queried addresses differ. Counts alone cannot hide the
  refinement trace. The planner sees the book intervals and openings,
  the oracle sees addresses, and local access patterns expose internal
  choices. This experiment provides no private execution or authentication.
