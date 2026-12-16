# How much changes between calls?

[participant_flow.py](participant_flow.py) runs a synthetic workload on a clear
index. At the first burst the number of active owners fell by 1.7%, yet
the matching engine changed 17 times as many side quantities and credited
nearly 20 times as many owner/asset pairs. Even that misses a cost visible at
the second burst, when a heap rebuild copied 23,604 live keys.

    python3 -B docs/notes/epoch-mpc/participant_flow.py --verify --trace

The command emits JSON. Calls are numbered from zero. Quantities are assumptions
for a stress test. No exchange traffic, elapsed time or private execution rate
is inferred.

| Count | 39 | 40, burst | 41 | 88, burst |
|---|---:|---:|---:|---:|
| Active owners | 15,659 | 15,398 | 15,649 | 16,516 |
| Active orders or LP edges | 24,956 | 24,160 | 24,610 | 25,633 |
| Active unit tickets | 1,570,758 | 1,546,749 | 1,571,907 | 1,633,931 |
| Activated rows | 263 | 3,987 | 1,415 | 4,057 |
| Cancellations / replacements | 137 / 63 | 2,979 / 1,779 | 140 / 72 | 3,129 / 1,950 |
| Trader / LP owners exiting | 107 / 3 | 1,968 / 63 | 189 / 8 | 2,114 / 58 |
| Side quantities changed, counting repeats | 606 | 10,231 | 2,296 | 10,573 |
| Grouped matching steps | 70 | 756 | 337 | 720 |
| Matched lots, one count per pair | 1,180 | 19,932 | 8,841 | 18,211 |
| Owner/asset credits | 257 | 5,080 | 647 | 5,400 |

## What was admitted

Seed 73, 128 calls and eight independently funded base assets sharing a quote
unit. An owner can trade across books but cannot pledge the same collateral
twice. The model assumes fresh funding per admission, with no route or margin
constraints. Each synthetic owner has a unique identifier and never reenters
after exit.

* Start 16,000 traders and 256 LPs. Add 120 traders per later call, or 2,400
  at calls 40 and 88. Trader order counts are drawn uniformly from (1,1,2,3).
  A trader picks one side. Each order chooses book 0 with probability 0.65,
  otherwise a uniform book including 0. Draw lots from (1,1,2,5,10,20,100,250)
  and activation delay from (0,0,0,1,3). Limits are 100 plus an integer
  uniform on −4 through 20 for asks, minus that draw for bids.
* Before arrivals, sample 1% of retained owners, 25% during bursts, rounding
  down. Selected LPs and 30% of selected traders cancel everything. Remaining
  selections affect one order, replacing it with probability 0.65 or cancelling
  it otherwise. Replacement refunds the residual and admits a newly funded
  order on the same side and instrument. A trader exits upon losing the last
  order, including through fills. Scheduled orders count as retained.
* Replace each exiting LP with a new LP. Each has four immediately eligible
  reversible edges on one book chosen by owner ID modulo eight. Limits are
  97, 99, 101, 103 with the first two Y-backed and the last two X-backed.
  Each edge independently draws 50, 200 or 1,000 lots.

Across 36,486 owners, 13,984 had at least one fill or LP flip. The largest
1% of active owners by lot count each call held 21.49% of all active
ticket appearances. Book 0 accounted for 64.00% of matched lots. These
shares illustrate linkability and load imbalance. Owner count alone gives
no privacy guarantee.

## An index for the persistent cut

Use the [PositionCross rule](../standing-positions.md) with a frozen rank per
order. Trader ranks are pseudorandom. LP edges retain issue order. Lots in
one row occupy **adjacent ranks**. This changes tie outcomes relative to
randomly interleaving individual tickets. A split LP edge keeps its Y prefix
before its X suffix.

Maintain min-X and max-Y heaps ordered by limit, class and rank. Exchange
the smaller residual quantity of the two heads while the X key precedes the
Y key. Each swapped pair fixes the smallest misplaced X and the largest
misplaced Y. Neither can cross back during this call. At termination the
original K units backed by Y have been assigned to the first K keys. The
first final X limit is the minimum of the residual ask and every purchased
bid, including trader bids removed by fills. Use 255 if no X exists.
Trader sellers get that price, buyers get X and any unused quote. LP
edges reverse at their limits and the spread goes to the reserve.

For B books, N peak indexed rows, D activated or removed rows and F grouped
matching steps, amortized index work is O(B + (D + F) log(2 + N)) per call
with expected constant-time dictionary operations. The two sides of a
partially switched edge need at most two live keys. Lazy deletion rebuilds
a heap when it exceeds twice its live count. Rebuilding is linear and
cleaning many stale heads can cost O(N log N) in a single call. A large
crossing can touch most of the book. Admission, pending changes and output
aggregation also cost work proportional to their event counts. The trace
generator, statistics and conservation audit separately scan retained rows.

Across 128 calls, the index made 145,029 side updates, 78,058 heap pushes,
16,764 stale pops and 16,109 grouped matches. A full active scan would
visit 3,290,613 rows or 208,469,597 unit tickets. These counts have different
costs. A passive MPC that hides the access pattern cannot simply reuse
the heap operations. The index exposes limit order, sides, quantities,
owner linkage, activity and touched keys to its operator.

## What persists and what gets paid

Of 4,826,723 admitted lots, 788,325 trader lots filled, 2,277,538 lots were
withdrawn and 1,760,860 remained at the horizon. Another 50,631 LP side
changes left their lots in circulation. The final 17,838 owners held
27,857 rows, including 239 pending. Heaps retained 37,664 keys including
stale entries. No forced terminal liquidation is counted.

There were 532 partially filled trader order events. Grouping the 57,328
nonzero credits from fills and withdrawals by owner, asset and call left
51,608 credits. Incoming funding remains separate. This assumes owners
can link proceeds across books. No signatures, note issuance, availability
guarantees or redemption are modeled.

Every run checks conservation of each asset after each call, including
pending collateral and reserve. Expanded-ticket sorts check 11,111 books
of up to four rows at two extreme ticks and a 12-call history. With
`--verify` all 1,024 book calls also check prices and per-row movements
against an independent sort of the owner inventory weighted by lot count.
