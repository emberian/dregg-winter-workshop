# When does a fill have to exist?

16 December 2026 · [Open markets](open-markets.md) · [Measurements](epoch-mpc/turnover.json) · [Participation experiment](epoch-mpc/participant_flow.md)

What must the next participant be able to do? An escrowed trader entitled to an immediate partial withdrawal needs a recoverable individual balance. A trader committed through a common cutoff might need only a guarantee that the eventual allocation is fixed by the admitted history. These contracts admit different algorithms.

The Python programs here are executable specifications, differential checks and cost experiments. Some operate in cleartext. The masked experiments evaluate the three-party arithmetic in a single process with a trusted preprocessing dealer. The Lean results establish properties of the stated mathematical models. They do not verify the Python, prove transcript privacy or perform ledger settlement.

## A price, a boundary and a portfolio

The [clearing rule](standing-positions.md) hands the K cheapest unit tickets to the quote side. At equal prices it orders trader asks, reversible LP lots and trader bids, then applies frozen tie ranks. The first base-side ticket gives the price. Its **full key** determines every individual side. With no base ticket, use an infinity sentinel.

[FillBoundary.lean](FillBoundary.lean#L60) proves that membership of the proposed boundary and a strict predecessor count of K certify the cut. The [local update](FillBoundary.lean#L97) needs only that key and the ticket's own data. Price alone can leave an at-price trader uncertain even with the full histogram. Publishing the key could disclose the marginal trader or class. A secret comparison with that key still requires computation.

After arbitrary removals, adding m **unit lots** can move at most m surviving lots, all in one direction. [churn_bound](FillBoundary.lean#L199) assumes unchanged surviving terms and tie ranks. Ten new orders of a million lots each are ten million new units. Repricing a position counts as removal and entry. A rule that changes everyone's priority or the LP policy between calls is outside the bound.

The [clear AVL reference](epoch-mpc/lazy_rank.py) stores one node per retained order, including unclaimed balances. With contiguous ranks per order, a close descends to one boundary. Along the path it tags whole sibling ranges with an execution price or a new LP side. Entry, close, lookup and exit each touch O(log N) nodes for N orders. Listing F individual fill records costs O(F). An initial 10,000-owner, 521,858-lot close retired 223,721 trader lots in 29 touched nodes. Recovering all 10,000 portfolios still required 10,000 lookups. The host sees the book, comparisons and access paths.

## Two private algorithms

The [editable book](epoch-mpc/grouped.py) commits one quantity per order at a single limit. Let G be the tick count, N the padded order capacity and D the slots changing hands. The public price comes from the persistent aggregate histogram. For the remaining quote-side capacity R at that price and cumulative quantities Sᵢ, the quantity assigned to i is

    min(R, Sᵢ) − min(R, Sᵢ₋₁).

One parallel layer of private clipping covers every prefix. We scan both possible trader sides to hide which is present. The same clipped values determine the fills, remaining inventory and next aggregate. Better-priced traders retire as a range. Their original quantities and the public price history suffice to reconstruct the first strict improvement at exit. LP spread is tracked separately. A seller of five lots with limit 1 can fill two at 1 and three at 4, receiving 14. Charging all five at either price would fail the control.

At fixed word size the close costs O(G+N) work with O(GN) dense shared storage. Admitting D fresh rows costs O(GD), with a separate key and signature per order. A batch of D trader exits touches O(GD) words plus O(GU log H) public history work for U distinct activation times over H calls. The current implementation also checks a public slot mask at entry and exit. LP slots may retire but cannot be added after the first cut.

[Signed experiment](epoch-mpc/grouped_bench.py), local medians where repeated, 8,000 trader slots and 2,000 LP slots. The 256-tick book starts with 501,736 lots. Replacements withdraw old orders and register new owners at those ranks. Each generation has a distinct test key. Test authorization, fresh share generation, encryption, signature checks and decryption are local. Release authority is assumed. The withdrawals return masked balances, without a spend proof.

| Replacements per call | Calls | Exit ms | Fresh signed intake ms | Insert ms | Close ms |
|---:|---:|---:|---:|---:|---:|
| 0 | 8 | 0 | 0 | 0 | 33.0 |
| 10 | 8 | 0.33 | 5.66 | 0.10 | 33.0 |
| 100 | 8 | 1.61 | 53.83 | 0.78 | 33.0 |
| 1,000 | 4 | 13.63 | 533.38 | 6.26 | 33.1 |
| 5,000 | 1 | 66.06 | 2,702.69 | 27.12 | 32.6 |

The 30 calls, including the initial close, produced 19,880 independently checked wallet results. Initial intake took 5.39 s. Final cash-out took 83 ms. Price discovery used 29,082 online bytes, allocation another 2,497,500 per close. Those counts exclude intake, 2,325,087 bytes of preprocessing per call and separate terminal delivery. A sparse private book still pays for its padded shape. The final price itself can reveal an isolated ask.

### Change the mandate

The [deferred experiment](epoch-mpc/deferred.py) admits new cohorts, uses oldest-first execution on each side and forbids cancellation, early use of proceeds and LP edits until a common exit. Its eager comparator uses the **same** priorities. The interpretation of a position is a right to an eventual result. There is no individual balance to query during a run.

At the price, let A and L be total asks and LP mass. Two private clips min(R,A) and min(R,A+L) determine the aggregate split among all three classes. Strictly better ticks clear in full. The market continues using these aggregates. At exit, a strict price improvement partitions each queue into independent intervals. Within each interval, earlier orders always have priority. Their total at-limit fills are one prefix of the admitted quantities. An ask can only participate in a limit-price queue at a running high since entry. A bid requires a running low. Repeated visits to the same price before a strict improvement collapse into one allocation. Replay those prefixes in parallel, then correct the remaining quantities at their first strictly better prices.

This changes the scaling variable from the number of times a position was live to the number of distinct relevant price records. For T closes, G ticks, N eventual orders and L LP slots, the terminal comparison count is at most N(min(G,T)+1)+L for N trader orders. In each direction only record prices matter, and the initial price can count for both. Dense local input work still costs O(NG). The terminal code also scans public prices for each distinct clearing tick. A monotone price path is an adverse case.

| 32 calls, 8,192 traders + 1,808 LPs | Distinct prices | Terminal comparisons | Online MB including terminal allocation | Eager MB |
|---|---:|---:|---:|---:|
| Flat | 1 | 18,192 | 3.464 | 81.703 |
| Mixed | 6 | 49,552 | 7.815 | 81.703 |
| Rising stress case | 32 | 208,656 | 29.891 | 81.703 |

The widths, traffic and amount of terminal work depend on public prices. The mixed run used 930,624 bytes for all price searches, 9,024 bytes of subsequent aggregate arithmetic and 6,875,340 bytes to compute terminal shares. The 32 calls still use 14 online rounds each, plus seven terminal rounds. Both strategies and an independent sorted book agreed on every price, terminal portfolio and total reserve. Input shares, owner transport, the dealer, network latency, proofs and settlement are outside the online MB. These experiments do not make a throughput prediction.

## Change the problem itself

**Flexible routing.** [Resource plans](epoch-mpc/resource_plan.py) compile menus of atomic offers into a tree. A named leg contributes signed units to a balance port or spends a bounded permit. Keep joint costs and child pointers for the states that remain relevant outside each component. At fixed boundary size and fixed incidence, changing one offer recomputes O(log N) nodes. Reporting every result still takes O(N). In a clear 10,000-slot run with three permits, one edit averaged 182.4 candidate pairs versus 56,234 for a complete recomputation. With 31 permits the edit averaged 8,174.3. Reordering 12 interleaved independent pairs to preserve locality reduced peak table size from 4,096 to two states. Revealing the sparse plan and update path would leak private activity.

**Fixed, preauthorized priorities.** Each holder instead supplies an ordered stack of atomic multi-asset transfers and authorizes any prefix under simultaneous net settlement. Let xᵢ give the chosen prefix length. The requirement per asset is

    spendᵢ(xᵢ) ≤ depositsᵢ + receiptsᵢ(x).

If spending is monotone in the owner's prefix, receipts are monotone in all prefixes, and resources are exclusive, the coordinatewise maximum of two feasible plans is feasible. There is a greatest plan. [Lean](PrefixNet.lean) proves existence, order independence of certified outcomes and soundness of pruning. A shortfall at a rank must hold even counting all receipts available before deletions at that rank. This makes it impossible to justify excluding two mutually supporting payments by assuming the other has disappeared. Predetermined queue settlement has direct antecedents in [Bech and Soramäki](https://www.bcu.gub.uy/Sistema-de-Pagos/Documentos%20banco%20Internacional%20de%20Pagos/gridlock.pdf#page=12).

The [clear queue](epoch-mpc/prefix_net.py) starts full and removes insolvent suffixes. Under only downward edits, each transfer leg is removed at most once. One shock still caused 9,999 deletions in a chain of 10,000. New deposits may revive a cycle that no single local action can restart. Flexible routing can beat a fixed priority by an arbitrarily large factor. The greatest plan here covers simultaneously nettable obligations. A feasible cycle need not have a first executable gross transfer.

**Change the numerical contract.** [HostileScore.lean](HostileScore.lean) checks a different design axis. For fixed feasible binary allocations and independently bounded scores, evaluate a candidate with its own edges at their lowest scores and unused edges at their highest. Every alternative obtains its largest relative advantage there, since shared terms cancel. This one exact optimization question characterizes robustness across the whole box, with explicit tie priority or regret. Arbitrary common row shifts cancel when every feasible plan selects the same multiset of row labels.

For instance, dispatching exactly one machine per job to maximize the product of row-softmax probabilities only needs the sum of chosen logits. The denominators cancel. Idling can invalidate this shortcut. The Lean result assumes certified score intervals. It does not establish their provenance, verify inference or preserve probabilities observed by another program.

[Which private policies can share one settlement?](common-plan.md) adds a permission test for every action. Independent policy choices admit a common plan for guaranteed upward-closed goals. A single private bit shared across two actions can change that conclusion.

## Scale and trust

[Robinhood's November 2026 metrics](https://investors.robinhood.com/static-files/0c7e39de-bc88-45cb-af0f-d15d028ad3b9) report 28.8 million funded customers and daily averages of 5.1 million equity and 2.4 million options trades. Executions distributed uniformly over a hypothetical 6.5-hour replay would average 321 per second. This does not give peak rates, cancellations, distinct traders, amendments or proofs. In a separate [eight-instrument trace](epoch-mpc/participant_flow.md), active owners fell 1.7% at a burst while changed side quantities rose 17-fold. Test correlated bursts, withdrawals, proof queues and restart recovery before extrapolating.

Treat all enclaves and their snapshots as one compromised domain. They can run public planning or a single share in a protocol explicitly secure against losing that domain. Keep independent custodians, verifiable admission, unique finalized inputs and durable release policy outside its control. A dealer that knows mask m and a worker that sees y−m together recover y exactly. The present simulated dealer is unsuitable. Rollback can also reuse a mask. [Malicious three-party computation](https://opencryptology.org/2019/1390) and [SPDZ2k](https://opencryptology.org/2018/482) illustrate different corruption models. Neither provides a security proof for this code. Threshold secrecy, detection of incorrect computation and guaranteed completion under withholding remain separate research problems.

## Run

From the workshop root, with Python dependencies as in [standing positions](standing-positions.md), run

    cd docs/notes
    d=$(mktemp -d)
    lean +v4.37.0-rc2 -j2 -o "$d/PositionCross.olean" PositionCross.lean
    LEAN_PATH="$d" lean +v4.37.0-rc2 -j2 FillBoundary.lean
    lean +v4.37.0-rc2 -j2 PrefixNet.lean
    lean +v4.37.0-rc2 -j2 HostileScore.lean
    cd epoch-mpc
    python3 -B grouped_bench.py
    python3 -B deferred.py
    python3 -B participant_flow.py --verify
    python3 -B lazy_rank.py
    python3 -B resource_plan.py
    python3 -B prefix_net.py
