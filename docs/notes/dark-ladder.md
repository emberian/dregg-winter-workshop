# What if the LP sees only the exit?

Research model, 16 December 2026. A liquidity provider funds a policy, receives no per-fill reports or decryptable balance updates, and chooses when to leave irrevocably. We want to specify which economic facts really have to exist before exit. [Lean model](DarkLadder.lean) · [Two-exit experiment](dark-ladder.py) · [Earlier dispatch model](private-dispatch.md).

[Standing positions](standing-positions.md) extends this to simultaneous conditional trader positions and a three-party computation with two scheduled closes and a fixed terminal exit.

## The contract changes the observation

Freeze the policy, backed inventory, trading rule, admission order, exit rule and permitted information before the first trade. A request to exit fixes a ledger cutoff and disables cancellation **before** revealing a payout. Hide intermediate deltas from the LP itself. Giving the LP an encrypted history under its own key defeats that property.

Two equal-price sales leave the same terminal portfolio whichever was first. A volume-dependent rebate, a per-trade fee counter or a distinctive price at one instant may distinguish the histories again. If sales ordinarily pay 4 and one target sale pays 5, terminal proceeds minus four times the sold count reveal the target bit. A free choice of the effective cutoff also lets an LP inspect one prefix. Compare histories under *every permitted stopping strategy*, including new seats, colluding exits and ordinary trader access. A guaranteed buyer and a firm LP sale are distinct contracts.

The workshop's [provider-local dispatch](../../dsig-v2/crates/dsig-dark-coord/src/dark_dispatch.rs#L446) takes the provider's private plan as input. A provider executing that step learns the plan. Here the LP proves or authorizes its policy once at entry. The venue must be able to advance it without the LP participating again.

The earlier inventory in Dark Egg Research (`docs/LOCAL_LINEAGE.md`) points to Breadstuffs. Its `fhegg-solver/src/lib.rs` lists eight families including flow LP, CFMM routing, portfolio optimization and package packing. The clear solvers and certificates are valuable references. Encrypted uniform crossing and shared arithmetic have separate implementations. In `fhegg-fhe/src/dark_amm.rs` the LP can track the public deltas. The active clamp in `fhegg-fhe/src/fhir/private_box.rs` keeps values shared but discloses which face was selected. That branch can give away when an LP hits its limit. The queue below needs private comparisons and private selection throughout.

## A reversible discrete convex policy

One pair, integer lots, no interest, fees or external inventory changes. Each LP supplies a nondecreasing list of marginal prices. A lot on the sold side holds its exact price in Y. On the unsold side it holds one X. Moving across an edge and back restores the holdings. Each initial portfolio must fund the chosen side of every lot. Require a common feasible initial cut, or negotiate a separate opening trade. Arbitrarily splicing in new owners can violate this condition.

Let Φᵢ(s) be the cost of the first s lots of owner i. Combine the policies by min-plus convolution

    F(k) = min over Σsᵢ=k of ΣΦᵢ(sᵢ).

Combining parallel cost functions by infimal convolution has precedent in [Bhaskara, Frongillo, Lindgren and Papireddygari](https://arxiv.org/abs/2311.08725). For this discrete case, merge the sorted marginal lists once, respecting owner order within ties. F(k) is the sum of the first k prices. Keep the policies, backing, aggregate curve, commitments and recovery material. Between membership changes the only evolving **inventory coordinate** is k. A move from k to k′ exchanges k′−k X for F(k′)−F(k) Y. Require both endpoints in range. Negative amounts reverse direction.

| State | k | A holds (X,Y) | B holds (X,Y) | Trader pays Y |
|---|---:|---:|---:|---:|
| Start | 2 | (3,2) | (3,1) | — |
| Buy 3 X | 5 | (1,12) | (2,4) | 13 |
| Sell 2 X back | 3 | (3,2) | (2,4) | −10 |
| Alternatively buy 1 X from the start | 3 | (3,2) | (2,4) | 3 |

The merged order is 1B, 2A, 3B, 4A, 6A, 7B, 8B, 9A. Rows are counterfactual reconstructions. The venue need not write a running portfolio for either LP. When B leaves at 3, remove every B lot and subtract its one sold lot from k. A still holds (3,2). This is a specific trading rule. It makes no promise of LP yield. Returning across the same edges transfers no net principal.

### A compact certificate

For every price p compute the aggregate discount D(p) = Σ max(p−price,0) across all lots. Then

    p k ≤ F(k) + D(p)

with equality at a price between the last sold and first unsold lot. The equality and the global lower bound certify the minimum. On a fixed price grid with counts cⱼ, D(p) = Σⱼ cⱼ max(p−j,0). For a public candidate p this is a linear function of secret counts. With a private boundary, computing all grid entries by a fixed scan and selecting secretly avoids revealing an address. The two endpoints give a trade price. There is no iterative solver in this special case. Custody, arithmetic widths, checking the histogram against funded policy commitments and actually computing the private selections remain open.

For a queue of signed market orders that consent to partial fills, each request translates the cursor and clips to the book. A whole segment has form B(x) = max(L,min(H,x+d)). To compose A then B, add shifts and apply B to both bounds of A. These summaries associate, permitting a parallel prefix scan for all endpoint prices without changing order. Reset at membership changes. A price limit, fill-or-kill switch, fee tier or path-dependent policy needs its own argument. Never clip a guaranteed debt.

### What Lean checks

* [prefix_optimal](DarkLadder.lean#L88) proves existence of a tight price and minimal cost among all equally sized sublists. [owner_prefix](DarkLadder.lean#L122) shows that each owner's selection is a prefix.
* [tap_conserves](DarkLadder.lean#L140) accounts for both assets. [tap_out](DarkLadder.lean#L153) preserves every other payout under deletion, including at a tie. [telescope](DarkLadder.lean#L165) cancels intermediate principal payments.
* [compose and associative](DarkLadder.lean#L196) check the clipped queue algebra for unbounded integers.
* [funded_run](DarkLadder.lean#L251) preserves exact X and Y backing over any finite interleaving of authorized model steps from a backed initial vault. A trade debits the cursor change in X and credits the potential difference in Y. An exit pays both components and removes the owner's lots. This assumes atomic payment of each agreed trade.
* [Adjacent exits commute](DarkLadder.lean#L277) for distinct owners in the fixed-order model. A trade and an exit need not commute. In the example the next lot costs 3 before B leaves and 4 after B leaves. A venue that can reorder these actions can move the execution price despite proving each transition correctly.

The model starts with a merged list and exact arithmetic. It does not verify the merge implementation, funding, private histogram, encryption, randomized ties, ledger ordering or exit liveness. Run `lean +v4.37.0-rc2 -j2 docs/notes/DarkLadder.lean`.

## The price can reveal the inventory

An LP who can buy a single lot learns a marginal price. If A knows its own prices 2,4,6,9, a next price of 3 identifies one sold A lot. A next price of 7 identifies three. An immediate reversal in a quiet market returns the principal at zero cost in this model. A hidden cursor alone cannot deliver literal inventory secrecy. Publishing the before and after cursors on withdrawal also reveals the departing LP's sold count. An admission rule that changes with the inventory presents another signal.

### A decision the venue can leave unresolved

Consider a bin of N identical lots at one price, all initially funded with X. LP A owns a lots and s lots are now sold. Authorize a uniform hidden tie order. Conditional on the aggregate history alone, A's sold count J has law

    Pr[J=j] = choose(a,j) choose(N−a,s−j) / choose(N,s).

For (N,a,s) = (10,4,5) the weights are (6,60,120,60,6) out of 252. Even knowing every trade, the best guess succeeds with probability 10/21 under this model. Full and empty bins give no uncertainty. Distinctive policies and unique prices are poor hiding places.

**We can defer the draw itself.** At A's irrevocable exit, sample J, pay (a−J) X and J times the price in Y, and keep (N−a,s−J). Under a hidden uniform order, deleting all A positions leaves a uniform ordering of survivors independent of the removed positions. This gives the same law for later exits, including trades reversing direction after A leaves, provided nothing else reads individual assignments. Thus the private intermediate ownership of a particular sold lot need never be instantiated. LPs have to consent to this allocation risk. Fixed pro rata is a different rule with different disclosure.

`python3 docs/notes/dark-ladder.py` compares the exact joint payout distributions from fixed permutations and deferred draws over 12,964 small three-owner cases with two exits and an intervening signed order, including orders chosen from the first result. These are finite checks. A protocol still needs unbiased private sampling tied to the unique exit, no selective retry, proof of funded inventory, and an exit path after failures. A ledger-visible rejection count or a coalition learning all residuals could break the intended observation model.

## First venue experiment

Use an agreed public price grid, fixed padded capacity and secret counts. Admit sealed, bounded policies once. Keep the aggregate state secret-shared or encrypted under a separately specified corruption model. Link a proof of each ordered transition to the previous root, every admitted request, available encrypted trader delivery and the new root. Allow exit only from a uniquely finalized cutoff with the full reservation consumed once. Test a missing operator at that cutoff. A ledger that verifies every submitted proof can still censor a request, hide the data or strand an exit if nobody can evaluate the sealed state. An internally fair draw is useful only if the venue cannot withhold unfavorable results.
