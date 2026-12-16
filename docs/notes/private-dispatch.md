# What does the delay buy?

Research note, 16 December 2026. Companion to [firm fills with deferred delivery](private-market-functionality.md#fix-the-trade-now-and-discharge-it-later). All guarantees below are properties of small ideal models. No UC or implementation claim.

**Different LP contract.** The sale-bit experiment below gives an LP a report per decision. With [irrevocable exit as the only LP report](dark-ladder.md), the appropriate observation is a terminal portfolio at a chosen stopping time. The repeated-miss experiment cannot be applied unchanged.

## Three clocks

* **Award.** The trader irrevocably exchanges an input for a funded private right. A user can already act on the answer. Moving later events cannot hide this answer from that user. Consume the original order's refund authority at award.
* **Sourcing.** The vault may defer which backing to use, match offsetting obligations, or substitute assets while keeping the right intact. This is where waiting can change the set of promises it can make.
* **Maturity.** The holder can exercise the right at T or later, even if the matcher has vanished. Funds must remain available after T until spent. A claim can mature without emitting a transaction. If the requirement is actual automatic payment, some live actor still needs authority, data, fees and an inclusion path.

### Which observer?

Suppose a recognizable output appears at arrival time plus an independent uniform delay in 0…W−1. For two possible arrivals d slots apart, 0 ≤ d ≤ W, the release distributions have total variation d/W. The earliest d slots are impossible in the late world. Therefore even approximate differential privacy requires δ ≥ d/W for any ε. For r recognizable independent sibling releases, the event that at least one lands there requires δ ≥ 1−(1−d/W)^r. With W=100 and d=10, ten such outputs increase this lower bound from 10% to 65.13%. These are bounds for those observations, not estimates of real linkage rates.

A common calendar batch after both arrivals removes this particular timestamp difference. It still exposes a boundary. Equalize count, byte shape, fees, recovery reads and submission behavior across the histories being compared. Commitments and ciphertexts already recognizable to the observer must not just reappear unchanged. [TumbleBit §IV](https://www.ndss-symposium.org/wp-content/uploads/2017/09/ndss201701-3HeilmanPaper.pdf#page=6) is a useful precedent for epoch-based matching. If the observer can ask for a fresh quote, the answer itself remains a separate signal. [Twilight §4](https://www.usenix.org/system/files/sec22-dotan.pdf#page=6) examines how repeated admission queries expose capacity.

### A note can mature silently

Commit to an absolute maturity and give the owner its opening at award. A private spend proves maturity ≤ a public epoch that the ledger checks is no later than its own clock. This permits stale but valid proofs. No matching server needs to scan encrypted state and no FHE is needed for this predicate. Avoid a distinct public spend type for a scheduled note if that distinction is sensitive. [Bontekoe et al. §III.K](https://ris.utwente.nl/ws/portalfiles/portal/296207842/Bontekoe_2022_Balancing_privacy_and_accountabilit.pdf#page=7) describe a hidden relative timelock. Pool5 has a [typed output](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit.rs#L728) but [ordinary input checks](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit.rs#L823) exclude it. A new spend relation, wallet recovery, and verification on the target ledger are required.

If release smoothing itself matters, take N lots, W positive epochs and a private integer phase 0 ≤ r < W fixed at issuance. At elapsed epoch e clamped to [0,W], the matured prefix has length

    U(e) = floor((e N + r) / W).

The schedule is monotone, never differs from straight-line release by a full lot, and ends at N. N=10, W=8, r=3 gives 0,1,2,4,5,6,7,9,10. This is a random phase if r is sampled uniformly. The subsequent installments are correlated and fully predictable given r. If W divides N there is no timing variation. It is a funding tool. Releasing each lot publicly would create a distinctive pattern.

Assign ranges of the original lot indices. A holder of [a,b) can redeem max(0,min(b,U)−a) lots. A split at c partitions that amount exactly. Consume the input once and preserve the same schedule and disjoint ranges on all successors, including any unredeemed tail. Resampling phases on split would allow acceleration. Revealing N, r or coordinates to another holder can expose the parent, so this arithmetic alone does not give private delegation. An ordinary single maturity avoids this metadata. Never count expected exercise delays as released collateral.

## The liquidity provider also gets an answer

One funded buyer needs one X. A probing LP offers a unit. If there is no rival, always sourcing available outside liquidity guarantees the probe a sale. With one eligible rival, a fair draw gives the probe a miss half the time. A single miss rules out the first world. With eligibility fixed, fresh independent draws and renewed budgets over ten rounds, the probability of at least one miss is 1−2⁻¹⁰. The buyer can get identical notes in both worlds. This signal occurs entirely in the LP's own account.

### A tight bound for a fixed service window

Fix D firm purchases at one price, n preassigned supplier slots, at most one lot per slot over the window, k privately eligible slots. All subsets are possible. A separately funded house can cover any residual. Each eligible supplier learns its own binary sale outcome. Require its distribution to remain unchanged when any one other slot switches eligibility. Hold D and terms fixed. Exclude the house's inventory view and any additional messages from this experiment.

Let pᵢ be slot i's probability of selling when eligible. Flipping other slots one at a time shows that pᵢ is the same for all eligible sets containing i. In the all-eligible world, Σpᵢ ≤ min(D,n). The k smallest probabilities sum to at most k min(D/n,1). Thus **some k-eligible book can supply at most k min(D/n,1) outside lots in expectation**.

This worst-case bound is attainable. Sample min(D,n) distinct slots uniformly before checking eligibility. Use selected eligible slots. The house covers the rest. Never redraw a missed slot from the eligible set. Each LP's own allocation law is independent of the others. This argument covers the specified observation only. A revealed house residual, identities, price changes, eligibility-dependent retries or public reserve updates can invalidate it. Sampling slot identities also requires fixed, funded participation rights to resist aliases.

| n | k | D | Outside lots with exact LP privacy, worst-case optimum | Outside lots ignoring privacy | Extra expected house use |
|---:|---:|---:|---:|---:|---:|
| 8 | 4 | 1 | 0.5 | 1 | 0.5 |
| 8 | 4 | 4 | 2 | 4 | 2 |
| 8 | 4 | 8 | 4 | 4 | 0 |

Here is a real benefit of pooling demand before assignment. At D=8 all available supply can be used privately. The house still supplies four lots. There is no free gain from making the window longer if LP capacity scales equally fast, if demand fails to materialize or if eight independent per-trade decisions remain visible. A firm promise must cover the worst allowed branch even when expected house use is small.

## Dark dispatch with a decision still open

The [workshop provider](../../dsig-v2/crates/dsig-dark-coord/src/dark_dispatch.rs#L446) certifies a legal three-period trajectory and a Bellman lower bound against [public prices, demand and tolerance](../../dsig-v2/crates/dsig-dark-coord/src/dark_dispatch.rs#L150). [Local](../../dsig-v2/lean/Dsig/DarkCoord/DispatchLocal.lean) and [aggregate](../../dsig-v2/lean/Dsig/DarkCoord/DispatchBalance.lean) checks link the provider commitments. The aggregate checks a cost gap via private slack. The tolerance is an economic quantity, not a privacy budget. A feasible dispatch can have a [strictly positive duality gap](../../dsig-v2/lean/Dsig/DarkCoord/DarkMechanismAndOpt.lean#L1549). Keep a cost-improvement test off the owner's recovery path.

There is a difference between finding a plan after seeing demand and making a promise now. Use the existing [plant step](../../dsig-v2/crates/dsig-dark-coord/src/dark_dispatch.rs#L92) on one bus. Both plants start at zero, are always available, minimum 1 when on, ramp up 2. A has capacity 4 and ramp down 1. B has capacity 2 and ramp down 2. Demand starts at 2.

| Possible full demand | Feasible first outputs (A,B) |
|---|---|
| 2,0,0 | (0,2) or (1,1) |
| 2,6,6 | (2,0) |

Both histories have exact plans. There is no first dispatch that works for both. This assumes exact instantaneous balance without storage. A vault can store substitutable assets, so one must model its inventory explicitly.

**A case where deferral recovers the choice.** A commits one X for at least 3 Y available by slot 20. B commits one X for at least 5 Y available by slot 10. Buyer one pays 5 for delivery by 20. Before slot 10 the second order may be either 3 by 20 or 5 by 10. Assign A to the first buyer now and the cheap order fails. Assign B now and the early order fails. Instead, freeze both backing rights, then use (B,A) for the cheap branch and (A,B) for the early branch. Both meet every promise. The capacities must be irrevocable, with a cutoff early enough for finality and execution, an absent-order branch, and a unilateral fallback that can actually resolve the branch. This is a feasibility example. Observing which provider was called can disclose the branch.

**A simpler case where the strategy is cheap.** For a single maturity and fungible unit asks, the number of promised tickets priced at or below p must not exceed the number of funded asks at or below p, at every p. Sorting both lists proves sufficiency. For online exercise take the most expensive compatible ask. If a feasible matching used a cheaper ask for this ticket, swapping them leaves the other ticket feasible. Two private books with six asks at 3 and four at 5, or five at each price, can both serve a fixed menu of five cheap and five expensive tickets. Never update a published quota to reflect the exact private remainder. This protects the buyer-facing menu only.

## Reproduction

Run `python3 docs/notes/private-dispatch.py` from the repository root. The [finite checks](private-dispatch.py) enumerate 4,096 demand and eligibility cases, both plant histories, 4,095 two-price sequences up to length 11 (1,485 feasible in both books), 382,976 schedule points and 6,702,080 cuts. These check the arithmetic and counterexamples. They give no evidence of cryptographic security, realistic market depth or operator uptime.
