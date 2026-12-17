# Dark coordination after the preprint

Working forelog, 16 December 2026. [Paper v0.2](https://doi.org/10.5281/zenodo.25311238) · [Research record](../papers/unresolved/trajectory.md) · [Original service question](private-market-functionality.md#fix-the-trade-now-and-discharge-it-later)

**Research question.** Which decisions can a private computation leave open while giving independent people an immediately usable right? A decisive demonstration should exhibit both what another person can do after the issuer disappears and what still requires the participation of someone who retained discretion.

## First construction

[Noon delivery now runs on local Anvil](noon-delivery.md). The worker made an onward payment. The same five proofs worked across seven histories. Simply assigning an earlier claim shifted collection work to the first redeemer. The buyer can require the issuer to keep direct backing instead. The open question is whether private coordination across independent issuers can improve on a bilateral assignment at the same holder budgets and disclosure rights.

[When does a payment need a meeting?](noon-together.md) Live and advance consent each removed one spend while exposing the downstream invoice to Alice. Can the worker direct that unit privately while keeping the one-spend benefit? Charge for communication, failures and the information the payer obtains even if nothing settles.

Start with a single asset X, a common public maturity T, one ledger and identical recourse. Test treating a funded unit due at T as a separate asset series. The issuing vault locks X. The series circulates through ordinary note transfers. At or after T, extinguish the claim and release X exactly once. A holder must be able to split and transfer a claim before T. Locking an ordinary X note until T without providing that transfer operation fails the point of the experiment.

**Evidence boundary.** Both noon experiments use encrypted delivery memos and [experimental S03 Plonky3 blinding](../../dreggference/scripts/p3_native.rs#L2). Proof hiding is unproven. The browser measurements demonstrate local settlement behavior. The Lean results concern the supplied resource thresholds and authenticated reply model. Run `(cd docs && LEAN_NUM_THREADS=2 lake build Noon)` for those theorems or `(cd docs && LEAN_NUM_THREADS=2 lake build)` for the full [workshop proof project](../lakefile.toml).

The hypothesis is that maturity and cover can be enforced at issuance and redemption while the existing transfer relation only needs to preserve the asset identity and amount. A new series would need an actual enforceable mint and redemption rule. Merely writing a series identifier into a commitment creates no such authority. Measure series identity, reserve changes, public exits and cohort size separately.

Grounding in the workshop:

* [Pool5 standard notes](../../dreggference/crates/dreggference-wire/src/pool5.rs) carry the asset ID. [JoinSplit](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit.rs) enforces asset continuity and rejects nonstandard input notes on the ordinary path. The [statement builder](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit.rs#L874-L878) sets pub_asset to zero on a pure internal transfer with no relayer fee. A nonzero fee or withdrawal exposes the transaction asset in that field. Test the same payment with and without a fee. Separately track the pool scope, mint accounts, memo discovery and redemption. If the maturity is inferable from those, compare a common pool with an in-circuit private maturity predicate.
* [Private exchange](fi-private-exchange.md) exercises atomic exchange after terms have been agreed. [Retained proceeds](pool5-preproduction.md#retain-restart-redeem) reach separate signed redemption after a lost reply. Neither supplies unrestricted onward transfer of a future claim.
* [The Lair obligation book](../../panzk/crates/panzk-zkvm/src/lair/obligations.rs) orders signed admissions and finishes. A consumer must separately establish what assets and actions those decisions authorize. [The native handoff](consensus-native.md) demonstrates this distinction on a reservation.
* [The underwriting lemma](../../dreggference/lean/Dreggference/RowService/Underwriting.lean) handles a fixed sequence of cash flows. A branching guarantee also needs an executable strategy on each information set and sufficient resources under the promised failures.

### One acceptance history

1. The issuer locks 10 X. Alice gives 40 Y for an independently collectible claim on 10 X at T. Require paired acceptance of both legs. Withhold each leg separately as a control. Quote discovery and the hiding of terms from counterparties are separate questions.
2. Before any later supplier arrives, Alice irrevocably transfers 3 units to a worker and retains 7. Let the worker transfer 1 to a stranger. Hold the same aggregate liability of 10 with independently usable receipts for 7, 2 and 1. Remove Alice from the service path.
3. Replay from the same pre-split history in separate controlled runs. In one run no supplier ever arrives. In another, an independent supplier may commit 6 X on stated terms. Withhold that contribution in a third run. The original claims must remain good. A transaction newly requiring the supplier's consent must remain unavailable without it.
4. Substitute the backing before and after the split. Keep outstanding holder records unchanged. Check both old and new recovery paths if an upgrade takes place. Do not grant a new holder the right to inspect historical counterparties.
5. After durable acceptance but before acknowledgement, stop the operator. Recover from a separately pinned current ledger and the holders' authorized data. Exercise in every order, include repeated delivery, pre-maturity attempts, a spent parent and a stale checkpoint. A pre-acceptance interruption must leave an explicit cancellation or completion path. Record the exact remaining online dependencies.
6. Compare the observations of buyer, worker, supplier, other traders, operator and permitted coalitions. A new quote offered only when 6 X has arrived reveals that arrival. Test refusals, timing, fees and changed capacity, as well as payouts. Compare eager and delayed disclosure under the same authority and recovery terms.

### Controls that decide whether to keep going

* Compare immediate X, a nontransferable escrow, a transferable fully collateralized series and a series with substitutable backing. Immediate X grants earlier use. Fixed escrow lacks the worker's onward payment. Report those differences before comparing costs.
* Count total encumbrance across all parties and all assets over time. Moving 6 X from a new supplier into the vault and releasing 6 X to the issuer changes who supplies the backing. Total X locked for the 10-unit claim is still 10. Charge the supplier's consideration, proof costs, fees, reserve for exits and any hidden coordination service. A cheaper cash position for one actor is insufficient evidence of a system-wide saving.
* Isolate a real saving. If the worker independently owes 3 X at T and may pay in the same series, a forwarded 3-unit entitlement can substitute for an additional 3-unit lock. Check the same history against direct early payment and ordinary bilateral assignment. If both match the cost and guarantees, look for a benefit in privacy or admissible future orders before adding machinery.
* A custody rotation that requires every absent user to produce a fresh private opening has changed the service. A single process retaining every secret may serve as a reference only.

## Parallel construction questions

| Question | First comparison | What would change the direction |
|---|---|---|
| Can a solver improve coverage without reopening every holder? | Fixed backing versus a causal substitution certificate preserving all live deadlines. Compare a hindsight optimum with a strategy restricted to available observations. | A certificate that needs the assignment it claims to leave unresolved, or frees collateral by relying on an uncommitted future deposit. |
| Can the market avoid work proportional to all resting positions? | Run the same churn, reversible orders and irrevocable exits on [eager, indexed and deferred algorithms](market-arithmetic.md). Separate private admission, allocation, decision proofs and recovery. | If the access pattern, tie policy or required exit work restores a full scan, report exactly which operation caused it. |
| When is a private query itself an exercise? | Permit recovery of the same response while an alternate book lacks a required independent contribution. Use [two histories at price four](epoch-mpc/fork.py) and [the quorum argument](EpochInclusion.lean). | A valid retry yields a different economic answer, or recovery silently depends on the missing signer. |
| Can we act on an unresolved joint law? | Transfer the guaranteed floor of a [ticket portfolio](epoch-mpc/tree_law.md) and preserve the exact residual law through a split and two withdrawals. | If collecting the floor and withdrawing residual tickets create overlapping rights, the floor is only an arithmetic bound. |
| Which distinctions should the compiler retain? | Compare the [common-plan theorem](common-plan.md) with a shared private bit. For the same obligation measure the cost of public, privately delegated and still-discretionary choices. | If actual participation reveals a secret under an ideal service, changing the proof backend cannot remove that observation. |

Keep the [DCR/LPN dictionary](syndropil/hexagon.md) as an arithmetic lead. Our permit calculation is a finite identity. To justify a protocol, include generation and validation of the correlations, conversion from existing committed inputs, publication, recovery and the cost of a fresh decision. Stop if a direct implementation gives the same guarantees at lower total cost.

## The larger wager

A computation can improve the future options available to independent holders by changing the realization of their existing obligations. The three checks are whether the improvement is constructive from each holder's view, whether it preserves the joint possibilities and disclosure rights, and whether the gain survives contact with the costs of keeping that promise alive. The proposed series is a test instrument. It is one possible outcome of compiling a promise, not an assumption about what all markets must look like.

## After the meeting

[Standing instructions, priced advances and private routing](../Coordination/README.md) connects the signed 64-slot native market to the new Lake proofs and the four noon wallet assignments. Run `scripts/check-market-sessions` and optionally `scripts/check-noon-delivery --denominations`. The ledger uses synthetic funded accounts, a local writer, trusted time and retained wallet material. The S03 wallet is separate and proof hiding remains unproven. The reserve calculation priced an advance without issuing it. The two metered collaborative runs each moved about 1.36 GB of socket payload for a roughly 337 KB receipt.
