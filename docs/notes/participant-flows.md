# What can I do after the other participant leaves?

Use [Lair, Anchorcall and Powercall](portal-recursion.md) for policy, execution and consumption. A common wallet activity view should distinguish an observation, independently checked evidence and an effect applied by its host. An HTTP timeout is an unknown outcome. A successful proof check doesn't establish that the asset moved.

## The first interchain demo

1. The sender sees both assets, the destination note, the origin refund account, both clocks, who may fill, what is public and when recovery becomes possible. Persist a local recovery record before submission. Give it a stable operation ID that can be reopened after browser restart.
2. Show the origin reservation separately from destination delivery. Lair watches for progress. A watch observation can schedule proof retrieval. It cannot authorize a payout.
3. Offer a solver the exact terms, deadline and payout account. The [wire model](../../dreggference/crates/dreggference-wire/src/interchain.rs) supports a preselected solver and a separate open mode. Open mode commits the mode and pool scopes before funding. A new destination outbox leaf binds the existing claim and all 32 bytes of the solver account. Still needed are atomic destination emission for the winning fill, independently authenticated finality and real origin credit. Do not reinterpret legacy leaves.
4. Show destination fill, evidence available, origin paid and recipient spendable as distinct milestones. Recover the destination note from a second browser and spend it with the sender offline. Record which public events link the two legs. This requires the complete [EVM verifier](joined-row.md).
5. Repeat without a solver. Display request and completion as separate actions. In the reference schedule, a destination fill through 100 may preempt a refund requested at 111 through 121 inclusive. Without a fill the refund can finalize at 122. Show the actual request time, never reset that clock on refresh. Price the relay and finality delay assumptions explicitly. A grace period cannot prove non-delivery.

## Other flows worth shipping

| User need | Working piece | Acceptance test still due |
| --- | --- | --- |
| I closed my laptop after submitting | Wallet preserves a relay receipt across refresh errors and separates proof status from submission | Reopen by operation ID, reconcile host signature, spent inputs and owned outputs without issuing a second spend. Resume interrupted Solana proof uploads from the confirmed offset. |
| My balance covers this but no two notes do | Browser selects inputs by tree | Offer a consolidation plan showing fees and trees. Rescan after each applied step. |
| I want to leave an order overnight | Wallet distinguishes queued, netted and atomic responses | Create and fund the order, show outstanding quantity, cancel or expire it, discover both assets after a partial fill. Never silently turn an immediate swap into a resting order. |
| The auction operators disconnected | [Local auction regression](../../dreggference/crates/dreggference-sdk/tests/funded_pool5.rs) recovers 10 goods and 140 quote through encrypted discovery and proves a withdrawal of the goods | Bind real reserves to admission. Compute recipient notes inside private clearing. Authenticate their insertion and exercise exclusive timeout recovery with all custodians offline. The regression still uses clear settlement amounts. |
| I want inference with a hard spending limit | Devnet toy stream registers a chosen deposited leaf, reports cumulative ticks and stops on missing confirmation | Reserve real funds, identify the worker and model, distinguish provisional output from client verification and public settlement, resume a lost reply by tab and tick, collect the last voucher and return unused funds. Registration alone locks nothing. |
| I want to forget old data | Owned paths, delta history and projected refunds | Crash after each transition and recover solely from the retained data and promised public horizon. Test a missed delta window. Keep historical evidence for optional future disclosures only under an explicit policy. |

## Reuse experiments

* Compare [ZODA Y](../../dsig-v2/crates/dsig-binfield/src/zoda.rs) with the [row encoder](../../dsig-v2/crates/dsig-binfield/src/row_tree.rs) on the same public or encrypted matrix. Match the message transform, five skipped row steps, point order, padding and tree domains. Require identical sampled columns and dropout recovery. Count bytes exposed across **all** consumers. Reconstructing a private witness would defeat its hiding budget. A delivery acknowledgement alone also says nothing about computation correctness.
* Measure recursion after closing child obligations. Allow deferred openings only if the root verifier can discharge them against the original commitments and a prover still holds the needed data. Compare static routing and shared dynamic link reductions on that same workload. Require an independent process with the book registry, public effect and receipt to verify after every child exits.
* For late lattice carries, test consistency of the two separately timed commitments with the folded witness. Linear addition alone only binds the sum. Account for every cross term and norm message in the joint view before quoting a hiding proof size.
