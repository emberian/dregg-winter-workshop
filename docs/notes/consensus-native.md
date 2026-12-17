# What the handoff actually proves

16 December 2026. This audit follows one buyer from selection to
collection of the signed capacity receipts. The [shared broker](../../dreggference/crates/dreggference-sdk/examples/shared_service.rs)
is a pre-funding example with simulated chain state, prices and time.
The signatures, queue files, Lair events and publication checks are real.
It pays **zero**. The encrypted R1 purchase and the Agave withdrawal are
different experiments.

## The native path

| Decision | Existing owner | What must survive |
|---|---|---|
| Which request and operators are acceptable? | [FullPassTender](../../dreggference/crates/dreggference-node/src/worker_discovery/full_pass.rs) binds the pinned routes and identities into the request. | Original request, owner policy, ordered bidder identities and independently refreshed directory and chain observations. |
| What can the buyer afford? | [Budget](../../dreggference/crates/dreggference-sdk/src/provider_market/pricing.rs) checks signed offers and estimates overhead. The broker compares complete assignments. | Buyer limits and price assumptions, including fixed expenses and delivery. |
| Which offer won? | [Market](../../dreggference/crates/dreggference-sdk/src/provider_market.rs) selects leases and consumes the request ID. The broker restores awarded IDs from its separately pinned log. | Award history, winning plan and original signed asks. |
| What may the delegate finish? | [ReservationTask](../../dreggference/crates/dreggference-node/src/worker_discovery/full_pass/decision.rs) binds the exact approval to [Book](../../panzk/crates/panzk-zkvm/src/lair/obligations.rs). | Signed parent prefix and pin, selected delegate, tender, policy and ordered SDK reservation wires. |
| Who has capacity? | Each [Queue](../../dreggference/crates/dreggference-node/src/worker_discovery/full_pass/queue.rs) verifies its own proposal, persists a hold and signs its acceptance. | The one authoritative queue, queue pin, eligible signing identity and a still-open activation interval. |
| What did the buyer receive? | The delegate verifies every signed hold before publishing the result. A returning reader independently checks the live evidence and the current parent. | All receipts, original selection and a shared publication directory. A parent digest alone cannot activate service. |

The market and the parent have different keys for good reason. The
broker excludes another award for the same tender ID. The parent
authorizes one exact collection task. Changing a cap, leaf or signed
ask changes the task even when the amount happens to be the same.
Admitting another task cannot enforce tender uniqueness across independent
markets. Keep the broker log and one authority per queue. The owner must
supply the actual award and privately computed output commitments.

The existing [Lean allocation model](MarketAllocation.lean) explains
the buyer arithmetic. [Activity](../../activities/Core.lean) models
interrupted execution and [the Bushel elaborator](../../panzk/lean/PanZk/Bushel/ProtocolClassElab.lean)
produces SemVM methods. The new adapter calls the Rust Lair obligation
book directly. There is no claim of a compiled Bushel method or of a
Lean refinement proof for these Rust calls.

## Audit of earlier results

| Work | What remains valid | What Python decided or persisted |
|---|---|---|
| [Private relay](../../consensus/src/lib.rs) and [Ethereum replay](../../consensus/research/eth/replay.py) | The Rust relay authenticates its own committee updates and the Rust query code checks historical requests from an accepted execution tip. | The separate Ethereum experiment checks sync-committee updates and a receipt in Python. Neither the relay nor its historical query proves Ethereum consensus. |
| [Agave departure](recovery-compiler.md) | Local signed transfers, on-chain stage transitions, actual wallet reopening and executable Lean price and schedule bounds. | The controller chose the live inputs, held capacity in SQLite, constructed and signed transfers, saved the pending wires and reconciled RPC replies. This is a mixed research harness. |
| [Policy history](consensus-wave.md#A-policy-window-can-disappear-between-reads) | Program execution in LiteSVM, a Lean cutoff theorem and Rust journal readback against the supplied clocks. | The reader enrolled local pins, checked the ordered history and supplied the clock. The live worker has a separate current-config RPC implementation. |
| [Frozen banks](frozen-bank.md) and [epoch succession](../../consensus/research/epoch/authority/README.md) | Captured bank hashes, native Votor checks, Lean block replay and the sole-voter versus three-voter distinction. | Python joins the local snapshot to replay outputs, checks the target sequence and combines footer, bank, account and deployment evidence into the requested result. No single native client yet owns that complete verdict. |
| [Run10 routes](../../consensus/recovery/route_compare.py) and [receipt retention](receipt-retention.md) | The measured fixture costs and the Lean minimum over supplied candidates. | Python builds candidates, establishes coverage through consumers, and in the retention exercise interprets operations and publishes SQLite state. The proof is conditional on those inputs and effects. |
| [Worker journal](meter-defense.md) and [personal finish](finish-repair.md) | Rust owns frame compaction, the original finish gate and live grant check. | The older measurement, cut and validator scripts drive fixtures. The ordinary worker compactor and SDK finish gate do not import those scripts. |

The discarded negotiation prototype defined new JSON offers, temporary
Ed25519 issuers and a separate SQLite decision store. Its planner
preselected the installed compute route. Neither that selection nor a
model proposal was signed into the actual R1 reservation. The meaningful
regressions are a lost hold reply, refusal of a substituted sibling,
expiry after successful collection and a controller that must recover a
partially published decision. Those belong with the native consumers.

The earlier Python research remains available for reproducing captures,
costs and counterexamples. Do not call it a native runtime. A replacement
for the paired Agave experiment needs the existing
[SponsorBook](../../dreggference/crates/dreggference-node/src/chain/payword/risk.rs)
and [row-service liquidity model](../../dreggference/crates/dreggference-sdk/src/pool_tab/row/market.rs)
to account for both funded stages. SponsorBook already persists pending
packets and reserves fees. The experimental purse also transfers principal
to two other actors. Those are distinct debits. Replaying a signed fee
ticket alone would not reproduce that result.

## Check

Run [scripts/check-native-handoff](../../scripts/check-native-handoff)
on a private Linux checkout with Lean 4.37.0-rc2, Rust, offline dependencies
and jq. The shell checks MarketAllocation, builds and locates the executables. The broker and
node test executable run with an empty inherited environment and a
nonexistent executable search path, with explicit thread limits. Set
DREGG_BONSAI_2B_GGUF for the separate registered-model restart check.

The hbox run passed 36 native checks, then the registered worker restart
test separately. The unrelated two-proof D12 test stayed excluded. The
broker recovered both admitted decisions, held 12 quote units and
forecast 19 including expenses. The model test loads the registered
2B model and restores the pinned queue at tick zero without rebooking.
It does not run an inference. The run used the private warm worker tree
with the changed sources synchronized. Its log is
`/home/hbox/lanes/dww-meter.lgd5yVbd/handoff-checked.log` on hbox.

The two-lease regression uses three offers. The cheapest complete
award reserves six units. After the owner key is dropped, each queue
loses its first reply and reopens against its own pin. A failed parent
signature after selection leaves a stale parent head. Catch-up finishes
the original decision. A second signature is unnecessary to read the
completed parent. Reversed, missing and expired holds, a changed payee,
a changed buyer cap and a delegate's unsupported terminal must fail.
The parent and queue transitions are separate local operations.
The test retains the original proposal inputs. It makes no guarantee of
external funding, delivery, global order, rollback protection or survival
of an operator that loses its signing key.

Both independent reviewers asked whether a receipt issued at slot 502
could verify at slot 504. The [SDK reservation digest](../../dreggference/crates/dreggference-sdk/src/provider_market.rs#L296)
binds the exclusive activation deadline. The caller's current slot is
used to decide eligibility. We compare both the original receipt and
the one returned at slot 503 against the same fresh observation at 504.
They verify the same statement. At slot 510 the current check refuses it.
