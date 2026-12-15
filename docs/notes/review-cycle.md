# What should the next process be able to do?

15 December 2026 · Market workshop

A paid inference step can return the right token and still leave the worker unable to collect, or the client unable to recover its remainder. A verifier can accept and still leave its successor reading a different transcript. Test **what the next participant can do** after each transition. This gives the service, settlement and proof teams a common experimental method while keeping the actual policy in Lair and the respective protocols.

## Three decisions for the next iteration

1. **Keep a durable route back to the receipt.** Before dispatch, persist enough to identify the operation and reconstruct any private material that only the caller holds. After a lost response, look up the effect with its owner. Keep an explicit unresolved state while that lookup is unavailable. On delivery, check the current grant and outstanding obligation. A queued Anchorcall or a delivered message alone cannot authorize a Powercall payout.
2. **Stage the entire local transition.** Preflight every bounded write when the rest of the transition is infallible. Otherwise isolate the candidate state, including the signer and any shared stores, until all fallible work succeeds. For the anonymous deposit this costs an index consistency check, capacity checks and checked liability arithmetic, without copying two growing trees. For an already submitted external effect use reconciliation. Restoring a local clone cannot undo that effect.
3. **Price only work that reaches its consumer.** Record which executable and parameters ran, which participant paid, and what checks remain. Before optimizing, compare admissible shapes, ordered claims, terminal obligations and the next challenge. Measure the distribution of repeated coordinates on real executions. In the [Frobenius pilot](review-algebra.md) 16 shared coordinates of 22 cut a scalar calculation from 2.718 to 0.883 ms. With zero shared coordinates the first run was 2.680 versus 2.620 ms. The economic decision depends on the distribution.

## A proof connected to a running portal

[AtomicPayouts.lean](AtomicPayouts.lean) models available room per recipient. A list of credits succeeds exactly when every recipient has room for its total. Reordering credits and coalescing two credits for one key preserve staging. The final gate leaves the input unchanged on refusal. Aliasing matters when two payout roles name the same recipient.

[check-payouts](../../scripts/check-payouts) runs Lean to generate expectations and compiles the [Rust comparison](payout-oracle.rs) against the portal source and warm dependencies. Set PANZK, FIELD and BINFIELD to matching compiled rlib paths on hbox. On the tested revision, 864 cases agreed including 170 accepts and 694 refusals. This is a theorem about the model plus a bounded implementation comparison. Rerun on changes to the portal. The test does not establish durability or a general Rust refinement theorem.

## Reusable probes

| Question | Evidence and next use |
| --- | --- |
| [Who remembers an interrupted effect?](review-node.md) | Across 33 modeled cuts, restarting from caller state alone repeated 20 attempts. Retrievable receipts reduced that to zero in the model. Interrupt actual processes at these boundaries. |
| [Does a staged write leak?](review-value.md) | Seven refusal points in an extracted router with substitute stores. A clone sharing balances failed five. Exercise real venues with the same schedule. |
| [What happens after a slow reply?](review-human.md) | Sixteen offline handler checks pass. Test a successful claim followed by a lost response and a full reload against the daemon. |
| [What survives a host checkpoint?](review-host.md) | Forty generated test specifications. Feed them to registered host fixtures. Generation alone establishes no runtime result. |
| [Will the consumer admit the output?](review-lean.md) | Two index theorems checked. Six excluded inputs still produced packed rows on the reviewed producer. The strict probe exposes this gap before expensive proving. |
| [Can verification continue?](review-wire.md) | Fifteen packed Keccak shapes agreed on ordered claims, obligation counts and next challenge. Add terminal openings. |
| [Can we share arithmetic?](review-algebra.md) | 224 deterministic comparisons of the scalar calculation passed. Measure the complete caller before switching. |
| [What did the measurement establish?](review-evm.md) | Synthetic receipt mismatches are refused under normal and optimized Python. Saved cases carry a declared revision and replay. Capture executable identity separately. |
| [Does the public number agree?](review-claims.md) | Twenty arithmetic and accounting checks plus 4,096 softmax knots. Corrected the 12-gas deployment discrepancy. |
| [Did the executable include the change?](review-edges.md) | Both funded drivers check Cargo's local dependency list when available. All four packing schedules preserve tagged lanes at widths 1 through 65. Track backend selection separately. |

## How to read the queue

The first 164 read-only reports covered 1,073 files as they stood at 16:04 EST, including working edits. Ten deputies classified all 344 retained leads. After repairs, 66 were proposed fixes, 73 tests, 21 proofs, 59 measurements, 61 design questions, two uncertain, 26 resolved and 36 dismissed. Multiple leads can concern the same behavior. At 16:45, 981 files still matched. Another 28 readers took the full source of the other 92 plus 74 new files. Their 66 retained hypotheses are a separate queue. The proof lane reports a repair for F003-1 on board #620, including a signer refusal followed by an identical retry.

Local output under `output/kimi-review-1215/` includes the original notebook, `cycle/index.html` with a decision filter, and `fresh/index.html` with the later reports. The reports are local artifacts. Use [review-cycle](../../scripts/review-cycle) to split a new notebook once, then reconcile assignments without modifying the original reports.

```sh
scripts/review-cycle --test
scripts/review-cycle path/to/review.json --split
# Each NAME.results.json contains an array with id, decision, why and next per lead.
scripts/review-cycle path/to/review.json
```

Reconciliation checks IDs, assignment contents and decision completeness, then records the current source digests alongside the reviewed digests. A changed digest calls for rereading the caller. An unchanged digest says nothing about a newly added consumer.

## First interruption experiment

The [market log](market-log-dec15.md) records the implemented recovery path, checks and remaining controller work.

The [service network example](../../dreggference/crates/dreggference-sdk/examples/service_network.rs#L311) retains the packet in memory across worker replacement. The [auditor](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/audit.rs#L338) can reconstruct its digest from verified history once the next lease appears. The [client](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/client_resume.rs#L550) must bridge an earlier gap, before any successor tick exists. The five-process single-writer restart on board #621 exercises a different boundary.

Cut the paid handoff after the donor retires and before the successor persists its packet. Restart both processes with just their durable inputs. Require the same authenticated result, a single worker collection, the exact unused balance and no second debit. Repeat after grant expiry, keeping settlement of earned work distinct from permission to request another token. The receipt lookup should also explain a pending browser claim after reload. If a surviving digest cannot reconstruct the transfer packet, preserve the packet before retiring the donor.
