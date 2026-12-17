# Market log · 15 December 2026

[Forelog](#forelog) · [Horizonlog](#horizonlog) · [Aftlog](#aftlog) · [Backlog](#backlog) · [Open checks](market-backlog-dec15.md)

[Second cycle and outside review](market-cycle-dec15.md) · [What the buyer can recover](paid-inference-cli.md#recovery-and-privacy)

## Forelog

[Dark coordination after the preprint](dark-coordination-forelog.md) follows the policy and dispatch research. The tests below concern the paid-service implementation.

**[The two-provider restart is working locally](market-disruption.md).** The child takes over after transfer, refuses a delayed competing payment and earns the successor's first tick. A second controller reopens the updated history and completes the purchase. The native CLI still uses a dedicated lease. A shared private publication directory and the trusted parent remain necessary for the multi-provider exercise.

**The new question is who can move a handoff forward when one controller has stale files.** A shared [portal decision](../../panzk/crates/panzk-zkvm/src/anchor_powercall/publication.rs) now selects one successor before donor retirement. The market receiver names a predecessor by its scope and donor lease. The winning grant commits to the paid boundary and recipient. A retry with an older donor copy competes for the same record. A retired donor needs positive readback of the original decision. The service example checks the retained assignment before requesting work and again before payment.

The [second cycle](market-cycle-dec15.md) now gives an in-flight callback and a transfer one common decision slot. Callback admission pins the controller configuration. A verified continuation and a transfer cannot both consume the same boundary in the shared directory. The delayed donor was refused in the local example after the transfer won. An outstanding decision still needs recovery if publication succeeds before the local resolution can be saved.

The buyer can now persist a private transfer before closing a paid worker lease. The [controller](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/policy.rs) rechecks the last settled call, active delegation and successor expiry on retry. The [recovery path](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/client_resume/transfer.rs) checks both buyer journals and completes only missing writes. An already linked successor keeps its paid progress. The donor can redeliver its last voucher.

The next operational question is whether the parent that retains funding and the trusted pins can disappear as well. Give the successor only its own custody, an independently obtained lease observation, the private transfer and authenticated current decisions. Test an outage of the original mirror, a missed grant publication and a late payment on the same history.

Keep the private transfer until recovery finishes. Its accepted tokens reveal part of the prompt history. Journal authentication detects a changed record. It cannot recover a lost file or distinguish a complete rollback to older internally consistent files. Retain an independent current head and the original controller receipt.

## Horizonlog

Three investments look worthwhile across the workshop.

1. **Recover the operation from the participant who applied it.** A payment outbox, a court receipt upload and an anonymous deposit each need an operation reference before dispatch and a way to observe the outcome independently. The [worker guide](http-worker-recovery.md) describes the current recovery inputs. Use the same interruption schedule in all three. Keep disputed, confirmed and unknown results distinct.
2. **Make the next verifier the test oracle.** Compare canonical bytes, claims, the next challenge and unspent obligations. The [SemVM probe](../../panzk/crates/panzk-zkvm/examples/profile_sem_deferred.rs) exposed a real difference between eager and deferred opening encodings. Both now pass for Merged and CanopyPaths. Before adopting a cheaper representation, require that the next participant can still finish the original job independently.
3. **Price reuse at the point of use.** The optional BF16 prover holds prepared trees and Freivalds rows. In five local runs, median extraction for 32 three-column queries fell from 358 ms to 0.298 ms. The outputs matched byte for byte. The only current Rust callers found for this opener were tests. Measure demand, retained memory, preparation and whole-token costs on a paying workload before enabling retention broadly. Keep single-use work cheap.

### Where the other workshops meet this one

The [proof journal](proof-log.md) can record two independently valid successors of one payment state. The market needs to choose which one consumed a particular allowance. Use two valid transfers from the same paid prefix to different successors. Allow either to win the first durable link, then require recovery in either order to preserve that choice. The [competing-proposals test](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/successor_tests.rs) covers competing preparations. Replicas now share a filesystem decision. Replicas with disjoint authority stores can still disagree.

The [settlement experiment](solana/FORELOG.md) adds a second requirement. Even a correctly ordered debit is incomplete for the recipient until they can spend its output. Give a replacement watcher the public settlement evidence and the worker a separate private opening. Stop the buyer, retire the original mirror and require the worker to find and spend exactly its earned output. Price the independent exit together with the original proof.

## Aftlog

### Reproduction

The [funded exercise](funded-inference.md#what-is-auctioned) uses local worker processes, a synthetic model and actual cryptographic checks. With a matching test-profile build, run both controls from the workshop root.

```sh
DSIG_THREADS=2 cargo build --profile test --locked --offline -j2 -p dreggference-sdk --example service_network
for tier in Everyday80 Standard128
do
  env -u DREGG_BONSAI_2B_GGUF DSIG_THREADS=2 RAYON_NUM_THREADS=2 DREGG_AUCTION_TIER="$tier" target/debug/examples/service_network --synthetic || exit 1
done
```

The tier selects the auction control. The program checks the handoff itself, then a separate process replays the work against independently supplied job and payout expectations.

### Recovered purchases

Both local auction profiles recovered 140 quote units, reserved 10 for each worker and returned 120 as immediate change. Each worker earned 4 for two verified tokens. The buyer reopened with 132 including both six-unit refunds. The controls recovered 136 with one idle lease and 140 with both idle. An unreadable memo did not prevent the buyer recovering the second refund from its ledger leaf.

| Auction profile | Funding proof | Claim A | Claim B | Independently replayed responses |
| --- | ---: | ---: | ---: | ---: |
| Everyday80 | 268,792 B | 264,706 B | 263,442 B | 4,098,032 B |
| Standard128 | 574,792 B | 577,250 B | 579,578 B | 4,097,750 B |

Each fresh auditor checked four tokens and eight paid units against 1,148 bytes of controller-supplied pins. Separate sampled generations produced different tokens. The 244-byte private record recovered the same paid prefix across preparation, a real failure to replace the successor journal, and retry after linking. Both runs preserved the donor voucher and started successor billing at zero.

The integrated build exposed a stale assumption that the auction returned just one delivery. The example now selects the buyer from the seller and buyer pair before scanning. The recorded executions used direct Rust linkage of that corrected example against the Cargo-built test-profile libraries while another lane held the build lock. The exact Cargo command above still needs a repeat on an idle target.

### Spot-checking the next action

The original worker check found a note on the correct ledger and an unused nullifier. The [follow-up](../../dreggference/crates/dreggference-sdk/examples/service_network/escrow.rs) now keeps the actual auction delivery for the seller and records the public append positions of the worker claims. After both claims it reopens each worker wallet, rescans the receipt against the current root, proves a depth-12 withdrawal, checks the verified statement against the expected payout and applies it locally. Worker B must obtain a path after A's exit changed the root. Replaying either withdrawal must fail without changing the root or vault. The buyer and seller balances must survive.

The two fresh local runs passed with vault balances 250 → 246 → 242, buyer 132 and seller 110. The two exit proofs measured 269,512 and 258,816 bytes under Everyday80, and 565,104 and 575,184 bytes under Standard128. Each exit proof alone is roughly the size of its corresponding payment proof. Report collection and public withdrawal separately when pricing the service.

These wallets use fixture keys held by the same conductor. A separate process checks inference against supplied expectations. It does not observe settlement independently. To test independent custody, let each worker retain its own key and authenticated lease record, then reconstruct its payout after the buyer and original mirror disappear.

### A transfer without a successor payment

The [service example](../../dreggference/crates/dreggference-sdk/examples/service_network.rs) records the funded pair before buying and uses the same publication directory for the winning grant. Each publication, including the per-step decisions added in the second cycle, costs 136 bytes on disk before filesystem overhead. The buyer's private 244-byte recovery record is separate. The [auditor](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/audit.rs) opens the retained decisions through a fresh portal, checks the proposed funding terms and verifies the stream. When B is idle it reconstructs the grant directly from A's paid prefix. Omitting B's explicit zero payout or shifting one unit between wallets fails reconciliation.

| History from the same funding state | Ticks A, B | Earned | Refunded from the 20 reserved | Buyer including 120 change |
| --- | --- | ---: | ---: | ---: |
| A finishes and B times out before work | 2, 0 | 4 | 16 | 136 |
| B continues after the interrupted transfer | 2, 2 | 8 | 12 | 132 |

Both histories ran on separate copies of the pool, reusing A's claim. Only the continued branch became the example's final ledger. Its two exit proofs reduced the vault from 250 to 242. The second wallet reopened against the changed root. The published receipt orders competing choices in one trusted directory. It does not give distributed finality, independent operator custody or independent observation of the payout ledger. The test still supplies the expected payout totals and callback pins to the auditor.

On hbox both profiles passed, including both audit subprocesses per profile. Everyday80 took 35.61 s and Standard128 48.14 s for this synthetic run on separate two-CPU sets. The binaries used direct Rust 1.99.1 compilation of the portal, SDK, node and example against warm dependencies, with optimization levels 0 for the first two and 1 for the others. These are functional checks, not production latency estimates. The 21 selected node tests include publication restart, competing proposals, interrupted writes, missing decisions, payout substitution, cold collection, repeated submissions and replay parity.

### Rebuilding the paid prefix

A restart used to call the trunk for every accepted draw. [Windowed replay](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/replay.rs) keeps long prompts intact, combines up to eight causal input rows and leaves the last draw pending. The chain still advances once per accepted token. An independent per-step reference checks bitwise state equality, pending input and chain identity. At a seven-token prompt, recovering after two and three accepted tokens now takes three calls per participant in total, previously five.

| Prompt / accepted tokens | Projection calls | Uncached ms | With prepared weights ms |
| --- | ---: | ---: | ---: |
| 7 / 2 | 32 → 16 | 14.49 → 13.01 | 11.29 → 11.52 |
| 7 / 3 | 48 → 32 | 17.02 → 15.80 | 12.73 → 12.76 |
| 1 / 16 | 256 → 32 | 46.59 → 26.55 | 24.10 → 23.64 |
| 17 / 16 | 256 → 48 | 71.79 → 52.93 | 49.11 → 48.83 |

Medians of 11 fresh hbox test processes on cores 6 and 7. Each measured the reference first and the windowed implementation second, with setup outside the timer. Run the node library test `authenticated_prefix_rebuild_cost_and_parity` with `--nocapture`. The model is synthetic. Cache hits left little time to save. A registered-model comparison including scratch memory is still needed.

### Which costs should we share?

* [Exit proofs](market-exit-cost.md) halved bytes for two compatible earnings in one wallet. A worker with repeated payouts can consider pairing them and should retain an immediate exit option.
* [CoZoda](market-cosnark.md) benefited from reusing committed trees from the first opening. The measurements include setup, sibling extraction and authenticated partials.
* [Prefix BinPCS](market-sparse.md) favored late weights on sparse, low-claim jobs. At eight hiding claims the general-position check dominated. Paid inference uses Akita, so this does not measure token latency.

### Review results

The [first review](review-cycle.md) led to 282 open items. A later full-file reading contributed 66 more. Thirty-four assignments covered all 348, with coordination for shared sources and separate integration checks. Multiple IDs can refer to the same repair.

The [backlog](market-backlog-dec15.md) originally included one implementation repair, 25 tests, 11 proofs, 32 measurements, 29 design choices and one uncertain interpretation. Of the other leads, reviewers marked 241 resolved and dismissed eight. Resolved includes new implementations, checks and corrected claims. The totals do not imply 241 independent defects or a complete integration run.

Of the first round's 66 proposed fixes, 65 were marked resolved. R041-2 became a design problem. A theorem export carries a proposition hash. The DAG payment consumer expects an epoch, cumulative value, state tag and history accumulator. Passing a missing environment alone cannot supply the economic transition. The proof lane subsequently [separated the consumers](theorem-parents.md) in commit 63ffc422.

The local notebook at `output/kimi-review-1215/blitz/index.html` includes the original questions and decisions. With the local assignments present, `scripts/review-cycle --followup output/kimi-review-1215/fresh/review.json` verifies the two source sets and regenerates the queue data. It checks assignment identity, coverage and nonempty explanations. It cannot judge the evidence.

| Participant | Observed result | Evidence boundary |
| --- | --- | --- |
| Buyer and workers | The [successor test](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/successor_tests.rs) recovered interrupted writes, refused competing transfers and audited the paid sequence. A restart at payment six preserved the prior debit. | 61 selected node tests passed in a direct Rust build on persvati. Warm dependencies and synthetic model fixtures. |
| Client and court | The first integrated test rejected an honest response. The raw column tree and signed Dispute58 tree differed. The corrected path passed both the clock regression and TCP receipt test. The onion payment evidence reached a standalone court. | Five CLI tests and one standalone onion test passed. The deployed bonded court remains a separate target. |
| Operator and wallet | Seven daemon tests passed, including interrupted WIBE deposit, overlapping discovery, and final confirmation handling. Twelve SDK library tests, seven named invoice, discovery, watcher and delivery cases and three fiat/onion cases passed. | Local state and scripted confirmations. Direct Rust builds used current participant sources with warm dependencies. Other participants' code continues to change. |
| Browser | TypeScript passed. Offline tests exercised lock during pending writes, stale slots, lost replies, new browser processes and memo eviction. | The uncertain swap marker lasts within a tab across reload. No public submissions. |
| Host | 47 selected tests passed, including restart, staged payouts, occupancy and deferred encodings. Fuel spent 9 now fails a declared ceiling of 8. One sample measured 103,232 payload bytes plus 584 framing bytes. | Direct Rust checks with warm dependencies. Nine unrelated tests needed unavailable tamper helpers and were omitted from that isolated build. |
| Proof producers | Twenty-two slab cases, 30 lattice and binary-field cases and 40 field and wire cases passed on hbox. Six out-of-range expression rows previously emitted by Lean are now refused. | Scoped host comparisons and Lean controls. No claim of global refinement or deployed SBF parity. |

The [norm experiment](../foundations/norm-batch.md) also changed the decision. For an admissible all-4 witness and ideal independent ternary entries, the [integer checker](../../scripts/check-norm-batch.py) bounds honest rejection above 2⁻¹⁰⁷ at the original threshold and above 2⁻⁸⁴ at the tighter one. A uniform 128-bit completeness claim would be false under those assumptions. This is a statement about the rejection of honest witnesses, separate from soundness.

## Backlog

| Priority | Next experiment | Passing result |
| --- | --- | --- |
| 1 | Extend the offline WIBE restart regressions to process interruption at each publication and directory sync boundary. | A confirmed deposit restores exactly one note. A definite refusal restores the old state. Unknown remains pending without resubmission. |
| 2 | Recover a controller and a delegated waiter after the owner goes offline and the grant changes. | The old worker can collect earned value, no stale grant buys a new token, the buyer recovers the remainder and a sibling can still progress. |
| 3 | Bind group and global model commitments in a joint native and C++ receipt fixture. | Both implementations agree on each declared commitment and reject substitution. Preserve existing model arithmetic. |
| 4 | Run the pinned SBF cases and generated verifier dispatch tests. | The original artifacts accept the intended transition, reject a changed one, and preserve payer recovery on restart. |
| 5 | Measure registered 2B paid throughput and aggregate memory for shared proofs. | Compare identical inputs and outputs, include setup and communication, and report buyer, worker and verifier costs separately. |

The [cost atlas](../map/workshop-costs.html) now has 135 scenarios. The direct Plonky3 rows include root publication once. Older rows with missing publication evidence remain separate. These experimental local measurements do not establish a production privacy profile.
