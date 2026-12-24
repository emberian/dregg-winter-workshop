# What can we factor out of a paid computation?

15 December 2026. Three changes look worth pursuing first. Give the sparse opening prover a density-aware choice of strategy. Price the verifier's arithmetic and source wiring together on an actual target. Give a public opening service an explicit deadline for releasing each participant to finish alone.

See [the decision queue and ten follow-up probes](review-cycle.md) for the second round.

## Six results that change the engineering decision

| Experiment | Result | Decision |
| --- | --- | --- |
| [Empty branches of prefix proofs](prefix-weight-factor.md) | All 21 first-stage messages and challenges matched across four openings. For one live row in a 64 × 65,536 arithmetic fixture, process peak fell from 256,080 to 20,948 KiB. | Test a second implementation behind a strategy choice. Keep the dense control. At eight scattered rows and 64 claims the late computation lost. |
| [Public HOL constants](product-provenance.md) | All eleven constant checks fit in 1,687 products, with 19,346 XORs and a 52,232-byte map. Repeated extraction matched all three exported files byte for byte. | Compare the 2,521-product and 1,687-product schedules with the source map, verifier and opening included. The host still authenticates the original pair and trusted circuit. |
| [Deferring OuterLab71 setup work](paired-matrix-factor.md) | Moving each fold coefficient outside its row fragment sped up the isolated decision 4.5–5.4×. The repeat run still took 2.7–6.4% longer overall than direct verification. | Leave the direct verifier in place. The deferred path is useful when setup access must wait. |
| [Sharing an opening](opening-service.md) | For 16 requests, Everyday80 proof production went from 949 ms to 58 ms. Sending the complete batch separately to all 16 readers increased aggregate download by 12.2%. | Share a verifier or distribution when available. Compare deadlines, failure and solo completion using the original request list. This was a WHIR experiment. The paid OuterLab71 path has separate transcript obligations. |
| [Buying proof search](receipt-pricing.md) | At an assumed 80 ns per byte, one measured recipe beat the cheaper producer at 77 direct readers. Paying for the whole search took 4,995 readers. Coded retrieval moved those crossovers to 320 and 20,610. | Separate pricing of a reusable plan, the search and a proof already held. A different measured run favored the same recipe immediately. |
| [Parked evidence and current authority](answer-authority.md) | The restart fixture checks the first answer at initial parking, a duplicate, restore and delivery. | Source-level model only. Count those costs before changing execution. Preserve live grant, ordering, sibling and debit checks regardless of any proof reuse. |

The settlement lane also [bound the wallet product table to its source wires](p3-wiring.md). In that separate experiment the same opening checker accepted both the actual and zero tables, while the joint equation accepted only the actual one. The HOL reduction above still requires its own authenticated connection to the registered circuit.

The experiments use different machines, workloads and assurance profiles. Ratios across rows do not compose. No proof system or security profile was switched by these studies.

## How the review was run

The selection window was the preceding 24 hours of repository history and outstanding working files around 16:04 EST, at checkout `5c69fc1e`. History selected paths only. The reviewers received current contents, with no patches or historical versions. The frozen input had 1,073 text files, including 204 Markdown files, totaling 23,290,827 bytes. We excluded 98 generated, binary, compressed and lock artifacts. The selection does not include other worktrees or edits made after the snapshot.

There were 148 coverage assignments and 16 overlapping specialist assignments through `claude-kimi`. Of those, 117 received eight files. The others received four to seven. Large files were divided into ranges with overlapping lines. Readers had no tools. The index records which ranges received a report. This is evidence of review coverage only. An unmentioned function has no implied correctness guarantee. Timing and implementation claims below were checked separately from the model reports.

All 164 reports arrived after retrying interrupted calls. Seven readers reported no findings. The 363 suggestions overlap. The local search notebook includes 344 after initial filtering, with hypotheses separated from confirmed source observations. The other 19 were held back in triage, including false positives, missing context and items unsuitable for automatic distribution. By the closing inventory, 85 reviewed files had changed or moved. The review is tied to the snapshot. Findings on those paths need a fresh read before action.

## Fixed during triage

| Review | Observation | Check |
| --- | --- | --- |
| R072 | [Pool5 accounting](../../dreggference/crates/dreggference-wire/src/pool5.rs) assigned liability before a cumulative counter could refuse the operation. | Reproduced 10 → 11 on a declined credit with inflow at the limit. The program returns before packing. Commit `36515335` checks unchanged state on failed credit, debit and inconsistent imported state. The extracted helper regression passed on hbox. |
| R032 | [Async Powercalls](../../panzk/crates/panzk-zkvm/src/anchor_powercall.rs) could debit before escrow overflow. Following the same pattern through completion and timeout exposed two more cases. | Commit `33518555` stages touched balances. Three portal tests passed against warm libraries, including overlapping target and callback, failed proof, two simultaneous refunds and retry. |
| S02 and R090 | [Cipherclerk](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/cipherclerk.ts) omitted access directions from the viewing-key prompt and did not retain an immutable scope through asynchronous consent. | Commit `2f37f836` reviews the full scope and directions and checks session continuity. The offline bridge suite, Wasm contact check and TypeScript check passed. |
| R040 | [The BF16 pairwise path](../../dreggference/crates/dreggference-node/src/verifiable_math.rs) allocated and copied an existing scratch vector per output. | Commit `27a41e13` reuses the scratch in the same pair order. The isolated test and 1,000 comparisons against the original on hbox matched bitwise. No end-to-end speed claim. |

## Tests I would fund next

These are source observations and acceptance criteria. They have not been reproduced as deployed failures. One item was addressed concurrently by the proof lane.

1. **Restart the challenger halfway through uploading an attestation.** [The court client](../../dreggference/crates/dreggference-node/src/stream_dispute.rs#L1668) groups opening and all writes under the absent-job case. Exercise termination after each write. Require a resumed uploader to continue from checked progress or give a precise recovery action. R019.
2. **Keep a reference when the host has already accepted.** [The daemon](https://github.com/emberian/dregg-winter-workshop/blob/236aa1b64/dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs#L4625) has a signature before recording the mirror result. Force that persistence to fail. Require a private recovery reference and an unresolved status without issuing a second spend. R030.
3. **Make partial rollback observable.** [The interchain router](../../dreggference/crates/dreggference-sdk/src/dreggfi_router.rs#L3989) discards a fallible venue restore result. Exercise one venue declining restore while another can recover. Every restore must be attempted and outstanding obligations identified. R052.
4. **Keep optimization rewards tied to completion.** R008 identified a fallible latch emission after optimization acceptance. The proof lane changed [the Lair](../../panzk/crates/panzk-zkvm/src/lair.rs#L412) in `8c4c8344` during review. Retain its signer failure regression as a control whenever the payout or admission path changes.
5. **Retain the last usable watch until a replacement is available.** [Observation](../../dreggference/crates/dreggference-sdk/src/delegated_watch.rs) supersedes a pending observation when encryption succeeds. Interrupt publication immediately afterward. Define when an earlier reply becomes stale, and how to recover if both delivery and acknowledgement are unavailable. S04 and S15.
6. **Measure waiting outside the arithmetic.** The [worker](../../dreggference/crates/dreggference-node/src/http_node.rs#L2584) keeps the slot cache mutex while fetching the slot. Compare concurrent callers under delayed RPC with one shared refresh and an explicit freshness policy. Separately test [wallet worker startup](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/vault.ts#L463) with a worker that never announces readiness. R017 and R090.
7. **Interrupt a courier rollover.** The [two-replica coordinator](../../dragons-breath/crates/dragons-breath-condenser/src/dead_drop_net.rs#L1678) checks a common state before asking both replicas to advance. Drop the final acknowledgement from one side. Reconcile two actual rollovers separately from one completed rollover. Preserve a ticket through both outcomes. R033.

## Why the review needs a second reader

* R046 mistook a shifted word for an unchecked branch bit. [The emitter](../../panzk/lean/PanZk/Zkvm/SemVmRegionsEmit.lean#L1628) derives its mask from the low bit. The use in `batchPower` is deliberate.
* R143 assumed two separate padding bytes at message length 135. [The implementation](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit_evm.rs#L459) XORs both markers into the last byte, giving 0x81. The message fits one block.
* R030 overlooked the ledger inside [MirrorSnapshot](https://github.com/emberian/dregg-winter-workshop/blob/236aa1b64/dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs#L959). Restoring that snapshot restores the ledger too.
* R043 described an 11-account limit. Another lane changed that limit to 12 in `a52011b6` after the snapshot. Recheck findings against the current caller before assigning fixes.
* R044 flagged the empty input vector shipped with a replay proof. [The paid verifier](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L6257) derives it from the forward state before calling the generic checker. This is intentional bandwidth saving.
* R110 counted the local transactions in the backup branch and missed the purchase and certification copied in from the parent trace. Named receipts would be easier to review.
* R064 correctly identified dense opening weights. Dropping every empty branch's weights would give the wrong answer. The [late-generation experiment](prefix-weight-factor.md) retained that contribution and included the naive deletion as a failing control.
