# Can the participant still see the right receipt?

15 December 2026. The human-facing review covered 26 leads. Ten warrant a change, four need a targeted test, two suggest a new interface and one needs measurement. Three were already resolved and six were dismissed after checking callers. Four gaps reproduced in the [offline schedule probe](review-human.py) and have since been fixed. A second pass exercised timing, archive integrity and gateway behavior.

## The workflow rule

**Replaceable observations and durable effects have different completion rules.** A newer status poll can supersede an older poll. A successful submission can establish an acknowledgement that a later transport failure cannot erase. Closing a view should stop its pending callbacks from writing into the next view. The participant may still need a way to recover the underlying operation.

For each asynchronous operation, specify a local identity, a view generation, the evidence required for each claim, and the next action the participant can take. Bind the view generation to the actual wallet, proof or checked snapshot. A matching run ID alone cannot order two attempts against that same run. A later response alone cannot tell us which attempt the host already accepted.

## A small executable check

From the repository root with Python 3 and Node 22.18+ run

```sh
python3 docs/notes/review-human.py
python3 docs/notes/review-human.py --strict --wasm
(cd dreggference/web && node scripts/explorer-check.mjs)
(cd dreggference/web/ops && python3 -B -m unittest test_gateway test_model_status)
```

Strict mode exits nonzero on any gap. The original baseline passed five cases and failed four. On Node 26.13.0 the expanded probe passes 22 checks plus four using checked-in Wasm. It imports the [receipt matcher](../../dreggference/flappy-dreggon/claim-receipt.mjs), [timeline renderer](../../dreggference/web/src/stage.ts), [lab controls](../../dreggference/web/src/lab-actions.ts) and [poller](../../dreggference/web/src/payword.ts). It runs [game handlers](../../dreggference/flappy-dreggon/app.js) in an isolated JS context. The extractor assumes top-level declarations with unindented closing braces. No browser, actual clipboard, daemon or transactions are involved.

With `--wasm`, the checked-in engine plays preset zero with fog at single steps and 50 ms frames. Both runs clear at tick 758 with identical flap tapes and input commitments. Removing the intermediate decision refresh in memory caused the first difference at tape index 7 even though both runs lasted 758 ticks. Compare inputs as well as outcomes. Each catch-up frame still performs one effects pass.

| Schedule | Current behavior |
| --- | --- |
| Activate the same claim twice before the first reply, then again after acceptance | Only one request leaves the view. The local reference remains visible. |
| Refusal, then retry and copy while the retry is in flight | Retry is available. A successful copy and the accepted claim appear separately. |
| Missing clipboard or denied write | The view reports the failure. The caller can still use the returned bundle. |
| Replace the run before a claim or clipboard write completes | Neither completion writes into the new view or enables claims. |
| Enter Mapmaker during [withheld editor reads](../../dreggference/flappy-dreggon/wasm/src/lib.rs#L690), then try after release | The first attempt leaves Play selected with a notice. The second opens Mapmaker. |
| Select an upload after initial allocation | The byte interval renders. |
| Select an upload without a predecessor or with a regressed cursor | The timeline marks the byte range unavailable. The shipped capture starts with allocation. |
| Hide, reopen and complete the pending poll | Its stale response triggers one replacement. Only the replacement can render. |
| Hide the view | The next poll timer is released. |
| Try a reset during a pending agent step | Controls on the same route stay disabled through the callback. Other routes remain available. |
| Edit bounty terms after finishing and at tick zero | Each edit retires the proof and disables both export and claim. |

The claim guard lasts for the current sealed proof in this view. Resealing, reloading or opening a second tab creates a different view. A lost HTTP response can still leave the participant unsure whether the daemon recorded a claim. Recovery across those boundaries requires looking up the original acknowledgement by operation identity.

The game’s acknowledgement describes a daemon recording. The separate LiteSVM payout command does not supply the HTTP response. Do not display a paid state merely because an acknowledgement matched.

## Evidence boundaries

The [explorer check](../../dreggference/web/scripts/explorer-check.mjs) uses installed web dependencies. A digest now binds all 372 ordered signatures to captured cost rows and the proof digest. Rebuilding via `scripts/rebuild-coreceipt.py` reports a candidate pin. Review it with the captured transaction evidence before changing the pin. Missing or mismatched archives fall back to final-transaction fees. The two-transfer test uses a synthetic unlinked SPL route over the captured statement. The SDK's linked MMR example needs its own statement and account decoding.

[Gateway tests](../../dreggference/crates/dreggference-lease/src/bin/gateway.rs) use in-memory responses to check bounded reads on success and error, HEAD lengths, incomplete replies and unsupported framing.

**Open with Solana and settlement.** The RFQ rehearsal reopens wallets, but the conductor supplies invoice and change openings. Define the wallet-owned record for each output, bind it to chain, vault, scope, owner and approved commitment, and reconcile it against a fresh pinned snapshot after restarting both conductor and wallet. Exercise altered amount and altered commitment before allowing withdrawal. The repeated expired cleanup assertion in the rehearsal was syntax checked only in this offline pass.

## Next automation

Build a schedule runner around the product’s existing browser checks. Give each adapter a small set of actions and a deferred completion queue. Enumerate orderings around the first await and each durable write. Record the latest visible evidence, retained reference, enabled actions and host effect count after every step. Keep only the shortest failing schedule for each distinct state discrepancy. A first pass can enumerate the two orders of each pair of replies with a reset in every position. Run the resulting cases against the UI with the shipped Wasm and a controlled local relay.

Start with three independent policies.

* **Observation.** Keep the newest valid view, release timers, and make recovery possible when a worker never answers.
* **Mutation.** Serialize conflicting commands for the same object. Retry the same operation with its existing reference. Retain accepted evidence separately from an error on the latest attempt.
* **Recovery.** Restart the browser and conductor. Supply only the records that a participant really retains. Require a new scan to distinguish placement, host confirmation and independently spendable proceeds.

The poller correctly ignores a late first reply. Applying that same rule to claims would lose an accepted reference when the second attempt already returned a duplicate refusal. Test the participant’s permitted next action after every completion.

## Why the review needed callers

The [RFQ wallet](../../dreggference/web/scripts/rfq-wallet.mjs#L198) checks premature and expired cleanup, four consumed inputs, resulting roots and independent exits. A review of the settlement helper alone missed these controls. Similarly, [refreshStatus](../../dreggference/web/src/main.ts#L204) resolves a status failure as false, so the current post-receipt path still attempts a scan. The [explorer](../../dreggference/web/explorer/index.html) uses a bounded range slider. Its projection does not normally receive arbitrary text. Include one caller and the data producer in every future workflow review.
