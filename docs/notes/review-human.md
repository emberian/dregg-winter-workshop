# Can the participant still see the right receipt?

15 December 2026. The human-facing review covered 26 leads. Ten warrant a change, four need a targeted test, two suggest a new interface and one needs measurement. Three were already resolved and six were dismissed after checking callers. Four gaps reproduced in the [offline schedule probe](review-human.py) and have since been fixed. The remaining recommendations come from reading the implementation.

## The workflow rule

**Replaceable observations and durable effects have different completion rules.** A newer status poll can supersede an older poll. A successful submission can establish an acknowledgement that a later transport failure cannot erase. Closing a view should stop its pending callbacks from writing into the next view. The participant may still need a way to recover the underlying operation.

For each asynchronous operation, specify a local identity, a view generation, the evidence required for each claim, and the next action the participant can take. Bind the view generation to the actual wallet, proof or checked snapshot. A matching run ID alone cannot order two attempts against that same run. A later response alone cannot tell us which attempt the host already accepted.

## A small executable check

From the repository root with Python 3 and Node 22.18+ run

```sh
python3 docs/notes/review-human.py
python3 docs/notes/review-human.py --strict
```

The first invocation reports each gap. Strict mode exits nonzero on any gap. The original baseline passed five cases and failed four. The expanded probe passes all 16 checks on Node 26.13.0. The probe imports the current [receipt matcher](../../dreggference/flappy-dreggon/claim-receipt.mjs), [timeline renderer](../../dreggference/web/src/stage.ts) and [poller](../../dreggference/web/src/payword.ts). It runs three current [game handlers](../../dreggference/flappy-dreggon/app.js) in a local VM context with simulated collaborators. The extractor assumes top-level function declarations with unindented closing braces. A change to those boundaries requires updating the adapter. This is a handler-level control with no browser, daemon, actual clipboard, Wasm execution or financial effect.

| Schedule | Current behavior |
| --- | --- |
| Activate the same claim twice before the first reply, then again after acceptance | Only one request leaves the view. The local reference remains visible. |
| Refusal, then retry and copy while the retry is in flight | Retry is available. A successful copy and the accepted claim appear separately. |
| Missing clipboard or denied write | The view reports the failure. The caller can still use the returned bundle. |
| Replace the run before a claim or clipboard write completes | Neither completion writes into the new view or enables claims. |
| Enter Mapmaker during [withheld editor reads](../../dreggference/flappy-dreggon/wasm/src/lib.rs#L690), then try after release | The first attempt leaves Play selected with a notice. The second opens Mapmaker. |
| Select an upload after initial allocation | The byte interval renders. |
| Select an upload without a predecessor or with a regressed cursor | The timeline marks the byte range unavailable. The shipped capture starts with allocation. |
| Hide, show, complete the second poll, then the first | The older poll cannot replace the latest visible report. |
| Hide the view | The interval is released. |

The claim guard lasts for the current sealed proof in this view. Resealing, reloading or opening a second tab creates a different view. A lost HTTP response can still leave the participant unsure whether the daemon recorded a claim. Recovery across those boundaries requires looking up the original acknowledgement by operation identity.

The game’s acknowledgement describes a daemon recording. The separate LiteSVM payout command does not supply the HTTP response. Do not display a paid state merely because an acknowledgement matched.

## Next automation

Build a schedule runner around the product’s existing browser checks. Give each adapter a small set of actions and a deferred completion queue. Enumerate orderings around the first await and each durable write. Record the latest visible evidence, retained reference, enabled actions and host effect count after every step. Keep only the shortest failing schedule for each distinct state discrepancy. A first pass can enumerate the two orders of each pair of replies with a reset in every position. Run the resulting cases against the UI with the shipped Wasm and a controlled local relay.

Start with three independent policies.

* **Observation.** Keep the newest valid view, release timers, and make recovery possible when a worker never answers.
* **Mutation.** Serialize conflicting commands for the same object. Retry the same operation with its existing reference. Retain accepted evidence separately from an error on the latest attempt.
* **Recovery.** Restart the browser and conductor. Supply only the records that a participant really retains. Require a new scan to distinguish placement, host confirmation and independently spendable proceeds.

The poller correctly ignores a late first reply. Applying that same rule to claims would lose an accepted reference when the second attempt already returned a duplicate refusal. Test the participant’s permitted next action after every completion.

## Why the review needed callers

The [RFQ wallet](../../dreggference/web/scripts/rfq-wallet.mjs#L198) checks premature and expired cleanup, four consumed inputs, resulting roots and independent exits. A review of the settlement helper alone missed these controls. Similarly, [refreshStatus](../../dreggference/web/src/main.ts#L204) resolves a status failure as false, so the current post-receipt path still attempts a scan. The [explorer](../../dreggference/web/explorer/index.html) uses a bounded range slider. Its projection does not normally receive arbitrary text. Include one caller and the data producer in every future workflow review.
