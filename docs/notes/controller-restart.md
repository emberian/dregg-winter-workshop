# Can the meter finish after the controller exits?

A worker has saved its response. The buyer verified it, and the controller resolved the callback. The buyer process disappears before issuing the payment. When both sides return, the worker should earn one tick for that response. A second crash after payment delivery should leave the worker with the same tick.

[Native commands](paid-inference-cli.md#start-a-session-you-can-resume) · [Process test](../../dreggference/crates/dreggference-node/src/paid_service/client/cold_tests.rs) · [Market log](market-log-dec15.md)

## What survives

| Owner | Durable evidence | What it permits |
| --- | --- | --- |
| Controller | Approved lease, sealed call history and a separately retained current pin | Recreate the original requests and confirmed responses under the same policy. |
| Buyer | Authenticated journal and private call references | Reopen the paid prefix, verify an outstanding response and redeliver a confirmed voucher. |
| Worker | Offer, saved response or latest acknowledged voucher | Return the same bytes for an outstanding challenge, or collect already earned payment. |
| Funding observer | Fresh confirmed account, path, backing and non-consumption checks | Re-admit an unexpired lease before authorizing more work. |

The [controller history](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/policy/controller.rs) accepts a dedicated lease with consecutive call IDs and no provider transfer. The restored portal starts at the original era. The controller replays admissions and confirmed callbacks through Powercall and Lair, checking request commitments, policy identity and ordering. The [client](../../dreggference/crates/dreggference-node/src/paid_service/client/recorded.rs) then advances to the fresh bank slot, reattaches the handles and checks the job against the authenticated token history. On refusal the original portal and Soonvar state remain available for a corrected attempt.

The stored response digest records the original controller's decision. It cannot substitute for the matching pending proof at the worker. The recovery test rechecks the response before paying. Separately, restoring previously paid tokens rebuilds the causal model state without re-proving every older token.

## Process cuts

The parent supplies a test lease and retains the pin separately. Each child uses the test executable in a new process and exits without running destructors. Distinct exit codes ensure an empty test selection fails.

1. The first process verifies the response, saves the confirmed callback through the write-ahead hook, then exits inside the hook. There is no buyer voucher yet.
2. The second process rebuilds the controller and confirms both endpoint ticks are zero. It recovers the same response from the worker's journal, pays once, and exits after worker acceptance but before the buyer receives the acknowledgement.
3. The third process reopens the two endpoint journals, compares the exact frame digest and reconciles the acknowledgement. Repeating delivery advances zero ticks. The synthetic run then buys another token.
4. The fourth synthetic process checks that the paid prefix and worker voucher both end at two. No response remains pending.

On hbox the synthetic four-process run passed. It stored 1,745 bytes of paired controller and client data at the first resolved callback, versus a 1,008,115-byte proof response. The second resolved checkpoint was 2,807 bytes. These are sample serialized payload sizes. They exclude storage framing, the other retained slot, the endpoint journals, model weights and the worker's saved response.

The CLI test also loaded the pinned 429,183,456-byte 2B model, reopened an approved empty checkpoint at bank slot 20 from slot 18, and honored STOP without producing a voucher. This uses a loopback bank and a fixture approval. The CLI does not send a transaction.

## Registered 2B result

The hbox model file matched the registered SHA-256 before testing. The three-process test used the normal 24-layer model loader and verifier, a local lease observation and the ordinary proof and payment code. The bank slots advance by fixture phase, so this experiment says nothing about finishing within a live slot budget.

| Process | Outcome | Elapsed |
| --- | --- | ---: |
| First | Created a 26,050,627-byte proof response. Verified the callback and stopped before the first voucher. | 549.41 s |
| Second | Rechecked the saved response, released one payment and stopped after worker acceptance. | 38.71 s |
| Third | Confirmed the same frame, one paid tick, no new request and no additional charge. | 3.43 s |

The sealed pair occupied 1,618 bytes at admission, 1,740 at resolution and 1,623 after payment. The worker still had to retain its much larger response. Total elapsed time was 591.55 seconds in a single direct test build. The first phase includes startup, model preparation, proving and checking. It is not a standalone prover benchmark.

This long run began before the review fixes. The post-review build passed the four-process synthetic test, a separate registered-model CLI startup check at a later bank slot, and the new rejection and rollback controls. The full registered proof was not repeated on that build.

## Follow-up

The [disruption exercise](market-disruption.md) extends the controller to a two-provider history in the SDK example. The native CLI retains the dedicated-lease interface. The recorded buyer now publishes admission before committing the pending journal entry. A single missing pending write can be restored when the approved pin and preceding paid state agree.

## Recovery limits

The [checkpoint store](../../dreggference/crates/dreggference-node/src/paid_service/checkpoint.rs) keeps two bounded slots under an exclusive local lock. A failed replacement of the external pin stops the writer. Reopen using the last independently retained pin. A path outside the session avoids accidental replacement but cannot prevent a rollback of all files together. Protect the latest pin separately. The contents are private and authenticated. Keep the underlying storage confidential.

* A new restartable session saves approval before wallet visibility. Before the pin exists, do not expose the staged request. An old unpinned request still needs direct reconciliation with the wallet.
* On an ambiguous write, reopen with the independently retained pin. The client refuses a different offer, custody or paid prefix.
* Losing the worker's only copy of an unacknowledged proof can strand a confirmed callback. The small checkpoint does not contain the proof.
* The CLI's controller is dedicated to this one lease. An independently operated controller, multi-provider recovery and committee ordering require different authority and storage arrangements. The [published handoff](market-cycle-dec15.md) is a separate experiment.

## External review and fixes

Six outside source reviews from Kimi and GLM examined the controller, storage, CLI and process tests. An initial snapshot now precedes creation of the worker. Only a pinned empty history permits creating a missing worker journal on resume. Pin publication failure leaves the last durable clock intact and prevents a second write through that handle. A caller-selected controller is preserved even for an otherwise empty frontier.

The reviewers also questioned whether the original era prevents later restart and whether a failed recovery leaves the Lair clock advanced. The replay ordering matters. The original era recreates the request IDs and commitments. Only then can the bank clock advance. The Lair tick function evicted entries in the Soonvar table already covered by rollback. The redundant eviction pass was removed. Regression tests resume an empty checkpoint one slot later and recover a pending call two slots later after a wrong-prompt refusal on the same controller.

## Reproduction

Use the project's pinned Rust toolchain and a warm target. The checks recorded here used direct Rust 1.99.1 builds with warm libraries and two threads per job.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
cargo test --offline --locked -j2 -p dreggference-node --lib -- cold_callback_and_lost_ack recorded_initial_frontier checkpoint::tests malformed_controller_order
cargo test --offline --locked -j2 -p dreggference-node --bin paid-inference -- cold_
# With DREGG_BONSAI_2B_GGUF set, run the CLI case in a private terminal.
cargo test --offline --locked -j2 -p dreggference-node --bin paid-inference -- --ignored cold_cli_initial_resume_at_new_bank --nocapture
cargo test --offline --locked -j2 -p dreggference-node --lib -- --ignored cold_registered_2b --nocapture
```
