# What did each participant have to repeat?

15 December 2026 · [Market log](market-log-dec15.md) · [Native wallet](paid-inference-cli.md) · [Interruption costs](market-interruption-costs.md)

## The purchase survived two controller changes

A buyer recovered 140 quote units and reserved ten each for A and B. A earned four. A controller in another process loaded the two paid receipts, refused an actual late donor response and paid B once. The original process discarded its old controller, recreated a new one from the returned pin, rejected both stale histories and paid B for the final token. A fresh auditor checked both the idle and paid histories. The alternate idle ledger returned 136 units to the buyer. The final ledger returned 132. Both workers separately withdrew four units and neither could withdraw twice.

The [controller](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/policy/controller.rs) supports a single change of provider with one outstanding competing donor request. It can resume a live donor, resume a transferred generation, or complete the controller history from the last donor checkpoint and an independently published matching transfer. It refuses to roll back a successor that already earned another payment. An expired donor receipt remains historical evidence. A known losing zero-asset request can time out during replay. Unexpected refunds stop reconstruction.

The [private proof archive](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/audit/proof_file.rs) appends one response at a time. It checks response digests against independent pins when reopened. After a partial write only a matching byte prefix can be completed. The verifier still replays the complete computation. Replacing the controller does not require creating another copy of the prior proof file.

| Auction | Receipts | Sealed controller | Retained responses | Controller restore | Archive scan |
| --- | ---: | ---: | ---: | ---: | ---: |
| Everyday80 | 2 | 3,176 B | 2,148,065 B | 0.92 ms | 1.62 ms |
| Everyday80 | 3 | 4,112 B | 3,123,169 B | 0.67 ms | 1.88 ms |
| Standard128 | 2 | 3,161 B | 2,148,065 B | 0.93 ms | 1.63 ms |
| Standard128 | 3 | 4,099 B | 3,122,546 B | 0.66 ms | 1.90 ms |

These are individual hbox samples on the synthetic model. Restore includes reading the sealed history, checking the retained funding and transfer and replaying the controller. Scan is separate. Neither time includes model loading, process startup, audit replay or buyer model-state reconstruction. Full exercise time was 36.09 s and 47.37 s respectively. The two processes still share a trusted directory, fixture identities and local funding state. The parent retains the pool and the independent pins. This is not distributed consensus.

## The remaining failure boundaries

| Role | Failure exercised | Recovery and limits |
| --- | --- | --- |
| Wallet | Stop on either side of making the approved request visible. | The independent pin is durable before the wallet can see the request. Reuse the exact approved bytes on restart. The wallet must deduplicate the commitment independently. |
| Buyer | Interrupt between publishing the admitted challenge and saving it to the buyer journal. | The recorded API can finish the one missing journal write from the matching pin and prior paid state. It cannot infer approval from an arbitrary journal. |
| Operator | Restart during an active job or lose a reservation reply. | Hold capacity while service is live. Recheck eligibility and clock before returning a cached signature. The cache holds one acceptance and a restarted process signs again. |
| Worker | Lose a reply or reopen another lease using the same model. | The worker reuses verified public preparation within a loaded model and can deliver the checked pending buffer without a second read. Private generation and payment state stay lease-local. Real I/O errors leave the cache intact. |
| Sponsor | Kill the submitting process during a payment or cleanup. | Persist cancellation before reconciling. A consumed marker with unknown transaction status cannot be labeled successful cleanup. A late confirmation still reconciles the charge. |
| Collector | Lose a submission reply, then outlive or cancel the grant. | Read progress without granting a new action. A consumed channel alone does not say whether a claim or refund won. Payer-side recovery establishes the amount but cannot identify the winning sponsor. |
| Court | Lose replies at open or during a round, or race another timeout claimant. | Reopen the actual case, compare its binding, and accept only observed progress. Honest local exoneration no longer needs a deliberately failing transaction. A terminal tombstone by itself cannot reconstruct all original case inputs. |

## Two I/O measurements

The [settlement package writer](../../dreggference/crates/dreggference-node/src/paid_service/job.rs) now buffers JSON, flushes it, synchronizes the file and then publishes it without overwriting an existing package. In the same offline collection test, tracing the whole process showed 529,065 writes before buffering and 25 afterward. Both runs made two sync calls. These are syscall counts, not a proportional latency claim.

Two sponsor disruption tests spanning 13 child exits used 52 writes and 42 syncs after journal buffering. Buffering the fixture job reader separately reduced reads from 222,536 to 522. That second measurement is a harness optimization. The service still rereads current journal evidence before making a decision.

## Independent review

Thirteen deputies implemented or measured the flows. Eight Kimi and eight GLM reviews read source and caller packets without diffs. The review pass prompted new checks for expired donor recovery, publisher slot ordering, unresolved cleanup, interrupted archive tails, fee limits and subprocess cleanup. Some proposals did not survive testing. The legacy transaction's unsigned representation already reserves its signature slots. Signed boundary cases checked the exact limit and one byte over. The pre-sealing memo field may be zero because the final ciphertext is randomized. Explicit nonzero pins must agree on both creation and retry.

The first registered 2B run in this wave completed three fresh processes in 592.47 s with a 26,050,627-byte response. The pre-payment checkpoint was 1,875 bytes. Acknowledgement recovery advanced zero additional ticks. This was a dedicated local lease on the first implementation build. The later review fixes were tested with synthetic proof flows and registered-model wallet, operator and cache controls. There is no measured end-to-end registered token speedup here.

## Test scope

The hbox runs passed 86 distinct Rust tests across the implementation and fix rounds. These comprise 56 meter, service and operator checks, two sponsor disruption cases, one checkpoint I/O profile, eight court cases, 13 native buyer CLI tests, two delegated watcher tests, three funded Pool5 cases and the registered 2B restart. Repeated checks after fixes are counted once. Additional checks covered the two-provider example in both profiles, an interrupted browser API purchase, the runner timeout and time parser, and the offline arithmetic controls.

The native terminal fixtures loaded the registered model and a loopback bank. They stopped before buying new work, once with the approved request still private and once after the wallet could see it. Both reopened the same request bytes. The independent registered proof test used a fixture lease. No public transaction was sent.

## Reproduce

Use the warm test profile and two threads per job. The runs above used direct Rust 1.99.1 linkage against warm dependencies on hbox. The [checker](../../scripts/check-service-recovery.py) invokes a fresh local example, checks balances and response lengths at both cuts and requires separate controller processes. It also mutates the transcript to ensure missing or inconsistent evidence fails. It reports aggregate timings and byte counts without emitting token IDs.

```sh
DSIG_THREADS=2 cargo build --offline --locked --profile test -j2 -p dreggference-sdk --example service_network
python3 scripts/check-service-recovery.py
python3 scripts/check-service-recovery.py --tier Standard128
python3 scripts/test_service_recovery.py
python3 docs/notes/market-interruption-costs.py
```

The [settlement sensitivity study](market-interruption-costs.md) prices a different service. In the archived width-16 rate-8 transfer case, three successful shared completions cover the shared certificate. One stale attempt raises the threshold to four. Even one direct fallback erases the margin under the 8M average target. These are conditional costs based on archived measurements. They do not establish a live fallback probability.
