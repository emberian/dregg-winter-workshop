# When a payment races a worker handoff

15 December 2026 · Local market experiments on hbox

A buyer has paid A twice. A third response is ready just as the buyer moves the job to B. Which event consumes the right to continue? In the earlier example a caller could select an ordinary payment method that never consulted the transfer decision. Now a transferable controller selects its publication authority before requesting work. The ordinary callback and the transfer compete for one decision at the paid boundary.

## What changed

The [policy](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/policy.rs) binds the publication directory and kernel at admission. The [publication code](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/publication.rs) checks the previous continuation, then publishes either a verified result or a transfer in the next slot. Transfer also publishes a lease-wide retirement index. A crash between those writes leaves a reserved boundary. Only the same transfer can finish it. An identical callback can recover the same payment. Tests cover two controllers competing concurrently, both winner orders, partial records, stale reads and changed authority.

The [funded example](../../dreggference/crates/dreggference-sdk/examples/service_network.rs) exercises all of this with two fixture operators who sign the exact proposed channel commitments before funding. The synthetic signatures exercise the admission rules. Real capacity still depends on an operator retaining its [reservation queue](../../dreggference/crates/dreggference-node/src/worker_discovery/full_pass/queue.rs) and protecting its latest pin.

* A's first payment was recovered from an identical callback. After A's second payment, the transfer won. The actual delayed third result neither advanced the voucher nor resolved its callback.
* A fresh [auditor](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/audit.rs) checked the idle history at two tokens for A and zero for B. Once B earned its first tick, the old idle claim was rejected against the later publications.
* After expiry a fresh portal without the old call handle distinguished retired but unlinked, linked at zero and linked at one. [Inspection](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/client_resume/transfer.rs) returns the observed payment position. It cannot create a link or release a grant. New work and corrective journal writes still require live authority.
* Both profiles returned 132 to the buyer after four tokens, with 4 each for A and B. The idle history returned 136. The two independent public withdrawals left 242 in the local vault. Replays failed.

The directory is one trusted ordering authority. Different directories, rollback of all retained evidence and an independent network consensus protocol are outside this result. The auditor still receives payout expectations from the conductor. The controller and workers use local fixture keys and share an OS account.

## What the outside readers changed

Eleven implementation deputies worked across the SDK, node, worker, controller and settlement paths. Kimi and GLM reviewed current source with tools disabled. Fourteen completed reports (ten Kimi, four GLM) covered overlapping units. Incomplete responses were excluded and their subjects reviewed in replacement packets. WIBE used selected functions from the large daemon. The most useful reviews changed the following decisions.

| Observation | Repair or disposition |
| --- | --- |
| Kimi identified the optional publication path and a pending-save failure that looked retryable. | Bind the directory at admission. A failed journal write poisons the meter. Test that a new object must reopen the last durable state. Blindly clearing the pending flag would lose information about ambiguous writes. |
| Kimi questioned recovery after expiry or loss of controller state. | Separate read-only inspection from authorization. A private snapshot cannot create a missing Lair receipt. |
| Kimi found that the worker compared a global generation step with a lease-local tick. | Preserve the global position and previous chain digest for pending migrated replies. Check immediate and restarted replay without carrying inherited token IDs in the worker journal. |
| Kimi found two collection paths with different route preflight and a model rebuild on offer retransmission. | Check the observed deployment before either proof. Validate and redeliver the saved offer without recomputing generation. |
| Kimi identified private client state that could not be persisted. GLM identified different clock checks across restoration paths. | Seal the frontier with custody, retain the current pin separately, check the original controller records and share the era checks. Expired status stays expired after acknowledgement. |
| GLM proposed pruning awarded tender IDs at expiry. | Retain IDs. A newly signed tender can reuse an ID with a later deadline. A new test rejects that second award. The per-lease limit is 16 ticks. Single-token awards now skip a useless tail search. |
| GLM questioned an absent deposit transaction after a pre-send crash. | On restart require the authenticated candidate, blockhash expiry at finalized height, invalid blockhash and unchanged pool evidence. A missing signature alone never releases the journal. Delayed placement reads have a bounded retry. |
| GLM flagged defaults in the handoff trait and a stale lookup. | Require explicit kernel, publication and boundary checks. Keep stale boundary lookups distinct from a lease-wide query. Returning a later winner at an old paid boundary would be misleading. |

## Recovery contracts

[Client frontiers](../../dreggference/crates/dreggference-node/src/paid_service/client/frontier.rs) hold authenticated locators for the original calls. A caller can restart the client if that authority is still available. The standalone CLI owns a local controller, so its process exit still precludes continuing an unverified request. The [worker](../../dreggference/crates/dreggference-node/src/paid_service/worker.rs) can reconstruct a claim from its retained journal and observed lease. A saved collection package must match the current receipt and deployment. The worker needs the expected leaf index independently.

[Delegated observation](../../dreggference/crates/dreggference-sdk/src/delegated_watch.rs) now supports a durable callback. The integration test writes the pending request and watch checkpoint atomically, reopens both roles and exercises actual depth-12 settlement and wallet scans. The caller remains responsible for publishing the checkpoint pin independently.

[Daemon deposit recovery](https://github.com/emberian/dregg-winter-workshop/blob/236aa1b64/dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs) uses the exact signature and observed finalized pool evidence. Final failure or proven expiry with prior-state parity can release the pending record. Success requires candidate parity. Other observations remain pending. The tests use offline observations. This assumes an append-only pool, normal recent blockhash and a trustworthy finalized RPC. Older pending formats require manual handling.

## The economics of actually exiting

The control privately split A's 4 units into 1 and 3 and reopened both notes. It compared one two-input exit against both orders of two single exits and refused competing histories. The split is a separately priced setup operation. In a deployed service the use case would be two already earned notes under the same wallet.

| Tier | Original exit | Private split | Paired exit | Two single exits |
| --- | ---: | ---: | ---: | ---: |
| Everyday80 | 265,296 B | 267,128 B | 261,048 B | 523,776 B |
| Standard128 | 579,216 B | 587,776 B | 580,584 B | 1,146,328 B |

These are sample proof bytes. Pairing halves the exit cost in bytes for compatible notes already on hand. Splitting a single note solely to pair it again costs more. Different workers still exit separately.

## Reproduction and limits

Set `DREGG_COMPARE_EXITS=1` for the [two-tier local commands](market-log-dec15.md#reproduction). The ordinary flow leaves the fragmentation control disabled. The recorded hbox runs used direct Rust 1.99.1 linkage with warm dependencies and two threads per job. The refreshed build included wire, host, wallet, SDK and node sources. No public transaction or deployment ran.

The scoped suites passed 35 meter and node cases, 7 daemon checks, 7 SDK tests, 5 paid CLI tests, 3 funded Pool5 tests and 2 delegated watcher cases. The separate funded API driver interrupted token two, restored it once, then collected 4 and recovered 136 without the worker journal. Registered 2B performance, an independently operated payment observer and a production directory remain open.
