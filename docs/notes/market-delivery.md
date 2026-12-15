# A private pickup service shared by wallets and watchers

15 December 2026. [Local integration test](../../dreggference/crates/dreggference-sdk/tests/market_delivery.rs). The experiment uses two loopback listeners in one process, local test identities and an in-memory pool. No transaction or real funds are involved.

## What can already be shared

[Dragon's Breath](../../dragons-breath/crates/dragons-breath-condenser/src/dead_drop_net.rs) already accepts arbitrary bytes, seals them, posts to two replicas and returns an 80-byte ticket. The [existing CLI](../../dragons-breath/crates/dragons-breath-condenser/src/bin/dragon_dead_drop.rs) accepts files. A recipient who holds the ticket can retrieve the bytes after the replicas reconcile and freeze the epoch. The ticket includes the outer decryption key. Treat it as a private read capability.

Keep the inner encryption. The courier handles opaque fixed-size objects. A recipient decides what those objects mean.

| Consumer | What survives the sender | What to check independently |
| --- | --- | --- |
| Wallet | Both encrypted discovery frames in their original order | Pool, tree, memo digest, commitments, actual append positions, root, openings and local ownership. Check non-consumption before spending. |
| Replacement watcher | Encrypted watch state for the new custodian | Expected latest digest from the controller, original lease terms, recipient custody and current ledger observations. A collection recommendation grants no spending authority. |

The watcher’s ticket goes through the [scoped name resolver and a pinned recipient](authmesh-journeys.md#a-named-watcher). Each wallet finds its ticket in a separate encrypted [discovery row](../../dragons-breath/crates/dragons-breath-condenser/src/dead_drop/discovery/courier.rs) using a pre-established directional channel. The test uses the replicas’ direct DPF directory methods and TCP for the payload. The watcher cannot discover the wallets’ tickets. Expected context, epoch and memo digest come from independent inputs. A real channel needs to authenticate the sender, bind the intended object and pool, and protect against rollback. The [discovery directory](../../dragons-breath/crates/dragons-breath-condenser/src/dead_drop/discovery.rs) allows 163 opaque bytes on an established channel, enough for the ticket. First contact has only 59 opaque bytes after the hybrid capsule and fixed fields. Establish the channel first, then deliver the ticket. The versioned courier row binds the ticket to a context and expected digest. Matching duplicates collapse into one result. Conflicting tickets require reconciliation. Check the retrieved object independently. Directory capacity and retention can still prevent discovery.

## Observed in the loopback test

The watcher recovered a 2,126-byte handoff and recommended collecting 6 units for three ticks. A different custodian and a stale digest failed. Both wallets retrieved the same 4,272-byte encrypted pair. An unrelated append shifted the outputs to indices 2 and 3. The predicted placement and wrong memo hash failed. Fresh wallet instances recovered only their own amounts of 6 and 4. The watcher wallet found neither. The test supplies the append history separately and does not apply a settlement instruction.

Pickup failed before freezing, succeeded through the fourth retained epoch and failed after eviction. A wallet could still validate its previously saved copy. The test does not establish durable replication across server restarts.

## Recovering a courier submission

The local `dragon_dead_drop submit` CLI keeps an owner-only outbox beside each ticket. Use a private directory for one ordered batch, and keep that directory across crashes. The pending record contains the original epoch, key and ciphertext. Retry with the same bytes, order, replica addresses and admission mode. A completed record can restore a missing ticket without posting again. A frozen unpaid post can be checked by private lookup. Preserve the pending record if the result remains ambiguous. Paid post recovery across rollover still requires separate reconciliation.

The `pickup` command refuses an existing output path. The DPF mode accepts one `--pickup-credential FILE` per replica in replica order for admitted reads. Receipt, outbox and result files are private. Completion of an upload is independent of the board's retention period.

## Transport cost and lifetime

A pair of [V3 frames](../../dreggference/crates/dreggference-wire/src/pool5_discovery.rs) occupies 4,272 bytes. Add 28 bytes for sealing and 36 for the board header. Rounding to 64-byte alignment gives a 4,352-byte slot. Pad **before** sealing so that posting length does not immediately distinguish a watcher from a wallet. The recipient knows the expected object length independently and rejects nonzero padding.

| Shape at 16,384 slots | Raw board per replica | Raw plus packed frozen copy per replica | Two DPF reply bodies |
| --- | ---: | ---: | ---: |
| 8,192 B | 128 MiB | 256 MiB | 16,448 B |
| 4,352 B | 68 MiB | 136 MiB | 8,768 B |

These are layout calculations. The test runs 64 slots. With four frozen epochs plus an open board, the smaller layout accounts for 612 MiB per replica before indexes, scratch space and other services. DPF pickup still requires scanning a replica's board. Measure queries per second under batching and simultaneous rollover before choosing deployment sizes. Two-server query privacy assumes the replicas do not collude. Direct TCP exposes timing and endpoints.

A ticket cannot resurrect evicted bytes. The [manager](../../dragons-breath/crates/dragons-breath-condenser/src/dead_drop.rs) defaults to four frozen epochs. A recipient should retain the encrypted delivery before expiry. Use separate durable storage when the promised offline period is longer. Track replica acceptance, frozen availability, recipient verification and host consumption separately.

## What to extract if this becomes a shared service

Keep the existing [board and receipt](../../dragons-breath/crates/dragons-breath-condenser/src/dead_drop.rs) and replicated transport as the initial implementation. Give callers a small interface to submit an opaque object, obtain a private ticket, check availability through a given epoch and retrieve the object. Keep replication, rollover and resource limits on the operator side. Record the promised retention window separately from the content digest. Keep the ticket out of public status and logs.

The SDK currently uses the condenser as a development dependency. Before promoting this path, separate board storage, the DPF reader and ticket framing from tensor programs. The network implementation also imports the RLWE engine, onion conveyor and payment machinery. Keep those selectable by operators. A wallet that only prepares an encrypted record should not need the runtime for a tensor worker. Keep the [strip compute pool](../../dragons-breath/crates/dragons-breath-condenser/src/net_pool.rs) a separate service. Its signed answer is a different obligation with different evidence.

## Next experiment

Give two separately administered replicas one sealed pair before submitting a local PayWord claim. Stop the sponsor after host consumption and remove the original mirror. Reconstruct actual positions and initial openings from authenticated append history. Have both wallets spend from fresh directories. Repeat with a delayed watcher, a missing replica and a recipient who missed the retention horizon. A missing delivery must remain unresolved unless a wallet can independently reconstruct it.

Use [shared public path refresh](pool5-path-refresh.md) for old paths. Avoid making every wallet privately retrieve a different copy of identical public data. Keep payment authority in Lair and the host. A ticket can carry evidence to a pending Powercall, while the application still has to verify it.

## Local check

```sh
DSIG_THREADS=2 RAYON_NUM_THREADS=2 cargo test --offline --locked -j2 -p dreggference-sdk --test market_delivery -- --test-threads=1 --nocapture
```
