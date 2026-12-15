# Auditing a worker's meter across restart

The same worker answer has two evidence lifetimes. During the court window,
the worker needs the query, key-switch rows and output tree to defend the
signed answer. Later, an auditor may still want to verify that a particular
meter advanced exactly once against that answer. Discarding court evidence
must leave the auditor's record usable.

## Participant flow

1. **Client and worker.** Verify the client's query authorization, worker
   identity and pinned ML-DSA-44 key, both worker signatures, answer root
   and freshness. Preserve the signed receipt. Its digest covers the tab,
   sequence, worker, slot, query, key-switch, output and response roots.
   In the [node exercise](../../dreggference/crates/dreggference-node/src/stream_dispute/tests/meter.rs)
   two encrypted two-row queries run on a 256 × 256 PTQ1 matrix. The
   client decrypts both responses. The ring and keys are local fixtures.
2. **Host.** Pair the verified receipt digest with the host diode's current
   nonce commitment in [Job](../../aikwua/crates/aikwua-telemetry/src/defense.rs).
   Give the meter `Job::challenge()` as its public host nonce commitment.
   The host supplies the challenge independently. Recomputing a hash from
   a prover-selected nonce would remove that check.
3. **Meter.** Prove the transition from the previous private state with
   `prove_epoch`. Keep the successor private state available for the next
   epoch. Raw readings, blinding salts and cumulative totals stay off the
   public evidence path. The test uses 128 synthetic readings per epoch.
4. **Worker.** Sync the [defense journal](../../dreggference/crates/dreggference-node/src/defense_journal.rs)
   first. Keep the pending ticket from `prepare` separately if acknowledgment
   loss matters. Call `Archive::admit` with the independently expected job.
   The verifier checks receipt uniqueness and pinned budgets, then applies
   the same checks as [EpochLedger](../../aikwua/crates/aikwua-telemetry/src/state_chain.rs).
   It syncs the frame, links it at its epoch number without replacing an
   existing file and syncs the directory before advancing its in-memory head.
   The worker signs the ticket's evidence digest with ML-DSA-44 under
   `DRGCHN/AKWDEF/v1`. The digest binds the receipt, diode and exact frame.
5. **Auditor.** Verify that signature against the pinned key. Compare the
   receipt digest and diode with the independent job. Preserve the
   authenticated ticket in order. On restart `Archive::reopen` replays
   every proof from the enrolled genesis commitment, reconstructing both
   the nullifier and receipt sets. The worker also reopens the journal and
   locates court material by the signed output root. Check its tab and
   sequence before serving a dispute.

A losing writer cannot replace the winner's file. A crash before publication
can leave an unused pending file. If acknowledgment is lost after publication,
replay with the pending ticket and original policy. Missing, short or changed
pinned files stop the audit. A stale ticket prefix with a published successor
also stops the audit. An independent monotone copy of the latest tickets is
essential. Rolling back both stores together cannot be detected locally.
The two stores have no shared atomic commit. A worker can have retained an
answer whose meter admission failed. This does not issue a successful ticket.

## Costs and retention

| Item | Logical bytes | Retention |
|---|---:|---|
| Public enrollment and caps | 93 | Once per chain |
| Signed answer | 4,028 | Independent answer record |
| Court defense | Reported by the node test | Segment survives through the last issued slot plus 53,430 |
| Archived meter proof | PIOP proof + 104 | One immutable file per epoch |
| Independent ticket | 96 | One per epoch |
| Worker ticket signature | 2,420 | One per epoch, reusing the pinned worker key |

The 104 bytes are an eight-byte format tag and three field digests for the
new state, nullifier and attestation. The remaining public inputs come
from the enrollment record, ticket and preceding verified state. The
archive caps each file at 8 MiB. Full replay takes one verification per
epoch and linear space for the replay sets. The meter files have no automatic
expiry. The court journal prunes whole sealed segments after their last
receipt expires. At the exact retention boundary both test openings must
still reproduce their original bytes. One slot later only the second
segment must remain, while both meter epochs must still verify.

The standalone three-epoch control measured 229,475, 230,703 and 229,803
proof bytes under Everyday80 and 332,681 bytes for the Standard128 first
epoch. Those measurements use the original batch fixture. The node
exercise reports proof size, witness plus proving time, verifier time,
meter encoding and durable publication time, and court bytes and append
time independently. These are host costs. No Solana instructions or fees
are implied.

## Reproduce locally

From the repository root, run the scoped controls separately.

```sh
export DSIG_THREADS=2
manifest=aikwua/crates/aikwua-telemetry/Cargo.toml
cargo test --manifest-path "$manifest" --offline --locked --release -j2 --test defense -- --nocapture
cargo test --manifest-path "$manifest" --offline --locked --release -j2 --test prove multi_epoch -- --nocapture
cargo test --offline --locked -j2 -p dreggference-node --lib metered_worker -- --nocapture
```

For independent audit, supply a dedicated directory containing
`1.epoch`, `2.epoch` and so on. In a separate file place the 93 bytes
from `Enrollment::to_bytes()` followed by each 96-byte
`Ticket::to_bytes()` in order. The auditor authenticates those inputs
before invoking the [read-only command](../../aikwua/crates/aikwua-telemetry/src/bin/audit-meter.rs).

```sh
cargo run --manifest-path "$manifest" --offline --locked --release -j2 \
  --bin audit-meter -- "$epoch_directory" "$trusted_pins"
```

The [standalone test](../../aikwua/crates/aikwua-telemetry/tests/defense.rs)
starts that executable in a fresh process with only public files, then
requires failure after truncation. It also checks a stale writer, a lost
acknowledgment, replay, wrong caps, wrong tier, malformed ticket, stale
prefix and a replacement receipt with a recomputed evidence digest.

The archive verifies the existing cumulative meter relation. The worker
signature authenticates the association. Neither establishes physical
sensor provenance, the quality of an inference, continuous availability
of court material or a right to payment. The worker integration lives in
the node's test configuration. The normal release node does not start a
meter or transmit telemetry.

## Two encrypted answers from one worker

On Persvati the two Everyday80 epoch proofs were 231,403 and 231,803
bytes. The first took 3.87 s to generate and the second 0.89 s in this
run. Individual verification took 6.67 and 6.89 ms. The two-epoch replay
after court expiry took 13.35 ms. Each retained a 96-byte ticket and a
2,420-byte signature. Each defense payload was 24,746 bytes and each
receipt was 4,028 bytes. These are local process timings for the node
test above, excluding network and settlement.
