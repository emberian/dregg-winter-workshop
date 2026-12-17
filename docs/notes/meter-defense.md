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
receipt expires. On restart it also compacts active and sealed segments
when at least half of their frame bytes have expired. This threshold bounds
the rewrite to at most one live frame byte per expired byte reclaimed.
Expired records below the threshold can remain longer.

## What authorizes disposal

For a receipt issued at slot s, the worker keeps its opening through
`s + max(14,400, challenge_window_slots) + 39,030` inclusive. The
[bond dispute program](../../dreggference/crates/dreggference-program/src/bond_dispute.rs)
uses the configured window. The default totals 53,430 slots. The ordinary
serving clock reads confirmed slots. For disposal the worker reads the
canonical program configuration account at finalized commitment, then
again at confirmed commitment. It checks owner, bump, encoding, window
and unbond bounds. A missing configuration, a window change between
reads or a finalized slot above the later confirmed slot defers disposal.
Both reads use the same endpoint, which must be trusted. A consistently
wrong pair of readings could cause early disposal. These reads share a
one-second request deadline before the append lock. Only the requesting
journal operation can use the result. During a refresh or the following
60-second cooldown, other callers defer pruning. On restart the worker
requests a fresh observation and uses zero if unavailable.
Neither a historic observation stored in a frame nor an offline client's
receipt time can advance it. A disconnected worker may keep growing its
journal. Newly migrated v1 bundles are retained indefinitely because
they have no reliable starting slot.

The worker subtracts any excess over the default window from the
finalized slot before applying the journal rule. A prior larger value
can control rotation but cannot authorize disposal after a policy change.
An operator must still bound policy changes over the service lifetime.
A later extension cannot recover discarded frames or reopen every
historical claim. In particular, the worker cannot reconstruct a longer
window in force only between two observations. A decrease must respect
the lifetime of cases already opened under a longer policy. This
implementation has no authenticated history of those policies or cases.

The [history exercise](consensus-wave.md) checks the stronger alternative
on two locally captured configuration logs and two copies of the same
signed worker journal. It relies on a receiver-pinned update cursor.
The normal HTTP worker still reads the current configuration only.

The worker already takes an exclusive lock on the journal family before
opening it. Under that lock the compactor stages a same-directory file,
preserving the header and surviving frames verbatim in append order. It
syncs the file, reopens it and checks the entire ordered sequence of frame
tags against the first scan. Even a repaired short tail must pass this
comparison. Atomic replacement and a directory sync publish the result.
The new scan supplies the offsets for disk lookups, including defenses no
longer resident in RAM. Insufficient staging space or quota before
publication defers the rewrite. Other I/O or verification errors stop
startup. Process death can leave unreferenced staging files. This assumes
a local filesystem supporting atomic replacement and directory sync.

[Journal.lean](../../consensus/compiler/Journal.lean) models successive
restarts, appends and skipped or completed rewrites. For any final slot
at least as high as every disposal observation, filtering the resulting
file for obligations at that slot gives the same frames in the same
order as filtering an archive that never compacted. Total frame bytes
copied by successful rewrites plus final frame bytes are bounded by
initial bytes plus all appends. A third theorem proves the adjusted
slot implements the configured window formula above. The proofs use only
the standard three Lean axioms. The measured boundary and a counterexample
with a one-slot clock overstatement are `example`s checked by `decide`.
This models the policy. Nothing links it to the Rust journal, and it assumes faithful frame copying and excludes failed I/O
costs, reads, file headers and filesystem overhead.

The meter and court tests use two spacings. At 4,098 slots the first
file seals before the second answer. At 17 slots both answers share one
file. In both cases the second opening must reproduce its exact bytes
after the first expires, through its own final slot. One slot later
only an empty active header remains. Both meter epochs still verify.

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
scripts/check-worker-retention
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

## Restart and compaction measurements

On 16 December 2026 the private hbox worker test used two threads and
a 10 GiB memory limit. The Everyday80 meter proofs used synthetic
readings and the worker's small test ring. With a 17-slot gap the active
file went from 49,466 to 24,746 to 26 bytes. With a 4,098-slot gap,
the first sealed file expired separately and the active file went from
24,746 to 26 bytes. Replaying both meter proofs after all openings
expired took about 14 ms for each spacing. A loopback RPC test supplied
89,960 for finalized and 90,001 for confirmed. It also supplied a longer
window, a shorter window, disagreeing policies, reversed slot order and
the wrong program owner. No live RPC was used.

Both reviews of the clock change flagged reuse of an earlier successful
observation during a policy change. The worker now remembers only the
refresh time. The loopback test checks that the second call during
cooldown has no authority to expire records. The final RPC read and a
local replacement still do not form a transaction with the chain.

The ignored measurement appends 8,192 distinct two-row test frames,
alternating two issue slots. It permits only one resident entry and
then looks up an evicted opening by root. One run on memory-backed tmpfs gave
the following measurements. They include the first scan and index
reconstruction. They exclude startup of the rest of the worker.

| Reopen | Indexed roots | File bytes after open | Time |
|---|---:|---:|---:|
| Both cohorts live | 8,192 | 53,608,474 | 46.9 ms |
| First cohort expired, rewrite and readback | 4,096 | 26,804,250 | 82.0 ms |
| Same slot, no rewrite | 4,096 | 26,804,250 | 23.3 ms |

The scan keeps an extra 32-byte tag per frame and temporarily holds a
second set of metadata for the surviving frames of the segment being
rewritten. Staging needs up to half the original frame bytes plus a
header and filesystem overhead. This does not measure a cold disk or
the largest allowed frame. The final locked Cargo run passed 27 scoped
tests and the separately selected measurement. Its log is on hbox under
`/home/hbox/lanes/dww-meter.lgd5yVbd/release.log`.

Independent GLM and Kimi review raised storage exhaustion and the
distinction between the replay cache and the on-disk index. A simulated
full scratch device now leaves the previous file readable. A staged
tag disagreement stops replacement. Two live openings under the same
cache key remain retrievable by their distinct signed roots after
compaction and RAM eviction. Indexing just the final RAM entries would
lose that property. The per-record admission cap remains separate from
eviction of otherwise valid records. These checks exercise local
failure handling. They do not simulate power loss on the underlying
filesystem.

On both tmpfs and ext4, interrupting a scratch worker process during
staging left all 53,608,474 original bytes intact and one orphaned
temporary file. Interrupting after rename left the exact 26,804,250
expected bytes and no staging file. Repeat this Linux check in a private
checkout. Set TMPDIR to choose the scratch filesystem.

```sh
swarm-build cargo test -j2 --offline --locked -p dreggference-node --lib -- \
    --ignored defense_journal::cut:: --nocapture --test-threads=1
```

The [restarted watcher regression](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs)
also checks the actual handoff to the court. The original assertion
measured the final verdict after the silent challenger had used its
4,320-slot round. The worker now has its opening checked immediately at
slot 70,020, while the case moves to WaitingSelectCase. Only then does
the test wait out the challenger and verify exoneration. The control
without evidence still reaches WorkerTimeoutY.
