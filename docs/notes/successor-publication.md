# Choosing a successor across local controller restarts

Two policy-approved handoffs can spend the same paid prefix on different
workers. A buyer's private transfer record carries the information needed
to resume work. A separate [portal decision](../../panzk/crates/panzk-zkvm/src/anchor_powercall/publication.rs)
specifies which record may proceed. It discloses only the public kernel,
predecessor and winner digests to readers of the decision directory.

## Contract with the caller

* Enroll controllers with one fixed `vk_kernel` and one trusted, persistent
  directory. Use a filesystem supporting atomic hard links without
  replacement and directory synchronization. The service assumes that
  writes, rollback protection and retention are under the operator's control.
* Derive the 32-byte predecessor key from the application's domain,
  instance and independently accepted source boundary. It must be the
  same for all competing transfers. Bind the target in the winner digest.
* Verify eligibility, payment and live authority first. Save the private
  intent before publishing. Use `portal.publish_successor(dir, key, winner)`
  before retiring the donor or starting the successor. The publication
  itself consumes no funds and grants no permission to execute a job.
* `Published` and `Replay` identify the selected request. Reconcile existing
  effects in either case. On `Conflict { winner }` preserve the winner,
  refuse the losing request and recover through the selected intent.
  A storage failure can occur after the winning link. Retry the same
  request and check the durable decision before performing effects.
  `published_successor` looks up an existing decision without creating one.

## Ordering and recovery

The final file name commits to the kernel and source. The 136-byte record
contains `DRGSUCC1`, those two 32-byte values, the 32-byte winner and a
32-byte checksum. The checksum detects accidental damage. Writers with
directory access are trusted. Independent copies of this directory cannot
establish a common order.

The writer exclusively creates a staging file, writes and syncs the entire
record, then links it to the final name. Only one link succeeds. The writer
syncs the directory before acknowledging the choice. A racing reader also
syncs the directory before returning a winner, since it may have observed
the link before the writer finished. Interrupted staging names carry no
authority. A malformed final record is an error and cannot be overwritten
by a retry.

## Checks

```sh
DSIG_THREADS=2 cargo test --offline --locked -j2 -p panzk-zkvm --lib -- \
  --exact anchor_powercall::publication::tests::competing_successors --test-threads=1
```

A separate process-level run used 16 different predecessors. For eight,
two processes proposed different worker digests. For the other eight,
both proposed the same digest. After they exited, two fresh processes
per predecessor retried the original proposals. All 64 invocations
agreed with the durable choices, with exactly 16 files of 136 bytes each.
This exercised process replacement and concurrent publication on local
storage. It did not simulate device power loss.

For a SemVM account the [Lair](../../panzk/crates/panzk-zkvm/src/lair/journal.rs)
instead signs an Anchorcall consuming a predecessor nullifier and emitting
a checkpoint commitment. Its ordering authority is a live shared portal.
The local file decision above is for controllers that share storage and
need restartable ordering without that live nullifier accumulator.
