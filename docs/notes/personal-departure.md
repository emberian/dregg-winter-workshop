# Returning to a machine with unfinished work

15 December 2026 · personal · persvati · private test identities

**Decision.** Give the machine a continuing signed index. Leave the power
to move value with each child. A successor may finish an already chosen
outbound message. A service watcher may request collection. Neither gets
the owner's keys or the other role's authority.

## Try it

Run [check-personal-continuation](../../scripts/check-personal-continuation)
with the [local prerequisites](personal-continuation.md#reproduce). It prints
a private run directory. Use the same Cargo environment for subsequent
[reads](../../scripts/return-personal).

```sh
export CARGO_PROFILE_TEST_DEBUG=0 CARGO_PROFILE_TEST_OPT_LEVEL=0
swarm-build scripts/check-personal-continuation
swarm-build scripts/return-personal "$RUN"
swarm-build scripts/return-personal "$RUN/refund"
```

Set `RUN` to the directory printed by the first command. The reader uses
the SDK test executable, test custody and the saved local records. It
rechecks the evidence without submitting transactions. Keep the directory
private. This is a workshop reader for these fixtures.

The paid run shows the solver payment and the destination opening. It
reconciles three PayWord ticks against a signed collection request, a
verified proof and both wallet outputs. The refund run shows the maker
refund beside a still-open service. Six service units earned are not six
units received. A spent marker alone cannot identify the payout, and a
note path at insertion cannot establish current spendability.

## The departure cut

* The [parent Book](../../panzk/crates/panzk-zkvm/src/lair/obligations.rs)
  admits a live service and a signed SOL order under one parent identity.
  The second child finishes first. A stale parent snapshot must catch up.
  The executor reserves the next event before signing it, independently
  of which child is ready. At most 1,024 children fit in the current
  bounded snapshot. Completion capacity is reserved at admission.
* The [finish gate](../../dreggference/crates/dreggference-sdk/src/personal/finish.rs)
  checks an owner mandate issued before funding, an exact object grant
  with zero budget, the current slot lineage, the trusted grant clock and
  head, and a fresh holder process's signature over the selected draft.
  The holder starts in a separate directory with a cleared environment.
  It reads a versioned public enrollment and receives a 40-byte challenge
  on stdin. The holder needs its own test signing key, no archive path or
  controller credential. This process separation is not an OS sandbox.
  The executor stays in the controller. Only that draft can be resumed.
  The result has already been decided at the bank. The capability cannot
  change the payout, replace evidence or originate another order.
* [MachineImage](../../dreggference/crates/dreggference-sdk/src/personal/recovery.rs)
  seals payment bodies and controller data with DRGAOPN2 and then encodes
  two data shards and one parity shard. Reed–Solomon gives availability.
  The independently retained digest binds the manifest and current context.
  The harness removes a store, moves private bodies offline, and supplies
  a new process only the protected key and digest on stdin alongside the
  surviving files and trusted pins. It compares every recovered byte.
  Earlier shards fail after the signing decision becomes terminal.
* [ReturnView](../../dreggference/crates/dreggference-sdk/src/personal/view.rs)
  reopens a disposable controller. It checks the payment terminal, full
  service ledger including spent markers, grant checkpoint and encrypted
  watch. A change between head reads aborts the projection. The reported
  era and slot are explicit. The caller must supply fresh, authenticated
  heads. There is no atomic transaction across these two ledgers.
* The [worker](../../dreggference/crates/dreggference-sdk/tests/support/personal_view.rs)
  recovers its own encrypted 108-byte voucher. The watcher cannot open it.
  A later reader replays the Everyday80 D12 proof, observes the input
  nullifier consumed and confirms unspent output notes of six and four.
  Original grants can expire before reconciliation. The Lair records the
  verified terminal digest only after checking the child evidence.

## Evidence

One unoptimized integrated run took 8.43 s after compilation. The
5,000,000 test lamports went to a previously unknown solver with a zero
balance and were transferred onward once. A separate funded order returned
its principal to the maker. The Osaka note was 100 wei at position 5.
The service used a private ChainShieldedPool, separate from LiteSVM. The
payer deposited ten units. The service proof used 261,002 bytes.

| Cut in paid run | Private bytes restored | Each of two surviving shards |
|---|---:|---:|
| Selected message, lost signature | 40,904 | 20,609 |
| Payment terminal, service pending | 45,776 | 23,047 |
| Service paid before acknowledgement | 331,000 | 165,669 |

Sizes exclude trusted publications, pins, signer and key custody, bank
state and offline controls. Recovery bundles are limited to 1 MiB. Both
reader invocations preserved all 265 file names and SHA-256 digests. The
completed read took 0.26 s and the pending read 0.05 s, excluding Cargo.
The ledger and proof are rechecked on every read. No cache is presumed.

## What the evidence does not buy

The [caretaker example in Robust Composition, §9.3](https://papers.agoric.com/assets/pdf/papers/robust-composition.pdf)
motivates keeping the powerful object behind a revocable interface.
[SUNDR](https://pdos.csail.mit.edu/6.824/papers/li-sundr.pdf) highlights
the distinction between detecting forks after comparing histories and
preventing a fork. We require one surviving publication service. Losing
the private controller files is covered. Losing every authoritative head,
forking the publication service, losing the recovery key or losing two
stores is not. Neither threshold key custody nor signer rotation is
implemented. The test uses independent directories and processes on
one host, deterministic fixture credentials and an ephemeral custodian.
It is not a remote disaster recovery service.

Independent reviews prompted the protected clock and grant lock, cold
restoration of the service files as well as the payment, and explicit
proof and input-nullifier checks. A conflicting publication cannot return
the losing candidate as a winner. The parent test exercises interrupted
signing, catch-up, unauthorized completion, conflicting results and
tampered history. All grant writers must share the authority lock. A busy lock fails
the update explicitly. The caller must retry. No remote signer timeout
or guarantee of writer fairness has been established.
A distributed service would need the same serialization guarantee.
The service fixture assumes a single writer and a test MAC grant host.
Neither its outputs nor the local Anvil and LiteSVM checkpoints are public
chain finality.
