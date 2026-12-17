# A payment fork under Lair policy

[Direct endpoint recursion](endpoint-recursion.md) is now available under a separate transparent registration. This page records the hiding comparison and native controls.

15 December 2026 · [Proof log](proof-log.md) · [Lean results](journal-checkpoint.md)

The [SemVM journal](semvm-journal.md) accepts an ordered list of successful
statements. An [endpoint receiver](../../panzk/crates/panzk-zkvm/src/fp_checkpoint.rs)
checks a stronger request. It reconstructs the statement for each operation
from the current application state and the proposed successor, verifies the
new leaf, and advances a temporary cursor. A [Lair](../../panzk/crates/panzk-zkvm/src/lair/journal.rs)
can publish that checked change through an Anchorcall.

## The decision

In the [test](../../panzk/crates/panzk-zkvm/src/lair/tests/journal.rs) the
receiver admits two plans from one account. Each transfer pays a unit fee.

| Plan | Payer | Recipient | Fees | Journal entries |
|---|---|---|---|---:|
| First pay 17 | 100 → 82 | 0 → 17 | 0 → 1 | 1 |
| Then pay 23 | 82 → 58 | 17 → 40 | 1 → 2 | 2 total |
| Alternatively pay both in one call | 100 → 58 | 0 → 40 | 0 → 2 | 1 |

The alternatives end at the **same account root**. A client that asked
for two separate operations can distinguish them by head. Checking the
two individual proofs as one suffix produces the same pin as stopping
and resuming between them. The one-call proof produces a different pin.

The application selects the entry, arguments, fuel in and out, and
return value. For this book, success returns a pointer to a hash of
both account roots in order. The receiver reconstructs that hash with
the book's effective sponge. SemVM's pre-root field alone authenticates
a fallback on failure. An application using a different convention
needs its own interpretation.

## What is retained and what is published

* The registration binds application domain, genesis state, native
  profile or recursive budget, book digest, effective sponge and channel
  topology. The application must independently authorize operations.
  Anyone can propose a proof. Only local code holding the registered
  program and invocation can obtain a checked suffix by verification.
* A checkpoint image is 68 bytes, consisting of the 36-byte ordered
  statement head and 32-byte state. At genesis the head is all zero.
  Recovery checks a separately retained 32-byte pin over registration
  and image. Loading that pin from the same untrusted image would make
  freshness circular.
* Native verification of new leaves can happen before exclusive access.
  Commit compares the live pin again. The portal pins a kernel derived
  from the registration, Lair, principal and signer. An Anchorcall burns
  one eternal nullifier derived from the prior pin and commits the new
  pin. The frame authorizes no asset deltas. Signing precedes mutation.
  An observer with the prior latch tip, registered key, kernel and
  observed roots can verify which change the Lair signed.
* The first signature failure left the latch, checkpoint and portal
  roots unchanged. A different signer was refused. After success the
  test dropped and restored the application receiver. Stale preparations
  failed the pin comparison. Even a second receiver still at genesis
  could not publish the sibling to the same live portal. The portal
  had already consumed that predecessor. A changed checkpoint, stale
  image, altered sponge and wrong payment request were refused.

This run retained the Lair and portal in memory. No crash-atomic storage
of all three components or external token redemption is implied. The
market's [durable successor decision](successor-publication.md) addresses
a separate local ordering problem for controller replicas with shared
storage. Reuse of a [theorem export](theorem-parents.md) has no such
one-use restriction. Payment for that theorem is a separate operation.

## Construction under measurement

Keep the application relation, ordered head and receiver comparison
fixed while changing the guest. The current reference uses the payment
book with Keccak, positional call specialization, uniform binary PCS,
the registered q21/188 leaf schedules and a q29/188 predecessor route.
The [registration](../../panzk/crates/panzk-zkvm/tests/sem_payment/registration.json)
records both reference grammars from the single and paired payments.
SHA-256 pins the emitted books and four opening plans for replay.
These file checks are experiment controls. They do not replace SemVM
transcript commitments or supply a proof of the Rust implementation.

| Local run | First leaf B | Second leaf B | One paired leaf B | First parent B | Second parent B |
|---|---:|---:|---:|---:|---:|
| Everyday80 native | 148,320 | 147,872 | 149,544 | — | — |
| Qrom148 recursive comparison | 161,104 | 161,184 | 161,368 | 1,167,696 | 1,795,952 |

Proof lengths vary with randomness. Parent sizes include matrix groups.
They exclude the 6,172,356-byte registered verifier book, leaf book,
opening plans, retained state, and Lair records. The second parent checked
both child PCS suffixes in the guest. Its opening alone was 631,176 bytes.
The 18,618,407 committed data words and 28,665 coprocessor slots plus
62 batch slots select q31. Compare with the 27,539 masks for the earlier
journal that deliberately recorded two siblings. Entry and argument
selection matter even under the same verifier registration.

Wrapping the second step spent 4.84 ms on host preflight, 83.94 ms on
child checks and recording, and 2.43 ms on matrix preparation and folds.
The guest took 271 ms to execute and parent proving took 19.77 seconds.
The append recorded zero native child PCS suffix checks. **The effect
path independently verified the new leaf natively** before allowing
publication. The recursive comparison checked the parent against the
same computed head and refused a different head or earlier receipt.
It cannot itself issue a checked suffix.

## Before a parent can replace native checks

1. Recover the local child rule from the concrete guest. Bind all
   matrix sources, sparse coefficients, hidden equations and transcript
   offsets to the opened computation. The [checkpoint theorems](journal-checkpoint.md)
   explicitly expose failure and collision alternatives. The payment
   arithmetic proof still needs the heap reads and hash interpretation.
2. Specify a closed set of admissible successor shapes under a single
   registration. This measured parent needs q31 for another append.
   The pinned experiment consumes q29 only. The count budget alone
   cannot imply capacity.
3. Define the observer's joint view. Include leaf and parent transcripts,
   shared openings, reuse across siblings, public sizes, active programs,
   statement heads, checkpoint pins and signed publications. Distinguish
   what the issuer, Lair, portal and external observer each receive.
   The public fixture has known account inputs. No joint hiding result
   follows from its success.

## Replay

Use a full-featured library test executable and the warm Lean emitter.
The default native case uses Everyday80. The comparison explicitly
uses the stronger recursive budget. Both operate on local test inputs.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
D=$(mktemp -d)
(cd panzk/lean && lake build panzk-fp-pcs-emit)
cargo test --locked -j2 -p panzk-zkvm --lib --no-run
# Set TEST_BINARY to the "unittests src/lib.rs" executable printed by Cargo.
# Write each of the two "grammars" in tests/sem_payment/registration.json to
# its own file, one entry per line, then emit the registry:
panzk/lean/.lake/build/bin/panzk-fp-pcs-emit --positional --journal "$D/registry" "$D/grammar0,$D/grammar1" 29/188
shasum -a 256 "$D"/registry/* panzk/crates/panzk-zkvm/tests/sem_payment/payment.sembook
"$TEST_BINARY" --exact lair::tests::journal::payment_fork_and_resume --nocapture --test-threads=1
DWW_FP_PCS_INLINE="$D/registry" "$TEST_BINARY" --ignored --exact \
  lair::tests::journal::recursive_payment_fork_and_resume --nocapture --test-threads=1
```

The digests must equal `leaf_sha256` and `registry_sha256` in
[registration.json](../../panzk/crates/panzk-zkvm/tests/sem_payment/registration.json)
before any proof is trusted. The recursive run prints
`host_openings=0 guest_openings=1` and then `=2`. The measured build linked the full test source directly with rustc
at optimization level one against the scoped Cargo test dependencies.
