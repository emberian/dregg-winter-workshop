# Which decisions can move?

Five explorer readings, 15 December. One executable result, two
counterexamples, and a proposed acceptance criterion for the compiler.

## Recover three outcomes from one certified bank

In [Run10](frozen-bank.md), slot 12 already contained the bank hash for
slot 10 in its SlotHashes postimage. Agave 4.5.0 Bank::update_slot_hashes
inserts the parent slot and bank hash. Lean Client's RunReplay.slotHashesWith
implements the same bounded history. These entries are bank hashes, distinct
from block IDs and recent transaction blockhashes.

The [history transport](../../consensus/src/deployment.rs) removes the credit bank's
signature, bitmap, footer, BlockId and reported bank. Starting at the
independently enrolled local validator, [bank::recover](../../consensus/src/bank.rs)
checks the slot 12 certificate,
footer, complete signed difference, deployment and both expiry requests.
It checks the SlotHashes address, owner, length, count and descending
order and looks up slot 10. The resulting digest fixes the expected bank
for the old account opening. The old tick is checked inside the bank
equation. The historical Clock is compared with the bank's nanosecond
clock account. No independent old footer timestamp is claimed.

From the workshop root on hbox, follow the [bank replay prerequisites](frozen-bank.md).
For a receiver with an [approved ELF](../../consensus/research/deployment/README.md), run

```sh
RUN10_APPROVED=/path/to/approved.so scripts/check-consensus-wave bank
```

In the original December 15 measurement the gzip fell from 17,906 to
16,471 bytes. The Rust control prints its own sizes and timings.
All three 197-byte records
matched the two-certificate native receiver. A wrong tick, wrong parent
digest, mislabelled slot, injected bank field, wrong historical lookup
and future slot failed. The control uses the original evidence for
comparison only. No slot 11 witness is needed. The old account images
are still necessary. This is a bounded historical read under valid
execution, local enrollment and the signed-difference assumption.
A miss requires other evidence. It says nothing about continuous state,
authority to collect, or the cost of opening an opaque proof manifest.

## Two things an optimizer must preserve

1. [Continuation publication](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/publication.rs)
   and transfer contend for the same lease and paid prefix. Resolving
   the callback first and serializing only at collection is too late.
   Compare a shared publication directory with two copies after one
   paid tick. An exact retry should survive a crash. Competing uses
   require one decision before release. Distinct leases may still
   share a vault predecessor or append position. This is a proposed
   split-store test. Local exclusive publication is not replicated consensus.
2. [Tab read footprints](../../panzk/lean/PanZk/Bushel/Footprint.lean)
   are about the fields written. Expiry can close two tabs with identical
   grace, expiry, closed and payer fields. With budget 10 and settled
   values 2 and 7, [tabStep](../../panzk/lean/PanZk/Bushel/Examples.lean)
   returns deltas of −8 and −3 in the respective asset. The theorem
   about writes need not change. A compiler must separately account for
   return values, asset, refusal and subsequent usable state.

Use [ActionCut.Exact](ActionCut.lean) as the starting contract. Test
a proposed reordering against each labeled response, observable
intermediate reads and projected successor, including refusal. A reusable
proof cannot allocate another [single-use right](authority-plans.md).

## Calculate the capital needed to leave

In the [Agave wallet run](solana-agave-wallet.md), two roles finished
profitable but each began with 10 million lamports of working capital.
A stage held 1,548,941,040 lamports of rent. Compute a minimum starting
balance per role at each failure point, counting locked rent as unavailable,
charging outstanding retries and excluding transitions without surviving
authority. Under fixed fee and retry bounds, remove the original writer,
try the predicted minimum and one lamport less, then race two closers
against one reserve. A path that needs unavailable state, an absent
signer or unbounded retries must say so. This test remains open.
