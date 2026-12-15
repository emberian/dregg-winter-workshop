# A public close between private Pool5 spends

For a small service tab, the buyer and worker can agree **before funding**
to make the close public. They opt in by creating a new typed note.
Opcode 116 exposes the asset, amount, funding position, expiry, tick count,
both owner roots and both output openings. A sponsor can submit either
authorized outcome without a spend key. Use [private PayWord](solana-payword-rpc.md)
when disclosure is unacceptable. An existing private channel cannot switch
to this path.

## What each person keeps

1. Agree on the deployment, asset, price, capacity of 1–16 ticks, expiry,
   two fresh owner roots and a fresh salt. The buyer makes a fresh PayWord
   chain and a separate timeout secret. The worker keeps its own independent
   seed. It sends a 32-byte Merkle root committing a separate authorization
   for each possible final tick. The buyer supplies a timeout commitment.
2. Both derive the same [funding note](../../dreggference/crates/dreggference-wire/src/pool5_short.rs).
   The buyer funds exactly capacity times price. Before serving, the worker
   must authenticate the deployment, reserved asset, backing, terms, live
   slot, inclusion and unspent marker for the actual position. Verify each
   cumulative PayWord. Never fund a duplicate lock. Markers distinguish
   positions, but a disclosed authorization can apply to every copy.
3. Stop service and persist the final tick before releasing the worker's
   opening for that tick. The buyer knows **every** PayWord, so a PayWord
   alone would let it close early. The worker's opening prevents that.
   Releasing two openings lets the first successful submission choose.
   Keep the worker seed until recovery is complete. A lost seed can
   strand earnings. The buyer needs the timeout secret for recovery.
4. The [program](../../dreggference/crates/dreggference-program/src/coreceipt_flash/pool5_short.rs)
   verifies the funded lock and either the exact positive tick or the
   buyer timeout opening from expiry onward. It burns one position-specific
   nullifier and appends each positive standard note, worker first.
   Liability stays in the vault. A stale path can be refreshed without
   new authorization. Submission itself provides no reservation.
5. Authenticate successful execution, the first appended index and the
   corresponding tree. The [SDK](../../dreggference/crates/dreggference-sdk/src/pool5_short.rs)
   reconstructs the outputs from the public instruction and checks their
   actual placement. A wallet still needs its spending credential, the
   deployment and lease information, public history and a fresh check
   of its own output nullifier. Budget ordinary private proofs for exits.

The typed lock uses a distinct nonzero application tag and a separate
hash domain for its owner. Standard [Spend](../../panzk/lean/PanZk/Authmesh/Pool5SpendSlabEmit.lean)
and [JoinSplit](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit.rs)
require zero tags for real inputs. Consolidation enforces that rule too.
The private PayWord and CoReceipt handlers require their own constructions.
Separation assumes binding hashes and correct verifier keys and circuits
for every enabled input route. This experiment does not establish remote
finality, deliver work fairly or guarantee a worker's priority at expiry.

## Local signed experiment

With fresh application and verifier SBF binaries, run

```sh
DSIG_THREADS=2 cargo test --locked --offline -j2 -p dreggference-sdk \
  --test pool5_payword102_and_relayer_litesvm -- short_close_d12 \
  --ignored --nocapture --test-threads=1
```

The [fixture](../../dreggference/crates/dreggference-sdk/tests/support/pool5_short.rs)
uses Token-2022, depth 12, synthetic PRFs and a local 4 KiB signed v1
packet limit. Each close carries a 1,621-byte body and one opcode byte.
The test races two outcomes from the same snapshot at slot 500. If
the worker wins, five earned ticks pay 5,000 and return 7,000. Fresh
wallets independently withdraw both. If timeout wins, the buyer gets
a 12,000 note and the worker gets nothing despite holding a valid tick.
The timeout branch checks recovery without withdrawing. The test prints
close and exit costs separately. Registration, funding and deliberate
failures are outside the close cost.

## Measured in the combined local run

| Operation | Signed v1 packets | Signed bytes | Total CU | Peak CU | Signature fees |
|---|---:|---:|---:|---:|---:|
| Collect five ticks | 1 | 1,904 | 378,297 | 378,297 | 5,000 |
| Alternative timeout | 1 | 1,904 | 232,960 | 232,960 | 5,000 |
| Worker withdrawal | 83 | 292,670 | 30,681,188 | 1,086,452 | 415,000 |
| Buyer withdrawal | 81 | 284,745 | 30,523,174 | 1,065,870 | 405,000 |

The public collection and both private exits used 165 packets and
61,582,659 CU. The 1,422,400-lamport close marker remains. Both
terminal choices fit one packet without a proof stage or key lookup.
The subsequent exits required the banked D12 verifier. A rerun can
change PDA bump costs, proof bytes and packet counts.
