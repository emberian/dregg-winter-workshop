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
5. Retain the lease and funding index. From an authenticated bank,
   read its live, non-executable nullifier PDA under the pinned program.
   [ClosedLease::observe](../../dreggference/crates/dreggference-sdk/src/pool5_short.rs)
   checks the deployment scope, key, owner, bump, lease binding,
   position and outcome. No transaction log or sponsor is needed.
6. Use `locate` with a tree mirror and independently trusted current
   root of that pool. If just the close is missing from the mirror,
   `restore_tree` reconstructs it from the preceding tree and checked
   marker and requires the resulting root to match. A gap in unrelated
   appends still needs history. A known outcome can remain unspendable.
   Check ownership and each fresh output nullifier separately. Budget
   an ordinary private proof for every independent withdrawal.

### What survives the sponsor

Opcode 116 alone records the close in the reserved tail of the existing
152-byte pool nullifier. Bytes 145–146 are the opcode and version 1.
Byte 147 is the tick, with zero for a timeout. Bytes 148–151 hold the
first actual output index as a little-endian u32. Both outputs are
derived from lease, funding position and tick. Suppress zero amounts
before assigning consecutive positions. The program records the index
returned by insertion. A failed transaction rolls the marker and all
appends back together.

Ordinary and private close markers keep zero padding. A zero tail gives
no public split, even at expiry. `PoolNullifierRecord::unpack` still
reads the common spent prefix and ignores extensions. Its generic packer
clears padding, so retain the original bytes for claim recovery. The
existing transaction reader remains a control. Neither reader authenticates
a bank by itself.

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
The timeout owner also withdraws. Both branches rebuild the post-close
tree from the funded mirror and typed marker. The test cross-checks
against the old transaction reader and then drops both packets. Every
exit uses a fresh wallet instance and new sponsor key in the same live
test bank. A third fork deposits an identical candidate note before the
close. Only the authenticated first index distinguishes its placement.
An incomplete prefix refuses reconstruction. The test prints
close and exit costs separately. Registration, funding and deliberate
failures are outside the close cost.

## Typed marker and independent withdrawals on Persvati

The first 145 bytes agreed across the two same-slot forks. The new
seven bytes distinguished tick 5 from timeout and located the correct
outputs. Both branches rejected the other tree, unknown padding and
wrong marker keys or owners. Submitting both closes in one packet failed on
the second instruction and left the entire marker, pool and asset
vault unchanged. In both branches the owners ultimately withdrew all
12,000 units and the vault liability reached zero.

| Operation | Signed v1 packets | Signed bytes | Total CU | Peak CU | Signature fees |
|---|---:|---:|---:|---:|---:|
| Collect five ticks | 1 | 1,904 | 381,370 | 381,370 | 5,000 |
| Worker withdrawal | 75 | 287,323 | 30,608,950 | 1,080,307 | 375,000 |
| Buyer change withdrawal | 73 | 281,326 | 30,542,622 | 1,061,089 | 365,000 |
| Alternative timeout | 1 | 1,904 | 236,027 | 236,027 | 5,000 |
| Full buyer withdrawal after timeout | 74 | 282,184 | 30,519,916 | 1,069,278 | 370,000 |

The split and both private exits cost 149 packets and 61,532,942 CU.
The timeout and buyer exit cost 75 packets and 30,755,943 CU.
Each branch still requires just 1,422,400 lamports of permanent marker
rent. The exit packet counts include separate streaming verifier work.
The marker change by itself does not make a private proof cheaper.
The largest temporary exit stage locked 1,516,451,120 lamports.
The short close does not reserve future append capacity. If a partial
close needs two free positions, having just one cannot ensure collection.

## Earlier measurements before the typed close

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

## Independent checks on the new record

The GLM and Kimi review raised a useful distinction between locating a
note and counting it as spendable. `ClosedLease::spendable` now checks
ownership and requires an explicit absent marker at the selected bank.
The signed test reopens after each withdrawal. The notes are still in
the tree and the wallet refuses to credit them. Unknown marker status
also leaves the wallet without a spendable balance. A local marker
lookup avoids disclosing wallet interest to a remote reader.

The suspected single-output intermediate tick is excluded by the
constructor's positive unit price, 16-tick cap and checked total. The
reader nevertheless derives its output count from the same calculation
as the writer. Both timeout readers require the expiry slot. The
processor and SDK derive the same lease nullifier. This test exercises
depth 12 and 4 KiB v1 packets. The 1,904-byte public close exceeds
the legacy packet budget in the [Agave wallet run](solana-agave-wallet.md).
An already authorized worker can still lose to timeout at expiry.
