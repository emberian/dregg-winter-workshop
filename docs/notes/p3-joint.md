# Sixteen independent private transfers sharing one wiring check

Sixteen fresh Chrome wallets proved payments against the same funded vault
root. On local Osaka Anvil each paid 200 test wei into a distinct recipient's
note. All sixteen recipients reopened their own wallets, found the notes
using retained invoices and public vault history, and withdrew to separate
addresses. The original senders had closed. The final vault had zero wei,
and every recipient address gained 200 wei.

**The rate-8 run averaged 7,892,286 gas per transfer and 7,931,956 per
withdrawal.** The combined cost was 15,824,242 gas per payment through exit.
The transfer and withdrawal phases each include a separate wiring certificate,
every individual proof decision and vault effect, and one root publication.
The original per-payment proof still travels in full. This is a shared
calculation across independent payments, with no challenge period.

## Same proof bytes, two execution routes

The [test](../../dreggference/web/scripts/p3-batch-wallet.mjs) takes a local
chain snapshot at the start of each phase, settles the exact packets by
the direct method and publishes the root. It restores the snapshot before
using the same packets through the shared route. Each comparison includes
root publication on both branches.

| Wallets | Log inverse rate | Shared transfer mean | Shared withdrawal mean | Shared total through all exits | Direct total through all exits |
|---:|---:|---:|---:|---:|---:|
| 8 | 5 | 9,456,934 | 9,500,042 | 151,655,809 | 207,781,257 |
| 8 | 8 | 8,182,218 | 8,228,058 | 131,282,205 | 187,407,173 |
| 16 | 8 | 7,892,286 | 7,931,956 | 253,187,872 | 374,596,474 |

One-time setup, funding, the initial deposit publication and snapshot
controls are excluded. The [record](p3-joint.json) lists their available
costs separately. At width 16 the sixteen verifier deployments consumed
42,132,409 gas, excluding vault deployment. The largest runtime remained
the fixed 24,002-byte ordinary program table.

| Width 16 phase | Certificate | Sum of row transactions | Publication | Total |
|---|---:|---:|---:|---:|
| Payments | 13,518,063 | 112,686,808 | 71,711 | 126,276,582 |
| Exits | 13,522,215 | 113,317,358 | 71,717 | 126,911,290 |

A phase has 18 transactions. Each certificate is 30,336 bytes and fits
under the Osaka gas cap. Every row is separately executable. A payment
transaction after certification cost between 7,030,344 and 7,081,213 gas.
The 8M target is met on average after sharing the certificate. An isolated
user can still pay the full direct bill without waiting for a cohort.
If most users take the direct path after a relay has paid for a certificate,
the relay's outlay is sunk. The measured savings assume all rows complete.
There is no compensation or profitability guarantee.

## What gets shared

The [previous experiment](p3-batch-axis.md) tested only the ordinary
wiring polynomial on supplied coordinates. Both the ordinary gates and
regular Keccak gates contribute an offset and a matrix weight at the same
child point. Their contributions add in the binary field. The new relay
traces the reference regular map into the ordinary program's arithmetic
graph. It emits 8,704 XOR/product instructions and checks a symbolic
degree ceiling of 46. The [Lean terminal](../../dreggference/lean/Dreggference/Evm/P3NativeRegular.lean)
uses the optimized regular formulas and the packed ordinary evaluator on
one common folded vector.

The [relay](../../dreggference/scripts/p3_joint.py) needs only the 352-byte
statement and 2,840-byte prefix of each proof. It replays the child's own
Fiat–Shamir transcript under the profile key to derive 46 coordinates.
Every 1,520-byte row contains those coordinates, the public statement and
two claimed answers. All ordered rows, the graph digest, count and domain
are bound before scalarization and row weighting. For each child-index bit
the [prover](../../dreggference/scripts/p3_batch_axis.rs) sends 47 packed
coefficients. The [axis contract](../../dreggference/lean/Dreggference/Evm/P3BatchAxis.lean)
performs the 44 statement projections separately at each child's own
point, folds the 90 field inputs and scalarized answers, and checks the
terminal polynomial identity. No two child transcripts need common coins.

The width-8 rate-5 archive uses the Rust relay from prefix to certificate.
The cold process including graph construction took 559 ms for the transfers
and 535 ms for the exits. The Rust computation itself took about 11 ms.
The rate-8 runs used the same sumcheck prover with Python prefix replay and
leaf evaluation before the native relay was completed. A separate comparison
matched all 16,672 certificate bytes on the same eight public browser packets.
No timing for cold native width 16 is inferred from the rate-8 run.

## What the chain still enforces for every row

After the axis decision, the [wiring book](../../dreggference/lean/Dreggference/Evm/P3WiringBook.lean)
records the root of each consecutive group of eight checked rows. Width
16 writes two roots in one transaction. Fixed subtrees keep the opening
at 192 bytes for either width. Two answers, a local index and three siblings
are inserted after the prefix of the original packet. Each leaf hashes the
full 1,520-byte row, and each branch hashes two 32-byte digests.

A [replacement relay](../../dreggference/web/scripts/p3-batch-wallet.mjs)
reads the publication input by transaction hash, reconstructs both roots and
every opening, and submits the individual calls from a different account.
It still needs the public child packets. The book cannot reconstruct missing
PCS proofs or lost invoice data. The experiment retained the original public
packets outside the publishing role. The payments are grouped publicly,
exposing the same public statements as the direct route before their spends.
A relay must have user authorization to publish them.

[The AIR](../../dreggference/lean/Dreggference/Evm/P3NativeAir.lean)
reconstructs each exact lookup key from its statement and transcript.
The answers enter the same masked terminal equation as a direct calculation.
The [router](../../dreggference/lean/Dreggference/Evm/NativePayment.lean)
then checks the entire original PCS tail, including the tensor, folded
ring, query paths and terminal equations. Only the vault can use the
resulting transient authorization, for its own spending digest. Scope,
canonical fields, historical roots, nullifiers, liability and the asset
transfer remain live checks. RFQ memos stay on the existing atomic route.

A book entry is a reusable arithmetic fact. It supplies no reservation,
spending right, effect order, or assertion that a particular proof will
complete. Publishing a certificate alone leaves the committed leaf count
and reserves unchanged. In a separate branch after publication a wallet
used the direct method. Its shared attempt then reverted, and all other
rows completed. The same test ran for withdrawals. Checking both nullifiers
early reduced the failed spend to the calldata floor, 2,393,280 gas on
the width-16 transfer and 2,404,830 for the withdrawal. Direct and shared
replays were refused. Altered answers, indices, paths, statement-to-row
associations, sumcheck coefficients, child prefixes and PCS tails were also
refused. The book does not expire. Each group of eight adds a persistent
storage slot, and a new valid certificate can include stale work.

## Proof boundary and the bigger opportunity

[The interactive bound](../../dreggference/lean/Dreggference/Evm/P3BatchSound.lean)
counts accepting transcripts when at least one of the two answers on some
row is wrong. It allows adaptive polynomial messages. For a nonrepeating
challenge set S with independent uniform draws and k child-index bits, the
bound is (1 + 47k) / |S|. This gives 142 / |S| and 189 / |S| at the two
widths. The theorem assumes the residual restrictions have degree at most
46 and uses the true terminal function. It does not mechanically connect
the symbolic trace to the optimized evaluators, the Merkle binding, or the
actual Keccak Fiat–Shamir transcript. The Jaune compilation theorems concern
execution of the emitted programs. The [direct proof's open questions](direct-p3-jaune.md)
about composition, privacy and quantum accounting still apply. This remains
DirectP3Lab, with synthetic credentials and invoices.

The width-16 certificate costs about 845k gas per transfer. Even a free
certificate leaves roughly 7.04M gas per row before publication in this
layout. For a deeper reduction, the most consequential change would be
to compress the authenticated opening work and its data. It must preserve
the independently checkable statement and the direct exit. The parallel
[recursive receipt experiment](receipt-parts.md) measured a different
SemVM relation, with public data delivery on Osaka and a cold native
decision. It cannot replace the private vault verifier.

## Reproduce

Use the same folded wallet prerequisites as the [direct payment](direct-p3-payment.md).
DEPS is the native Plonky3 release/deps directory, and WASM the corresponding
absolute folded rate-8 wallet file. The example starts local Osaka Anvil.
The archive checks totals, calldata floors, deployment and transaction limits.
It does not rerun the proofs.

```sh
scripts/check-direct-p3-payment --archive --batch
scripts/check-direct-p3-payment --archive --batch --width 16 --target 8000000
scripts/check-direct-p3-payment --batch --rate 8 --width 16 --wasm "$WASM" --axis-deps "$DEPS"
```
