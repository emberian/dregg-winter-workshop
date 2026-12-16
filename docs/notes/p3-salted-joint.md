# Salted shared payments with independent recovery

The two-thread S03 wallet and the Lean-generated direct payment verifier
now support shared wiring on local Osaka Anvil. In the 16-wallet run
the complete transfer and recipient withdrawal cost **15,714,539 gas per
wallet**, saving 30.5% against the same proofs submitted directly.
Both phases include the certificate and one root publication. Each receiver
reopened with its own test credential and the public history, discovered
the note, withdrew 200 test wei to its own address, and found zero remaining
spendable notes on a fresh scan. The vault ended empty.

| Rate | Wallets | Phase | Certificate gas | Mean shared gas | Mean solo gas | Median proving | Max Wasm | Extra attempts |
|---:|---:|---|---:|---:|---:|---:|---:|---:|
| 5 | 8 | Transfer | 8,471,344 | 9,362,778 | 12,549,358 | 1.50 s | 34.94 MiB | 0 |
| 5 | 8 | Exit | 8,473,396 | 9,408,571 | 12,594,885 | 1.49 s | 34.94 MiB | 0 |
| 8 | 16 | Transfer | 12,761,695 | 7,837,947 | 11,285,839 | 8.95 s | 41.44 MiB | 0 |
| 8 | 16 | Exit | 12,765,727 | 7,876,591 | 11,324,220 | 8.83 s | 41.88 MiB | 0 |

[Full local receipts](p3-salted-joint.json) include exact totals, limits,
proof sizes, deployment gas for the verifier, funding and per-wallet
timings. The mean gas figures exclude deployment, deposits and their
initial publication. The proof times include any local retry. They omit
wallet startup and scanning. The runs used synthetic accounts and
overlapped other workshop workloads.

At width 16 the average transfer row cost 7,035,859 gas. The
certificate and root publication added 802,088 gas per payment.
The earlier runs at revision 793b9ed5b averaged 8,086,517 and 8,127,496
gas respectively. All proofs completed on the first attempt in this
sample. The earlier sample included one local rank retry.

## The distance to 5M

The Lean field multiplier shares its cubic reduction with the row
fold. It consumes terms at their last use and applies a fixed GF32
multiplier across the three interleaved planes together. The high
25 bytes of overflow after multiplying by X^25 have degree at most
24. The modulus reduces X^32 to X^7 + X^3 + X^2 + 1, so shifted XORs
suffice in a single pass. A comparison against per-plane modular
multiplication matched all 256 basis vectors and 10,000 mixed inputs.
Four earlier folded browser openings passed on the same bytes. The
rate-8 transfer opening alone fell from 6,110,493 to 5,953,057 gas.

For independent transfers the remaining gap is about 2.84M per wallet.
Even making the entire shared certificate free leaves over 7M. At
the new prices the earlier rate-8 opening alone spent 1.64M on ring
conversion, 1.60M on folding and 1.13M on the terminal constraints.
A new joint opening would have to authenticate the inputs to all these
calculations while keeping a direct exit. The standalone opening bill
already includes calldata, so it cannot be added to the spend bill.

## Two recipients and a separate change wallet

[Eight local rate-5 senders](p3-change-joint.json) each spent two 100-wei
inputs on two recipients (80 and 70 wei) plus 50 wei of change. The
third slot used a separate test credential controlled by the sender.
The harness retains this credential explicitly. It does not derive a
chain of new change keys from one passkey. Fresh encryption randomness
and a new wallet credential serve different purposes.

| Paid work | Group gas | Cumulative gas per external payment |
|---|---:|---:|
| Eight sends to 16 people | 74,904,826 | 4,681,552 |
| First eight recipients withdraw | 75,223,987 | 9,383,051 |
| Other eight recipients withdraw | 75,227,676 | 14,084,781 |
| All eight senders withdraw change | 75,206,721 | 18,785,201 |

The group pays a certificate and publication in each phase. The same
send proofs cost 100,397,334 gas directly, or 6,274,833 per external
payment. Change never counts as a payment. The 5M target is met on
average at send time for this shape. Exits are separate full proofs.
Each of the 24 wallets independently scanned one owned note and later
found it spent. The vault ended empty. The rate-5 fixture omits the
optional rank check. To inspect the recorded choices, open
`/flows/#payments/salted-8` and select “Pay two people and keep change”.

## Three recipients and a prepared exit

A sender who needs no change can use the three output slots for
separate recipients. [Two local runs](p3-split-delivery.json) paid
80, 70 and 50 test wei from two 100-wei inputs. At rate 8 the single
payment and root publication cost 11,383,246 gas, or 3,794,415 per
recipient. The full run through three separate exits and their
publications cost 45,606,936 gas. At rate 5 the corresponding figures
were 12,648,860 and 50,615,117 gas. Each sender still pays for a full
proof. The amortization requires one payer with the right input total.

Each recipient recovered its note and prepared a withdrawal against
the same published root. All wallets closed. Three different fee
accounts submitted the authorized bytes after zero, one and two root
changes. Each destination received the exact payout in the spend
transaction before the next publication. Replay failed and fresh
scans returned no spendable notes. The rate-8 preparation took
8.76–8.91 s per recipient. Submission to the local automining Anvil
receipt took 23–44 ms, excluding network inclusion and finality.
The spend itself still took 11.31–11.35M gas. The local fixture keeps
prepared bytes in memory. A holder can trigger the fixed payout at
any time while valid. A wallet needs a separate release policy if
the timing must stay under its control.

[PreparedExit.oneStep](PreparedExit.lean) proves preservation of known
membership, unused nullifiers and sufficient liability across any finite
sequence of publications and disjoint withdrawals leaving the necessary
liability. In that model one pay step credits the recipient, decreases
liability and precludes replay. The model assumes a valid fixed packet,
an accepting destination, backing, capacity, gas and inclusion. It does
not establish a time bound, implementation refinement or a reservation.
The corresponding guards and payout are in
[DreggFiVault](../../dreggference/lean/Dreggference/Evm/DreggFiVault.lean).

The local workbench at `/flows/#payments/salted-16` shows individual
receipts and the separate three-recipient run. Its relay replay keeps
manual budgets across branch changes and offers a withdrawal step after
publication. GLM suggested preserving that budget and showing the
equal sponsor share. The requested Kimi pass produced no report.

## What each transaction establishes

Each browser draws a fresh mask and salts, binds the same 352-byte
payment statement as the solo route and publishes a 6,386-byte encrypted
memo with its spend. A relay needs only each statement and 2,840 bytes
of public proof prefix to produce the shared certificate. It replays
the S03 tagged transcript, then proves the two public wiring values
per row. A published root covers eight rows, each consisting of
1,456 bytes of inputs and 64 bytes of answers.

The book certifies public arithmetic. A replacement submitter reconstructs
the 192-byte lookup from the published certificate. It still needs each
wallet's remaining proof and memo. The router reconstructs the lookup
inputs, verifies the outer equation and entire salted opening, and
applies the vault's live checks. Anyone holding an authorized packet
can use the direct route without waiting for other wallets. Grouping
reveals which public payments shared a certificate.

On a snapshot branch the first row settles directly after publication.
Its stale shared attempt costs the calldata floor. Every other row
finishes. The test also exercises the previous envelope, mismatched memo,
changed salt in each tree, changed book answers and changed proof bytes.
A separate N01 replay checks the earlier route.

## Evidence and limits

Rate 8 uses the [fixed-tape disclosure screen](p3-salted-simulation.md).
Rate 5 omits it. The fixture permits at most three attempts on a specific
local rank refusal, preserving the spend and memo and drawing new proof
entropy. Other failures stop the run. This harness choice leaves timing
and error disclosure outside the conditional theorem. General privacy,
independent access to historical chain data, and compression of each
row's remaining opening are open.

The offline [sponsor model](p3-sponsor.md) now reads the S03 receipts
and checks the per-call signing limits. Its prepaid mode assumes a
settled advance for one phase. It supplies no payment collection or
reimbursement contract.

The GLM review prompted a check of book indexing and freshness.
The leaf hash covers all 1,520 bytes. The index selects the path
directions. The separate trade stage calls the default freshness
check on both pairs of nullifiers. Kimi's review prompted the
[ordered-attempt model](p3-salted-simulation.md) and stronger
[receiver decision checks](receipt-terminal.md).

## Replay

Use the [threaded build](p3-salted-delivery.md) dependency target and the
native Plonky3 release dependency directory. The first command checks
both archived bills offline. The other checks use local fixtures only.

```sh
scripts/check-direct-p3-payment --batch --delivery --salted --archive
scripts/check-direct-p3-payment --batch --delivery --salted --split --archive
scripts/check-direct-p3-payment --batch --delivery --salted --split --rate 5 --width 8 --stream-salts --p3-target "$COSET_WORK/target" --axis-deps "$P3_NATIVE_DEPS"
scripts/check-direct-p3-payment --delivery --salted --split --archive
scripts/check-direct-p3-payment --delivery --salted --split --rate 8 --stream-salts --rank-check --p3-target "$COSET_WORK/target"
(cd dreggference/lean && lean -j1 ../../docs/notes/PreparedExit.lean)
scripts/check-direct-p3-payment --batch --delivery --salted --width 8 --rate 5 --stream-salts --p3-target "$COSET_WORK/target" --axis-deps "$P3_NATIVE_DEPS"
scripts/check-direct-p3-payment --batch --delivery --salted --width 16 --rate 8 --stream-salts --rank-check --p3-target "$COSET_WORK/target" --axis-deps "$P3_NATIVE_DEPS"
python3 -B dreggference/scripts/p3_sponsor.py --salted --width 16 --rate 8 --tight --prepaid
```
