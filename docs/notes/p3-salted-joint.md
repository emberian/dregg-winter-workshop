# Salted shared payments with independent recovery

The two-thread S03 wallet and the Lean-generated direct payment verifier
now support shared wiring on local Osaka Anvil. In the 16-wallet run
the complete transfer and recipient withdrawal cost **16,214,013 gas per
wallet**, saving 31.9% against the same proofs submitted directly.
Both phases include the certificate and one root publication. Each receiver
reopened with its own test credential and the public history, discovered
the note, withdrew 200 test wei to its own address, and found zero remaining
spendable notes on a fresh scan. The vault ended empty.

| Rate | Wallets | Phase | Certificate gas | Mean shared gas | Mean solo gas | Median proving | Max Wasm | Extra attempts |
|---:|---:|---|---:|---:|---:|---:|---:|---:|
| 5 | 8 | Transfer | 9,048,716 | 9,662,701 | 13,174,422 | 1.49 s | 34.94 MiB | 0 |
| 5 | 8 | Exit | 9,050,672 | 9,710,246 | 13,221,730 | 1.46 s | 34.94 MiB | 0 |
| 8 | 16 | Transfer | 13,518,447 | 8,086,517 | 11,884,420 | 8.73 s | 41.88 MiB | 1 |
| 8 | 16 | Exit | 13,522,503 | 8,127,496 | 11,925,146 | 8.78 s | 41.88 MiB | 0 |

[Full local receipts](p3-salted-joint.json) include exact totals, limits,
proof sizes, deployment gas for the verifier, funding and per-wallet
timings. The mean gas figures exclude deployment, deposits and their
initial publication. The proof times include any local retry. They omit
wallet startup and scanning. The runs used synthetic accounts and
overlapped other workshop workloads.

At width 16 the average transfer row cost 7,237,132 gas. The
certificate and root publication added 849,385 gas per payment.
Reaching 8M requires saving another 86,517 gas on transfers and
127,497 on exits at these measured costs. One sender used a second
local proof attempt. All other participants succeeded on their first
attempt. The observed count is too small to estimate a refusal rate.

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
scripts/check-direct-p3-payment --batch --delivery --salted --width 8 --rate 5 --stream-salts --p3-target "$COSET_WORK/target" --axis-deps "$P3_NATIVE_DEPS"
scripts/check-direct-p3-payment --batch --delivery --salted --width 16 --rate 8 --stream-salts --rank-check --p3-target "$COSET_WORK/target" --axis-deps "$P3_NATIVE_DEPS"
python3 -B dreggference/scripts/p3_sponsor.py --salted --width 16 --rate 8 --tight --prepaid
```
