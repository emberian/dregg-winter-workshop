# Retain a D12 service payment for the next purchase

16 December 2026 · Local ordered ledger · post-verification experiment

A worker can authorize an exact PayWord collection without requesting
the immediately following public withdrawal. The retained effect
requires **one channel marker, one proceeds leaf, an optional refund
leaf, their ordered envelopes and no change to any reserve**. A later
payment still requires separate authorization. This is the missing
host-side step between a claim and the [supplier experiment](pool5-supplier.md).

The [Rust differential](../../dreggference/scripts/pool5_claim_only.rs)
checks a proposed signed effect against the SDK's settlement mutation,
checkpoint encoding and ordered recovery. The running market still
requires the withdrawal. No application endpoint, network or settlement
policy was changed.

## What ran

Run `DSIG_THREADS=2 scripts/check-pool5-claim-only` at the repository
root. The [runner](../../scripts/check-pool5-claim-only) needs rustc
compatible with the warm native `dreggference_wire` rlib with alloc,
`ml_dsa` and their dependencies under `target/debug/deps`. Set
`DREGG_CLAIM_DEPS` for another warm dependency directory. It runs
a single temporary Rust executable, without a workspace rebuild.

* Real tick issuance and verification for four synthetic leases. Each
  reserves eight quote units at two per tick. The committed channel
  sits at index 0. Another asset is deposited before the claim so
  proceeds begin at index 2, while envelopes begin at offset 0.
* Real [D12 witness](../../dreggference/crates/dreggference-wire/src/pool5_payword.rs)
  construction, including authorization, path, tick preimage and amounts.
  Each trace has 12,814 words. The buyer's competing refund is too early
  at slot 499. Both alternatives pass their slot checks at 500 and share
  the same burn. Applying either effect first rules out the other.
* Actual ML-DSA-44 signing under a synthetic key and verification with
  the wire verifier. The host commits the approved candidate and a
  subsequent unrelated deposit, releases the writer, then reopens from
  disk. Lookup by the first spend reconstructs the original terminal,
  including after the unrelated deposit. It requires the original signed
  decision and terms. This is a lost-reply test, without an OS crash.

| Verified ticks | Worker | Refund | New leaves | Framed bytes | Retained checkpoint | With immediate withdrawal |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 6 | 2 | 4,272 | 4,752 | 4,912 |
| 2 | 4 | 4 | 2 | 4,272 | 4,752 | 4,912 |
| 3 | 6 | 2 | 2 | 4,272 | 4,752 | 4,912 |
| 4 | 8 | 0 | 1 | 2,126 | 2,570 | 2,730 |

The 160 bytes saved per checkpoint are three commitments and two
nullifiers at 32 bytes each. The deferred work includes the entire
withdrawal proof. Checkpoint size does not price proving, signatures,
persistent history or later redemption.

**Execution boundary.** To avoid linking the whole node, the runner
projects the relevant current [router](../../dreggference/crates/dreggference-sdk/src/dreggfi_router.rs)
methods into the executable, including the state mutation after
`settle_payword` verification. It imports the current ledger codec,
envelope codec and local market source. The test adapter supplies
local error types and temporary-file entropy, and uses hex for snapshot
filenames instead of Solana address formatting. Real framing contains
synthetic ciphertext bytes. The separate immediate withdrawal uses
synthetic spend fields at the SDK's verified-transition boundary.
No proof production, cryptographic claim verification, decryption,
independent backing, application admission or SBF execution follows from
this result. The [supplier experiment](pool5-supplier.md) covers wallet
proofs and opening separately.

## What the operator must approve

The operator signs a distinct retained-payment digest under context
`market/retain-intent/v1`. The proposed digest includes the domain
`DREGGFI/RETAIN-EFFECT/v1`, scope, predecessor pin, funded commitment
and position, reservation, channel nullifier, asset, earned tick count,
reserved and earned amounts, first new leaf position, output count,
proceeds and refund commitments, resulting root and ordered memo hash.
The complete predecessor fixes the starting memo offset. Ledger
reconstruction checks its exact successor offset independently of the
leaf index. The buyer refund always follows proceeds if present.

At recovery, replaying just the SDK mutation on the authenticated
predecessor must reproduce the entire next checkpoint. This catches
extra markers, changed liabilities including other assets, missing
frames and changed refund positions. The signature distinguishes an
altered ciphertext or another valid trace for the same voucher with a
different payee salt. The current withdrawal comparator rejects every
retained example. The retained comparator rejects each withdrawal and
buyer timeout.

**The public claim statement hides the tick count, asset and amounts.**
The operator must check its opening before signing. The host needs an
independent reservation and voucher decision. This digest records their
agreement. It does not turn the concealed amount into a publicly proved
claim field. The existing secret opening, delivery checks and operator
key pin must stay in the application.

## Integration and progress conditions

1. Introduce an explicit retained mode at the [operator](../../dreggference/crates/dreggference-node/src/market/compact.rs)
   and [host](../../dreggference/crates/dreggference-node/src/market/payout.rs).
   Preserve funding observation, signed request and independently
   checked earnings. Persist the [intent before release](compute-retention.md).
   Give each mode its own signed domain and recovery path.
2. Keep the complete claim verifier and `settle_payword` call in
   [payout_apply](../../dreggference/crates/dreggference-node/src/market/payout_apply.rs).
   Verify outside the writer lock. Require the same head again before
   committing. On lost reply use [first_spend and predecessor](../../dreggference/crates/dreggference-sdk/src/dreggfi_router/local_market.rs)
   and verify the exact retained effect. Never infer receipt from a
   consumed marker alone.
3. Reserve future append capacity or provide authenticated rollover.
   The test fills the [local ledger](../../dreggference/crates/dreggference-sdk/src/dreggfi_router/ledger.rs)
   to 8,190 prior leaves. A retained pair reaches 8,192 and exports.
   A later three-output withdrawal fits the underlying D12 tree but
   its checkpoint export fails. Existing `check_payout_room(true)`
   rejects that original position. Keep the combined payout preflight.
   A preflight alone reserves no space against future writers. The
   2,048-memo cap and retained history budget are separate constraints.
4. A [Solana sponsor](solana-payword-rpc.md) has its own proof package,
   fee journal and staged-account lifecycle. Closing a stage gives no
   receipt placement. Preserve the scope, exact delivery frames and
   confirmed positions before reporting a spendable balance. No rent,
   packet or fee saving is priced by this local host model.
