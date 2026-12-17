# Retain a D12 service payment for the next purchase

16 December 2026 · Local ordered ledger · SDK integration

The [SDK](../../dreggference/crates/dreggference-sdk/src/dreggfi_router/retained.rs)
can publish a signed retained claim with room for a later operator
withdrawal. The claim consumes **one channel marker, one proceeds leaf,
an optional refund leaf and their ordered envelopes**. Every asset
balance remains unchanged. This is a separate decision from the ordinary
immediate withdrawal. A later private payment requires its own approval
and proof, as in the [supplier experiment](pool5-supplier.md).

See the [market node integration](pool5-retain-host.md) for the
operator, ledger host and buyer commands, their retained records and
the separate later redemption.

## What ran

Run `DSIG_THREADS=2 scripts/check-pool5-claim-only` at the repository
root. The [runner](../../scripts/check-pool5-claim-only) needs rustc
compatible with the warm native `dreggference_wire` rlib with alloc,
`ml_dsa` and their dependencies under `target/debug/deps`. Set
`DREGG_CLAIM_DEPS` for another warm dependency directory. It runs a
single temporary Rust executable without a workspace rebuild.

The [differential](../../dreggference/scripts/pool5_claim_only.rs) checks
four synthetic leases, each reserving eight quote units at two per tick.
Real tick issuance and verification precede the [D12 witness](../../dreggference/crates/dreggference-wire/src/pool5_payword.rs)
construction. The witness checks authorization, path, tick preimage and
amounts. Each claim trace has 12,814 words. The buyer's competing refund
is too early at slot 499. Both alternatives pass their slot checks at
500 and share the same burn. Applying either first rules out the other.

| Verified ticks | Worker | Refund | New leaves | Framed bytes | Retained checkpoint with ticket | Immediate withdrawal checkpoint |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 6 | 2 | 4,272 | 4,820 | 4,912 |
| 2 | 4 | 4 | 2 | 4,272 | 4,820 | 4,912 |
| 3 | 6 | 2 | 2 | 4,272 | 4,820 | 4,912 |
| 4 | 8 | 0 | 1 | 2,126 | 2,638 | 2,730 |

The retained choice defers one withdrawal proof and saves three 32-byte
commitments and two 32-byte markers. The first outstanding ticket adds
68 bytes to the checkpoint, leaving a **92-byte** reduction here. Each
additional outstanding ticket takes 64 bytes. These numbers exclude
proofs, signatures, persistent history and eventual redemption.

The operator uses real ML-DSA-44 signatures under synthetic keys. The
host commits each approved candidate, accepts a later unrelated deposit,
and reopens the ordered store from disk. Original signed recovery
succeeds both before and after the operator uses its ticket. The later
withdrawal uses a real spend witness built on the retained note at its
actual position. It consumes two markers and debits the public amount.
Changed bindings, wrong signatures, stale predecessors and repeat
submissions fail. Marker pressure and malformed ledger extensions are
also tested, including malformed states with recomputed checksums.

**Execution boundary.** The runner projects the relevant [router](../../dreggference/crates/dreggference-sdk/src/dreggfi_router.rs)
methods into a small executable including the state mutation after
`settle_payword` verification. It imports the current retained, ledger,
envelope and ordered market code. The adapter supplies local error
types and temporary-file entropy, and uses hex snapshot filenames.
Framed ciphertexts are synthetic. The immediate-withdrawal comparator
uses synthetic spend fields. This check reaches witness generation,
signature checks and ordered state changes. It does not run the
application RPC, ZK proof generation or verification, decryption, reserve
backing or SBF dispatch. The separate [supplier experiment](pool5-supplier.md)
covers wallet proofs and openings. [Community capital](../../community_press/check-capital)
also reruns the SDK effect comparison, using its own unreserved ledger
model and replacement schedule.

## Authorization and recovery

1. Independently authenticate the funded commitment, index, reservation,
   authority and earned amount. Verify the entire claim and ordered
   envelopes using `settle_payword`. The operator must open its note
   before signing. The host must verify earnings from its authenticated
   voucher. The public claim conceals ticks, asset and amounts.
2. The wallet computes `retain_effect` from `RetainTerms`, scope, first
   new leaf, successor root, commitments and envelopes. Under
   `market/retain-intent/v1` sign the SHA-256 digest with domain
   `DREGGFI/RETAIN-EFFECT/v1`. It binds the exact predecessor, funded
   position, channel burn, reservation, asset, reserved and earned
   amounts, tick count, ordered outputs, resulting root and memo hash.
   Keep the [signed decision](compute-retention.md) before submission.
3. Verify the expensive proof outside the writer lock and reacquire
   the same head. `LocalMarket::commit_retained` compares the complete
   candidate against deterministic replay on the locked predecessor,
   verifies the operator signature, adds a ticket then commits in one
   ordered publication. Return the final checkpoint pin. The unsigned
   candidate pin excludes the ticket and therefore differs.
4. On lost reply, `recover_retained` locates the [first accepted burn](../../dreggference/crates/dreggference-sdk/src/dreggfi_router/local_market.rs),
   reconstructs the exact successor, checks the original signature and
   matches the key and effect to its ticket. Another valid witness for
   the same voucher and amount with a different receipt salt does not
   match. For buyer recovery `retained_claim_since` checks the accepted
   transition and returns the first leaf and memo offsets. They differ
   in this test. Authenticate the refund independently before spending.
5. A later withdrawal needs a separately verified spend proof and
   destination. The approving operator signs `reserved_exit_digest`
   under `market/reserved-exit/v1` for the current head, original channel
   and effect and the exact spend statement. `commit_verified_reserved_exit`
   applies the spend and removes only this ticket atomically. The ticket
   grants checkpoint room only. A generic append cannot consume it.

## Capacity and limits

For L occupied leaves, N spent markers and T outstanding operator tickets,
enforce L + 3T ≤ 8,192 and N + 2T ≤ 16,384 on export, reopen and commit.
A withdrawal uses no extra memo slot. The 2,048-frame ceiling still
applies at collection. Each accepted append uses at least one leaf, so
8,193 history positions include the initial state and all later appends.
The [checkpoint](../../dreggference/crates/dreggference-sdk/src/dreggfi_router/ledger.rs)
retains its original DRGPLD01 bytes when T is zero. DRGPLD02 appends a
nonempty ordered map from channel marker to a commitment to the
approving public key and effect. The complete table participates in the
authenticated checkpoint. The head and backing store remain trusted
against rollback. A reader that only accepts V1 must refuse this mode.

In the shared-capacity test two operators initially see 8,183 leaves.
The first claim adds one and reserves three. The other stale candidate
is refused. With a fresh approval the second claim adds two and reserves
three more. Both tickets survive restart. An unrelated deposit cannot
use any of the six remaining positions. The two operators redeem in
reverse order, reaching exactly 8,192 leaves with six total burns.

The final two quote units are a buyer refund. **Only the two operator
exits had reserved space.** The test demonstrates why this local policy
alone cannot promise recovery of every remaining balance. A buyer
guarantee needs separately funded capacity or authenticated rollover.
Lost signing keys and unredeemed tickets can leave space idle. No expiry,
transfer of the ticket, gas budget or inclusion guarantee is assumed.
A [Solana sponsor](solana-payword-rpc.md) still needs an independent
fee journal, authorization and publication path.

## Private compute observer

The [observer](../../scripts/compute_service/observer.py) now reads both
checkpoint formats. Use `request(job, "retain")` for a signed observation
of a retained collection. A separate challenge and receipt tag prevent
the existing immediate-payout check from accepting that observation as
a cash withdrawal. The terminal is the **first** accepted channel spend.
The `retained` result describes that historical decision. It does not
state that the operator still holds a ticket or an unspent note.

For collection the observer checks one channel burn, no reserve change,
the exact output and frame shapes for the requested tick, refund offsets
and a new capacity ticket. It checks canonical ticket ordering, both
capacity bounds and continuity of every earlier ticket. A redemption
removes one ticket and requires three leaves, two burns, no additional
delivery or refund and one positive quote debit. The operator and host
remain responsible for the signed effect, proof and private amounts.
Observation of a ticket commitment cannot by itself establish who
signed it or link a later debit to a particular private input.

```sh
python3 -B -m unittest scripts.compute_service.test_observer.Observer scripts.compute_service.test_runtime.OperatorDecisions
DSIG_THREADS=2 scripts/check-pool5-claim-only --observer
```

The [tests](../../scripts/compute_service/test_observer.py) exercise
synthetic grants and signed cold-process recovery after a lost reply
and subsequent redemption. The second command separately checks all 21
actual SDK checkpoints across five local histories, including concurrent
tickets and reverse-order exits. It checks the checkpoint and ticket
transitions. Those SDK deposits do not supply compute grants. To replay
a completed two-worker retained order, set `DREGG_OBSERVER_FIXTURE` to
its private directory and `DREGG_OBSERVER_MODE=retain` for the optional
`RealOrder` test. This change does not select a retained payout endpoint
for the long-running compute daemon.
