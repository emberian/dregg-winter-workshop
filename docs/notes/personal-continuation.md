# A request that predates its answer

Experiment A · 15 December 2026 · persvati · private LiteSVM and Osaka Anvil

**Decision.** Keep one source of spendable SOL. The strict origin program
pays the account named in the verified fill. The Lair burns the observation
right, emits a commitment and records a signal. Both local callback amounts
are zero. The earlier reference-only experiment debited a local reserve
and paid a local caller. Installing that alongside the bank would create
another balance for the same work.

[Host](../../panzk/crates/panzk-zkvm/src/lair/continuation.rs) ·
[Process and bank test](../../dreggference/crates/dreggference-sdk/tests/personal_continuation.rs) ·
[Runner](../../scripts/check-personal-continuation)

## What survived

1. The owner process picks the open solver policy. The request commits
   to the independent terms with the bus slot zeroed. The portal allocates
   the actual SoonId. The Lair accepts it and the owner signs the request,
   original port, wheel root, callback origin and completed 376-byte order.
   The test stores the 3,736-byte approval before sending the signed reserve.
2. A separate maker funds a 500-lamport reservation in LiteSVM. Retrying
   costs a fee but creates no second reservation. The maker exits the flow.
   A bank reader checks the exact opening. The next process locates the
   funding decision by origin scope and nullifier without a funding reply.
3. Two fresh local EVM deployments execute orders for 500 and 501 against
   the same input. Both witnesses verify against their own checkpoints.
   Only the original order may resolve this callback. The relay stages
   the strict proof and the origin claims the winner. A failed transaction
   leaves escrow, solver balance and upload unchanged.
4. At local era 15 the original callback has expired at 13. A second
   observation references the original admission. Two cold controllers
   converge on one terminal decision. Without the live evidence producer
   or executor, a reader verifies archived evidence and signatures again.
   The SDK reopens the 100-wei note at position 5 from the 605-byte
   terminal account, and rejects a regression to the prior open image.
   The solver signs an onward transfer of the 500 lamports. A missing
   signature and repeated transaction fail.

First integrated run used 4,324 bytes of DRGFEV04 fill evidence, two
signed claim packets and 20,540 bytes in the authority directory. Sizes
exclude deployment pins, upload scratch, the bank and controller copies.
The bank remains live while controller processes restart.

## Reproduce

Use a private tree with the workshop vault artifacts, Anvil and both
SBF programs. From the workspace root on a workshop host:

```sh
for crate in dreggference-program dreggference-fill-adapter; do
  (cd dreggference/crates/$crate && swarm-build cargo-build-sbf --offline --arch v3 -j2)
done
CARGO_PROFILE_TEST_DEBUG=0 CARGO_PROFILE_TEST_OPT_LEVEL=0 swarm-build scripts/check-personal-continuation
```

## Trust and limits

The signed checkpoints are local fixture decisions. The test administers
the adapter checkpoint account, the public keys and a private directory.
The directory must be common to competing controllers, outside controller
rollback, and support file locks, hard links and directory sync. No chain
consensus or cross-chain atomicity is implied. The executor is an ML-DSA-44
policy signer, not a recursive proof. No selectable proof tier applies to
these native signature and receipt checks. The destination opening and
owner-key check do not establish unspentness or an EVM withdrawal.
