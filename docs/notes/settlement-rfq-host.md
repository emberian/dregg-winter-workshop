# Closing a shielded quote on one Osaka vault

The [staged verifier](../../dreggference/scripts/RowStages.sol.in) uses the [complete JSP2 proof](joined-row.md). Ordinary transfers and withdrawals finish in the vault immediately. Each quote leg instead finishes with approval of one exact public statement. A separate atomic call consumes both approvals and publishes one vault root. The [GF128 price experiment](settlement-direct.md) has no role here.

## What each party approves

The statement has eleven 32-byte ABI words in this order.

    scope, poolRoot, nf0, nf1, cm0, cm1, cm2, publicAsset,
    publicAmount, publicRecipient, memo

Scope commits to chain ID, vault address and pool ID. Both legs use the same vault. The roots may be distinct known roots. The three public outflow fields must be zero and each first output commitment must be nonzero.

A wallet previews its own statement, then sends a **64-byte capsule** containing the hash of its first ten words and its first output commitment. The opposite wallet can check this output against its private invoice, including the intended asset, amount, owner, tag and salt. The hash binds the payer's other commitments, root and nullifiers without revealing them to the counterparty at this step.

For two ordered statements L and R, with half-open byte ranges and an unsigned 32-byte big-endian deadline in Unix seconds, the parties derive

    capsule(S) = keccak256(S[0..320)) || S[128..160)
    h = keccak256(ASCII("DRGPOOL5/EVM/RFQ/v1") || deadline || capsule(L) || capsule(R))
    memo = ASCII("RFQ1") || h[0..28)

Both statements must contain this same memo. The host recomputes both capsules from the proven statements. This matters because an unverified capsule could advertise the correct intended payout alongside a hash of a different payment. The four-byte route marker reserves a namespace for quotes and leaves a 224-bit hash prefix. The underlying proof tier alone gives no post-quantum collision guarantee for this extra commitment. Ordinary memo generators must avoid the reserved prefix.

## State transitions

1. Each wallet checks the invoice and its own outgoing terms before producing its proof. The [local relay](../../dreggference/web/scripts/row-settle.mjs) computes ordinary public proof hints. Either leg may be staged first.
2. `stageLeg` consumes the verified continuation for the canonical statement digest and checks the opening. Only then does it set `legReady[digest]`. It records proof validity. It does not lock inputs or guarantee a fill. A direct `finish` rejects the reserved prefix. Rewriting the memo changes the digest checked by the Lean vault.
3. `settlePair` checks the quote, distinct statement digests, both approvals and the inclusive deadline against the block timestamp. It consumes both approvals and calls the [Lean vault](../../dreggference/lean/Dreggference/Evm/DreggFiVault.lean) twice with canonical private spend calldata. Each callback is restricted to that vault, the program key, the active digest and an empty proof. The vault checks the live nullifiers and known root for each leg. It publishes the resulting tree once. A refusal by the **second** leg reverts the first spend and restores both approvals.
4. After expiry, anyone with both statements and the deadline may call `clearExpired` to remove stored approvals. The funds were never escrowed. A party wishing to cancel earlier can race the settlement with a competing authorized spend. There is no guaranteed cancellation or reimbursement for failed proof transport. An expired leg can still be staged because that operation sees only its own statement. The final deadline check remains mandatory. Orphaned approvals may require explicit cleanup.

The parties can give the paired statements and deadline to another relay. One chain orders both effects. Gas is incurred for proof transport even if the trade never executes.

## Disclosure and recovery

The parties know the proposed terms. Releasing the proofs exposes their public statements. An observer can associate the two legs via the shared memo and see roots, nullifiers, output commitments, submitters, timing and the deadline on settlement. The statements omit clear trade sizes, assets and recipient addresses. Deposits, small anonymity sets, traffic patterns and eventual public withdrawals can still reveal the trade. This demo makes no order-book privacy or best-execution claim.

The invoice is a private delivery agreement. A quote memo alone cannot recover an opening. The recipient must retain its invoice and spend key, locate the issued commitment, reconstruct the actual path and submit a valid spend. The change owner also needs its change opening. Unsolicited delivery and persistent wallet backup remain distinct concerns.

## Reproduce

From the workshop root, run

```sh
DSIG_THREADS=2 python3 -B dreggference/scripts/rfq_host.py
```

The [seven scoped tests](../../dreggference/scripts/RfqHost.t.sol.in) exercise the actual Lean vault with a test-only predecessor and opening. They cover independent staging, the deadline boundary, replay, direct-spend exclusion, changed statement or hint, modified terms, duplicate or substituted legs, both capsule components, expiry cleanup and rollback on a stale second spend. These fixture gas readings cannot price a proof.

The full browser test uses the warm WASM, vault artifacts and test ERC-20 from the [web setup](../../dreggference/web/README.md). Set `ROW_TEST_BINARY` to a matching row-lab test executable to reuse the existing public relay build. Run on fresh local Anvil with

```sh
(cd dreggference/web && DSIG_THREADS=2 CARGO_BUILD_JOBS=2 node scripts/evm-check.mjs --rfq)
```

Budget both complete proof sequences and the final call as the trade. Keep setup, initial funding, experimental failure branches and independent withdrawals separate.
