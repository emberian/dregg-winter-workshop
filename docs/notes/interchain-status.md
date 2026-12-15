# Interchain payment through the EVM Spine

The two `test_ObservedTargetFill` cases in
[`DreggFiSpineBridge.t.sol`](../../dreggference/evm/test/DreggFiSpineBridge.t.sol)
run the same payment against the Lean-emitted vault and bridge bytecode. Run both from the repository root with

```sh
cd dreggference/evm
forge test --offline -j 2 --match-path test/DreggFiSpineBridge.t.sol --match-test test_ObservedTargetFill
```

A maker escrows 3 ETH on domain 1 for at least 9,000 mock USDC. A solver fills
9,100 on domain 8453 one second before expiry and designates a separate origin
address. The observer reads the target vault's `CrossChainIntentFilledOnTarget`
log, checks the intent and fill key against the terms and stored fill flag, and
recomputes the note from the delivered amount, owner and derived salt. It checks
the note's depth-16 path against the target's committed root. The fixture hashes
the fill key, committed root and note into the payout nonce.

The maker requests a refund while the fill is in flight. The origin vault rejects
the claim before finality. Two paths then finalize the same two-lane batch.

- The optimistic path answers header fold, nullifier gap, object lane and outbox
  append challenges on the fill lane, then waits out the challenge window.
- The upfront path rejects a registered receipt for the same tip under domain 1,
  then accepts the domain 8453 receipt. Only the separate 1.5 ETH direct payout
  in slot 0 counts against the domain's bridge balance.

In both cases the slot 1 fill releases the origin escrow to the designated
address and cancels the refund. The buyer withdraws the full 9,100 mock USDC
using the reconstructed witness. Both vault liabilities return to zero.

## What the evidence covers

Foundry switches chain IDs within one EVM. The observer checks local state.
The origin contracts rely on the finalized outbox. They cannot independently
authenticate the target transaction, its finality or the fixture's nonce
derivation. A trusted test registrar supplies Keccak receipt roots, and the
target spend verifier checks the witness in cleartext. The separate
[`PikkuFoldVerifier.t.sol`](../../dreggference/evm/test/PikkuFoldVerifier.t.sol)
uses a precomputed proof for a different tip.

The remaining integration is to authenticate the target header and fill
receipt, bind the vault scope, fill event and proceeds to the lane statement,
and produce a validity proof for that same observed batch. The registrar can
then be removed from this trace.
