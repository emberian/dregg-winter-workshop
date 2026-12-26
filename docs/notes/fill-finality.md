# What would authenticate the 8453 fill?

The [observed payment](interchain-status.md) needs a verifier that can derive
the fill leaf from an authenticated target block. The existing PikkuFold
fixture can exercise the bridge's proof interface with the registrar removed.
It leaves the choice of which fill actually happened to the proof producer.

## From Ethereum's finality to the target block

*26 December 2026.* The pinned target block that the test below trusts can now come
from a final state of Ethereum's. [RollupL2Bridge.lean](../../dreggference/lean/Dreggference/Finality/RollupL2Bridge.lean)
and [l2_rollup_finality.rs](../../panzk/crates/panzk-zkvm/src/solana_squared/l2_rollup_finality.rs)
open the rollup's contract in that state, check what the anchor is a hash of, read
the L2 header, walk to earlier headers, and read the `DRGFEV03`, `04` or `05`
receipts there. The contracts were read on the mainnet:

| | Base, 8453 | Robinhood Chain, 4663 |
|---|---|---|
| Contract | `AnchorStateRegistry` 3.7.0, `0x909f…4E72` | `RollupProxy` with BoLD, `0x23A1…2D94` |
| Slot | 2: the address of `anchorGame` | 116: `_latestConfirmed` |
| Then | the game's code hash and code; `rootClaim` is bytes 118 to 150 | nothing |
| Hash of | version 0, state root, message passer root, block hash | parent assertion, hash of the state after it (block hash, send root, inbox position, status), inbox accumulator |
| Header | 21 fields | 16 fields |

The registry's slots 3 and 4 are the root it began with, long out of date. The older
Nitro rollup had `confirmData` in each node from its creation, so that word shows
what a validator claimed and not that it was confirmed. Neither is used.

Both chains make several blocks a second, so a block may have its parent's timestamp,
and the first transaction of each block is the chain's own. `DRGFEV01` and `02`,
which are for transactions 0 and 1, have no instance there.

`authenticate_8453_and_4663_crosschain_fill` says that two receivers of the light
client get one record for one order at one place in the block, or a hash collision is
at hand. It leaves these to others: the choice of contracts, vault and code hash; the
keys that can upgrade the rollup's contracts; the rollup's own proofs or challenges;
and that the vault's code fills an order once. An anchor is also late: Robinhood
Chain's confirmation takes 45,818 blocks of Ethereum, over six days.

This covers which fill happened. The lanes and the whole tip, below, are still open.

## Follow the money

In [`_settleObservedFill`](../../dreggference/evm/test/DreggFiSpineBridge.t.sol),
the maker locks 3 ETH on chain 1 at 1,700,000,000. On chain 8453 the solver
`0x501f` delivers 9,100,000,000 base units of mock USDC against a minimum of
9,000,000,000 at 1,700,001,799, one second before expiry. The origin payee
is `0x501f01`. The first target note occupies index 0.

The [target code](../../dreggference/lean/Dreggference/Evm/DreggFiVaultCrossChain.lean)
inserts the note, then emits `CrossChainIntentFilledOnTarget`. The observer
stops recording logs **before** it calls
[`commitRoot()`](../../dreggference/lean/Dreggference/Evm/DreggFiVault.lean).
The latter writes the snapshot and emits `RootCommitted`. A receipt for the
first call alone cannot authenticate the snapshot used in the payout nonce.

The [EVM hashes](../../dreggference/evm/src/DreggFiTypes.sol) connect these values as follows.

1. The terms digest includes both pool scopes, the minimum, the buyer's
   receive commitment and the 48-byte bus commitment. The fill key binds
   that digest to the target scope. The optional `targetProceedsCm` is zero
   here, so the terms leave the actual improved amount open.
2. The observer sets `payoutNonce = keccak256(abi.encode(fillKey, poolRoot, cm))`.
   The zero-amount outbox leaf binds the nonce, recipient, fill time, sell
   asset, bus halves, intent, fill key and scopes. The delivered amount enters
   indirectly through the note commitment `cm`. The bridge has no rule for
   opening this nonce against target evidence.
3. Lane 1 sets `payoutCommit = fillLeaf`. The court requests
   `laneStatementsRoot(spineScope, laneLeafHash(lane1))`. Upfront settlement
   requests `spineTipValidityStatementsRoot(spineScope, tip, 8453)`.
   The tip includes the two-lane fold, lane tree and outbox root.
   Its `receiptsCommitment` is the Spine fold, distinct from the execution
   header's receipts trie root. The source domain selects a balance sheet.
   The verifier still needs to relate it to the target pool's chain ID.

## Which existing receipts help?

* The [Rust known-answer generator](../../dsig-v2/crates/dsig-lattice-pcs/examples/emit_pikkufold_keccak_kats.rs)
  builds `s128_bridge_tip_dom1` with domain 1, literal hashes for both lane
  commitments and 4,096 pseudorandom ternary weights independent of the fill.
  [PikkuFold](../../dsig-v2/crates/dsig-lattice-pcs/src/pikkufold.rs) absorbs
  the statement into its transcript. Regenerating a fold with the exact
  8453 digest would test serialization and proof verification. It would
  still leave the target receipt and lane transition unchecked.
* The [Solana settlement program](../../dreggference/crates/dreggference-program/src/spine_vault.rs)
  requires a verified stage for the whole tip under an admitted key. Its [wire format](../../dreggference/crates/dreggference-wire/src/spine_vault.rs)
  uses `DRGSPT05/VALIDITY/STMT/v1`, vault, spine ID, serialized fields and a
  little-endian domain. The payout carries a 32-byte recipient and lamports.
  The EVM bridge expects a different statement and a fill-specific leaf.
* Native [`bridge_cross_anchor_fill`](../../panzk/crates/panzk-zkvm/src/layerless_bridge.rs)
  checks traded amount and a shared bus witness, producing a native turn,
  Solana Pool5 flash arguments and optionally a prefix outbox proof.
  [`verify_sheetpan_tip`](../../panzk/crates/panzk-zkvm/src/spined.rs)
  checks a native checkpoint against a cursor and nullifier state. Neither
  establishes inclusion of EVM logs. The EVM fixture uses hashes of
  `link.lo` and `link.hi` as placeholders for the shared commitment.
* The [Rust interchain mirror](../../dreggference/crates/dreggference-wire/src/interchain.rs)
  can independently derive the terms digest, fill key, proceeds, leaf and
  tip. Its `record_finalized_tip` checks a self-consistent tip hash and
  accepts the caller's finality decision.

## First integration test to add

Exercise `settleSpineTipVerified` with an independent, fixture-specific
`verifyReceipt` implementation. Give it an immutable checkpoint
`(8453, blockHash)`, the expected vault and pool ID, and fixed genesis and
lane 0 inputs. Keep this configuration separate from the proof bytes.
Admit only its test verification key. Use the existing observer as an
independent expected result.

1. In a local EVM block at 1,700,001,799, after setup and approval, execute
   the fill and then `commitRoot()` as transactions 0 and 1. Save the raw
   header, typed receipts and receipt trie branches at RLP keys `0x80` and
   `0x01`. Record the actual mock token address in the terms. For the
   [etched deployment](../../dreggference/evm/test/DreggFiTestHelpers.sol),
   the target is `0x999131c6eb25193389ffffece5686a4d08fa28c0` and
   `poolId = keccak256("target.pool")`. A local block exercises the format
   only. Foundry's recorded log array alone supplies no header or trie branch.
2. Hash the header against the pin, authenticate both successful receipts
   against its receipts root and select the ordered logs from that vault.
   Require `NoteInserted(0, cm)`, the fill with indexed intent, fill key
   and origin scope, and `RootCommitted(1, root, timestamp)`. Recompute
   `evmPoolScope(8453, target, poolId)`, intent and fill key. Check the
   event's time against the header and expiry, enforce the minimum, derive
   the note from the delivered amount, asset, buyer and salt, then check
   its depth-16 path to the committed root.
3. Derive the nonce and claim from those values. Rebuild both lanes using
   `_buildBlockWithFill(1, MUT_NONE, c)` as the reference, including the
   **origin** slot 0 timestamp of 1,700,009,001 when the refund is requested.
   Compare the reconstructed validity digest to the bridge's argument.
   Verify slot 1 with siblings `[payLeaf, node(0,0)]`. Expect 1.5 ETH of
   domain outflow, 3 ETH released exactly once to the designated payee,
   refund cancellation and a 9,100 USDC withdrawal.
4. Reject a different checkpoint, swapped receipt indexes and a changed
   note path. Also rebuild a fully consistent candidate tip for a different
   payee or nonce while keeping the authenticated receipts fixed. Require
   rejection before finalizing a root or debiting the domain. This last
   check distinguishes verifying the fill relation from checking hashes.

This test would remove the registrar's discretion over the fill and the
observer's authority to report arbitrary logs. It would still trust the
target block pin, vault deployment and code, fixed non-fill transitions and
the cleartext spend verifier. Production needs a domain-specific source of
finalized headers, a general whole-tip relation and enforcement on every
accepted settlement path, including the court's object-lane check.
