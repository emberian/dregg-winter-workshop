# From a finalized Solana block to one ETH escrow

15 December 2026 · [Local settlement](solana/HANDOFF.md) · [Relay limits](consensus.md) · [Executable controls](../../consensus/research/bank/)

**Try one bank transition first.** The existing program leaves a permanent
101-byte outcome at a deterministic address. Prove its positive postimage
in the block that creates it. If the evidence is lost or that block is
too expensive, an ordinary lamport credit to the same live account can
expose those bytes again in a later block. This costs a transfer and a
fee and depends on inclusion. It needs no Solana program change. The
model checks the hash effect of such a credit without executing one.

An archived mainnet block opens to a bank hash. Separately, synthetic
states open to the record format consumed by
[ReverseOrigin](../../dreggference/scripts/ReverseOrigin.sol.in).
We lack the changed account data for that mainnet bank, a proof of this
relation on Ethereum, and live settlement. The current `publish(bytes32)`
authority still decides which outcomes are accepted.

## Reproduce

From the workshop root, run

```sh
python3 -B consensus/research/bank/footer.py
PYTHONDONTWRITEBYTECODE=1 uv run --python 3.13 consensus/research/bank/delta.py
```

The first command uses the Python standard library. The second pins
BLAKE3, Keccak and the Solana PDA implementation in the script. Five
tests cover footer extraction and mutations, Agave's XOF checksum,
fill at expiry, explicit expiry one second later, subsequent credits,
changed records, missing changes, invalid bank inputs and cancellation.
The synthetic openings reach the actual Python `Origin.bank_proof`
singleton builder. The composed `verify_order` check rejects attaching
the synthetic data to the archived bank. The
[Votor replay](../../consensus/research/votor/replay.py) separately feeds
the Agave-verified block identity to the same footer extractor.

## What the certificate authenticates

Start with a verifier-selected network, fork rules, stake anchor and
an authenticated `(slot, BlockId)` under [Alpenglow](https://solana.com/upgrades/alpenglow).
Assume valid execution by the consensus participants. The identity must
be the one certified, or an ancestor reached through authenticated parent
links. The certificate carried *inside* a footer can concern a different
block. A matching slot or an RPC blockhash alone is insufficient.

For [Agave v4.5.0](https://github.com/anza-xyz/agave/releases/tag/v4.5.0),
the [upper tree](https://github.com/anza-xyz/agave/blob/v4.5.0/ledger/src/blockstore.rs#L2091-L2135)
takes the ordered FEC roots followed by
`SHA256(LE64(parentSlot) || parentBlockId || LE32(fecCount))`.
Use that effective parent link, including after an UpdateParent marker.
[Both trees](https://github.com/anza-xyz/agave/blob/v4.5.0/ledger/src/shred/merkle_tree.rs#L15-L76)
pair 20-byte child prefixes and duplicate an odd last node. Only the
final root is compared at full width. Binding thus depends on truncated
hashes, with a generic birthday scale of about 2⁸⁰ for a chosen pair.
A fixed opening and a maliciously chosen pair pose different questions.

[footer.py](../../consensus/research/bank/footer.py) supports the narrow
layout with one FEC set for the footer and one for the final tick. It
opens the preceding data-complete boundary, the first and last shreds
of the footer, and the first and last of the tick. The authenticated
count fixes their positions. The 32+32 FEC paths include the variant,
slot, index, version, padding and chained root. The
[marker](https://github.com/anza-xyz/agave/blob/v4.5.0/entry/src/block_component.rs#L382-L466)
must start a component. For valid blocks
[only the final tick follows the footer](https://github.com/anza-xyz/agave/blob/v4.5.0/runtime/src/block_component_processor.rs#L266-L321).
The script takes the bank hash at marker bytes `[14,46)`, relying on
block validity for the rest of the marker and the skipped prefix. It
does not validate shreds generally or authenticate a vote by itself.
[Replay](https://github.com/anza-xyz/agave/blob/v4.5.0/core/src/replay_stage.rs#L4184-L4234)
checks the follower's frozen bank against the footer. A Geyser event
alone lacks the path to BlockId.

| Archived slot 473100911, shred version 50093 | Hex |
|---|---|
| Input BlockId | `3edf18b21d8b10d336483fd39b8150434fb8b4e1a3b16e1530eb1fb85951f0f1` |
| Footer bank | `5a4ca2b36876faa97b904e3700da49a625feff293d056051f94a5a2849416620` |
| Last tick | `c83dac56273f596b4a26ac98af04ed375d835f169615f77e7b308ae3b977815b` |

The [witness](../../consensus/research/bank/footer-473100911.json) contains
1,802 binary bytes before framing. It derives from the public
[solana-thin 0.2.0 archive](https://github.com/dannycake/solana-thin/blob/53975680c0e6d9fc0f77b49a97b0fdf0d607182c/crates/solana-thin/tests/mainnet_block.rs)
([Apache-2.0](https://github.com/dannycake/solana-thin/blob/53975680c0e6d9fc0f77b49a97b0fdf0d607182c/LICENSE)), selecting five
data shreds and truncating the first 13 FEC roots to consumed prefixes.
Passing the original `tests/vectors/mainnet-block-473100911.json` to the
script regenerates it. The original JSON SHA-256 is
`8a4c00997c448c8d593772f71e265df7dc06ab019dfc16f06d1341bb05702d33`.

## One authenticated bank fixes both endpoints

[SIMD-0223](https://github.com/solana-foundation/solana-improvement-documents/blob/main/proposals/0223-removes-accounts-delta-hash.md)
removed the Merkle root of account changes. Breadstuffs at `93f2893d8`,
`bridge/src/solana_consensus.rs` and `solana_wire.rs`, still model an
earlier bank formula and an accounts tree. MiniDregg at `3cfc12070`
supplies abstract settlement finality, without this byte relation.

The ordinary [frozen-bank formula](https://github.com/anza-xyz/agave/blob/v4.5.0/runtime/src/bank.rs#L5592-L5619)
uses SHA-256 for H. Exclude banks with hard-fork suffixes at either
endpoint in this profile. The fork schedule belongs to verifier policy.

```text
Bparent = H(parentInner32 || parentLt2048)
childLt = parentLt + Σ(L(new) − L(old))
Bchild  = H(H(Bparent || LE64(signatureCount) || lastTick32) || childLt)
```

Require Bchild equal to the verified footer. By binding of the outer
and inner hashes this fixes the immediate parent **bank hash**, even
across skipped slots. Opening that parent fixes its raw lattice vector.
The parent inner digest can remain opaque. No separate parent certificate
or RPC parent selection is needed. The extra fixed witness is
2,088 bytes for that digest, vector and child signature count. Recompute
the child vector. A snapshot checksum cannot stand in for 2,048 bytes.

For each key, use its state immediately before the block and after
freeze. Include fees, rewards, sysvars and other
[non-transactional updates](https://github.com/anza-xyz/agave/blob/v4.5.0/runtime/src/bank/accounts_lt_hash.rs#L54-L144).
Treat every zero-lamport image as absence with vector zero. Otherwise
[Agave encodes](https://github.com/anza-xyz/agave/blob/v4.5.0/accounts-db/src/accounts_db.rs#L3018-L3071)
`LE64(lamports) || data || u8(executable) || owner32 || pubkey32`.
No rent epoch or length prefix goes into this hash.
[L](https://github.com/anza-xyz/agave/blob/v4.5.0/lattice-hash/src/lt_hash.rs#L7-L59)
is BLAKE3-XOF with 2,048 output bytes interpreted as 1,024 little-endian
u16s. Add and subtract per coordinate modulo 65,536.

### Why an individual change follows

[delta.py](../../consensus/research/bank/delta.py) requires strictly
increasing keys, one old and one new option per key, distinct old and
new encoded images, and positive lamports on every present image.
Every term is recomputed. An unconstrained remainder can explain any
target. A repeated key, identity-valued present image or cancelling pair
can introduce a false observation even with a perfect hash.

Assume **second-preimage resistance for bounded signed differences**
of these canonical encodings, including adversarially influenced blocks.
Let D be the honest map of net changes and W the witnessed map. Each
gives a signed indicator on full account encodings. The bank check makes
their sums equal. If W differed, subtracting the indicators would give
a nonzero relation with coefficients in `{-2,-1,0,1,2}` among the L
vectors, summing to zero modulo 65,536 in all 1,024 coordinates. Under
the assumption, the positive side of W is exactly the changed live
postimages. This says nothing about unchanged keys or intermediate writes.

The model caps W at 65,536 rows as a resource choice. The assumption
must cover D too, even when an honest witness exceeds this budget.
[SIMD-0215](https://github.com/solana-foundation/solana-improvement-documents/blob/main/proposals/0215-accounts-lattice-hash.md)
expressly disclaims native membership proofs and discusses revised
collision estimates. Its argument about valid account sets does not
directly establish security of a signed difference with possibly invalid
witness states. No 128-bit claim here. The
[Gno bridge design](https://github.com/gnolang/bridges/blob/main/solana/bridge/PLAN.md)
also proposes a whole-block lattice delta.

## Bind the payment

Use the exact approved 376 packed terms bytes T from a funded escrow.
Fix the genesis hash from the chain anchor. The SBF payload itself takes
that value from the caller. Pin an independently known immutable program
and its history, or prove the relevant loader, deployment and upgrade
history. An owner public key alone cannot establish historical code.

1. Derive the canonical pool PDA from `JSP2SOL1`, genesis and tier under
   that program. Check the [scope](../../dsig-v2/crates/dsig-solana-wire/src/row_vault.rs)
   against T. Set `id = Keccak256("DRGXC/TERMS/v1" || T)` and derive the
   outcome PDA from `JSP2REV1` and id. Check the stored pin against the
   hash of `program || genesis || PDA`. A maker-supplied address alone
   cannot choose which record counts.
2. From the authenticated positive changes, require this key, program
   owner, non-executable flag and [101 bytes](../../dsig-v2/crates/dsig-solana-wire/src/row_order.rs).
   Decode `JSP2REV1 || id32 || kind1 || timeBE8 || payer32 || payee20`.
   Require a nonzero payer. Fill requires kind 1, time ≤ expiry and
   nonzero payee. Expiry requires kind 2, time > expiry and zero payee.
   [settle_order](../../dsig-v2/crates/dsig-solana-sbf/src/vault.rs)
   takes Solana Clock time, requires an uninitialized marker and performs
   the invoice-bound deposit on fill, atomically. A later top-up keeps
   the original outcome time. Never substitute the footer time, EVM
   time or an observation deadline. Missing evidence leaves escrow open.
3. Prepend the pin preimage to the 101 bytes. The result is the exact
   197 bytes used by [bank_proof](../../dreggference/scripts/reverse_origin.py).
   A singleton uses `Keccak256("JSP2REV1/ACCOUNT/v1" || record)`, index
   zero and an empty branch. Require a verifier-gated root in place of
   the signer path, binding network, deployment policy, accepted block,
   bank and exact leaf or batch to the same proof. Preserve escrow replay
   protection and the existing refund and collection checks.

## Cost and decisive test

With m present images over both sides, hash `Σ(73 + len(data))` bytes,
produce 32 BLAKE3 output blocks per image and apply 1,024 wrapping word
operations per image. A 101-byte outcome has a 174-byte hash input.
For 1,000 ordinary two-sided changes the output alone requires 64,000
compression calls and 2,048,000 coordinate updates. This is an example,
not a mainnet measurement. Large unrelated writes dominate input costs.
Prove off-chain and amortize over all selected outcomes in that block.

* An application outbox helps if many historical outcomes can share one
  changed root. The root itself still needs authentication. An event,
  transaction inclusion or a local tree of selected accounts cannot
  establish successful execution.
* A verifier can instead replay from authenticated state, maintaining
  the execution environment, fork selection and required account data.
  That trades the signed-difference assumption for execution and state
  costs. A reader quorum can attest to exact records at lower checking
  cost, adding independent trust in those readers.

The next discriminating test is an offline Agave replay with the
workshop program. Capture the parent raw LtHash, inner digest, child
signature count, complete pre/post account images, shreds and independent
frozen hashes from **one** fork. Compare the recomputed bank to its
actual footer and the derived record to the SDK export. Include a
transaction with a later failing instruction, a prefunded PDA, a missed
creation followed by a credit, an omitted sysvar and a competing parent.
Only successful live changes may yield a record. Measure total changed
bytes, output blocks and proof cost before choosing a proving backend.
LiteSVM alone lacks this block and bank evidence.
