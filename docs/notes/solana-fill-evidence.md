# What an Osaka checkpoint tells a Solana relayer

The [wire verifier](../../dreggference/crates/dreggference-wire/src/solana_fill/evidence.rs)
checks two possible histories of a native ETH order. Both start from the
same initialized, empty Lean vault on a private Osaka Anvil. The relayer
must independently select the checkpoint and match the funded order.
Choosing a checkpoint is still the job of a finality adapter.

| Destination observation | Verified result | Witness bytes |
|---|---|---:|
| Timely fill and root publication | Exact note, published root and full 32-byte Solana payout | 3,432 |
| No fill at expiry + 1 second | Authenticated gap in the target fill map | 2,463 |
| No fill exactly at expiry | Refused, destination can still fill | 2,463 |
| Earlier fill, inspected at expiry + 1 second | Refused, key present | 2,712 |

Each row takes an additional independent 92-byte pin. The fill used
126,837 gas and publication used 86,647, for **213,484 target gas**.
These are receipts from two real local calls. They exclude deployment,
initialization, a subsequent private spend and the [Solana origin
transactions](solana-origin.md). The byte counts are raw witnesses before
transport. The host and the optional SBF adapter use the same verifier.

## Contract between Lair and the verifier

1. Pin the target execution block hash (32 bytes), big-endian chain ID
   (8), vault (20) and runtime Keccak hash (32). The header alone cannot
   identify the intended chain. Authenticate the configured vault account
   at the header state root and verify its code hash and stored pool scope
   at slot 2. The rehearsal assumes an immutable vault with unchanged
   storage semantics. Code identity at one block cannot certify a history
   of upgrades.
2. Compare all 596 bytes of the order with the reservation and local policy,
   including the Spine scope, which the EVM event cannot attest. The
   [SDK recovery path](../../dreggference/crates/dreggference-sdk/src/spine_vault/origin/recovery.rs)
   performs that check. The order is the first 596 bytes of the
   [browser export](../../dreggference/crates/dreggference-sdk/tests/fixtures/solana-fill.bin).
3. For a positive, verify successful typed receipts at indices 0 and 1
   under the same header's receipts root. Read the vault's insertion and
   [Solana fill](../../dreggference/lean/Dreggference/Evm/DreggFiVaultCrossChain.lean#L109)
   logs. The call declares 99 and delivers 100 wei. The actual amount
   reconstructs the proceeds commitment. Retain all 32 bytes of the winning
   payout, including the high twelve. Rebuild the depth-16 quaternary root
   from leaf zero and its empty siblings. Demand count one, that root and
   its stamp from the vault's [publication](../../dreggference/lean/Dreggference/Evm/DreggFiVault.lean#L177).
   This specifically exercises first insertion and same-block publication.
   Generalizing it needs arbitrary receipt paths, note siblings and evidence
   relating different blocks when publication occurs later.
4. For a negative, require target time strictly past expiry. Check for a
   trie gap at `keccak256(keccak256(fillKey || uint256(103)))` under the
   authenticated storage root. Both target ABIs share [mapping
   103](../../dreggference/lean/Dreggference/Evm/DreggFiVaultHelpers.lean#L70).
   Any present value blocks this negative result. This interpretation
   assumes the sentinel cannot be cleared. A missing response, a truncated
   path or a different event supplies no evidence for recovery.

## Optional Solana adapter

The [standalone SBF program](../../dreggference/crates/dreggference-fill-adapter/src/lib.rs)
moves the modeled boundary to a **checkpoint account**. The test harness
assigns the read-only account to the fixed demo authority `[0xce; 32]`.
Its 132 bytes contain `DRGXCP01`, the configured Spine scope and the
92-byte pin. The adapter checks ownership, tag, size and scope. The
operator must arrange for this account to represent a finalized block
under that policy. No consensus client is included.

The [SDK packet builder](../../dreggference/crates/dreggference-sdk/src/spine_vault/origin/adapter.rs)
has the relayer and a fresh ephemeral key sign a single v1 packet. They
create a 104-byte adapter-owned account, invoke the adapter with the raw
witness inline, submit the origin instruction and close the temporary
record. The validator checks the entire sequence atomically.

| Opcode | Accounts in order | Result |
|---|---|---|
| 1 followed by the fill witness | Read-only checkpoint, writable zeroed record | `DRGXC101` + Spine scope + actual amount (u128 BE) + 16 zero bytes + singleton leaf hash |
| 2 followed by the gap witness | Read-only checkpoint, writable zeroed record | `DRGXCA01` + Spine scope + intent ID + execution block hash |
| 3 alone | Writable signing record, writable refund recipient | Close record and return its lamports |

The EVM note root, execution block hash and Spine outbox root serve
different purposes. Only the singleton outbox root in a positive record
can satisfy the current origin claim. The origin derives the same leaf
from its funded terms, the checked timestamp and the full payee address.
The leaf binds the target scope. The adapter reuses that space for the
actual delivery. A strict reservation requires the absence record for
refund, while a challenge reservation permits timer-only recovery. See
[the two rules and liveness assumptions](solana-origin.md#who-bears-the-risk-of-missing-evidence). Neither witness establishes consensus, canonicality, data
availability, adapter publication or timely inclusion of the Solana
transaction. The two successful test branches are alternative local forks.

## Local format and replay

Each witness is an RLP list. The common prefix contains a tag, order bytes,
the RLP-encoded 21-field header as a byte string, the account path and
the slot-2 path. Each state path is a list of byte strings containing
encoded trie nodes. After that prefix, `DRGFEV01` carries three byte
strings for a shared receipt branch and leaves at RLP(0) and RLP(1).
`DRGNAE01` carries the fill-key storage path. The decoder bounds the
bundle at 65,535 bytes and paths at 65 nodes. These are local test limits.

Build the optional adapter independently. Its narrow `fill-evidence`
feature enables just the RLP decoder heap. It shares the origin program's
Keccak syscall on SBF.

```sh
(cd dreggference/crates/dreggference-fill-adapter && DSIG_THREADS=2 cargo-build-sbf --arch v3 -j2)
```

Run the [offline tests](../../dreggference/crates/dreggference-wire/tests/solana_fill_evidence.rs)
with the committed witnesses.

```sh
export DSIG_THREADS=2
cargo test -j2 -p dreggference-wire --test solana_fill_evidence
```

The [generator](../../dreggference/scripts/solana_fill_evidence.py)
uses Python, local Foundry tools and existing Lean vault artifacts. If
the artifacts are missing, use the [vault emission
instructions](../../dreggference/evm/README.md#L305). The generator starts
its own loopback Anvil, initializes placeholder verifier addresses for
this fill-only run, replays the browser order, checks the exact exported
event and forks from the pre-fill snapshot. It emits the pins solely for
the test harness. A relay cannot supply its own trust anchor. Fresh blocks
can have different hashes. The tests retain the configured chain, vault
and code identity across runs.

```sh
export DSIG_THREADS=2
export SOLANA_EVIDENCE_DIR="$(mktemp -d)"
python3 dreggference/scripts/solana_fill_evidence.py "$SOLANA_EVIDENCE_DIR"
cargo test -j2 -p dreggference-wire --test solana_fill_evidence
```
