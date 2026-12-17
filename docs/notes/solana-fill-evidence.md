# What an Osaka checkpoint tells a Solana relayer

The [wire verifier](../../dreggference/crates/dreggference-wire/src/solana_fill/evidence.rs)
checks two possible histories of a native ETH order. The table below
uses the original empty-vault fixtures. The [named browser journey](solana-exit.md)
uses fresh orders and supports atomic or adjacent-block publication. The relayer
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

## Atomic publication on the existing vault

The solver signs one transaction whose initialization code calls
`fillSolanaIntentOnTarget` with all supplied ETH, then `commitRoot` with
zero value. Both calls go to the same independently selected vault.
The code checks their success and return widths, reverts on failure and
installs no helper runtime. The three events must come from the checked
vault. No helper code hash, new custodian or other signing role enters
the verifier.

The atomic call keeps another insertion from separating delivery from
its immediate root. On a discarded Anvil fork the test changes just the
second selector, observes the first success and second failure in the
call trace and checks a reverted receipt with no logs, unchanged vault
ETH balance and unchanged vault storage root. The ordinary direct fill
ABI still exists. A solver choosing it separately must arrange immediate
publication under the existing rules. This change supplies no evidence
for an old fill with intervening insertions, and does not guarantee
archive availability or finality.

One local fixture order inserted 100 wei at position 5. Each case included
two unrelated transfers before the fill. The separate transaction case
published after another transfer, and the atomic case put that transfer
after the combined call. Gas covers the solver's fill and publication
including creation in the atomic case. The control forks, setup, noise
transactions and withdrawal are excluded.

| Publication | Solver transactions | Target gas | Evidence |
|---|---:|---:|---:|
| Next block, DRGFEV04 | 2 | 149,418 | 4,356 B |
| Atomic, DRGFEV05 | 1 | 165,543 | 3,403 B |
| Atomic, no unrelated transfers | 1 | 165,543 | 3,235 B |

An atomic fill in the same setup at receipt index 128 needed 3,751 B.
A separate run at note position 255 with all prior deposits published
needed 4,313 B. Crossing from position 4,095 to 4,096 reduced the
witness from 4,182 to 3,635 bytes. All four variants verified against
the original browser order with the Rust verifier.

The SDK measures the signed v1 shape including growth
rent and a possible cursor close. A small indexed witness can start and
finish at cursor zero in one transaction. A larger one still uses the
resumable upload. In either case, the temporary account must be funded.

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
3. For a positive, verify successful type-2 receipts against the authenticated
   receipts roots. For an atomic receipt require exactly the ordered
   insertion, fill and publication logs. For two receipts in a single
   block enforce fill index below publication index. For adjacent blocks verify the parent hash, consecutive height
   and strictly increasing time before reading the parent's receipts root. Read the vault's insertion and
   [Solana fill](../../dreggference/lean/Dreggference/Evm/DreggFiVaultCrossChain.lean#L109)
   logs. The call declares 99 and delivers 100 wei. The actual amount
   reconstructs the proceeds commitment. Retain all 32 bytes of the winning
   payout, including the high twelve. Rebuild the depth-16 quaternary root
   from the inserted note, its occupied left siblings and canonical
   empty subtrees to the right. Check that the authenticated publication
   has count exactly index + 1, the reconstructed root and matching
   publication timestamp. The fill timestamp is checked against its own
   header. Publication may come after expiry. The insertion must still
   be the last note covered by the root.
4. For a negative, require target time strictly past expiry. Check for a
   trie gap at `keccak256(keccak256(fillKey || uint256(103)))` under the
   authenticated storage root. Both target ABIs share [mapping
   103](../../dreggference/lean/Dreggference/Evm/DreggFiVaultHelpers.lean#L70).
   Any present value blocks this negative result. This interpretation
   assumes the sentinel cannot be cleared. A missing response, a truncated
   path or a different event supplies no evidence for recovery.

## Optional Solana adapter

The [standalone SBF program](../../dreggference/crates/dreggference-fill-adapter/src/lib.rs)
moves the modeled boundary to a **head account** the adapter itself owns
and advances ([light.rs](../../dreggference/crates/dreggference-fill-adapter/src/light.rs)).
Its first 212 bytes carry `DRGXCP02`, the Spine scope, the 92-byte pin
(execution block, chain id, vault, code hash), the finalized beacon root
and slot, the genesis validators root and the observation ceiling; 53
more hold the network (current sync committee root, trust window, fork
slot, signing version, layout). The adapter's upgrade authority anchors
a head at a beacon bootstrap it trusts (opcode 9). Anyone may seal a
committee (10) and advance the head (12) with a sync-committee update the
program checks on chain: SSZ openings, the BLS aggregate through the
SIMD-0388 syscalls and the compiled Lean admission decision. A pending
`DRGXIN02` head, or any other account, is not a tip. The receipt checks
read the tag, size and pin.

The [SDK packet builder](../../dreggference/crates/dreggference-sdk/src/spine_vault/origin/adapter.rs)
has the relayer and a fresh ephemeral key sign a single v1 packet. They
create an adapter-owned result, supply the witness and close the
account atomically for small first-leaf and absence proofs. A larger
positive or negative witness can use a signed upload and a final
verify-and-close packet. Opcodes 5 and 6 also accept a complete witness
at offset zero in the account creation packet. When using a
[historical cursor](solana-history.md), its signer can close it in
that same packet. See [storage and costs](solana-origin.md#checking-the-target-witness-in-sbf).

| Opcode | Effect |
|---|---|
| 1 with inline first insertion | Write `DRGXC101`, Spine scope, actual u128 BE, 16 zeros and the singleton leaf |
| 2 with inline gap | Write `DRGXCA01`, Spine scope, intent ID and execution block hash |
| 3 | Close the signed result or unfinished stage, return its balance |
| 4 with u32 LE offset and chunk | Append to an ephemeral signed `DRGXUP01` stage |
| 5 with u32 LE offset and final chunk | Verify complete fill evidence, then shrink the stage to its authenticated record |
| 6 with the same framing | Verify post-expiry absence and shrink to a gap record |
| 9 with lane, anchor header, committee root and branch, network | Upgrade authority anchors a head |
| 10 | Seal a staged `DRGXSC01` committee under the SSZ root of its keys |
| 12 with committee count and expected block | Advance a head by a checked light-client step staged as `DRGXLU01` |

The nonzero record uses `DRGXC102`. The first four padding bytes carry
the position as u32 BE. Occupied left siblings follow the 104-byte header.
The origin stores these extra fields only on the strict route. The
program checks the exact record length and tag. An incomplete stage
cannot be substituted for either kind of terminal record.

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
`DRGFEV02` adds one RLP byte string containing exactly the occupied
left siblings, lowest level first and left-to-right within a level.
Use `--legacy --position 5` for this framing. `DRGNAE01` carries the
fill-key storage path.

The default `DRGFEV03` instead carries two pairs of transaction index
and ordered trie proof, then a byte string containing the frontier.
`DRGFEV04` inserts the parent header just before those pairs. The
common header and storage proofs concern the publication block. Each
index is a canonical unsigned integer. Its trie key is the RLP encoding
of that integer, so index zero encodes as 0x80 and 128 as 0x8180.
The proof consumes only hashed children, since inline children are
present in the authenticated parent. Extra nodes are rejected.

`DRGFEV05` has one canonical transaction index, one ordered receipt
proof and the frontier. The wire unit test compares its full reconstructed
852-byte fill, committed root and singleton outbox record against the
adjacent-block fixture and rejects a different header pin, tag, receipt
index, trie node or frontier. Reproduce the atomic fixture with
`--position 5 --atomic`. The quiet control also sets `--before 0 --between 0`.

The fixtures exercise transaction indices 2 and 4, then 128 and 130,
and an adjacent-block pair at indices 2 and 1. To regenerate the large
case with a populated storage trie, pass `--position 255 --publish-each
--delayed`. Its 5,262-byte fill and 3,850-byte gap both took three
signed packets through settlement including the reservation. The
65,535-byte parser cap is not a guarantee that every admissible trie
shape fits one SBF verification crank. The decoder bounds the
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

The [Rust generator](../../dreggference/crates/dreggference-sdk/tests/support/fill_evidence.rs)
produces fresh delayed-publication (`DRGFEV04`) witnesses. It uses local
Foundry Anvil and the existing Lean vault artifacts. If the artifacts are
missing, use the [vault emission
instructions](../../dreggference/evm/README.md#L305). The generator starts
its own loopback Anvil, initializes placeholder verifier addresses for
this fill-only run, fills the order after unrelated deposits, checks the
exact exported event and forks for the three absence cases. It emits the
pins solely for the test harness and checks every output with the same
verifier. A relay cannot supply its own trust anchor. Fresh blocks have
different hashes.

```sh
cargo test --locked -p dreggference-sdk --test personal_continuation -- --ignored --exact fill_evidence_on_local_osaka
```
