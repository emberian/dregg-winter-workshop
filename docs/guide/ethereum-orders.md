# Orders from Ethereum

Alice has ETH and wants SOL in an account of the ledger. She locks the ETH in an escrow contract, under terms that name one deposit. A solver makes that deposit and takes the ETH. There is no wrapped token and no pool of bridged funds.

**Status:** nothing is deployed on Ethereum, and nobody can use this yet. The vault's side is in the vault program and runs on local Solana networks. The escrow's bytecode is compiled and proved in Lean, and has run in our model of the EVM on calls made for real records of that program. It has never been on an Ethereum node, public or local. No software for the gate's members or for a solver exists.

## The way of an order

1. **Fund.** Alice calls the escrow with the terms and the ETH. The order's id is the Keccak-256 hash of `DRGXC/TERMS/v1` and the 376 bytes of terms.
2. **Fill.** A solver sends `FILL` (67) to the vault program. It makes exactly the deposit that the terms name, and writes a permanent record beside it: filled, for this payee, at this time.
3. **Or expire.** After the order's time anybody sends `EXPIRE` (68), and the record says expired.
4. **Settle.** Anybody shows the record to the escrow. It pays the solver for a fill and Alice for an expiry.

An order has one record account, so it is filled or expired and never both (`SolanaSquaredBook/OrderFill.records_agree`). A filled order is in the vault's queue as its terms say (`filled_is_delivered`), and an expired one never is (`expired_is_not_delivered`).

## The escrow

`dreggference/lean/Dreggference/Evm/OrderEscrow.lean` is the contract, compiled to EVM bytecode from Lean. `escrow_outcome` is about those bytes: a call that ends well funds a new order with its amount, or closes a funded one and pays once, by a record that its gate knows.

| Function | Selector | Call data |
|---|---|---|
| `fund` | `0xb60d4288` | selector, `DRGXC/TERMS/v1`, the 376 bytes of terms: 394 bytes, with the ETH |
| `settle` | `0x11da60b4` | the same, then `JSP2REV1/ACCOUNT/v1`, the program, the genesis hash, the record's address, its 101 bytes: 610 bytes |

The escrow asks one question of one contract: `known(leaf)`, selector `0x1f414f7f`, for the hash of those record bytes.

**There is no refund by Ethereum's clock.** An expiry is a record too, so a refund cannot race a fill. The price is that the ETH waits for as long as Solana or the gate does. If the gate's members never speak, or an expiry lies years ahead, the ETH stays where it is: the escrow asks only that the expiry is later than now.

A refused call reverts with four bytes, the number of its reason:

| Code | |
|---|---|
| 1 | The call data has another length |
| 2 | A tag is not the one above |
| 3 | The terms name another escrow or vault, or the record another program or cluster |
| 4 | A field that the vault's program does not read, or the record of another order |
| 5 | `fund`: the caller is not the maker of the terms. `settle`: a fill for nobody |
| 6 | The ETH sent is none, or not what the terms say |
| 7 | `fund`: the expiry has passed. `settle`: the record's time does not fit its kind |
| 8 | `fund`: this order was funded before. `settle`: it is not funded, or settled already |
| 9 | The gate does not know the record |
| 10 | The payment failed |

## The gate

The gate says which records exist on Solana. The escrow takes its address when it is deployed. Two gates are written.

**Members.** `vouch`: `t` of a list of members have sent it the leaf (`vouch_said`). **Whoever controls `t` members can have an order settle wrongly.**

**Proved roots.** `dreggference/lean/Dreggference/Evm/WhirOrderGate.lean` is a gate with no members. It is pinned to a proof verifier, a key, the vault program and the genesis hash, and anybody may call it.

| Function | Selector | |
|---|---|---|
| `admitBatch(bytes32 root, uint64 seq, bytes proof)` | `0x4b2db8f6` | Asks the verifier `verifyReceipt(key, statement, proof)`, the statement being the Keccak-256 hash of five words: `DRGXC/RECORDS/v1`, the program, the genesis hash, `seq`, `root`. On `true` it marks the root. Batches go in any order, and the gate keeps the highest `seq` |
| `proveLeaf(bytes32 root, bytes32 leaf, uint256 index, bytes32[16] siblings)` | `0x88f98798` | The root is marked and sixteen Keccak-256 pairs lead from the leaf at `index` to it: it marks the leaf |
| `known(bytes32)`, `admitted(bytes32)`, `latest()` | `0x1f414f7f`, `0x43a4e56c`, `0x52bfe789` | Whether a leaf is marked, whether a root is, the highest `seq` |

`whirOrderGate_outcome` is about its bytes. `grounded_step` and `grounded_reached`: every marked leaf is sixteen levels under a marked root, and every marked root is one that the verifier accepted a proof for. `settled_grounded`: an order that the escrow settled showed a record under such a root.

**The gate proves what its verifier proves, and the verifier that exists does not prove finality.** `WhirKeccakVerifier` checks an opening of a polynomial commitment. The commitment and the claims come inside the proof, and the key names only the opening's schedule, so it accepts an opening of any table under any statement. Pinned to it, the gate admits any root from anybody who runs the prover. `evm-order-gate` (`WhirOrderGateRun.lean`) settles the two orders of the Solana program's test through a real opening; its last part takes a second opening, made by the same command for a root over a fill that no program wrote, and has the escrow pay a stranger by it. **Do not deploy this gate pinned to an opening verifier.**

Gas under Jaune, with the opening verifier pinned (`Johnson128`, `2^16` variables, a 47,320-byte opening). The second column adds 21,000 and the call data.

| Call | Gas | As a transaction |
|---|---:|---:|
| `fund` | 23,454 | 49,498 |
| `admitBatch`, once for a tree of up to 65,536 records | 1,901,825 | 2,677,889 |
| `proveLeaf`, once a record | 27,024 | 57,420 |
| `settle`, filled | 46,087 | 75,515 |
| `settle`, expired | 21,085 | 50,273 |

Of `admitBatch`, about 1.84 million is the verifier's own run. A verifier of a circuit runs an opening like this one and the circuit's checks before it.

**Under `KeccakSlabVerifierJ128` a batch is admitted in two transactions.** That verifier's whole run on the records circuit is about 22.3 million gas, and a transaction may have `2^24` = 16,777,216 since Osaka ([EIP-7825](https://eips.ethereum.org/EIPS/eip-7825)). A node's pool has a second limit: go-ethereum takes no transaction over 131,072 bytes (`txMaxSize`), and the key and the proof of this batch are 130,030 bytes together. The deployed verifier (`KeccakSlab.stagedJ128`, `KeccakSlabVerifier.lean`) has a second entry, and the envelope is divided where the proof's sumchecks end and the opening of the commitment begins.

`stageFront(bytes32 key, bytes32 statementsRoot, bytes front, bytes32 callDigest)` at the verifier takes the first part: the key's length, the key, and the proof up to the opening (its 44-byte header, its public block and both sumchecks, about 2.5 kB). It runs the envelope's checks up to the opening, refuses unless they read `front` to its last byte, and marks the Keccak-256 hash of the key's digest, the statements root, `callDigest` and the head of the call that the opening is made with: its selector, the 64 words that the checks leave with the proof's cursor set to 44, and the offset of the call's `bytes`. It returns the 64 words. `admitBatch` at the gate then carries the whole call as its `proof`: that head, and as the call's `bytes` the proof's 44-byte header and the opening. The verifier hashes the call, looks for the mark of that hash under that head, and runs the commitment contract on exactly those bytes. With no mark it refuses, and the gate marks the root as before.

Whoever sends them reads the 64 words by a call of `stageFront` with any digest, makes the opening's call from them, and sends `stageFront` with that call's hash. The digest is the sender's choice and the head is not: the head is what the checks computed from the key, the statement and `front`. It holds the transcript's state and the root of the commitment, and the commitment contract refuses a call whose header has another root, so the second part cannot open something that the first part's challenges did not follow. A mark says only that these checks passed for this key and statement, so anybody may send either transaction, and a mark is good for any number of admissions.

| Call, on a batch of two records (key 58,320 bytes, proof 71,706 bytes) | Gas | As a transaction | Call data, bytes | Signed, bytes at most |
|---|---:|---:|---:|---:|
| `stageFront` | 12,120,843 | 12,621,831 | 60,996 | 61,237 |
| `admitBatch` | 10,092,777 | 11,241,077 | 71,588 | 71,831 |

The last column is the type-2 transaction with its chain, fees, nonce, value and signature at their full widths. `evm-order-gate run` and `evm-crosschain-deploy run` send every transaction with `2^24 - 1` gas and fail when one that should succeed does not finish in it or is 131,072 bytes or more by that count, or when a refusal is not a revert inside the gas. The second creates the five contracts through the factory under the same two limits, and `deploy-crosschain-escrow.mjs` holds its rehearsal on a private node, and what it sends to a chain, to them: the largest creation, `KeccakSlabPcs`, is 4,428,547 gas and 20,353 bytes on the node. The test `the_escrow_settles_by_the_records` proves a batch, runs the first, and reads the gas and the bytes of every transaction from its report. `Crank.admit_staged_sound` (`KeccakSlabSound.lean`) is about the bytes: a finished `admitBatch` whose proof is such a call ran the commitment contract on it with the answer 1, and either an earlier finished `stageFront` at the verifier, for the gate's key and this batch's statements root, was given that call's hash, read its `front` to the end and computed that call's head, or two byte strings that the theorem names have one Keccak-256 hash.

What is missing is a circuit with an EVM verifier whose key fixes the circuit and whose public input is the statement. The circuit has to say that `root` is over the record accounts of `program` in a bank that the cluster of `genesis` finalized. A gate that was retired with the Solidity contracts made those checks on the EVM itself, for about 62 million gas a bank: the certificate, the footer that names the bank, the lattice hash of the changed accounts, the program's code and the record's address ([its note](../notes/solana-bank-gate.md)). The same checks as circuits are in `panzk/lean/Solana` and `panzk/lean/PanZk/Solana`, with a receiver of one slot's four proofs (`Solana.SlotReceipt`). None is joined to a tree of records or to an EVM verifier.

## The terms

Numbers are big-endian. `dsig-v2/crates/dsig-solana-wire/src/vault_order.rs` parses them.

| Bytes | |
|---|---|
| 0..32 | The origin's scope: the name that this escrow was deployed with. Not zero, and not the target's |
| 32..64 | The target's scope: the Keccak-256 hash of `DRGPOOL5/SCOPE/v1`, the vault program, Solana's genesis hash and the vault |
| 64..96 | A nullifier of the origin |
| 96..128 | The origin's asset. Zero for ETH |
| 128..144 | What the maker gives |
| 144..176 | The target's asset. Zero for SOL |
| 176..192 | What the maker asks, in lamports |
| 192..224 | The hash of the invoice |
| 224..256 | **The maker's Ethereum address**, after 12 zero bytes. Only this address can fund the order, and it has the ETH back if the order expires. `dreggference_wire` calls the field `owner_root` |
| 256..288 | The hash of the invoice again |
| 288..296 | Expiry, in Unix **seconds**. Nothing bounds it from above: a time in milliseconds locks the ETH for good unless somebody fills the order |
| 296..344 | Not read by the vault |
| 344..376 | A nonce. Not zero |

The **invoice** is 130 bytes: `SSQINV01`, the scope (32), lamports (8, little-endian), the account in the ledger (50), and who has the lamports back should the vault freeze before a batch takes them (32). The maker fixes that last field. If the solver could, it would be paid by the escrow and have its lamports back too (`tooth_depositor_names_the_holder`).

## For a solver

Before you fill, look on your own Ethereum node that the escrow is funded for this id and that the block is final. The vault program knows nothing of the escrow and will take your deposit for an order that nobody funded.

## What the proofs about Ethereum say

Besides the escrow, `dreggference/lean` proves what a receiver learns from proofs about Ethereum itself: a light client of the beacon chain, and blocks, transactions and state tries of the EVM. Each such theorem ends in "this happened, or two of these byte strings have one hash", where the list is written out from the objects in the statement. It never ends in "or some collision exists": two inputs with one Keccak-256 or SHA-256 digest exist by counting, so such an ending would say nothing. Whoever holds the objects can compute the list and check that no two of its members collide.

* **The light client** (`Finality/EthereumChain`). Under the light client's assumptions (`Beacon`, `Honest`, a trusted checkpoint), the store a receipt reaches holds a finalized header of the canonical chain, at its slot, with its execution state root (`receipt_final`). Two receipts from one checkpoint at one slot agree on both (`finalized_binds`). The list is `receiptSeen`: the SSZ blocks of the bootstrap, of each update's headers and branches, of the committee that signed it, and of what the chain's own branches open.
* **One transaction between two state roots** (`Evm/TxPlainCircuit.plain_root`, `TxSigCircuit.plain_root_signed`, `TxCallCircuit.call_root`, `Weth9Tx.tx_root`). On every Jaune state held by a trie with the published root before, `Transaction.run` succeeds with the published gas, and a trie with the published root after holds the state after it. The list holds the nodes of the paths the witness opens and of the trie before, the touched addresses and slots, and the state's addresses and codes (`plainSeen`, `callSeen`, `txSeen`).
* **A chain of transactions in the recursive cycle** (`TxCycle.receipt`, `TxPlainCycle.plain_transfers`). Jaune's fold of the named operations ends at a state held at the receipt's root. If it does not, there is a clash at one step: in that step's list, on the prefix the fold had reached (`ChainClash`).
* **A whole block** (`BlockTrie.block_root`, `BlockState.block_state`, `BlockFlat.block_flat`). Jaune's `Block.runBody` succeeds, and a trie with the circuit's public root after holds the state after it. The list holds the openings' and trie's nodes and the touched keys (`blockSeen`), and every operation's statement adds the codes that its proof compares with code hashes, on the prefix where it runs (`Stmts.seenAlong`).

Building `Dreggference.Evm.NamedCollisions` refuses any theorem of these modules that states or assumes an unnamed collision, in its statement or in one of its premises.

Where a circuit's witness supplies the openings, the theorem says that some openings under the public root exist, and makes its claim about those (`∃ z, PlainOk pubIo new z ∧ …`). The stronger form computes the openings from the witness itself; it is not built.
