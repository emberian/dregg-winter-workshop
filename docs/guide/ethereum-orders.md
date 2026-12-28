# Orders from Ethereum

Alice has ETH and wants SOL in an account of the ledger. She locks the ETH in an escrow contract, under terms that name one deposit. A solver makes that deposit and takes the ETH. There is no wrapped token and no pool of bridged funds.

The **solver** has been exercised on private test networks. There is no public deployment here. The proved-root gate relies on a separate authority to register the anchors of Solana batches. A certificate of Solana's validators has to stand behind the bank hash in an anchor. The records in it are the authority's word.

## The way of an order

1. **Fund.** Alice calls the escrow with the terms and the ETH. The order's id is the Keccak-256 hash of `DRGXC/TERMS/v1` and the 376 bytes of terms.
2. **Fill.** A solver sends `FILL` (67) to the vault program. It makes exactly the deposit that the terms name, and writes a permanent record beside it: filled, for this payee, at this time.
3. **Or expire.** After the order's time anybody sends `EXPIRE` (68), and the record says expired.
4. **Settle.** Anybody shows the record to the escrow. It pays the solver for a fill and Alice for an expiry.

An order has one record account, so it is filled or expired and never both (`SolanaSquaredBook/OrderFill.records_agree`). A filled order is in the vault's queue as its terms say (`filled_is_delivered`), and an expired one never is (`expired_is_not_delivered`).

## Token funding

For an ERC-20 order the recipient calls `NamedCrosschainInvoice::issue_token` with the token address. The maker checks the signed request, approves the configured `TokenOrderEscrow` for the exact base-unit amount and sends the packed `fund()` call **with zero ETH**. The vault still requires zero in bytes 96..128. The origin commits to the chain ID, the escrow, its gate and the token. The ETH entry point rejects a token request.

The companion token escrow and the delivery contract of the way back are Solidity implementations. The Lean theorem below covers the native escrow. The integration test uses a six-decimal test token. Check the actual asset, proxy and transfer behavior before choosing a token.

## Check a private note in the receiving wallet

On a proof network, open **Private bridge desk**, select **Pay @handle or @org/pay** as the destination and choose **Build a bridge invoice**. Use your own public `@handle` and **New preview**. Enter the agreed route, billing pin, maker, refund address, amount, landing fee and source expiry. Compare the directory owner, payment address digest, net SOL and fee with your agreement. Choose **Save my note request**. Only a wallet that can open the note can save it. The request stays encrypted in this browser.

The preview sends nothing. Obtain the separate billing signature and verify the deployment independently before funding. The private solver request contains the opening and discovery record. Keep it private and copy it before closing the preview if you need it for the solver.

After reopening the same wallet, return to the drawer and expand **Check saved note**. Enter your independently trusted Solana RPC for the pinned network. Leave **Landing batch** blank and choose **Check note credit**. The wallet searches up to 128 recent batches after the request, starting with the newest. You can also enter a specific batch to check only that payment. A successful check links to the batch and shows the transaction digest. The node sees the box and batches you read. This requires a direct connection.

Choose **Open in Your notes** to find the same payment in the wallet. If your notes are hidden, choose **Show my notes** only if you want this page to see them. The wallet matches the note commitment and amount and reports its spent status at the batch shown. The selection stays in this tab and clears when you disconnect. **Pay privately** lets the wallet choose an eligible note for each payment.

A verified credit means this wallet can open the exact native note from the first use of the box. The check requires the original handle, owner, record version, payment key and notes account. It checks both legs and the fee against the batch and opens the box under the finalized vault. A reused box, changed directory entry, missing record or unavailable history leaves the check inconclusive. Check promptly. The V3 reader follows up to 128 later headers and the earlier vault format keeps a limited digest history.

The source expiry applies to the order. A later note check cannot establish when or whether an escrow was funded, filled or settled. The credit also says nothing about whether the note has since been spent.

## The escrow

`dreggference/lean/Dreggference/Evm/OrderEscrow.lean` is the contract, compiled to EVM bytecode from Lean. `escrow_outcome` is about those bytes: a call that ends well funds a new order with its amount, or closes a funded one and pays once, by a record that its gate knows.

| Function | Selector | Call data |
|---|---|---|
| `fund` | `0xb60d4288` | selector, `DRGXC/TERMS/v1`, the 376 bytes of terms: 394 bytes, with the ETH |
| `settle` | `0x11da60b4` | the same, then `JSP2REV1/ACCOUNT/v1`, the program, the genesis hash, the record's address, its 101 bytes: 610 bytes |

The escrow asks one question of one contract: `known(leaf)`, selector `0x1f414f7f`, for the hash of those record bytes.

**Existing deployments remain record-only.** They require a Solana expiry record before returning the maker's funds. No deployed gate supplies an epoch window. The ordinary native bundle still uses the record-only escrow.

The epoch profile uses `clockEscrow` for ETH and `TokenOrderEscrow` for an exact-transfer token. The gate must publish a positive settlement period and an absolute stop time through `epochWindow()`. Verify the gate, escrow code hashes, stake table and both times before funding. The order's Solana fill deadline plus the settlement period must fall strictly before the stop time. A slot outside the enrolled epoch cannot be admitted even if the Ethereum clock has yet to reach the stop time.

New `TokenOrderEscrow` deployments take seven constructor arguments. Supply the token, gate, program, genesis, vault, settlement period in seconds and gate stop time. For an epoch gate, the times must match its two published values. For the authority-backed `WhirOrderGate` only, pass `3600` and `2^64 − 1` explicitly. This selects a one-hour settlement period without an epoch stop. Check the gate's code independently. The constructor checks its unknown-selector reply as a compatibility check, which does not identify its code.

After the settlement period, anyone may call `refund()` (selector `0x590e1ae3`) followed by the original 390 funding bytes, with zero value. The maker receives the funds without a gate call. A proved record can still settle until the order closes. The first successful payment closes the order for both routes. A solver needs enough time for finality, proving and transaction inclusion. A Solana fill alone no longer guarantees reimbursement.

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

**Proved roots.** `dreggference/lean/Dreggference/Evm/WhirOrderGate.lean` is a gate with no members. It is pinned to a proof verifier, a key, the vault program, the genesis hash, an authority and a certificate verifier. Anybody may call it, except for `setAnchor`.

| Function | Selector | |
|---|---|---|
| `setAnchor(bytes32 anchor, uint64 seq, bytes32 root, bytes32 bankHash)` | `0x6aa27acd` | **The authority alone.** The certificate verifier has `bankHash` for the slot `seq`, and `anchor` is the BLAKE3 digest of `seq`, `root` and `bankHash` under the program and the genesis hash. It marks the anchor |
| `admitBatch(bytes32 root, uint64 seq, bytes32 anchor, bytes proof)` | `0x651b18ea` | Asks the verifier `verifyReceipt(key, statement, proof)`, the statement being the Keccak-256 hash of six words, `DRGXC/RECORDS/v1`, the program, the genesis hash, `seq`, `root`, `anchor`. On `true` it marks the root. Batches go in any order, and the gate keeps the highest `seq` |
| `proveLeaf(bytes32 root, bytes32 leaf, uint256 index, bytes32[16] siblings)` | `0x88f98798` | The root is marked and sixteen Keccak-256 pairs lead from the leaf at `index` to it: it marks the leaf |
| `known(bytes32)`, `admitted(bytes32)`, `latest()` | `0x1f414f7f`, `0x43a4e56c`, `0x52bfe789` | Whether a leaf is marked, whether a root is, the highest `seq` |

`whirOrderGate_outcome` is about its bytes. `grounded_step` and `grounded_reached`: every marked leaf is sixteen levels under a marked root, and every marked root is one that the verifier accepted a proof for. `settled_grounded`: an order that the escrow settled showed a record under such a root.

**Use the records circuit.** An opening verifier alone allows a prover to choose a table unrelated to the vault. The staged verifier checks the records circuit under the deployed key and binds the root, program, genesis, sequence and registered anchor.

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

The last column is the type-2 transaction with its chain, fees, nonce, value and signature at their full widths. `evm-order-gate run` and `evm-crosschain-deploy run` send every transaction with `2^24 - 1` gas and fail when one that should succeed does not finish in it or is 131,072 bytes or more by that count, or when a refusal is not a revert inside the gas. The second creates the six contracts through the factory under the same two limits, and `deploy-crosschain-escrow.mjs` holds its rehearsal on a private node, and what it sends to a chain, to them: the largest creation, `KeccakSlabPcs`, is 4,428,547 gas and 20,353 bytes on the node. The test `the_escrow_settles_by_the_records` proves a batch, runs the first, and reads the gas and the bytes of every transaction from its report. `Crank.admit_staged_sound` (`KeccakSlabSound.lean`) is about the bytes: a finished `admitBatch` whose proof is such a call ran the commitment contract on it with the answer 1, and either an earlier finished `stageFront` at the verifier, for the gate's key and this batch's statements root, was given that call's hash, read its `front` to the end and computed that call's head, or two byte strings that the theorem names have one Keccak-256 hash.

**The authority remains responsible for the root**: that the tree contains the records of the named bank. The circuit ties the public inputs to a bank hash through the registered anchor, and the certificate verifier ties that bank hash to Solana's validators. Nothing reconstructs the records from Solana accounts.

### What a certificate adds, and what it does not

`setAnchor` takes a bank hash only if [`AlpenglowCertVerifier`](../../dreggference/lean/Dreggference/Evm/AlpenglowCertVerifier.lean) has it for that slot. Anybody can bring the certificate, by one call of `finalize()`:

| Function | Selector | |
|---|---|---|
| `finalize()` | `0x4bb278f3` | Packed call data (`finalizeC` in that file has the layout): the slot, the BlockId, one or two aggregate signatures, the table of voters, a bitmap for each signature, and the opening of the BlockId, which is its tree and five data shreds |
| `finalizedBank(uint64 slot)` | `0xcfdb00e6` | The bank hash finalized at the slot, or 0 |
| `pinned()` | `0xc3543eb4` | The Keccak-256 hash of the table, the number of voters, the shred version, the epoch's first slot and the number of its slots |

The table has to hash to the pinned one. The signers of the notarization need four fifths of the stake, or three fifths with a finalization signed by three fifths. Their keys are added up and each signature is checked with the precompiles of EIP-2537. The BlockId is opened to the footer's bank hash as `consensus/src/footer.rs` does it. `verifier_outcome` is about the compiled bytes: a call that ends well stored a bank hash that `Votor.receive` gives for the pinned table, or it showed another table with the same Keccak-256 hash. `anchors_certified` (`CertifiedAnchors.lean`): every anchor of the gate is the digest of a slot, a root and a bank hash that the table finalized at that slot.

**A certificate says nothing about the root.** Validators sign the slot, the BlockId and the shred version. The BlockId opens to the bank hash, and the bank hash names no tree of records. For a finalized slot any record at all opens under some root whose anchor passes these checks (`tooth_certificate_leaves_root_free`), also a record that no program wrote and that pays its author. That is why only the authority may call `setAnchor`: **an authority that lies about a root can have every funded order settle wrongly**. The certificate takes one lie away from it, a bank hash that Solana never finalized. To take the other away, a proof would have to open the slot's account changes under the bank hash. The circuits for that are in `panzk/lean/PanZk/Solana` (`BankOpen`, `Fold`), and no contract checks one.

**The table is good for one epoch**, about two days. The contract refuses slots outside it. Nothing here derives the next epoch's table, and what the validators sign does not name it. So a deployment registers no anchor after its epoch ends, and an order that is still open then waits for ever at that gate, since the escrow has no refund by Ethereum's clock. A maker compares `pinned()` with the stakes that Solana has for the epoch before funding, and funds only what can settle inside it.

**What else is taken for granted**:
* Fewer than a fifth of the pinned stake is faulty (`Votor`).
* Each key in the table had a proof of possession. Without one, a voter who chooses a key after seeing the others' can cancel them and sign alone for all. Solana's vote program checks the proof when a key is registered. Neither the deployment tool nor the contract does.
* The EVM's precompiles compute what Jaune's model of them computes. The curve in the theorem is Jaune's. The Solana receiver of this repository uses another implementation of it (`Dsig.Bls12381.blsVerify`), and no theorem says that the two agree. `alpenglow-cert` has both check one mainnet certificate.
* No two of the byte strings hashed for the BlockId have one SHA-256 hash in the first 20 bytes, which is all that Solana's tree reads (`AlpenglowBlock.open_binds`).

Gas under Jaune, the certificate being mainnet's of slot 482,658,308 (432 of the 644 voters of the epoch signed, in one round):

| Call | Gas | As a transaction | Call data, bytes |
|---|---:|---:|---:|
| `finalize`, 644 voters, 432 signers | 792,636 | 2,796,320 | 71,090 |
| `finalize`, 1,216 made voters, all signing, two rounds | 2,701,076 | 4,996,120 | 130,720 |
| `setAnchor` | 47,724 | 70,500 | 132 |

**The size of a transaction is the limit, not the gas.** A voter is 104 bytes of table and a bit in each bitmap, so 1,216 voters fit 131,072 bytes beside this block's opening and 1,222 do not. Votor allows 2,000. A larger table needs a contract that takes it in parts.

`lake exe alpenglow-cert REPOSITORY` in `dreggference/lean` runs the bytes on that certificate, and expects a revert for a change in each part of the call. `evm-crosschain-deploy certificate REPOSITORY DIR` writes the epoch's voters, which `DIR/setup.json` takes under `voters`, and the call of `finalize()`.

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

## Run a solver

The [Anvil and LiteSVM test](../../panzk/crates/solana-squared-node/tests/crosschain_solver.rs) shows how to create the private configuration, supply a signed invoice, prove a wallet exit and restart after a checkpoint changes. It supplies its own anchor and block checkpoints. The certificate is one of Solana's mainnet while the ledger is a private one, so the bank hash and the record are of two different chains. The gate cannot tell, and leaves it to the authority. It uses a local chain with ID 8453.

Build the node's `crosschain-solver` binary and start one process per vault, chain and asset. `--once` takes one look. A waiting order needs further iterations. An error on one file leaves the others running.

```sh
cargo build --release -p solana-squared-node --bin crosschain-solver
target/release/crosschain-solver --config /private/solver.json
```

The [configuration and request types](../../panzk/crates/solana-squared-runtime/src/crosschain_solver/service.rs) are JSON. A field of type `[u8; N]` is an array of N byte values. Fields ending in `_hex` are unprefixed hex. Paths are relative to the working directory. Use a private configuration and state directory. The payer file is a Solana key in the node's format. Use a dedicated signing RPC with a funded solver account, a spending limit and permission to send only to the intended contracts. The client requests type-2 transactions with an empty access list.

| Configuration | What to supply |
|---|---|
| `network`, `payer_key`, `genesis` | The network manifest, local payer key path and Solana genesis hash. The LiteSVM rehearsal uses the vault namespace for genesis. Use a vault that implements instruction 67. |
| `chains`, `relayer`, `chain_id` | Independent trust pins and sources in the node's [chain](../../panzk/crates/solana-squared-runtime/src/chains.rs) and [relayer](../../panzk/crates/solana-squared-runtime/src/chain_relayer.rs) formats, and the EVM chain to trade on. Configure Ethereum's committee, fork schedule and Beacon and execution endpoints. For rollups include parent chain 1, list the rollup IDs in `chains.rollups`, and provide their execution endpoints. Base (8453) uses OP Stack. Robinhood (4663) uses Orbit. A block checkpoint alone covers that block and its ancestry. |
| `signer_rpc`, `payee` | Operator-controlled EVM signer endpoint supporting `eth_sendTransaction`, `eth_call` and historical `eth_getProof`, and its account address. |
| `escrow`, `gate`, `verifier`, `delivery` | Each has `address` and `code_hash` of the expected runtime. Verify deployment parameters and pins independently. `evm-crosschain-deploy emit DIR` supplies the native contracts, `records.wprg` and the records key digest. |
| `records_wprg`, `vk_digest`, `token` | Path to the circuit, trusted digest and token address. All-zero token selects native ETH. For a token, deploy [TokenOrderEscrow](../../dreggference/evm/src/CrosschainOrders.sol) with the intended asset and gate. Its domain includes both contracts and the token. Use only exact-transfer assets. |
| `max_debit_lamports`, `max_landing_fee`, `extra_lamports` | Per-order debit cap, landing fee ceiling and allowance for Solana fees and rent in lamports. |
| `buy_per_sol`, `sell_per_sol`, `min_spread`, `extra_cost`, `max_fee_per_gas` | Local prices per SOL, minimum spread and additional costs in asset base units. Gas ceiling is always wei per gas. For token orders include the gas budget converted to token units in `extra_cost`. |
| `orders`, `state` | Separate directories for requests and private restart data. Keep the same payer, route and state across restarts. Only one process may hold the state lock. |

Publish requests by atomically renaming a complete file into `orders` with a `.json` extension. Keep the request available until its payment is final.

* **Fill** (`kind = "fill"`). Supply `order_data_hex` from `Plan::order_data`, the `PaidNote` opening, and the `ShieldedRecordWire` discovery record. For a named invoice the payer first checks the signed request and directory. The solver needs neither the handle nor a spending key. The escrow transaction alone omits the invoice opening. The daemon watches the order's storage slot and checks the contract code and funding proof against the independently followed block. After the vault deposit reaches the ledger it submits `LandNote`.
* **Reimburse**. Add `batch` to the fill file with `seq`, `bank_hash`, `anchor`, `index` and sixteen `siblings` from the leaf up. `seq` is the slot of the bank. Somebody sends that slot's certificate to `finalize()`, and then the authority must register the anchor. The solver reconstructs the root from its own vault record, proves the statement, submits `stageFront` and `admitBatch`, opens the leaf and settles. The solver cannot register anchors.
* **Cash out** (`kind = "cashout"`). After receiving the note, the wallet authorizes a `ShieldedExit`. Supply `to`, `lamports`, `fee`, `spend_wire_hex` and `change`. The solver relays the proof and claims the exit from the settled batch. The holder keeps the spending key.
* **Deliver** (`kind = "deliver"`). Supply `terms_hex` of an order from the ledger ([below](#from-the-ledger-to-ethereum)). The solver checks that its lamports are locked, the price and the contract's code, pays by `deliver`, and hands in the receipt once the network follows a final block that has it. The lamports are paid on Solana to an address of this order's, and go on to the payer. For tokens the solver must approve `OrderDelivery`. Keep the request until the `.collected` marker appears.
* **Refund** (`kind = "refund"`). Supply `terms_hex`, the refund `note` and its `record`. After the order's time the solver shows a final block without the receipt. It earns nothing by this, and anybody else can do it at any node.

**Solana finality.** By default the operator trusts the Solana endpoint's finalized account reads. To require account proofs too, build with `--features slot-receipts` and pass `--slot-receipts checkpoint.json`. Supply `genesis`, `capture_root`, `first_slot`, `carrier` and `directory`. Use an independently held checkpoint with the capture's parent bank, blockhash and voter set. Run `slot-receipt stream` with `--level standard-128`, the input bank directory `--sbnk-dir`, and the same output directory for `--out-dir` and `--export-account-proof`. Add `--account SLOT:HEX_PUBKEY` for each vault record PDA or reverse deposit address at the slot that writes it. Each key is 32 bytes in unprefixed hex. Supply consecutive `slot-N.slotrcp2` receipts and the selected `<lowercase hex public key>.acctproof` openings. The solver verifies each receipt from the checkpoint, ignoring any accompanying anchor files. A gate batch in this mode uses the proof slot as its sequence and the same bank hash. Keep the stream for replay on restart. The solver checks its own view. It does not extend the market ledger's configured Solana checkpoints.

## From the ledger to Ethereum

Alice has lamports in a shielded note and wants ETH or a token. She locks the lamports in an account of the ledger that **no key moves**. They leave it in one of two ways, each by what a final block of the other chain shows:

* **Paid.** The delivery contract has a receipt of exactly her payment. The lamports go to the Solana address that the receipt names. Anybody may pay, and the first has the receipt.
* **Not paid.** A block later than the order's last time has no receipt. The lamports go back into a shielded note of hers.

**Never both.** `deliver` refuses a payment after the last time, and writes a receipt once. So a later block either has the receipt or no block ever will (Lean `SolanaSquaredBook/ReverseOrder.one_way_out`). Whoever paid can collect for as long as the order is open, and nobody can take that away (`payer_can_collect`). What went back to Alice was never paid (`refund_was_never_paid`).

| | |
|---|---|
| Terms (236 bytes) | `reverse_order.rs` `Terms`: chain id, delivery contract, recipient, asset (zero for the chain's coin), amount, last time in seconds, lamports, fee, the account of notes, the refund note's commitment, the digest of its record, a nonce |
| Account | Its address is a hash of the terms. Look it up by `Terms::address` |
| Lock | `reverse_order_fund`: the terms and a spend of a note for the lamports and the action's fee. Refused by a network that does not follow the chain |
| Pay | `deliver(bytes32 order, address token, address recipient, uint256 amount, uint64 deadline, bytes32 claimant)` of `OrderDelivery`. `order` is the Keccak-256 hash of `DRGXC/REVERSE/v1`, the ledger's instance and the terms, so one payment is for one ledger |
| Receipt | The storage word at `keccak256(abi.encode(order, token, recipient, amount, deadline))`: the claimant |
| Settle | `reverse_order_settle`: the proof of that word from `eth_getProof`, and for a refund the block's header, the note and its record. No signature. The terms' fee is the ledger's either way |

**From the page.** The bridge desk of the web app makes such an order out of the user's own notes. The wallet writes the terms and the refund note itself (`wallet-ext/wallet-wasm/src/outbound.rs`), shows the recipient, the amounts, the last time and the contract, and proves the payment on the device. Before that the page compares the contract's code with the hash that it was built for, by the user's own Ethereum wallet. The order stays in the wallet's list until it settles. **Check this order** reads the receipt under the highest block that the network follows, and checks the header's hash and both proofs. **Take the SOL back** hands that evidence in, once the block is later than the order's last time. No solver is needed for it. A solver gets the `deliver` request, which is the terms alone, and anybody may be given the `refund` request, which pays the wallet's note and nothing else.

A network that settles by proofs refuses these orders. Its proof would have to show that the other chain's block is final and what is stored under it, and no program for that exists here.

**What each side trusts.** Both trust the chain's finality as the network follows it: Ethereum by its sync committee, Base and Robinhood Chain by what their contracts on Ethereum hold for final. Both trust the committee's evidence checks of the ledger, as for every account under a key that the vault's program does not read. Alice names the delivery contract, so her wallet has to know its address, and a payer checks the code there. A payer looks that the lamports are locked before it pays. **If the network stops following the chain, neither way is open**, and if the vault is wound out first, such an account has no way out of the frozen vault yet.

A payment by a contract whose tokens charge a fee, or to a recipient that refuses the coin, reverts, and the order waits for its last time.

## What the proofs about Ethereum say

Besides the escrow, `dreggference/lean` proves what a receiver learns from proofs about Ethereum itself: a light client of the beacon chain, and blocks, transactions and state tries of the EVM. Each such theorem ends in "this happened, or two of these byte strings have one hash", where the list is written out from the objects in the statement. It never ends in "or some collision exists": two inputs with one Keccak-256 or SHA-256 digest exist by counting, so such an ending would say nothing. Whoever holds the objects can compute the list and check that no two of its members collide.

* **The light client** (`Finality/EthereumChain`). Under the light client's assumptions (`Beacon`, `Honest`, a trusted checkpoint), the store a receipt reaches holds a finalized header of the canonical chain, at its slot, with its execution state root (`receipt_final`). Two receipts from one checkpoint at one slot agree on both (`finalized_binds`). The list is `receiptSeen`: the SSZ blocks of the bootstrap, of each update's headers and branches, of the committee that signed it, and of what the chain's own branches open.
* **One transaction between two state roots** (`Evm/TxPlainCircuit.plain_root`, `TxSigCircuit.plain_root_signed`, `TxCallCircuit.call_root`, `Weth9Tx.tx_root`). On every Jaune state held by a trie with the published root before, `Transaction.run` succeeds with the published gas, and a trie with the published root after holds the state after it. The list holds the nodes of the paths the witness opens and of the trie before, the touched addresses and slots, and the state's addresses and codes (`plainSeen`, `callSeen`, `txSeen`).
* **A chain of transactions in the recursive cycle** (`TxCycle.receipt`, `TxPlainCycle.plain_transfers`). Jaune's fold of the named operations ends at a state held at the receipt's root. If it does not, there is a clash at one step: in that step's list, on the prefix the fold had reached (`ChainClash`).
* **A whole block** (`BlockTrie.block_root`, `BlockState.block_state`, `BlockFlat.block_flat`). Jaune's `Block.runBody` succeeds, and a trie with the circuit's public root after holds the state after it. The list holds the openings' and trie's nodes and the touched keys (`blockSeen`), and every operation's statement adds the codes that its proof compares with code hashes, on the prefix where it runs (`Stmts.seenAlong`).

Building `Dreggference.Evm.NamedCollisions` refuses any theorem of these modules that states or assumes an unnamed collision, in its statement or in one of its premises.

Where a circuit's witness supplies the openings, the theorem says that some openings under the public root exist, and makes its claim about those (`∃ z, PlainOk pubIo new z ∧ …`). The stronger form computes the openings from the witness itself; it is not built.
