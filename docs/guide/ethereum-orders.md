# Orders from Ethereum

Alice has ETH and wants SOL in an account of the ledger. She locks the ETH in an escrow contract, under terms that name one deposit. A solver makes that deposit and takes the ETH. There is no wrapped token and no pool of bridged funds.

**Status:** the escrow and the vault's side are proved and tested on local chains. No public deployment exists.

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

**There is no refund by Ethereum's clock.** An expiry is a record too, so a refund cannot race a fill. The price is that the ETH waits for as long as Solana or the gate does.

## The gate

The gate says which records exist on Solana. Today it is `vouch`: `t` of a list of members have sent it the leaf (`vouch_said`). **Whoever controls `t` members can have an order settle wrongly.** A proof of Solana's finality can take the gate's place without a change to the escrow. The Lean for that is in `panzk/lean/PanZk/Solana`, and no gate uses it yet.

## The terms

Numbers are big-endian. `dsig-v2/crates/dsig-solana-wire/src/vault_order.rs` parses them.

| Bytes | |
|---|---|
| 0..32 | The origin's scope. Not zero, and not the target's |
| 32..64 | The target's scope: the Keccak-256 hash of `DRGPOOL5/SCOPE/v1`, the vault program, Solana's genesis hash and the vault |
| 64..96 | A nullifier of the origin |
| 96..128 | The origin's asset. Zero for ETH |
| 128..144 | What the maker gives |
| 144..176 | The target's asset. Zero for SOL |
| 176..192 | What the maker asks, in lamports |
| 192..224 | The hash of the invoice |
| 224..256 | The owner's root |
| 256..288 | The hash of the invoice again |
| 288..296 | Expiry, in Unix seconds |
| 296..344 | Not read by the vault |
| 344..376 | A nonce. Not zero |

The **invoice** is 130 bytes: `SSQINV01`, the scope (32), lamports (8, little-endian), the account in the ledger (50), and who has the lamports back should the vault freeze before a batch takes them (32). The maker fixes that last field. If the solver could, it would be paid by the escrow and have its lamports back too (`tooth_depositor_names_the_holder`).

## For a solver

Before you fill, look on your own Ethereum node that the escrow is funded for this id and that the block is final. The vault program knows nothing of the escrow and will take your deposit for an order that nobody funded.
