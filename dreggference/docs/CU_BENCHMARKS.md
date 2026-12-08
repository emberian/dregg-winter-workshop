# SBF Footprint & Compute Unit Benchmarks

Both on-chain programs are `#![no_std]` Pinocchio `0.12.0` programs built with `pinocchio::no_allocator!()` (`0 B` heap) for SBPFv3 (`cargo-build-sbf --arch v3`).

Every figure on this page names where it comes from. A figure is one of:

- **Devnet**: compute units consumed by the linked finalized Solana Devnet transaction.
- **LiteSVM**: a value printed by the named test as `CU[...]`. The tests print these values and do not assert them; re-run the test to measure the tree you have built.
- **Derived**: computed from syscall pricing, not from a transaction.
- **not yet measured**: no recorded figure exists.

## Devnet Programs

| Program | Devnet Program ID | Size | Rent | SHA-256 |
|---|---|---:|---:|---|
| `dreggference-program` | [`Dn9oFTTPeNFbHBmgBUZPr97NPVv3XkcfAFrKPUN9u3En`](https://explorer.solana.com/address/Dn9oFTTPeNFbHBmgBUZPr97NPVv3XkcfAFrKPUN9u3En?cluster=devnet) | `149,624 B` | `0.385727275 SOL` | `86a91a428b3a16a0b6d26ccbf56251279b8a05ac408c74989facbcadcb67c7d7` |
| `dreggference-col-dispute` | [`CRAoVPesiaS7TdLJFNLLfaUFXh4mgnhfcyLiNzYFRuP4`](https://explorer.solana.com/address/CRAoVPesiaS7TdLJFNLLfaUFXh4mgnhfcyLiNzYFRuP4?cluster=devnet) | `41,824 B` | `0.108142275 SOL` | `5b8370758573ece67b3563d373b01ea3acbd53d5677027e0d1f245c3e51af067` |

The binaries at these addresses are not builds of this tree: they do not contain the `DRGTAB01` instructions (opcodes `26..=29`) or the `Dispute58` court. The size and hash of a build of this tree are printed by `scripts/localnet_validator_smoke.sh` at startup. Both programs are upgradeable-loader programs, so their rent is reclaimable with `solana program close`.

## Instruction Compute Units

| Program | Instruction | LiteSVM | Devnet | Source |
|---|---|---:|---:|---|
| `dreggference-program` | `INIT_CONFIG` (op `0`) | `9,569` | `11,069` | `svm_e2e` `CU[init_config]`; tx [`V28ikbsM...MDJLHD`](https://explorer.solana.com/tx/V28ikbsMgR3DXr2UeSq9vqnFB3YEtFukonQHUPYznTbJLU6hF4rmK5uL3uqkvfmdFkv3HB3wpoJgx47v2MDJLHD?cluster=devnet) |
| `dreggference-program` | `REGISTER_MODEL` (op `1`) | `6,572` | `11,083` | `svm_e2e` `CU[register_model]`; tx [`4ySFtULD...BCUWyU`](https://explorer.solana.com/tx/4ySFtULDSaKW2ZypmjzMzmWoNMUV182QPmir68DvcgRMAcPTgLabB2w4pAGZzen7qxskTXUm5rMBrSada3BCUWyU?cluster=devnet) (`num_layers = 2`) |
| `dreggference-program` | `BOND_OPERATOR` (op `2`) | `18,760` | `18,837` | `svm_e2e` `CU[bond_operator]`; tx [`3F2F8w2V...3UWyFoo`](https://explorer.solana.com/tx/3F2F8w2VEwcSJFyxLgq4ZniLuiuiBswdkVJw72Xe8RMhH2hMmtwwhDBjJkQYU3SDcUrQreG8T57SRhFb83UWyFoo?cluster=devnet) |
| `dreggference-program` | `DISPUTE_WINNING_TILE` (op `6`), inadmissible `H_128` tile, one-matrix model / 401-matrix manifest | `671,950` / `673,868` | not yet measured | `svm_e2e` `CU[dispute_winning_tile ...]` |
| `dreggference-program` | `DISPUTE_WINNING_TILE` (op `6`), honest tile rejected, selector `0` / selector `14` | `534,645` / `256,442` | not yet measured | `svm_e2e` `CU[dispute_winning_tile honest reject sel=..]` |
| `dreggference-program` | `OPEN_BOND_DISPUTE` (op `14`) | not yet measured | not yet measured | printed by `svm_e2e` as `CU[open_bond_dispute CPI Dispute58]` |
| `dreggference-program` | `SETTLE_BOND_SLASH` (op `15`) | not yet measured | not yet measured | printed by `svm_e2e` as `CU[settle_bond_slash 50/50]` |
| `dreggference-program` | `RELEASE_BOND_DISPUTE` (op `16`) | not yet measured | not yet measured | |
| `dreggference-program` | `OPEN_ANON_POOL_TAB` (op `19`) | not yet measured | not yet measured | |
| `dreggference-program` | `REGISTER_OPERATOR_NODE_ID`, `OPEN` / `STEP` / `FINALIZE_ED448_FRAUD_SLASH` (ops `22..=25`) | each transaction `<= 1,350,000` | not yet measured | bound asserted per transaction by `svm_e2e` (`TX_CU_BUDGET`), under the `1,400,000` per-transaction ceiling |
| `dreggference-program` | `OPEN_PQ_TAB` (op `26`), SOL | not yet measured | not yet measured | |
| `dreggference-program` | `OPEN_PQ_TAB` (op `26`), Token-2022 / SPL | not yet measured | not yet measured | |
| `dreggference-program` | `CLAIM_PQ_TAB_TICKS` (op `27`), SOL | not yet measured | not yet measured | hashing alone: `137 CU` per step (derived) |
| `dreggference-program` | `CLAIM_PQ_TAB_TICKS` (op `27`), Token-2022 / SPL | not yet measured | not yet measured | hashing alone: `137 CU` per step (derived) |
| `dreggference-program` | `INITIATE_TAB_EXPIRY` (op `28`) | not yet measured | not yet measured | |
| `dreggference-program` | `FINALIZE_TAB_EXPIRY` (op `29`), SOL and token | not yet measured | not yet measured | |
| `dreggference-col-dispute` | every `Dispute58` round | `< 50,000` | not yet measured | bound asserted by `svm_dispute58` (`ROUND_CU_CEILING`) |

### `CLAIM_PQ_TAB_TICKS` hashing cost (derived)

One PayWord step is one `sol_keccak256` call over a `104 B` input: `85 CU` base plus `52 CU` for the bytes, `137 CU` per step. A claim verifies at most `4,096` steps, so the hashing of a full checkpoint is `4,096 * 137 = 561,152 CU` (about `0.6M CU`), and such a claim needs a compute-budget instruction above the `200,000 CU` default. This figure is stated in the `dregg-tab` crate documentation and excludes account loading, the split, and the transfers.

## Wire Sizes

Sizes fixed by constants in the source.

| Artifact | Size | Constant |
|---|---:|---|
| `DTIK0001` tick frame | `108 B` | `TAB_TICK_WIRE_BYTES` |
| `DVCH0001` voucher | `108 B` | `TAB_VOUCHER_WIRE_BYTES` |
| PayWord step input | `104 B` | `PAYWORD_INPUT_BYTES` |
| `DRGTAB01` escrow account | `416 B` | `TabEscrow::LEN` |
| `OPEN_PQ_TAB` body | `197 B` | `OpenPqTabArgs::LEN` |
| `CLAIM_PQ_TAB_TICKS` body | `36 B` | `ClaimPqTabArgs::LEN` |
| `OPEN_ANON_POOL_TAB` body | `350 B` | `OpenAnonPoolTabArgs::BODY_LEN` |
| `StreamReceipt` | `232 B` | `StreamReceipt::LEN` |
| Query authorization message | `135 B` | `QAUTH_MESSAGE_LEN` |
| `Everyday80` key-switch upload per row | `118,784 B` | `StreamParams::upload_bytes_per_row` (asserted in `inference.rs` tests) |
| `DRGSKT04` direct/packed cache | printed by `export-sketch` / `build-dsketch` | depends on the model |

## Reproducing

```bash
cargo-build-sbf --arch v3 --manifest-path crates/dreggference-program/Cargo.toml --sbf-out-dir target/deploy
cargo-build-sbf --arch v3 --manifest-path crates/dreggference-col-dispute/Cargo.toml --sbf-out-dir target/deploy
cargo test --release -p dreggference-sdk --test svm_e2e -- --nocapture
cargo test --release -p dreggference-col-dispute --test svm_dispute58 -- --nocapture
./scripts/localnet_validator_smoke.sh
```
