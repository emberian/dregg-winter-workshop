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
| `dreggference-program` | `STEP_MLDSA_RECEIPT_JOB` (op `32`), `rows = 4`, one-transaction ML-DSA-44 verification | `~1.255M CU` | not yet measured | canonical `svm_e2e` measurement; release profile has `overflow-checks = true`, and the test asserts one step at `<= 1.30M CU` |
| `dreggference-program` | `OPEN_PQ_TAB` (op `26`), SOL | not yet measured | not yet measured | |
| `dreggference-program` | `OPEN_PQ_TAB` (op `26`), Token-2022 / SPL | not yet measured | not yet measured | |
| `dreggference-program` | `CLAIM_PQ_TAB_TICKS` (op `27`), SOL | not yet measured | not yet measured | hashing alone: `137 CU` per step (derived) |
| `dreggference-program` | `CLAIM_PQ_TAB_TICKS` (op `27`), Token-2022 / SPL | not yet measured | not yet measured | hashing alone: `137 CU` per step (derived) |
| `dreggference-program` | `INITIATE_TAB_EXPIRY` (op `28`) | not yet measured | not yet measured | |
| `dreggference-program` | `FINALIZE_TAB_EXPIRY` (op `29`), SOL and token | not yet measured | not yet measured | |
| `dreggference-program` | `SETTLE_PAY_CHANNEL` (op `69`), SOL, one-transaction 78-hash claim | `31,592 CU` | not yet measured | `svm_e2e` `CU[settle_pay_channel SOL, ... 64 + 14 = 78-hash ...]` |
| `dreggference-program` | `SETTLE_PAY_CHANNEL` (op `69`), SPL, one-transaction 78-hash claim | `38,986 CU` | not yet measured | `svm_e2e` `CU[settle_pay_channel SPL, ... 64 + 14 = 78-hash ...]` |
| `dreggference-program` | `SETTLE_PAY_CHANNEL` (op `69`), Token-2022, one-transaction 78-hash claim | `42,364 CU` | not yet measured | `svm_e2e` `CU[settle_pay_channel Token-2022, ... 64 + 14 = 78-hash ...]` |
| `dreggference-col-dispute` | every `Dispute58` round | `< 50,000` | not yet measured | bound asserted by `svm_dispute58` (`ROUND_CU_CEILING`) |

The three 78-hash figures are the canonical recorded measurements for the current stored-bump `check_bump` path, not the test's regression ceilings (`50,000 CU` for SOL and `150,000 CU` for token settlement). Each settles the last tick of a chain with 64 PayWord steps plus a 14-level Merkle path in one transaction.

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
| `DRGUVLT1` user vault | `192 B` | `UserVault::LEN` |
| `DRGPCHN1` payment channel | `200 B` | `PayChannel::LEN` |
| `TabPayerProof::PqTab` / `TabPayerProof::PayChannel` slash body | `65 B` / `98 B` | `PQ_TAB_LEN` / `PAY_CHANNEL_LEN` |
| `OPEN_PQ_TAB` body | `197 B` | `OpenPqTabArgs::LEN` |
| `CLAIM_PQ_TAB_TICKS` body | `36 B` | `ClaimPqTabArgs::LEN` |
| `OPEN_ANON_POOL_TAB` body | `325 B` | `OpenAnonPoolTabArgs::BODY_LEN` (`201 + 92 + 32`) |
| `DRGPOOL2` anonymous-pool state | `10,006 B` | `ANON_POOL_STATE_LEN` (includes the pinned `qsag_program`) |
| `qsag-solana-sbf` `SPEND_ATOMIC_1TX_POOL` (opcode `6`), Ev80 / Cat1 | `941 B` / `769 B` | `1 + 64 + 8 + signature` (`868 B` / `696 B`) |
| `PQMMRA02` statement-MMR accumulator | `1,680 B` | `MMR_BYTES`; includes `authority[32]`, `pinned_vk_digest[32]`, 32 peaks and a 16-entry recent ring |
| `dsig-solana-sbf` proof payload ceiling | `640 KiB` (`655,360 B`) | `MAX_PROOF_BYTES` |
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
