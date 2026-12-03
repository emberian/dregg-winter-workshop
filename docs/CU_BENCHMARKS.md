# SBF Footprint & Compute Unit Benchmarks

All measurements below were captured with `cargo-build-sbf 4.0.0`, `solana-test-validator 4.0.2`, and `litesvm` against the two compiled `#![no_std]` zero-allocator Pinocchio `0.12.0` binaries (`pinocchio::no_allocator!()`, `0 B` heap).

## Compiled SBF Programs

| Program | Artifact | Size | Heap | Localnet Rent | SHA-256 |
|---|---|---:|---:|---:|---|
| `dreggference-program` | `target/deploy/dreggference_program.so` | `158,568 B` | `0 B` | `1.10483736 SOL` | `7670b6cbd46bcf43d5561ed93a04cef3355bdc69a0abfa32107566c444c23b87` |
| `dreggference-col-dispute` | `target/deploy/dreggference_col_dispute.so` | `45,136 B` | `0 B` | `0.31535064 SOL` | `101a6ce354a947fef4aad306f8b4f56b2517ac1a06588774ed8298c0ff9dc3c3` |

## Instruction Compute Units

| Program | Instruction | LiteSVM CU | Live Localnet CU | Notes |
|---|---|---:|---:|---|
| `dreggference-program` | `INIT_CONFIG` (`op 0`) | `9,576` | `11,076` | Validates Token-2022 `$DREGG` mint (`freeze_authority == None`) |
| `dreggference-program` | `REGISTER_MODEL` 1-matrix (`op 1`) | `8,083` | `6,583` | Pins `PTQ1_0` Merkle root and width `K` (`136 B` `DRGMODL2`) |
| `dreggference-program` | `REGISTER_MODEL` 401-matrix `ModelManifest` (`op 1`) | `6,578` | — | Commits all 401 matrices of a 64-layer 27B LLM under **1 PDA** |
| `dreggference-program` | `BOND_OPERATOR` (`op 2`) | `15,772` | `21,745` | Creates/tops up Token-2022 bond vault & registry entry |
| `dreggference-program` | `OPEN_CHANNEL` SOL (`op 7`) | — | `14,731` | Native SOL channel open |
| `dreggference-program` | `OPEN_CHANNEL` `$DREGG` (`op 7`) | `31,230` | `35,702` | Tx #1 of 2; creates channel + Token-2022 escrow PDA |
| `dreggference-program` | `CHECKPOINT_OR_CLOSE_CHANNEL` (`op 8`) | `47,605` | `49,546` | Tx #2 of 2 (`10,000` prompts in LiteSVM / `3` `DRGBIN01` prompts on localnet); `100%` worker payout in `$DREGG` |
| `dreggference-program` | `FORCE_CLOSE_FINALIZE` (`op 10`) | `2,391` | — | Reclaims channel rent and remaining deposit |
| `dreggference-program` | `DISPUTE_CHANNEL_PROJECTION` `K=5120` 1-matrix (`op 11`) | `28,884` | — | Verifies `WorkerAttest` + PDA-signed CPI into `PTJ1` |
| `dreggference-program` | `DISPUTE_CHANNEL_PROJECTION` 401-mat `ModelManifest` `K=5120` (`op 11`) | `32,449` | — | Verifies 9-sibling (`288 B`) SHA-256 manifest proof + `WorkerAttest` + `PTJ1` CPI |
| `dreggference-program` | `DISPUTE_CHANNEL_PROJECTION` 401-mat Layered `K=17408` (`op 11`) | `31,113` | — | Verifies 9-sibling `layer_root` + 9-sibling `ModelManifest` proof + wide `202 B` `PTJ1` CPI |
| `dreggference-program` | `DISPUTE_CHANNEL_PROJECTION` MMR+64L `K=6144` (`op 11`) | `28,284` | — | Verifies 64-layer `layer_root` + 100-leaf `ReceiptMmr` proof |
| `dreggference-col-dispute` | `RESOLVE_CELL` `K=5120` (`op 4`) | `132,103` | `132,095` | Exact single-column `PTQ1_0` dot product mod `Q5` (`40` tiles) |
| `dreggference-col-dispute` | `RESOLVE_CELL` `K=17408` (`op 4`) | `443,281` | — | Exact single-column `PTQ1_0` dot product mod `Q5` (`136` tiles, wide Bonsai MLP) |
| `dreggference-program` | `SLASH_FROM_CHANNEL_DISPUTE` (`op 12`) | `42,418` | `36,518` | `50/50` watcher/treasury `$DREGG` slash + `DRGCSL01` marker |
| `dreggference-program` | `DISPUTE_WINNING_TILE` `H_128` 1-matrix / 401-mat manifest (`op 6`) | `671,959` / `678,380` | — | Deactivates inadmissible Walsh-Hadamard `H_128` model or manifest PDA |
| `dreggference-program` | `DISPUTE_WINNING_TILE` honest reject (minor `sel=0` / full Kron `sel=14`) | `534,655` / `256,451` | — | Rejects false dispute against honest `PTQ1_0` tile; Kronecker exits at column 12 |

## Wire & Zero-Weight Sketch Measurements (`Everyday80`, `n = 2048`)

| Artifact / Flow | Measured Size | Notes |
|---|---:|---|
| `DRGBIN01` `StageKsk` (`Everyday80` / `Standard128`) | `54.0 KiB` / `108.0 KiB` | Exact 54-bit packed `KskUpload`, triggers background wavefront `H' * vec(ksk)` |
| `DRGBIN01` `QueryCompact` (`b*`-only happy path, `N = 128`, `n = 2048`) | `14,036 B` | `0 B` of `Y_q5` and `0 B` of `Z_wrap`; `1` persistent TCP socket across all session frames |
| `DRGSKT01` signed zero-weight sketch bundle (`5120 x 128`, `Everyday80`) | `1,289,747 B` | Contains `ModelManifest`, `StreamMaskPublic`, `SerializablePackingSketch`, and compact `StageSettledVerifier` (`0 B` raw weights on Tier M / Tier P clients) |

## Reproducing Benchmarks

```bash
cargo test --release -p dreggference-sdk --test svm_e2e -- --nocapture
cargo test --release -p dreggference-node --test http_channel_e2e -- --nocapture
./scripts/localnet_validator_smoke.sh
```
