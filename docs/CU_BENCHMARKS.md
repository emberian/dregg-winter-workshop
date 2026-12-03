# SBF Footprint & Compute Unit Benchmarks

All measurements below were captured with `cargo-build-sbf 4.0.0`, `solana-test-validator 4.0.2`, and `litesvm` against the two compiled `#![no_std]` zero-allocator Pinocchio `0.12.0` binaries (`pinocchio::no_allocator!()`, `0 B` heap).

## Compiled SBF Programs

| Program | Artifact | Size | Heap | Localnet Rent | SHA-256 |
|---|---|---:|---:|---:|---|
| `dreggference-program` | `target/deploy/dreggference_program.so` | `150,600 B` | `0 B` | `1.04938008 SOL` | `2364653deeda3977d178044bbf725f20cd8415819cc7654d7d0813a5db6a0cc1` |
| `dreggference-col-dispute` | `target/deploy/dreggference_col_dispute.so` | `44,464 B` | `0 B` | `0.31067352 SOL` | `d2b21c71a3c6ccceb12ba2972c822c099af4c5d39d9ce00b26ecdc92ca830d04` |

## Instruction Compute Units

| Program | Instruction | LiteSVM CU | Live Localnet CU | Notes |
|---|---|---:|---:|---|
| `dreggference-program` | `INIT_CONFIG` (`op 0`) | `9,576` | `11,076` | Validates Token-2022 `$DREGG` mint (`freeze_authority == None`) |
| `dreggference-program` | `REGISTER_MODEL` (`op 1`) | `6,571` | `6,571` | Commits `PTQ1_0` Merkle root and width `K` |
| `dreggference-program` | `BOND_OPERATOR` (`op 2`) | `17,272` | `17,245` | Creates/tops up Token-2022 bond vault & registry entry |
| `dreggference-program` | `OPEN_CHANNEL` SOL (`op 7`) | — | `14,720` | Native SOL channel open |
| `dreggference-program` | `OPEN_CHANNEL` `$DREGG` (`op 7`) | `25,219` | `31,191` | Tx #1 of 2; creates channel + Token-2022 escrow PDA |
| `dreggference-program` | `CHECKPOINT_OR_CLOSE_CHANNEL` (`op 8`) | `43,105` | `52,546` | Tx #2 of 2 (`10,000` prompts in LiteSVM / `3` HTTP prompts on localnet); `100%` worker payout in `$DREGG` |
| `dreggference-program` | `FORCE_CLOSE_FINALIZE` (`op 10`) | `2,391` | — | Reclaims channel rent and remaining deposit |
| `dreggference-program` | `DISPUTE_CHANNEL_PROJECTION` `K=5120` (`op 11`) | `31,793` | — | Verifies `WorkerAttest` + PDA-signed CPI into `PTJ1` |
| `dreggference-program` | `DISPUTE_CHANNEL_PROJECTION` `K=6144` MMR+64L (`op 11`) | `23,698` | — | Verifies 64-layer `layer_root` + 100-leaf `ReceiptMmr` proof |
| `dreggference-col-dispute` | `RESOLVE_CELL` `K=5120` (`op 4`) | `132,095` | `132,111` | Exact single-column `PTQ1_0` dot product mod `Q5` |
| `dreggference-program` | `SLASH_FROM_CHANNEL_DISPUTE` (`op 12`) | `34,918` | `29,018` | `50/50` watcher/treasury `$DREGG` slash + `DRGSLSH1` marker |
| `dreggference-program` | `DISPUTE_WINNING_TILE` `H_128` (`op 6`) | `671,887` | — | Deactivates inadmissible Walsh-Hadamard `H_128` model |
| `dreggference-program` | `DISPUTE_WINNING_TILE` honest reject (minor `sel=0`) | `534,584` | — | Rejects false dispute against honest `PTQ1_0` tile |
| `dreggference-program` | `DISPUTE_WINNING_TILE` honest reject (full Kron `sel=14`) | `256,380` | — | Exact streaming Kronecker rank early-exits at column 12 |

## Reproducing Benchmarks

```bash
cargo test --release -p dreggference-sdk --test svm_e2e -- --nocapture
./scripts/localnet_validator_smoke.sh
```
