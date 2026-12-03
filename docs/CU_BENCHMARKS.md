# SBF Footprint & Compute Unit Benchmarks

All measurements below were captured with `cargo-build-sbf 4.0.0` (`--arch v3`, SBPFv3), live Solana Devnet (`4.5.0-rc.1`), `solana-test-validator 4.0.2`, and `litesvm` (`Agave 4.3.2`) against the two compiled `#![no_std]` zero-allocator Pinocchio `0.12.0` binaries (`pinocchio::no_allocator!()`, `0 B` heap).

## Compiled SBF Programs (Live on Solana Devnet, SBPFv3)

| Program | Devnet Program ID | Size | Heap | Devnet Rent (`SIMD-0437-2`) | SHA-256 (SBPFv3) |
|---|---|---:|---:|---:|---|
| `dreggference-program` | [`Dn9oFTTPeNFbHBmgBUZPr97NPVv3XkcfAFrKPUN9u3En`](https://explorer.solana.com/address/Dn9oFTTPeNFbHBmgBUZPr97NPVv3XkcfAFrKPUN9u3En?cluster=devnet) | `149,624 B` | `0 B` | `0.385727275 SOL` | `86a91a428b3a16a0b6d26ccbf56251279b8a05ac408c74989facbcadcb67c7d7` |
| `dreggference-col-dispute` | [`CRAoVPesiaS7TdLJFNLLfaUFXh4mgnhfcyLiNzYFRuP4`](https://explorer.solana.com/address/CRAoVPesiaS7TdLJFNLLfaUFXh4mgnhfcyLiNzYFRuP4?cluster=devnet) | `41,824 B` | `0 B` | `0.108142275 SOL` | `5b8370758573ece67b3563d373b01ea3acbd53d5677027e0d1f245c3e51af067` |

Both programs are deployed as standard `BPFLoaderUpgradeab1e` programs (`100%` rent reclaimable via `solana program close`).

## Instruction Compute Units

| Program | Instruction | LiteSVM CU (SBPFv3) | Live Devnet CU (`4.5.0-rc.1`) | Finalized Devnet Tx / Notes |
|---|---|---:|---:|---|
| `dreggference-program` | `INIT_CONFIG` (`op 0`) | `9,569` | **`11,069`** | [`V28ikbsM...MDJLHD`](https://explorer.solana.com/tx/V28ikbsMgR3DXr2UeSq9vqnFB3YEtFukonQHUPYznTbJLU6hF4rmK5uL3uqkvfmdFkv3HB3wpoJgx47v2MDJLHD?cluster=devnet) (slot `528954967`) |
| `dreggference-program` | `REGISTER_MODEL` 2-layer / 401-matrix `ModelManifest` (`op 1`) | `6,572` | **`11,083`** | [`4ySFtULD...BCUWyU`](https://explorer.solana.com/tx/4ySFtULDSaKW2ZypmjzMzmWoNMUV182QPmir68DvcgRMAcPTgLabB2w4pAGZzen7qxskTXUm5rMBrSada3BCUWyU?cluster=devnet) (slot `528955044`, `num_layers=2`) |
| `dreggference-program` | `BOND_OPERATOR` (`op 2`) | `18,760` | **`18,837`** | [`3F2F8w2V...3UWyFoo`](https://explorer.solana.com/tx/3F2F8w2VEwcSJFyxLgq4ZniLuiuiBswdkVJw72Xe8RMhH2hMmtwwhDBjJkQYU3SDcUrQreG8T57SRhFb83UWyFoo?cluster=devnet) (slot `528955056`, `50k $DREGG`) |
| `dreggference-program` | `OPEN_CHANNEL` SOL (`op 7`) | — | **`29,713`** | [`2NAXXH3H...T7FRUg3`](https://explorer.solana.com/tx/2NAXXH3H1K6F79e7buKfzzhHdDFFf8WwWdsp1yYcrk8KwV4VpK38rBLseNT1cHc5HSoV4LYoW27jBve6pT7FRUg3?cluster=devnet) (slot `528957958`, adversarial channel) |
| `dreggference-program` | `OPEN_CHANNEL` `$DREGG` (`op 7`) | `23,719` | **`28,284`** | [`2P2pprxY...C6GsBy`](https://explorer.solana.com/tx/2P2pprxYRaevsZw9t4WtFVrwobTx1rdsF4QEcjmmMgb3CcTyUAJEk8Pfpkqw6hGEKsqZRGAYnaSocXhiDZC6GsBy?cluster=devnet) (tx #1 of 2, slot `528955106`) |
| `dreggference-program` | `CHECKPOINT_OR_CLOSE_CHANNEL` (`op 8`) | `43,085` | **`42,264`** | [`4zvLeyp8...dSfqGwu`](https://explorer.solana.com/tx/4zvLeyp8tBNQCyGfmG9JkHN8m4vs5vzYJUBkqPxtjXwH1uxX6QSerY7E99fWNCBMR2p4pXPaTw1fWkwGydSfqGwu?cluster=devnet) (tx #2 of 2, `100%` worker payout in `$DREGG`, `100%` rent refunded) |
| `dreggference-program` | `FORCE_CLOSE_INIT` / `FORCE_CLOSE_FINALIZE` (`op 9/10`) | `2,382` | **`14,575` / `12,882`** | [`55iewPpA...psVVn2`](https://explorer.solana.com/tx/55iewPpAeqeRg6KYiYQQh9QacLh3BgnfJRpuoUVnf9SMrM9QmXYetVDT3Yz8syAjNqyQbkKRPUpLXAmyAPpsVVn2?cluster=devnet) / [`3dZgLSyV...2guf5Y`](https://explorer.solana.com/tx/3dZgLSyVztGHSaGT5LcgELjoWPDXfKGg7ik4Wxs6aag1KCX1ZiHfHwaEa7ek5v5sAfgwvw6rPqLbFb4W5B2guf5Y?cluster=devnet) |
| `dreggference-program` | `DISPUTE_CHANNEL_PROJECTION` Manifest `K=5120` (`op 11`) | `26,438` | **`28,789`** | [`2bKMsdko...T94BV6if`](https://explorer.solana.com/tx/2bKMsdkoeAE4AEEzwcss8ezuCGCpWT7bAYn3ptWvHJPck4JtKLS7LvfsfR2HX1RGmsfTGShDcDDsZN1yT94BV6if?cluster=devnet) (2-layer `ModelManifest` proof + `WorkerAttest` + `PTJ1` CPI) |
| `dreggference-program` | `DISPUTE_CHANNEL_PROJECTION` 401-mat Layered `K=17408` (`op 11`) | `26,599` | — | Verifies 9-sibling `layer_root` + 9-sibling `ModelManifest` proof + wide `202 B` `PTJ1` CPI |
| `dreggference-program` | `DISPUTE_CHANNEL_PROJECTION` MMR+64L `K=6144` (`op 11`) | `20,770` | — | Verifies 64-layer `layer_root` + 100-leaf `ReceiptMmr` proof |
| `dreggference-col-dispute` | `RESOLVE_CELL` `K=5120` (`op 4`) | `132,089` | **`132,110`** | [`3q8asgwv...WUrcWDH`](https://explorer.solana.com/tx/3q8asgwvxPxsTRLQvbkkJLbBXZX1sdveDnHiMPfFez8A5KCprhzfsqNQTUn5eNMdCFNyzrcRAUJvUmfMnWUrcWDH?cluster=devnet) (slot `528958579`, `40` tiles, exact mod `Q5`) |
| `dreggference-col-dispute` | `RESOLVE_CELL` `K=17408` (`op 4`) | `443,275` | — | Exact single-column `PTQ1_0` dot product mod `Q5` (`136` tiles, wide Bonsai MLP) |
| `dreggference-program` | `SLASH_FROM_CHANNEL_DISPUTE` (`op 12`) | `34,905` | **`32,145`** | [`5dsMRtDN...YQUY3u`](https://explorer.solana.com/tx/5dsMRtDNh9C7jvihCdpBY85tr9x9H262iWpqmDYRRgKhWWfYYccct7wqM6as3SZfpoDMmG5YQzJ6YYvAzwYQUY3u?cluster=devnet) (`50/50` `12,500`/`12,500 $DREGG` + `DRGCSL01`) |
| `dreggference-col-dispute` | `CLOSE` `PTC1` + `PTJ1` (`op 5`) | — | Finalized | [`5PRSd7pC...XDpWq4`](https://explorer.solana.com/tx/5PRSd7pC29VLECsuhjGPucU7bwJXVzTjY6PaYK2QMz8cLiuF9p9yitNu9QLHdoMU3bUyENXtbG1KkngqFWXDpWq4?cluster=devnet) (`100%` court rent reclaimed after slash) |
| `dreggference-program` | `DISPUTE_WINNING_TILE` `H_128` 1-matrix / 401-mat manifest (`op 6`) | `671,950` / `673,868` | — | Deactivates inadmissible Walsh-Hadamard `H_128` model or manifest PDA |
| `dreggference-program` | `DISPUTE_WINNING_TILE` honest reject (minor `sel=0` / full Kron `sel=14`) | `534,645` / `256,442` | — | Rejects false dispute against honest `PTQ1_0` tile; Kronecker exits at column 12 |

## Wire & Zero-Weight Sketch Measurements (`Everyday80`, `n = 2048`)

| Artifact / Flow | Measured Size | Notes |
|---|---:|---|
| `DRGBIN01` `StageKsk` (`Everyday80` / `Standard128`) | `54.0 KiB` / `108.0 KiB` | Exact 54-bit packed `KskUpload`, triggers background wavefront `H' * vec(ksk)` |
| `DRGBIN01` `QueryCompact` (stream happy path, `N = 128`, `n = 2048`) | `14,036 B` measured on `hfhss` `7cec26f` (padded `b*`); about `1.1 KB` since `bf148c6` sends only the live columns and the `y_root` | `0 B` of `Y`; `1` persistent TCP socket across all session frames |
| `DRGSKT02` signed zero-weight sketch bundle (`5120 x 128`, `Everyday80`) | size printed by `export-sketch` | Contains `ModelManifest`, `StreamMaskPublic`, a `SketchBundle` (layer record and `DirectStreamSketch`), and compact `StageSettledVerifier` (`0 B` raw weights on Tier M / Tier P clients) |

## Reproducing Benchmarks

```bash
cargo test --release -p dreggference-sdk --test svm_e2e -- --nocapture
cargo test --release -p dreggference-node --test http_channel_e2e -- --nocapture
./scripts/localnet_validator_smoke.sh
```
