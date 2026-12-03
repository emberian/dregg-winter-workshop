<img src="assets/qsag-mascot.png" alt="qsag mascot" width="110" align="right" />

# qsag

[![Overview Page](https://img.shields.io/badge/Overview_Page-emberian.github.io%2Fqsag-60a5fa?style=flat-square)](https://emberian.github.io/qsag/)
[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-fb7185?style=flat-square)](LICENSE-APACHE)

Post-quantum threshold custody, hash-based signature aggregation, and classical-to-PQ key migration in zero-runtime-dependency Rust and Lean 4. It pairs **Cut-the-Hash** MPC threshold signing (`SLH-DSA`, `Baggy`, `Jorts`, `JortsKeccak256`, `Corduroy`, `Compact1122`) with pure-quintic **Hem** / **zk-Hem v2** / **QSAGIVC2** aggregation over $\mathbb{F}_{p^5}$, a native `sol_keccak256` Solana SBF treasury (`1`-tx `Everyday80-1TX` default and `7`-tx `Standard128` dual-auth), portable and audited Vulkan GPU provers, and 19-chain migration proofs.

- **Overview & Solana PQ custody explorer:** [emberian.github.io/qsag](https://emberian.github.io/qsag/)
- **Solana PQ treasury contract & costs:** [`docs/SOLANA_PQ_CUSTODY.md`](docs/SOLANA_PQ_CUSTODY.md)
- **Benchmarks:** [`docs/PERFORMANCE.md`](docs/PERFORMANCE.md)
- **Formal verification inventory:** [`ASSURANCE.md`](ASSURANCE.md)

## Constructions

### Native `sol_keccak256` Solana PQ Treasury (`qsag-solana-sbf`, `qsag-core`)
A `51,944 B` SBPFv3 (`55,080 B` SBPFv0) zero-heap SBF program (`1,024`-leaf `h = 10` reusable vault PDAs with `BeltLatchFixedState`) verifies tweakable Keccak-256 `WOTS+C` threshold signatures using Solana's native `sol_keccak256` syscall, staying inside Solana's default `200,000 CU` limit with zero verification cursors ([compiled program](crates/qsag-solana-sbf/artifacts/qsag_solana_sbf.so)):
- **Live on Solana Devnet (`BPFLoaderUpgradeab1e`):** Program [`9heTwnYuQgmCTGm8oaEavYUBZRMtVqRvYPefrerJkThn`](https://explorer.solana.com/address/9heTwnYuQgmCTGm8oaEavYUBZRMtVqRvYPefrerJkThn?cluster=devnet) · Live `Everyday80-1TX` Vault PDA [`Aedd8NTk19mZTtcdC1rH558fa8ym5h9VoP72rgi8MYj7`](https://explorer.solana.com/address/Aedd8NTk19mZTtcdC1rH558fa8ym5h9VoP72rgi8MYj7?cluster=devnet) · Finalized 1-TX PQ spend [`4FcmaTZqRKBZEYTKV5msBrb4xXZWLTPUTMCdjZmyxrhq1uVz6RM6Pjw2ccjWd8mVU7iy6sePGAewsnvxQyk5EcLj`](https://explorer.solana.com/tx/4FcmaTZqRKBZEYTKV5msBrb4xXZWLTPUTMCdjZmyxrhq1uVz6RM6Pjw2ccjWd8mVU7iy6sePGAewsnvxQyk5EcLj?cluster=devnet) (**`84,957 CU`**, `5,000` lamports fee, `868 B` `JortsKeccak256` sig in 1 atomic `1,081 B` tx, slot `528954372`).
- **`Everyday80-1TX` (default, `>= 159`-bit classical / `>= 80`-bit quantum):** `868 B` `JortsKeccak256(n=20, w=32, v=32, T=640, h=10)` signature in **1 atomic `1,081–1,113 B` Solana transaction**, `84,957–85,195 CU`, `5,000` lamports base fee, `0` staging PDAs, `0` staging rent.
- **`Standard128` Dual-Auth Cat-5 (`> 254.9`-bit classical / `>= 128`-bit quantum):** `JortsKeccak256` (`2,408 B`) + one-use `WOTS+C-Guard` (`2,084 B`) staged in 5 chunks into a `WRITING -> FROZEN` buffer and settled in 1 atomic verify + pay + close transaction (`163,992–164,158 CU` `< 200k` default budget; `167,762–167,931 CU` and `35,000` lamports across 7 transactions, full stage rent refunded).
- **`Cat1-1TX` (`127`-bit classical / `64`-bit quantum):** `696 B` signature in 1 atomic `941 B` transaction (`66,467–66,708 CU`).

### Cut-the-Hash Threshold Signing & Quorum Switching (`qsag-core`, `qsag-quorum`, `qsag-fts`)
Cut-the-Hash evaluates only the secret hash-oracle layer inside MPC (depth 16 for FIPS 205 SLH-DSA, 4 for Jorts/Baggy/Corduroy), opens the boundary digests, and constructs the public Merkle layers in the clear: `0.87 ms` for 3-of-4 BFT Shamir Jorts (`4,172 B`, i9-12900) and `1.0 ms` for 2-of-3 prepared signing in memory (`81 ms` simulated WAN).

| Format | Role | Signature Size |
| --- | --- | ---: |
| `SLH-DSA` (FIPS 205) | Standard wire format; bitsliced 2-of-3 Keccak and honest-majority CNF | Standard FIPS 205 |
| `Baggy` | Stateless signing; cached upper layers, pruned PORS+FP few-time tree | `<= 71,654 B` |
| `Jorts` / `JortsPoseidon2` | Stateful 1-round online threshold signing; Poseidon2 variant feeds Hem | `4,172–4,776 B` |
| `JortsKeccak256` (`Ev80-1TX` / `Std128`) | Solana `sol_keccak256` 2-of-3 RSS Mode 3B and `t`-of-`n` quorum (`h = 10`) | `868 B` / `2,408 B` + `2,084 B` |
| `Corduroy` | Stateless Poseidon2 hypertree for public aggregation | `76,896 B` |
| `Compact1122` (`FrontierSumFts`) | One-use live votes and dual-auth spend guard; SIMD batch verify | `1,122 B` (`1,194 B` epoch) |

`BeltLatch` and `HemDynamicShamirQuorum` preserve one validator key across roster/threshold rotations, anchored to TPM 2.0 NV counters (`Tpm2NvMonotoneAnchor`), disjoint filesystem mounts (`FsDirectoryMonotoneAnchor`), and VM generation guards (`VmGenIdForkGuard`). `run_dealerless_personal_release_dkg_over_wire` handles dealerless enrollment; `OtMesh` runs echo-committed active Beaver sacrifice (`31 µs` online check).

### Pure-Quintic Hem / `QSAGIVC2` Aggregation & Vulkan GPU Parity (`qsag-agg`, `qsag-accel`)
- **Fine-grained parallel CPU prover (`QSAGHQM2` / `QSAGHEM\x04` / `QSAGIVC2`):** Parallel degree-9 row sumcheck, per-signer trace population, and spawn-flat Goldilocks NTT produce byte-identical proofs over $\mathbb{F}_{p^5}$ ($p = 2^{64} - 2^{32} + 1$) with `TurboShake400` or `Poseidon2Gl24` canopies. On a 24-thread Ryzen 9 9950X, 128-signer Beam (`4 × 32` Jorts) subnet-0 proving runs in **`1.64 s`** (`< 2.28 s` slot budget, `4.0×` speedup) and verifies in **`4.02 ms`** multi-core (i9-12900). High-arity `QSAGIVC2` packs up to `131,072` `(shard, signer)` leaves into one Johnson-radius WHIR opening (`256` shards proved in **`18.0 s`**, `761,549 B`).
- **Zero-knowledge statements (`zk-Hem v2`: `QSAGZKH2` / `QSAGZKS2`):** Tags 16–19 (`Johnson400`, `RateHalfJohnson`) with Lean-verified WHIR schedule certificates over `2^16..2^28`.
- **Vulkan GPU parity:** `VulkanSpirvBackend::try_new_portability()?.public_fp5_session()` matches CPU proof bytes bit-for-bit on Apple M2 Max (MoltenVK, subgroup 32) and Linux `llvmpipe` (subgroup 8) for fused `coset_lde -> canopy` and complete `HemQuintic128` proofs. `try_new_audited()` runs VRAM-resident fused pipelines on AMD RX 6750 XT (Mesa RADV) enforcing Wave32, zero scratch, zero register spills, VRAM scrubbing, and keyed `ExecutionReceipt`s.

### 19-Chain PQ Migration & Wallet/Credential Suite (`qsag-migrate`, `qsag-hd`, `qsag-policy`, `qsag-cred`)
- **19 classical-to-PQ migration statements:** Proves classical key ownership inside `QSHEMOW2` / `QSAGZKH2` / `QSAGZKS2` across Bitcoin/Taproot/Ethereum `secp256k1`, Solana `Ed25519`, `BLS12-381`, and Zcash NU7 (Sapling, Orchard, ZIP-2005 Ironwood, ZIP-2007 Transparent).
- **Wallets, policy & credentials:** `PiHdCommitInventory` HD wallets, velocity/allowlist `qsag-policy`, `SpongeMacaroon`, `PqBiscuit`, unlinkable `QSAGCAU1`, Shamir-SPDZ Poseidon2 TOPRF, threshold ML-DSA-44/65/87, and BlindVC.

### Formal Verification (`lean/`, `aeneas/`)
The Lean 4 protocol library (`lean/`, 367 modules, including `JortsKeccakProfiles` and all 13 `zk-Hem v2` WHIR schedule certificates) covers the signing, threshold, and aggregation math; Aeneas MIR extractions (`aeneas/lean/`, `aeneas/lean-whir/`) connect `174 / 197` custody functions and `86` WHIR functions to their specifications; and ELF/SPIR-V checks cover secret-independence and equivalence for 28 `.rlib` symbols and `poseidon2_perm12.spv`. Full breakdown and per-theorem boundaries live in [`ASSURANCE.md`](ASSURANCE.md).

## Measured Benchmarks

| Workload | Hardware & Config | Measured Result | Wire / Notes |
| --- | --- | ---: | ---: |
| Solana SBF treasury (`Everyday80-1TX`, default) | Solana Devnet (`4.5.0-rc.1`, SBPFv3) & LiteSVM | **1 atomic tx · `84,957 CU` live Devnet** | `1,081–1,113 B` tx · `5,000` lamports · `0` staging rent |
| Solana SBF treasury (`Standard128` dual-auth) | LiteSVM / Agave 4.3.2 (3-of-4 + Guard) | **7 txs · `167,789–167,931 CU`** (`164k` settle) | `4,564 B` staged · `35,000` lamports (rent refunded) |
| `QSAGHQM2`, 1 / 2 / 4 / 8 Jorts signers | Ryzen 9 9950X (24T, `TurboShake400`) | **`92 / 144 / 260 / 454 ms`** prove (`2.7×–3.7×`) | `309–391 KB` · `1.2–2.1 ms` verify |
| Beam `4 × 32` Jorts (`QSAGHEM\x04`) | 9950X prove / i9-12900 verify | **`1.64 s`** subnet-0 (`6.34 s` joint) · **`4.02 ms`** verify | `2,072,874 B` (`0.15×` ML-DSA-44) |
| Beam `16` Jorts + `2` Corduroy | 9950X prove / i9-12900 verify | **`827 ms`** subnet-0 (`2.54 s` joint) · **`3.57 ms`** verify | `978,020 B` (`0.04×` ML-DSA-44) |
| `QSAGIVC2`, 2 / 16 / 256 shards | Ryzen 9 9950X (24T, `TurboShakeJohnson400`) | **`460 ms` / `1.28 s` / `18.0 s`** prove (`4.6×` at 256) | `350–762 KB` · `32–35 ms` verify |
| 3-of-4 BFT Shamir / 2-of-3 Prepared Jorts | i9-12900 / Zen 5 | **`0.87 ms`** / **`1.0 ms`** mem (`81 ms` WAN) | `4,172 B` / `4,328 B` |
| `Compact1122` batch verify (`1,200` votes) | 8 threads (`1.23 s` 1-core) | **`158–187 ms`** | `1,122 B` / vote |
| RX 6750 XT VRAM `coset_lde -> canopy` & Merkle | Mesa RADV Wave32 (`0` spills) | **`1.06×–1.29×`** fused · **`39.29 ms`** `2^20` Merkle (`74.8×`) | `2.39×` 1-signer `Poseidon2Gl24` prove |

## Run Locally

```sh
# 1. Solana PQ treasury migration + 2-of-3 / 3-of-4 Everyday80 1-TX & Standard128 demo (requires OpenSSL 3+)
cargo run --release -p qsag-cli --no-default-features --example solana_pq_treasury

# 2. Ethereum Beam Chain hierarchy benchmark (< 1.65 s subnet prove on 9950X, < 4.1 ms verify on i9-12900)
cargo run --locked --release -p qsag-agg --example mock_ethereum_beam

# 3. Portable Vulkan GPU == CPU wire parity (set QSAG_ALLOW_USER_VULKAN_LOADER=1 on macOS)
QSAG_VK_DEVICE=0 cargo test -p qsag-agg --features vulkan --lib vulkan_wire_parity_hqm2 -- --ignored --nocapture
```

Additional entry points: `cargo run --release -p qsag-cli -- kat`, `cargo run --release -p qsag-cli --example threshold_slh_dsa_quickstart`, and `QSAG_TREASURY_SO=crates/qsag-solana-sbf/artifacts/qsag_solana_sbf.so cargo test --manifest-path crates/qsag-solana-sbf/Cargo.toml --locked --release --test svm_pq_treasury -- --nocapture`.

## Repository Map

| Path | Role |
| --- | --- |
| `crates/qsag-solana-sbf/` | Zero-heap Agave SBF treasury (`sol_keccak256` `Everyday80-1TX`, `Standard128` dual-auth, `Cat1-1TX`) and LiteSVM suite |
| `crates/qsag-core/`, `qsag-fts/`, `qsag-quorum/` | Cut-the-Hash signing (`SLH-DSA`, `Baggy`, `Jorts`, `JortsKeccak256`, `Corduroy`), `Compact1122`, `BeltLatch`, dynamic quorums, dealerless DKG |
| `crates/qsag-agg/`, `qsag-accel/`, `qsag-asm/` | `HemQuintic128`, `zk-Hem v2`, `QSAGIVC2` provers/verifiers, Vulkan SPIR-V backends, constant-time assembly |
| `crates/qsag-migrate/`, `qsag-hd/`, `qsag-addr/`, `qsag-policy/`, `qsag-cred/` | 19-chain classical-to-PQ migration proofs, HD wallets, addresses, spend policies, macaroons/Biscuit/TOPRF/BlindVC |
| `crates/qsag-cli/` | CLI, KAT runner, and end-to-end Solana/Beam/SLH-DSA examples |
| `lean/`, `aeneas/` | Lean 4 protocol proofs (`JortsKeccakProfiles`, WHIR certificates) and Aeneas MIR verifications |
| `docs/`, `paper/`, `ASSURANCE.md` | GitHub Pages site (`docs/index.html`), benchmarks, Solana contract, Typst papers, assurance inventory |

## Assumptions & Scope

`qsag` is research software with no external security audit. See [`ASSURANCE.md`](ASSURANCE.md) and [`crates/qsag-agg/SECURITY.md`](crates/qsag-agg/SECURITY.md) for full details.

- **Solana vault capacity & migration:** Each fixed quorum root holds up to `1,024` one-time leaves (`h = 10`). Classical-to-PQ Ed25519 migration proofs currently verify in the host example rather than inside the SBF program.
- **Rust AIR vs. Lean model:** The Hem row AIR (`crates/qsag-agg/src/hem_quintic/rows.rs`) and committee leaf relation (`crates/qsag-agg/src/zk_hem/recursive_ivc/leaf.rs`) are handwritten in Rust and modeled in Lean rather than synthesized from Lean descriptors.
- **QROM & extractor assumptions:** `zk-Hem v2` succinct QROM reductions are conditional on Merkle root consistency, collision bounds, extractor bridging, and ideal-hash assumptions. `QSAGIVC2` has checked QROM error accounting (`< 2^-128`) without a mechanized Lean extractor.
- **GPU parity & witness isolation:** Bit-exact Vulkan parity is verified on AMD RX 6750 XT (RADV), Apple M2 Max (MoltenVK, subgroup 32), and Linux `llvmpipe` (subgroup 8); physical Wave64, NVIDIA, and Intel GPUs remain untested. `try_new_portability()` is for public aggregation only; private-witness proving requires `try_new_audited()`.

## Sibling Repositories

| Repository | Role | Live Page |
| --- | --- | --- |
| [**`dreggference`**](https://github.com/emberian/dreggference) | Solana SBF confidential AI inference channels (`DRGCHN01`) & `PTJ1` single-column fraud court | [Explorer](https://emberian.github.io/dreggference/) |
| [**`hfhss`**](https://github.com/emberian/hfhss) | `StreamReinsPIRe-PTQ1`, `Dark-PoUW` / `LPN-PoUW`, `Ext2` 3PC, VDPF splines, `C127` GLU, and `ErasureReceipt`s | [Live Verifier](https://emberian.github.io/hfhss/) |
| [**`llama-dark-pouw`**](https://github.com/emberian/llama-dark-pouw/tree/dark-pouw) | Metal & Vulkan GPU miner/runtime for `PTQ1_0` Matrix-LWE, `LPN-PoUW`, and zero-custodian RLWE over 27B ternary models | — |
| [**`dsig-v2`**](https://github.com/emberian/dsig-v2) | Native `Circle-P256`, `GF(2^64)` binary spine, `WRegion`/Law #1 coprocessors, `Radix8-Ajtai`/`TTRP-PikkuFold`, and Shielded Dark FBA | [Overview](https://emberian.github.io/dsig-v2/) |
| [**`panzk`**](https://github.com/emberian/panzk) | Pancake semantic zkVM, `Circle-P256` + `GF(2^64)` passkeys, `zkTLS` receipts, and zero-copy parsers | [Overview](https://emberian.github.io/panzk/) |
| **`qsag`** *(this repo)* | Native `sol_keccak256` Solana PQ treasury, `Cut-the-Hash` signing, Beam `Hem` / `QSAGIVC2`, and 19-chain migration | [Overview](https://emberian.github.io/qsag/) |
| [**`keygate`**](https://github.com/emberian/keygate) | Non-possession credential broker, policy-gated Solana & channel signing, and PQ output guardrails | — |
| [**`zkml-research`**](https://github.com/emberian/zkml-research) | Open research notes, measurements, and verdicts on verifiable ML and encrypted inference | [Index](https://emberian.github.io/zkml-research/) |
| [**`aikwua`**](https://github.com/emberian/aikwua) | Survey and hiding PQ telemetry-chain proof demo for verifying AI datacenter compute | — |

Standalone silicon/FPGA verifier designs live in [`qsag-chip`](https://github.com/emberian/qsag-chip).

## License

Dual-licensed under [Apache-2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT).
