<img src="assets/qsag-mascot.png" alt="qsag mascot" width="110" align="right" />

# `qsag` — Post-Quantum Threshold Custody, `< 4.1 ms` Beam Aggregation & 19-Chain PQ Migration

[![GitHub Pages](https://img.shields.io/badge/Overview_Page-emberian.github.io%2Fqsag-60a5fa?style=flat-square)](https://emberian.github.io/qsag/)
[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-fb7185?style=flat-square)](LICENSE-APACHE)

> **Interactive overview & Solana PQ custody explorer:** [emberian.github.io/qsag](https://emberian.github.io/qsag/) · **Formal assurance:** [`ASSURANCE.md`](ASSURANCE.md) · **Benchmarks:** [`docs/PERFORMANCE.md`](docs/PERFORMANCE.md) · **Solana PQ custody:** [`docs/SOLANA_PQ_CUSTODY.md`](docs/SOLANA_PQ_CUSTODY.md)

`qsag` is a zero-runtime-dependency Rust + Lean 4 post-quantum custody, threshold signing, signature aggregation, and classical-to-post-quantum key migration suite (`MIT OR Apache-2.0`). It combines **Cut-the-Hash** MPC threshold signing, pure-quintic **Hem** / **zk-Hem v2** / **QSAGIVC2** aggregation over $\mathbb{F}_{p^5}$, hardware-anchored quorum handoffs, portable public Vulkan GPU provers (Apple M2 Max MoltenVK & AMD RADV), and 19-chain PQ migration (Solana, Bitcoin/Taproot, Ethereum, Zcash NU7).

---

## Why `qsag` exists

1. **Quantum-safe signatures are huge, and naïve threshold hash-based signing is slow.** **Cut-the-Hash** evaluates only the four secret hash-oracle families inside MPC (depth 16 hashes for FIPS 205 SLH-DSA, 4 for Jorts/Baggy/Corduroy), opens the boundary digests, and constructs the public Merkle layers in the clear—delivering **0.87 ms** 3-of-4 BFT Shamir Jorts threshold signing (`4,172 B`) and **1.0 ms** 2-of-3 prepared signing in memory.
2. **Consensus committees (Ethereum Beam, rollups, validator sets) need millisecond post-quantum aggregate verification.** **HemQuintic128** (`QSAGHQM2` / `QSAGHEM\x04`) and high-arity **QSAGIVC2** prove committee verification with sumcheck + Johnson-radius WHIR over $\mathbb{F}_{p^5}$ ($p = 2^{64} - 2^{32} + 1$), verifying 128-signer Beam hierarchies in **4.02 ms** (`< 8.0 ms` target) and packing up to **131,072** `(shard, signer)` leaves into one commitment.
3. **Existing Solana, Bitcoin, Ethereum, and Zcash treasuries need a safe migration bridge to PQ custody.** `qsag-migrate` proves classical key ownership inside `QSAGZKH2` / collaborative `QSAGZKS2` zero-knowledge proofs across 19 statement kinds, and the Solana host example demonstrates Ed25519 migration to 2-of-3 and 3-of-4 committees. The Agave SBF treasury verifies both approvals and pays native SOL from a reusable PDA. [Custody protocol and benchmarks](docs/SOLANA_PQ_CUSTODY.md)

---

## What actually ships today

### 1. Cut-the-Hash Threshold Signing & Quorum Switching (`qsag-core`, `qsag-quorum`, `qsag-fts`)
| Format | Role | Signature Size |
| --- | --- | ---: |
| **SLH-DSA (FIPS 205)** | Standard wire format; bitsliced 2-of-3 Keccak & `IsolatedCnfParty` honest-majority CNF | Standard FIPS 205 |
| **Baggy** | Stateless signing; cached public upper layers, pruned PORS+FP few-time tree | `≤ 71,654 B` |
| **Jorts / JortsPoseidon2** | Stateful 1-round online threshold signing; Poseidon2 variant feeds Hem | `4,172–4,776 B` |
| **JortsKeccak256 (`Ev80-1TX` / `Std128`)** | Native Solana `sol_keccak256` 2-of-3 RSS Mode 3B & `t`-of-`n` quorum; `1,024` leaves (`h=10`) | `868 B` (`1`-tx) / `2,408 B` + `2,084 B` guard |
| **Corduroy** | Stateless Poseidon2 hypertree for public aggregation | `76,896 B` |
| **Compact1122 (`FrontierSumFts`)** | One-use live votes & dual-auth spend guard; SIMD batch verify | `1,122 B` (`1,194 B` epoch vote) |

- **Hardware anti-rollback & quorum switching**: `BeltLatch` + `HemDynamicShamirQuorum` preserve one `JortsPoseidon2` validator key across roster/threshold changes, anchored to TPM 2.0 NV counters (`Tpm2NvMonotoneAnchor`), disjoint-mount directories (`FsDirectoryMonotoneAnchor`), and VM generation guards (`VmGenIdForkGuard`).
- **Dealerless enrollment & active Beaver sacrifice**: `run_dealerless_personal_release_dkg_over_wire` eliminates trusted dealers; `OtMesh` runs two-round echo-committed active Beaver sacrifice (`< 2^-255` per staged triple, `31 µs` online check).

### 2. Pure-Quintic Hem Aggregation & GPU Provers (`qsag-agg`, `qsag-accel`)
- **Public committees (`QSAGHQM2` / `QSAGHEM\x04`)**: 50-byte `TurboShake400` or 7-limb `Poseidon2Gl24` Canopy digests verified against a `PreparedPolicyRegistry`.
- **Zero-knowledge statements (`zk-Hem v2`: `QSAGZKH2` / `QSAGZKS2`)**: tags 16–17 (`Johnson400`) and 18–19 (`RateHalfJohnson`) with constructively discharged Lean WHIR schedule certificates (`0 sorry`, `0 Classical.choice`) strictly `< 2^-128` QROM at `Q ≤ 2^64` across all 13 deployed sizes `2^16..2^28`.
- **High-arity committee batches (`QSAGIVC2`)**: replaces retired binary `QSAGIVC1`; stacks up to `131,072` `(shard, signer)` leaf assignments (`79,432` rows each) into one WHIR opening with `42 B`/shard public rosters (`350,127 B` at 2 shards → `761,549 B` at 256 shards).
- **Portable Public Vulkan + Audited RADV (`7929f1a5`)**: `VulkanSpirvBackend::try_new_portability()?.public_fp5_session()` achieves **100% bit-exact GPU == CPU parity** on **Apple M2 Max (MoltenVK, subgroup 32)** for fused `coset_lde -> canopy` and complete 1- and 8-signer `HemQuintic128` proofs (`TurboShake400` & `Poseidon2Gl24`), plus forced Linux `llvmpipe` parity. Audited `try_new_audited()` enforces Wave32, `0` scratch, `0` register spills, VRAM scrubbing, and keyed `ExecutionReceipt`s on **AMD Radeon RX 6750 XT (Mesa RADV)**.

### 3. Solana PQ Treasury Custody & 19-Chain Key Migration (`qsag-migrate`, `qsag-hd`, `qsag-policy`, `qsag-cred`)
- **19 migration statement kinds**: Bitcoin/Taproot/Ethereum `secp256k1`, Solana `Ed25519`, `BLS12-381`, and Zcash NU7 Sapling, Orchard, ZIP-2005 Ironwood, and ZIP-2007 Transparent (`QSHEMOW2` / `QSAGZKH2` / `QSAGZKS2`).
- **Solana PQ treasury on native `sol_keccak256`**. A **55,080-byte** zero-heap SBF program (`2,624 B` max stack frame, `1,024`-leaf `h=10` vaults) ships two primary tiers inside Solana's default 200k CU budget: **`Everyday80-1TX`** (default, `>= 159b` cl / `>= 80b` qu: **1 atomic `1,113 B` tx**, **`85,054–85,195 CU`**, `5,000` lamports, `0` staging PDAs) and **`Standard128`** dual-auth Cat-5 (`> 254.9b` cl / `>= 128b` qu: **7 txs**, `164,016–164,158 CU` atomic verify+settle+close, `167,789–167,931 CU` total, `35,000` lamports, zero cursor) — a **`765×–1,509×` CU** and **`28×–198×` tx reduction** vs the prior `128.31M CU` / `198`-tx baseline. [Compiled program](crates/qsag-solana-sbf/artifacts/qsag_solana_sbf.so) · [Benchmarks & contract](docs/SOLANA_PQ_CUSTODY.md)
- **Wallets, capabilities & blind credentials**: `PiHdCommitInventory` HD wallets, stateful velocity/allowlist `qsag-policy`, `SpongeMacaroon` / `PqBiscuit` / unlinkable `QSAGCAU1`, Shamir-SPDZ Poseidon2 TOPRF, threshold ML-DSA-44/65/87, and BlindVC.

---

## Measured Benchmarks & Formal Verification

### Signing, Aggregation & GPU Proving (`docs/PERFORMANCE.md`, `paper/cut-the-hash.typ`)
| Workload | Hardware & Config | Measured Result | Wire / Size |
| --- | --- | ---: | ---: |
| **Ethereum Beam `4 × 32` Jorts (`QSAGHEM\x04`)** | `i9-12900` (`TurboShake400`, release) | **`4.02 ms`** verify (`16.93 ms` 1-core) | `2,072,874 B` (`0.15×` ML-DSA-44) |
| **Ethereum Beam `16` Jorts + `2` Corduroy** | `i9-12900` (`TurboShake400`, release) | **`3.57 ms`** verify (`9.12 ms` 1-core) | `978,020 B` (`0.04×` ML-DSA-44) |
| **High-Arity `QSAGIVC2` (2 / 16 / 64 / 256 shards)** | `TurboShakeJohnson400` | 1 WHIR opening, up to `131,072` leaves | `350,127–761,549 B` |
| **3-of-4 BFT Shamir Jorts signing** | `i9-12900` (2.44 ms Zen 5) | **`0.87 ms`** | `4,172 B` |
| **2-of-3 Prepared Jorts signing** | Zen 5 / simulated WAN | **`1.0 ms`** mem / `81 ms` WAN | `4,328 B` |
| **Compact1122 batch verify (`1,200` votes)** | 8 threads (1.23 s 1-core) | **`158–187 ms`** | `1,122 B` / vote |
| **Solana SBF treasury (`Everyday80-1TX` default)** | LiteSVM / Agave 4.3.2, 2-of-3 RSS Mode 3B & 3-of-4 | **1 atomic tx** · **85,054–85,195 CU** (`0` staging!) | **`1,113 B` tx** · **5,000 lamports** |
| **Solana SBF treasury (`Standard128` Dual-Auth Cat-5)** | LiteSVM / Agave 4.3.2, 3-of-4 + 1-use `WOTS+C-Guard` | **7 txs** · **167,789–167,931 CU** (settle **164k CU**) | `4,564 B` staged · **35,000 lamports** |
| **RX 6750 XT VRAM `coset_lde -> canopy` fusion** | Mesa RADV Wave32 (`0` spills) | **`1.06×–1.29×`** fused (`1` submit, `0` PCIe RT) | `2.39×` 1-signer `Poseidon2Gl24` prove |
| **RX 6750 XT Poseidon2-12 Merkle (`2^20` leaves)** | Mesa RADV vs `i9-12900` CPU | **`39.29 ms`** vs `2,940.28 ms` (**`74.8×`**) | `10/10` planted faults caught |

### Formal Assurance (`ASSURANCE.md` — `6/6` Paranoid Lean Kernels)
| Package | Modules | Theorems (Decls) | Kernels | Notes |
| --- | ---: | ---: | :---: | --- |
| **Protocol library (`lean/`)** | `367` | **`18,187`** (`38,967`) | `6 / 6` | `0 sorry`, axioms `{propext, Quot.sound}`; all 13 `zk-Hem v2` schedule certs discharged (`0 Classical.choice`) |
| **Custody MIR (`aeneas/lean/`)** | `46` | **`1,026`** (`2,327`) | `6 / 6` | `174 / 197` (`88.3%`) production-called Rust functions extracted |
| **WHIR MIR (`aeneas/lean-whir/`)** | `14` | **`461`** (`707`) | `6 / 6` | `86` extracted functions anchored to spec proofs |
| **Machine code & SPIR-V** | `28` `.rlib` syms | `3,355` instructions | ELF+SPV | DOIT/DIT secret-independent, `26/28` functional equiv, `7` `ELF ≃ Math ≃ MIR` triangles, universal `poseidon2_perm12.spv`, `0` CT-audit errors |

---

## Run in 3 Commands

```sh
# 1. Run Solana PQ treasury migration + 2-of-3 / 3-of-4 Everyday80 1-TX & Standard128 demo (requires OpenSSL 3+)
cargo run --release -p qsag-cli --no-default-features --example solana_pq_treasury

# 2. Run Ethereum Beam Chain regional verification benchmark (< 4.1 ms on multi-core x86-64)
cargo run --locked --release -p qsag-agg --example mock_ethereum_beam

# 3. Verify portable Vulkan GPU == CPU wire parity (set QSAG_ALLOW_USER_VULKAN_LOADER=1 on macOS)
QSAG_VK_DEVICE=0 cargo test -p qsag-agg --features vulkan --lib vulkan_wire_parity_hqm2 -- --ignored --nocapture
```

*(Other quickstarts: `cargo run --release -p qsag-cli -- kat`, `cargo run --release -p qsag-cli --example threshold_slh_dsa_quickstart`, `cargo run --release -p qsag-cli --example succinct_k_to_1_aggregation -- --signers 8`.)*

---

## Honest Threat Model & Explicit Boundaries

`qsag` is a research prototype with no external audit. Read [`ASSURANCE.md`](ASSURANCE.md) and [`crates/qsag-agg/SECURITY.md`](crates/qsag-agg/SECURITY.md) for per-claim boundaries:

1. **Solana verification cost & capacity.** Two consecutive LiteSVM payments execute in **1 atomic tx (`85,054–85,195 CU`, `5,000` lamports, `0` staging rent)** under `Everyday80-1TX` (default) and **7 txs (`167,789–167,931 CU`, `164k CU` verify+settle, `35,000` lamports, full `24.38M`-lamport stage rent refunded)** under `Standard128` dual-auth. Each fixed quorum root supports up to `1,024` leaves (`h = 10`). The legacy migration proof runs in the host example. [Per-phase costs and reproduction commands](docs/SOLANA_PQ_CUSTODY.md)
2. **Rust AIR vs. Lean model:** The Hem row AIR (`hem_quintic/rows.rs`) and committee leaf relation (`recursive_ivc/leaf.rs`) are currently written in Rust and modeled in Lean rather than emitted from Lean descriptors.
3. **Cryptographic & extractor assumptions:** `zk-Hem v2` succinct QROM reductions remain conditional on Merkle root consistency, Merkle collision bounds, extractor bridging, and ideal-hash assumptions. `QSAGIVC2` has checked QROM error accounting (`< 2^-128`) without a mechanized Lean extractor yet.
4. **Hardware GPU coverage:** Bit-exact Vulkan parity is verified on **AMD Radeon RX 6750 XT (RADV)**, **Apple M2 Max (MoltenVK, subgroup 32)**, and Linux **`llvmpipe` (subgroup 8)**. Physical Wave64, NVIDIA, and Intel GPUs still need parity test runs.
5. **Private witness Vulkan sessions:** Portable sessions (`try_new_portability`) are strictly for **public** signature aggregation; private-witness proving requires `try_new_audited()` enforcing Wave32, `0` scratch, and `0` spills.

---

## Constellation

| Repository | Role | Live Page |
| --- | --- | --- |
| [**`dreggference`**](https://github.com/emberian/dreggference) | Solana SBF confidential inference marketplace, Dark FBA (`FBA1`) & `PTJ1` single-column fraud court | [Explorer](https://emberian.github.io/dreggference/) |
| [**`hfhss`**](https://github.com/emberian/hfhss) | Dark-PoUW blind encrypted inference, `Ext2` 3PC, smudging-free threshold decrypt & `1,072 B` `ErasureReceipt`s | [Live Verifier](https://emberian.github.io/hfhss/) |
| [**`llama-dark-pouw`**](https://github.com/emberian/llama-dark-pouw/tree/dark-pouw) | Metal & Vulkan GPU miner/runtime for `PTQ1_0` Matrix-LWE & `LPN-PoUW` over 27B ternary models | — |
| [**`dsig-v2`**](https://github.com/emberian/dsig-v2) | Law #1 Lean-emitted ZK coprocessors, shared bit-table spine & 3-custodian `Ext5` Dark FBA | [Overview](https://emberian.github.io/dsig-v2/) |
| [**`panzk`**](https://github.com/emberian/panzk) | Pancake semantic zkVM + zero-knowledge WebAuthn ES256 passkey verifier (`113–132 ms` setup) | [Overview](https://emberian.github.io/panzk/) |
| **`qsag`** *(this repo)* | PQ threshold signing (`Cut-the-Hash`), `< 4.1 ms` Beam aggregation (`Hem` / `QSAGIVC2`) & 19-chain migration | [Overview](https://emberian.github.io/qsag/) |
| [**`keygate`**](https://github.com/emberian/keygate) | Non-possession credential broker, isolated Solana signing with spend/allowlist caps & `< 30 ms` PQ guardrails | — |

Standalone silicon/FPGA verifier designs live in [`qsag-chip`](https://github.com/emberian/qsag-chip).

## License

Authored by ember arlynx (`<ember@lunar.town>`). Dual-licensed under [Apache-2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT).
