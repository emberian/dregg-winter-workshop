# HemQuintic128 (`QSAGHQM2`), Regional Hierarchy (`QSAGHEM\x04`) & Vulkan Performance — Canonical Release Profile (`codegen-units = 1`)

Run the workloads below from the repository root with the pinned toolchain and the workspace release profile. Cargo sets `opt-level = 3`, `lto = "thin"`, and `codegen-units = 1`. Use these settings without environment overrides so the benchmark keeps the code-generation configuration used for the release constant-time screen. [Cargo profile](../Cargo.toml) · [Constant-time evidence](SECURITY_AND_CT_PROOFS.md#constant-time-screen-of-the-current-release-archives)

## Fine-grained parallel prover (2026-12-02)

The prover's per-signer, per-pair and per-coefficient loops now run on scoped workers with dynamic chunk claiming instead of serially or in one-chunk-per-worker static splits: the HQM2 row sumcheck evaluates and folds its pair table in parallel, per-signer signature verification and trace population fan out over signers, the Goldilocks NTT deals each stage's butterflies as one job pool per stage (previously one OS thread per block per stage), the NTT coefficient fill and bit-reversal are parallel, and the `QSAGIVC2` per-witness assignment/table loop fans out over `(shard, signer)` leaves. Proofs are bit-identical to the sequential prover (field addition is commutative; every pass computes the same values in the same transcript order) — the `hqm2_small_committee_timings` proof digests and `cshake_proof_bytes_kat` are unchanged.

Measured on `2026-12-02` on an idle-ish `AMD Ryzen 9 9950X` (24 hardware threads, `Linux x86_64`, `rustc 1.99.1`, canonical `--release` profile, host load `2.6–6.1`), baseline and parallel binaries interleaved in the same window (min of interleaved rounds; baseline = the same tree with the sequential prover):

| Workload (`TurboShake400`) | Wire (B) | Sequential prove (ms) | Parallel prove (ms) | Speedup | Verify (ms) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `QSAGHQM2`, 1 Jorts signer | 309,131 | 252.5 | **92.2** | **2.7×** | 1.3 → 1.3 |
| `QSAGHQM2`, 2 Jorts signers | 334,321 | 454.4 | **144.1** | **3.2×** | 1.0 → 1.2 |
| `QSAGHQM2`, 4 Jorts signers | 359,691 | 866.4 | **259.6** | **3.3×** | 1.3 → 1.5 |
| `QSAGHQM2`, 8 Jorts signers | 390,821 | 1,698.1 | **454.2** | **3.7×** | 1.9 → 2.1 |
| Beam 4 × 32 Jorts, subnet-0 prove | 2,072,874 | 6,544.6 | **1,641.0** | **4.0×** | 5.4 → 5.5 (mc) |
| Beam 4 × 32 Jorts, joint prove | 2,072,874 | 26,272.7 | **6,337.0** | **4.1×** | — |
| Beam 16 Jorts + 2 Corduroy, subnet-0 | 978,020 | 3,419.1 | **826.7** | **4.1×** | 4.2 → 3.6 (mc) |
| Beam 16 Jorts + 2 Corduroy, joint | 978,020 | 9,993.1 | **2,542.4** | **3.9×** | — |
| `QSAGIVC2`, 2 shards | 350,127 | 796.1 | **460.4** | **1.7×** | 47.8 → 34.3 |
| `QSAGIVC2`, 16 shards | 477,147 | 5,840.0 | **1,275.8** | **4.6×** | 48.5 → 32.2 |
| `QSAGIVC2`, 256 shards | 761,549 | 82,240.9 | **18,018.3** | **4.6×** | 80.4 → 35.4 |

The subnet-aggregator prove of the 128-signer Beam workload (`1,641 ms`) now fits the `~2.28 s` one-subnet-prove budget of a 4 s Beacon slot with margin. `QSAGIVC2` "sequential" is the parallel-capable binary under `QSAG_WORKERS=1` (the pre-change binary cannot run this benchmark end-to-end: `026678c1` gated the `QSAGIVC2` row-sumcheck verifier at degree 8 while the wire carries the degree-9 round polynomial of SECURITY.md §4, so every honest proof was rejected until the gate was corrected to `params::ROW_DEGREE`; wire bytes are unaffected). Reproduce with:

```sh
cargo test --locked --release -p qsag-agg --lib hqm2_small_committee_timings -- --ignored --nocapture
cargo test --locked --release -p qsag-agg --lib high_arity_batch_timings -- --ignored --nocapture
cargo run --locked --release -p qsag-agg --example mock_ethereum_beam
```

## Ethereum Beam Chain verification & regional hierarchy (`QSAGHEM\x04`)

Measured on `2026-12-01` (runtime AVX2/AVX-512/NEON SIMD 12-round TurboSHAKE256 + 24-round cSHAKE256, zero-copy verification) on an idle `Intel Core i9-12900` (16 P-threads + 8 E-threads, 24 hardware threads, `Linux x86_64`, `rustc 1.99.1`, canonical `--release` profile, `24 GiB` memory limit, host load average `3.77 -> 4.27` during `mock_ethereum_beam`, zero competing CPU workloads). Both Beam hierarchy workloads verify well under the `8.0 ms` multi-core target (`4.02 ms` and `3.57 ms`; an earlier quiet-host run at `load 1.89` measured `4.13 ms` and `3.22 ms`; `3-of-4 BftShamirJorts` DVT signing ran in `0.87 ms`, `4,172 B`). Timings exclude key generation and signing.

Both hierarchies are larger than the raw ML-DSA-44 signatures for the same signer count. The numerator includes every regional proof. The denominator counts one 2,420-byte signature per active signer, excluding keys, policy and framing. All members sign in these fixtures, giving 309,760 bytes for 128 signers and 43,560 bytes for 18. This compares payload sizes only.

| Beam workload (`TurboShake400`) | Shards | Signers | Hierarchy wire (B) | Hierarchy bytes / raw ML-DSA-44 bytes | Subnet 0 prove (ms) | Joint prove (ms) | Verify, all workers (ms) | Verify, one worker (ms) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 × 32 Jorts | 4 | 128 | 2,072,874 | 6.69× | 7,348.5 | 27,678.1 | **4.02** | 16.93 |
| 16 Jorts + 2 Corduroy | 2 | 18 | 978,020 | 22.45× | 3,630.0 | 10,724.3 | **3.57** | 9.12 |

```sh
cargo run --locked --release -p qsag-agg --example mock_ethereum_beam
cargo run --locked --release -p qsag-cli --example succinct_k_to_1_aggregation -- --signers 8
```

The 32 B registry root identifies the prepared policies. The `wire` column counts the full encoded hierarchy, including the child evidence checked by a fresh verifier. [Beam measurements](../crates/qsag-agg/examples/mock_ethereum_beam.rs) · [CLI fixture](../crates/qsag-cli/examples/succinct_k_to_1_aggregation.rs)

### Historical pre-SIMD x86_64 baseline (`2026-11-23`)

Prior to the runtime SIMD TurboSHAKE/cSHAKE kernels and zero-copy verifier passes (`2026-11-23`, `AMD EPYC-Milan` 16 cores / 32 threads, `Linux 6.12.107 x86_64`, `rustc 1.99.1`, `16 GiB` cap, shared host load average `~22–29`), the same workloads measured:

| Historical baseline (`TurboShake400`) | Shards | Signers | Wire (B) | Prove / Joint prove (ms) | Verify, all workers (ms) | Verify, one worker (ms) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| CLI: 8/8 Jorts, shared message | 1 | 8 | 392,971 | 4,400 | 19.49 | — |
| Beam: 4 × 32 Jorts | 4 | 128 | 2,072,874 | 60,995.1 | 32.42 | 69.00 |
| Beam: 16 Jorts + 2 Corduroy | 2 | 18 | 978,020 | 23,870.8 | 21.58 | 34.52 |

## High-arity committee aggregation (`QSAGIVC2`)

`QSAGIVC2` (`prove_high_arity_tree` / `verify_high_arity_tree`) replaces the retired binary recursive `QSAGIVC1` format. It stacks up to 131,072 distinct `(shard, signer)` leaf assignments (79,432 rows each) into one table and opens a single Johnson-radius WHIR commitment (`Profile::CshakeJohnson400` or `Profile::TurboShakeJohnson400`) with a 42-byte public roster record per shard (`350,127 B` at 2 shards, `477,147 B` at 16 shards, `585,707 B` at 64 shards, `761,549 B` at 256 shards).

```sh
cargo test --locked --release -p qsag-agg --lib high_arity_batch_timings -- --ignored --nocapture
```

See [high_arity_ivc.rs](../crates/qsag-agg/src/zk_hem/recursive_ivc/high_arity_ivc.rs) and the [scaling report](QUORUM_AND_CONSENSUS_SCALING.md) for full batch timings and sparse committee sizing.

## Radeon RX 6750 XT Vulkan VRAM-resident `coset_lde -> canopy` & prover timings

Measured on `2026-12-01` on an `Intel Core i9-12900` (24 hardware threads) with an `AMD Radeon RX 6750 XT` (12 GB VRAM, `RADV NAVI22`, Mesa `24.2.8`, Vulkan `1.3.289`, `24 GiB` host memory limit). All 10 embedded SPIR-V compute pipelines report Wave32 (`subgroup_size = 32`), `0` scratch bytes, and `0` spilled VGPRs/SGPRs under `VK_KHR_pipeline_executable_properties`. (AMDVLK defaults to Wave64 on `BatchKeccakF1600` and is therefore rejected by the Wave32 audit gate in `VulkanSpirvBackend::try_new_audited()`; the loader automatically negotiates Mesa RADV.) Staging allocations select `HOST_VISIBLE | HOST_COHERENT | HOST_CACHED` memory (excluding `DEVICE_UNCACHED_BIT_AMD`) to avoid uncached PCIe readback bottlenecks.

### VRAM-resident `coset_lde -> canopy` fusion

`VulkanFp5Session::coset_lde_and_canopy` (single codeword, `L = 1` or `L = 5`) and `VulkanFp5Session::coset_lde_stage0_and_canopy` (zk-Hem v2 Stage-0 base `z_code` + quintic mask `r_code` + `TurboShake400Canopy`) keep the entire codeword in `DEVICE_LOCAL` VRAM between `Fp5CosetLde`/`GoldilocksNtt` and `Poseidon2Gl24Merkle`/`TurboShake400Canopy` inside one `RawVulkanEngine::exec_fp5_fused` command-buffer submission, eliminating 100% of the intermediate PCIe codeword download/re-upload round-trip (`16 MiB` at `L=1, n=2²¹`; `20 MiB` at `L=5, n=2¹⁹`; `8.6 MiB` on `ZkStage0, n=2²⁰`). For `L = 5`, `Fp5CosetLde` scatters limbs into `vram_b`, which is copied to `vram_a` via an on-device VRAM-to-VRAM `vkCmdCopyBuffer` before Canopy hashing. Every fused submission scrubs all used VRAM ranges in-command-buffer, wipes host staging on exit, and supports audited `ExecutionReceipt` attestation covering both primary and secondary kernel pins. Interactive resident sumchecks and WHIR coefficient folds (`fp5_resident.rs`) also pipeline adjacent round folds and reductions to eliminate redundant zero-output fence waits.

| Fused VRAM pipeline (`vulkan_vram_lde_canopy`, RX 6750 XT RADV, 5-trial median) | Codeword PCIe eliminated | Unfused GPU (ms) | Fused VRAM GPU (ms) | Fusion speedup | Host load avg |
| --- | ---: | ---: | ---: | ---: | --- |
| `L = 1, n = 2²¹`, arity 64, `HemTurbo` | 16 MiB (2 → 1 submit) | 31.31 | **29.61** | **1.06×** | 7.57, 3.52, 3.47 (warm run; 1.27× at load 1.34) |
| `L = 1, n = 2²¹`, arity 64, `HemGl24` | 16 MiB (2 → 1 submit) | 54.36 | **43.27** | **1.26×** | 7.57, 3.52, 3.47 (warm run; 1.33× at load 1.34) |
| `L = 5, n = 2¹⁹`, arity 32, `ZkExtension` (Turbo) | 20 MiB (2 → 1 submit) | 30.10 | **23.43** | **1.29×** | 7.57, 3.52, 3.47 (warm run) |
| `ZkStage0, n = 2²⁰`, arity 64 (`z` + `r` + Canopy, Turbo) | 8.6 MiB (3 → 1 submit) | 21.99 | **20.39** | **1.08×** | 7.57, 3.52, 3.47 (warm run; 1.57× at load 1.34) |

### End-to-end prover parity and wall time (`HemQuintic128` & `zk-Hem v2`)

Every GPU proof matched its CPU serialization byte for byte (`cpu.to_bytes() == gpu.to_bytes()`), passed the ordinary verifier, and recorded `0` CPU fallbacks. Proof time includes host arithmetic, transfers, and GPU execution; keygen, signing, device setup, and verification are excluded.

| Prover and workload | Hash profile | Proof (B) | CPU (ms) | CPU + RX 6750 XT (ms) | Speedup | Host load avg |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| HemQuintic128, 1 Jorts signer (fused) | TurboShake400 | 308,531 | 281.54 | **249.95** | **1.13×** | 4.27 (0 competing jobs) |
| HemQuintic128, 1 Jorts signer (fused) | Poseidon2Gl24 | 321,381 | 758.98 | **317.20** | **2.39×** | 4.27 (0 competing jobs) |
| HemQuintic128, 8 Jorts signers (fused) | TurboShake400 | 390,171 | 1,816.98 | **1,805.33** | 1.01× | 4.27 (0 competing jobs) |
| HemQuintic128, 8 Jorts signers (fused) | Poseidon2Gl24 | 416,205 | 2,987.44 | **1,866.41** | **1.60×** | 4.27 (0 competing jobs) |
| zk-Hem v2, 16,384 pairs (fused) | CshakeJohnson400 | 263,674 | 161.82 | 191.71 | 0.84× | 4.27 (0 competing jobs; 2.54× under CPU contention) |
| zk-Hem v2, 16,384 pairs (fused) | TurboShakeJohnson400 | 266,224 | 155.08 | 212.09 | 0.73× | 4.27 (0 competing jobs; 2.21× under CPU contention) |
| zk-Hem v2, 16,384 pairs (fused) | CshakeRateHalf400 | 333,424 | 193.80 | 203.52 | 0.95× | 4.27 (0 competing jobs; 1.78× under CPU contention) |
| zk-Hem v2, 16,384 pairs (fused) | TurboShakeRateHalf400 | 333,924 | 190.05 | 195.24 | 0.97× | 4.27 (0 competing jobs; 1.46× under CPU contention) |
| zk-Hem v2, 16,384 pairs (fused, 3-trial med.) | CshakeJohnson400 | 263,674 | 578.79 | 227.95 | **2.54×** | 30.38–31.93 (shared-host CPU contention; GPU 0% contended) |
| zk-Hem v2, 16,384 pairs (fused, 3-trial med.) | TurboShakeJohnson400 | 266,224 | 381.54 | 172.31 | **2.21×** | 30.38–31.93 (shared-host CPU contention; GPU 0% contended) |
| zk-Hem v2, 16,384 pairs (fused, 3-trial med.) | CshakeRateHalf400 | 333,424 | 321.65 | 180.83 | **1.78×** | 30.38–31.93 (shared-host CPU contention; GPU 0% contended) |
| zk-Hem v2, 16,384 pairs (fused, 3-trial med.) | TurboShakeRateHalf400 | 333,924 | 346.85 | 238.10 | **1.46×** | 30.38–31.93 (shared-host CPU contention; GPU 0% contended) |

Note on `zk-Hem v2` phase breakdown (`QSAG_PROFILE=1`, `16,384` pairs): the fused GPU commitment phases themselves are significantly faster than CPU (Stage-0 lookup `commit`: `25.4–28.3 ms` CPU vs `8.4–9.3 ms` GPU = `~3.0×`; Stage-1+2 extension `encode + merkle`: `~40–45 ms` CPU vs `~6–11 ms` GPU), while at small `16,384`-step traces interactive sumcheck fence latency represents a larger share of total wall time. Under shared-host CPU contention (`load ~30`), offloading LDE/Canopy/sumchecks to the uncontended RX 6750 XT yields `1.5×–2.5×` end-to-end speedups even at `16,384` steps.

### Standalone RDNA2 kernel benchmark (`rdna2_vulkan_bench`)

Measured on `2026-12-01` on `Intel Core i9-12900` + `AMD Radeon RX 6750 XT (RADV NAVI22)` (`0` competing CPU workloads, `0` CPU fallbacks, 100% bit-exact GPU == CPU + keyed receipt verified):

| Kernel and workload | CPU (ms) | RX 6750 XT (ms) | Speedup |
| --- | ---: | ---: | ---: |
| Poseidon2-12, 262,144 permutations | 726.30 | 13.65 | **53.2×** |
| Keccak-f[1600], 262,144 permutations | 32.43 | 13.88 | **2.3×** |
| Goldilocks NTT, 2²⁰ points | 24.01 | 7.04 | **3.4×** |
| Poseidon2-12 Merkle tree, 2²⁰ leaves | 2,940.28 | 39.29 | **74.8×** |
| BDOZ GF(2¹²⁸) dot product, 262,144 pairs | 0.98 | 5.59 | 0.2× |

### Reproducing the Vulkan tests and benchmarks

With the `vulkan` feature, create an audited backend with `VulkanSpirvBackend::try_new_audited()` and call `fp5_session()` on it. Pass the session to `prove_hem_quintic_128_with_vulkan` or `zk_hem::v2::protocol::prove_with_vulkan`. [Vulkan session API](../crates/qsag-accel/src/vulkan/fp5.rs) · [VRAM LDE→Canopy tests](../crates/qsag-accel/tests/vulkan_vram_lde_canopy.rs) · [Planted-fault audit](../crates/qsag-accel/tests/vulkan_planted_fault_audit.rs) · [Kernel benchmark](../crates/qsag-accel/examples/rdna2_vulkan_bench.rs)

```sh
mkdir -p target/vulkan-tmp
export TMPDIR="$PWD/target/vulkan-tmp"
cargo test --locked --release -p qsag-accel --features std --test vulkan_vram_lde_canopy -- --ignored --nocapture --test-threads=1
cargo test --locked --release -p qsag-accel --all-features --test vulkan_planted_fault_audit -- --nocapture
cargo test --locked --release -p qsag-agg --features vulkan --lib vulkan_wire_parity_hqm2 -- --ignored --nocapture --test-threads=1
cargo test --locked --release -p qsag-agg --features vulkan --lib vulkan_wire_parity_zkh2 -- --ignored --nocapture --test-threads=1
cargo run --locked --release -p qsag-accel --features std --example rdna2_vulkan_bench
```
