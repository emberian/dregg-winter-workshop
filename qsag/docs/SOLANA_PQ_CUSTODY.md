# Solana PQ treasury custody

The Agave SBF treasury pays native SOL from a reusable program-derived address (PDA) backed by `1,024` one-time `WOTS+C` Merkle leaves (`h = 10`) over Solana's native `sol_keccak256` syscall (`0x01` pad, single contiguous stack slice `k = 1`, priced at `85 + max(10, floor(L / 2))` CU). Every instruction executes inside Solana's default **200,000 CU** transaction limit with zero `ComputeBudget` overrides, zero heap allocations (`pinocchio::no_allocator!()`), and zero verification cursors. [Program source](../crates/qsag-solana-sbf/src/treasury.rs) · [Compiled SBF program](../crates/qsag-solana-sbf/artifacts/qsag_solana_sbf.so) · [Integration tests](../crates/qsag-solana-sbf/tests/svm_pq_treasury.rs) · [Core threshold signers](../crates/qsag-core/src/jorts_keccak.rs) · [Lean 4 security bounds](../lean/Qsag/Protocol/Signing/JortsKeccakProfiles.lean)

## Two shipped security tiers (plus Cat-1 1-TX)

- **`Everyday80-1TX` (first-class default shipping profile):** `JortsKeccak256(n=20, w=32, v=32, T=640, h=10)` delivers `>= 159`-bit classical / `>= 80`-bit quantum Grover preimage security with an **`868`-byte** signature. A complete signed payment transaction occupies **`1,113 B <= 1,232 B`** and executes verification, monotonic `BeltLatch` leaf burn, and SOL settlement in **1 single atomic transaction (`85,054–85,195 CU`, `5,000` lamports fee, `0` staging PDAs, `0` staging rent)**.
- **`Standard128` (high-security Cat-5 dual-auth profile):** `JortsKeccak256(n=32, w=16, v=64, T=560, h=10)` (`2,408 B`) paired with an independent one-use `WOTS+C-Guard(n=32, w=16, v=64, T=560, h=0)` (`2,084 B`) delivers `> 254.9`-bit classical / `>= 128`-bit quantum Cat-5 dual authorization. The `4,564`-byte payload stages across 5 chunk transactions into a simple `WRITING -> FROZEN` buffer (zero cursor), then verifies both signatures, burns the leaf, transfers SOL, and refunds staging rent in **1 single atomic settlement transaction (`164,016–164,158 CU < 200k` default budget; `167,789–167,931 CU` and `35,000` lamports across all 7 transactions)**.
- **`Cat1-1TX` (ultra-compact Cat-1 profile):** `JortsKeccak256(n=16, w=16, v=32, T=240, h=10)` (`696 B` signature, `941 B` signed transaction) settles atomically in **1 transaction (`66,568–66,708 CU`, `5,000` lamports, `0` staging rent)** at `127`-bit classical / `64`-bit quantum security.

## Live Solana Devnet Deployment (`BPFLoaderUpgradeab1e`, SBPFv3)

Because Solana Devnet (`4.5.0-rc.1`) enforces SBPFv3 (`SIMD-0178 / 0189 / 0377`) for new deployments, the zero-heap treasury was compiled with `cargo-build-sbf --arch v3 -- --locked --ignore-rust-version` (`51,944 B`, SHA-256 `4a264d231467c65552169dd08cbd61700f655bf53cccfb8951a57209b43ffbc7`, `0 B` heap) and deployed as a standard upgradeable program (`0.134201275 SOL` reclaimable rent):

| Artifact / Step | Live Devnet Address / Finalized Signature | Slot | Measured CU | Size / Notes |
| --- | --- | ---: | ---: | --- |
| **Program (`qsag-solana-sbf`)** | [`9heTwnYuQgmCTGm8oaEavYUBZRMtVqRvYPefrerJkThn`](https://explorer.solana.com/address/9heTwnYuQgmCTGm8oaEavYUBZRMtVqRvYPefrerJkThn?cluster=devnet) | `528954032` | — | `51,944 B` SBPFv3 · upgradeable (`zXUVSB9r...2QTdqffY57d`) |
| **Live Demo Vault (`PQVAULT2`)** | [`Aedd8NTk19mZTtcdC1rH558fa8ym5h9VoP72rgi8MYj7`](https://explorer.solana.com/address/Aedd8NTk19mZTtcdC1rH558fa8ym5h9VoP72rgi8MYj7?cluster=devnet) | `528954263` | — | `360 B` PDA · `Ev80-1TX` · `next_leaf = 1` (`1,023` left) |
| **1. `INIT_PQ_TREASURY` (`op 0`)** | [`386yZiYwcb2UjPu1hmfr2UD5Gu7ditV8M2ocgXgrT241VqVYMxFxKAoAyfeMMy9duR3kVHyU1wzJ9wqgTfimSnT5`](https://explorer.solana.com/tx/386yZiYwcb2UjPu1hmfr2UD5Gu7ditV8M2ocgXgrT241VqVYMxFxKAoAyfeMMy9duR3kVHyU1wzJ9wqgTfimSnT5?cluster=devnet) | `528954263` | **`17,051`** | `310 B` tx · `5,000` lamports · 2-of-3 RSS Mode 3B root |
| **2. Deposit `0.01 SOL`** | [`4qLcGARi6kAxPShPEi3rbaCPiA5BiQk9aDiSj85g7PvMN6NRBboYFSaq2Fe21f8UzwsrHHTRJFdtJBL1a2wvXd7S`](https://explorer.solana.com/tx/4qLcGARi6kAxPShPEi3rbaCPiA5BiQk9aDiSj85g7PvMN6NRBboYFSaq2Fe21f8UzwsrHHTRJFdtJBL1a2wvXd7S?cluster=devnet) | `528954283` | `150` | `215 B` tx · `10,000,000` lamports deposited into vault |
| **3. `SPEND_ATOMIC_1TX` (`op 1`)** | [`4FcmaTZqRKBZEYTKV5msBrb4xXZWLTPUTMCdjZmyxrhq1uVz6RM6Pjw2ccjWd8mVU7iy6sePGAewsnvxQyk5EcLj`](https://explorer.solana.com/tx/4FcmaTZqRKBZEYTKV5msBrb4xXZWLTPUTMCdjZmyxrhq1uVz6RM6Pjw2ccjWd8mVU7iy6sePGAewsnvxQyk5EcLj?cluster=devnet) | `528954372` | **`84,957`** | **`1,081 B` tx** (`868 B` sig, `1,113 B` w/ distinct relayer) · `5,000` lamports · `0` staging PDAs · `0.01 SOL` returned |

Reproduce against Devnet (never Mainnet-Beta):

```sh
DEPLOYER_KEYPAIR=/path/to/devnet-keypair.json \
QSAG_PROGRAM_ID=9heTwnYuQgmCTGm8oaEavYUBZRMtVqRvYPefrerJkThn \
cargo run --manifest-path crates/qsag-solana-sbf/Cargo.toml --locked --release --example devnet_ev80_1tx
```

## Measured LiteSVM (Agave 4.3.2) SBF performance

Each fixture initializes a 360-byte vault PDA (`17,069–17,072 CU`, `5,000` lamports, `2,479,040` lamports rent reserve), funds it with `100,000,000` spendable lamports above rent, and executes two consecutive reusable spends (`12,000,000` and `23,000,000` lamports, leaving `65,000,000` spendable lamports) using real threshold committees (2-of-3 `Rss256Engine` Cut-the-Hash Mode 3B rolling window and 3-of-4 rotating Shamir subsets `[0,1,2]` / `[1,2,3]`).

| Profile & committee | Leaf 0 / Leaf 1 txs | Leaf 0 / Leaf 1 total CU | Peak CU/tx | Fees / spend | Signed tx size | Temp staging rent | Vault leaves | Speedup vs prior `128.31M CU` / `198`-tx baseline |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| **`Everyday80-1TX` (Default, 2-of-3 RSS Mode 3B)** | **1 / 1** | **85,054 / 85,195** | **85,195** | **5,000** | **1,113 B** | **0** | **1,024** | **`1,509×` CU, `198×` txs, `16×` leaves** |
| **`Everyday80-1TX` (Default, 3-of-4 rotating)** | **1 / 1** | **85,056 / 85,193** | **85,193** | **5,000** | **1,113 B** | **0** | **1,024** | **`1,509×` CU, `198×` txs, `16×` leaves** |
| **`Standard128` Dual-Auth Cat-5 (3-of-4 rotating)** | **7 / 7** | **167,789 / 167,931** | **164,158** | **35,000** | **270–1,167 B** | 24,378,920 *(refunded)* | **1,024** | **`765×` CU, `28.3×` txs, `16×` leaves** |
| **`Cat1-1TX` (2-of-3 rotating)** | **1 / 1** | **66,568 / 66,708** | **66,708** | **5,000** | **941 B** | **0** | **1,024** | **`1,927×` CU, `198×` txs, `16×` leaves** |
| *Previous baseline (`HemJortsPoseidon2` + `Compact1122`)* | *198 / 197* | *128,309,637 / 128,133,230* | *1,356,194* | *990,000* | *969–1,207 B* | *32,598,360 (refunded)* | *64* | *1.0×* |

### `Standard128` per-phase breakdown

| Phase | Leaf 0 txs | Leaf 0 CU | Leaf 1 txs | Leaf 1 CU | Packet bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| `OpenPqStage` + 5 `StagePqPayloadChunk` (`4×960 B + 724 B`) | 6 | 3,773 (`144–3,052`/tx) | 6 | 3,773 (`144–3,052`/tx) | 302–1,167 B |
| `VerifyAndSettleStd128` (Jorts + Guard + BeltLatch + SOL pay + close) | 1 | 164,016 | 1 | 164,158 | 270 B |
| **Total per spend** | **7** | **167,789** | **7** | **167,931** | **270–1,167 B** |

Every transaction runs with Solana's default 200,000 CU limit, one fee-payer signature, zero priority fee, and 5,000 lamports base fee in LiteSVM metadata. For `Standard128`, the 4,671-byte stage PDA returns all 24,378,920 lamports on settle or cancel.

### ELF binary & stack-frame audit

The stripped program is **55,080 bytes** (down from 137,696 bytes — `2.50×` smaller), SHA-256 `b74b8c815b25b42e55876f5978ea0835045e6798d95577a92d293898bd793e2a`. It links `pinocchio::no_allocator!()` (`0 B` heap). The largest compiler-reported SBF stack frame is **2,624 bytes** (`< 4,096 B` SBF stack limit), verified via `llvm-readelf --stack-sizes` with `CARGO_TARGET_SBPF_SOLANA_SOLANA_RUSTFLAGS=-Zemit-stack-sizes` producing a byte-identical stripped ELF and zero stack-frame diagnostics.

```sh
cd crates/qsag-solana-sbf
cargo-build-sbf -- --locked --ignore-rust-version
cmp target/deploy/qsag_solana_sbf.so artifacts/qsag_solana_sbf.so
QSAG_TREASURY_SO=artifacts/qsag_solana_sbf.so cargo test --locked --release --test svm_pq_treasury -- --nocapture
```

The recorded build used `cargo-build-sbf 4.0.0`, platform-tools `v1.53`, Rust `1.89.0-sbpf-solana-v1.53` (`v0` architecture), and host LiteSVM `0.18.3` with Agave `4.3.2`.

## Instruction and account contract

All integers use little-endian encoding and all PDAs use the canonical bump. Every `Th_n(A, P, M) = Trunc_n(Keccak256(A || P || M))` hash begins with the 16-byte address `A = [profile_id, role, 0, 0, key_pair_le4, idx1_le4, idx2_le4]`, making all profiles (`1 = Ev80-1TX`, `2 = Std128-Jorts`, `3 = Std128-Guard`, `4 = Cat1-1TX`) and all roles (`WotsPrf`, `WotsChainF`, `WotsLeafPk`, `MerkleTree`, `DigestGrind`, `MsgBind`, `UnassignedLeaf`) prefix-disjoint.

| Instruction | Data after one-byte opcode | Accounts in order |
| --- | --- | --- |
| 0 · `InitPqTreasury` | `genesis[32]`, `profile[1]`, `pk_seed[n] \|\| pk_root[n]` | Creator (signer, writable), vault (writable), System Program |
| 1 · `SpendAtomic1Tx` | `amount[8]`, `jorts_sig[868 B Ev80 / 696 B Cat1]` | Vault (writable), recipient (writable) |
| 2 · `OpenPqStage` | `recipient[32]` *(Std128 vaults only)* | Writer (signer, writable), vault, stage (writable), System Program |
| 3 · `StagePqPayloadChunk` | `offset[2]`, `chunk[1..=960]` | Writer (signer), stage (writable) |
| 4 · `VerifyAndSettleStd128` | Empty | Vault (writable), stage (writable), recipient (writable), refund (writable) |
| 5 · `ClosePqStage` | Empty | Original writer (signer, writable), stage (writable) |

- **Vault PDA (`360 B`):** seeds `["pq-treasury", creator, genesis]`; stores `PQVAULT2`, profile ID, `Keccak256` migration domain, committee key (`pk_seed`, `pk_root`), and Aeneas-verified `BeltLatchFixedState` (`QSAGBLT1`, `capacity_log2 = 10` -> `1,024` leaves).
- **Atomic 1-TX spends (`Everyday80-1TX`, `Cat1-1TX`):** anyone can relay a committee-signed `SpendAtomic1Tx`. The program checks leaf monotonicity and vault rent reserve before verifying the signature via native `sol_keccak256`, binds the leaf in `BeltLatchFixedState`, and credits `recipient` atomically.
- **Staged dual-auth spends (`Standard128`):** `StagePqPayloadChunk` accepts only contiguous appends by `writer` and flips `WRITING -> FROZEN` at byte `4,564`. `VerifyAndSettleStd128` rejects unfrozen stages (`ERR_NOT_FROZEN`), rejects post-freeze mutations (`ERR_FROZEN`), verifies both `JortsKeccak256-Std128` (`ERR_JORTS`) and `WOTS+C-Guard-Std128` (`ERR_GUARD`) in separate non-overlapping stack frames, binds the leaf (`ERR_LEAF`), pays `recipient`, and closes `stage` refunding full staging rent to `writer`. [Wire layout and opcode constants](../crates/qsag-solana-sbf/src/wire.rs)

## Formal Lean 4 soundness (`lean/Qsag/Protocol/Signing/JortsKeccakProfiles.lean`)

`Qsag.Protocol.Signing.JortsKeccakProfiles` (`227` kernel constants audited, `0 sorry`, `0 Classical.choice`, axioms `{propext, Quot.sound}`) certifies:
1. `encodeKeccakAdrs_injective`: exact 16-byte little-endian `KeccakAdrs` prefix injectivity across all profiles, roles, leaves, chains, and steps.
2. `targetSum_strict_incomparable`: constructive strict incomparability of equal-sum `WOTS+C` codewords (`x ≠ y` implies `∃ j, y[j] < x[j]` and `∃ i, x[i] < y[i]`).
3. `ev80_1tx_digit_counts` & `std128_digit_counts`: asymmetric target-sum bias retains at least `21` positive and `12` non-max chains for `Ev80-1TX`, and at least `38` positive and `27` non-max chains for `Std128`.
4. `nearbyMoveCount_le`, `singleInvertedChain_reachable_le`, and `deployed_profiles_expected_trials`: 1-step nearby-codeword count `<= v(v - 1)` (`<= v - 1` per fixed inverted chain) and exact inclusion-exclusion expected-grinding trial brackets (`Ev80-1TX ∈ (6003, 6004)`, `Std128 ∈ (969, 970)`, `Cat1-1TX ∈ (65, 66)`).
5. `ev80_1tx_classical_159bit_and_qrom_80bit_bounds` & `std128_classical_254_9bit_and_qrom_128bit_bounds`: concrete classical (`>= 159` bits for `Ev80-1TX`, `> 255 > 254.9` bits for `Std128` via exact 10th-power integer inequality) and quantum Grover / QROM (`>= 80` bits for `Ev80-1TX`, `>= 128` bits for `Std128`, plus `std128_guard_same_wots_bounds` dual-auth parity) security lower bounds.

## Host migration example

The host example migrates fresh Ed25519 wallets via `QSHEMOW2`/`QSAGZKH2` ownership proofs (`~321–324 KB`) to 2-of-3 and 3-of-4 threshold committees across both **`Everyday80-1TX`** (1 atomic `1,113 B` OpenSSL-signed Solana transaction per spend; `146–285 µs` 0-heap host verify) and **`Standard128`** dual-auth (5 OpenSSL-signed chunks `[1167, 1167, 1167, 1167, 931] B`; `189–368 µs` Jorts + `182–187 µs` Guard 0-heap host verify), paying `12` and `23` lamports from a `100`-lamport vault while exercising tamper and replay rejections.

```sh
cargo run --release -p qsag-cli --no-default-features --example solana_pq_treasury
cargo test --release -p qsag-cli --no-default-features --example solana_pq_treasury
```

Run on a host with OpenSSL 3 or later on `PATH`.

## Public Vulkan kernels

Public signature aggregation can use `VulkanSpirvBackend::try_new_portability()?.public_fp5_session()`. The fused LDE and Canopy shaders synchronize workgroups and accept the device's native subgroup width. The private-witness prover and keyed receipts take an audited session. Its pipelines must explicitly require Wave32 and report Wave32, zero scratch and zero register spills.

```sh
cargo run -p qsag-accel --features std --example rdna2_vulkan_bench -- --list-gpus
QSAG_VK_DEVICE=0 cargo test -p qsag-accel --features std --test vulkan_vram_lde_canopy public_vram_lde_canopy_matches_cpu -- --ignored --nocapture
QSAG_VK_DEVICE=0 cargo test -p qsag-agg --features vulkan --lib vulkan_wire_parity_hqm2 -- --ignored --nocapture
```

Choose an index from the loader listing. On macOS, set `QSAG_ALLOW_USER_VULKAN_LOADER=1` to enable the SDK or Homebrew loader. An absolute `VULKAN_SDK` may point to the SDK directory containing `lib/libvulkan.1.dylib`. A CPU ICD such as llvmpipe requires both an explicit device index and `QSAG_VK_ALLOW_SOFTWARE=1`.

On Apple M2 Max via MoltenVK, subgroup 32, every base and quintic codeword limb and every HemGl24 heap node matched the CPU reference in a single submission. Complete HemQuintic128 proofs for one and eight signers also matched the CPU bytes for TurboShake400 and Poseidon2Gl24. Forced Linux llvmpipe, subgroup 8, passed the fused codeword and heap comparison. Physical Wave64, NVIDIA and Intel hardware still need runs of the two parity commands above.
