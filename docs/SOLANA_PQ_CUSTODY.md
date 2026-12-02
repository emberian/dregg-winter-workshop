# Solana PQ treasury custody

The example migrates a fresh Ed25519 wallet to a PQ committee, then pays two recipients from the same vault. It runs once with a 2-of-3 committee and once with a 3-of-4 committee. Each starts with 100 lamports, pays 12 and 23, and finishes with 65. The vault address and committee public key stay fixed across both spends.

```sh
cargo run --release -p qsag-cli --no-default-features --example solana_pq_treasury
cargo test --release -p qsag-cli --no-default-features --example solana_pq_treasury
```

Run on a host with OpenSSL 3 or later on `PATH`. OpenSSL generates a real Ed25519 legacy wallet and signs the Solana fee-payer messages. The Rust process runs the prover, custodians, verifiers and a local balance ledger. It uses fixture account addresses and blockhashes. A run creates and removes its own private directory.

## Ownership and spend authorization

1. The legacy owner proves knowledge of the RFC 8032 seed for the 32-byte wallet public key. The migration domain commits to the genesis hash, program ID and vault. The destination commits to the threshold, committee size and canonical Jorts public key. The example decodes the `QSHEMOW2` ownership envelope and verifies its inner `QSAGZKH2` proof before enrolling and finalizing the binding in the nullifier registry. A wrong seed fails at the prover and substituting the destination invalidates the proof.
2. For each transfer, a fresh Compact1122 key and a different subset of Shamir custodians sign the same digest. It binds the migration domain, vault, committee key, recipient, amount, leaf index and Compact1122 public key. The committee produces the **4,328-byte JortsPoseidon2 threshold signature**. The **1,122-byte Compact1122 signature** supplies a second, one-use authorization. Both must verify. Consequently an individual Compact1122 signer cannot authorize a payment alone.
3. The coordinator binds the digest and leaf in a file-backed `BeltLatch` before signing. `HemDynamicShamirQuorum` also certifies and burns that leaf across the shares. Each transfer uses exactly the threshold number of signing shares. The separate latch acknowledgment quorum uses all three or all four custodians in these examples. The Compact1122 signer has its own file-backed one-use journal.
4. After both checks succeed, the ledger debits the vault, credits the bound recipient and advances its minimum acceptable leaf. Replaying the same authorization fails without debiting again. A higher authenticated index can skip a leaf burned by the signers. Each fixture provisions two leaves. A real deployment must plan for the finite key capacity.

The example stages fresh shares in one process and discards the keys after each run. Long-lived signers need persistent shares, serialized vault access and rollback protection. The existing `qsag quorum` vault commands implement a reserve–persist–sign sequence for Hem Jorts custody. The local migration registry and balance ledger illustrate application behavior. Executing transfers on a cluster also requires a deployed program, initialized accounts, runtime verification and an on-chain replay record.

## What fits in a transaction

A Compact1122 vote plus a 96-byte consensus header occupies 1,218 bytes. Solana applies its 1,232-byte limit to the entire signed transaction. The payer signature vector, message header, payer key with its count, and recent blockhash alone consume 133 bytes. Even a minimal legacy instruction with just the payer and program keys would require 1,292 bytes to inline a bare Compact1122 signature. The example uses a payer, vault, recipient, staging account and program. [Solana transaction structure](https://solana.com/docs/core/transactions/transaction-structure)

| Serialized item | Bytes |
| --- | ---: |
| Signature vector with one Ed25519 signature | 65 |
| Message header, five account keys with count, recent blockhash | 196 |
| Instruction count, program index, three account indices with count, two-byte data length | 8 |
| Complete transaction carrying just the 1,122-byte signature | **1,391** |
| Full authorization in staging (amount, Compact1122 public key, Jorts approval, Compact1122 signature) | **5,522** |

The writer uses a three-byte instruction header (append/final flag and 16-bit offset). Five signed transactions carry 959 payload bytes each and occupy **1,231 bytes each**. The final signed transaction carries 727 payload bytes and occupies **999 bytes**. The receiver bounds the assembled size, checks the offset and accepts the final flag only at exactly 5,522 bytes. The example verifies the assembled authorization before moving funds. In the two-committee run, the Solana SDK via `solders` independently decoded, sanitized, reserialized and verified the fee-payer signature for all 24 staged packets. The migration proof is verified separately at enrollment and is hundreds of kilobytes.

## Verification cost

The `solana_pq_treasury` verifier path runs in **`0` bytes of heap** via `verify_hem_jorts_signature_wire`, `verify_compact1122_wire` (and single-lane `verify_compact1122_wire_sbf`), and `BeltLatchFixedState` (`49..=253` bytes in `QSAGBLT1` wire format). In `FrontierDpTable::build(Compact1122)`, `2,714,880` of the `2,730,000` heap bytes (`99.45%`) stored dense polynomial coefficients `dec_counts[k][u] = [x^u](1 + x + ... + x^{95})^k` and `15,120` bytes stored `sub_counts[t][ell]`. `qsag-fts::streaming` replaces `dec_counts` with exact 17-term Euler inclusion-exclusion in 4-limb `U256` updated by a 32-bit half-limb downward recurrence, moves the `t < 8` `Compact1122` subtree counts (`< 2^48`) into `2,240` bytes of `.rodata`, and pre-absorbs the 136-byte rate-aligned `TAG_CHAIN` and `TAG_MERGE` prefixes to cut `Compact1122` `Keccak-f[1600]` calls from `14,070` to **`4,722`** (`2.98x`). `crates/qsag-fts/tests/zero_heap_streaming.rs` enforces `(0 allocations, 0 B peak heap)` under a counting `#[global_allocator]`.

In an x86-64 AMD EPYC Milan `--release` run with zero verifier heap allocation, the four transfers took **`1,543–5,506 µs`** each in `verify_compact1122_wire` (`3,041–10,792 µs` in scalar `verify_compact1122_wire_sbf`, versus `12,927–20,546 µs` previously with the `2,730,000`-byte prebuilt table) and **`940–3,073 µs`** each in `verify_hem_jorts_signature_wire`.

Both verifiers build with `cargo check --workspace --no-default-features`. Size-optimized x86-64 Linux `#![no_std]` probes (`opt-level = "z"`, LTO, `--gc-sections`, linked against an undefined-symbol `GlobalAlloc` trap proving zero reachable heap allocations) measured:

| Freestanding `#![no_std]` target (`0 B` heap, `0 B` `.bss`) | `.text` (B) | `.rodata` (B) |
| --- | ---: | ---: |
| `verify_compact1122_wire_sbf` standalone | **9,782** | **2,864** |
| `verify_hem_jorts_signature_wire` + `verify_compact1122_wire_sbf` + `BeltLatchFixedState` | **29,846** | **4,024** |

Eliminating the `2,730,000`-byte table removes Solana's `262,144`-byte SBF heap obstacle (`0 B` heap, `< 1.8 KiB` stack per frame inside the `4,096`-byte SBF frame limit). On unmodified Agave SBF (`sbf-solana-solana` with `pinocchio::no_allocator!()` executed in `LiteSVM`), pure BPF lacks hardware 64×64→128 multiplication, a Poseidon2 syscall, and customizable-padding `Keccak-f[1600]` (`sol_keccak256` hardcodes `0x01` SHA-3 padding rather than `0x04` `cSHAKE256`). One width-12 `poseidon2_perm12` costs **`57,501 CU`**, so neither signature fits inside a single `1,400,000 CU` transaction without runtime syscalls. Instead, resumable cursors (`HemJortsVerifyCursor`, `272` bytes; `Compact1122VerifyCursor`, `628` bytes) partition verification across bounded transactions inside a program-owned staging account (such as a PDA; cursors carry an unkeyed SHA-256 `session_bind` over `(pk, msg, sig)` checked on every step and must never be deserialized from untrusted instruction bytes):

| On-chain SBF stage (`LiteSVM`, `0 B` heap) | State (B) | `init` (CU) | Steps | Per-step CU (`min–max`) | Total CU |
| --- | ---: | ---: | ---: | ---: | ---: |
| `HemJortsVerifyCursor` + `BeltLatchFixedState` (`2` chain pairs/step) | 272 + 253 | 958,859 | 33 | 784,986–1,311,490 | **34,699,831** |
| `Compact1122VerifyCursor` (budget `32` units/step) | 628 | 385,024 | 154 | 494,233–1,138,436 | **93,555,411** |

Every `init` and `step` instruction executes under Solana's `1,400,000 CU` per-transaction limit, and `BeltLatchFixedState` deterministically rejects replayed leaves on-chain (`BeltLatchError::EpochConsumed`). Collapsing verification into a single transaction requires runtime syscalls for width-12 Goldilocks Poseidon2 and `Keccak-f[1600]` / `cSHAKE256`. [Solana compute budget](https://solana.com/docs/core/fees/compute-budget)

## Public Vulkan kernels

Public signature aggregation can use `VulkanSpirvBackend::try_new_portability()?.public_fp5_session()`. The fused LDE and Canopy shaders synchronize workgroups and accept the device's native subgroup width. The private-witness prover and keyed receipts take an audited session. Its pipelines must explicitly require Wave32 and report Wave32, zero scratch and zero register spills.

```sh
cargo run -p qsag-accel --features std --example rdna2_vulkan_bench -- --list-gpus
QSAG_VK_DEVICE=0 cargo test -p qsag-accel --features std --test vulkan_vram_lde_canopy public_vram_lde_canopy_matches_cpu -- --ignored --nocapture
QSAG_VK_DEVICE=0 cargo test -p qsag-agg --features vulkan --lib vulkan_wire_parity_hqm2 -- --ignored --nocapture
```

Choose an index from the loader listing. On macOS, set `QSAG_ALLOW_USER_VULKAN_LOADER=1` to enable the SDK or Homebrew loader. An absolute `VULKAN_SDK` may point to the SDK directory containing `lib/libvulkan.1.dylib`. A CPU ICD such as llvmpipe requires both an explicit device index and `QSAG_VK_ALLOW_SOFTWARE=1`.

On Apple M2 Max via MoltenVK, subgroup 32, every base and quintic codeword limb and every HemGl24 heap node matched the CPU reference in a single submission. Complete HemQuintic128 proofs for one and eight signers also matched the CPU bytes for TurboShake400 and Poseidon2Gl24. Forced Linux llvmpipe, subgroup 8, passed the fused codeword and heap comparison. Physical Wave64, NVIDIA and Intel hardware still need runs of the two parity commands above.
