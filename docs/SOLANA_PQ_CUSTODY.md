# Solana PQ treasury custody

The Agave SBF treasury pays native SOL from a reusable program-derived address (PDA). Each payment requires a JortsPoseidon2 approval under the enrolled quorum key and a Compact1122 signature under the one-use key named in that approval. LiteSVM executed two payments from the same vault using different 2-of-3 signer subsets. [Program source](../crates/qsag-solana-sbf/src/treasury.rs) · [Compiled SBF program](../crates/qsag-solana-sbf/artifacts/qsag_solana_sbf.so) · [Integration tests](../crates/qsag-solana-sbf/tests/svm_pq_treasury.rs)

## Two payments on Agave SBF

The fixture funds the treasury with 100,000,000 spendable lamports above its rent reserve. Measurements include opening the stage, uploading both signatures, advancing both verifiers, settling the payment and refunding the stage. The one-time treasury initialization costs another 51,291 CU and 5,000 lamports. Funding and program loading are separate.

| Authenticated leaf | Payment | Vault left to spend | Transactions | Total CU | Peak CU/tx | Fees paid |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 12,000,000 lamports | 88,000,000 | 198 | 128,309,637 | 1,297,130 | 990,000 lamports |
| 1 | 23,000,000 lamports | 65,000,000 | 197 | 128,133,230 | 1,356,194 | 985,000 lamports |

| Phase | Leaf 0 transactions | Leaf 0 CU/tx | Leaf 1 transactions | Leaf 1 CU/tx |
| --- | ---: | ---: | ---: | ---: |
| Open stage and append six chunks | 7 | 287–4,692 | 7 | 287–4,692 |
| Initialize Jorts cursor | 1 | 1,022,851 | 1 | 1,022,865 |
| Verify Jorts chains and Merkle path | 33 | 727,605–1,297,130 | 33 | 784,860–1,356,194 |
| Initialize Compact1122 cursor | 1 | 373,626 | 1 | 371,770 |
| Verify Compact1122 chains and root | 155 | 187,395–1,154,229 | 154 | 454,188–1,006,522 |
| Burn leaf, pay recipient and close stage | 1 | 28,768 | 1 | 28,913 |

The test requests 1,400,000 CU per transaction, uses a single fee-payer signature, and pays zero priority fee. Each transaction costs 5,000 lamports in LiteSVM metadata. The 360-byte vault retains 2,479,040 lamports in rent reserve. The 6,289-byte stage returns all 32,598,360 lamports on each close. Rent and priority fees depend on the runtime and transaction settings. [Solana transaction fees](https://solana.com/docs/core/fees)

The stripped program is **137,696 bytes**, SHA-256 `5d34ff66fbd8e2bb03ff6499d4ba1e3b12cdbda5333dc615f5618b849961e14f`. It uses Pinocchio's allocation-denying global allocator. The largest compiler-reported SBF stack frame is **1,344 bytes**. The release build emitted zero stack-frame diagnostics. Enabling LLVM stack-size metadata produced a byte-identical stripped ELF.

```sh
cd crates/qsag-solana-sbf
cargo-build-sbf -- --locked --ignore-rust-version
cmp target/deploy/qsag_solana_sbf.so artifacts/qsag_solana_sbf.so
cargo test --locked --test svm_pq_treasury -- --nocapture
```

The recorded build used `cargo-build-sbf 4.0.0`, platform-tools v1.53 and the default v0 architecture. The SBF compiler is Rust 1.89. The Cargo override applies to the shared crates' host Rust 1.99.1 version declaration. The host tests use LiteSVM 0.18.3 with Agave 4.3.2. To run against the published ELF directly, set `QSAG_TREASURY_SO=artifacts/qsag_solana_sbf.so` in the crate directory. To inspect frame sizes, build with `CARGO_TARGET_SBPF_SOLANA_SOLANA_RUSTFLAGS=-Zemit-stack-sizes` and run the platform-tools `llvm-readelf --stack-sizes` on the unstripped `target/sbpf-solana-solana/release/qsag_solana_sbf.so`.

## Instruction and account contract

All integers below use little-endian encoding. Both PDAs use the canonical bump. The creator signs enrollment of a fixed 65-byte committee public key. Fund the resulting vault with a System Program transfer. Each initialized vault can settle up to 64 tree leaves, subject to the number provisioned by the quorum. The signer-side journal remains necessary to protect unreleased and abandoned signing attempts.

| Instruction | Data after one-byte opcode | Accounts in order |
| --- | --- | --- |
| 0 · `InitPqTreasury` | 32-byte chain genesis identifier, canonical Jorts public key | Creator (signer, writable), vault (writable), System Program |
| 1 · `OpenPqStage` | 32-byte recipient address | Writer (signer, writable), vault, stage (writable), System Program |
| 2 · `StagePqPayloadChunk` | Current offset (u16), 1–960 bytes | Writer (signer), stage (writable) |
| 3 · `VerifyAndAuthorizeSpend` | Work budget (u8, 1–32) | Vault, stage (writable), recipient, rent refund address |
| 4 · `ClosePqStage` | Empty | Original writer (signer, writable), stage (writable) |

The vault seeds are `["pq-treasury", creator, genesis]`. Anyone can relay a signed spend using a stage derived from `["pq-stage", vault, writer]`. Its refund address is the writer who opened it. The stage accepts only contiguous appends by that writer. The final byte of the 5,522-byte payload automatically freezes the buffer. With the writer as fee payer and a compute-budget instruction, five 960-byte chunks produce five 1,207-byte signed transactions. The final 722-byte chunk produces a 969-byte transaction. A different account or signature set changes the packet overhead.

The spend digest uses the same tagged SHA-256 transcript as the host example below. It commits to the migration domain (genesis, program ID and vault), vault, committee public key, recipient, amount, authenticated Jorts leaf and Compact1122 public key. The stage stores the 272-byte Jorts cursor and then the 628-byte Compact1122 cursor in the same program-owned space. Each verification call advances the stored phase. Budget 32 allows up to two Jorts chain pairs or 32 Compact1122 work units. Step costs vary with the signature. A relayer can retry a compute-limited step with a smaller budget.

Settlement requires the vault, recipient and refund address to be writable as well. It reloads `BeltLatchFixedState`, binds the verified leaf and digest, preserves the vault rent reserve, pays the bound recipient, and closes the stage in one instruction. The monotonic cursor permanently consumes all indices through the settled leaf. If two relayers finish verification for one leaf, only one can settle. The writer can close an incomplete, rejected or superseded stage for a full rent refund. [Wire layout and opcode constants](../crates/qsag-solana-sbf/src/wire.rs)

## Host migration example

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

The example stages fresh shares in one process and discards the keys after each run. Long-lived signers need persistent shares, serialized vault access and rollback protection. The existing `qsag quorum` vault commands implement a reserve–persist–sign sequence for Hem Jorts custody. The local migration registry and balance ledger illustrate application behavior. The SBF program above takes its initial committee key from the signed enrollment instruction. Verification of the legacy ownership proof takes place in this host example.

### Host example packet layout

A Compact1122 vote plus a 96-byte consensus header occupies 1,218 bytes. Solana applies its 1,232-byte limit to the entire signed transaction. The payer signature vector, message header, payer key with its count, and recent blockhash alone consume 133 bytes. Even a minimal legacy instruction with just the payer and program keys would require 1,292 bytes to inline a bare Compact1122 signature. The example uses a payer, vault, recipient, staging account and program. [Solana transaction structure](https://solana.com/docs/core/transactions/transaction-structure)

| Serialized item | Bytes |
| --- | ---: |
| Signature vector with one Ed25519 signature | 65 |
| Message header, five account keys with count, recent blockhash | 196 |
| Instruction count, program index, three account indices with count, two-byte data length | 8 |
| Complete transaction carrying just the 1,122-byte signature | **1,391** |
| Full authorization in staging (amount, Compact1122 public key, Jorts approval, Compact1122 signature) | **5,522** |

The writer uses a three-byte instruction header (append/final flag and 16-bit offset). Five signed transactions carry 959 payload bytes each and occupy **1,231 bytes each**. The final signed transaction carries 727 payload bytes and occupies **999 bytes**. The receiver bounds the assembled size, checks the offset and accepts the final flag only at exactly 5,522 bytes. The example verifies the assembled authorization before moving funds. In the two-committee run, the Solana SDK via `solders` independently decoded, sanitized, reserialized and verified the fee-payer signature for all 24 staged packets. The migration proof is verified separately at enrollment and is hundreds of kilobytes.

### Host verifier measurements

The `solana_pq_treasury` verifier path runs in **`0` bytes of heap** via `verify_hem_jorts_signature_wire`, `verify_compact1122_wire` (and single-lane `verify_compact1122_wire_sbf`), and `BeltLatchFixedState` (`49..=253` bytes in `QSAGBLT1` wire format). In `FrontierDpTable::build(Compact1122)`, `2,714,880` of the `2,730,000` heap bytes (`99.45%`) stored dense polynomial coefficients `dec_counts[k][u] = [x^u](1 + x + ... + x^{95})^k` and `15,120` bytes stored `sub_counts[t][ell]`. `qsag-fts::streaming` replaces `dec_counts` with exact 17-term Euler inclusion-exclusion in 4-limb `U256` updated by a 32-bit half-limb downward recurrence, moves the `t < 8` `Compact1122` subtree counts (`< 2^48`) into `2,240` bytes of `.rodata`, and pre-absorbs the 136-byte rate-aligned `TAG_CHAIN` and `TAG_MERGE` prefixes to cut `Compact1122` `Keccak-f[1600]` calls from `14,070` to **`4,722`** (`2.98x`). `crates/qsag-fts/tests/zero_heap_streaming.rs` enforces `(0 allocations, 0 B peak heap)` under a counting `#[global_allocator]`.

In an x86-64 AMD EPYC Milan `--release` run with zero verifier heap allocation, the four transfers took **`1,543–5,506 µs`** each in `verify_compact1122_wire` (`3,041–10,792 µs` in scalar `verify_compact1122_wire_sbf`, versus `12,927–20,546 µs` previously with the `2,730,000`-byte prebuilt table) and **`940–3,073 µs`** each in `verify_hem_jorts_signature_wire`.

Both verifiers build with `cargo check --workspace --no-default-features`. Size-optimized x86-64 Linux `#![no_std]` probes (`opt-level = "z"`, LTO, `--gc-sections`, linked against an undefined-symbol `GlobalAlloc` trap proving zero reachable heap allocations) measured:

| Freestanding `#![no_std]` target (`0 B` heap, `0 B` `.bss`) | `.text` (B) | `.rodata` (B) |
| --- | ---: | ---: |
| `verify_compact1122_wire_sbf` standalone | **9,782** | **2,864** |
| `verify_hem_jorts_signature_wire` + `verify_compact1122_wire_sbf` + `BeltLatchFixedState` | **29,846** | **4,024** |

### Isolated SBF cursor measurements

An earlier LiteSVM benchmark measured one width-12 Goldilocks Poseidon2 permutation at 57,501 CU. Its Jorts cursor with BeltLatch used 958,859 CU to initialize and 784,986–1,311,490 CU per step across 33 steps (34,699,831 CU total). Its Compact1122 cursor used 385,024 CU to initialize and 494,233–1,138,436 CU per step across 154 steps (93,555,411 CU total). The end-to-end table above includes the treasury instructions and both signed payments.

## Public Vulkan kernels

Public signature aggregation can use `VulkanSpirvBackend::try_new_portability()?.public_fp5_session()`. The fused LDE and Canopy shaders synchronize workgroups and accept the device's native subgroup width. The private-witness prover and keyed receipts take an audited session. Its pipelines must explicitly require Wave32 and report Wave32, zero scratch and zero register spills.

```sh
cargo run -p qsag-accel --features std --example rdna2_vulkan_bench -- --list-gpus
QSAG_VK_DEVICE=0 cargo test -p qsag-accel --features std --test vulkan_vram_lde_canopy public_vram_lde_canopy_matches_cpu -- --ignored --nocapture
QSAG_VK_DEVICE=0 cargo test -p qsag-agg --features vulkan --lib vulkan_wire_parity_hqm2 -- --ignored --nocapture
```

Choose an index from the loader listing. On macOS, set `QSAG_ALLOW_USER_VULKAN_LOADER=1` to enable the SDK or Homebrew loader. An absolute `VULKAN_SDK` may point to the SDK directory containing `lib/libvulkan.1.dylib`. A CPU ICD such as llvmpipe requires both an explicit device index and `QSAG_VK_ALLOW_SOFTWARE=1`.

On Apple M2 Max via MoltenVK, subgroup 32, every base and quintic codeword limb and every HemGl24 heap node matched the CPU reference in a single submission. Complete HemQuintic128 proofs for one and eight signers also matched the CPU bytes for TurboShake400 and Poseidon2Gl24. Forced Linux llvmpipe, subgroup 8, passed the fused codeword and heap comparison. Physical Wave64, NVIDIA and Intel hardware still need runs of the two parity commands above.
