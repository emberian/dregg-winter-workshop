# dreggference

**Permissionless, zero-operator on-chain confidential AI bulletin board, `$DREGG` (`XkeTX`) Token-2022 custodian bond vault, and stateful post-quantum vFHE (`Ring71 + OuterLab`) verifier on Solana.**

- **Chain-agnostic core:** Heavy encrypted inference (`hfhss` / `llama-dark-pouw`) and proving (`dsig-v2`) remain pure, off-chain P2P cryptography.
- **Fast / Everyday Mode (`[Measured: SBF VM]` `32,485 CU` across 3 txs, `~$0.0023` at `$150/SOL`):** Encrypted prompt (`<= 600 B` inline or `32 B` CID) -> encrypted completion + `32 B` `Settled`/`MAC2` root -> optimistic challenge window backed by time-locked Token-2022 `$DREGG` (`XkeTXo1125vz5H9svJpGiw4JvLbN8VmMu9cmMvspump`) slashing.
  - Standard split (USDC/SOL): `70%` GPU worker / `15%` 3-custodian committee / `15%` Builder Treasury (after optional Private-LoRA creator royalty).
  - `$DREGG` (`XkeTX`) payment: **`0%` Builder Treasury surcharge** (`85%` GPU / `15%` custodians) with optional custodian auto-compound directly into their locked `$DREGG` bond vault.
- **Full Eager On-Chain PQ vFHE Mode (`[Measured: SBF VM]` `max_step = 915,031 CU <= 1.0M CU/tx`, 34 verify steps + 10 upload chunks + 1 close, `~$0.036` base fee at `$150/SOL`):** Uploads a real `dsig-v2` `Ring71 + OuterLab` proof (`delta_0 <= 1.0045`, 144-slot CRT over `Z_{p61}[X]/Phi_71(X)`, `TurboSHAKE256` + canonical Golomb-Rice witness) into a `ProofBuffer` PDA and steps `OuterLabVerifyState` to `Verified` directly inside Solana SBF—zero BN254, zero trusted setup, zero optimistic assumption, 100% temporary rent reclaimed on close.
- **Objective Slashing Court (`[Measured: SBF VM]`):**
  - `submit_erasure_receipt`: Strict on-chain verification of real `688 B` `hfhss` `ErasureReceipt` (`592 B` core + `96 B` per-custodian transcript tags per `hfhss @ 55e916c`) in **`110,658 CU`** (`1 tx`), with `50%` challenger / `50%` Treasury `$DREGG` slashing on timeout (`7,837 CU`).
  - `dispute_winning_tile`: On-chain verification of `WinningTileProof` + `WeightOpening` (`1,080,651 CU` at `r = 16`) and single-tx objective fraud slashing of Merkle-committed inadmissible `PTQ1_0` `128x128` blocks (e.g., Walsh-Hadamard `H_128` Kronecker unfolding rank `1 < 12` in **`1,137,270 CU`**).

## Workspace Layout

| Crate | Target | Purpose |
| --- | --- | --- |
| `crates/dreggference-wire` | `#![no_std]` + `alloc` (zero Solana deps) | Exact `Fp61`, `B61Ext5`, 144-slot CRT `Ring71`, unrolled `TurboSHAKE256` + `Transcript` + `XofRng`, canonical Golomb-Rice `unpack_l2_witness` / `unpack_wide`, stateful `OuterLabVerifyState`, `ErasureReceipt`, `WinningTileProof` / `block_admissible`, and shared protocol wire codecs. |
| `crates/dreggference-program` | Solana SBF (`pinocchio 0.12.0`, zero Anchor bloat) | Real `434 KiB` Solana `.so` implementing `ProtocolConfig`, `ModelRegistry`, `OperatorBondVault` (Token-2022 `$DREGG` + Sybil-capped `min(bond, cap) * isqrt(epochs_clean + 1)` + cooldown), `PromptJob`, `ProofBuffer` / `VerifyState`, and objective slashing court. |
| `crates/dreggference-sdk` | Host Rust + `litesvm 0.18.3` | Typed PDA helpers, instruction builders, chunked proof uploader, and full Agave SBF VM integration + adversarial + CU benchmark test suite. |

See [docs/CU_BENCHMARKS.md](docs/CU_BENCHMARKS.md) for the complete per-instruction Compute Unit table and [tests/fixtures/FIXTURES.md](tests/fixtures/FIXTURES.md) for real fixture provenance and SHA-256 checksums.

## Building & Testing (Localnet / SBF VM Only)

```bash
# 1. Run pure #![no_std] cryptographic & real fixture cross-verification tests
cargo test --release -p dreggference-wire

# 2. Build the real Solana SBF binary (requires solana platform-tools / cargo-build-sbf)
cargo-build-sbf --manifest-path crates/dreggference-program/Cargo.toml --sbf-out-dir target/deploy

# 3. Execute all 11 real Agave SBF VM integration, adversarial, and CU tests in LiteSVM
cargo test --release -p dreggference-sdk --test svm_e2e -- --nocapture --test-threads=1
```

Licensed under either [Apache-2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT), at your option.
