# `dsig-v2` — Lean-Verified ZK Coprocessors, Shared Bit-Table Commitments & 3-Custodian Dark FBA

[![GitHub Pages](https://img.shields.io/badge/Overview_Page-emberian.github.io%2Fdsig--v2-f0b429?style=flat-square)](https://emberian.github.io/dsig-v2/)
[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-38bdf8?style=flat-square)](LICENSE-APACHE)

> **Interactive overview & Farkas/Dark FBA explorer:** [emberian.github.io/dsig-v2](https://emberian.github.io/dsig-v2/)

`dsig-v2` is a Lean 4 + Rust zero-knowledge coprocessor suite and actively-secure 3-party dark coordination engine (`MIT OR Apache-2.0`). It serves as the cryptographic proof backend for the [Pancake semantic zkVM (`panzk`)](https://github.com/emberian/panzk), the off-chain 3-custodian dark clearing engine for [Solana `dreggference-darkfba`](https://github.com/emberian/dreggference), and the post-quantum guardrail prover for [`keygate`](https://github.com/emberian/keygate).

---

## Why `dsig-v2` exists

1. **Instruction-by-instruction zkVMs burn prover time on cryptography and parsers.** Hashing, signatures, authenticated encryption, automata, and linear-programming certificates shouldn't execute one emulated CPU cycle at a time. `dsig-v2` runs them as specialized coprocessors over **one shared committed bit table** (`dsig-spine`), opened once.
2. **Hand-written Rust circuits drift silently from their specs.** Under **Law #1**, constraint systems are authored and proved sound in Lean 4, serialized to canonical deterministic CBOR (`.dsig.cbor`, RFC 8949 §4.2), and pinned by cryptographic digest. The Rust prover checks the pin and interprets the descriptor—enforced lexically by `crates/dsig-piop/tests/law1_ast_gate.rs` (with remaining Rust-authored items inventoried explicitly in [`notes/law1-inventory.md`](notes/law1-inventory.md)).
3. **On-chain order books leak alpha before clearing, while opaque dark pools demand blind trust.** `dsig-dark-coord` clears sealed Frequent Batch Auctions (FBAs) across 3 custodians under 304-bit `Ext5` SPDZ MACs with identifiable abort, then emits compact Farkas primal-dual optimality certificates verified directly in Solana SBF (`31,178 CU` for a 256-order single-packet batch).

---

## What actually ships today

### 1. Actively-Secure 3-Custodian Dark FBA (`dsig-dark-coord`)
- **304-bit `Ext5` SPDZ MPC over `Fp61` (`p = 2^61 - 2^54 + 1`)** (`crates/dsig-dark-coord/src/dark_fba.rs`): supports `N = 1..=2,000` limit orders across 64 price ticks with replicated 3PC admission checks, oblivious uniform clearing `(p*, d*, V*)`, verified Beaver triples (`Ext5` sacrifice), and deferred MAC checks with **identifiable abort** (`TamperedCustodian { custodian, phase }`).
- **Solana SBF wire parity (`FBA1`)**: `DarkFbaClearingCert` emits byte-exact instructions for [`dreggference-darkfba`](https://github.com/emberian/dreggference) (opcode 0 init, opcode 1 staged/inline settle, opcode 2 single-packet reveal+clear for `N ≤ 256`, and 77-byte settled account state) plus explicit integer Farkas UNSAT refutation locks via `dsig-certs`.
- **Collaborative Spartan + Libra + WHIR prover** (`src/proof.rs`, `src/committee.rs`): replicated additive witness sharing with `verified_dot_ext5_batch` (`|Ext5| > 2^304`) and view-chain comparison across isolated Unix-socket custodian processes.
- **Dark Dispatch & Dark CCE Mediator** (`src/dark_dispatch.rs`, `src/cce.rs`): private 3-period unit commitment with Bellman lower-bound certificates, and 3-custodian `Checked` Coarse Correlated Equilibrium sampling with integer Farkas optimality locks.

### 2. Law #1 Coprocessors on One Shared Commitment (`dsig-realcrypto`, `dsig-certs`, `dsig-piop`, `dsig-spine`)
- **zkTLS & WebAuthn primitives (`dsig-realcrypto`)**:
  - **SHA-256** (`Emit/Sha256CompressSound.lean`): proved `sha256Compress hin block = hout` (single compression block).
  - **AES-128-GCM** (`Emit/Aes128GcmSound.lean`, `Emit/Aes128GcmPtGctr.lean`): tag and disclosed-plaintext soundness up to `2^20` blocks.
  - **P-256 ECDSA** (`Emit/P256EcdsaSound.lean`): `ecdsaP256Verify = true`, plus **Lean-emitted `.ir` cached descriptor images** (`Dsig.Emit.IrCache`, domain `0x25`) and **joint staggered WHIR opening** (`3752663`) powering `panzk`'s `< 132 ms` cold-setup WebAuthn passkey verifier.
  - **ML-DSA-65 (FIPS 204)** (`Emit/MlDsa65Sound.lean`, `Emit/MlDsa65KSound.lean`): 8 Keccak-f tables pinned in descriptor; keyless forgery rejected (`attack_mldsa65_forgery.rs`). *Completeness gap*: `verifyDecoded 2` covers 2-block `SampleInBall` challenges (not arbitrary multi-block rejection sampling).
- **Post-quantum signature aggregation & compression (`dsig-agg`, `dsig-compress`)**: byte-exact leanSPHINCS / leanXMSS verification, Keccak-GKR aggregation, and Akita/LaBRADOR lattice wrapping over `Z_p[X]/(X^64 + 1)` and `Φ_71` CRT.
- **Agent guardrails & certificate checkers (`dsig-certs`, `dsig-zkstripe`)**: Lean-emitted AKIA NFA-absence circuit (used by `keygate`'s `< 30 ms` PQ broker guardrail), LRAT, Farkas, tropical, Datalog/Horn, Kripke/μ-calculus, and dCBOR tree automata.
- **Tensor hypergraphs (`dsig-hypergraph`)**: open-hypergraph programs (Ternary Bonsai 27B Hadamard layers, LoRA steps) with reverse-mode sumcheck and Shout lookups.
- **Vulkan GPU compute (`dsig-vulkan`)**: SPIR-V kernels for Keccak trace + GKR χ round, TurboSHAKE256 Merkle trees, Ring71 NTT, and Akita tier-1 commitments (`tests/differential.rs` cross-checks GPU vs CPU).

---

## Measured Benchmarks & Formal Verification

### Dark FBA (`Ext5` 304-bit SPDZ + Solana SBF `FBA1` Cross-Check)
Measured on AMD EPYC (`--release`, commit `b559cd2`) and cross-verified 9/9 byte-exact against the compiled `dreggference_darkfba.so` SBF binary in LiteSVM (`N = 16, 64, 256` across opcodes 1 & 2, 77/77 B state match):

| Batch Size (`N`) | 3PC Clear (EPYC `--release`) | Cert Size | Single-Packet `op2` Ix | Solana SBF `op1` / `op2` CU | Solana Signed Tx (`op2`) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `64` orders | `712.47 ms` | `468 B` | `235 B` | verified 77/77 B | fits 1 packet |
| `256` orders | `1,023.09 ms` | `1,428 B` | `811 B` | **`24,999 CU`** / **`31,178 CU`** | **`1,014 B`** (`≤ 1,232 B`) |

*(See [`crates/dsig-dark-coord/README.md`](crates/dsig-dark-coord/README.md) for earlier 64/256/1,024 collaborative Spartan+WHIR prover timings measured at `778259c`, flagged as awaiting re-measurement after `proof.rs` refactors.)*

### Linked P-256 ECDSA IR Cache & Joint WHIR Opening (`3752663`, via `panzk`)
- **Cold descriptor load**: `19.02–20.48 ms` single linked P-256 IR (`37.31–43.36 ms` both), down from `221.99 ms` / `400.87 ms`.
- **Joint P-256 opening** (`faest-128s` seed 0): **`353,608 B`** vs `417,784 B + 95,124 B` split opening (`788,668 B` P-256 half vs `954,283 B` prior).

### Lean 4 Formal Assurance (`0 sorry`)
- **`323` Lean library modules (`lean/`, `lean-real/`, `lean-arklib/`), `8,738` theorems & lemmas, `0 sorry`**, plus `~170` kernel-checked negative counterexamples rejecting weakened checks.
- **`Dsig/DarkCoord/DarkFbaSound.lean`**: `0 sorry`, `0 admit`, `0 native_decide`, `#guard_msgs`-pinned `#print axioms` covering LP strong duality (`fba_complementary_slackness_strong_duality`), `2N+3` integer Farkas refutation, executable cert soundness (`checkDarkFbaCert_sound`), 304-bit `Ext5` SPDZ MAC forgery, disjoint-power Beaver-triple MAC & sacrifice bounds (`spdz_triple_batch_mac_check_sound`, `beaver_triple_sacrifice_sound`), concrete 3-party replicated-share identifiable abort (`replicated_pair_identifies_corrupt_custodian`, `replicated_overlap_tamper_accuses_corrupt`), and exact `< p61` bit-decomposition canonicality (`fp61_lt_iff_top_all_ones_mul_lo_sum_eq_zero`).
- **`lean-arklib/` & `lean-real/`**: `lean-arklib` checks the WHIR Johnson-linear bound (DKT26 Thm 5.12) and `lean-real` checks unique-decoding & Johnson list bounds over 400-bit (`50 B`) Merkle QROM/ROM envelopes; `lake exe dsig-emit --check` enforces byte-exact agreement between Lean-emitted `.dsig.cbor`/`.ir` artifacts and checked-in pins.
- **`dsig-satkat`**: cross-language satisfaction & mutation suite confirming Lean's `checkSatBool` and Rust's interpreter agree on every pinned descriptor and break the exact named constraints on witness mutations.

---

## Run in 3 Commands

```sh
# 1. Benchmark 3-custodian Ext5 Dark FBA clearing + Farkas UNSAT verification (N = 16, 64, 256)
cargo run --release -p dsig-dark-coord --example bench_dark_fba_ext5

# 2. Run adversarial Dark FBA MPC & Farkas tamper tests (MAC tampering, MEV underfill, unbalanced fills)
cargo test --release -p dsig-dark-coord dark_fba

# 3. Verify Law #1 AST gate & cross-language Lean/Rust descriptor satisfaction KATs
cargo test --release -p dsig-piop --test law1_ast_gate && cargo test --release -p dsig-satkat
```

*(To verify Lean artifacts byte-for-byte: `cd lean && lake exe dsig-emit --check`. For GPU differential checks against CPU: `DSIG_VULKAN_REQUIRE_GPU=1 cargo test --release -p dsig-vulkan --test differential`.)*

---

## Honest Threat Model & Open Verification Boundaries

Read [`notes/theorem-chain.md`](notes/theorem-chain.md) and [`GROUNDING.md`](GROUNDING.md) before citing any theorem as covering an end-to-end Rust binary:

1. **Dark FBA post-clear book revelation (`dreggference-darkfba` opcodes 1 & 2):** Orders stay hidden from all single custodians *before* clearing, eliminating pre-trade frontrunning and censorship. However, on-chain Solana settlement (`opcode 1/2`) reveals the **plaintext order book** (including unfilled resting orders) so the SBF verifier can check Farkas strong duality in `31.2k CU` without a ZK proof. For private settlement hiding resting orders, use the collaborative Spartan + WHIR prover in `dsig-dark-coord`.
2. **Dark FBA custodian model:** `Ext5` MPC + collaborative proving are actively secure with abort against **at most 1 of 3** corrupt custodians, assuming caller-authenticated pairwise channels for initial tape seed exchange (no DKG/PKI included). Order count, epoch, and timing remain public.
3. **PIOP & Rust verifier refinement gap:** `PiopZkSoundMain.lean` proves `piop_zk_sound` and `piop_zk_sound_phase2` for the hiding Lean verifier on descriptors with `d.evalChecks = []` (excluding eval-check circuits `p256_ecdsa_a_linked`, `p256_link_r3`, `mldsa65_residue`). The refinement from Rust decoding/zerocheck (`verify_zk`) to Lean `Dsig.Ir.Sat` and a composed end-to-end zero-knowledge simulator remain open (`notes/piop-soundness.md`, `notes/theorem-chain.md`).
4. **Remaining Rust-authored relations:** Only `dsig-catena/src/lower.rs` (30 of 2,495 corpus definitions, soundness open) remains in `OPEN_MOVES` under `notes/law1-inventory.md`; the dark-coord R1CS batch/dispatch circuits now load Lean-emitted templates under `TAPE_HOME` and hypergraph/Region IRs live under typed `SCOPED_HOMES`.
5. **Cryptographic caveats:** `P-256` proofs do not re-prove that the NIST P-256 curve order `n` has cofactor 1; `ML-DSA-65` `verifyDecoded 2` covers 2-block `SampleInBall` challenges; `dsig-lattice-pcs` is binding (not hiding); `BitZ` `bridge_hvzk` holds in an interactive model with ideal commitments (excluding Merkle trees and Fiat–Shamir).

---

## Workspace Map

| Crate | Role |
| --- | --- |
| `dsig-field`, `dsig-binfield` | `Fp61` (`2^61 - 2^54 + 1`), `Ext5`, `GF(2^64)`/`GF(2^320)` carry-less towers, TurboSHAKE256, 400-bit Merkle trees, dCBOR |
| `dsig-whir`, `dsig-piop`, `dsig-spine` | Multilinear WHIR (400-bit Merkle trees, 16-bit PoW grinding on shipped DKT26 plans), Lean descriptor interpreter, shared bit-table commitment, Twist R/W memory (`dsig-twist`), BitZ ring-switch (`dsig-ring-switch`) |
| `dsig-keccak-gkr`, `dsig-lattice-pcs`, `dsig-compress` | Batched `Keccak-p[1600]` GKR over `GF(2^320)`, Akita/LaBRADOR lattice PCS (`Φ_71` CRT), lattice proof wrapping |
| `dsig-realcrypto`, `dsig-agg`, `dsig-certs`, `dsig-zkstripe` | SHA-256, AES-128-GCM, P-256, ML-DSA-65, leanSPHINCS/XMSS, NFA absence, Farkas/LRAT/tropical certs, agent call-tree receipts |
| `dsig-dark-coord` | 3-custodian `Ext5` Dark FBA (Solana `FBA1` parity), collaborative Spartan+WHIR prover, Dark Dispatch, Dark CCE mediator |
| `dsig-hypergraph`, `dsig-catena`, `dsig-vulkan`, `dsig-satkat` | Open-hypergraph tensor sumcheck/Shout, Catena lowering, Vulkan SPIR-V GPU kernels, cross-language Lean/Rust SAT KATs |

---

## Constellation

This repository is part of a 7-repo confidential AI, post-quantum cryptography, and verified Solana infrastructure stack:

| Repository | Role | Live Page |
| --- | --- | --- |
| [**`dreggference`**](https://github.com/emberian/dreggference) | Solana SBF confidential inference marketplace, Dark FBA (`FBA1`) & `PTJ1` single-column fraud court | [Explorer](https://emberian.github.io/dreggference/) |
| [**`hfhss`**](https://github.com/emberian/hfhss) | Dark-PoUW blind encrypted inference, `Ext2` 3PC, smudging-free threshold decrypt & `1,072 B` `ErasureReceipt`s | [Live Verifier](https://emberian.github.io/hfhss/) |
| [**`llama-dark-pouw`**](https://github.com/emberian/llama-dark-pouw/tree/dark-pouw) | Metal & Vulkan GPU miner/runtime for `PTQ1_0` Matrix-LWE & `LPN-PoUW` over 27B ternary models | — |
| **`dsig-v2`** *(this repo)* | Law #1 Lean-emitted ZK coprocessors, shared bit-table spine & 3-custodian `Ext5` Dark FBA | [Overview](https://emberian.github.io/dsig-v2/) |
| [**`panzk`**](https://github.com/emberian/panzk) | Pancake semantic zkVM + zero-knowledge WebAuthn ES256 passkey verifier (`113–132 ms` setup) | [Overview](https://emberian.github.io/panzk/) |
| [**`qsag`**](https://github.com/emberian/qsag) | PQ threshold signing (`Cut-the-Hash`), `< 4.1 ms` Beam aggregation (`Hem` / `QSAGIVC2`) & 19-chain migration | [Overview](https://emberian.github.io/qsag/) |
| [**`keygate`**](https://github.com/emberian/keygate) | Non-possession credential broker, isolated Solana signing with spend/allowlist caps & `< 30 ms` PQ guardrails | — |

## License

Dual-licensed under [Apache-2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT).
