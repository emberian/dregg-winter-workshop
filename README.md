# `dsig-v2` — Lean-Verified ZK Coprocessors, Shared Bit-Table Commitments & Dark FBA

[![GitHub Pages](https://img.shields.io/badge/Overview_Page-emberian.github.io%2Fdsig--v2-f0b429?style=flat-square)](https://emberian.github.io/dsig-v2/)
[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-38bdf8?style=flat-square)](LICENSE-APACHE)

> **Interactive overview & Farkas/Dark FBA explorer:** [emberian.github.io/dsig-v2](https://emberian.github.io/dsig-v2/)

`dsig-v2` is a Lean 4 + Rust zero-knowledge coprocessor suite and actively-secure 3-party dark coordination engine (`MIT OR Apache-2.0`). It serves as the cryptographic proof backend for the [Pancake semantic zkVM (`panzk`)](https://github.com/emberian/panzk), a clearing-certificate implementation compatible with [Solana `dreggference-darkfba`](https://github.com/emberian/dreggference), and the post-quantum guardrail prover for [`keygate`](https://github.com/emberian/keygate).

---

## Why `dsig-v2` exists

1. **Instruction-by-instruction zkVMs burn prover time on cryptography and parsers.** Hashing, signatures, authenticated encryption, automata, and linear-programming certificates shouldn't execute one emulated CPU cycle at a time. `dsig-v2` provides specialized proof circuits. The standalone `dsig-spine` crate demonstrates how multiple relations can share one committed bit table.
2. **Hand-written Rust circuits drift silently from their specs.** Under **Law #1**, constraint systems are authored and proved sound in Lean 4, serialized to canonical deterministic CBOR (`.dsig.cbor`, RFC 8949 §4.2), and pinned by cryptographic digest. The Rust prover checks the pin and interprets the descriptor—enforced lexically by `crates/dsig-piop/tests/law1_ast_gate.rs` (with remaining Rust-authored items inventoried explicitly in [`notes/law1-inventory.md`](notes/law1-inventory.md)).
3. **Sealed auctions need a checkable clearing price.** The distributed engine evaluates secret-shared orders. A separate Ext5 simulator emits Farkas primal-dual certificates with Solana SBF wire parity (31,178 CU for a 256-order single-packet settlement).

---

## What actually ships today

### 1. Post-Committee Shielded Dark FBA & Legacy Reference Simulators (`dsig-dark-coord`)
- **Post-Committee Shielded Dark FBA (`src/shielded_fba.rs`, `lean/Dsig/DarkCoord/ShieldedFbaSound.lean`):** Replaces both 2-of-3 read collusion and plaintext Solana order opening with Pedersen-folded `O(K = 64)` `co-LegoGroth16` over dishonest-majority `N_c`-of-`N_c` SPDZ (`Everyday80` default: `N_c = 7`, `1`-of-`7` privacy, `80`-bit `edaBit` masking; `Standard128` reference: `N_c = 11`, `1`-of-`11` privacy, `128`-bit `edaBit` masking; `254`-bit BLS12-381 `Fr` active SPDZ MAC; Ferreira simultaneous-opening identifiable abort). Traders submit `48 B` information-theoretically hiding BLS12-381 `G1` Pedersen order commitments `C_i = q_i * G_{side,t} + r_i * H` with client-side `GK-Admit` `1`-of-`128` + `16`-bit strictly positive range proofs (`0` MPC admission gates; batch-verifies `1,024` orders in `52 ms`). Public aggregation yields a single `48 B` `C_book = sum C_i`, proven against the exact `4,676`-constraint (`2^13` QAP domain) Farkas crossing circuit independent of `N`. Emits byte-exact `1,832 B` `FBVK` + `207 B` `dreggference-darkfba` opcode 7 instructions verified on Solana via Agave 4.3.2 `sol_curve_*` BLS12-381 syscalls (`98.8k–104.6k CU` in `443–543 B`, `0 B` plaintext orders on-chain; unfilled resting orders remain hidden forever and roll into `epoch + 1`).
- **Legacy 3-custodian distributed clearing & Ext5 simulator (`src/dark_fba.rs`, `src/proof.rs`):** `evaluate_role` runs three `Checked<Role<UnixRing>>` processes over Unix sockets with cut-and-choose multiplication verification, collaborative Spartan+Libra+WHIR proofs, and plaintext `FBA1` wire parity (`30.3k–31.1k CU`).
- **Dark Dispatch & Dark CCE Mediator** (`src/dark_dispatch.rs`, `src/cce.rs`): private 3-period unit commitment with Bellman lower-bound certificates, and 3-custodian `Checked` Coarse Correlated Equilibrium sampling with integer Farkas optimality locks.

### 2. Law #1 Coprocessors and Standalone Proof Components (`dsig-realcrypto`, `dsig-certs`, `dsig-piop`, `dsig-spine`)
- **zkTLS & WebAuthn primitives (`dsig-realcrypto`)**:
  - **SHA-256** (`Emit/Sha256CompressSound.lean`): proved `sha256Compress hin block = hout` (single compression block).
  - **AES-128-GCM** (`Emit/Aes128GcmSound.lean`, `Emit/Aes128GcmPtGctr.lean`): parametric Lean theorem holds up to `2^20` blocks; shipped Rust descriptors cover `blocks ∈ {2, 4, 7}` (`Aes128GcmCircuit`) and `ctr_blocks ∈ {1, 4}` (`Aes128GcmPtCircuit`, max 64 B disclosed ciphertext).
  - **P-256 ECDSA** (`Emit/P256EcdsaSound.lean`): ECDSA verification, validated canonical dCBOR descriptors bound to their circuit pins, and a default 128-bit QROM 400-bit-Merkle staggered WHIR `PairProof` opening (`ZKU1`, `LinkedTailTarget::Qrom128`) for the linked passkey circuit (with an explicit opt-in classical/heuristic-FS `Ring71Tail` mode `ZKU2` rejected by `Qrom128` verifiers).
  - **ML-DSA-65 (FIPS 204)** (`Emit/MlDsa65Sound.lean`, `Emit/MlDsa65KSound.lean`): 8 Keccak-f tables pinned in descriptor; keyless forgery rejected (`attack_mldsa65_forgery.rs`). *Completeness gap*: `verifyDecoded 2` covers 2-block `SampleInBall` challenges (not arbitrary multi-block rejection sampling).
- **Post-quantum signature aggregation & compression (`dsig-agg`, `dsig-compress`)**: byte-exact leanSPHINCS / leanXMSS verification, Keccak-GKR aggregation, and Ring71 lattice wrapping over `Fp[X]/Φ₇₁(X)` with an OuterLab opening.
- **Guardrail proof compatibility.** Version 2 binds a five-coordinate Ext5 slash tag and challenge to each turn. Providers require the new turn descriptor and proofs. Unequal-degree joint WHIR openings and the masked lattice and joint Shout openings also require matching prover and verifier versions.
- **Agent guardrails & certificate checkers (`dsig-certs`, `dsig-zkstripe`)**: Lean-emitted AKIA NFA-absence circuit (used by `keygate`'s `< 30 ms` PQ broker guardrail), LRAT, Farkas, tropical, Datalog/Horn, Kripke/μ-calculus, and dCBOR tree automata.
- **Tensor hypergraphs (`dsig-hypergraph`)**: open-hypergraph programs (Ternary Bonsai 27B Hadamard layers, LoRA steps) with reverse-mode sumcheck and Shout lookups.
- **Standalone Vulkan library (`dsig-vulkan`).** GPU kernels cover Keccak traces and GKR, Merkle commitments, Ring71 transforms, and WHIR round-0 LDE + Merkle commitment (non-ZK hashes directly from VRAM; ZK packs leaves on host before GPU Merkle build). The workspace provers use their CPU implementations by default (`dsig-whir --features vulkan` provides optional GPU round-0 acceleration). The RX 6750 XT results file includes historical Ring64 measurements.

---

## Measured Benchmarks & Formal Verification

### Three-process UnixRing clearing and public proof

On AMD EPYC Milan, the two-order release test took 2.08 s including process startup, order admission, distributed clearing, collaborative proving and public verification. Run it with `cargo test --release -p dsig-dark-coord --lib -- --exact dark_fba::isolated_roles::public_proof_from_three_independent_socket_roles`.

### Post-Committee Shielded Dark FBA (`Everyday80` `N_c = 7` & `Standard128` `N_c = 11`, `0 B` Plaintext Orders on Solana)

Measured via `cargo run --release -p dsig-dark-coord --example emit_shielded_fba` and verified byte-for-byte in Agave 4.3.2 LiteSVM (`dreggference-darkfba` opcode 7 `FBA2` + `dreggference-program` `DRGFBA02` `op = 38..42`):

| Tier (`N_c`) | Orders (`N`) | R1CS / QAP Domain | Online SPDZ Comm / Party | `GK-Admit` Batch Verify | SPDZ Witness + `co-LegoGroth16` (All `N_c` Parties Seq. / Per-Party) | Solana `FBA2` `op7` CU (Unbonded / Bonded) | Signed Tx (`op7`) | Unfilled Resting Orders Hidden (`0 B` On-Chain) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`Everyday80` (`N_c = 7`)** *(Default)* | `64` | `4,676` / `8,192` | `5.75 MiB` | `8 ms` | `1,498 ms` (`~214 ms`/party) | **`98,786` / `99,452 CU`** | **`443 B` / `543 B`** | `31 / 64` |
| **`Everyday80` (`N_c = 7`)** *(Default)* | `256` | `4,676` / `8,192` | `5.75 MiB` | `18 ms` | `1,320 ms` (`~189 ms`/party) | **`103,605` / `104,559 CU`** | **`443 B` / `543 B`** | `121 / 256` |
| **`Everyday80` (`N_c = 7`)** *(Default)* | `1,024` | `4,676` / `8,192` | `5.75 MiB` | `52 ms` | `1,395 ms` (`~199 ms`/party) | **`103,605` / `104,523 CU`** | **`443 B` / `543 B`** | `523 / 1,024` |
| **`Standard128` (`N_c = 11`)** *(Ref)* | `256` | `4,676` / `8,192` | `9.74 MiB` | `19 ms` | `3,163 ms` (`~288 ms`/party) | **`103,605` / `104,379 CU`** | **`443 B` / `543 B`** | `120 / 256` |

### Legacy Single-process Ext5 clearing and Solana SBF settlement (`FBA1`)
Simulator timings on AMD EPYC (`--release`, commit `b559cd2`) and cross-verified 9/9 byte-exact against the compiled `dreggference_darkfba.so` SBF binary in LiteSVM (`N = 16, 64, 256` across opcodes 1 & 2, 77/77 B state match):

| Batch Size (`N`) | Single-process clear | Cert Size | Single-Packet `op2` Ix | Solana SBF `op1` / `op2` CU | Solana Signed Tx (`op2`) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `64` orders | `712.47 ms` | `468 B` | `235 B` | verified 77/77 B | fits 1 packet |
| `256` orders | `1,023.09 ms` | `1,428 B` | `811 B` | **`24,999 CU`** / **`31,178 CU`** | **`1,014 B`** (`≤ 1,232 B`) |

*(See [`crates/dsig-dark-coord/README.md`](crates/dsig-dark-coord/README.md) for earlier 64/256/1,024 collaborative Spartan+WHIR prover timings measured at `778259c`, flagged as awaiting re-measurement after `proof.rs` refactors.)*

### Linked P-256 ECDSA and Joint WHIR Opening (`3752663`, via `panzk`)
- **Descriptor loading.** The loader checks the canonical dCBOR against the expected circuit pin and validates the descriptor before use.
- **Joint P-256 opening** (`faest-128s` seed 0): **`353,608 B`** vs `417,784 B + 95,124 B` split opening (`788,668 B` P-256 half vs `954,283 B` prior).

### Lean 4 Formal Assurance (`0 sorry`)
- The Lean library covers descriptor semantics, proximity bounds and cryptographic arithmetic. The scope of a result depends on its public statement and assumptions.
- **Dark FBA.** `Dsig/DarkCoord/ShieldedFbaSound.lean` mechanizes (`0 sorry`, 13/13 `#audit_iacr_theorem` pass) the deployed `Everyday80` (`N_c = 7`) and `Standard128` (`N_c = 11`) parameters directly inside the theorems: homomorphic Pedersen book aggregation and `B[t], A[t] < 2^32 < r` no-wrap, exact `GK-Admit` `[1, 65535]` bit weights, `K = 64` Farkas crossing optimality with an explicit witness extractor (`clearSpec (extractHistogram pub w) = pub`) and inhabited honest-witness check, `1`-of-`N_c` additive share privacy bijection, perfect post-quantum Pedersen commitment hiding, invariance of public clearing under unfilled resting-order mutations, `< 2^-254` SPDZ MAC forgery uniqueness, and Ferreira identifiable-abort non-griefing. `Dsig/DarkCoord/DarkFbaSound.lean` covers the legacy 3-party Ext5 Farkas certificate and sacrifice bounds.
- **`lean-arklib/` & `lean-real/`**: `lean-arklib` checks the WHIR Johnson-linear bound (DKT26 Thm 5.12) and `lean-real` checks unique-decoding & Johnson list bounds over 400-bit (`50 B`) Merkle QROM/ROM envelopes; `lake exe dsig-emit --check` enforces byte-exact agreement between Lean-emitted `.dsig.cbor` artifacts and checked-in pins.
- **`dsig-satkat`**: cross-language fixtures compare Lean's `checkSatBool` with the Rust interpreter on honest and mutated witnesses. The Ext5 guardrail fixtures include an altered fifth slash-tag coordinate.

---

## Run in 3 Commands

```sh
# 1. Benchmark single-process Ext5 Dark FBA clearing + Farkas UNSAT verification (N = 16, 64, 256)
cargo run --release -p dsig-dark-coord --example bench_dark_fba_ext5

# 2. Run adversarial Dark FBA MPC & Farkas tamper tests (MAC tampering, MEV underfill, unbalanced fills)
cargo test --release -p dsig-dark-coord dark_fba

# 3. Verify Law #1 AST gate & cross-language Lean/Rust descriptor satisfaction KATs
cargo test --release -p dsig-piop --test law1_ast_gate && cargo test --release -p dsig-satkat --test sat_kat guardrail
```

*(To verify Lean artifacts byte-for-byte: `cd lean && lake exe dsig-emit --check`. For GPU differential checks against CPU: `DSIG_VULKAN_REQUIRE_GPU=1 cargo test --release -p dsig-vulkan --test differential`.)*

---

## Honest Threat Model & Open Verification Boundaries

Read [`notes/theorem-chain.md`](notes/theorem-chain.md) and [`GROUNDING.md`](GROUNDING.md) before citing any theorem as covering an end-to-end Rust binary:

1. **Settlement visibility.** The primary Post-Committee Shielded Dark FBA path (`FBA2`, `dreggference-darkfba` opcode 7) publishes `0 B` of plaintext orders on Solana; unfilled resting limit orders remain hidden behind information-theoretically hiding BLS12-381 Pedersen commitments. The legacy `FBA1` path (opcodes 1, 2, 5) publishes plaintext orders so SBF can re-execute `verify()` directly.
2. **Custodian model.** Shielded Dark FBA (`src/shielded_fba.rs`) uses dishonest-majority `N_c`-of-`N_c` SPDZ (`N_c = 7` `Everyday80` / `N_c = 11` `Standard128`), requiring only `1` honest custodian out of `N_c` for privacy, paired with `DRGFBA02` Ferreira identifiable abort. The legacy `evaluate_role` engine assumes at most `1` of `3` corrupt custodians. Order count, epoch, and timing remain public.
3. **PIOP verifier refinement.** The ideal-oracle hiding theorems in `PiopZkSoundMain.lean` cover validated eval checks through `SatEval`. Rust decoding and verification still need an end-to-end refinement argument. A composed zero-knowledge simulator remains open.
4. **Remaining Rust-authored relations:** Only `dsig-catena/src/lower.rs` (30 of 2,495 corpus definitions, soundness open) remains in `OPEN_MOVES` under `notes/law1-inventory.md`; the dark-coord R1CS batch/dispatch circuits now load Lean-emitted templates under `TAPE_HOME` and hypergraph/Region IRs live under typed `SCOPED_HOMES`.
5. **Cryptographic caveats:** `P-256` proofs do not re-prove that the NIST P-256 curve order `n` has cofactor 1; `ML-DSA-65` `verifyDecoded 2` covers 2-block `SampleInBall` challenges; `dsig-lattice-pcs` is binding (not hiding); `BitZ` `bridge_hvzk` holds in an interactive model with ideal commitments (excluding Merkle trees and Fiat–Shamir).

---

## Workspace Map

The standalone workspace entry points are `dsig-catena` for lowering, `dsig-spine` for shared-table proofs,
`dsig-compress` for lattice wrapping, `dsig-vulkan` for GPU kernels, and `dsig-satkat` for cross-language tests.
The Rust prover crates currently execute their CPU implementations. GPU kernel timings measure the standalone backend.

| Crate | Role |
| --- | --- |
| `dsig-field`, `dsig-binfield` | `Fp61` (`2^61 - 2^54 + 1`), `Ext5`, `GF(2^64)`/`GF(2^320)` carry-less towers, TurboSHAKE256, 400-bit Merkle trees, dCBOR |
| `dsig-whir`, `dsig-piop`, `dsig-spine` | Multilinear WHIR (400-bit Merkle trees, 16-bit PoW grinding on shipped DKT26 plans), Lean descriptor interpreter, shared bit-table commitment, Twist R/W memory (`dsig-twist`), BitZ ring-switch (`dsig-ring-switch`) |
| `dsig-keccak-gkr`, `dsig-lattice-pcs`, `dsig-compress` | Batched `Keccak-p[1600]` GKR over `GF(2^320)`, Ring71 / OuterLab lattice PCS (`Φ_71` CRT), lattice proof wrapping |
| `dsig-realcrypto`, `dsig-agg`, `dsig-certs`, `dsig-zkstripe` | SHA-256, AES-128-GCM, P-256, ML-DSA-65, leanSPHINCS/XMSS, NFA absence, Farkas/LRAT/tropical certs, agent call-tree receipts |
| `dsig-dark-coord` | UnixRing clearing and single-process Ext5 FBA (Solana `FBA1` parity), collaborative Spartan+WHIR prover, Dark Dispatch, Dark CCE mediator |
| `dsig-hypergraph`, `dsig-catena`, `dsig-vulkan`, `dsig-satkat` | Open-hypergraph tensor sumcheck/Shout, Catena lowering, Vulkan SPIR-V GPU kernels, cross-language Lean/Rust SAT KATs |

---

## Constellation

This repository is part of a 7-repo confidential AI, post-quantum cryptography, and verified Solana infrastructure stack:

| Repository | Role | Live Page |
| --- | --- | --- |
| [**`dreggference`**](https://github.com/emberian/dreggference) | Solana SBF confidential inference marketplace, Dark FBA (`FBA1`) & `PTJ1` single-column fraud court | [Explorer](https://emberian.github.io/dreggference/) |
| [**`hfhss`**](https://github.com/emberian/hfhss) | Dark-PoUW blind encrypted inference, `Ext2` 3PC, smudging-free threshold decrypt & `1,072 B` `ErasureReceipt`s | [Live Verifier](https://emberian.github.io/hfhss/) |
| [**`llama-dark-pouw`**](https://github.com/emberian/llama-dark-pouw/tree/dark-pouw) | Metal & Vulkan GPU miner/runtime for `PTQ1_0` Matrix-LWE & `LPN-PoUW` over 27B ternary models | — |
| **`dsig-v2`** *(this repo)* | Law #1 Lean-emitted ZK coprocessors, standalone shared bit-table library and distributed Dark FBA | [Overview](https://emberian.github.io/dsig-v2/) |
| [**`panzk`**](https://github.com/emberian/panzk) | Pancake semantic zkVM + zero-knowledge WebAuthn ES256 passkey verifier (`113–132 ms` setup) | [Overview](https://emberian.github.io/panzk/) |
| [**`qsag`**](https://github.com/emberian/qsag) | PQ threshold signing (`Cut-the-Hash`), `< 4.1 ms` Beam aggregation (`Hem` / `QSAGIVC2`) & 19-chain migration | [Overview](https://emberian.github.io/qsag/) |
| [**`keygate`**](https://github.com/emberian/keygate) | Non-possession credential broker, isolated Solana signing with spend/allowlist caps & `< 30 ms` PQ guardrails | — |

## License

Dual-licensed under [Apache-2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT).
