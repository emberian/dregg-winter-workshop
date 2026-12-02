# `panzk` — Semantic zkVM for Pancake & Zero-Knowledge WebAuthn Passkeys

[![GitHub Pages](https://img.shields.io/badge/Overview_Page-emberian.github.io%2Fpanzk-34d399?style=flat-square)](https://emberian.github.io/panzk/)
[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-a78bfa?style=flat-square)](LICENSE-APACHE)

> **Interactive overview & Passkey proof-byte explorer:** [emberian.github.io/panzk](https://emberian.github.io/panzk/)

`panzk` is a **semantic zkVM** (`MIT OR Apache-2.0`) whose instruction set is the semantics of [Pancake](https://cakeml.org/)—CakeML's low-level systems language—compiled directly to Lean-verified [`dsig-v2`](https://github.com/emberian/dsig-v2) descriptors, together with a production-benchmarked **zero-knowledge WebAuthn ES256 passkey verifier** (`panzk-passkey`).

---

## Why `panzk` exists

1. **Emulating a RISC-V or MIPS CPU inside a ZK circuit wastes orders of magnitude of constraints on fetch/decode/register-file overhead.** `panzk` has no program counter, no fetch table, and no emulated register file: a Pancake (`panLang`/`crepLang`) function lowers directly to an RVSDG region (`γ` conditionals, `θ` bounded loops) and runs crypto/parsers (SHA-256, P-256 ECDSA, JSON/COSE decoding) as coprocessors over **one shared committed bit table**.
2. **Wallet & account-abstraction passkeys leak device public keys and raw WebAuthn payloads.** `panzk-passkey` proves in zero knowledge that a valid ES256 WebAuthn assertion for a public challenge and origin was signed by the credential behind a public key commitment—hiding the credential public key, signature, authenticator data, and client data JSON—in **`11.5 s` cold prove** (`113–132 ms` setup) with post-quantum binary + prime-field hash commitments.

---

## What actually ships today

### 1. Zero-Knowledge WebAuthn Passkey Verifier (`panzk-passkey`)
- **Dual-domain hybrid architecture**:
  - **Binary half (VOLE-in-the-head + Quicksilver)**: proves Pancake application glue, three SHA-256 hashes (`23,296` AND rows per compression via `panzk-xorand`), RP ID hash, flags, counter, key commitment, ES256 COSE encoding, WebAuthn prefix, and a suffix JSON automaton (`37`-byte authenticator data, `1 ≤ prefix_len < cdj_len ≤ 256`).
  - **Prime-field half (Hiding WHIR PIOP)**: proves NIST P-256 ECDSA over the committed key coordinates and signed digest using cached TurboSHAKE-pinned IR images and a **staggered joint WHIR opening** (`dsig-v2 @ 3752663`).
  - **Cross-domain binding**: both halves commit the same 768 interface bits and three random masks, checking three 128-bit masked MACs derived after the VOLE commitment closes (`MacLink.lean`, `ZkPasskeySound.lean`).
- **Backward compatibility & hiding tests**: retains verification of the earlier split-batch encoding; `crates/panzk-passkey/tests/hiding.rs` tests twin-signature commitment-replay resistance, altered MACs, spliced halves, missing late openings, substituted late commitments, and statement tampering.

### 2. Verified Pancake → `dsig-v2` Compiler (`lean/PanZk/Compile/`, `panzk-prove`)
- Compiles `panLang` and `crepLang` via `lowerPanToRegion` and `dsig-v2`'s proved `compileRegion` into canonical dCBOR descriptors (`16–512` rows, `11–270` gates, plus two 256-row byte/nibble lookup tables on the word backend).
- **`pan_sound_strong`**: for any program passing the decidable static check `PanSafe` (`panSafeB`, executed by `panzk-emit`), a satisfiable descriptor proves the `panLang` call executes cleanly and matches `sOut`'s return word, memory, and clock without assuming a non-failing run a priori.
- **`panzk-prove`** loads emitted descriptors strictly under their TurboSHAKE pins and authors zero constraints in Rust.

### 3. Semantic zkVM Vertical Slice (`panzk-zkvm`) & OpenTheory HOL4 Checker (`lean/PanZk/OpenTheory/`)
- **`panzk-zkvm`**: externalizes RAM loads/stores (Twist memory) and coprocessor calls (SHA-256) outside the compiled circuit (`run_sound`, `slice_sound`), shipping an end-to-end message parser + SHA-256 slice in both plain and zero-knowledge (`System::embedded_zk`) modes.
- **`panzk-xorand` & `panzk-voleith`**: Lean-emitted `GF(2)` SHA-256 compression (`sha256_xorand_sound`) plus VOLE-in-the-head Quicksilver prover (`voleqs_sha256`).
- **Vendored HOL4 Pancake articles (`articles/`) + proved OpenTheory checker (`lean/PanZk/HolMeta/`)**: checks upstream CakeML `panSem` OpenTheory articles inside Lean.

---

## Measured Benchmarks & Formal Verification

### Zero-Knowledge WebAuthn Passkey (`132 B` `valid` vector, Linux AMD EPYC Milan, 32 threads, `--release`, `target-cpu=native`)
Full fresh-process cold setup dropped from **`0.67–0.68 s`** to **`113.07–131.60 ms`** (median **`113.93 ms`**) via TurboSHAKE-authenticated embedded IR images (`403de4d`).

| Build | Binary Profile | VOLE (B) | P-256 (B) | Total Proof (B) | First Prove (s) | Warm Prove (s) | Verify (ms) | Peak RSS (KiB) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Before | `faest-128s` | `158,835` | `954,283–954,627` | `1,113,166–1,113,510` | `62.16` | `9.30` | `265–268` | `925,820` |
| Before | `qrom-s` | `323,409` | `954,811–957,307` | `1,278,268–1,280,764` | `66.50` | `9.99` | `656–713` | `954,644` |
| **After (`403de4d`)** | **`faest-128s`** | **`158,835`** | **`787,036–789,116`** | **`945,919–947,999`** | **`11.50`** | **`8.80–11.22`** | **`255–348`** | `1,712,028` |
| **After (`403de4d`)** | **`qrom-s`** | **`323,409`** | **`787,100–787,420`** | **`1,110,557–1,110,877`** | **`11.45`** | **`10.58–11.12`** | **`492–503`** | `1,710,032` |

*(Trade-off: larger WHIR evaluation domains raised peak RSS from ~0.9 GiB to ~1.63 GiB and slightly increased warm `qrom-s` prove time. Full byte breakdown in [`docs/PASSKEY.md`](docs/PASSKEY.md).)*

> **500 KB target honestly remains open:** On the first `faest-128s` seed, even removing the entire `353,608 B` joint WHIR opening leaves **`593,943 B`** (`758,517 B` for `qrom-s`). Reaching `< 500 KB` requires shrinking the **`397,320 B`** PIOP column/inverse evaluation payload.

### Lean 4 Formal Assurance (`0 sorry`)
- **`171` Lean modules, `2,710` theorems & lemmas, `0 sorry`**, covering the `panLang`/`crepLang` compiler (`pan_sound_strong`, `pan_sound`, `pan_complete`, `pan_valid`, `compile_prog_correct`), WebAuthn passkey composition (`zk_passkey_sound`, `zk_passkey_rbr_sound_qromS` at `128.06` modeled QROM bits for `Q ≤ 2^64`), `sha256_xorand_sound`, `voleqs_sha256`, and OpenTheory kernel soundness (`HolMeta/`).

---

## Run in 3 Commands

```sh
# 1. Build & benchmark the zero-knowledge WebAuthn ES256 passkey prover (cold setup + 3 proves)
RUSTFLAGS='-C target-cpu=native' cargo build --locked --release -p panzk-passkey --example zk_passkey && target/release/examples/zk_passkey valid faest_128s 1

# 2. Run passkey hiding, twin-signature replay & splice-tamper tests
cargo test --release -p panzk-passkey --test hiding

# 3. Run the compiled Pancake descriptor & semantic zkVM slice tests
cargo test --release -p panzk-prove --test examples && cargo test --release -p panzk-zkvm
```

*(To regenerate & verify Lean-emitted Pancake artifacts byte-for-byte: `cd lean && lake build panzk-emit && .lake/build/bin/panzk-emit --check ../crates/panzk-prove/artifacts ../vectors/crep.sexp ../programs/*.sexp`.)*

---

## Honest Threat Model & Open Verification Boundaries

1. **Aligned `dsig-v2` Lean & Cargo pin (`df6a68b`):** Both Rust crates and `lean/lake-manifest.json` now pin `dsig-v2 @ 3752663` (`421/421` `lake build` jobs green); the joint P-256 opening's Rust hiding/splice invariants are verified by `crates/panzk-passkey/tests/hiding.rs`, while mechanized refinement from Rust's `verify_zk` to `Sat` remains open below.
2. **HOL4 `panSem` port gap:** Upstream CakeML `panSem` articles are vendored under `articles/` and checked by the Lean OpenTheory kernel, but the equivalence theorem between the hand-ported Lean evaluator (`Pan.evaluate` / `Crep.evaluate`) and HOL4's `panSem` is **still open** (checked via HOL4-evaluated test vectors in `vectors/`).
3. **End-to-end Rust verifier soundness:** `pan_sound_strong` and `zk_passkey_sound` stop at descriptor satisfiability (`Sat`) or explicit half-proof premises; mechanized soundness from Rust's hiding `verify_zk` and VOLE-in-the-head ROM extraction to `Sat` remains open (`docs/SEMANTIC_ZKVM.md` §7/§9, [`dsig-v2/notes/theorem-chain.md`](https://github.com/emberian/dsig-v2/blob/main/notes/theorem-chain.md)).
4. **Compiler & passkey subset limits:** Loops are statically unrolled to a bound; `PanSafe` excludes globals and shared memory. `panzk-passkey` supports ES256 keys, 37-byte authenticator data, and `1 ≤ prefix_len < cdj_len ≤ 256` (no WebAuthn extensions or cross-origin assertions).

---

## Workspace Map

| Path | Role |
| --- | --- |
| `crates/panzk-passkey` | Zero-knowledge WebAuthn ES256 passkey prover/verifier (`faest-128s` & `qrom-s` profiles) |
| `crates/panzk-zkvm` | Semantic zkVM vertical slice (Pancake glue + Twist RAM + SHA-256 coprocessor, plain & ZK) |
| `crates/panzk-prove` | Pin-checked loader executing Lean-emitted Pancake descriptors on `dsig-piop` |
| `crates/panzk-xorand`, `crates/panzk-voleith` | `GF(2)` 23,296-row SHA-256 AND-row coprocessor & VOLE-in-the-head Quicksilver prover |
| `lean/PanZk/` | Verified `panLang`/`crepLang` compiler, `Passkey/`, `Zkvm/`, `OpenTheory/`, and `HolMeta/` (`0 sorry`) |
| `docs/PASSKEY.md`, `docs/SEMANTIC_ZKVM.md`, `docs/VOLEITH.md` | Full measurements, theorem status tables, and protocol specifications |

---

## Constellation

| Repository | Role | Live Page |
| --- | --- | --- |
| [**`dreggference`**](https://github.com/emberian/dreggference) | Solana SBF confidential inference marketplace, Dark FBA (`FBA1`) & `PTJ1` single-column fraud court | [Explorer](https://emberian.github.io/dreggference/) |
| [**`hfhss`**](https://github.com/emberian/hfhss) | Dark-PoUW blind encrypted inference, `Ext2` 3PC, smudging-free threshold decrypt & `1,072 B` `ErasureReceipt`s | [Live Verifier](https://emberian.github.io/hfhss/) |
| [**`llama-dark-pouw`**](https://github.com/emberian/llama-dark-pouw/tree/dark-pouw) | Metal & Vulkan GPU miner/runtime for `PTQ1_0` Matrix-LWE & `LPN-PoUW` over 27B ternary models | — |
| [**`dsig-v2`**](https://github.com/emberian/dsig-v2) | Law #1 Lean-emitted ZK coprocessors, shared bit-table spine & 3-custodian `Ext5` Dark FBA | [Overview](https://emberian.github.io/dsig-v2/) |
| **`panzk`** *(this repo)* | Pancake semantic zkVM + zero-knowledge WebAuthn ES256 passkey verifier (`113–132 ms` setup) | [Overview](https://emberian.github.io/panzk/) |
| [**`qsag`**](https://github.com/emberian/qsag) | PQ threshold signing (`Cut-the-Hash`), `< 4.1 ms` Beam aggregation (`Hem` / `QSAGIVC2`) & 19-chain migration | [Overview](https://emberian.github.io/qsag/) |
| [**`keygate`**](https://github.com/emberian/keygate) | Non-possession credential broker, isolated Solana signing with spend/allowlist caps & `< 30 ms` PQ guardrails | — |

## License

Dual-licensed under [Apache-2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT).
