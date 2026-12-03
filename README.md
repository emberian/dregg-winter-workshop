# `panzk` — Semantic zkVM for Pancake & Zero-Knowledge WebAuthn Passkeys

[![GitHub Pages](https://img.shields.io/badge/Overview_Page-emberian.github.io%2Fpanzk-34d399?style=flat-square)](https://emberian.github.io/panzk/)
[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-a78bfa?style=flat-square)](LICENSE-APACHE)

> **Interactive overview & Passkey proof-byte explorer:** [emberian.github.io/panzk](https://emberian.github.io/panzk/)

`panzk` is a **semantic zkVM** (`MIT OR Apache-2.0`) whose instruction set is the semantics of [Pancake](https://cakeml.org/)—CakeML's low-level systems language—compiled directly to Lean-verified [`dsig-v2`](https://github.com/emberian/dsig-v2) descriptors, together with a **zero-knowledge WebAuthn ES256 passkey verifier** (`panzk-passkey`), verified **angelic `@witness` certificates** (`u256`, `@farkas_cert`, `@merkle_verify` in `panzk-zkvm`), and a post-quantum **zkTLS 1.3 oracle price receipt prover** (`panzk-zktls`).

---

## Motivation

1. **Direct Pancake lowering avoids CPU-emulation overhead.** `panzk` has no program counter, fetch table, or emulated register file: a Pancake (`panLang`/`crepLang`) function lowers to an RVSDG region (`γ` conditionals, `θ` bounded loops, `O(1)` Twist RAM ports) and runs crypto/parsers (SHA-256, BLAKE3, ChaCha20-Poly1305, P-256 ECDSA, JSON/HTTP/COSE decoding) as coprocessors over a shared committed bit table.
2. **Private WebAuthn assertions.** `panzk-passkey` proves in zero knowledge that a valid ES256 WebAuthn assertion for a public challenge and origin was signed by the credential behind a public key commitment—hiding the credential public key, signature, authenticator data, and client data JSON—in **`198.9–199.7 KB` (`Everyday80`, default)** / **`335.0–337.3 KB` (`Standard128`, 128-bit QROM)** and **`514–599 ms` prove** on 32 threads (`264–307 MiB` peak RSS).

---

## Architecture & Components

### 1. Zero-Knowledge WebAuthn Passkey Verifier (`panzk-passkey`)
- **Dual-domain architecture (`dsig-v2 @ ba20799`):**
  - **Native `Circle-P256` half (`dsig-circle-p256`):** exploits `p_256 + 1 = 2^96 * (2^160 - 2^128 + 2^96 + 1)` (`v_2(p_256 + 1) = 96`) to run twin-coset DIF Circle-FFT over `C(F_{p_256})`, a depth-9 Zero-Knowledge Quad-GKR circuit for `e*G + r*Q - s*R = O` (complete Renes–Costello–Batina projective formulas, canonical `< p_256` and `< n` binary trees, zero mod-`n` inversion), multiplicative sign-encoded 3-rep `GF(2^128)` `MacLink` (zero Phase-2 commitment), and 1-Round Interleaved Hiding Circle-BaseFold (`82.0 KB` `Everyday80`, `169.4–170.0 KB` `Standard128` QROM-128). This replaces `Fp61` limb emulation and the heuristic-FS `Ring71` tail on the passkey path.
  - **Binary half (Unified `GF(2^64)` Binary Spine — default — or `panzk-voleith`):**
    - Default (`ZkSpinePasskeyProof`, magic `ZKP2`): commits the wire-deduplicated Pancake glue, three SHA-256 compressions, and `clientDataJSON` DFA on `dsig-spine`'s single-tree `GF(2^64)` `ZK-Ligero` + Frigo–shelat (`ePrint 2026/2770`) Trace Bit-Packing PCS (strictly at unique decoding radius `rho = 1/8`), running `XorAndZkCo` + one batched linear/MAC coprocessor (`116.9–117.4 KB` `Everyday80`, `165.5–167.2 KB` `Standard128`).
    - VOLEitH mode (`ZkPasskeyProof`, magic `ZKV2`): pairs `panzk-voleith` (`everyday-80` at `tau = 16`, `qrom-s` reverted to `tau = 22` with `61,440` GGM leaves, or `faest-128s`) with `CircleEcdsaLinked`.
  - **Cross-domain binding & strict codec:** both halves commit the same 768 interface bits `(qx, qy, e)` and three 128-bit random masks concurrently, bind the binary commitment root into `Circle-P256` before squeezing a 40-byte (`320`-bit) `link_challenge`, and verify three one-time-padded `GF(2^128)` MACs (`panzk-passkey/mac/v2`). Verifiers enforce the expected security profile and reject profile downgrades, truncation, trailing bytes, spliced halves, and tampered MAC/GKR/PoW fields.

### 2. Verified Pancake → `dsig-v2` Compiler & HOL4 `panSem.ot.art` Bridge (`lean/PanZk/Compile/`, `lean/PanZk/HolMeta/`, `articles/pancake/`, `panzk-prove`)
- Compiles `panLang` and `crepLang` via `lowerPanToRegion` and `dsig-v2`'s `compileRegion` into canonical dCBOR descriptors (`16–512` rows, `11–270` gates, plus byte/nibble lookup tables on the word backend), supporting bounded loops (`Region.theta`), parameterized entries, acyclic internal calls (`CallInline`), subword memory (`LoadByte`/`StoreByte`/`Load32`/`Store32`), and `O(1)` Twist RAM ports (`TwistRam`).
- `pan_sound_strong` establishes clean `panLang` execution and return/memory/clock agreement for programs passing the decidable `PanSafe` check.
- `articles/pancake/ORDER` includes all 101 OpenTheory v6 articles (`min.ot.art.xz`, `bool.ot.art.xz`, and 99 upstream HOL4/CakeML articles), linked via `PanSemArticleBridge.lean` (`checkPanSemEvaluateExact`, `hol_linked_article_panSem_*`) and `CompilerBridge.lean`.
- `panzk-prove` loads emitted descriptors under TurboSHAKE pins and runs native `< 1–6 ms` in-memory witness generation (`native_witness.rs`).

### 3. Semantic zkVM (`panzk-zkvm`), Angelic Certificates, & Post-Quantum zkTLS 1.3 (`panzk-zktls`)
- **General Lean-emitted `ProgramBundle` / `WiringSpec` & CakeML dual-target (`lean/PanZk/Zkvm/ProgramBundle.lean`, `crates/panzk-zkvm/src/bundle.rs`):** compiles `.sexp` `ZkvmProgram` definitions with `pub`/`sec` pins, `FStmt.ite`, dynamic Twist RAM, and `@sha256`/`@blake3` calls to `.wiring`, `.gates`, `.xorand`, and `.pnk`, checked bit-for-bit between CakeML `Target A` (`cake --pancake --target=x64`) and hiding `ZkSpine` `Target B` across both `Everyday80` (default) and `Standard128` (`QROM-128`).
- **3-primitive zero-copy parser kit (`crates/panzk-zkvm/src/zero_copy_parser.rs`, `lean/PanZk/Zkvm/ZeroCopyParser.lean`):** `SliceView`, `BijectiveTlv`, and `ShoutDfa` for unaligned byte slicing, DER/dCBOR/TLS framing, and table-driven DFA validation.
- **Angelic `@witness` certificates (`lean/PanZk/Compile/AngelicCert.lean`, `crates/panzk-zkvm/src/angelic_cert.rs`):** `U256AddGlue`, `U256ModWitnessGlue`, `FarkasCertGlue`, and `MerkleVerifyGlue`.
- **Post-quantum zkTLS 1.3 oracle price prover (`crates/panzk-zktls`):** proves TLS 1.3 `ChaCha20-Poly1305` HTTP/1.1 + JSON oracle price quotes while hiding `Authorization`/`Cookie`/`X-Api-Key` headers across three engines:
  1. `ZkSpine` (`XorAndZkCo` + `WiringZk`, `PZKTLS01` receipts): `142.1 KB` `Everyday80` / `205.7 KB` `Standard128` single-record (`176 B`), and `190.0 KB` `Everyday80` / `261.8 KB` `Standard128` bidirectional (`128 B + 192 B`).
  2. `Word-Spine` (`dsig-spine::word_ops::WordAndZkCo` 64-bit word ChaCha20 + `dsig-spine::intmul::IntMulZkCo` `GF(2^320)^*` `IntMul130` Poly1305, reducing each Poly1305 block from `28,788` AND rows to `1` `IntMul130` slot): `142.7 KB` `Everyday80` / `192.5 KB` `Standard128` (`304–307 ms` warm prove, `102–118 ms` verify on `176 B` record).
  3. `panzk-voleith` (`everyday-80` `tau=16`, `qrom-s` `tau=22`, `faest-128s` `tau=11`) plus pair-seeded 3-custodian collaborative VOLEitH (`crates/panzk-voleith/src/collab.rs`, closing selective-failure abort leaks via duplicate-pair checks and witness-independent `GF(2^320)` sacrifice).

---

## Measured Benchmarks (Linux AMD EPYC-Milan, 32 threads, `--release`, `target-cpu=native`)

### Zero-Knowledge WebAuthn Passkey (`132 B` `valid` vector)

| Build / Backend | Profile | Binary Half (B) | P-256 Half (B) | Total Proof (B) | Warm Prove | Verify | Peak RSS (MiB) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Legacy `Fp61` staggered WHIR (`403de4d`) | `qrom-s` (`QROM-128`) | 323,409 | 787,100–787,420 | 1,110,557–1,110,877 | 10.58–11.12 s | 492–503 ms | 1,670 |
| Legacy `Fp61` WHIR+`Ring71` (`0e813d5`) | `qrom-s` (`tau=14`, heuristic tail) | 199,235 | 292,636–293,145 | 491,919–492,428 | 7.41–7.59 s | 1,718–1,976 ms | 3,376 |
| **Unified Binary Spine + `Circle-P256`** | **`Everyday80` (default)** | **116,898–117,442** | **81,965–82,221** | **198,920–199,720** | **513.6 ms** | **129.5 ms** | **264** |
| **Unified Binary Spine + `Circle-P256`** | **`Standard128` (`QROM-128`)** | **165,540–167,240** | **169,405–170,005** | **335,002–337,302** | **599.0 ms** | **191.7–197.7 ms** | **307** |
| `panzk-voleith` + `Circle-P256` | `everyday-80` (`tau=16`) | 223,015 | 81,549–82,029 | 304,616–305,096 | 171.1 ms | 122.8–167.2 ms | 197 |
| `panzk-voleith` + `Circle-P256` | `qrom-s` (`tau=22`, `QROM-128`) | 308,435 | 169,505–169,755 | 477,992–478,242 | 455.3 ms | 222.1–250.5 ms | 285 |
| `panzk-voleith` + `Circle-P256` | `faest-128s` (classical) | 151,341 | 81,805–82,541 | 233,198–233,934 | 188.0 ms | 141.5–154.5 ms | 191 |

Standalone `dsig-circle-p256` ECDSA (without `MacLink`): `69,843 B` (`68.2 KiB`, `123.3 ms` prove / `25.7 ms` verify) at `Everyday80`, and `130,929 B` (`127.9 KiB`, `193.9 ms` prove / `47.5 ms` verify) at `Standard128` (`QROM-128`), `124 MiB` peak RSS. Full details in [`docs/PASSKEY.md`](docs/PASSKEY.md).

### Post-Quantum `zkTLS` 1.3 (`panzk-zktls`) & `panzk-zkvm` `sliceK`
Full tables in [`docs/SEMANTIC_ZKVM.md`](docs/SEMANTIC_ZKVM.md):
- **`panzk-zktls` single-record (`176 B`):** `ZkSpine` `Everyday80` **`142,134 B`** (`564.6 ms` prove / `120.8 ms` verify) and `Standard128` **`205,746 B`** (`560.1 ms` / `121.2 ms`); `Word-Spine` (`WordAndZkCo` ChaCha20 + `IntMul130` Poly1305) `Everyday80` **`142,683 B`** (`304.1 ms` / `101.7 ms`) and `Standard128` **`192,525 B`** (`306.6 ms` / `118.1 ms`); `panzk-voleith` `qrom-s` (`tau = 22`) **`310.4 ms` prove / `296.5 ms` verify** (down from `4,322 ms` / `4,190 ms` at `tau = 14`).
- **`panzk-zktls` bidirectional (`128 B` req + `192 B` resp):** `ZkSpine` `Everyday80` **`189,994 B`** (`869.6 ms` / `206.1 ms`) and `Standard128` **`261,838 B`** (`874.5 ms` / `201.4 ms`); `panzk-voleith` `qrom-s` (`tau = 22`) **`498.5 ms` prove / `498.4 ms` verify** (down from `7,038 ms` / `6,952 ms`).
- **`panzk-zkvm` `sliceK` (`k = 4`, `32 B`):** `ZkSpine` `Everyday80` **`130,282 B`** (`341.3 ms` prove / `81.5 ms` verify, `146 MiB` RSS) and `Standard128` **`214,964 B`** (`324.4 ms` / `78.9 ms`), down from `1,048,690 B` / `1,179 ms` / `716 ms`.

---

## Quick Start

```sh
# 1. Build & benchmark WebAuthn passkeys (Unified Binary Spine + Circle-P256, Everyday80 & Standard128)
RUSTFLAGS='-C target-cpu=native' cargo build --locked --release -p panzk-passkey --example zk_passkey
DSIG_THREADS=32 target/release/examples/zk_passkey valid everyday80 2
DSIG_THREADS=32 target/release/examples/zk_passkey valid standard128 2

# 2. Run passkey hiding, twin-signature replay & tamper tests
cargo test --release -p panzk-passkey --test hiding

# 3. Run zkTLS, collaborative VOLEitH, zkVM & Pancake descriptor tests
cargo test --release -p panzk-zktls && cargo test --release -p panzk-voleith --test collab && cargo test --release -p panzk-zkvm && cargo test --release -p panzk-prove --test examples
```

*(To check Lean-emitted Pancake artifacts: `cd lean && lake build panzk-emit && .lake/build/bin/panzk-emit --check ../crates/panzk-prove/artifacts ../vectors/crep.sexp ../programs/*.sexp`.)*

---

## Assumptions & Scope

1. **Security tiers:** `Everyday80` targets `>= 80`-bit QROM (`[CDHZ25]` at `t = 2^40`) and `>= 128`-bit classical ROM (`32 B` digests); `Standard128` targets `128`-bit `[CDHZ25]` QROM at `t = 2^64` (`50 B` digests). `dsig-v2`'s `lean/Dsig/Crypto/CircleP256.lean` binds deployed `Everyday80` and `Standard128` `Circle-BaseFold` parameters directly into `[BCIKS20]` Thm 1.5 + `[CDHZ25]` reduction theorems (pinned verbatim by `dsig-circle-p256/tests/lean_concrete_security.rs`) and extracts `(extractR, extractS)` explicitly for `ecdsaP256Verify`.
2. **HOL4 `panSem` carrier model & upstream `.otd` axioms:** `PanSemArticleBridge` and `CompilerBridge` eliminate `PanEvaluateEquations` from exact AST/type checks on `panSem.ot.art.xz` export `[139]`, parameterized over the structural `PanSemArticleModel` carrier mapping and the 148 distinct residual upstream `.otd` axioms.
3. **Standalone `panzk-zktls` HTTP/JSON wiring:** general `.sexp` `ProgramBundle` / `WiringSpec` emission covers `panzk-zkvm` programs; `panzk-zktls`'s standalone HTTP/JSON wiring (`spine_wiring_for`) and legacy `System::wiring` remain authored and tested in Rust.
4. **Rust verifier extraction boundary:** mechanized soundness in `PanZk` and `Dsig` covers compiler lowering, `Circle-P256` group/extraction/schedule bounds, `MacLink`, and protocol RBR/QROM envelopes; full machine-checked extraction from Rust byte-level verifiers to `Sat` remains open (`docs/SEMANTIC_ZKVM.md` §7/§9).
5. **Subset limits:** Pancake loops are statically unrolled to a bound; `PanSafe` excludes globals and shared memory. `panzk-passkey` supports ES256 keys, 37-byte authenticator data, and `1 <= prefix_len < cdj_len <= 256` (no WebAuthn extensions or cross-origin assertions).

---

## Workspace Map

| Path | Role |
| --- | --- |
| `crates/panzk-passkey` | ZK WebAuthn ES256 passkey prover/verifier (`Circle-P256` + unified `GF(2^64)` Binary Spine / VOLEitH; `199 KB` `Everyday80`, `335 KB` `Standard128`) |
| `crates/panzk-zktls` | PQ zkTLS 1.3 (`ChaCha20-Poly1305` + `BLAKE3`) HTTP/JSON oracle price prover (`ZkSpine`, `Word-Spine` `IntMul130`, and `panzk-voleith`) |
| `crates/panzk-zkvm` | Semantic zkVM vertical slice, `ProgramBundle`, `app_glue`, zero-copy parser kit, `angelic_cert`, and CakeML dual-target |
| `crates/panzk-prove` | Pin-checked loader and native witness executor for Lean-emitted Pancake descriptors on `dsig-piop` |
| `crates/panzk-xorand`, `crates/panzk-voleith` | `GF(2)` SHA-256 / BLAKE3 / ChaCha20-Poly1305 circuits, `tau = 22` VOLE-in-the-head Quicksilver prover, and pair-seeded 3-custodian collaborative VOLEitH |
| `lean/PanZk/` | Verified `panLang`/`crepLang` compiler, `AngelicCert`, `Passkey/`, `Zkvm/`, `OpenTheory/`, and `HolMeta/` (`CompilerBridge`) |
| `docs/PASSKEY.md`, `docs/SEMANTIC_ZKVM.md`, `docs/VOLEITH.md` | Benchmarks, protocol details, and verification boundaries |

---

## Constellation

| Repository | Role | Live Page |
| --- | --- | --- |
| [**`dreggference`**](https://github.com/emberian/dreggference) | Solana SBF confidential inference marketplace, Dark FBA (`FBA1`) & `PTJ1` single-column fraud court | [Explorer](https://emberian.github.io/dreggference/) |
| [**`hfhss`**](https://github.com/emberian/hfhss) | Dark-PoUW blind encrypted inference, `Ext2` 3PC, smudging-free threshold decrypt & `1,072 B` `ErasureReceipt`s | [Live Verifier](https://emberian.github.io/hfhss/) |
| [**`llama-dark-pouw`**](https://github.com/emberian/llama-dark-pouw/tree/dark-pouw) | Metal & Vulkan GPU miner/runtime for `PTQ1_0` Matrix-LWE & `LPN-PoUW` over 27B ternary models | — |
| [**`dsig-v2`**](https://github.com/emberian/dsig-v2) | Lean-emitted ZK coprocessors, `Circle-P256`, unified `GF(2^64)` binary spine & Dark FBA | [Overview](https://emberian.github.io/dsig-v2/) |
| **`panzk`** *(this repo)* | Pancake semantic zkVM, ZK WebAuthn passkeys & PQ zkTLS 1.3 oracle receipts | [Overview](https://emberian.github.io/panzk/) |
| [**`qsag`**](https://github.com/emberian/qsag) | PQ threshold signing (`Cut-the-Hash`), `< 4.1 ms` Beam aggregation (`Hem` / `QSAGIVC2`) & 19-chain migration | [Overview](https://emberian.github.io/qsag/) |
| [**`keygate`**](https://github.com/emberian/keygate) | Non-possession credential broker, isolated Solana signing with spend/allowlist caps & `< 30 ms` PQ guardrails | — |
