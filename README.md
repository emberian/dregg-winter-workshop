# `panzk` — Semantic zkVM for Pancake & Zero-Knowledge WebAuthn Passkeys

[![GitHub Pages](https://img.shields.io/badge/Overview_Page-emberian.github.io%2Fpanzk-34d399?style=flat-square)](https://emberian.github.io/panzk/)
[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-a78bfa?style=flat-square)](LICENSE-APACHE)

> **Interactive overview & Passkey proof-byte explorer:** [emberian.github.io/panzk](https://emberian.github.io/panzk/)

`panzk` is a **semantic zkVM** (`MIT OR Apache-2.0`) whose instruction set is the semantics of [Pancake](https://cakeml.org/)—CakeML's low-level systems language—compiled directly to Lean-verified [`dsig-v2`](https://github.com/emberian/dsig-v2) descriptors, together with a sub-500 KB **zero-knowledge WebAuthn ES256 passkey verifier** (`panzk-passkey`), verified **angelic `@witness` certificates** (`u256`, `@farkas_cert`, `@merkle_verify` in `panzk-zkvm`), and a post-quantum **zkTLS 1.3 oracle price receipt prover** (`panzk-zktls`).

---

## Why `panzk` exists

1. **Emulating a RISC-V or MIPS CPU inside a ZK circuit wastes orders of magnitude of constraints on fetch/decode/register-file overhead.** `panzk` has no program counter, no fetch table, and no emulated register file: a Pancake (`panLang`/`crepLang`) function lowers directly to an RVSDG region (`γ` conditionals, `θ` bounded loops, first-class `O(1)` Twist RAM ports) and runs crypto/parsers (SHA-256, BLAKE3, ChaCha20-Poly1305, P-256 ECDSA, JSON/HTTP/COSE decoding) as coprocessors over **one shared committed bit table**.
2. **Wallet & account-abstraction passkeys leak device public keys and raw WebAuthn payloads.** `panzk-passkey` proves in zero knowledge that a valid ES256 WebAuthn assertion for a public challenge and origin was signed by the credential behind a public key commitment—hiding the credential public key, signature, authenticator data, and client data JSON—in **`444 KB` (`faest-128s`) / `492 KB` (`qrom-s`, 400-bit Merkle + 128-bit QROM)** and **`7.3–7.9 s` prove** on 32 threads.

---

## What actually ships today

### 1. Sub-500 KB Zero-Knowledge WebAuthn Passkey Verifier (`panzk-passkey`)
- **Dual-domain hybrid architecture (`dsig-v2 @ 0e813d5`)**:
  - **Binary half (VOLE-in-the-head + Quicksilver, `panzk-voleith`)**: deduplicates redundant SHA-256, suffix-DFA, and program load-response input wires before constant propagation (`vole.rs`) and proves Pancake glue, three SHA-256 hashes (`23,296` AND rows/block via `panzk-xorand`), RP ID hash, flags, counter, key commitment, ES256 COSE encoding, WebAuthn prefix, and a suffix JSON automaton (`37`-byte authenticator data, `1 ≤ prefix_len < cdj_len ≤ 256`), with `qrom-s` tightened to `tau = 14` (`199,235 B` VOLE at `≥ 128`-bit QROM).
  - **Prime-field half (Unified Hiding WHIR Round-0 + `Ring71`/OuterLab Tail)**: proves NIST P-256 ECDSA over the committed key coordinates and signed digest via a unified linked sumcheck with `ec_collapse`/`fk_collapse` evaluation collapsing (`397,320 B` → `10,523 B`), 61-bit/305-bit packing, and a hybrid 3-commitment hiding WHIR Round-0 (400-bit / 50 B Merkle digests) + `Ring71`/Outer-Committed `LaBRADOR` tail (`292.1–294.2 KB` total P-256).
  - **Cross-domain binding & strict codec**: both halves commit the same 768 interface bits and three random masks concurrently, checking three 128-bit masked MACs derived after the VOLE commitment closes (`MacLink.lean`, `JointWhirP256.lean`, `ZkPasskeySound.lean`). `ZkPasskeyProof::to_bytes`/`from_bytes` enforce canonical wire framing (`vole || macs || p256`) and reject legacy split-batch `batch_rem_commit` dual-encoding malleability; `crates/panzk-passkey/tests/hiding.rs` verifies `0` distinguisher hits plus tampered MACs, spliced halves, missing phase-two openings, tampered PoW nonces, tampered `Ring71` tail / `ec_collapse` / `fk_collapse` claims, and statement tampering.

### 2. Verified Pancake → `dsig-v2` Compiler & Concrete HOL4 `panSem.ot.art` Bridge (`lean/PanZk/Compile/`, `lean/PanZk/HolMeta/`, `articles/pancake/`, `panzk-prove`)
- Compiles `panLang` and `crepLang` via `lowerPanToRegion` and `dsig-v2`'s proved `compileRegion` into canonical dCBOR descriptors (`16–512` rows, `11–270` gates, plus two 256-row byte/nibble lookup tables on the word backend), with per-loop tight bounds (`Region.theta`), parameterized entries, acyclic internal calls (`CallInline`), subword memory (`LoadByte`/`StoreByte`/`Load32`/`Store32`), and `O(1)` Twist RAM ports (`TwistRam`).
- **`pan_sound_strong`**: for any program passing the decidable static check `PanSafe` (`panSafeB`, executed by `panzk-emit`), a satisfiable descriptor proves the `panLang` call executes cleanly and matches `sOut`'s return word, memory, and clock without assuming a non-failing run a priori.
- **Closed `articles/pancake/MISSING` (`min`, `bool`) & concrete `PanSemArticleBridge` (`hol_linked_article_panSem_*`)**: `articles/pancake/ORDER` now ships all **101** OpenTheory v6 articles (`MISSING` empty: kernel-verified `min.ot.art.xz` + `bool.ot.art.xz` defining all 16 non-base `HOL4.bool.*` constants and `HOL4.bool.itself` + 99 unmodified upstream HOL4/CakeML articles; `min`+`bool`+`marker`+`normalForms`+`sat` links unconditionally as `BASE` / exit `0`, and full 101-article `VLINK` open axioms drop **95.9%** from `270,967 → 11,107`). `PanSemArticleBridge.lean` (`checkPanSemEvaluateExact`, verified live by `panzk-art --check-port` on `panSem.ot.art.xz` export `[139]`, `panEvaluateEquations_of_article_export`, `linked_article_pan_evaluate_port`) eliminates the abstract `PanEvaluateEquations` hypothesis and composes in `CompilerBridge.lean` (`hol_linked_article_panSem_{entry,params,callInline,twistRam_binary,subword_twist}_sound`, alongside `hol_panSem_appGlue_witness_sound`).
- **`panzk-prove`** loads emitted descriptors strictly under their TurboSHAKE pins, executes native `< 1–6 ms` in-memory witness generation (`native_witness.rs`), and authors zero constraints in Rust.

### 3. General Lean-Emitted Semantic zkVM (`panzk-zkvm`), Angelic Certificates, & Post-Quantum zkTLS 1.3 (`panzk-zktls`)
- **General Lean-emitted `ProgramBundle` / `WiringSpec` & live CakeML dual-target (`lean/PanZk/Zkvm/ProgramBundle.lean`, `panzk-zkvm-emit`, `crates/panzk-zkvm/src/bundle.rs`)**: any `.sexp` `ZkvmProgram` with `pub`/`sec` pins, `FStmt.ite` conditionals, dynamic Twist RAM loads/stores, and `@sha256`/`@blake3` coprocessor calls emits its `.wiring`, `.gates` (verified fast `regionGatesBitFast`), `.xorand`, and `.pnk` bundle directly from Lean (`program_run_eq_runF`, `wiringSpec_sound`, `wiringSpec_xorand_sound`), loaded generically by `CompiledZkvmProgram` with zero hand-transcribed Rust register IDs. Demonstrated end-to-end with bit-exact live CakeML `Target A` (`cake --pancake --target=x64`) ↔ hiding `ZkSpine` `Target B` parity + tamper rejection on `kv_commit_blake3` (`27,652` gates, dual `@blake3`, `671 ms` prove / `115 ms` verify / `1.14 MB` ZK proof), `merkle_update_sha256` (`25,859` gates, 18 Twist RAM stores, dual 2-block `@sha256`, `769 ms` prove / `102 ms` verify / `1.14 MB` ZK proof), and `slice_k4` (`5,890` gates).
- **Verified angelic `@witness` certificates (`lean/PanZk/Compile/AngelicCert.lean`, `crates/panzk-zkvm/src/angelic_cert.rs`)**: ships Lean-verified + Rust-runnable `U256AddGlue` (`14.4 KB` `qrom-s`), `U256ModWitnessGlue` (`88.9 KB`), `FarkasCertGlue` (`15.5 KB`, overflow-guarded `y_i < 2^16` linear-infeasibility certificates), and `MerkleVerifyGlue` (depth-`D` `@blake3`/`@sha256` inclusion proofs with branchless conditional swap, `93.4 KB` at depth 4 `@blake3`).
- **Post-quantum zkTLS 1.3 oracle price prover (`crates/panzk-zktls`, `1,757 LOC`)**: composes `panzk-xorand` (`ChaCha20-Poly1305` RFC 8439 + `BLAKE3`) and `panzk-zkvm::app_glue` (zero-copy HTTP/1.1 + canonical JSON parser with unaligned barrel shifting, `\r\n\r\n` header-boundary separation, RFC 8446 §5.2 AAD + trailing `0x17`, bijective 64-hex `mint`, delimiter-bounded `price_e6` and `timestamp`) to prove TLS 1.3 oracle price quotes under committed session keys while hiding `Authorization`/`Cookie`/`X-Api-Key` headers—supporting both 128-bit QROM `ZkSpine` (`PZKTLS01` receipts: `717 ms` warm prove / `129 ms` verify / `1.09 MiB` single-record; `1.09 s` / `194 ms` / `1.18 MiB` bidirectional) and `panzk-voleith` (`faest-128s` / `qrom-s`), with `0` hiding distinguisher hits.
- **`panzk-xorand` & `panzk-voleith`**: Lean-emitted `GF(2)` SHA-256 compression (`sha256_xorand_sound`), `BLAKE3`, and `ChaCha20-Poly1305` circuits with Round-0 statement absorption, plus VOLE-in-the-head Quicksilver prover (`voleqs_sha256`).

---

## Measured Benchmarks & Formal Verification

### Zero-Knowledge WebAuthn Passkey (`132 B` `valid` vector, Linux AMD EPYC-Milan, 32 threads, `--release`, `target-cpu=native`)
Both `faest-128s` (`~444 KB`) and `qrom-s` (`~492 KB`, 400-bit Merkle + 128-bit QROM) now fit strictly under **`500,000` bytes**, with unified P-256 sumcheck + concurrent VOLE/P-256 proving reducing prove time to **`7.3–7.9 s`**:

| Build | Binary Profile | VOLE (B) | P-256 (B) | Total Proof (B) | First Prove (s) | Warm Prove (s) | Verify (ms) | Peak RSS (KiB) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Original (split WHIR) | `faest-128s` | `158,835` | `954,283–954,627` | `1,113,166–1,113,510` | `62.16` | `9.30` | `265–268` | `925,820` |
| Original (split WHIR) | `qrom-s` | `323,409` | `954,811–957,307` | `1,278,268–1,280,764` | `66.50` | `9.99` | `656–713` | `954,644` |
| Staggered (`403de4d`) | `faest-128s` | `158,835` | `787,036–789,116` | `945,919–947,999` | `11.50` | `8.80–11.22` | `255–348` | `1,712,028` |
| Staggered (`403de4d`) | `qrom-s` | `323,409` | `787,100–787,420` | `1,110,557–1,110,877` | `11.45` | `10.58–11.12` | `492–503` | `1,710,032` |
| **Current (`0e813d5`)** | **`faest-128s`** | **`151,341`** | **`292,139–294,198`** | **`443,528–445,587`** | **`7.29`** | **`7.67–7.89`** | **`352–456`** | `2,645,532` |
| **Current (`0e813d5`)** | **`qrom-s`** | **`199,235`** | **`292,636–293,145`** | **`491,919–492,428`** | **`7.87`** | **`7.41–7.59`** | **`1,718–1,976`** | `3,456,748` |

*(Trade-offs: larger Round-0 WHIR domains, the `Ring71` tail, and depth-17/18 `qrom-s` GGM trees raise peak RSS to ~2.52–3.30 GiB and `qrom-s` verification to `1.72–1.98 s`; full byte breakdown and cold setup measurements in [`docs/PASSKEY.md`](docs/PASSKEY.md).)*

### Post-Quantum `zkTLS` 1.3 (`panzk-zktls`) & Angelic Certificates (`panzk-zkvm`)
Measured on the same 32-core AMD EPYC-Milan host (`--release`, `target-cpu=native`; full tables in [`docs/SEMANTIC_ZKVM.md`](docs/SEMANTIC_ZKVM.md)):
- **`panzk-zktls` single-record TLS 1.3 (`176 B`)**: `ZkSpine` (128-bit QROM) warm **`717 ms` prove / `129 ms` verify / `1,119,778 B`**; `panzk-voleith` `qrom-s` **`870,696 B`**, `faest-128s` **`258 ms` prove / `678,922 B`** (`0` distinguisher hits).
- **`panzk-zktls` bidirectional TLS 1.3 (`128 B` req + `192 B` resp)**: `ZkSpine` (128-bit QROM) warm **`1,086 ms` prove / `194 ms` verify / `1,203,594 B`**; `panzk-voleith` `faest-128s` **`414 ms` prove / `1,192,377 B`**.
- **Angelic `@witness` certs (`qrom-s`, 128-bit QROM)**: `u256_add` (`14,444 B`, `413 ms`), `farkas_cert 6×4` (`15,547 B`, `407 ms`), `u256_mod_witness` (`88,906 B`, `838 ms`), `merkle_d4_blake3` (`93,395 B`, `750 ms`).

### Lean 4 Formal Assurance (`0 sorry`, `0 native_decide`)
- **`171` `PanZk` modules (`180` Lean files total), `3,141` theorems & lemmas, `515/515` default `lake build` jobs green, `0 sorry`, `0 native_decide`**, covering the `panLang`/`crepLang` compiler (`pan_sound_strong`, `pan_params_sound_strong`, `pan_inline_sound`, `twistRam_binary_sound`, `subword_twist_sound`), general Lean-emitted `ProgramBundle` / `WiringSpec` soundness (`ProgramBundle.lean`: `program_run_eq_runF`, `wiringSpec_sound`, `wiringSpec_xorand_sound`, `regionGatesBitFast_eq`), concrete linked-article HOL4 `panSem.ot.art` compiler bridge (`HolMeta/PanSemArticleBridge.lean` + `CompilerBridge.lean`: `checkPanSemEvaluateExact`, `linked_article_pan_evaluate_port`, `hol_linked_article_panSem_*`), angelic certificates (`AngelicCert.lean`), WebAuthn passkey composition + sub-500 KB hybrid schedule (`zk_passkey_sound`, `zk_passkey_rbr_sound_qromS`, `zk_passkey_ring71_tail_rbr_sound` at `≤ 2^-128` 400-bit Merkle QROM for `Q ≤ 2^64`), `sha256_xorand_sound`, `voleqs_sha256`, and OpenTheory kernel soundness (`HolMeta/`).

---

## Run in 3 Commands

```sh
# 1. Build & benchmark the sub-500 KB zero-knowledge WebAuthn ES256 passkey prover (faest-128s & qrom-s)
RUSTFLAGS='-C target-cpu=native' cargo build --locked --release -p panzk-passkey --example zk_passkey && target/release/examples/zk_passkey valid faest_128s 1 && target/release/examples/zk_passkey valid qrom_s 1

# 2. Run passkey hiding, twin-signature replay & splice-tamper tests
cargo test --release -p panzk-passkey --test hiding

# 3. Run PQ zkTLS oracle receipt, angelic zkVM certificate & compiled Pancake descriptor tests
cargo test --release -p panzk-zktls && cargo test --release -p panzk-zkvm && cargo test --release -p panzk-prove --test examples
```

*(To regenerate & verify Lean-emitted Pancake artifacts byte-for-byte: `cd lean && lake build panzk-emit && .lake/build/bin/panzk-emit --check ../crates/panzk-prove/artifacts ../vectors/crep.sexp ../programs/*.sexp`.)*

---

## Honest Threat Model & Open Verification Boundaries

1. **Aligned `dsig-v2` Lean & Cargo pin (`0e813d5`):** Both Rust crates and `lean/lake-manifest.json` pin `dsig-v2 @ 0e813d5` (`515/515` default `lake build` jobs green, `0 sorry`, `0 native_decide`).
2. **HOL4 `panSem` linked-article carrier model & upstream `.otd` residuals:** `articles/pancake/MISSING` is now empty (`101` articles; `min`+`bool`+`marker`+`normalForms`+`sat` links unconditionally as `BASE`/exit `0`), and `PanSemArticleBridge` + `CompilerBridge` (`hol_linked_article_panSem_*`) eliminate the abstract `PanEvaluateEquations` hypothesis directly from exact AST+type checks on `panSem.ot.art.xz` export `[139]` (`panzk-art --check-port`). What remains explicit is supplying the structural `PanSemArticleModel` carrier mapping in `linkModel (eLD Dx) V` and `Sat` of the `148` distinct residual upstream `.otd` axioms (`INFINITY_AX`, `prog_size`, `shape_size`, `exp_size`, etc.).
3. **Standalone `panzk-zktls` / `app_glue` Rust wiring:** General `.sexp` `ProgramBundle` / `WiringSpec` emission and mechanized Lean soundness (`wiringSpec_sound`, `wiringSpec_xorand_sound`) now cover arbitrary `panzk-zkvm` programs (`slice_k4`, `kv_commit_blake3`, `merkle_update_sha256`); standalone `panzk-zktls` HTTP/JSON circuit wiring (`spine_wiring_for`) and legacy `System::wiring` remain authored and falsifier-tested in Rust.
4. **End-to-end Rust verifier soundness:** `pan_sound_strong`, `zk_passkey_sound`, and `zk_passkey_ring71_tail_rbr_sound` stop at descriptor/circuit satisfiability (`Sat`) or certified parameter/RBR bounds; mechanized soundness from Rust's hiding `verify_zk`, `Ring71`/OuterLab tail verifier, and VOLE-in-the-head ROM extraction to `Sat` remains open (`docs/SEMANTIC_ZKVM.md` §7/§9, [`dsig-v2/notes/theorem-chain.md`](https://github.com/emberian/dsig-v2/blob/main/notes/theorem-chain.md)).
5. **Compiler & passkey subset limits:** Loops are statically unrolled to a bound; `PanSafe` excludes globals and shared memory. `panzk-passkey` supports ES256 keys, 37-byte authenticator data, and `1 ≤ prefix_len < cdj_len ≤ 256` (no WebAuthn extensions or cross-origin assertions).

---

## Workspace Map

| Path | Role |
| --- | --- |
| `crates/panzk-passkey` | Sub-500 KB ZK WebAuthn ES256 passkey prover/verifier (`444 KB` `faest-128s`, `492 KB` `qrom-s`) |
| `crates/panzk-zktls` | Post-quantum zkTLS 1.3 (`ChaCha20-Poly1305` + `BLAKE3`) HTTP/JSON oracle price receipt prover (`1,757 LOC`) |
| `crates/panzk-zkvm` | Semantic zkVM vertical slice, `app_glue`, verified `angelic_cert` (`u256`/`Farkas`/`Merkle`), and CakeML dual-target |
| `crates/panzk-prove` | Pin-checked loader + native witness executor for Lean-emitted Pancake descriptors on `dsig-piop` |
| `crates/panzk-xorand`, `crates/panzk-voleith` | `GF(2)` SHA-256 / BLAKE3 / ChaCha20-Poly1305 circuits & VOLE-in-the-head Quicksilver prover |
| `lean/PanZk/` | Verified `panLang`/`crepLang` compiler, `AngelicCert`, `Passkey/`, `Zkvm/`, `OpenTheory/`, and `HolMeta/` (`CompilerBridge`, `0 sorry`) |
| `docs/PASSKEY.md`, `docs/SEMANTIC_ZKVM.md`, `docs/VOLEITH.md` | Full measurements, theorem status tables, and protocol specifications |

---

## Constellation

| Repository | Role | Live Page |
| --- | --- | --- |
| [**`dreggference`**](https://github.com/emberian/dreggference) | Solana SBF confidential inference marketplace, Dark FBA (`FBA1`) & `PTJ1` single-column fraud court | [Explorer](https://emberian.github.io/dreggference/) |
| [**`hfhss`**](https://github.com/emberian/hfhss) | Dark-PoUW blind encrypted inference, `Ext2` 3PC, smudging-free threshold decrypt & `1,072 B` `ErasureReceipt`s | [Live Verifier](https://emberian.github.io/hfhss/) |
| [**`llama-dark-pouw`**](https://github.com/emberian/llama-dark-pouw/tree/dark-pouw) | Metal & Vulkan GPU miner/runtime for `PTQ1_0` Matrix-LWE & `LPN-PoUW` over 27B ternary models | — |
| [**`dsig-v2`**](https://github.com/emberian/dsig-v2) | Law #1 Lean-emitted ZK coprocessors, shared bit-table spine & 3-custodian `Ext5` Dark FBA | [Overview](https://emberian.github.io/dsig-v2/) |
| **`panzk`** *(this repo)* | Pancake semantic zkVM, `< 500 KB` ZK WebAuthn passkeys & PQ zkTLS 1.3 oracle receipts | [Overview](https://emberian.github.io/panzk/) |
| [**`qsag`**](https://github.com/emberian/qsag) | PQ threshold signing (`Cut-the-Hash`), `< 4.1 ms` Beam aggregation (`Hem` / `QSAGIVC2`) & 19-chain migration | [Overview](https://emberian.github.io/qsag/) |
| [**`keygate`**](https://github.com/emberian/keygate) | Non-possession credential broker, isolated Solana signing with spend/allowlist caps & `< 30 ms` PQ guardrails | — |

## License

Dual-licensed under [Apache-2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT).
