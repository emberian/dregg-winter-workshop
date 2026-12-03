# panzk

[![Overview Page](https://img.shields.io/badge/Overview_Page-emberian.github.io%2Fpanzk-34d399?style=flat-square)](https://emberian.github.io/panzk/)
[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-a78bfa?style=flat-square)](LICENSE-APACHE)

Semantic zkVM for [Pancake](https://cakeml.org/) (CakeML's low-level systems language) compiled to Lean-verified [`dsig-v2`](https://github.com/emberian/dsig-v2) descriptors, paired with a native `Circle-P256` + `GF(2^64)` zero-knowledge WebAuthn ES256 passkey verifier (`panzk-passkey`), verified angelic `@witness` certificates (`panzk-zkvm`), and a post-quantum zkTLS 1.3 oracle price prover (`panzk-zktls`). Instead of emulating a CPU fetch/decode loop, Pancake programs lower directly to RVSDG regions with `O(1)` Twist RAM ports and attach cryptography and parsers as coprocessors over a shared committed bit table.

- **Overview & passkey byte explorer:** [emberian.github.io/panzk](https://emberian.github.io/panzk/)
- **Passkey specification & breakdowns:** [`docs/PASSKEY.md`](docs/PASSKEY.md)
- **Semantic zkVM, zkTLS & theorem inventory:** [`docs/SEMANTIC_ZKVM.md`](docs/SEMANTIC_ZKVM.md)
- **VOLE-in-the-head protocol notes:** [`docs/VOLEITH.md`](docs/VOLEITH.md)

All shipped proof paths expose **`Everyday80`** (`>= 80`-bit QROM / `>= 128`-bit classical, default) and **`Standard128`** (`>= 128`-bit QROM reference).

## Constructions

### Zero-Knowledge WebAuthn Passkeys (`panzk-passkey`)
Proves that a valid ES256 WebAuthn assertion for a public challenge and origin matches a committed credential key while hiding the public key, signature, authenticator data, and client data JSON:
- **Native `Circle-P256` half (`dsig-circle-p256`):** Uses `v_2(p_256 + 1) = 96` over `C(F_{p_256})` for twin-coset DIF Circle-FFT, depth-9 zero-knowledge Quad-GKR for `e·G + r·Q - s·R = O` (complete projective formulas, canonical `< p_256`/`< n` range trees, no mod-`n` inversion), multiplicative 3-rep `GF(2^128)` `MacLink` (no Phase-2 commitment), and 1-round Interleaved Hiding Circle-BaseFold (`82.0 KB` `Everyday80` / `169.4–170.0 KB` `Standard128`).
- **Unified `GF(2^64)` Binary Spine (default, `ZKP2`) or `panzk-voleith` (`ZKV2`):** The default spine commits wire-deduplicated Pancake glue, three SHA-256 compressions, and the `clientDataJSON` DFA inside one Frigo–shelat (`ePrint 2026/2770`) `ZK-Ligero(GF2^64)` Merkle tree (`rho = 1/8`), giving **`198.9–199.7 KB`** (`Everyday80`) and **`335.0–337.3 KB`** (`Standard128`) total proofs in **`514–599 ms`** (`264–307 MiB` RSS). VOLEitH mode pairs `everyday-80` (`tau = 16`), `qrom-s` (`tau = 22`), or `faest-128s` with `CircleEcdsaLinked`. Both halves commit `(qx, qy, e)` and three 128-bit masks concurrently, bind the binary commitment root into `Circle-P256`, and check three masked `GF(2^128)` MACs while rejecting profile downgrades, spliced halves, and codec malleability.

#### One tap: channel key, `DRGSNAP1` snapshot vault, `DRGDEL01` bundle & Devnet inspector (`panzk-passkey-wasm`, `docs/studio.js`)
One `navigator.credentials.get` carries the `prf` extension and a delegation challenge, `SHA-256("DRGCHN/PASSKEY-DELEGATE/v1" || pk_chan || epoch)`. From that single assertion (`PanZk.Passkey.Delegation`, `0 sorry`, `0 native_decide`) the page gets:
- a deterministic 32-byte `prf` secret that never leaves the device and follows the passkey across devices through the platform keychain, with no seed phrase. HKDF-SHA256 derives domain-separated `vault_key`, `wrap_key`, and `kv_index_key`, sealing versioned **`DRGSNAP1` Encrypted Session Snapshots** (monotonic `DRGCHN01` `(channel_pda, seq, cum_fee)` recovery checkpoint + private `Q8.7` residual-steering vector + blinded `HMAC-SHA256` conversation-prefix KV index);
- a monotonic `DRGCHN/STATE/v1` voucher signer: strict Ed25519 over the `127 B` channel state expected by `dreggference` (`Dn9oFTTPeNFbHBmgBUZPr97NPVv3XkcfAFrKPUN9u3En` on Solana Devnet) and `keygate` (`TAG_SIGN_CHANNEL_STATE = 4`), refusing sequence rollback on recovery across browsers/devices;
- the `Everyday80` (`~194 KB`) or `Standard128` (`~328 KB`) zero-knowledge proof packaged in a verifiable **`DRGDEL01` `DelegationBundle`** (hiding `credentialId` and `prf`), paired with a read-only live Solana Devnet `DRGCHN01` / `DRGMODL2` inspector in `docs/`.

The channel key is generated for the epoch before the tap, because its public key must be inside the tap's own challenge; a key derived from the same tap's `prf` could not be. After the tap it is wrapped under the `prf`-derived key, so a returning tap recovers it and the vault. All of it runs in the worker's wasm module; the page handles only public keys, signatures and sealed blobs.

### Post-Quantum `zkTLS` 1.3 & Collaborative VOLEitH (`panzk-zktls`, `panzk-voleith`, `panzk-xorand`)
Proves TLS 1.3 `ChaCha20-Poly1305` HTTP/1.1 + JSON oracle price quotes under committed session keys while hiding `Authorization`/`Cookie`/`X-Api-Key` headers across three backends:
- **`ZkSpine` (`PZKTLS01`):** `XorAndZkCo` + `WiringZk` over `GF(2^64)` `ZK-Ligero` (`142.1 KB` `Everyday80` / `205.7 KB` `Standard128` single-record; `190.0 KB` / `261.8 KB` bidirectional).
- **`Word-Spine` (`WordAndZkCo` + `IntMul130`):** 64-bit word ChaCha20 + `GF(2^320)^*` `IntMul130` Poly1305 (collapsing `28,788` AND rows per Poly1305 block to `1` slot): **`142.7 KB`** `Everyday80` / **`192.5 KB`** `Standard128` in **`304–307 ms`** prove and **`102–118 ms`** verify (`176 B` record).
- **`panzk-voleith` & 3-custodian collaborative VOLEitH (`collab.rs`):** `qrom-s` (`tau = 22`, `61,440` GGM leaves) proves/verifies single-record `zkTLS` in `310 ms / 297 ms`; `collab.rs` adds pair-seeded 3-custodian collaborative VOLEitH with identifiable abort before `Msg3` release to prevent selective-failure leakage.

### General Lean-Emitted Semantic zkVM, Zero-Copy Parsers & CakeML Dual-Target (`panzk-zkvm`)
- **General `.sexp` `ProgramBundle` & `WiringSpec` (`lean/PanZk/Zkvm/ProgramBundle.lean`, `panzk-zkvm-emit`, `crates/panzk-zkvm/src/bundle.rs`):** Any `.sexp` `ZkvmProgram` with `pub`/`sec` pins, `FStmt.ite` conditionals, dynamic Twist RAM, and `@sha256`/`@blake3` calls emits `.wiring`, `.gates` (verified `regionGatesBitFast`), `.xorand`, and `.pnk` directly from Lean (`program_run_eq_runF`, `wiringSpec_sound`, `wiringSpec_xorand_sound`), loaded generically by `CompiledZkvmProgram`.
- **CakeML `Target A` ↔ `Target B` parity:** Verified bit-for-bit between native CakeML x64 compilation (`cake --pancake --target=x64` with `ffisha256`/`ffiblake3`) and hiding `ZkSpine` proving across `kv_commit_blake3`, `merkle_update_sha256`, and `slice_k4`.
- **3-primitive zero-copy parser kit (`lean/PanZk/Zkvm/ZeroCopyParser.lean`, `crates/panzk-zkvm/src/zero_copy_parser.rs`):** `SliceView` (`O(1)` unaligned subword reads via 2 aligned `u64` words, with live `SliceViewGlue` ZK proofs), `BijectiveTlv` (ASN.1 DER, dCBOR, TLS 1.3 angelic skeleton with explicit extractor), and `ShoutDfa` (char-2 exact 1-hotness guard).
- **Angelic `@witness` certificates (`lean/PanZk/Compile/AngelicCert.lean`, `crates/panzk-zkvm/src/angelic_cert.rs`):** `U256AddGlue`, `U256ModWitnessGlue`, `FarkasCertGlue`, and `MerkleVerifyGlue`.

### Verified Pancake Compiler & Concrete HOL4 `panSem.ot.art` Bridge (`lean/PanZk/`, `articles/pancake/`, `panzk-prove`)
Lowers `panLang` and `crepLang` (`lowerPanToRegion`) to canonical dCBOR `dsig-v2` descriptors supporting bounded loops (`Region.theta`), parameterized entries, acyclic calls (`CallInline`), subword memory, and `O(1)` Twist RAM; `pan_sound_strong` establishes clean execution and return/memory/clock agreement for programs passing the decidable `PanSafe` check. `articles/pancake/ORDER` bundles all **101** OpenTheory v6 articles (`min.ot.art.xz`, `bool.ot.art.xz`, and 99 upstream HOL4/CakeML articles), linked directly to `panSem.ot.art.xz` export `[139]` via `PanSemArticleBridge.lean` (`checkPanSemEvaluateExact`, `panzk-art --check-port`, `hol_linked_article_panSem_*`) and `CompilerBridge.lean`. `panzk-prove` loads descriptors under TurboSHAKE pins with `< 1–6 ms` native witness generation (`native_witness.rs`).

## Measured Benchmarks

Measured on 32-core AMD EPYC Milan (`--release`, `target-cpu=native`); full tables in [`docs/PASSKEY.md`](docs/PASSKEY.md) and [`docs/SEMANTIC_ZKVM.md`](docs/SEMANTIC_ZKVM.md).

| Workload & Backend | Profile | Proof Size | Warm Prove | Verify | Peak RSS |
| --- | --- | ---: | ---: | ---: | ---: |
| WebAuthn passkey: Binary Spine + `Circle-P256` | `Everyday80` (default) | **`198.9–199.7 KB`** (`117 + 82 KB`) | **`513.6 ms`** | **`129.5 ms`** | `264 MiB` |
| WebAuthn passkey: Binary Spine + `Circle-P256` | `Standard128` (`QROM-128`) | **`335.0–337.3 KB`** (`166 + 170 KB`) | **`599.0 ms`** | **`191.7–197.7 ms`** | `307 MiB` |
| WebAuthn passkey: Binary Spine + `Circle-P256`, **in the browser** (`wasm32 +simd128`, one worker thread) | `Everyday80` / `Standard128` | **`193.5 KB`** / **`328 KB`** (`135 B` `clientDataJSON`) | **`3.8–3.9 s`** / **`4.8–4.9 s`** | **`0.68 s`** / **`0.81 s`** | — |
| WebAuthn passkey: `panzk-voleith` + `Circle-P256` | `everyday-80` / `qrom-s` (`tau=22`) | **`304.6 KB`** / **`478.0 KB`** | **`171.1 ms`** / **`455.3 ms`** | **`122.8–167.2`** / **`222.1–250.5 ms`** | `197` / `285 MiB` |
| WebAuthn passkey: `panzk-voleith` + `Circle-P256` | `faest-128s` (classical) | **`233.2–233.9 KB`** | **`188.0 ms`** | **`141.5–154.5 ms`** | `191 MiB` |
| `panzk-zktls` single-record (`176 B`, `ZkSpine`) | `Everyday80` / `Standard128` | **`142.1 KB`** / **`205.7 KB`** | **`564.6 ms`** / **`560.1 ms`** | **`120.8 ms`** / **`121.2 ms`** | — |
| `panzk-zktls` single-record (`176 B`, `Word-Spine`) | `Everyday80` / `Standard128` | **`142.7 KB`** / **`192.5 KB`** | **`304.1 ms`** / **`306.6 ms`** | **`101.7 ms`** / **`118.1 ms`** | — |
| `panzk-zktls` bidirectional (`128 + 192 B`, `ZkSpine`) | `Everyday80` / `Standard128` | **`190.0 KB`** / **`261.8 KB`** | **`869.6 ms`** / **`874.5 ms`** | **`206.1 ms`** / **`201.4 ms`** | — |
| `panzk-zktls` `panzk-voleith` (`qrom-s`, `tau=22`) | Single / Bidirectional | — | **`310.4 ms`** / **`498.5 ms`** | **`296.5 ms`** / **`498.4 ms`** | — |
| `panzk-zkvm` `sliceK` (`k = 4`, `32 B`, `ZkSpine`) | `Everyday80` / `Standard128` | **`130.3 KB`** / **`215.0 KB`** | **`341.3 ms`** / **`324.4 ms`** | **`81.5 ms`** / **`78.9 ms`** | `146 MiB` |

Standalone `dsig-circle-p256` ECDSA (no `MacLink`) measures `69,843 B` (`123.3 ms` prove / `25.7 ms` verify) at `Everyday80` and `130,929 B` (`193.9 ms` / `47.5 ms`) at `Standard128` (`124 MiB` RSS) on the same host. Lean 4 proofs in [`lean/PanZk/`](lean/PanZk/) cover Pancake compiler soundness, `ProgramBundle`/`WiringSpec`, `ZeroCopyParser`, `AngelicCert`, `PanSemArticleBridge`/`CompilerBridge`, WebAuthn passkey composition, `sha256_xorand_sound`, and OpenTheory kernel soundness.

## Run Locally

```sh
# 1. Build & benchmark WebAuthn passkeys (Unified Binary Spine + Circle-P256, Everyday80 & Standard128)
RUSTFLAGS='-C target-cpu=native' cargo build --locked --release -p panzk-passkey --example zk_passkey && target/release/examples/zk_passkey valid everyday80 2 && target/release/examples/zk_passkey valid standard128 2

# 2. Run passkey hiding, twin-signature replay & splice-tamper tests
cargo test --release -p panzk-passkey --test hiding

# 3. Run zkTLS, collaborative VOLEitH, zkVM & compiled Pancake descriptor tests
cargo test --release -p panzk-zktls && cargo test --release -p panzk-voleith --test collab && cargo test --release -p panzk-zkvm && cargo test --release -p panzk-prove --test examples

# 4. Prove a live browser passkey in WebAssembly and run the one-tap flow (headless Chromium + a virtual CTAP2 authenticator
#    with the `prf` extension, served from 127.0.0.1). PLAYWRIGHT_PATH is a directory holding node_modules/playwright.
scripts/build_passkey_wasm.sh && PLAYWRIGHT_PATH=/path/to/playwright-install RUNS=3 node validation/passkey_wasm_playwright.mjs both

# 5. Channel signer, vault and HKDF vectors
cargo test --release -p panzk-passkey-wasm --test chan
```

To verify Lean-emitted Pancake artifacts byte-for-byte: `(cd lean && lake build panzk-emit && .lake/build/bin/panzk-emit --check ../crates/panzk-prove/artifacts ../vectors/crep.sexp ../programs/*.sexp)`.

## Workspace Map

| Path | Role |
| --- | --- |
| `crates/panzk-passkey/` | Zero-knowledge WebAuthn ES256 passkey prover/verifier (`Circle-P256` + unified `GF(2^64)` Binary Spine / VOLEitH) |
| `crates/panzk-zktls/` | Post-quantum zkTLS 1.3 (`ChaCha20-Poly1305` + `BLAKE3`) HTTP/JSON oracle price prover (`ZkSpine`, `Word-Spine`, `panzk-voleith`) |
| `crates/panzk-zkvm/` | Semantic zkVM `ProgramBundle`/`WiringSpec`, `zero_copy_parser`, `app_glue`, `angelic_cert`, and CakeML `Target A`/`Target B` harness |
| `crates/panzk-prove/` | Pin-checked loader and native witness executor for Lean-emitted Pancake descriptors on `dsig-piop` |
| `crates/panzk-xorand/`, `crates/panzk-voleith/` | `GF(2)` SHA-256 / BLAKE3 / ChaCha20-Poly1305 circuits, `tau = 22` VOLEitH Quicksilver prover, and 3-custodian `collab.rs` |
| `lean/PanZk/`, `articles/pancake/` | Verified Pancake compiler, `ProgramBundle`, `ZeroCopyParser`, `AngelicCert`, `Passkey/`, `OpenTheory/`, `HolMeta/` (`PanSemArticleBridge`), and 101 OpenTheory articles |
| `docs/` | GitHub Pages overview (`docs/index.html`), `PASSKEY.md`, `SEMANTIC_ZKVM.md`, and `VOLEITH.md` |

## Assumptions & Scope

- **Security tiers:** `Everyday80` targets `>= 80`-bit `[CDHZ25]` QROM at `t = 2^40` and `>= 128`-bit classical ROM (`32 B` Merkle digests); `Standard128` targets `128`-bit `[CDHZ25]` QROM at `t = 2^64` (`50 B` digests). `dsig-v2`'s `CircleP256.lean` pins deployed `Circle-BaseFold` parameters directly into `[BCIKS20]` Thm 1.5 + `[CDHZ25]` theorems and explicit `(extractR, extractS)` extractors.
- **HOL4 `panSem` carrier model & upstream `.otd` axioms:** `PanSemArticleBridge` and `CompilerBridge` eliminate `PanEvaluateEquations` from exact AST/type checks on `panSem.ot.art.xz` export `[139]`, parameterized over the structural `PanSemArticleModel` carrier mapping and the `148` distinct residual upstream `.otd` axioms (`INFINITY_AX`, `prog_size`, `shape_size`, `exp_size`, etc.).
- **Standalone `panzk-zktls` HTTP/JSON wiring:** General `.sexp` `ProgramBundle`/`WiringSpec` emission covers `panzk-zkvm` programs; `panzk-zktls`'s standalone HTTP/JSON wiring (`spine_wiring_for`) and legacy `System::wiring` remain authored and tested in Rust.
- **Rust verifier extraction boundary:** Mechanized proofs in `PanZk` and `Dsig` cover compiler lowering, `Circle-P256` extraction/schedule bounds, `MacLink`, and protocol RBR/QROM envelopes; end-to-end extraction from byte-level Rust verifiers to `Sat` remains open ([`docs/SEMANTIC_ZKVM.md`](docs/SEMANTIC_ZKVM.md)).
- **Language & passkey subsets:** Pancake loops unroll statically to a bound and `PanSafe` excludes globals and shared memory. `panzk-passkey` covers ES256 keys, 37-byte authenticator data, and `1 <= prefix_len < cdj_len <= 512` (real macOS, iOS, Android and Chrome assertions run 135–450 bytes; no WebAuthn extensions or cross-origin assertions).

## Sibling Repositories

| Repository | Role | Live Page |
| --- | --- | --- |
| [**`dreggference`**](https://github.com/emberian/dreggference) | Solana SBF confidential AI inference channels (DRGCHN01) & PTJ1 single-column fraud court | [Explorer](https://emberian.github.io/dreggference/) |
| [**`hfhss`**](https://github.com/emberian/hfhss) | `StreamReinsPIRe-PTQ1`, `Dark-PoUW` / `LPN-PoUW`, `Ext2` 3PC, VDPF splines, `C127` GLU, and `ErasureReceipt`s | [Live Verifier](https://emberian.github.io/hfhss/) |
| [**`llama-dark-pouw`**](https://github.com/emberian/llama-dark-pouw/tree/dark-pouw) | Metal & Vulkan GPU miner/runtime for `PTQ1_0` Matrix-LWE, `LPN-PoUW`, and zero-custodian RLWE over 27B ternary models | — |
| [**`dsig-v2`**](https://github.com/emberian/dsig-v2) | Native `Circle-P256`, `GF(2^64)` binary spine, `WRegion`/Law #1 coprocessors, `Radix8-Ajtai`/`TTRP-PikkuFold`, and Shielded Dark FBA | [Overview](https://emberian.github.io/dsig-v2/) |
| **`panzk`** *(this repo)* | Pancake semantic zkVM, `Circle-P256` + `GF(2^64)` passkeys, `zkTLS` receipts, and zero-copy parsers | [Overview](https://emberian.github.io/panzk/) |
| [**`qsag`**](https://github.com/emberian/qsag) | Native `sol_keccak256` Solana PQ treasury, `Cut-the-Hash` signing, Beam `Hem` / `QSAGIVC2`, and 19-chain migration | [Overview](https://emberian.github.io/qsag/) |
| [**`keygate`**](https://github.com/emberian/keygate) | Non-possession credential broker, policy-gated Solana & channel signing, and PQ output guardrails | — |
| [**`zkml-research`**](https://github.com/emberian/zkml-research) | Open research notes, measurements, and verdicts on verifiable ML and encrypted inference | [Index](https://emberian.github.io/zkml-research/) |
| [**`aikwua`**](https://github.com/emberian/aikwua) | Survey and hiding PQ telemetry-chain proof demo for verifying AI datacenter compute | — |

## License

Dual-licensed under [Apache-2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT).
