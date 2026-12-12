# panzk

[![Overview Page](https://img.shields.io/badge/Overview_Page-emberian.github.io%2Fpanzk-34d399?style=flat-square)](https://emberian.github.io/panzk/)
[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-a78bfa?style=flat-square)](LICENSE-APACHE)

Semantic zkVM for [Pancake](https://cakeml.org/) (CakeML's low-level systems language) compiled to Lean-verified [`dsig-v2`](https://github.com/emberian/dsig-v2) descriptors, paired with a native `Circle-P256` + `GF(2^64)` zero-knowledge WebAuthn ES256 passkey verifier (`panzk-passkey`), verified angelic `@witness` certificates (`panzk-zkvm`), and a post-quantum zkTLS 1.3 oracle price prover (`panzk-zktls`). Instead of emulating a CPU fetch/decode loop, Pancake programs lower directly to RVSDG regions with `O(1)` Twist RAM ports and attach cryptography and parsers as coprocessors over a shared committed bit table.

- **Overview & passkey byte explorer:** [emberian.github.io/panzk](https://emberian.github.io/panzk/)
- **Passkey specification & breakdowns:** [`docs/PASSKEY.md`](docs/PASSKEY.md)
- **Semantic zkVM, zkTLS & theorem inventory:** [`docs/SEMANTIC_ZKVM.md`](docs/SEMANTIC_ZKVM.md)
- **VOLE-in-the-head protocol notes:** [`docs/VOLEITH.md`](docs/VOLEITH.md)

All shipped proof paths expose **`Standard128`** (`>= 128`-bit QROM, the default of the passkey and zkTLS `prove`/`verify` entry points) and **`Everyday80`** (`>= 80`-bit QROM / `>= 128`-bit classical, opt-in by name through `*_everyday80`).

## Constructions

### Zero-Knowledge WebAuthn Passkeys (`panzk-passkey`)
Proves that a valid ES256 WebAuthn assertion for a public challenge and origin matches a committed credential key while hiding the public key, signature, authenticator data, and client data JSON:
- **Native `Circle-P256` half (`dsig-circle-p256`):** Uses `v_2(p_256 + 1) = 96` over `C(F_{p_256})` for twin-coset DIF Circle-FFT, depth-9 zero-knowledge Quad-GKR for `e·G + r·Q - s·R = O` (complete projective formulas, canonical `< p_256`/`< n` range trees, no mod-`n` inversion), multiplicative 3-rep `GF(2^128)` `MacLink` (no Phase-2 commitment), and 1-round Interleaved Hiding Circle-BaseFold (`82.0 KB` `Everyday80` / `169.4–170.0 KB` `Standard128`).
- **Unified `GF(2^64)` Binary Spine (`ZKP2`, the only binary-half engine):** The spine commits wire-deduplicated Pancake glue, three SHA-256 compressions, and the `clientDataJSON` DFA inside one Frigo–shelat (`ePrint 2026/2770`) `ZK-Ligero(GF2^64)` Merkle tree (`rho = 1/8`), giving **`198.9–199.7 KB`** (`Everyday80`) and **`335.0–337.3 KB`** (`Standard128`) total proofs in **`514–599 ms`** (`264–307 MiB` RSS). The `Standard128` total is over the 300 KiB budget (`STANDARD128_PROOF_BUDGET_BYTES`) by 27.2–29.4 KiB; `tests/proof_budget.rs` holds it to a ceiling and carries the budget as an ignored test. Both halves commit `(qx, qy, e)` and three 128-bit masks concurrently, bind the binary commitment root into `Circle-P256`, and check three masked `GF(2^128)` MACs while rejecting profile downgrades, spliced halves, and codec malleability.

#### One tap: `DRGTAB01` PayWord emitter, `DRGSNAP1` snapshot vault, `DRGDEL02` bundle & Devnet inspector (`panzk-passkey-wasm`, `docs/studio.js`)
One `navigator.credentials.get` carries the `prf` extension and a channel-scoped delegation challenge, `SHA-256("DRGCHN/PASSKEY-DELEGATE/v2" || pk_chan || epoch || channel_id || spend_cap || expiry_epoch)`. From that single assertion (`PanZk.Passkey.Delegation`, `0 sorry`, `0 native_decide`) the page gets:
- a deterministic 32-byte `prf` secret that never leaves the device and follows the passkey across devices through the platform keychain, with no seed phrase. HKDF-SHA256 derives domain-separated `vault_key`, `wrap_key`, `kv_index_key`, and `latch_key`, sealing versioned **`DRGSNAP1` Encrypted Session Snapshots** (monotonic `DRGTAB01` `(tab_id, allowance_id, chain_id, pay_root, max_ticks, tick, unit_price, preimage)` recovery checkpoints + private `Q8.7` residual-steering vector + blinded `HMAC-SHA256` conversation-prefix KV index);
- a monotonic `DRGTAB01` (`dregg-tab` `DTIK0001` / `DVCH0001`) post-quantum PayWord tick emitter: derives per-tab PayWord seeds via `HKDF-SHA256(tab_id, sk_chan, "DRGTAB/PAYSEED/v1" || chain_id)` inside WASM linear memory and releases the exact `108 B` Keccak-256 hash-chain frames expected by `dreggference` (`Dn9oFTTPeNFbHBmgBUZPr97NPVv3XkcfAFrKPUN9u3En` on Solana Devnet) and `keygate` (`TAG_RELEASE_TAB_TICK = 4`), refusing tick rollback on recovery across browsers/devices;
- the `Everyday80` (`~194 KB`) or `Standard128` (`~328 KB`) zero-knowledge proof packaged in a verifiable **`DRGDEL02` `DelegationBundle`** (hiding `credentialId` and `prf`, with optional `184 B` `TabVoucherBinding` attachment), paired with a read-only live Solana Devnet `DRGTAB01` / `DRGMODL2` inspector in `docs/`.

The channel key is generated for the epoch before the tap, because its public key must be inside the tap's own challenge; a key derived from the same tap's `prf` could not be. After the tap it is wrapped under the `prf`-derived key, so a returning tap recovers it and the vault. All of it runs in the worker's wasm module; the page handles only public keys, signatures and sealed blobs.

### Post-Quantum `zkTLS` 1.3 Oracle Receipts (`panzk-zktls`)
Proves statements about TLS 1.3 `ChaCha20-Poly1305` records on one prover, the Lean-emitted word spine (`WordAndZkCo` 64-bit ChaCha20 + `GF(2^320)^*` `IntMul130` Poly1305, gadgets from `PanZk.ZkTls.ChaChaPolyEmit` pinned by SHA-256): **`142.7 KB`** `Everyday80` / **`192.5 KB`** `Standard128` in **`304–307 ms`** prove and **`102–118 ms`** verify for a `176 B` record.

A proof about a record alone does not say who produced it: TLS 1.3 record keys are symmetric and the client holds them. An oracle receipt (`provenance::NotarizedOracleReceipt`) therefore has two halves:
- **Provenance.** A co-signing proxy relays the connection without holding a session key and signs, with `ML-DSA-44`, the server name from `ClientHello`, a timestamp, the record sequence number and the digest of the server record. The proxy's key hash, the server name, the timestamp and the signed transcript digest are bound into the proof's statement; the verifier accepts only the pinned key, the pinned server name and a timestamp inside its window.
- **Framing.** The response's header window is public, and the verifier checks it: exactly `HTTP/1.1 200 OK`, one `\r\n\r\n` boundary, no `Transfer-Encoding` in any case, exactly one canonical `Content-Length` equal to the rest of the record, and the `ApplicationData` content type `0x17` as the last plaintext byte. The key and the body outside the attested slice stay hidden.

`panzk-zkvm`'s `ZkTlsOracleCaveat` pins those terms for a `BushelHost` caveat, and `lean/PanZk/Bushel/ZkTlsProvenance.lean` states what an accepted discharge proves. Not covered: which request the response answers (the request record is outside the statement), and a threshold of proxies.

`panzk-voleith` (`qrom-s`, `tau = 22`) and its pair-seeded 3-custodian `collab.rs` remain for `panzk-zkvm`'s `app_glue` programs; `panzk-passkey` and `panzk-zktls` no longer use them.

### General Lean-Emitted Semantic zkVM, Zero-Copy Parsers & CakeML Dual-Target (`panzk-zkvm`)
- **General `.sexp` `ProgramBundle` & `WiringSpec` (`lean/PanZk/Zkvm/ProgramBundle.lean`, `panzk-zkvm-emit`, `crates/panzk-zkvm/src/bundle.rs`):** Any `.sexp` `ZkvmProgram` with `pub`/`sec` pins, `FStmt.ite` conditionals, dynamic Twist RAM, and `@sha256`/`@blake3` calls emits `.wiring`, `.gates` (verified `regionGatesBitFast`), `.xorand`, and `.pnk` directly from Lean (`program_run_eq_runF`, `wiringSpec_sound`, `wiringSpec_xorand_sound`), loaded generically by `CompiledZkvmProgram`.
- **CakeML `Target A` ↔ `Target B` parity:** Verified bit-for-bit between native CakeML x64 compilation (`cake --pancake --target=x64` with `ffisha256`/`ffiblake3`) and hiding `ZkSpine` proving across `kv_commit_blake3`, `merkle_update_sha256`, and `slice_k4`.
- **3-primitive zero-copy parser kit (`lean/PanZk/Zkvm/ZeroCopyParser.lean`, `crates/panzk-zkvm/src/zero_copy_parser.rs`):** `SliceView` (`O(1)` unaligned subword reads via 2 aligned `u64` words, with live `SliceViewGlue` ZK proofs), `BijectiveTlv` (ASN.1 DER, dCBOR, TLS 1.3 angelic skeleton with explicit extractor), and `ShoutDfa` (char-2 exact 1-hotness guard).
- **Angelic `@witness` certificates (`lean/PanZk/Compile/AngelicCert.lean`, `crates/panzk-zkvm/src/angelic_cert.rs`):** `U256AddGlue`, `U256ModWitnessGlue`, `FarkasCertGlue`, and `MerkleVerifyGlue`.

### Verified Pancake Compiler & Concrete HOL4 `panSem.ot.art` Bridge (`lean/PanZk/`, `articles/pancake/`)
Lowers `panLang` and `crepLang` (`lowerPanToRegion`) to canonical dCBOR `dsig-v2` descriptors supporting bounded loops (`Region.theta`), parameterized entries, acyclic calls (`CallInline`), subword memory, and `O(1)` Twist RAM; `pan_sound_strong` establishes clean execution and return/memory/clock agreement for programs passing the decidable `PanSafe` check. `articles/pancake/ORDER` bundles all **101** OpenTheory v6 articles (`min.ot.art.xz`, `bool.ot.art.xz`, and 99 upstream HOL4/CakeML articles), linked directly to `panSem.ot.art.xz` export `[139]` via `PanSemArticleBridge.lean` (`checkPanSemEvaluateExact`, `panzk-art --check-port`, `hol_linked_article_panSem_*`) and `CompilerBridge.lean`.

## Measured Benchmarks

Measured on 32-core AMD EPYC Milan (`--release`, `target-cpu=native`); full tables in [`docs/PASSKEY.md`](docs/PASSKEY.md) and [`docs/SEMANTIC_ZKVM.md`](docs/SEMANTIC_ZKVM.md).

| Workload & Backend | Profile | Proof Size | Warm Prove | Verify | Peak RSS |
| --- | --- | ---: | ---: | ---: | ---: |
| WebAuthn passkey: Binary Spine + `Circle-P256` | `Everyday80` (opt-in) | **`198.9–199.7 KB`** (`117 + 82 KB`) | **`513.6 ms`** | **`129.5 ms`** | `264 MiB` |
| WebAuthn passkey: Binary Spine + `Circle-P256` | `Standard128` (`QROM-128`) | **`335.0–337.3 KB`** (`166 + 170 KB`) | **`599.0 ms`** | **`191.7–197.7 ms`** | `307 MiB` |
| WebAuthn passkey: Binary Spine + `Circle-P256`, **in the browser** (`wasm32 +simd128`, one worker thread) | `Everyday80` / `Standard128` | **`193.5 KB`** / **`328 KB`** (`135 B` `clientDataJSON`) | **`3.8–3.9 s`** / **`4.8–4.9 s`** | **`0.68 s`** / **`0.81 s`** | — |
| `panzk-zktls` single-record (`176 B`, `Word-Spine`) | `Everyday80` / `Standard128` | **`142.7 KB`** / **`192.5 KB`** | **`304.1 ms`** / **`306.6 ms`** | **`101.7 ms`** / **`118.1 ms`** | — |
| `panzk-zkvm` `sliceK` (`k = 4`, `32 B`, `ZkSpine`) | `Everyday80` / `Standard128` | **`130.3 KB`** / **`215.0 KB`** | **`341.3 ms`** / **`324.4 ms`** | **`81.5 ms`** / **`78.9 ms`** | `146 MiB` |

Standalone `dsig-circle-p256` ECDSA (no `MacLink`) measures `69,843 B` (`123.3 ms` prove / `25.7 ms` verify) at `Everyday80` and `130,929 B` (`193.9 ms` / `47.5 ms`) at `Standard128` (`124 MiB` RSS) on the same host. Lean 4 proofs in [`lean/PanZk/`](lean/PanZk/) cover Pancake compiler soundness, `ProgramBundle`/`WiringSpec`, `ZeroCopyParser`, `AngelicCert`, `PanSemArticleBridge`/`CompilerBridge`, WebAuthn passkey composition, `sha256_xorand_sound`, and OpenTheory kernel soundness.

## Run Locally

```sh
# 1. Build & benchmark WebAuthn passkeys (Unified Binary Spine + Circle-P256, Everyday80 & Standard128)
RUSTFLAGS='-C target-cpu=native' cargo build --locked --release -p panzk-passkey --example zk_passkey && target/release/examples/zk_passkey valid everyday80 2 && target/release/examples/zk_passkey valid standard128 2

# 2. Run passkey hiding, twin-signature replay & splice-tamper tests
cargo test --release -p panzk-passkey --test hiding

# 3. Run zkTLS, collaborative VOLEitH & semantic zkVM tests (filter to what you changed)
cargo test --release -p panzk-zktls && cargo test --release -p panzk-voleith --test collab && cargo test --release -p panzk-zkvm

# 4. Prove a live browser passkey in WebAssembly and run the one-tap flow (headless Chromium + a virtual CTAP2 authenticator
#    with the `prf` extension, served from 127.0.0.1). PLAYWRIGHT_PATH is a directory holding node_modules/playwright.
scripts/build_passkey_wasm.sh && PLAYWRIGHT_PATH=/path/to/playwright-install RUNS=3 node validation/passkey_wasm_playwright.mjs both

# 5. Channel signer, vault and HKDF vectors
cargo test --release -p panzk-passkey-wasm --test chan
```

## Workspace Map

| Path | Role |
| --- | --- |
| `crates/panzk-passkey/` | Zero-knowledge WebAuthn ES256 passkey prover/verifier (`Circle-P256` + unified `GF(2^64)` Binary Spine) |
| `crates/panzk-zktls/` | Post-quantum zkTLS 1.3 record proofs on the Lean word spine, `ML-DSA-44` proxy provenance and strict HTTP/1.1 framing for oracle receipts |
| `crates/panzk-app-glue/` | Pancake app-glue builder (`pub`/`sec`, angelic `@witness`, typed coprocessor FFI) and zero-copy slice decoders, re-exported as `panzk_zkvm::app_glue` |
| `crates/panzk-zkvm/` | Semantic zkVM `ProgramBundle`/`WiringSpec`, `zero_copy_parser`, `app_glue`, `angelic_cert`, and CakeML `Target A`/`Target B` harness |
| `crates/panzk-xorand/`, `crates/panzk-voleith/` | `GF(2)` SHA-256 / BLAKE3 / ChaCha20-Poly1305 circuits, `tau = 22` VOLEitH Quicksilver prover, and 3-custodian `collab.rs` |
| `lean/PanZk/`, `articles/pancake/` | Verified Pancake compiler, `ProgramBundle`, `ZeroCopyParser`, `AngelicCert`, `Passkey/`, `OpenTheory/`, `HolMeta/` (`PanSemArticleBridge`), and 101 OpenTheory articles |
| `docs/` | GitHub Pages overview (`docs/index.html`), `PASSKEY.md`, `SEMANTIC_ZKVM.md`, and `VOLEITH.md` |

## Assumptions & Scope

- **Security tiers:** `Everyday80` targets `>= 80`-bit `[CDHZ25]` QROM at `t = 2^40` and `>= 128`-bit classical ROM (`32 B` Merkle digests); `Standard128` targets `128`-bit `[CDHZ25]` QROM at `t = 2^64` (`50 B` digests). `dsig-v2`'s `CircleP256.lean` pins deployed `Circle-BaseFold` parameters directly into `[BCIKS20]` Thm 1.5 + `[CDHZ25]` theorems and explicit `(extractR, extractS)` extractors. QROM figures credit half the grinding bits (Grover), classical ones all of them. For the passkey they are the proof's own soundness against a quantum attacker: ES256 (P-256) is classical, so they add no post-quantum security to what the signature vouches for.
- **HOL4 `panSem` carrier model & upstream `.otd` axioms:** `PanSemArticleBridge` and `CompilerBridge` eliminate `PanEvaluateEquations` from exact AST/type checks on `panSem.ot.art.xz` export `[139]`, parameterized over the structural `PanSemArticleModel` carrier mapping and the `148` distinct residual upstream `.otd` axioms (`INFINITY_AX`, `prog_size`, `shape_size`, `exp_size`, etc.).
- **`panzk-zktls` wiring and framing:** General `.sexp` `ProgramBundle`/`WiringSpec` emission covers `panzk-zkvm` programs. `panzk-zktls` composes Lean-emitted word gadgets, but the wiring between them and the HTTP framing check are authored and tested in Rust; `ZkTlsProvenance.lean` takes the framing check and the proof system as abstract primitives.
- **Rust verifier extraction boundary:** Mechanized proofs in `PanZk` and `Dsig` cover compiler lowering, `Circle-P256` extraction/schedule bounds, `MacLink`, and protocol RBR/QROM envelopes; end-to-end extraction from byte-level Rust verifiers to `Sat` remains open ([`docs/SEMANTIC_ZKVM.md`](docs/SEMANTIC_ZKVM.md)).
- **Language & passkey subsets:** Pancake loops unroll statically to a bound and `PanSafe` excludes globals and shared memory. `panzk-passkey` covers ES256 keys, 37-byte authenticator data, and `1 <= prefix_len < cdj_len <= 512` (real macOS, iOS, Android and Chrome assertions run 135–450 bytes; no WebAuthn extensions or cross-origin assertions).

## Sibling Repositories

| Repository | Role | Live Page |
| --- | --- | --- |
| [**`dreggference`**](https://github.com/emberian/dreggference) | Solana SBF confidential AI inference tabs (`DRGTAB01`) & `PTJ1` single-column fraud court | [Explorer](https://emberian.github.io/dreggference/) |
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
