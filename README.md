# dsig-v2

[![Overview Page](https://img.shields.io/badge/Overview_Page-emberian.github.io%2Fdsig--v2-f0b429?style=flat-square)](https://emberian.github.io/dsig-v2/)
[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-38bdf8?style=flat-square)](LICENSE-APACHE)

Lean 4 and Rust zero-knowledge coprocessors, binary and lattice polynomial commitments, compiler IR lowering, and dishonest-majority shielded dark auctions. Constraint systems are authored and proved sound in Lean 4, serialized to canonical RFC 8949 §4.2 dCBOR (`.dsig.cbor`), pinned by digest, and interpreted in Rust. `dsig-v2` serves as the proof backend for [`panzk`](https://github.com/emberian/panzk), the post-quantum guardrail prover for [`keygate`](https://github.com/emberian/keygate), and the descriptor prover for [`aikwua`](https://github.com/emberian/aikwua).

- **Overview & Dark FBA explorer:** [emberian.github.io/dsig-v2](https://emberian.github.io/dsig-v2/)
- **Assurance rules:** [`GROUNDING.md`](GROUNDING.md)
- **Law #1 inventory:** [`notes/law1-inventory.md`](notes/law1-inventory.md)
- **Theorem chain audit:** [`notes/theorem-chain.md`](notes/theorem-chain.md)

Shipped proof systems expose two first-class security tiers: **`Everyday80`** (`>= 80`-bit quantum / `>= 104`-bit classical, default) and **`Standard128`** (`>= 128`-bit quantum reference).

## Constructions

### Native `Circle-P256` Coprocessor (`dsig-circle-p256`, `lean/Dsig/Crypto/CircleP256.lean`)
Exploits `p_256 + 1 = 2^96 * (2^160 - 2^128 + 2^96 + 1)` (`v_2(p_256 + 1) = 96`) to run native Circle-BaseFold directly over `C(F_{p_256})`: CIOS Montgomery `F_{p_256}` and Karatsuba `F_{p_256^2}` arithmetic, twin-coset DIF Circle-FFT with lockstep fiber folding, depth-9 zero-knowledge Quad-GKR for FIPS 186-5 P-256 ECDSA (`e·G + r·Q - s·R = O`, complete projective formulas and `< p`/`< n` range trees), multiplicative sign-encoded 3-rep `GF(2^128)` `MacLink` (no Phase-2 commitment), and 1-round Interleaved Hiding Circle-BaseFold (`Everyday80` default: `69,843 B` standalone / `80,749 B` passkey-linked; `Standard128` QROM-128: `130,929 B` standalone / `169,905 B` linked).

### Unified `GF(2^64)` Binary Spine & Coprocessors (`dsig-binfield`, `dsig-spine`)
Commits a shared binary bit table inside a single Merkle tree using subfield-committed Frigo–shelat (`ePrint 2026/2770`) trace bit-packing and `1`-level `ZK-Ligero(GF2^64)` at the unique decoding radius (`rho = 1/8`, `delta = 7/16`, `20`-bit PoW grinding, `192` queries / `32 B` Merkle for `Everyday80`, `297` queries / `50 B` Merkle for `Standard128`) with unconditional Lagrange MDS blinding, masked partial row sumcheck, and bivariate Schwartz–Zippel opening. Coprocessors attached to the spine include:
- **`Binius64` 64-bit word ops (`word_ops.rs`):** `WordAndZkCo` bitwise AND/shift constraints across packed 64-bit words (`176`-row ChaCha20).
- **`GF(2^320)^*` `IntMul129/130` (`intmul.rs`):** Batch `130×130`-bit unsigned integer multiplication using Frobenius squaring linearity (zero committed intermediate squares) and RFC 8439 Poly1305 steps.
- **`Binary Shout` (`shout.rs`):** Multi-table read-only lookups with an explicit characteristic-2 exact 1-hotness `Base4` guard (`e_1 = 1 ∧ e_2 = 0`, rejecting weight-3 forgeries).
- **Keccak, memory & bridge (`dsig-keccak-gkr`, `dsig-twist`, `dsig-ring-switch`):** Batched `Keccak-p[1600]` GKR over `GF(2^320)`, `Twist` read/write memory, and `BitZ` ring-switching.

### `WRegion` 64-Bit IR, Lean `CatenaLower`, Law #1 & Zero-Copy Parser Kit (`dsig-catena`, `dsig-hypergraph`, `dsig-piop`)
- **`WRegion` & `CatenaLower` (`lean/Dsig/Compiler/{WRegion,CatenaLower}.lean`, `dsig-catena/src/bridge.rs`):** Exact wrapping 64-bit open-region hypergraph IR (`Gamma`, `Theta`, `AngelicWitness`, `Twist` `RamLoad`/`RamStore`, multi-table `ShoutRead`, `CoprocCall`) lowering upstream `catena-lang` CSR graphs inside Lean via `dsigc serve`. Deleting the Rust lowering (`lower.rs`, `softfloat.rs`) and closing multi-table `Shout` (`box_lookup`) emptied `OPEN_MOVES` (`OPEN_MOVES = 0`) in `crates/dsig-piop/tests/law1_ast_gate.rs`.
- **3-primitive zero-copy parser kit (`lean/Dsig/Compiler/ZeroCopyParser.lean`, `dsig-hypergraph/src/zero_copy_parser.rs`):** `SliceView` (`O(1)` unaligned `1..=8`-byte reads via 2 aligned `u64` reads), `BijectiveTlv` (angelic skeletons for ASN.1 DER, dCBOR, and TLS 1.3 with minimal-length and cursor-coverage checks), and `ShoutDfa` (`1` lookup per byte with exact char-2 1-hotness).
- **Lean-emitted coprocessors (`dsig-realcrypto`, `dsig-certs`, `dsig-agg`, `dsig-zkstripe`):** SHA-256, AES-128-GCM (`blocks ∈ {2, 4, 7}`, `ctr_blocks ∈ {1, 4}`), ML-DSA-65, leanSPHINCS/XMSS, AKIA NFA-absence (used by `keygate`), Farkas/LRAT/tropical/Datalog/Kripke certificates, and tensor hypergraphs (`dsig-hypergraph`), all wired to `Everyday80` and `Standard128` WHIR schedules (`dsig-whir::SecurityTier`, `dsig-piop::prove_zk_with_tier`).

### Optimistic Condenser Slashing & Seeded One-Hot Garbled LUTs (`dsig-hypergraph`, `lean/Dsig/CondenserSlashSound.lean`)
- **Committed condenser steps:** linear droplet peeling, exact field fixed-point rescaling, and quantized SiLU/RMSNorm `Lookup`s produce hiding `C_in → C_out` transitions with a `32 B` sequence-bound receipt and no ZK proof on the happy path.
- **Succinct fraud challenges:** a Lean-emitted circuit lowers the same table to boolean one-hot, address, and output constraints in the Libra-masked adjoint prover; tiered WHIR openings (`Everyday80` default / `Standard128`) keep both activation shares private and convict a one-entry output lie.
- **Deterministic seeded garbling:** six-bit tables decode all `64` rows into wire labels with a constant-false abort predicate, while arithmetic selection introduces no data-dependent abort branch.
- **Canary slashing:** opening `seed_b` regenerates the complete function-bound table and commitment; any substituted function or corrupted row is convicted, and Lean proves independent `k ≥ 1` canary detection probability at least the audit rate (including `1%`).

### `Radix8-Ajtai-Dot4` WMMA, `#![no_std]` `TTRP-PikkuFold` & `#![no_std]` `dsig-field` (`dsig-field`, `dsig-lattice-pcs`, `dsig-vulkan`)
- **`#![no_std]` zero-alloc core (`dsig-field`, `dsig-lattice-pcs`):** `dsig-field` (`default-features = false`) exposes `Fp61`, `Ext5`, `TurboSHAKE256`, fixed-buffer `Transcript`, and `const fn` tables for bare-metal and Solana SBF targets; `dsig-lattice-pcs` likewise gates its `Ring71`, `Golomb-Rice`, and `TTRP-PikkuFold` cores behind `no_std`.
- **`Radix8-Ajtai-Dot4` (`radix8_ajtai.rs`, `dsig-vulkan/src/radix8.rs`):** Balanced `INT8` plane Ajtai commitments over `X^256 + 1` (`q_45 = 2^45 - 591` `L = 6`, `q_49 = 2^49 - 2911` `L = 7`, plus `p_i == 5 mod 8` byte-prime CRT `Q_6^*`/`Q_8^*`) with `VK_KHR_cooperative_matrix` `16×16×16` `INT8 -> INT32` WMMA and universal Vulkan 1.2 packed-INT8 shaders. On AMD Radeon Strix Halo (RADV RDNA3.5), committing a full `5120 × 17408` Bonsai-27B layer runs in **`110.2 ms` (`9.94 TOPS`)** for `q_45` and **`134.0 ms` (`9.53 TOPS`)** for `q_49` with bit-exact CPU parity and zero VGPR spills.
- **`#![no_std]` `TTRP-PikkuFold` (`pikkufold.rs`, `lean/Dsig/Crypto/PikkuFoldSound.lean`):** Zero-alloc epoch folding over `R_{q_49}` with `K_4`/`K_8` subalgebra folding, full-rank `O(log N)` Kronecker-TT projections (`m_JL = 320 / 544`), 64-trial `C_{80,0}` exact `i64` Q16 spectral-norm checks (`||c||_op <= 18`), worst-case Module-SIS Core-SVP tiers (`Everyday80` `beta = 350`, `Standard128` `beta = 499`), and periodic `[CDHZ25]` decider hooks: **`5,580 B` (`5.45 KiB`)** fold proof / `14,452 B` PDA under `Everyday80` and **`7,630 B` (`7.45 KiB`)** / `18,548 B` PDA under `Standard128` at `N = 2^28`.

### Post-Committee Shielded Dark FBA (`dsig-dark-coord`, `lean/Dsig/DarkCoord/ShieldedFbaSound.lean`)
Replaces both 2-of-3 read collusion and plaintext on-chain orders with Pedersen-folded `O(K = 64)` `co-LegoGroth16` over dishonest-majority `N_c`-of-`N_c` SPDZ (`Everyday80` default: `N_c = 7`, `1`-of-`7` privacy, `80`-bit `edaBit` masking; `Standard128` reference: `N_c = 11`, `1`-of-`11` privacy, `128`-bit `edaBit` masking; `254`-bit BLS12-381 `Fr` active SPDZ MAC and Ferreira identifiable abort). Traders submit `48 B` hiding BLS12-381 `G1` Pedersen order commitments with client-side `GK-Admit` `1`-of-`128` + `16`-bit strictly positive range proofs (`0` MPC admission gates; batch-verifies `1,024` orders in `52 ms`), which fold publicly into one `48 B` `C_book` checked against the `4,676`-constraint (`2^13` QAP domain) Farkas crossing circuit independent of `N`. Emits `1,832 B` `FBVK` + `207 B` `FBA2` opcode 7 instructions verified on Solana via Agave 4.3.2 `sol_curve_*` BLS12-381 syscalls (`98.8k–104.6k CU` in `443–543 B`, `0 B` plaintext orders on-chain; unfilled orders roll over hidden). The crate also retains the legacy 3-party `UnixRing` engine, Ext5 `FBA1` simulator (`31,178 CU` at `N = 256`), Dark Dispatch, and Dark CCE mediator.

## Measured Benchmarks

| Workload | Profile / Hardware | Measured Result | Size / Notes |
| --- | --- | ---: | ---: |
| `Circle-P256` ECDSA standalone | `Everyday80` / `Standard128` (Apple M2 Max) | **`84.3 ms`** / **`115.9 ms`** prove (`16.7` / `36.0 ms` verify) | **`69,843 B`** (`68.2 KiB`) / **`130,929 B`** (`127.9 KiB`) |
| `Circle-P256` ECDSA passkey-linked | `Everyday80` / `Standard128` (Apple M2 Max) | **`106.4 ms`** / **`359.7 ms`** prove (`25.5` / `59.5 ms` verify) | **`80,749 B`** (`78.9 KiB`) / **`169,905 B`** (`165.9 KiB`) |
| `Radix8-Ajtai-Dot4` WMMA (`5120 × 17408`) | `q_45` (`L=6`) / `q_49` (`L=7`), RDNA3.5 RADV | **`110.2 ms` (`9.94 TOPS`)** / **`134.0 ms` (`9.53 TOPS`)** | `18.4×` / `15.1×` vs Ring71 GPU · `0` VGPR spills · bit-exact |
| `#![no_std]` `TTRP-PikkuFold` (`N = 2^28`) | `Everyday80` (`K_4`, `m_JL=320`) / `Standard128` (`K_8`, `m_JL=544`) | **`5,580 B` (`5.45 KiB`)** / **`7,630 B` (`7.45 KiB`)** | `14,452 B` / `18,548 B` PDA · exact `i64` Q16 `\|\|c\|\|_op <= 18` |
| Shielded Dark FBA (`N = 64 / 256 / 1024`) | `Everyday80` (`N_c = 7`, `4,676` R1CS) | `1,498 / 1,320 / 1,395 ms` all-7 seq. (`~189–214 ms`/party) | `8 / 18 / 52 ms` `GK-Admit` · `98.8k–104.6k CU` `FBA2` (`443–543 B`) |
| Shielded Dark FBA (`N = 256`) | `Standard128` (`N_c = 11`, `4,676` R1CS) | `3,163 ms` all-11 seq. (`~288 ms`/party) | `19 ms` `GK-Admit` · `103.6k–104.4k CU` `FBA2` (`0 B` plaintext) |
| Legacy Ext5 `FBA1` (`N = 256`) | EPYC Milan + Agave 4.3.2 LiteSVM | `1,023.1 ms` clear · `25.0k / 31.2k CU` (`op1` / `op2`) | `1,428 B` cert · `1,014 B` tx (`UnixRing` 2-order e2e: `2.08 s`) |

Lean 4 proofs in [`lean/Dsig/`](lean/Dsig/), [`lean-real/`](lean-real/), and [`lean-arklib/`](lean-arklib/) cover descriptor semantics, `CircleP256`, `PikkuFoldSound`, `ShieldedFbaSound`, `WRegion`/`CatenaLower`, `ZeroCopyParser`, and `Everyday80`/`Standard128` concrete security schedules; `lake exe dsig-emit --check` checks emitted `.dsig.cbor` pins byte-for-byte, and `dsig-satkat` cross-checks Lean `checkSatBool` against the Rust interpreter on honest and mutated witnesses.

## Run Locally

```sh
# 1. Measure native Circle-P256 standalone & linked ECDSA proofs (Everyday80 + Standard128)
cargo run --release -p dsig-circle-p256 --example bench_circle_p256

# 2. Run Post-Committee Shielded Dark FBA benchmark & Solana FBA2 fixture emitter
cargo run --release -p dsig-dark-coord --example emit_shielded_fba

# 3. Verify Law #1 AST gate (OPEN_MOVES = 0) & cross-language Lean/Rust descriptor KATs
cargo test --release -p dsig-piop --test law1_ast_gate && cargo test --release -p dsig-satkat --test sat_kat guardrail
```

Additional entry points: `cargo check --no-default-features -p dsig-field -p dsig-lattice-pcs` (zero-alloc `#![no_std]`), `cargo run --release -p dsig-vulkan --example radix8_ajtai_bench` (Vulkan WMMA/packed parity & throughput), and `(cd lean && lake exe dsig-emit --check)`.

## Workspace Map

| Crates / Paths | Role |
| --- | --- |
| `dsig-field`, `dsig-binfield`, `dsig-circle-p256` | `#![no_std]` `Fp61`/`Ext5`/TurboSHAKE256/dCBOR, `GF(2^64)`/`GF(2^320)` Frigo–shelat `ZK-Ligero`, native `Circle-P256` BaseFold/Quad-GKR |
| `dsig-whir`, `dsig-piop`, `dsig-spine` | `Everyday80`/`Standard128` WHIR, Lean descriptor interpreter, shared bit-table spine (`word_ops`, `intmul`, `shout`, `circuit`, `wiring`) |
| `dsig-keccak-gkr`, `dsig-twist`, `dsig-ring-switch` | Batched `Keccak-p[1600]` GKR over `GF(2^320)`, `Twist` R/W memory, `BitZ` ring-switching |
| `dsig-lattice-pcs`, `dsig-compress`, `dsig-vulkan` | `#![no_std]` `Ring71`/`TTRP-PikkuFold`, `Radix8-Ajtai-Dot4`, OuterLab wrapping, Vulkan SPIR-V WMMA/packed/WHIR kernels |
| `dsig-realcrypto`, `dsig-agg`, `dsig-certs`, `dsig-zkstripe` | SHA-256, AES-128-GCM, P-256, ML-DSA-65, leanSPHINCS/XMSS, AKIA NFA-absence, Farkas/LRAT/tropical/Datalog certs, call-tree receipts |
| `dsig-hypergraph`, `dsig-catena`, `dsig-dark-coord`, `dsig-satkat` | Open-hypergraph tensor AD & `zero_copy_parser`, `dsigc` Catena bridge, Shielded Dark FBA (`FBA2`) & legacy `FBA1`/Dispatch/CCE, Lean/Rust KATs |
| `lean/`, `lean-real/`, `lean-arklib/`, `notes/` | Lean 4 soundness proofs, concrete security certificates, `GROUNDING.md`, `notes/law1-inventory.md`, `notes/theorem-chain.md` |

## Assumptions & Scope

See [`GROUNDING.md`](GROUNDING.md) and [`notes/theorem-chain.md`](notes/theorem-chain.md) for per-theorem boundaries and open links.

- **Lean model vs. Rust interpreter refinement:** Lean theorems cover descriptor semantics, algebraic PIOP soundness over ideal oracles, and concrete security schedules; end-to-end refinement from Rust decoding/verification to `Dsig.Ir.Sat` and a composed zero-knowledge simulator across all shipped protocols remain open (cross-checked via `dsig-satkat` differential tests).
- **Law #1 scope:** `OPEN_MOVES` in `law1_ast_gate.rs` is empty. Permanent exemptions (`IR_HOME`, `TAPE_HOME`, `SCOPED_HOMES`, and per-item `AUTHORING_ALLOWLIST` entries) are enumerated in [`notes/law1-inventory.md`](notes/law1-inventory.md); `dsig-dark-coord/src/proof.rs` retains a file-level `TAPE_HOME` exemption for its blinding rows.
- **Dark FBA trust & visibility:** Shielded Dark FBA (`FBA2`) hides resting limit orders behind BLS12-381 Pedersen commitments (`0 B` plaintext orders on Solana) and keeps privacy if at least `1` of `N_c` SPDZ custodians is honest (`N_c = 7` / `11`), while order count, epoch, and timing remain public. The legacy `FBA1` path publishes plaintext orders for on-chain re-execution and assumes at most `1`-of-`3` corrupt custodians.
- **Cryptographic & GPU boundaries:** P-256 circuits assume the standard NIST P-256 curve order `n` has cofactor 1; `ML-DSA-65` `verifyDecoded 2` covers 2-block `SampleInBall` challenges and its `KeccakPermutationRelation` discharge remains open; `dsig-lattice-pcs` is binding, not hiding; workspace provers default to CPU implementations (`dsig-vulkan` provides standalone GPU kernels and optional WHIR round-0 acceleration).

## Sibling Repositories

| Repository | Role | Live Page |
| --- | --- | --- |
| [**`dreggference`**](https://github.com/emberian/dreggference) | Solana SBF confidential AI inference channels (DRGCHN01) & PTJ1 single-column fraud court | [Explorer](https://emberian.github.io/dreggference/) |
| [**`hfhss`**](https://github.com/emberian/hfhss) | `StreamReinsPIRe-PTQ1`, `Dark-PoUW` / `LPN-PoUW`, `Ext2` 3PC, VDPF splines, `C127` GLU, and `ErasureReceipt`s | [Live Verifier](https://emberian.github.io/hfhss/) |
| [**`llama-dark-pouw`**](https://github.com/emberian/llama-dark-pouw/tree/dark-pouw) | Metal & Vulkan GPU miner/runtime for `PTQ1_0` Matrix-LWE, `LPN-PoUW`, and zero-custodian RLWE over 27B ternary models | — |
| **`dsig-v2`** *(this repo)* | Native `Circle-P256`, `GF(2^64)` binary spine, `WRegion`/Law #1 coprocessors, `Radix8-Ajtai`/`TTRP-PikkuFold`, and Shielded Dark FBA | [Overview](https://emberian.github.io/dsig-v2/) |
| [**`panzk`**](https://github.com/emberian/panzk) | Pancake semantic zkVM, `Circle-P256` + `GF(2^64)` passkeys, `zkTLS` receipts, and zero-copy parsers | [Overview](https://emberian.github.io/panzk/) |
| [**`qsag`**](https://github.com/emberian/qsag) | Native `sol_keccak256` Solana PQ treasury, `Cut-the-Hash` signing, Beam `Hem` / `QSAGIVC2`, and 19-chain migration | [Overview](https://emberian.github.io/qsag/) |
| [**`keygate`**](https://github.com/emberian/keygate) | Non-possession credential broker, policy-gated Solana & channel signing, and PQ output guardrails | — |
| [**`zkml-research`**](https://github.com/emberian/zkml-research) | Open research notes, measurements, and verdicts on verifiable ML and encrypted inference | [Index](https://emberian.github.io/zkml-research/) |
| [**`aikwua`**](https://github.com/emberian/aikwua) | Survey and hiding PQ telemetry-chain proof demo for verifying AI datacenter compute | — |

## License

Dual-licensed under [Apache-2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT).
