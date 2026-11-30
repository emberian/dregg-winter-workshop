# `dsig-v2`: coprocessors and one shared commitment for a semantic zkVM

`dsig-v2` is a Lean 4 and Rust workspace (`MIT OR Apache-2.0`). It is the proof backend of the
Pancake semantic zkVM in [`panzk`](https://github.com/emberian/panzk). There, application logic
is a Pancake program. The steps an instruction-by-instruction zkVM pays most for (hashes,
ciphers, signatures, parsers, policy checks, tensor arithmetic) run here as coprocessors over
one shared commitment.

**Law #1.** A constraint system is written in Lean, proved sound in Lean, and emitted as a
canonical dCBOR descriptor (`.dsig.cbor`, RFC 8949 §4.2). Rust checks the descriptor's digest
against a pin, then interprets it; it does not author relations.
`crates/dsig-piop/tests/law1_ast_gate.rs` enforces this lexically. What the gate still allows
(details per item in [`notes/law1-inventory.md`](notes/law1-inventory.md)):
- the Catena lowering (`dsig-catena/src/lower.rs`, M9) is the one file the gate still counts as
  authoring;
- the hypergraph IR (M7) and the Region IR and Pancake translators of the weld (M11) are
  still Rust, confined by the gate to named items.

Upstream libraries are used where they fit: `hellas-ai/catena-lang` with `hexpr`, `metacat` and
`open-hypergraphs` for Catena; ArkLib in `lean-arklib/`; Mathlib in `lean-real/`.

## What is built

"Target" marks work that has not been built.

- **SHA-256, AES-128-GCM, P-256 (zkTLS building blocks).** `dsig-realcrypto` has reference
  implementations, witness traces and Lean-emitted circuits. What each soundness theorem
  concludes:
  - SHA-256: one compression, `sha256Compress hin block = hout`, not the padded hash
    (`Emit/Sha256CompressSound.lean`).
  - AES-128-GCM: the tag under the key the witness determines (`Emit/Aes128GcmSound.lean`).
    For the plaintext descriptor, `aes128GcmPtDescriptor_sound` (`Emit/Aes128GcmPtGctr.lean`)
    concludes that some key makes `aes128GcmOpen` return a plaintext whose disclosed bytes are
    the public ones, at positions inside the ciphertext, for at most `2^20` blocks;
    `aes128GcmPtDescriptor_sound_key` names that key from the witness.
  - P-256 ECDSA: `ecdsaP256Verify = true` (`Emit/P256EcdsaSound.lean`). That the curve order
    is `n` with cofactor 1 is not proved.

  Target: a TLS 1.3 transcript statement composed from these on one commitment.
- **ML-DSA-65 (FIPS 204).** The eight Keccak-f permutations are tables of the pinned
  descriptor. `mlDsa65K_sound_witness` (`Emit/MlDsa65KSound.lean`) has no Keccak hypothesis, and
  the keyless forgery in `dsig-realcrypto/tests/attack_mldsa65_forgery.rs` is rejected.
  SampleInBall reads one SHAKE256 block, so a valid FIPS 204 signature whose challenge needs a
  second block has no witness (a completeness gap, `Emit/MlDsa65Sound.lean`).
- **PIOP soundness.** `piop_sound` and `piop_sound_deferred` (`Piop/PiopSoundSat.lean`) cover
  the non-hiding verifier, for any prover and a descriptor that passes `validateDescriptor`,
  with challenges drawn from a duplicate-free set `S`. If the committed tables do not satisfy
  `Sat`, at most a `piopErr d / |S|` fraction of challenge tuples give a run that accepts and
  whose output claims hold. In `piop_sound_deferred` the deferred public columns are read from
  the committed tables, so `Sat` is of the statement with those columns filled in. `PiopKat.lean` checks that the Lean verifier and the Rust verifier
  agree on every case of the verifier KAT (run by hand, not in the default build). Open: the hiding verifier (`verify_zk`), and the step from `piop_sound` to the opening
  soundness of the commitment scheme ([`notes/piop-soundness.md`](notes/piop-soundness.md)).
- **WHIR parameters.** `WhirParams::new` reads a pinned plan table (`dsig-whir/src/plans.rs`).
  The table picks the plan with the smallest proof-size bound under the proven regimes: unique
  decoding, Johnson, and Johnson-linear. The Johnson-linear bound (DKT26 Thm 5.12) is checked in
  Lean through ArkLib (`lean-arklib/`).
- **Post-quantum signature aggregation.** `dsig-agg` verifies leanSPHINCS / leanXMSS byte for
  byte, and has an aggregate wired to Keccak-GKR. Its wiring derivation is proved in Lean and
  differentially tested against Rust. `dsig-compress` wraps the bit-table opening in an
  Akita/LaBRADOR lattice proof ([`notes/compress.md`](notes/compress.md)).
- **Agent receipts.** `dsig-zkstripe` produces notarized receipts for a three-hop agent call:
  escape-safe JSON with PII redacted, a dCBOR refund policy accepted by the policy automaton, and
  no secret window in the outbound request: `zkstripeExfil_sound` says every window the
  verifier enumerates differs from the committed secret in some byte, and the Rust witness cuts
  the credential and each redacted span into aligned 8-byte windows. All three are pinned Lean descriptors.
- **Tensor programs.** `dsig-hypergraph` proves open-hypergraph programs (Ternary Bonsai 27B
  Hadamard layers, LoRA training steps, chained steps) from pinned Lean circuits. Private LoRA
  and dark inference across custodians are in [`hfhss`](https://github.com/emberian/hfhss).
- **Dark coordination.** `dsig-dark-coord` clears a batch auction among three custodians and
  proves the result with a collaborative Spartan + Libra + WHIR prover. It also runs a private
  unit-commitment dispatch, in which each provider certifies a Bellman lower bound on its cost. Its batch-auction
  evaluation is secure with abort against one actively deviating custodian. The collaborative
  prover is not yet covered by that check: its privacy against an active custodian is open
  ([`crates/dsig-dark-coord/README.md`](crates/dsig-dark-coord/README.md)).
- **Certificate checkers.** Kripke frames, the modal μ-calculus, parity games and coalition ATL
  (`Dsig.Kripke`). Regular, register, visibly pushdown and dCBOR
  tree automata (`Dsig.Automata`). Datalog, Horn clauses and policy
  (`Dsig.Datalog`, `Dsig.Horn`, `Dsig.Policy`). LRAT, Farkas and tropical certificates
  (`dsig-certs`, `Dsig.CertCheckers`).

## Hardware

The heavy loops use carry-less multiply for the binary tower, an optional int8 (AVX-VNNI)
Ajtai product for lattice commitments (`commit_fp_int8`), and Vulkan compute. Timing runs are
built with `-C target-cpu=native`, so the `GF(2^64)` multiply is the inlined `PCLMULQDQ` /
`PMULL` instruction rather than a call chosen at run time. `dsig-vulkan` has GPU kernels for:
- the Keccak trace and GKR χ round;
- the TurboSHAKE256 Merkle tree;
- the Ring64 NTT;
- Akita tier-1 commitments.

`crates/dsig-vulkan/results/rdna2_dsig_bench.json` `[Measured]` is a run of
`examples/rdna2_dsig_bench.rs` on an RX 6750 XT, committed in `a2e6768`. Each kernel's output
matched the CPU. The kernels' CPU side has been refactored since (`402b853`, `12d3844`), and no
later run is archived. `tests/differential.rs` re-checks GPU against CPU; it skips without a
device unless `DSIG_VULKAN_REQUIRE_GPU=1`.

## Crates

| crate | role |
|---|---|
| `dsig-field` | `F_p` (`p = 2^61 - 2^54 + 1`), `Ext5`, Keccak-p, TurboSHAKE256, 400-bit Merkle trees, transcripts, dCBOR |
| `dsig-binfield` | `GF(2^64)` by carry-less multiply, `GF(2^320)`, additive FFT, the `BinPcs` bit-table commitment |
| `dsig-whir` | multilinear WHIR over `F_p` with `Ext5` challenges, honest-verifier zero knowledge for one opening, selected by a `zk` flag, the pinned plan table |
| `dsig-piop` | the descriptor loader and interpreter, masked sumcheck, LogUp, memory and ordering buses |
| `dsig-keccak-gkr` | batched `Keccak-p[1600]` GKR over `GF(2^320)` |
| `dsig-spine` | one committed bit table shared by many coprocessors, opened once |
| `dsig-twist` | the Twist read/write memory argument ([`notes/twist.md`](notes/twist.md)) |
| `dsig-ring-switch` | bit-vector openings between `F_p`/`Ext5` and `GF(2^64)`/`GF(2^320)`; the BitZ bridge, whose default form masks only its integer round, and its zero-knowledge form (`bitz_bridge::zk`). `bridge_hvzk` bounds the zero-knowledge form's whole view by the integer round's statistical distance, in an interactive model with ideal commitments and fixed good coins (no Merkle tree, no Fiat–Shamir) |
| `dsig-lattice-pcs` | Akita/LaBRADOR lattice commitment over `Z_p[X]/(X^64 + 1)` (binding, not hiding); a `Φ_71` CRT domain |
| `dsig-compress` | the lattice wrap of a committed Keccak-GKR proof |
| `dsig-hypergraph` | open hypergraphs, reverse-mode sumcheck, Shout lookups, the Pancake–Catena weld, pinned model circuits |
| `dsig-catena` | lowers kernels compiled by upstream catena-lang: 30 of 2,495 corpus definitions; the lowering is Rust and its soundness is open ([`notes/catena-coverage.md`](notes/catena-coverage.md)) |
| `dsig-realcrypto` | SHA-256, AES-128-GCM, ML-DSA-65, P-256 ECDSA: references, traces, circuits |
| `dsig-certs` | certificate synthesizers, and Rust checkers that mirror Lean checkers; the Datalog checker is an emitted descriptor |
| `dsig-satkat` | satisfaction vectors for the pinned descriptors of piop, certs, realcrypto, agg and zkstripe: Lean's verdict and the Rust interpreter's must agree, and each constraint mutation must break exactly the constraints Lean names (Keccak mutations are checked against the ideal permutation) |
| `dsig-agg` | leanSPHINCS / leanXMSS, threshold signing, batch verification, capability and guardrail envelopes |
| `dsig-zkstripe` | notarized agent call-tree receipts |
| `dsig-dark-coord` | dark batch clearing and dispatch |
| `dsig-vulkan` | Vulkan compute runtime and GPU kernels |

## Lean

`lean/` has about 270 modules and 6,000 theorems, plus about 170 kernel-checked counterexamples
to weakened checks (`#tooth`). For the descriptors `dsig-satkat` covers, each constraint mutation
is also shown to break exactly the constraints Lean names. `lake exe dsig-emit` writes the descriptors and their KAT files.
`lake exe dsig-emit --check` fails unless every checked-in artifact matches the emitter's output
byte for byte. `lean-arklib/` proves the Johnson-linear bound from ArkLib. `lean-real/` uses
Mathlib.

[`notes/theorem-chain.md`](notes/theorem-chain.md) records, link by link, which end-to-end claims
are proved, tested only, missing or broken. Check it before citing a theorem as covering a
shipped verifier.

## Figures

A measured figure names its machine, command and commit. A figure from the schedule calculator
or a paper's bound is a model and is labelled that way. For example, the WHIR proof-size bounds
in `dsig-whir/src/plans.rs` are bounds, not measured proofs.

[`GROUNDING.md`](GROUNDING.md) states the assurance laws.
[`notes/single-source.md`](notes/single-source.md) records the one implementation of each
shared engine.
