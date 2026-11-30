# `dsig-v2`: the coprocessor and commitment layer of a semantic zkVM

`dsig-v2` is a Lean 4.36.0 + Rust workspace (`MIT OR Apache-2.0`). It is the proof backend of the
Pancake semantic zkVM in [`panzk`](https://github.com/emberian/panzk): application logic is a
Pancake (CakeML fork) program that panzk compiles through a verified compiler, and the parts that
an instruction-by-instruction zkVM pays most for (hashes, ciphers, signatures, parsers, policy
checks, tensor arithmetic) run here as coprocessors over one shared commitment.

The rule (Law #1) is that a constraint system is authored in Lean, proved sound there, and emitted
as a canonical RFC 8949 §4.2 dCBOR descriptor (`.dsig.cbor`) whose digest Rust pins before it loads
it; Rust interprets descriptors and runs the prover. `crates/dsig-piop/tests/law1_ast_gate.rs`
enforces the rule lexically. Not every relation meets it yet: the dark-coord auction rows, the
hypergraph IR, the Catena and Pancake region lowerings, the e-graph extraction and some test
circuits are still built in Rust, item by item in [`notes/law1-inventory.md`](notes/law1-inventory.md).

Dependencies are welcome where they serve: the Catena front end is upstream
[`hellas-ai/catena-lang`](https://github.com/hellas-ai/catena-lang) with `hexpr`, `metacat` and
`open-hypergraphs`, and Mathlib may be used in Lean wherever it shortens a proof.

## The systems this is for

Each line names what exists today and what the target is. "Target" means not built.

- **zkTLS.** `dsig-realcrypto` implements FIPS 180-4 SHA-256, SP 800-38D AES-128-GCM and FIPS 186-5
  P-256 ECDSA from their standards, with witness traces and Lean-emitted circuits. Their soundness theorems
  conclude: one SHA-256 compression `sha256Compress hin block = hout` (not the padded hash;
  `Emit/Sha256CompressSound.lean`), the GCM tag under the key the witness determines
  (`Emit/Aes128GcmSound.lean`), and `ecdsaP256Verify = true` (`Emit/P256EcdsaSound.lean`; that the
  curve order is `n` with cofactor 1 is not proved). Target: a TLS 1.3 transcript statement
  composed from those coprocessors on one commitment.
- **Passkeys.** WebAuthn assertion verification is being built in panzk (`panzk-passkey`).
  Target: run its SHA-256 and P-256 steps on these coprocessors.
- **ML-DSA.** FIPS 204 ML-DSA-65 reference and circuit. Its eight Keccak-f permutations are tables
  of the pinned descriptor (`lean/Dsig/Emit/MlDsa/KeccakF.lean`), so `Sat` is the whole relation and
  `mlDsa65K_sound_witness` (`lean/Dsig/Emit/MlDsa65KSound.lean`) has no Keccak hypothesis; the keyless
  forgery in `crates/dsig-realcrypto/tests/attack_mldsa65_forgery.rs` is now rejected. SampleInBall
  reads one SHAKE256 block, and the PIOP's own soundness is not a Lean theorem.
- **Post-quantum signature aggregation.** `dsig-agg` has byte-exact leanSPHINCS / leanXMSS
  verification and a Keccak-GKR-wired aggregate; `dsig-compress` wraps its bit-table opening in an
  Akita/LaBRADOR lattice proof ([`notes/compress.md`](notes/compress.md)).
- **Guardrailed agents.** `dsig-zkstripe` produces notarized receipts for a three-hop agent call
  tree: escape-safe JSON, a dCBOR refund policy, and a no-exfiltration proof, all over
  Lean-emitted descriptors.
- **Private model work.** `dsig-hypergraph` proves open-hypergraph tensor programs (Ternary
  Bonsai 27B Hadamard layers, LoRA training steps, chained steps) from Lean-emitted circuits.
  Private LoRA and dark inference across custodians live in
  [`hfhss`](https://github.com/emberian/hfhss).
- **Dark coordination.** `dsig-dark-coord` clears a batch auction among three custodians with a
  collaborative Spartan + Libra + WHIR proof, and runs a private unit-commitment dispatch with
  Bellman lower bounds. The custody model is passive (1-of-3 semi-honest). Target: malicious
  security with MAC'd triples and a DKG.

## Hardware-native targets

The prover's heavy loops are meant to run where the hardware is fastest: carry-less multiply
(`PCLMULQDQ` / `PMULL`) for the binary tower, int8 matrix units for lattice commitments and FHE
datapaths, and Vulkan compute. `dsig-vulkan` has kernels for the Keccak GKR trace, the
TurboSHAKE256 Merkle tree, the Fp61 Ring64 NTT and Akita tier-1 commitments, and a differential
test against the CPU (`tests/differential.rs`, which skips without a device unless
`DSIG_VULKAN_REQUIRE_GPU=1`); no run of it is archived yet. Timing builds use `-C target-cpu=native`, so the carry-less multiply is compiled in rather than
chosen by run-time detection (which falls back to software when the CPU lacks it).

## Certificate checkers

Older work that still builds and is still sound, used where a statement is a certificate check:
Kripke frames, modal μ-calculus, parity games and coalition ATL (`Dsig.Kripke`); regular, register,
visibly pushdown and dCBOR tree automata (`Dsig.Automata`); stratified Datalog and policy
(`Dsig.Datalog`, `Dsig.Policy`); and LRAT, Farkas/LP and tropical certificates (`dsig-certs`,
`Dsig.CertCheckers`).

## Crates

| crate | role |
|---|---|
| `dsig-field` | `F_p`, `p = 2^61 - 2^54 + 1`; `Ext5 = F_p[X]/(X^5 - X - 5)`; Keccak-p, TurboSHAKE256, 400-bit Merkle trees, transcripts, dCBOR |
| `dsig-binfield` | `GF(2^64)` by carry-less multiply, the `GF(2^320)` extension, additive FFT, `BinPcs` bit-table commitment |
| `dsig-whir` | multilinear WHIR over `F_p` with `Ext5` challenges, HVZK by default, the round schedule calculator |
| `dsig-piop` | the Law #1 descriptor loader and interpreter, Libra-masked sumcheck, LogUp, memory and ordering buses |
| `dsig-keccak-gkr` | batched `Keccak-p[1600]` GKR over `GF(2^320)` on `BinPcs` commitments |
| `dsig-spine` | one committed bit table shared by many coprocessors: layout, claim lifting, one batched opening |
| `dsig-twist` | the Twist read/write memory argument over bit columns ([`notes/twist.md`](notes/twist.md)) |
| `dsig-ring-switch` | cross-characteristic bit-vector opening between `F_p`/`Ext5` and `GF(2^64)`/`GF(2^320)` |
| `dsig-lattice-pcs` | Akita/LaBRADOR lattice commitment over `Z_p[X]/(X^64 + 1)` (binding, not hiding) |
| `dsig-compress` | the lattice wrap of a committed Keccak-GKR proof ([`notes/compress.md`](notes/compress.md)) |
| `dsig-hypergraph` | open hypergraphs, optic reverse-mode sumcheck, Shout lookups, Row-SIS, pinned model circuits |
| `dsig-catena` | lowers Catena kernels compiled by upstream catena-lang to dsig regions: 30 of 2,495 corpus definitions today, lowering still in Rust and its soundness open ([`notes/catena-coverage.md`](notes/catena-coverage.md)) |
| `dsig-realcrypto` | SHA-256, AES-128-GCM, ML-DSA-65, P-256 ECDSA references, traces and circuits |
| `dsig-certs` | certificate synthesizers, and Rust checkers that mirror Lean checkers (NFA absence, register automata, LRAT/Farkas, ATL/tropical); the Datalog checker is an emitted descriptor |
| `dsig-agg` | leanSPHINCS / leanXMSS, threshold signing, batch verification, capability and guardrail envelopes |
| `dsig-zkstripe` | notarized agent call-tree receipts |
| `dsig-dark-coord` | dark batch clearing and dispatch ([`crates/dsig-dark-coord/README.md`](crates/dsig-dark-coord/README.md)) |
| `dsig-vulkan` | Vulkan compute runtime and bit-exact GPU kernels |

## Lean

`lean/` holds about 200 modules, over 5,000 `theorem`/`lemma` declarations and over 150 `#tooth`
mutation refutations, with no `sorry` and no `native_decide`. `lake exe dsig-emit` writes the
`.dsig.cbor` descriptors and their KAT files; `lake exe dsig-emit --check` fails unless
every checked-in artifact is byte-identical to the emitter's output.

Which end-to-end claims are proved, tested only, missing or broken, link by link, is in
[`notes/theorem-chain.md`](notes/theorem-chain.md). Read it before citing a theorem as covering a
shipped verifier.

## Figures

Measured figures name their machine, command and commit. Figures from a schedule calculator or
a paper's bound are modeled and say so: for example, WHIR proof sizes from `dsig-whir::schedule` are modeled. Its test
bounds the optimized preprint `[DKT26]` linear-`n` Johnson schedule at `n = 20` by 280 KiB
(`optimized_schedules_cut_proof_bytes_at_n20_and_n24`); that is the calculator's figure, not a
measured proof.

## More

- [`GROUNDING.md`](GROUNDING.md): the assurance laws.
- [`notes/single-source.md`](notes/single-source.md): one implementation of each shared engine.
