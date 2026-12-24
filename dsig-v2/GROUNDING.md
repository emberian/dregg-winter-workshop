# `dsig-v2` assurance laws

These are the rules every verifier, descriptor and soundness claim in this repository follows.
What each end-to-end claim actually rests on, link by link, is audited in
[`notes/theorem-chain.md`](notes/theorem-chain.md).

## L0: caller-supplied wide anchors

Every top-level verifier takes its verification key, descriptor pins and commitments from the
caller, at full width. It never reads a verification key out of the proof it is checking, and
never projects a root or digest down to a single field limb.

## Law #1: relations are authored in Lean

A constraint system is written in Lean, proved sound in Lean, and emitted by `lake exe dsig-emit`
as a canonical RFC 8949 §4.2 dCBOR descriptor. Rust constructs the IR from these bytes through
`PiopDescriptor::from_canonical_dcbor`, which checks the caller's pinned digest under domain
`0x21` and validates the descriptor schema. The pins distinguish circuit variants such as GCM
block counts and P-256 layouts.
`lake exe dsig-emit --check` compares emitter outputs to the checked-in artifacts.
For registered satisfaction fixtures, Rust recomputes Lean's expected results with its own field,
hash, codec and interpreter. The `every_pinned_descriptor_is_registered` test checks coverage of every canonical descriptor.
Challenge-dependent and polynomial evaluation relations also require their protocol verifiers.
Their pins and executable acceptance and rejection tests are listed in
`crates/dsig-satkat/kat/protocol-tests.tsv`. The batch integrator runs them (`../scripts/integrator-gates.tsv`).

This is the rule, and Rust does not keep it everywhere yet. Two scanners look for what breaks it.

**Word circuits**: `crates/dsig-slab/tests/slab_law1_ast_gate.rs` reads every Rust file of the repository and runs
in the integrator's batches. Its `SLAB_LAW1_ALLOWLIST` names each file that still writes constraint rows in Rust
(`Author`), with the number of places: circuits of `dsig-sheetpan`, `word_ivc` in `panzk-zkvm`, `cohort.rs` in
`dreggference-wire`. These are open moves. A new place fails the test.

**Descriptors**: `crates/dsig-piop/tests/law1_ast_gate.rs` reads `dsig-v2/crates` alone, not `panzk` or
`dreggference`. It does not pass and nothing runs it: it goes by names such as `Region`, `Circuit` and `Expr`, and
crates written since use them for other things (on 24 December 2026 it had 891 hits, among them the types of the
Vulkan prover). Until it is repaired it shows nothing about this rule. The tables it exempts, each with its reason
inline:
- `IR_HOME` (3 files: `dsig-piop/src/ir.rs`, `ir/loader.rs`, `ir/loader/tests.rs`): IR types and pinned canonical dCBOR loaders.
- `TAPE_HOME` (2 files, 21 items: `dsig-dark-coord/src/proof.rs` and `tape_loader.rs`): pinned Lean-emitted R1CS tape loader and collaborative prover glue.
- `SCOPED_HOMES` (5 entries across 3 files, 73 items: `dsig-hypergraph/src/{open_hypergraph.rs, pancake_catena_weld.rs}` and `tests/open_hypergraph.rs`) and `SCOPED_COLLISIONS` (2 entries: `RegionBuilder::finish`, `Builder::finish`): open-hypergraph / region-descriptor compiler scaffolding.
- `AUTHORING_ALLOWLIST` (18 files, 43 items): explicit witness/statement/fixture helpers listed with per-item justifications.
- `RECOMPILE_CHECK_ALLOWLIST` (1 file, 1 item: `dsig-certs/src/linear.rs::compile_descriptor`): deterministically recompiles a Lean manifest to check byte equality against the pinned `.dsig.cbor`.
- `ENGINE_TEST_FIXTURES` (3 files: `dsig-binfield/src/ext.rs`, `dsig-field/src/sumcheck.rs`, `dsig-piop/src/sumcheck.rs`): low-level algebraic unit-test fixtures.
- `VALUE_TYPES` (1 entry: `dsig-field/src/dcbor.rs::Cbor`): canonical dCBOR value codec.
- `OPEN_MOVES` (empty): moves to Lean that this scanner tracks by name.
- `FFI_TRANSMUTE_ALLOWLIST` (1 file: `dsig-vulkan/src/ffi.rs`): admits `transmute` only to cast the `dlsym` result to Vulkan's `vkGetInstanceProcAddr` type; covers no descriptor or IR rule.

Both are lexical lints over the Rust sources, not semantic proofs. Rust code that still
builds relations outside the permanent homes is open work tracked item by item in
[`notes/law1-inventory.md`](notes/law1-inventory.md); a new relation is never added to it.

Per-descriptor theorems are mostly soundness only. Completeness, where stated, is often checked on
concrete inputs rather than proved: `compileClearingR1cs_sound` is parametric soundness with
completeness checked on concrete books, and the hedge tree automaton has global soundness
(`compileHedgeTreeAutDescriptor_tree_sound`) with completeness checked on one concrete tree.

The KAT vectors sample the behavior of the Lean model and Rust interpreter. A general
refinement theorem remains open. The hiding verifier has a concrete difference on small tables.
Rust uses at least five blinded variables. The Lean verifier currently uses the number of
row variables plus two. The generated VPA, evaluation-product and two-phase parity vectors include
honest proofs that Rust accepts and Lean rejects for their shape.

## L2: what is mechanized and what is computed

- Kernel-checked in Lean: algebraic PIOP soundness over ideal oracles
  (`Dsig.Piop.{PiopSound,PiopZkSoundMain}`), honest-verifier zero-knowledge simulators in the
  interactive ideal-commitment model (`Dsig.Crypto.{ZkBaseFold,ZkBitPcs,ZkSpine}`), and concrete
  rational-arithmetic security certificates (`Dsig.ConcreteSecurity.{Whir,WhirShipped}`).
  Fiat–Shamir random-oracle extraction is not mechanized here.
- Computed, not mechanized: the post-quantum QROM round-by-round bounds (`[CDHZ25]` Thms 6.10,
  8.3, 11.3 at query budget `t = 2^64`, 400-bit TurboSHAKE256 Merkle digests, and 16-bit
  proof-of-work query grinding on shipped plans) are evaluated by `dsig-whir::schedule` and
  kernel-checked in `Dsig.ConcreteSecurity.{Whir,WhirShipped}`. Schedules from preprint bounds
  (`[DKT26]` linear-`n` Johnson) are labelled as such wherever their figures appear.

A soundness claim states which of the two it rests on.

## L3. Mutation tests for verifier soundness

A soundness theorem counts as covering a verifier only when it is paired with a mutation test using a changed descriptor or witness that the real checker rejects and that
the checker with the guarded constraint removed would accept. Not every soundness theorem has one
yet (for example `sha256Compress_sound`); those do not count as coverage until they do.
