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
as a canonical RFC 8949 §4.2 dCBOR descriptor (and, for large descriptors, an optional pre-lowered
`.ir` cache image emitted by `Dsig.Emit.IrCache` under dedicated TurboSHAKE256 domain `0x25`).
Rust obtains IR only from those Lean-emitted bytes, after checking either their `0x21` dCBOR pin
(`PiopDescriptor::from_canonical_dcbor`) or both their `0x21` dCBOR pin and dedicated `0x25` image
pin (`PiopDescriptor::from_pinned_cache`). Both paths validate the canonical source schema.
The image loader requires byte equality with the compiled form of that source.
The realcrypto descriptor directory contains 16 distinct canonical descriptors and two corresponding
compiled images. The pins distinguish circuit variants such as GCM block counts and linked P-256 relations.
`lake exe dsig-emit --check` compares emitter outputs to the checked-in artifacts.
For registered satisfaction fixtures, Rust recomputes Lean's expected results with its own field,
hash, codec and interpreter. The `every_pinned_descriptor_is_registered` test lists outstanding
coverage. Thirteen canonical descriptors lacked registered cases at `8a00040`, including
linked P-256 circuits, disclosed-plaintext GCM variants and the Büchi progress checker.

There are no exemptions except the functions listed in `AUTHORING_ALLOWLIST`,
`RECOMPILE_CHECK_ALLOWLIST` (`dsig-certs/src/linear.rs::compile_descriptor`, which deterministically
recompiles a Lean manifest to check byte equality against the pinned `.dsig.cbor`),
`ENGINE_TEST_FIXTURES` and `VALUE_TYPES` in `crates/dsig-piop/tests/law1_ast_gate.rs`, each with
its reason there. The gate also skips `IR_HOME` (`dsig-piop/src/ir.rs`, `ir/cache.rs`, `ir/loader.rs`,
`ir/loader/tests.rs`), where the IR types and their pinned loaders are defined. Its one other
exemption, `FFI_TRANSMUTE_ALLOWLIST`, admits `transmute` in `dsig-vulkan/src/ffi.rs` only, to cast
the `dlsym` result to Vulkan's `vkGetInstanceProcAddr` type; it covers no descriptor or IR rule. The gate is a lexical lint over the Rust sources, not a semantic proof. Rust
code that still builds relations outside that list is open work, tracked item by item in
[`notes/law1-inventory.md`](notes/law1-inventory.md); a new relation is never added to it.

Per-descriptor theorems are mostly soundness only. Completeness, where stated, is often checked on
concrete inputs rather than proved: `compileClearingR1cs_sound` is parametric soundness with
completeness checked on concrete books, and the hedge tree automaton has global soundness
(`compileHedgeTreeAutDescriptor_tree_sound`) with completeness checked on one concrete tree.

The KAT vectors are finite samples. They detect divergence between the proved Lean model and the
executed Rust; they do not prove the Rust interpreter equal to the Lean `Sat`. That refinement is
an open link in the theorem chain.

## L2: what is mechanized and what is computed

- Kernel-checked in Lean: algebraic PIOP soundness over ideal oracles and straight-line
  Fiat–Shamir extraction in the classical random-oracle model
  (`Dsig.Crypto.StraightLineExtractor`, `straightLine_fs_soundness_ratProb`).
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
