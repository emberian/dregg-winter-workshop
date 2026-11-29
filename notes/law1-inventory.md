# Law #1 inventory: constraint systems authored in Rust

Law #1: constraint systems are authored only in Lean and emitted as pinned `.dsig.cbor`
descriptors (`lean/Main.lean`, `lean/Dsig/Emit/**`, `lean/Dsig/DarkCoord/ClearingR1csEmit.lean`,
`lean/Dsig/ZkStripe/CallTree.lean`), which Rust loads through
`PiopDescriptor::from_canonical_dcbor` (`crates/dsig-piop/src/ir/loader.rs`) or, for the
dark-coord R1CS tape, through the pinned `crates/dsig-dark-coord/src/tape_loader.rs`.

This file lists every place under `crates/` where Rust itself authors a relation: an expression
tree, an R1CS row, an AIR transition, a lookup relation or a descriptor-like structure. Each row
has a verdict:

* **MOVE**: the relation must be emitted by a Lean generator with a soundness theorem, pinned,
  and loaded; the Rust builder is then deleted. Until then it is open work, tracked by name in
  `OPEN_MOVES` of `crates/dsig-piop/tests/law1_ast_gate.rs` (the gate checks each entry still
  violates, so a finished move must also delete its entry).
* **EXEMPT**: a fixed relation of a generic protocol, or a generic data type that only has the
  shape of one. Every exemption is an exact (file, function or item) entry in the gate with its
  reason (for engine self-tests, the file's `#[cfg(test)]` modules; for value types, an exact
  type), and the gate checks that each entry is needed and covers nothing outside itself.
* **OK**: not constraint authoring (witness fill, public-input fill, loaders, native checkers).
  Listed where a reader would reasonably suspect it.

Line numbers are as of the commit that adds this file.

## MOVE

| # | file:line | names | what it constrains | Lean today |
|---|---|---|---|---|
| M1 | dsig-dark-coord/src/proof.rs:36-206 | `Lin`, `QuadRow`, `MulStep`, `Tape::{alloc_bit, push_row, push_eq_zero, push_lin_eq, mul}` | sparse `a(w)·b(w) = c(w)` rows; `alloc_bit` adds `w(1-w) = 0` | the format exists in Lean (`R1csLin`, `R1csQuadRow`, `R1csTape` in `Dsig/DarkCoord/ClearingR1csEmit.lean`), with row soundness lemmas (`evalR1csQuadRow_bool`, `_linEq`, `_eqZero`) **Next step:** blocked on M4 (the last user of `TapeSink`). Then delete `Tape::{alloc_base, alloc_bit, push_row, push_eq_zero, push_lin_eq, mul, permute_poseidon2, enforce_seal}` and `TapeSink`/`Sink`'s row side, make `Relation::build_tape` the loader's only (it already is for `tape_loader::Pinned`), and move `Lin`/`QuadRow`/`MulStep`/`Tape` construction under an `IR_HOME`-style rule for `proof.rs` + `tape_loader.rs` |
| M2 | dsig-dark-coord/src/proof.rs:208-265 | `Tape::permute_poseidon2`, `Tape::enforce_seal` | width-16 Poseidon2 as rows (`x·x = sq`, `sq·x = out` per S-box, linear layers folded into `Lin`); sponge seal plus 6 limb equalities to an expected digest | Lean generator done, Rust not yet replaced: `Dsig/DarkCoord/R1csBuilder.lean` builds the permutation as rows over `Guardrail.matExternal`/`matInternal` (`permuteR`) and the seal (`sealR`: header permutation, sponge, six limb equations), with `permuteR_sound` (rows hold ⇒ outputs = `Guardrail.permuteNat` of inputs) and `sealR_sound` (rows hold ⇒ digest limbs = `sealStateNat` of header and body); teeth `tooth_permuteR_rejects_wrong_sbox` (honest KAT completion accepted, its outputs are the KAT, one S-box output moved by one rejected), `tooth_permuteR_rejects_wrong_output`, `tooth_sealR_rejects_wrong_digest`. The Rust rows stay until M4-M6 load Lean tapes; `sealStateNat` is not yet KAT-bound to `poseidon2::hash_u64s` |
| M3 | dsig-dark-coord/src/gadgets.rs:18-146 | trait `Sink` (`and_bit`, `or_bit`, `select_val`, `unpack_bits`, `is_zero_from_bits`, `lt_bounded`, `salt_u32_pair`), `TapeSink` | bit decomposition, boolean ops, is-zero, bounded `<` (<= 54 bits) as rows | Lean generators done, Rust not yet replaced: `Dsig/DarkCoord/R1csGadgets.lean` has `unpackBits`, `andBit`, `orBit`, `notBit`, `selectVal`, `isZeroFromBits`, `ltBounded` (base wires in the order `gadgets.rs` allocates them) with `unpackBits_sound` (boolean, recomposition = `bitsNat < 2^n`), `andBit_sound`, `orBit_sound`, `notBit_sound`, `selectVal_sound`, `isZeroFromBits_sound` (≤ 63 bits: `z = 1` iff all bits zero), `ltBounded_sound` (values `< 2^n`, `n ≤ 59`: `lt = 1` iff `a < b`); teeth `tooth_gadgets_reject_forgeries`. `Sink`/`TapeSink` stay until M4-M6 load Lean tapes (`ClearSink`/`MpcSink` at 148-189 are witness-only) |
| M4 | dsig-dark-coord/src/dark_fba.rs:417-686 | `BatchRelation::synthesize`, `impl Relation` | single-good bounded batch auction: tick and volume, surplus/slot ranking of marginal orders, per-order Poseidon2 seals, fill bounds | `compileClearingR1cs` in `ClearingR1csEmit.lean` is a different, simpler clearing (no seals, no ranking) **Next step (not started):** the tape depends on statement data (the tick, the volume, every note bit through `xor_cbit`, the epoch, each order digest, the slot count, and the `volume > 0` branch), so the Lean generator needs them as public wires as `DispatchBalance`/`DispatchLocal` do: notes as two `u32` limbs bit-decomposed in circuit (the `xor_cbit` terms become products with the note bits), the branch as a public bit, the seals through `sealWordsR` with the slot a constant per position. Shapes: the tests' `N`; the bench's `N = 64..1024` would be multi-MB pinned tapes, so either the bench moves to emitted shapes or the emission becomes per-slot templates |
| M5 | ~~dsig-dark-coord/src/dark_dispatch.rs:164-480~~ | ~~`Local::synthesize`, `lookup_val`, `bit_eq3`~~ | per-provider 3-period 2-bus unit commitment; backward Bellman table certifies lower bounds; seals | **Rust side done, soundness theorem open.** `Dsig/DarkCoord/DispatchLocal.lean` `localCircuit` (epoch, slot, prices, plant and port digests as public wires; the plant opening, its validity, the plan's step legality, the cost table, the Bellman inequalities, the port seal), emitted as `descriptors/dispatch_local.dsig.cbor`, loaded by pin through `tape_loader::Pinned`; the Rust rows are deleted, the witness fill is `Local::base` over `witness::Fill`. Evidence: `dark_dispatch::tests::local_circuit_rejects_ramp_and_bellman_violations` (honest certificate verifies, wrong slot rejected; a ramp violation and an inflated lower bound with the port resealed fail to prove), `full_local_and_shared_proofs_certify_positive_gap`. Proved so far (`Dsig/DarkCoord/DispatchLocalSound.lean`): `inStepR_sound` (the step-legality indicator is `inStepNat`, i.e. `Plant::step` negated), `bitEq3R_sound`, `lookupR_sound`, `costsR_sound`, `evalR1csLin_shiftedPrice` (for `i16` public prices, `PricesI16`), `bellPriorR_sound` / `bellNextR_sound` (for every legal `prior → next`, `dp[t][prior] ≤ costs[next] + SHIFT - next · price + dp[t+1][next]`), `periodR_sound` (one period: the plan level is a legal step, injections and cost advance, the period's Bellman inequalities hold). **Open:** `plantR_sound` (packed plant limbs, plant seal, `PlantOk`; a first attempt over the `zipIdx`-built `PlantH.packedLo` timed out in the kernel: next, write `packedLo` as an explicit thirteen-term list, re-check the emitted bytes are unchanged, and evaluate it term by term), the fold over the three periods, and the top-level `localR_sound : evalR1csTape localCircuit.tape w = true → PricesI16 w price → LocalSpec w price` composed as in `balanceR_sound` |
| M6 | ~~dsig-dark-coord/src/dark_dispatch.rs:574-672~~ | ~~`Balance::synthesize`~~ | aggregate bus balance across providers, packed ports, seals | **done**: `Dsig/DarkCoord/DispatchBalance.lean` `balanceCircuit n` (statement data as public wires: epoch limbs, demand, gap cap, digest limbs), `balanceR_sound : evalR1csTape (balanceCircuit n).tape w = true → BalanceSpec n w` (openings exist, in range, sealing to the public digests, cells summing to the demand, `gap - (Σ cost - Σ lower) < 2^52`); emitted as `descriptors/dispatch_balance_2.dsig.cbor` (format `R1csCircuit`, `Dsig/DarkCoord/R1csCircuit.lean`, canonical-pin theorem), loaded by pin through `tape_loader::Pinned` / `PinnedWitness`; `Balance::synthesize` deleted, witness fill `Balance::base`. Evidence: `dark_dispatch::tests::full_local_and_shared_proofs_certify_positive_gap` (honest 3-role proof verifies; tight gap, wrong demand rejected), `tape_loader::tests::emitted_circuits_are_pinned_and_seal_matches_lean` (pin, byte and name tampering rejected; `sealWordsNat` = `hash_u64s` on emitted samples). Only the shape `n = 2` is emitted |
| M7 | dsig-hypergraph/src/open_hypergraph.rs:43-308, 920-1005 | `Op`, `QTerm`, `Op::for_each_term`, `OpenHypergraph`, `Builder` | a second circuit IR over `F_p`: every op but `Lookup` is a degree <= 2 polynomial relation, with its own builder and provers | **foundation landed, move open.** `Dsig/Hypergraph/Ir.lean` mirrors `Sort`, `Op`, `QTerm`, `for_each_term` (`Op.terms`) and the CSR `Hg`; the relation `Hg.Holds`; the evaluator with `evalWires_holds`, `evalWires_unique`, `evalWires_complete` (ordered graphs). `Net.lean`: netlists and their CSR image (`toHg_edgeList`, `holds_toHg_iff`). `Terms.lean`: closed forms of every port polynomial. `Encode.lean`: dCBOR with `decodeHg_encodeHg`, `encodeHg_decodeHg`, `hgCborWire_canonical_pin`. `Fixtures.lean` mirrors the Rust builder and SplitMix64 draw for draw (`recurrence_step`, `recurrence_readout`); `Main.lean` emits `dsig-hypergraph/descriptors/test_circuits.dsig.cbor` + `tests/kat/hypergraph_kat.txt`; `src/open_hypergraph/loader.rs` loads by pin; `tests/hypergraph_kat.rs` checks Rust eval = Lean eval, Lean fixtures = Rust builders byte for byte, and teeth (pin, canonical form, out-of-range wire, wrong sort, cycle, changed coefficient). Still open: `Builder` and the public fields stay until M8-M16 have moved (they are its only users) |
| M8 | dsig-hypergraph/src/optic_adjoint.rs:74-206 | `to_optic` | derives the reverse-mode adjoint circuit of a hypergraph in Rust | **reverse leg moved; Rust `to_optic` still has four callers, move open.** `Dsig/Hypergraph/Adjoint.lean`: `jvpEdges`, `revEdges` read off `Op.terms`, `rev_is_transposed_jacobian`. `Dsig/Hypergraph/Optic.lean`: `toOptic` lays the reverse pass out as a netlist with the Rust residual table. `Dsig/Hypergraph/OpticSound.lean`: `toOptic_rev_eval` (the reverse leg evaluates to `revEdges` on the `Field` inputs, `0` on `Index` inputs) and `toOptic_vjp` (`⟨q, J dx⟩ = ⟨rev(v, q), dx⟩`), no new axioms, `decide` teeth. `OpticEmit.lean`: `opticHyps_spec` (the emitter's check implies the theorem's hypotheses); `Main.lean` emits `dsig-hypergraph/descriptors/optics.dsig.cbor` (the optics of the 104 differentiated test circuits, pin `311078e7…7ca7`) and `tests/kat/optic_kat.txt`; `open_hypergraph/loader.rs` `load_pinned_optics`/`test_optic`/`optic_of` load them (legs must fit together); `tests/optic_kat.rs`: Rust `vjp` = Lean reverse leg on every optic, teeth (pin, ill-fitting legs, unpinned source, changed reverse coefficient caught by the KAT); `tests/optic_adjoint.rs` uses only pinned optics. Still open: `to_optic` is called by `reverse_ad_grad::training_step` (M13), the `ternary_bonsai` Hadamard test (M12), `examples/bench.rs` (M16) and, through `training_step`, `pancake_catena_weld::agentic_pipeline`; each moves to `optic_of` once its circuit is emitted, then `to_optic` is deleted |
| M9 | dsig-catena/src/lower.rs | `catena_to_region`, `RegionBackend` | lowers the runtime graphs of the upstream catena-lang compiler (`report.unpacked_products`) to regions: `u64` word nodes, `Gamma` for `core.if`; the gadgets are M11's | none |
| M10 | (closed) | | the in-tree `.hex` front end is deleted: the upstream catena-lang compiler (elaborator, metacat type checker, closure conversion) produces the graphs M9 lowers | n/a |
| M11 | dsig-hypergraph/src/pancake_catena_weld.rs:147-170, 1077-2796, 3443-3569 | `PExp`, `Region`, `RegionBuilder`, `pan_to_region`, `Lower::{alloc_ranged, check_range, bits_of}`, `range_table`, `lower_region_to_circuit` | Pancake/RVSDG word semantics as `F_p` circuits: 8-bit limb Shout range checks, bit decomposition, comparisons, div/rem | partial: `Dsig/Compiler/RegionDescriptor/Compile.lean` (`compileRegion`, proved) and `Dsig/Compiler/PanCatenaWeld.lean`; neither is emitted by `Main.lean`, no `.dsig.cbor` |
| M12 | dsig-hypergraph/src/ternary_bonsai.rs:159-201, 515-924 | `construct_hadamard_hypergraph`, `prove/verify_bonsai_*` | Hadamard-1024 butterfly circuit; `y = Scale(W·R(x))`; trit validity `w(w-1)(w+1) = 0` as a shifted-product zerocheck (`prove_eq_shifted_product`, 768-772) | none |
| M13 | dsig-hypergraph/src/reverse_ad_grad.rs:39-185 | `splice`, `training_step` | SGD step circuit `(y, L, g_W, g_x, W')` | **Lean construction and theorem landed, move open.** `Dsig/Hypergraph/Splice.lean`: `splice` (Rust `splice`) and `splice_spec` (an ordered netlist copied into a composite evaluates to its own values under the wire map). `Dsig/Hypergraph/TrainingStep.lean`: `trainingStep net nP eta` (Rust `training_step`: forward leg, `y - t`, `1/2 Σ (y - t)²` as a balanced tree, reverse leg, `W - eta g_W`), `trainingStep_eval` (the step evaluates and outputs `y`, `L`, `g = revEdges ... (y - t)` on the inputs, `W - eta g_W`, under the emitter's checks) and `stepGrad_is_transposed_jacobian` (`⟨y - t, J dx⟩ = ⟨g, dx⟩` with `J = jvpEdges` at `v`), no new axioms, a `decide` tooth; `tests/reverse_ad_grad.rs` checks every output of the Lean step against the Rust step on the `grad_*` circuits (`tests/kat/step_kat.txt`). Not proved anywhere: that `jvpEdges` at an evaluation is the derivative of the evaluated function (checked numerically by `tests/optic_adjoint.rs`). Still open: emitting the steps the tests, benches and `chained_training` use (the `grad_*` fixtures and the LoRA blocks, which need M12's Hadamard and Bonsai generators) and replacing Rust `training_step`/`splice` by a pinned lookup |
| M14 | dsig-hypergraph/src/chained_training.rs:88-158 | `chain_step` | link circuit `W_t - η·g_t - W_{t+1} = 0` | none |
| M15 | dsig-hypergraph/src/slotted_egraph.rs:983-1100 | `extract_hypergraph` | compiles the cheapest extracted e-graph term into an `OpenHypergraph` | certificate checker only (`Dsig/Compiler/SlottedEgraph.lean`) |
| M16 | dsig-hypergraph/tests/{open_hypergraph,optic_adjoint,chained_training}.rs, examples/bench.rs, examples/pancake_catena_pipeline.rs | per-test circuits, bench circuits | test and bench circuits for the hypergraph provers | **partly moved.** The generators of `tests/common/mod.rs` (`random_circuit`, `layered_circuit`, `recurrence`) are deleted: `Dsig.Hypergraph.Fixtures` mirrors them draw for draw (checked byte-equal to the Rust builders in c0bd231 before deletion), `testNets` emits one family per test into `test_circuits.dsig.cbor` (170 circuits, one pin), every test loads its circuits with `test_circuit(name)`, and the KAT checks Rust eval = Lean eval on each. `tests/optic_adjoint.rs` builds nothing: its linear and `Index` cases are fixtures (`opticLinearNet`, `opticIndexNet`) and it differentiates only through pinned optics. Still open: the hand-built circuits inside `tests/open_hypergraph.rs` (compose, refusal, lookup and specialization cases), `tests/chained_training.rs` (the LoRA block, waits on M13), `examples/bench.rs`, `examples/pancake_catena_pipeline.rs` (waits on M11). The refusal cases build graphs the loader rejects, so they move as byte-patch teeth like `tests/hypergraph_kat.rs` |
| M17 | dsig-agg/src/wiring.rs, dsig-agg/src/wiring/relation.rs | `public_columns`, `Relation::{from_descriptor, for_each_perm}`, `prove`/`verify` | GF(2) wiring equations of the WOTS+C/Merkle aggregate (padding, sponge chaining, digest copies, expected digests) | **done (interpreter route).** The call list now only fills the public columns of the pinned `wots_merkle_wiring` descriptor (`public_columns`: constants incl. `pad10*1` and zero capacity, copy sources, continuation flags, expected bytes). `relation.rs` reads the equations off the loaded descriptor: `kin.bit`/`kout.bit` of its Keccak call are the boundary table, `block`/`prev` are eliminated (bound on active rows of the LinMem buses by one-to-one key matching, free elsewhere), each row's gates are enumerated over booleans and projected; shapes the sumcheck cannot prove exactly are refused. The Rust derivation of chaining, copy and expected-digest equations (`for_each_perm`) is deleted. Lean (`Dsig/Emit/WotsMerkleWiring.lean`): `compileWotsMerkleWiringDescriptor_sound` (existing), plus `wiringKinRow_iff`, `wiringKoutRow_iff` (the row relations the interpreter projects), `compileWotsMerkleWiringDescriptor_eq_resize` (gates and buses do not depend on `logRows`), mutants `wotsMerkleWiringMutants` emitted to `dsig-agg/tests/descriptors/` with `#tooth`s. Rust: `row_classes_are_the_lean_row_relations_projected`, `honest_assignment_satisfies_every_descriptor_gate_and_bus` (the descriptor's own gates and buses over `Fp` on all 2^18 rows), and teeth with the Lean mutants loaded by pin (forged digest copy / root / continuation accepted without `digest_copy` / `root_bit` / `sponge_xor`, rejected with the pinned descriptor; missing booleanity refused). **Open:** no Lean theorem yet states the elimination itself (eliminated equations and one-to-one keys imply `∃ block prev, Sat`); that step is the Rust interpreter's argument (`relation.rs` module doc) |

The gate (`crates/dsig-piop/tests/law1_ast_gate.rs`) finds M1-M16 by shape and lists their
files in `OPEN_MOVES`. M17 had no expression, row or closure value to find (the relation was
specialized GF(2) sumcheck arithmetic), so it was tracked here only.

M1-M6 share one obstacle: every dark-coord relation seals its ports with Poseidon2 rows (M2) and
uses the bit gadgets (M3). Those two have to exist as Lean R1CS generators with soundness
(rows hold implies output wires = `permute` of input wires; bits are boolean and recompose) before
any one relation can move. M7-M16 share another: the hypergraph provers consume an
`OpenHypergraph` value built in Rust; the move is a Lean emitter for that IR plus a pinned loader,
after which the builders become Lean programs.

State of M7-M16. The IR, its relation, the evaluator theorems, the wire form, the pinned loader
and the KAT exist (M7 foundation); the shared test circuits are fixtures (M16, part); the reverse
pass is laid out as a hypergraph in Lean, proved to compute `Jᵀ q` for `J = jvpEdges`, emitted
and loaded by pin (M8, all but deleting `to_optic`); the training step is a Lean netlist with its
value theorem, checked equal to the Rust step on the `grad_*` circuits (M13, not emitted). Not
proved anywhere: that `jvpEdges` at an evaluation is the derivative of the evaluated function.
The remaining order, each step unblocking the next:
1. M12: `construct_hadamard_hypergraph` as a Lean generator with the theorem that it computes
   `inv_s H_k (signs * x)` (against `Dsig.Category.HypergraphOptic.hadamard`); the
   `TernaryGroupMatrix::sample_bonsai_layer` sampler, `dense_ternary` and
   `LoraBonsaiBlock::hypergraph` mirrored in Lean draw for draw (they are data, like the
   SplitMix64 fixtures); emit the LoRA shapes the tests use (`8 x 128`, seed 77, rank 2, block
   64, with and without the square), the Hadamard-1024 case of the `ternary_bonsai` test, and their
   optics. The bonsai trit zerocheck is prover arithmetic (like M17) and needs its own treatment.
2. M13: emit `trainingStep` for every `(f, nP, eta)` the tests, `bench_reverse_ad_grad`,
   `chained_training` and `agentic_pipeline` use (adding `hres`, `hfield` to the emitter's
   checks), load them by pin, and replace Rust `training_step`/`splice` by the lookup.
3. M8: switch the remaining `to_optic` callers (`examples/bench.rs` needs its recurrence and
   layered shapes emitted, M16) to `optic_of`, then delete `to_optic`.
4. M14: `chain_step` is step 2 plus `W' - W_next`.
5. M15: a Lean extraction from the terms of `Dsig/Compiler/SlottedEgraph.lean` to a `Net`.
6. M9-M11: the `.hex` and Pancake front ends (the catena front end is moving to the
   `dsig-catena` crate).
When all have moved, `Builder` and the public fields of `OpenHypergraph` go, and
`open_hypergraph.rs` with `open_hypergraph/loader.rs` becomes an IR home under the `IR_HOME`
rules.

## EXEMPT

| file | what | why it is not authoring |
|---|---|---|
| dsig-keccak-gkr/src/layers.rs `ChiGate` | Keccak-f[1600] chi gate | fixed FIPS 202 permutation of the GKR coprocessor (existing entry, now item-scoped) |
| dsig-piop/src/protocol.rs `gate_combination` | gate batching | descriptor interpreter: combines the loaded descriptor's gates (existing entry, now fn-scoped) |
| dsig-piop/src/zk.rs `prove_zk` | the masked LogUp-leaf closure | descriptor interpreter (zero-knowledge path): evaluates the loaded descriptor's bus terms |
| dsig-piop/src/logup.rs `layer_sum`, `verify` | `(p0 q1 + p1 q0, q0 q1)` | the fixed fractional-sum layer of the generic LogUp GKR argument |
| dsig-ring-switch/src/prover.rs `prove_with_aux_columns`, `eval_stage2_point` | `z·b·(w1 + γ·eqt·(1 - b))` and its stage-2 evaluation | the fixed relation of the ring-switching protocol (bit-booleanity folded into the opening) |
| dsig-twist/src/protocol.rs `prove_lanes`, `prove_with_statement` | lane batching `v0·Σ e_c v_c`, read/write summand | the fixed relations of the generic Twist memory argument |
| dsig-dark-coord/src/tape_loader.rs `load_pinned_clearing_tape`, `load_pinned_circuit`, `parse_tape`, `pinned_circuit`, `build_tape` | builds `Tape`/`QuadRow`s | the pinned loader of the Lean-emitted clearing tape and circuits: rows come only from the pinned bytes |
| dsig-field/src/sumcheck.rs, dsig-piop/src/sumcheck.rs, dsig-binfield/src/ext.rs (`#[cfg(test)]` modules only) | random test relations | self-tests of the generic sumcheck engines against brute force; no verifier accepts them. Exempt only inside `#[cfg(test)]` modules |
| dsig-field/src/dcbor.rs `Cbor`, dsig-piop/src/dcbor.rs `Cbor` | recursive value trees | the dCBOR codec's value type: maps and arrays of values, no arithmetic meaning. Exempt as exact (file, type) pairs |
| dsig-vulkan/src/ffi.rs | `transmute` | Vulkan `dlsym` ABI (existing entry, transmute rule only) |

## OK (suspected, not authoring)

| file:line | what | note |
|---|---|---|
| dsig-dark-coord/src/tape_loader.rs:20-22, 316-341 | pinned loader of the Lean clearing tape (`CLEARING_R1CS_PIN`) | it constructs `QuadRow`s from the pinned bytes; it is the tape IR's loader. When M1-M6 land, `proof.rs` + `tape_loader.rs` become the tape IR home under the same rules as `IR_HOME` |
| dsig-dark-coord/src/poseidon2.rs:14-137 | native and MPC Poseidon2 | permutation evaluation, not rows. Same width, rate, S-box, rounds and matrices as `GuardrailDescriptor.lean`; constants come from a TurboSHAKE256 XOF stream (line 28) while Lean has 150 literals; item P1 binds the two |
| dsig-hypergraph/src/shout_lookup.rs, row_sis.rs, optic_shout.rs | Shout read-checking, Ajtai commitment, the Optic + Shout prover | generic protocol / checker; the tables they check come from M7-M16 |
| dsig-certs/src/{farkas_circuit, tropical_circuit, nfa_absence}.rs | witness fill | descriptors from `CertLpDescriptors.lean`/`CertDescriptors.lean`, loaded in `dsig-certs/src/pinned.rs` |
| dsig-certs/src/atl_tropical.rs:27-85 | `StrictBelow`, `check_before_bound` | a native mirror of `Dsig.Piop.checkBeforeBound`, not a proved relation. Its doc says it was "renamed for the workspace Law #1 lexical gate"; the shape gate does not look at names, and the type is not constraint-shaped |
| dsig-certs/src/regex.rs, nfa_absence.rs:220-250 | regex to Glushkov NFA | builds the automaton parameter, which Lean compiles (`dsig-emit nfa`) |
| dsig-zkstripe/src/descriptors.rs:8-17 | pinned loads of `zkstripe_{json,policy,exfil}.dsig.cbor` | emitted by `Dsig/ZkStripe/CallTree.lean` |
| dsig-zkstripe/src/datalog.rs:228-264 | `authorization_program` | a Datalog policy evaluated in the clear, never proved; not a constraint system |
| dsig-realcrypto/src/{sha256,aes128_gcm,p256_ecdsa}_circuit.rs | witness fill | descriptors loaded in `dsig-realcrypto/src/pinned.rs` |
| dsig-agg/src/guardrail_envelope.rs | witness fill for `guardrail_{turn,genesis}.dsig.cbor` | emitted by `GuardrailDescriptor.lean` |
| dsig-spine, dsig-twist, dsig-compress, dsig-whir, dsig-lattice-pcs, dsig-binfield/src/pcs.rs | generic protocol / PCS machinery | — |

## Open items that are not moves

* **P1 (Poseidon2 single source), closed.** `Dsig.Emit.Kat.poseidon2KatLines` writes the Lean
  `roundConstants` (all 150) and `permuteNat` on four inputs (the shared KAT input, zero,
  all-`(p - 1)`, a spread of large residues) into `dsig-dark-coord/tests/kat/clearing_r1cs.kat.txt`;
  `poseidon2::tests::round_constants_and_permutation_match_lean` checks the XOF-derived Rust
  constants equal that list in application order and that every output limb matches. The Rust
  constants are still derived by the XOF rather than read from Lean: two derivations bound by a
  test, not one.
