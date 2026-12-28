//! The Law #1 tripwire: no crate under `crates/` hand-constructs constraints in Rust.
//!
//! Type privacy in `dsig_piop::ir` is the enforcement (no IR value exists that did not come
//! from a pinned descriptor); this scanner is the CI tripwire for the ways around it. Rules see
//! code with comments and string literals lexed out, so prose and test data do not trip code
//! rules and code does not hide in strings.
//!
//! Most rules look at the SHAPE of types and code, not at names, so renaming a builder does not
//! get it past the gate (`shape_checks_bite_where_names_do_not` plants builders with innocuous
//! names that the old name-only rules accepted). A small item parser over the token stream finds:
//! * `recursive-expression-type`: an enum (or struct) recursive through its own type, directly or
//!   through other items of the file, with a sum/product-shaped node (two recursive children, a
//!   vector of them, or a partner struct of its cycle that has one) and a scalar leaf (an
//!   integer, a field element, or a generic parameter bounded by an arithmetic trait);
//! * `index-arena-expression-type`: an enum with a two-index node and a field-element leaf;
//! * `sparse-row-type`: a struct or enum variant with three sparse linear forms (`Vec<(index,
//!   F)>`, `Vec<Term>` for a two-field index/field struct, `BTreeMap<index, F>`, or a struct or
//!   alias holding one, possibly boxed), or a tuple `(L, L, L)` / array `[L; 3]` of them anywhere
//!   in a type: an R1CS row;
//! * `returns-` / `mutates-` / `constructs-constraint-value`: a function returning such a type, a
//!   raw A/B/C row tuple, or any type holding one (propagated to a fixpoint through owned and
//!   `&mut` fields, per crate and through `use` and qualified paths); a function or closure taking
//!   one by `&mut` (including `&mut self` in its `impl`); or an expression `X::f(..)`,
//!   `X::Variant(..)` or `X { .. }` (not a pattern) building one;
//! * `gate-polynomial-fn` / `gate-polynomial-closure`: a function from a field-element row to a
//!   field element or `bool`, or a closure, whose body multiplies two fixed positions
//!   (`w[0] * w[1]`, `w[A] * (w[1] - w[2])`, or a local bound to a fixed read);
//! * `ir-constructed-outside-loader` also through `use ..::ir::X as Y` and `type Y = X`;
//! * `descriptor-dcbor-built-in-rust`: a dCBOR value built (not matched) in a file that loads
//!   descriptors.
//!
//! The name rules of the earlier gate (AST words in type names, builder verbs, polynomial
//! names), descriptor text, pins and `transmute` rules remain.
//!
//! Exemptions are explicit lists (no globs; every entry must exist and must actually need its
//! exemption, so adding one is a visible, tested diff):
//! * [`IR_HOME`]: the IR and its loader, the only place IR types are defined and constructed.
//!   It is held to stricter rules instead: private fields, no public constructors, no
//!   `Default`/`Clone`/`From` builders.
//! * [`AUTHORING_ALLOWLIST`]: named functions and items that evaluate fixed polynomials as part
//!   of a generic protocol (the descriptor interpreters, the FIPS 202 `Keccak-f[1600]`
//!   coprocessor, the LogUp GKR layer, ring switching, the Twist memory argument). Exempt only
//!   from the authoring rules, and only inside those items.
//! * [`TAPE_HOME`]: the named items of the dark-coord R1CS tape and its prover, and of the
//!   pinned loader that is the tape's only constructor. Exempt from the authoring rules, only
//!   inside those items (functions, types, `Type::method`s); the rest of those files is scanned.
//! * [`SCOPED_HOMES`]: the named items of a Rust IR whose values are not circuits by themselves
//!   (the weld's `Region` IR), and of translators that build its values (the Pancake front
//!   end). Each entry also names the constraint-shaped types its items may name: an item that
//!   names another (a circuit type, say) loses its exemption and fails `scoped-home-foreign-type`,
//!   so a translator builds regions and never circuits. The rest of the file is scanned.
//! * [`ENGINE_TEST_FIXTURES`]: generic engines whose `#[cfg(test)]` modules check random
//!   relations against brute force; only lines inside those modules are exempt.
//! * [`NAMED_OTHERWISE`]: types whose name has a word of the IR and whose meaning has not; exempt
//!   from the name rule alone.
//! * [`CAPTURES`]: public chain data that tests read.
//! * [`VALUE_TYPES`]: exact `(file, type)` pairs of generic value trees (the dCBOR value).
//! * [`FFI_TRANSMUTE_ALLOWLIST`]: the raw Vulkan dynamic loader, whose `dlsym` ABI requires
//!   converting a data pointer to the function-pointer type named by the Vulkan registry, and a
//!   struct of words read as its words. Exempt only from the `transmute` rule, not from
//!   descriptor or IR-construction checks.
//!
//! [`OPEN_MOVES`] is not an exemption: it names the items that still author relations in Rust
//! (`notes/law1-inventory.md`) with their pinned site counts, which `open_moves_are_still_open`
//! reports and checks, so adding a site to an open item fails the gate.
//!
//! A descriptor that a file includes is one that a registered emission job writes, so its
//! bytes are the output of a program of this tree (`scripts/check-artifacts` refuses a commit that
//! also tracks them); any other needs its hash beside the include (`unpinned-descriptor-include`).
//!
//! Known blind spots (the gate is a tripwire over syntax, not a type checker): a relation that
//! exists only as specialized prover arithmetic, with no expression, row or closure value, has no
//! shape to find and can be tracked in the inventory only (the GF(2) wiring sumcheck of
//! `dsig-agg/src/wiring.rs`, inventory M17, was one until it read its equations from the pinned
//! `wots_merkle_wiring` descriptor); a builder reached only through a function in another file and
//! method calls on its result, without naming the type, is seen at the function's definition, not
//! at the call; a row type whose index or coefficient is a type the gate cannot identify as an
//! integer or a field element is not a sparse form.

use std::collections::{HashMap, HashSet};
use std::path::{Component, Path, PathBuf};
use std::sync::{Arc, LazyLock, Mutex, OnceLock};

/// Where IR types live. Relative to `crates/`.
const IR_HOME: &[&str] = &[
    "dsig-piop/src/ir.rs",
    "dsig-piop/src/ir/loader.rs",
    "dsig-piop/src/ir/loader/tests.rs",
];

/// The dark-coord R1CS tape (`Lin`, `QuadRow`, `MulStep`, `Tape`): the items that define it and
/// prove over it, and the items of the pinned loader, its only constructor (rows only from the
/// Lean-emitted bytes, placed as `R1csPlace.place` does),
/// as (file, items, reason). An item is a free function or a type by name, or `Type::method` for
/// a method of an `impl` or `trait` block ([`tape_items`]). The authoring rules are waived only
/// inside those items; the rest of each file is scanned, so a new function there that builds,
/// returns or mutates a tape value fails the gate, as it does everywhere else. Relative to
/// `crates/`.
const TAPE_HOME: &[(&str, &[&str], &str)] = &[
    (
        "dsig-dark-coord/src/proof.rs",
        &[
            "QuadRow",
            "Relation::build_tape",
            "Tape::finalize_layout",
            "Tape::new",
            "prove",
            "prove_local",
            "prove_role",
            "read_checked",
            "satisfied",
            "satisfied_base",
            "verify",
        ],
        "the tape and its prover",
    ),
    (
        "dsig-dark-coord/src/tape_loader.rs",
        &[
            "PinnedFba::build_tape",
            "ProvedClearingRelation::build_tape",
            "batch_tape",
            "load_pinned_circuit",
            "load_pinned_clearing_tape",
            "parse_tape",
            "pinned_circuit",
            "place::assemble",
            "place::place",
            "tests::TickLiar::build_tape",
        ],
        "the pinned loader and composer of Lean templates",
    ),
];

/// Item-scoped homes, as (file, items, the constraint-shaped types the items may build, the ones
/// they may only name, reason). As for [`TAPE_HOME`], the authoring rules are waived only inside
/// the named items (same item names, checked the same way: each needed, unique, waiving nothing
/// outside itself). An item gets no waiver, and each offending token fails
/// `scoped-home-foreign-type` (which no list waives), when it
/// * names a constraint-shaped type outside both lists (through an alias too);
/// * uses a name-only type as a path (`OpenHypergraph::identity(..)`, outside patterns);
/// * calls, as a method, a constructor of a shaped type it may not build: a method of that
///   type's `impl` taking `self` and returning it or `Self` by value (`g.tensor(&h)`,
///   `c.hg.restrict(..)`), unless a type it may build has a method of that name.
/// A file may have several entries (an IR, its translators, its pinned lookups); entries are
/// sorted by file, and an item is in one entry. What is not seen: a value built by a free
/// function defined elsewhere and only called here (that function is scanned where it is
/// defined), and constructors a type gets from derives or traits (`clone`). Relative to `crates/`.
const SCOPED_HOMES: &[(&str, &[&str], &[&str], &[&str], &str)] = &[
    (
        "dsig-hypergraph/src/open_hypergraph.rs",
        &[
            "Builder::edge",
            "Builder::edge_into",
            "Builder::finish",
            "Builder::input",
            "Builder::new",
            "Builder::output",
            "Builder::wire",
            "Op",
            "Op::for_each_term",
            "Op::is_quadratic",
            "Op::source_sort",
            "Op::with_at",
            "OpenHypergraph::empty",
            "OpenHypergraph::identity",
            "OpenHypergraph::ops",
            "OpenHypergraph::restrict",
            "OpenHypergraph::singleton",
            "OpenHypergraph::specialize_and_cse",
            "OpenHypergraph::swap",
            "QTerm",
            "tests::eval_matches_terms",
            "tests::regression_netlist_payload_lengths",
        ],
        &["Builder", "ConsTable", "Op", "OpenHypergraph", "QTerm"],
        &[],
        "the hypergraph IR (`Dsig.Hypergraph.Ir`: `Sort`, `Op`, `QTerm`, `Op.terms`, the CSR `Hg`, its relation and evaluator; the pinned loader is the only source of its circuits, tests/hypergraph_kat.rs checks Rust eval against Lean eval): its op and term types, `for_each_term` and the op accessors, the private `Builder`, the symmetric monoidal structure (`empty`, `identity`, `swap`, `singleton`), `restrict` and `specialize_and_cse`, and its unit tests",
    ),
    (
        "dsig-hypergraph/src/pancake_catena_weld.rs",
        &[
            "Node",
            "Region::par",
            "Region::seq",
            "RegionBuilder::call",
            "RegionBuilder::constant",
            "RegionBuilder::finish",
            "RegionBuilder::new",
            "RegionBuilder::push",
            "RegionBuilder::push1",
            "RegionBuilder::word",
            "box_region",
            "tests::gamma_same_wire_width_is_max_of_arms",
            "tests::pinned",
            "tests::regression_port_and_carry_mismatches_rejected",
        ],
        &["Node", "Region", "RegionBuilder"],
        &["OpenHypergraph"],
        "the Region IR (`Dsig.Hypergraph.Weld.Region`; Rust `Region::check` agrees with Lean `Region.check` on every pinned region and on the refusal cases, tests/weld_regions.rs `region_check_agrees_with_lean`): its node type, its composition operations and builder, the single-box region around a given hypergraph, and its unit tests; a region is not a circuit, the circuits are the pinned Lean lowering (`lowerChecked`)",
    ),
    (
        "dsig-hypergraph/src/pancake_catena_weld.rs",
        &["lora_forward", "lower_region_to_circuit", "pinned_entry", "prove_region"],
        &[],
        &["OpenHypergraph", "PinnedRegionCircuit", "Region", "RegionCircuit"],
        "dynamic Lean compiler bridge and lookups, which build nothing: `lower_region_to_circuit`, `prove_region`, `pinned_entry`, and the LoRA model circuit (`lora_forward`)",
    ),
    (
        "dsig-hypergraph/src/pancake_catena_weld.rs",
        &[
            "PExp",
            "PStmt",
            "PanLower::arm",
            "PanLower::body",
            "PanLower::call",
            "PanLower::counted_loop",
            "PanLower::exp",
            "PanLower::stmts",
            "PanProgram::get",
            "Parser::args",
            "Parser::exp",
            "Parser::exp_add",
            "Parser::exp_and",
            "Parser::exp_base",
            "Parser::exp_cmp",
            "Parser::exp_eq",
            "Parser::exp_load",
            "Parser::exp_mul",
            "Parser::exp_or",
            "Parser::exp_shift",
            "Parser::exp_xor",
            "Parser::left_assoc",
            "Parser::prog",
            "Parser::program",
            "Parser::stmt",
            "agentic_pipeline",
            "pan_to_region",
            "parse_pancake",
            "tests::helpers_prog",
        ],
        &["AgenticPipeline", "Node", "PExp", "PFun", "PStmt", "PanProgram", "Region", "RegionBuilder"],
        &[],
        "translators, which build regions and never circuits: the Pancake front end (its AST `PExp`/`PStmt`, the parser, and `pan_to_region` through `PanLower`), the agentic pipeline's composition of Pancake regions with a dynamic Lean training step, and their unit tests. The Arrow 2 emitter (`Emitter`, `emit_pancake_source`) reads regions and authors nothing the gate sees, so it has no entry",
    ),
    (
        "dsig-hypergraph/tests/open_hypergraph.rs",
        &[
            "compose_is_a_pushout_on_wires",
            "specialization_folds_constants_and_shares_subterms",
            "specialization_turns_known_matrices_into_matvec_and_known_indices_into_constants",
            "tensor_and_compose_denote_product_and_composite",
        ],
        &["Op", "OpenHypergraph"],
        &[],
        "tests of the hypergraph IR's own operations on pinned circuits: `identity`, `swap` and `singleton` in the category laws, and `Op` patterns of specialized graphs",
    ),
];

/// Constructor methods a [`SCOPED_HOMES`] item of the file may call although they return a type
/// it may not build, as (file, `Type::method`, reason): a method of a type it may build has the
/// same name, and the gate cannot tell the receivers apart. Each is checked to be such a
/// collision and to be needed; a new collision (say a `Region::compose` beside
/// `OpenHypergraph::compose`) is not excused until it is listed here.
const SCOPED_COLLISIONS: &[(&str, &str, &str)] = &[
    (
        "dsig-hypergraph/src/open_hypergraph.rs",
        "Build::finish",
        "the hypergraph `Builder::finish`; the model loader's `Build` is private to clear_infer.rs",
    ),
    (
        "dsig-hypergraph/src/open_hypergraph.rs",
        "RegionBuilder::finish",
        "the hypergraph `Builder::finish`; this file does not import the weld's `RegionBuilder`",
    ),
    (
        "dsig-hypergraph/src/pancake_catena_weld.rs",
        "Build::finish",
        "the regions' `RegionBuilder::finish`; the model loader's `Build` is private to clear_infer.rs",
    ),
    (
        "dsig-hypergraph/src/pancake_catena_weld.rs",
        "Builder::finish",
        "the regions' `RegionBuilder::finish`; the hypergraph `Builder` is private to open_hypergraph.rs",
    ),
];

/// Functions allowed to contain fixed constraint polynomials, as (file, functions, reason); the
/// waiver covers exactly those functions' lines. A name with `::` is that of [`TAPE_HOME`]'s
/// items; one without is every function or type of that name in the file. Relative to `crates/`.
const AUTHORING_ALLOWLIST: &[(&str, &[&str], &str)] = &[
    ("dsig-binfield/examples/time_tensor.rs", &["History::prove"], "a measurement: the fixed products of a tensor opening; nothing else calls it"),
    ("dsig-catena/examples/pin_kernels.rs", &["main"], "writes the bundle of kernels that the Lean compiler lowered"),
    ("dsig-catena/src/bridge.rs", &["catena_to_region"], "loader of Lean-lowered Catena regions from dsigc: builds Region values only via region_of_lean_term"),
    ("dsig-catena/src/umem_program.rs", &["catena_umem_program", "tests::the_compiled_group_delta_kernel_is_the_pinned_umem_program"], "a Catena definition lowered by the Lean compiler, given to the port checker; and the test that it is the pinned one"),
    ("dsig-catena/tests/shipped_pins.rs", &["the_shipped_kernels_are_what_the_compiler_gives_now"], "test: the shipped kernels are what the Lean compiler gives"),
    ("dsig-catena/tests/weld_pins.rs", &["edited_region_is_refused", "kernel", "pins", "pipeline"], "test generator: the regions dsig-catena proves, built as its tests build them (catena_to_region, agentic_pipeline), the source of the generated Lean region file; and a falsifier editing one after pinning"),
    ("dsig-dark-coord/src/prefix_market/circuit.rs", &["prefix_market_lean_tape"], "test: the tape of M20 has the digest of the one Lean builds (`docs/Coordination/Circuit.lean`)"),
    ("dsig-hypergraph/src/chained_training.rs", &["chain_step"], "dynamic Lean-emitted training step and chain link"),
    ("dsig-hypergraph/src/clear_infer.rs", &["Build::edge", "Build::finish", "Build::instance", "Build::new", "Build::public", "Circuit::hypergraph", "Code", "Model::load", "Model::load_pinned", "Model::prove_block", "Model::replay_block", "Model::step", "Program::of", "Template::of"], "loader of a Lean-emitted model file: places its templates as `Dsig.Infer.Templated.expand` does, and hands out the circuit"),
    ("dsig-hypergraph/src/kernel_receipt.rs", &["ChainKernel::new", "RegionKernel::from_lean_term", "RegionKernel::new", "RegionKernel::pinned", "pinned::catena_group_delta", "pinned::lora_memory"], "a region or training step beside the circuit that Lean lowered it to: lookups, which build nothing"),
    ("dsig-hypergraph/src/open_hypergraph/loader.rs", &["bench_circuit", "hypergraph_of", "hypergraph_of_csr", "hypergraph_of_netlist", "link_of", "load_pinned_bundle", "load_pinned_optics", "model_circuit", "op_of", "optic_of", "optic_of_entry", "step_of", "test_circuit", "test_circuits", "test_optic", "test_optics"], "loader of Lean-emitted hypergraphs, optics, training steps and chain links: builds values only from Lean-emitted bytes"),
    ("dsig-hypergraph/src/optic_shout.rs", &["OneHotLookup::new", "OneHotLookup::spec", "tests::one_hot_lookup_matches_the_lookup_spec_at_every_address"], "the one-edge hypergraph of a table lookup, which no proof uses, and its test"),
    ("dsig-hypergraph/src/pancake_catena_weld.rs", &["pinned_region", "pinned_region_circuit", "region_of_lean_term", "weld_entry"], "loader of Lean-lowered weld circuits and reader of Lean region terms: builds values only from Lean-emitted bytes"),
    ("dsig-hypergraph/src/reverse_ad_grad.rs", &["hypergraph", "training_step"], "pinned lookups of the Lean-emitted LoRA circuit and training step"),
    ("dsig-hypergraph/src/umem_ports.rs", &["UmemProgram::new", "tests::program"], "a Lean-lowered kernel with a checked map of its ports to memory cells"),
    ("dsig-hypergraph/src/veiled_region.rs", &["VeilStatement::new", "prove_region_veiled_claimed", "tests::program", "tests::veiled_zk_lowering_of_a_lookup_is_the_lookup", "verify_region_veiled_zk"], "prover and verifier over the lowering of M18, which writes the rows; these call it"),
    ("dsig-hypergraph/tests/chained_training.rs", &["setup"], "test helper: the pinned lookup of the Lean-emitted chain step"),
    ("dsig-hypergraph/tests/clear_infer.rs", &["measure", "nano"], "test helper: the pinned model file"),
    ("dsig-hypergraph/tests/common/mod.rs", &["patched"], "test helper: a pinned hypergraph with one encoded field edited, made by the pinned loader from re-pinned bytes (the mutated input of a falsifier)"),
    ("dsig-hypergraph/tests/unpinned_region.rs", &["a_region_that_is_not_pinned_has_no_kernel_without_the_compiler"], "test: a region that is not pinned has no kernel"),
    ("dsig-hypergraph/tests/weld_regions.rs", &["pan_cases"], "test helper: Pancake programs through the Rust front end `pan_to_region`, the source of the generated Lean region file"),
    ("dsig-keccak-gkr/src/layers.rs", &["ChiGate"], "fixed FIPS 202 Keccak-f[1600] round layers of the GKR coprocessor"),
    ("dsig-keccak-gkr/src/verifier.rs", &["eq_prefix_1600"], "the equality polynomial summed over the 1600 bits of a Keccak state"),
    ("dsig-lattice-pcs/src/co_outerlab71.rs", &["eval_schnorr_final_gate_rhs"], "the fixed range relations of a committed-weight protocol (boolean, ternary, bounded): the verifier's last check"),
    ("dsig-piop/src/logup.rs", &["layer_sum", "verify"], "fixed fractional-sum layer (p0 q1 + p1 q0, q0 q1) of the generic LogUp GKR argument"),
    ("dsig-piop/src/protocol.rs", &["gate_combination"], "descriptor interpreter: batches descriptor gates, authors none"),
    ("dsig-piop/src/zk.rs", &["zk_finish"], "descriptor interpreter (zero-knowledge path): evaluates the loaded descriptor's bus terms"),
    ("dsig-ring-switch/src/prover.rs", &["eval_stage2_point", "prove_with_aux_columns"], "fixed relation of the ring-switching protocol"),
    ("dsig-sheetpan/src/batch_replay.rs", &["BatchReplay::replay_of", "BatchReplay::segment_vars", "replays"], "lookups of Lean-emitted templates"),
    ("dsig-sheetpan/src/lean_piece.rs", &["Ex", "Reader::ex", "Reader::item", "Reader::lane", "Reader::lin", "Reader::link", "Reader::list", "Reader::many", "Reader::opt", "Reader::pair", "Reader::row", "Reader::wlin", "Reader::wrow", "extend_with", "install_with", "keccak_segment"], "loader of Lean-emitted row templates (`Dsig.Sheetpan.Gen.Tmpl`): builds values only from their bytes"),
    ("dsig-sheetpan/src/link_replay.rs", &["LinkReplay::replay_of", "LinkReplay::segment_vars", "Replay::decode", "shapes"], "lookups of Lean-emitted templates"),
    ("dsig-sheetpan/src/transition/prefix/cycle_key.rs", &["tests::tree_gates_select_among_four_digests_and_add_exactly"], "a test whose name says what the gates of Lean do"),
    ("dsig-sheetpan/src/transition/prefix/leaf_rows.rs", &["Recorded::new", "install"], "lays out a Lean-emitted template"),
    ("dsig-sheetpan/src/transition/prefix/line_poly.rs", &["tests::line_quotient_preserves_arbitrary_lift_coordinates", "tests::line_quotient_recovers_full_degree_and_discards_false_endpoints"], "tests of an interpolation on polynomials made up for them"),
    ("dsig-sheetpan/src/transition/prefix/pin_gate.rs", &["finish"], "lays out a Lean-emitted template"),
    ("dsig-sheetpan/src/transition/prefix/standard_fft.rs", &["finish"], "lays out a Lean-emitted template"),
    ("dsig-sheetpan/src/transition/prefix/standard_target.rs", &["finish"], "lays out a Lean-emitted template"),
    ("dsig-sheetpan/src/transition/prefix/work.rs", &["apply", "base"], "lays out Lean-emitted templates"),
    ("dsig-sheetpan/src/transition/wrap/sumcheck.rs", &["compile_pool"], "lays out a Lean-emitted template (`Dsig.Sheetpan.Forest`)"),
    ("dsig-slab/src/adjacent_link.rs", &["AdjacentLinkCo::prove_group"], "fixed inner products of the adjacent-row link argument"),
    ("dsig-slab/src/arx/tests.rs", &["the_positions_sumcheck_is_the_generic_one_on_padded_tables"], "test: the positions sum-check against the generic one"),
    ("dsig-slab/src/circuit.rs", &["row_poly"], "interpreter of the Lean-emitted binary gate table: weights the per-row selector bits of PanZk.Zkvm.BinaryCircuit.GateRow.rhs, authors no gate"),
    ("dsig-slab/src/pointer_link.rs", &["RowProver::end"], "the fixed summand of the pointer link's rows, at the end of its sum-check"),
    ("dsig-slab/src/pointer_link/tests.rs", &["coin_order::forge", "lane_passes::entries_and_index_sumcheck_are_the_column_definitions"], "tests: the index sum-check of the pointer link, forged and against the generic one"),
    ("dsig-slab/src/twist/one_hot.rs", &["FrobeniusOneHotCo::prove_in"], "the fixed summand of the one-hot argument by Frobenius twists"),
    ("dsig-slab/tests/key_table_cost.rs", &["key_lookup_cost"], "a measurement: the closure is a stand-in for a challenge"),
    ("dsig-solana-wire/src/prover.rs", &["prove_solana_slab_batch_tier"], "the product tree of the generic Shout argument"),
    ("dsig-twist/src/protocol.rs", &["prove_with_statement_channel"], "fixed read/write relation of the generic Twist memory argument"),
    ("dsig-twist/src/shared_tests.rs", &["reference_prove"], "test: the Twist argument over explicit tables, against the prover"),
    ("dsig-twist/src/zk.rs", &["cycle_tables", "prove_zk_continuation_core", "prove_zk_core_mode"], "fixed summands of the zero-knowledge Twist memory argument (notes/twist.md section 8.2: first and second sum-checks, lane reduction)"),
    ("dsig-twist/src/zk_tests.rs", &["first_sumcheck_matches_the_summand_over_explicit_tables"], "test restating the fixed first zero-knowledge Twist summand over explicit tables, checked against the prover's rounds"),
    ("dsig-vulkan/tests/differential.rs", &["zerocheck_rounds_on_the_gpu_have_the_cpu_sums"], "test: the sums of a zerocheck round, against the GPU's"),
    ("dsig-vulkan/tests/field_width_differential.rs", &["zerocheck_rounds"], "test: the sums of a zerocheck round, against the GPU's"),
];

/// Files whose `#[cfg(test)]` modules may hold relations as test data for a generic engine
/// (random relations checked against brute force; no verifier accepts them). Code outside
/// those modules is scanned normally. Relative to `crates/`.
const ENGINE_TEST_FIXTURES: &[(&str, &str)] = &[
    ("dsig-binfield/src/ext.rs", "binary-field product sumcheck self-tests"),
    ("dsig-field/src/sumcheck.rs", "multivariate sumcheck self-tests"),
    ("dsig-piop/src/sumcheck.rs", "PIOP sumcheck self-tests"),
];

/// Generic value types that have the shape of an expression tree without its meaning, as exact
/// `(file, type)` pairs.
const VALUE_TYPES: &[(&str, &str, &str)] = &[
    ("dsig-field/src/dcbor.rs", "Cbor", "dCBOR codec value: maps and arrays of values"),
    ("dsig-sidecar/src/run.rs", "Op", "one step of a run order: how the prover computes a witness, read from Lean's bytes; a wrong one fails the circuit"),
    ("dsig-slab/src/carried_public.rs", "VarSlot", "a variable of a tiling piece: fixed to a bit, free, or paired with another"),
];

/// Relations that Rust still writes, as (file, items, sites, row of `notes/law1-inventory.md`):
/// each waits for its move to Lean. Items are named as in [`TAPE_HOME`]. A site outside the items
/// fails the gate, and so does one more, or one fewer, inside them.
const OPEN_MOVES: &[(&str, &[&str], usize, &str)] = &[
    (
        "dsig-dark-coord/src/prefix_market.rs",
        &["Settlement::build_tape", "Tape::and", "Tape::choose", "constrain"],
        6,
        "M20: the settlement tape of the prefunded market",
    ),
    (
        "dsig-dark-coord/src/proof.rs",
        &["Tape::expand_seals", "Tape::mul_w", "Tape::not_and_bit_r", "Tape::xor_bit_r"],
        7,
        "M19: the Keccak rows of a seal",
    ),
    ("dsig-hypergraph/src/clear_infer.rs", &["Model::block"], 3, "M21: a block of inference steps, wired together"),
    ("dsig-hypergraph/src/open_hypergraph.rs", &["OpenHypergraph::lower_for_veil"], 13, "M18: lookups and ranges as rows for a hiding proof"),
];

/// Types with a word of [`AST_WORDS`] in their name that are something else, as (file, type,
/// what it is). Exempt from the name rule only: what such a type holds is judged by its shape.
const NAMED_OTHERWISE: &[(&str, &str, &str)] = &[
    ("dsig-binfield/src/cosnark_zoda.rs", "LinearWordConstraint", "a public linear claim on committed words, which the caller of the opening states"),
    ("dsig-certs/src/symbolic_bisim_zk.rs", "SymbolicUpgradeGateProof", "a proof for a circuit that Lean emits"),
    ("dsig-dark-coord/src/authmesh_gate.rs", "AuthmeshGate", "a release condition: who may open a sealed payload"),
    ("dsig-dark-coord/src/gate_slot.rs", "GateSeat", "a committee member's state for release conditions"),
    ("dsig-dark-coord/src/gate_slot.rs", "GateSlot", "an encryption slot bound to a release condition"),
    ("dsig-dark-coord/src/sec_gated_release.rs", "GateCondition", "a release condition"),
    ("dsig-dark-coord/src/sec_gated_release.rs", "GatePredicateVerifierFn", "a seat's check of a release condition"),
    ("dsig-dark-coord/src/sec_gated_release.rs", "GatePredicateWitness", "the evidence for a release condition"),
    ("dsig-dark-coord/src/sec_gated_release.rs", "GateReleaseError", "an error"),
    ("dsig-hypergraph/src/open_hypergraph.rs", "VeilLookup", "where the veil lowering (M18) put a lookup's witness cells"),
    ("dsig-hypergraph/src/optic_shout.rs", "OneHotLookup", "a table of 64 values and its one-edge hypergraph"),
    ("dsig-lastproof/src/circuit.rs", "Gate", "a row read from `lastproof.rows`, which Lean writes"),
    ("dsig-lastproof/src/hashed/packed.rs", "Lookup", "a table of field elements by digit, in the prover"),
    ("dsig-lattice-pcs/src/zk_dovetail.rs", "GateLayout", "offsets of masks on the proof tape"),
    ("dsig-lattice-pcs/src/zk_dovetail.rs", "GateMasks", "mask values for the gate sum-check"),
    ("dsig-lattice-pcs/src/zk_dovetail.rs", "GateOracle", "folded evaluation tables and masks for the current sum-check round"),
    ("dsig-lattice-pcs/src/zk_dovetail.rs", "GateOut", "the final sum-check point and mask factor"),
    ("dsig-lattice-pcs/src/zk_dovetail.rs", "GateProof", "the sum-check proof and four masked final evaluations"),
    ("dsig-realcrypto/src/mldsa65_dovetail.rs", "BlindGateSumcheckProof", "round messages and final evaluations of a fixed sum-check"),
    ("dsig-realcrypto/src/mldsa65_dovetail/zk.rs", "GateChallenges", "evaluated challenge weights for the gate sum-check"),
    ("dsig-sheetpan/src/transition/prefix/cycle_key.rs", "Gate", "which of the Lean-emitted programs a key runs"),
    ("dsig-sidecar/src/linear_form.rs", "EqLookup", "two half tables of an equality polynomial"),
    ("dsig-solana-wire/src/vault_floor.rs", "Gate", "a gate read from a circuit's code (Lean `CircuitDesc::code`)"),
];

/// Captured data that a test or a measurement reads, as (file, end of the path it reads, what it
/// is): JSON of a public chain, no descriptor. Relative to `crates/`.
const CAPTURES: &[(&str, &str, &str)] = &[
    ("dsig-agg/tests/qax_certificate_bench.rs", "consensus/helius/mainnet/block-482658310.footer.json", "the certificate of a mainnet block"),
    ("dsig-sidecar/src/bls12381.rs", "consensus/research/eth/sepolia-2026-12-17.json", "a light-client update of Sepolia, read by the tests"),
    ("dsig-vulkan/tests/sidecar_differential.rs", "consensus/helius/mainnet/block-482658310.footer.json", "the certificate of a mainnet block"),
];

/// Rules about authoring relations. Only these are covered by [`AUTHORING_ALLOWLIST`],
/// [`ENGINE_TEST_FIXTURES`] and [`OPEN_MOVES`].
const AUTHORING_RULES: &[&str] = &[
    "ast-type-outside-ir",
    "constraint-builder-fn",
    "hand-written-constraint-polynomial",
    "recursive-expression-type",
    "index-arena-expression-type",
    "sparse-row-type",
    "returns-constraint-value",
    "mutates-constraint-value",
    "gate-polynomial-fn",
    "gate-polynomial-closure",
    "constructs-constraint-value",
];

/// Files whose `transmute`s cannot make a value of the IR: a platform's ABI, or plain words.
const FFI_TRANSMUTE_ALLOWLIST: &[(&str, &str)] = &[
    (
        "dsig-solana-wire/src/ledger_run.rs",
        "`Counters`, a `repr(C)` struct of `u64`s, to its array of words and back, without a copy on the sBPF stack",
    ),
    (
        "dsig-vulkan/src/ffi.rs",
        "POSIX dlsym returns a data pointer; vkGetInstanceProcAddr must be converted to its registry-declared function-pointer type",
    ),
];

/// Functions that verify a Lean-emitted descriptor against its Lean manifest by deterministically
/// recompiling expected canonical dCBOR bytes for byte-equality checking only (never loading IR
/// without `from_canonical_dcbor` + pin). Waives `descriptor-json-in-rust` solely inside those functions.
const RECOMPILE_CHECK_ALLOWLIST: &[(&str, &[&str], &str)] = &[(
    "dsig-certs/src/linear.rs",
    &["compile_descriptor"],
    "verifies Lean-emitted linear Horn descriptor bytes equal compileLinearDescriptor(manifest) before loading under pin",
)];

/// This file: it holds planted violations as test data.
const SELF: &str = "dsig-piop/tests/law1_ast_gate.rs";

const AST_WORDS: &[&str] =
    &["Expr", "Expression", "Gate", "Gates", "Constraint", "Constraints", "Lookup", "Lookups", "Bus", "Buses", "Air", "Polynomial"];
const BUILD_VERBS: &[&str] = &["add", "push", "build", "make", "new", "emit", "define", "declare", "register"];
const BUILD_NOUNS: &[&str] = &["gate", "gates", "constraint", "constraints", "lookup", "lookups", "bus", "expr", "air"];
const POLY_NAME_WORDS: &[&str] = &["gate", "gates", "constraint", "constraints", "composite", "transition", "vanishing", "air"];
const POLY_DOC_WORDS: &[&str] = &["composite", "constraint", "gate polynomial", "transition polynomial", "vanish"];
const DESCRIPTOR_KEYS: &[&str] =
    &["poly_gates", "logup_pulls", "linmem_buses", "before_bounds", "keccak_gkr_calls", "source_tuple", "target_tuple"];
const DESCRIPTOR_OPS: &[&str] = &["[\"col\",", "[\"const\",", "[\"add\",", "[\"mul\",", "[\"sub\",", "[\"neg\",", "[\"pow\","];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Violation {
    pub path: String,
    pub line: usize,
    pub rule: &'static str,
}

#[derive(Default, Debug)]
struct Line {
    code: String,
    strs: Vec<String>,
    doc: String,
}

/// The lines and tokens of a source text. The tests scan the same files hundreds of times.
struct Lexed {
    lines: Vec<Line>,
    toks: Vec<Tok>,
    items: OnceLock<Vec<(String, usize, usize)>>,
}

impl Lexed {
    /// [`tape_items`] of the text.
    fn items(&self) -> &[(String, usize, usize)] {
        self.items.get_or_init(|| tape_items(&self.toks))
    }
}

fn lexed(src: &str) -> Arc<Lexed> {
    static SEEN: LazyLock<Mutex<HashMap<String, Arc<Lexed>>>> = LazyLock::new(Mutex::default);
    if let Some(x) = SEEN.lock().unwrap().get(src) {
        return x.clone();
    }
    let lines = lex(src);
    let x = Arc::new(Lexed { toks: tokens(&lines), lines, items: OnceLock::new() });
    SEEN.lock().unwrap().insert(src.to_string(), x.clone());
    x
}

/// Split source into per-line code (literals replaced by `""`), string contents (at the line
/// the literal starts) and comment text.
fn lex(src: &str) -> Vec<Line> {
    let b: Vec<char> = src.chars().collect();
    let mut lines = vec![Line::default()];
    let mut i = 0;
    let at = |k: usize| b.get(k).copied().unwrap_or('\0');
    let ident = |c: char| c.is_alphanumeric() || c == '_';
    while i < b.len() {
        let c = b[i];
        let last = lines.len() - 1;
        if c == '\n' {
            lines.push(Line::default());
            i += 1;
        } else if c == '/' && at(i + 1) == '/' {
            while i < b.len() && b[i] != '\n' {
                lines[last].doc.push(b[i]);
                i += 1;
            }
        } else if c == '/' && at(i + 1) == '*' {
            let mut depth = 0;
            loop {
                if i >= b.len() {
                    break;
                }
                if b[i] == '/' && at(i + 1) == '*' {
                    depth += 1;
                    i += 2;
                } else if b[i] == '*' && at(i + 1) == '/' {
                    depth -= 1;
                    i += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    if b[i] == '\n' {
                        lines.push(Line::default());
                    } else {
                        let l = lines.len() - 1;
                        lines[l].doc.push(b[i]);
                    }
                    i += 1;
                }
            }
        } else if (c == 'r' || (c == 'b' && at(i + 1) == 'r')) && (i == 0 || !ident(b[i - 1])) && {
            let mut k = i + if c == 'b' { 2 } else { 1 };
            while at(k) == '#' {
                k += 1;
            }
            at(k) == '"'
        } {
            let mut k = i + if c == 'b' { 2 } else { 1 };
            let mut hashes = 0;
            while at(k) == '#' {
                hashes += 1;
                k += 1;
            }
            k += 1;
            let mut content = String::new();
            while k < b.len() && !(b[k] == '"' && (1..=hashes).all(|h| at(k + h) == '#')) {
                if b[k] == '\n' {
                    lines.push(Line::default());
                }
                content.push(b[k]);
                k += 1;
            }
            lines[last].strs.push(content);
            lines[last].code.push_str("\"\"");
            i = k + 1 + hashes;
        } else if c == '"' {
            let mut k = i + 1;
            let mut content = String::new();
            while k < b.len() && b[k] != '"' {
                if b[k] == '\\' {
                    content.push(b[k]);
                    k += 1;
                }
                if b[k] == '\n' {
                    lines.push(Line::default());
                }
                content.push(b[k]);
                k += 1;
            }
            lines[last].strs.push(content);
            lines[last].code.push_str("\"\"");
            i = k + 1;
        } else if c == '\'' && at(i + 1) == '\\' {
            let mut k = i + 2;
            while k < b.len() && b[k] != '\'' {
                k += 1;
            }
            lines[last].code.push_str("' '");
            i = k + 1;
        } else if c == '\'' && at(i + 2) == '\'' {
            lines[last].code.push_str("' '");
            i += 3;
        } else {
            lines[last].code.push(c);
            i += 1;
        }
    }
    lines
}

fn words_of(code: &str) -> Vec<(usize, &str)> {
    let mut out = Vec::new();
    let mut start = None;
    for (k, c) in code.char_indices().chain([(code.len(), ' ')]) {
        let w = c.is_alphanumeric() || c == '_';
        match (w, start) {
            (true, None) => start = Some(k),
            (false, Some(s)) => {
                out.push((s, &code[s..k]));
                start = None;
            }
            _ => {}
        }
    }
    out
}

fn camel_words(name: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for c in name.chars() {
        if c.is_uppercase() || out.is_empty() {
            out.push(String::new());
        }
        out.last_mut().unwrap().push(c);
    }
    out
}

/// The `pub struct` names of the IR home files.
fn ir_types(files: &[(String, String)]) -> Vec<String> {
    let mut out = Vec::new();
    for (path, text) in files {
        if IR_HOME.contains(&path.as_str()) {
            for line in lex(text) {
                let w = words_of(&line.code);
                for k in 1..w.len() {
                    if w[k - 1].1 == "struct" && k >= 2 && w[k - 2].1 == "pub" {
                        out.push(w[k].1.to_string());
                    }
                }
            }
        }
    }
    out.sort();
    out.dedup();
    out
}

/// Per crate, the IR's type names that mean something else in it: names it gives to a type or a
/// variant of its own (a lookup `Table`, say) while none of its files imports that name, or
/// everything, from `dsig_piop`. The IR's own crate has none.
fn own_names(files: &[(String, String)], ir: &[String]) -> HashMap<String, HashSet<String>> {
    let mut defined: HashMap<String, HashSet<String>> = HashMap::new();
    let mut imported: HashMap<String, HashSet<String>> = HashMap::new();
    for (path, text) in files {
        let krate = path.split('/').next().unwrap_or("");
        if krate == "dsig-piop" {
            continue;
        }
        let x = lexed(text);
        let t = &x.toks;
        let def = defined.entry(krate.to_string()).or_default();
        for k in 0..t.len().saturating_sub(1) {
            if ["struct", "enum", "type", "union"].contains(&t[k].s.as_str()) && ir.contains(&t[k + 1].s) {
                // `type Table = dsig_piop::ir::Table;` is the IR's.
                let alias = t[k].s == "type" && t[k..].iter().take_while(|x| x.s != ";").any(|x| x.s == "dsig_piop");
                if !alias {
                    def.insert(t[k + 1].s.clone());
                }
            }
            if t[k].s == "enum" && is_ident(&t[k + 1].s) {
                let Some(open) = (k + 2..t.len()).find(|&j| t[j].s == "{" || t[j].s == ";").filter(|&j| t[j].s == "{") else { continue };
                let end = close(t, open) - 1;
                for (a, b) in split_top(t, open + 1, end) {
                    if let Some(v) = t[skip_attrs_vis(t, a, b)..b].first().filter(|v| ir.contains(&v.s)) {
                        def.insert(v.s.clone());
                    }
                }
            }
        }
        let imp = imported.entry(krate.to_string()).or_default();
        imp.extend(uses(t, krate).into_iter().filter(|(c, _)| c == "dsig-piop").map(|(_, n)| n));
        // `use dsig_piop::ir::*;` and `use dsig_piop as p;` may bring any of them.
        for k in (0..t.len()).filter(|&k| t[k].s == "use") {
            let body: Vec<&str> = t[k + 1..].iter().take_while(|x| x.s != ";").map(|x| x.s.as_str()).collect();
            if body.contains(&"dsig_piop") && (body.contains(&"*") || body.windows(2).any(|w| w == ["dsig_piop", "as"])) {
                imp.extend(ir.iter().cloned());
            }
        }
    }
    let mut own: HashMap<String, HashSet<String>> = defined
        .into_iter()
        .map(|(c, names)| {
            let own = names.into_iter().filter(|n| !imported.get(&c).is_some_and(|i| i.contains(n))).collect();
            (c, own)
        })
        .collect();
    // A name imported from the crate whose own it is.
    let mut more = Vec::new();
    for (path, text) in files {
        let krate = path.split('/').next().unwrap_or("");
        for (from, n) in uses(&lexed(text).toks, krate) {
            let theirs = from != krate && own.get(&from).is_some_and(|o| o.contains(&n));
            if theirs && krate != "dsig-piop" && !imported.get(krate).is_some_and(|i| i.contains(&n)) {
                more.push((krate.to_string(), n));
            }
        }
    }
    for (c, n) in more {
        own.entry(c).or_default().insert(n);
    }
    own
}

/// The text from `->` to the body of the fn whose signature starts at `lines[at]`.
fn return_type(lines: &[Line], at: usize) -> Option<String> {
    let mut sig = String::new();
    for l in &lines[at..lines.len().min(at + 12)] {
        sig.push_str(&l.code);
        sig.push(' ');
        if l.code.contains('{') || l.code.contains(';') {
            break;
        }
    }
    let head = &sig[..sig.find(['{', ';']).unwrap_or(sig.len())];
    let after = &sig[head.rfind("->")? + 2..];
    let end = [after.find('{'), after.find(';'), after.find(" where ")].into_iter().flatten().min().unwrap_or(after.len());
    Some(after[..end].trim().to_string())
}

fn preceding_doc(lines: &[Line], at: usize) -> String {
    let mut doc = String::new();
    let mut k = at;
    while k > 0 {
        k -= 1;
        let code = lines[k].code.trim();
        if (code.is_empty() && !lines[k].doc.is_empty()) || code.starts_with("#[") {
            doc.push_str(&lines[k].doc.to_lowercase());
            doc.push(' ');
        } else {
            break;
        }
    }
    doc
}

// ---------------------------------------------------------------------------------------------
// Shape rules. These look at what a type or function IS, not what it is called: a recursive
// arithmetic expression type, an index arena of field-valued nodes, a sparse `(index, field)`
// linear form used as the A/B/C of a quadratic row, a function or closure that multiplies
// fixed positions of a field-element row, and functions returning any of those. A minimal
// item parser over the lexed token stream (comments and literals already removed) suffices:
// it splits `struct`/`enum`/`type` items into fields and variants, and `fn`/closures into
// parameters, return type and body.
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct Tok {
    s: String,
    line: usize,
}

fn tokens(lines: &[Line]) -> Vec<Tok> {
    let mut out = Vec::new();
    for (n, l) in lines.iter().enumerate() {
        let c: Vec<char> = l.code.chars().collect();
        let mut i = 0;
        while i < c.len() {
            let ch = c[i];
            if ch.is_whitespace() {
                i += 1;
            } else if ch.is_alphanumeric() || ch == '_' {
                let s = i;
                while i < c.len() && (c[i].is_alphanumeric() || c[i] == '_') {
                    i += 1;
                }
                out.push(Tok { s: c[s..i].iter().collect(), line: n });
            } else if ch == '\'' && c.get(i + 1).is_some_and(|x| x.is_alphabetic() || *x == '_') && c.get(i + 2) != Some(&'\'') {
                let s = i;
                i += 1;
                while i < c.len() && (c[i].is_alphanumeric() || c[i] == '_') {
                    i += 1;
                }
                out.push(Tok { s: c[s..i].iter().collect(), line: n });
            } else {
                let two: String = c[i..c.len().min(i + 2)].iter().collect();
                if ["->", "::", "=>"].contains(&two.as_str()) {
                    out.push(Tok { s: two, line: n });
                    i += 2;
                } else {
                    out.push(Tok { s: ch.to_string(), line: n });
                    i += 1;
                }
            }
        }
    }
    out
}

fn is_ident(s: &str) -> bool {
    s.chars().next().is_some_and(|c| c.is_alphabetic() || c == '_')
}

fn is_num(s: &str) -> bool {
    s.chars().next().is_some_and(|c| c.is_ascii_digit())
}

/// Index just past the bracket group opening at `t[i]` (`(`, `[`, `{` or `<`).
fn close(t: &[Tok], i: usize) -> usize {
    let (open, shut) = match t[i].s.as_str() {
        "(" => ("(", ")"),
        "[" => ("[", "]"),
        "{" => ("{", "}"),
        _ => ("<", ">"),
    };
    let mut depth = 0i32;
    let mut k = i;
    while k < t.len() {
        let s = t[k].s.as_str();
        if s == open {
            depth += 1;
        } else if s == shut {
            depth -= 1;
            if depth == 0 {
                return k + 1;
            }
        } else if open == "<" && [";", "{", "}"].contains(&s) {
            return k;
        }
        k += 1;
    }
    t.len()
}

/// Split `t[lo..hi]` at commas that are outside every bracket.
fn split_top(t: &[Tok], lo: usize, hi: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let (mut depth, mut start) = (0i32, lo);
    for k in lo..hi {
        match t[k].s.as_str() {
            "(" | "[" | "{" | "<" => depth += 1,
            ")" | "]" | "}" | ">" => depth -= 1,
            "," if depth == 0 => {
                out.push((start, k));
                start = k + 1;
            }
            _ => {}
        }
    }
    if start < hi {
        out.push((start, hi));
    }
    out
}

/// Skip leading `#[..]` attributes and a visibility.
fn skip_attrs_vis(t: &[Tok], mut k: usize, hi: usize) -> usize {
    loop {
        if k + 1 < hi && t[k].s == "#" && t[k + 1].s == "[" {
            k = close(t, k + 1);
        } else if k < hi && t[k].s == "pub" {
            k += 1;
            if k < hi && t[k].s == "(" {
                k = close(t, k);
            }
        } else {
            return k;
        }
    }
}

#[derive(Debug)]
enum Kind {
    Struct,
    Enum,
    Alias,
}

/// One `struct`/`enum`/`type` item: its generic parameters (name, bound tokens) and, per
/// variant (a struct is one variant), the type token ranges of its positions.
#[derive(Debug)]
struct Item {
    kind: Kind,
    name: String,
    line: usize,
    generics: Vec<(String, Vec<String>)>,
    variants: Vec<Vec<Vec<String>>>,
}

fn generics_of(t: &[Tok], lo: usize, hi: usize) -> Vec<(String, Vec<String>)> {
    split_top(t, lo + 1, hi - 1)
        .into_iter()
        .filter_map(|(a, b)| {
            let mut k = a;
            if t[k].s == "const" {
                k += 1;
            }
            let name = &t.get(k)?.s;
            (is_ident(name) && !name.starts_with('\'')).then(|| (name.clone(), t[k + 1..b].iter().map(|x| x.s.clone()).collect()))
        })
        .collect()
}

/// The types of `name: Type` fields (braced) or of `Type` positions (tuple) in `t[lo..hi]`.
fn positions(t: &[Tok], lo: usize, hi: usize, braced: bool) -> Vec<Vec<String>> {
    split_top(t, lo, hi)
        .into_iter()
        .filter_map(|(a, b)| {
            let mut k = skip_attrs_vis(t, a, b);
            if braced {
                k = (k..b).find(|&j| t[j].s == ":")? + 1;
            }
            (k < b).then(|| t[k..b].iter().map(|x| x.s.clone()).collect())
        })
        .collect()
}

/// `ty` without the parameters of the function types in it: a `Box<dyn FnOnce(&mut Server)>` is
/// called with a server and holds none.
fn held(ty: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    let mut k = 0;
    while k < ty.len() {
        out.push(ty[k].clone());
        if ["Fn", "FnMut", "FnOnce", "fn"].contains(&ty[k].as_str()) && ty.get(k + 1).is_some_and(|x| x == "(") {
            let mut depth = 0i32;
            k += 1;
            while k < ty.len() {
                depth += i32::from(ty[k] == "(") - i32::from(ty[k] == ")");
                if depth == 0 {
                    break;
                }
                k += 1;
            }
        }
        k += 1;
    }
    out
}

fn items(t: &[Tok]) -> Vec<Item> {
    let mut out = Vec::new();
    for i in 0..t.len() {
        let kw = t[i].s.as_str();
        let kind = match kw {
            "struct" => Kind::Struct,
            "enum" => Kind::Enum,
            "type" => Kind::Alias,
            _ => continue,
        };
        if i > 0 && [".", "::"].contains(&t[i - 1].s.as_str()) {
            continue;
        }
        let Some(name) = t.get(i + 1).filter(|x| is_ident(&x.s)).map(|x| x.s.clone()) else { continue };
        let mut k = i + 2;
        let mut generics = Vec::new();
        if t.get(k).is_some_and(|x| x.s == "<") {
            let e = close(t, k);
            generics = generics_of(t, k, e);
            k = e;
        }
        let mut where_from = None;
        let mut skip_where = |k: &mut usize| {
            if t.get(*k).is_some_and(|x| x.s == "where") {
                let s = *k + 1;
                while *k < t.len() && !["{", ";", "="].contains(&t[*k].s.as_str()) {
                    *k += 1;
                }
                where_from = Some((s, *k));
            }
        };
        skip_where(&mut k);
        let variants = match (&kind, t.get(k).map(|x| x.s.as_str())) {
            (Kind::Alias, Some("=")) => {
                let e = (k..t.len()).find(|&j| t[j].s == ";").unwrap_or(t.len());
                vec![vec![t[k + 1..e].iter().map(|x| x.s.clone()).collect()]]
            }
            (Kind::Struct, Some("{")) => vec![positions(t, k + 1, close(t, k) - 1, true)],
            (Kind::Struct, Some("(")) => {
                let e = close(t, k);
                let p = positions(t, k + 1, e - 1, false);
                let mut j = e;
                skip_where(&mut j);
                vec![p]
            }
            (Kind::Enum, Some("{")) => {
                let e = close(t, k) - 1;
                split_top(t, k + 1, e)
                    .into_iter()
                    .filter_map(|(a, b)| {
                        let v = skip_attrs_vis(t, a, b);
                        if v >= b {
                            return None;
                        }
                        Some(match t.get(v + 1).map(|x| x.s.as_str()) {
                            Some("(") if v + 1 < b => positions(t, v + 2, close(t, v + 1) - 1, false),
                            Some("{") if v + 1 < b => positions(t, v + 2, close(t, v + 1) - 1, true),
                            _ => Vec::new(),
                        })
                    })
                    .collect()
            }
            _ => continue,
        };
        if let Some((s, e)) = where_from {
            for (a, b) in split_top(t, s, e) {
                if let Some(g) = generics.iter_mut().find(|g| g.0 == t[a].s) {
                    g.1.extend(t[a + 1..b].iter().map(|x| x.s.clone()));
                }
            }
        }
        out.push(Item { kind, name, line: t[i].line, generics, variants });
    }
    out
}

const PRIM_INTS: &[&str] = &["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"];
const INDEX_INTS: &[&str] = &["u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "isize"];

/// Field-element types of the workspace: every type in the field crates that implements `Mul`.
fn field_types(files: &[(String, String)]) -> Vec<String> {
    let mut out = Vec::new();
    for (path, text) in files {
        if !(path.starts_with("dsig-field/src/") || path.starts_with("dsig-binfield/src/")) {
            continue;
        }
        let source = lexed(text);
        let t = &source.toks[..];
        for i in 0..t.len() {
            if t[i].s != "impl" {
                continue;
            }
            let end = (i..t.len()).find(|&j| t[j].s == "{" || t[j].s == ";").unwrap_or(t.len());
            let head = &t[i..end];
            let target = head.iter().position(|x| x.s == "for").and_then(|f| head.get(f + 1));
            if let Some(n) = target.filter(|x| head.iter().any(|h| h.s == "Mul") && is_ident(&x.s)) {
                out.push(n.s.clone());
            }
        }
    }
    out.sort();
    out.dedup();
    out
}

/// Per-file context: the field types, plus generic parameters bounded by arithmetic traits.
struct Ctx<'a> {
    fields: &'a [String],
}

impl Ctx<'_> {
    fn field_param(bounds: &[String]) -> bool {
        bounds.iter().any(|b| b == "Mul" || b == "MulAssign" || b.ends_with("Field") || b == "Scalar")
    }
    fn is_field(&self, s: &str, generics: &[(String, Vec<String>)]) -> bool {
        self.fields.iter().any(|f| f == s) || generics.iter().any(|(g, b)| g == s && Self::field_param(b))
    }
    fn is_scalar(&self, ty: &[String], generics: &[(String, Vec<String>)]) -> bool {
        let core: Vec<&String> = ty.iter().filter(|s| *s != "&" && !s.starts_with('\'') && *s != "mut").collect();
        core.len() == 1 && (PRIM_INTS.contains(&core[0].as_str()) || self.is_field(core[0], generics))
    }
}

/// Index-like types of one file (integers and integer newtypes) and its term structs (exactly
/// two fields, an index and a field element).
struct Shapes {
    index_newtypes: Vec<String>,
    terms: Vec<String>,
}

/// `(I, F)` or a term struct inside `<..>` or `[..]`, or `BTreeMap<I, F>`/`HashMap<I, F>`: a
/// sparse linear form.
fn sparse_form(ty: &[String], ctx: &Ctx, generics: &[(String, Vec<String>)], sh: &Shapes) -> bool {
    let idx = |s: &str| INDEX_INTS.contains(&s) || sh.index_newtypes.iter().any(|n| n == s);
    (0..ty.len()).any(|k| {
        let term = k >= 1 && ["<", "["].contains(&ty[k - 1].as_str()) && sh.terms.contains(&ty[k]);
        let tuple = k >= 1
            && ["<", "["].contains(&ty[k - 1].as_str())
            && ty[k] == "("
            && ty.get(k + 2).is_some_and(|c| c == ",")
            && ty.get(k + 4).is_some_and(|c| c == ")")
            && idx(&ty[k + 1])
            && ctx.is_field(&ty[k + 3], generics);
        let map = (ty[k] == "BTreeMap" || ty[k] == "HashMap")
            && ty.get(k + 1).is_some_and(|c| c == "<")
            && ty.get(k + 3).is_some_and(|c| c == ",")
            && ty.get(k + 2).is_some_and(|c| idx(c))
            && ty.get(k + 4).is_some_and(|c| ctx.is_field(c, generics));
        tuple || map || term
    })
}

/// The type token range `ty` is exactly one sparse-form type, possibly behind `Box`, `Rc`, `Arc`
/// or `Option`.
fn is_form(ty: &[String], forms: &[String], ctx: &Ctx, generics: &[(String, Vec<String>)], nt: &Shapes) -> bool {
    let mut core: Vec<&String> = ty.iter().filter(|s| *s != "&" && !s.starts_with('\'') && *s != "mut").collect();
    while core.len() > 3 && ["Box", "Rc", "Arc", "Option"].contains(&core[0].as_str()) && core[1] == "<" && *core[core.len() - 1] == ">" {
        core = core[2..core.len() - 1].to_vec();
    }
    let ty: Vec<String> = core.iter().map(|s| s.to_string()).collect();
    let ty = ty.as_slice();
    (core.len() == 1 && forms.iter().any(|f| f == core[0]))
        || (core.first().is_some_and(|c| *c == "Vec" || *c == "BTreeMap" || *c == "HashMap")
            && core.get(1).is_some_and(|c| *c == "<")
            && core.last().is_some_and(|c| *c == ">")
            && sparse_form(ty, ctx, generics, nt)
            && core.iter().filter(|c| **c == "<").count() == 1)
}

/// A tuple `(A, B, C)` or array `[A; 3]` in `ty` whose three components are sparse forms: an
/// R1CS row written as a type.
fn row_triple(ty: &[String], forms: &[String], ctx: &Ctx, generics: &[(String, Vec<String>)], nt: &Shapes) -> bool {
    let toks: Vec<Tok> = ty.iter().map(|s| Tok { s: s.clone(), line: 0 }).collect();
    (0..toks.len()).any(|k| {
        if toks[k].s == "(" {
            let e = close(&toks, k);
            let parts = split_top(&toks, k + 1, e - 1);
            parts.len() == 3 && parts.iter().all(|&(a, b)| is_form(&ty[a..b], forms, ctx, generics, nt))
        } else if toks[k].s == "[" {
            let e = close(&toks, k);
            let semi = (k + 1..e).find(|&j| toks[j].s == ";");
            semi.is_some_and(|s| ty[s + 1] == "3" && is_form(&ty[k + 1..s], forms, ctx, generics, nt))
        } else {
            false
        }
    })
}

/// Names of the item types of one file that are constraint-shaped, with the rule each meets.
fn shaped_items(its: &[Item], ctx: &Ctx) -> Vec<(String, usize, &'static str)> {
    let names: Vec<&str> = its.iter().map(|i| i.name.as_str()).collect();
    let mentions = |ty: &[String], set: &[&str]| held(ty).iter().any(|s| set.contains(&s.as_str()) || s == "Self");
    // Type-reference graph restricted to this file's items; `scc(x)` is everything that
    // reaches `x` and is reached from it.
    let edges: Vec<Vec<usize>> = its
        .iter()
        .map(|it| {
            (0..its.len())
                .filter(|&j| it.variants.iter().flatten().any(|ty| held(ty).iter().any(|s| *s == its[j].name || (s == "Self" && its[j].name == it.name))))
                .collect()
        })
        .collect();
    let reach = |from: usize| {
        let mut seen = vec![false; its.len()];
        let mut stack = edges[from].clone();
        while let Some(x) = stack.pop() {
            if !seen[x] {
                seen[x] = true;
                stack.extend(edges[x].iter().copied());
            }
        }
        seen
    };
    let reaches: Vec<Vec<bool>> = (0..its.len()).map(reach).collect();
    let index_newtypes: Vec<String> = its
        .iter()
        .filter(|i| matches!(i.kind, Kind::Struct))
        .filter(|i| i.variants.len() == 1 && i.variants[0].len() == 1)
        .filter(|i| {
            let ty: Vec<&String> = i.variants[0][0].iter().collect();
            ty.len() == 1 && INDEX_INTS.contains(&ty[0].as_str())
        })
        .map(|i| i.name.clone())
        .chain(its.iter().filter(|i| matches!(i.kind, Kind::Alias)).filter(|i| {
            // `type Ix = u32;`
            let ty = &i.variants[0][0];
            ty.len() == 1 && INDEX_INTS.contains(&ty[0].as_str())
        }).map(|i| i.name.clone()))
        .collect();
    let one = |ty: &Vec<String>| -> Option<String> {
        let core: Vec<&String> = ty.iter().filter(|s| *s != "&" && !s.starts_with('\'') && *s != "mut" && *s != "pub").collect();
        (core.len() == 1).then(|| core[0].clone())
    };
    let terms: Vec<String> = its
        .iter()
        .filter(|i| matches!(i.kind, Kind::Struct) && i.variants.len() == 1 && i.variants[0].len() == 2)
        .filter(|i| {
            let v: Vec<Option<String>> = i.variants[0].iter().map(one).collect();
            let idx = |x: &Option<String>| x.as_ref().is_some_and(|x| INDEX_INTS.contains(&x.as_str()) || index_newtypes.contains(x));
            let fld = |x: &Option<String>| x.as_ref().is_some_and(|x| ctx.is_field(x, &i.generics));
            (idx(&v[0]) && fld(&v[1])) || (fld(&v[0]) && idx(&v[1]))
        })
        .map(|i| i.name.clone())
        .chain(its.iter().filter(|i| matches!(i.kind, Kind::Alias)).filter_map(|i| {
            // `type Term = (u32, Fp);`
            let ty = &i.variants[0][0];
            let pair = ty.len() == 5 && ty[0] == "(" && ty[2] == "," && ty[4] == ")";
            let idx = |x: &String| INDEX_INTS.contains(&x.as_str()) || index_newtypes.contains(x);
            (pair && idx(&ty[1]) && ctx.is_field(&ty[3], &i.generics)).then(|| i.name.clone())
        }))
        .collect();
    let sh = Shapes { index_newtypes: index_newtypes.clone(), terms };
    // Sparse linear forms: an alias of one, or a struct holding one.
    let forms: Vec<String> = its
        .iter()
        .filter(|i| !matches!(i.kind, Kind::Enum))
        .filter(|i| i.variants.iter().flatten().any(|ty| sparse_form(ty, ctx, &i.generics, &sh)))
        .map(|i| i.name.clone())
        .collect();
    // Items with a node holding two recursive children or a vector of them.
    let direct_wide: Vec<bool> = (0..its.len())
        .map(|x| {
            let scc: Vec<&str> = (0..its.len()).filter(|&j| j == x || (reaches[x][j] && reaches[j][x])).map(|j| names[j]).collect();
            its[x].variants.iter().any(|v| {
                v.iter().filter(|ty| mentions(ty, &scc)).count() >= 2
                    || v.iter().any(|ty| mentions(ty, &scc) && ty.iter().any(|s| ["Vec", "[", "VecDeque", "SmallVec"].contains(&s.as_str())))
            })
        })
        .collect();
    let mut out = Vec::new();
    for (x, it) in its.iter().enumerate() {
        let scc: Vec<&str> = (0..its.len()).filter(|&j| j == x || (reaches[x][j] && reaches[j][x])).map(|j| names[j]).collect();
        let recursive = reaches[x][x];
        let g = &it.generics;
        let rec_count = |v: &Vec<Vec<String>>| v.iter().filter(|ty| mentions(ty, &scc)).count();
        let nary = |v: &Vec<Vec<String>>| {
            v.iter().any(|ty| mentions(ty, &scc) && ty.iter().any(|s| s == "Vec" || s == "[" || s == "VecDeque" || s == "SmallVec"))
        };
        let scalars = |v: &Vec<Vec<String>>| v.iter().filter(|ty| ctx.is_scalar(ty, g)).count();
        if recursive {
            // A node is wide by itself, or by holding a wide partner of its cycle
            // (`enum E { C(Fp), N(Add) }` with `struct Add { l: Box<E>, r: Box<E> }`).
            let wide_mate = |ty: &Vec<String>| (0..its.len()).any(|j| j != x && direct_wide[j] && reaches[x][j] && reaches[j][x] && ty.contains(&its[j].name));
            let wide = |v: &Vec<Vec<String>>| rec_count(v) >= 2 || nary(v) || v.iter().any(wide_mate);
            let (wide_n, leaf) = match it.kind {
                // A struct is one node shape; its scalar fields are its leaf data.
                Kind::Struct => {
                    let v = &it.variants[0];
                    (usize::from(wide(v)), scalars(v) > 0)
                }
                _ => (it.variants.iter().filter(|v| wide(v)).count(), it.variants.iter().any(|v| rec_count(v) == 0 && scalars(v) > 0)),
            };
            if wide_n >= 1 && leaf {
                out.push((it.name.clone(), it.line, "recursive-expression-type"));
            }
        }
        if matches!(it.kind, Kind::Enum) {
            let idx = |ty: &Vec<String>| ty.len() == 1 && (INDEX_INTS.contains(&ty[0].as_str()) || index_newtypes.contains(&ty[0]));
            let binary_index = it.variants.iter().any(|v| v.iter().filter(|ty| idx(ty)).count() >= 2);
            let field_leaf = it.variants.iter().any(|v| v.len() == 1 && v[0].len() == 1 && ctx.is_field(&v[0][0], g));
            if binary_index && field_leaf {
                out.push((it.name.clone(), it.line, "index-arena-expression-type"));
            }
        }
        let index_pos = |ty: &Vec<String>| one(ty).is_some_and(|x| INDEX_INTS.contains(&x.as_str()) || index_newtypes.contains(&x));
        let row = it.variants.iter().any(|v| {
            let n = v.iter().filter(|ty| is_form(ty, &forms, ctx, g, &sh)).count();
            // `a(w) · b(w) = c(w)`, or `a(w) · b(w) = w[out]`.
            n >= 3 || (n == 2 && v.len() == 3 && v.iter().any(index_pos))
        })
            || it.variants.iter().flatten().any(|ty| row_triple(ty, &forms, ctx, g, &sh));
        if row {
            out.push((it.name.clone(), it.line, "sparse-row-type"));
        }
    }
    out
}

/// Parameter names and types of the `(..)` group at `t[lo]`.
fn fn_params(t: &[Tok], lo: usize, hi: usize) -> Vec<(String, Vec<String>)> {
    split_top(t, lo + 1, hi - 1)
        .into_iter()
        .filter_map(|(a, b)| {
            let colon = (a..b).find(|&j| t[j].s == ":")?;
            let name = t[a..colon].iter().rev().find(|x| is_ident(&x.s) && x.s != "mut")?.s.clone();
            Some((name, t[colon + 1..b].iter().map(|x| x.s.clone()).collect()))
        })
        .collect()
}

/// A product of two fixed row positions: `p[I] * q[J]` with `p`, `q` among `params` and `I`, `J`
/// literals or `CONST`s, where either factor may also be a local bound to such a read
/// (`let a = p[0];`) or a parenthesized group containing one (`p[0] * (p[1] - p[2])`).
fn fixed_position_product(t: &[Tok], lo: usize, hi: usize, params: &[String]) -> bool {
    let fixed = |s: &str| {
        is_num(s) || (is_ident(s) && s.chars().any(|c| c.is_ascii_uppercase()) && s.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_'))
    };
    // Aliases of a row parameter (`let r = w;`) are row parameters too.
    let mut params: Vec<String> = params.to_vec();
    for k in lo..hi.saturating_sub(4) {
        if t[k].s == "let" && t[k + 2].s == "=" && params.contains(&t[k + 3].s) && t[k + 4].s == ";" {
            params.push(t[k + 1].s.clone());
        }
    }
    let direct = |k: usize| k + 3 < hi && params.contains(&t[k].s) && t[k + 1].s == "[" && fixed(&t[k + 2].s) && t[k + 3].s == "]";
    let mut locals: Vec<&str> = Vec::new();
    for k in lo..hi {
        if t[k].s == "let" {
            let n = if t.get(k + 1).is_some_and(|x| x.s == "mut") { k + 2 } else { k + 1 };
            if t.get(n + 1).is_some_and(|x| x.s == "=") && direct(n + 2) && t.get(n + 6).is_some_and(|x| x.s == ";") {
                locals.push(&t[n].s);
            }
        }
    }
    // The end of a fixed read starting at `k`.
    let read = |k: usize| {
        if direct(k) {
            Some(k + 4)
        } else {
            (k < hi && locals.contains(&t[k].s.as_str()) && !t.get(k + 1).is_some_and(|x| x.s == "=")).then_some(k + 1)
        }
    };
    let factor = |k: usize| {
        read(k).or_else(|| (k < hi && t[k].s == "(").then(|| close(t, k)).filter(|&e| (k + 1..e).any(|j| read(j).is_some())))
    };
    (lo..hi).any(|k| {
        let Some(e) = factor(k) else { return false };
        t.get(e).is_some_and(|x| x.s == "*") && factor(e + 1).is_some()
    })
}

/// Whether the expression at `t[k]` (ending before `t[end]`) is part of a pattern: a `let`
/// left-hand side, or followed by `=>`, `|`, `if`, `else`, `@` or a single `=`.
fn in_pattern(t: &[Tok], k: usize, end: usize) -> bool {
    let mut j = end;
    while t.get(j).is_some_and(|x| x.s == ")" || x.s == "]") {
        j += 1;
    }
    let next = t.get(j).map_or("", |x| x.s.as_str());
    let next2 = t.get(j + 1).map_or("", |x| x.s.as_str());
    if ["=>", "|", "if", "else", "@"].contains(&next) || (next == "=" && next2 != "=" && next2 != ">") {
        return true;
    }
    let start = (0..k).rev().find(|&b| [";", "{", "}"].contains(&t[b].s.as_str())).map_or(0, |b| b + 1);
    (start..k).any(|b| t[b].s == "let") && !(start..k).any(|b| t[b].s == "=")
}

/// Function and closure rules over one file's tokens. `shaped` is every constraint-shaped type
/// name in the tree.
fn shaped_code(t: &[Tok], ctx: &Ctx, shaped: &[String], flag: &mut dyn FnMut(usize, &'static str)) {
    // `impl [Trait for] Target { .. }` token ranges.
    let mut impls: Vec<(usize, usize, String)> = Vec::new();
    for i in 0..t.len() {
        if t[i].s == "impl" && (i == 0 || ["}", ";", "]", "{"].contains(&t[i - 1].s.as_str())) {
            let Some(open) = (i..t.len()).find(|&j| t[j].s == "{" || t[j].s == ";") else { continue };
            let head = &t[i + 1..open];
            let mut k = 0;
            if head.first().is_some_and(|x| x.s == "<") {
                let hs: Vec<Tok> = head.to_vec();
                k = close(&hs, 0);
            }
            let tail = head[k..].iter().position(|x| x.s == "for").map_or(k, |f| k + f + 1);
            let target = head[tail..].iter().rev().filter(|x| is_ident(&x.s) && x.s != "where").find(|x| shaped.contains(&x.s));
            let first = head[tail..].iter().find(|x| is_ident(&x.s) && x.s != "dyn" && x.s != "mut");
            if let Some(n) = target.or(first).filter(|_| t[open].s == "{") {
                impls.push((open, close(t, open), n.s.clone()));
            }
        }
    }
    let raw = Shapes { index_newtypes: Vec::new(), terms: Vec::new() };
    for i in 0..t.len() {
        // A raw A/B/C row type in a `let`, `const` or `static` ascription.
        if ["let", "const", "static"].contains(&t[i].s.as_str()) {
            let colon = (i + 1..t.len().min(i + 4)).find(|&j| t[j].s == ":");
            if let Some(c) = colon {
                let mut depth = 0i32;
                let mut e = c + 1;
                while e < t.len() {
                    match t[e].s.as_str() {
                        "<" | "(" | "[" => depth += 1,
                        ">" | ")" | "]" => depth -= 1,
                        "=" | ";" if depth <= 0 => break,
                        _ => {}
                    }
                    e += 1;
                }
                let ty: Vec<String> = t[c + 1..e].iter().map(|x| x.s.clone()).collect();
                if row_triple(&ty, &[], ctx, &[], &raw) {
                    flag(t[i].line, "sparse-row-type");
                }
            }
        }
        if t[i].s == "fn" && t.get(i + 1).is_some_and(|x| is_ident(&x.s)) {
            let mut k = i + 2;
            let mut generics = Vec::new();
            if t.get(k).is_some_and(|x| x.s == "<") {
                let e = close(t, k);
                generics = generics_of(t, k, e);
                k = e;
            }
            if !t.get(k).is_some_and(|x| x.s == "(") {
                continue;
            }
            let pe = close(t, k);
            let params = fn_params(t, k, pe);
            let body = (pe..t.len()).find(|&j| t[j].s == "{" || t[j].s == ";").unwrap_or(t.len());
            let wh = (pe..body).find(|&j| t[j].s == "where");
            let ret: Vec<String> = if t.get(pe).is_some_and(|x| x.s == "->") {
                t[pe + 1..wh.unwrap_or(body)].iter().map(|x| x.s.clone()).collect()
            } else {
                Vec::new()
            };
            if let Some(w) = wh {
                for (a, b) in split_top(t, w + 1, body) {
                    if let Some(g) = generics.iter_mut().find(|g| g.0 == t[a].s) {
                        g.1.extend(t[a + 1..b].iter().map(|x| x.s.clone()));
                    }
                }
            }
            if ret.iter().any(|s| shaped.contains(s)) {
                flag(t[i].line, "returns-constraint-value");
            }
            // `&mut Shaped` parameters, and `&mut self` methods of a shaped type: builders.
            let mut_shaped = (k + 1..pe).any(|j| {
                t[j].s == "&"
                    && {
                        let mut m = j + 1;
                        if t.get(m).is_some_and(|x| x.s.starts_with('\'')) {
                            m += 1;
                        }
                        t.get(m).is_some_and(|x| x.s == "mut") && t.get(path_end(t, m + 1)).is_some_and(|x| shaped.contains(&x.s) || (x.s == "self" && {
                            impls.iter().any(|(a, b, n)| *a < i && i < *b && shaped.contains(n))
                        }))
                    }
            });
            if mut_shaped {
                flag(t[i].line, "mutates-constraint-value");
            }
            let row_ret = row_triple(&ret, &[], ctx, &generics, &Shapes { index_newtypes: Vec::new(), terms: Vec::new() });
            if row_ret {
                flag(t[i].line, "returns-constraint-value");
            }
            let field_row = |ty: &Vec<String>| {
                ty.iter().any(|s| s == "[" || s == "Vec") && ty.iter().any(|s| ctx.is_field(s, &generics))
            };
            let names: Vec<String> = params.iter().filter(|(_, ty)| field_row(ty)).map(|(n, _)| n.clone()).collect();
            if !names.is_empty()
                && (ctx.is_scalar(&ret, &generics) || ret == ["bool"])
                && t.get(body).is_some_and(|x| x.s == "{")
                && fixed_position_product(t, body, close(t, body), &names)
            {
                flag(t[i].line, "gate-polynomial-fn");
            }
        }
        // Closure heads: `|..|` after a token that can precede an expression.
        if t[i].s == "|"
            && i > 0
            && ["(", "[", ",", "=", "{", ";", "move", "return", "=>", ":"].contains(&t[i - 1].s.as_str())
            && !t.get(i + 1).is_some_and(|x| x.s == "|")
        {
            let Some(pend) = (i + 1..t.len().min(i + 64)).find(|&j| t[j].s == "|") else { continue };
            let names: Vec<String> = t[i + 1..pend]
                .iter()
                .filter(|x| is_ident(&x.s) && x.s.starts_with(|c: char| c.is_lowercase() || c == '_') && x.s != "mut")
                .filter(|x| !ctx.fields.contains(&x.s) && !PRIM_INTS.contains(&x.s.as_str()))
                .map(|x| x.s.clone())
                .collect();
            let mut b = pend + 1;
            if t.get(b).is_some_and(|x| x.s == "->") {
                b = (b..t.len()).find(|&j| t[j].s == "{").unwrap_or(t.len());
            }
            let end = if t.get(b).is_some_and(|x| x.s == "{") {
                close(t, b)
            } else {
                let mut depth = 0i32;
                let mut j = b;
                while j < t.len() {
                    match t[j].s.as_str() {
                        "(" | "[" | "{" => depth += 1,
                        ")" | "]" | "}" if depth == 0 => break,
                        ")" | "]" | "}" => depth -= 1,
                        "," | ";" if depth == 0 => break,
                        _ => {}
                    }
                    j += 1;
                }
                j
            };
            if fixed_position_product(t, b, end, &names) {
                flag(t[i].line, "gate-polynomial-closure");
            }
            let params = &t[i + 1..pend];
            if (0..params.len()).any(|j| params[j].s == "&" && params.get(j + 1).is_some_and(|x| x.s == "mut") && params.get(path_end(params, j + 2)).is_some_and(|x| shaped.contains(&x.s))) {
                flag(t[i].line, "mutates-constraint-value");
            }
        }
        // Construction of a shaped value: `X::f(..)`, `X::Variant(..)`, `X { .. }` (and `Self`
        // inside a shaped type's `impl`) in expression position, not in a pattern or `use`.
        let name = if t[i].s == "Self" {
            impls.iter().find(|(a, b, n)| *a < i && i < *b && shaped.contains(n)).map(|(_, _, n)| n.as_str())
        } else {
            shaped.iter().find(|n| **n == t[i].s).map(|n| n.as_str())
        };
        if name.is_some() && !in_use(t, i) {
            let prev = if i > 0 { t[i - 1].s.as_str() } else { "" };
            let type_pos = ["impl", "for", "->", ":", "<", "struct", "enum", "type", "as", "dyn", "::", "where", "&", "mut"].contains(&prev);
            let path = t.get(i + 1).is_some_and(|x| x.s == "::") && t.get(i + 2).is_some_and(|x| is_ident(&x.s)) && prev != "::";
            let literal = t.get(i + 1).is_some_and(|x| x.s == "{")
                && ["=", "(", ",", "return", "=>", "[", ";", "{", "}", "|"].contains(&prev);
            let end = if path {
                let e = i + 3;
                if t.get(e).is_some_and(|x| x.s == "(" || x.s == "{") { close(t, e) } else { e }
            } else if literal {
                close(t, i + 1)
            } else {
                i
            };
            if (path || literal) && !type_pos && !in_pattern(t, i, end) {
                flag(t[i].line, "constructs-constraint-value");
            }
        }
    }
}

/// The last segment of the path `a::b::C` starting at `t[k]`.
fn path_end(t: &[Tok], mut k: usize) -> usize {
    while t.get(k + 1).is_some_and(|x| x.s == "::") && t.get(k + 2).is_some_and(|x| is_ident(&x.s)) {
        k += 2;
    }
    k
}

/// Whether `t[k]` is inside a `use` item.
fn in_use(t: &[Tok], k: usize) -> bool {
    let start = (0..k).rev().find(|&b| [";", "{", "}"].contains(&t[b].s.as_str()) && !(t[b].s == "{" && b > 0 && t[b - 1].s == "::"));
    let from = start.map_or(0, |b| b + 1);
    (from..k).any(|b| t[b].s == "use")
}

/// Every constraint-shaped type in the tree as `(file, name)`: the shaped items themselves, then
/// (to a fixpoint) every item whose fields hold a shaped type visible to it. `Tape { rows:
/// Vec<QuadRow> }` and a circuit holding `Vec<(Op, ..)>` are constraint values too, so returning
/// or mutating one is building constraints.
fn shaped_types(files: &[(String, String)], ctx: &Ctx, values: &[(&str, &str)]) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let mut parsed = Vec::new();
    for (path, text) in files {
        if path == SELF || IR_HOME.contains(&path.as_str()) {
            continue;
        }
        let source = lexed(text);
        let toks = &source.toks[..];
        let its = items(&toks);
        for (name, _, _) in shaped_items(&its, ctx) {
            if !values.contains(&(path.as_str(), name.as_str())) {
                out.push((path.clone(), name));
            }
        }
        parsed.push((path.clone(), uses(&toks, path.split('/').next().unwrap_or("")), its));
    }
    loop {
        let before = out.len();
        for (path, used, its) in &parsed {
            let seen = visible(&out, path, used);
            for it in its {
                // Owned or mutably borrowed fields: a prover holding `&'a Circuit` consumes it, a
                // sink holding `&'a mut Tape` builds it.
                let shared = |ty: &Vec<String>| ty.first().is_some_and(|f| f == "&") && !ty.iter().take(3).any(|x| x == "mut");
                let holds = it.variants.iter().flatten().any(|ty| !shared(ty) && held(ty).iter().any(|s| seen.contains(s)));
                if holds && !out.iter().any(|(p, n)| p == path && *n == it.name) {
                    out.push((path.clone(), it.name.clone()));
                }
            }
        }
        if out.len() == before {
            return out;
        }
    }
}

/// `(crate directory, identifier)` for every identifier named in the file's `use` items; the
/// crate is the path root (`dsig_twist::..` is `dsig-twist`; `crate`/`self`/`super` are `own`).
fn uses(t: &[Tok], own: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for k in 0..t.len() {
        if t[k].s == "use" && (k == 0 || [";", "{", "}", "]", "pub", ")"].contains(&t[k - 1].s.as_str())) {
            let body: Vec<&Tok> = t[k + 1..].iter().take_while(|x| x.s != ";").collect();
            let Some(root) = body.iter().find(|x| is_ident(&x.s)) else { continue };
            let krate = if ["crate", "self", "super"].contains(&root.s.as_str()) { own.to_string() } else { root.s.replace('_', "-") };
            out.extend(body.iter().filter(|x| is_ident(&x.s)).map(|x| (krate.clone(), x.s.clone())));
        }
        // Qualified paths outside `use`: `dsig_dark_coord::proof::QuadRow`.
        if is_ident(&t[k].s) && t[k].s.starts_with(|c: char| c.is_lowercase()) && t.get(k + 1).is_some_and(|x| x.s == "::") && (k == 0 || t[k - 1].s != "::") {
            let krate = if ["crate", "self", "super"].contains(&t[k].s.as_str()) { own.to_string() } else { t[k].s.replace('_', "-") };
            let mut j = k + 2;
            while t.get(j).is_some_and(|x| is_ident(&x.s)) {
                out.push((krate.clone(), t[j].s.clone()));
                if !t.get(j + 1).is_some_and(|x| x.s == "::") {
                    break;
                }
                j += 2;
            }
        }
    }
    out
}

/// The shaped type names a file can name: those of its own crate, and imported ones.
fn visible(shaped: &[(String, String)], path: &str, used: &[(String, String)]) -> Vec<String> {
    let krate = path.split('/').next().unwrap_or("");
    shaped
        .iter()
        .filter(|(p, n)| {
            let from = p.split('/').next().unwrap_or("");
            from == krate || used.iter().any(|(c, u)| c == from && u == n)
        })
        .map(|(_, n)| n.clone())
        .collect()
}

/// `(name, first line, last line)` of every `fn` with a body (nested ones included) and every
/// `struct`/`enum` item.
fn fn_ranges(t: &[Tok]) -> Vec<(String, usize, usize)> {
    let mut out = Vec::new();
    for k in 0..t.len() {
        let item = (t[k].s == "struct" || t[k].s == "enum") && t.get(k + 1).is_some_and(|x| is_ident(&x.s)) && (k == 0 || t[k - 1].s != "::");
        if let Some(e) = (k + 2..t.len()).find(|&j| t[j].s == ";" || t[j].s == "{").filter(|_| item) {
            let last = if t[e].s == "{" { t[close(t, e) - 1].line } else { t[e].line };
            out.push((t[k + 1].s.clone(), t[k].line, last));
        }
        if t[k].s == "fn" && t.get(k + 1).is_some_and(|x| is_ident(&x.s)) {
            let Some(p) = (k + 2..t.len()).find(|&j| t[j].s == "(") else { continue };
            // The body is the first `{` (or `;` for a declaration) after the parameters, outside
            // the return type's brackets: `-> [T; 3]` and `-> (A, [T; 3])` hold a `;`.
            let mut j = close(t, p);
            while j < t.len() && t[j].s != "{" && t[j].s != ";" {
                j = if t[j].s == "(" || t[j].s == "[" { close(t, j) } else { j + 1 };
            }
            if let Some(b) = Some(j).filter(|&b| b < t.len() && t[b].s == "{") {
                out.push((t[k + 1].s.clone(), t[k].line, t[close(t, b) - 1].line));
            }
        }
    }
    out
}

/// What an entry of [`AUTHORING_ALLOWLIST`] can name: [`fn_ranges`], and by its path every item
/// of [`tape_items`] that has one.
fn authoring_ranges(x: &Lexed) -> Vec<(String, usize, usize)> {
    let mut out = fn_ranges(&x.toks);
    out.extend(x.items().iter().filter(|(n, _, _)| n.contains("::")).cloned());
    out
}

/// Line ranges of `#[cfg(test)] mod name { .. }` bodies.
fn test_modules(t: &[Tok]) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    for k in 0..t.len() {
        let cfg_test = ["#", "[", "cfg", "(", "test", ")", "]"].iter().enumerate().all(|(d, w)| t.get(k + d).is_some_and(|x| x.s == *w));
        if cfg_test {
            let mut j = skip_attrs_vis(t, k + 7, t.len());
            if t.get(j).is_some_and(|x| x.s == "mod") && t.get(j + 2).is_some_and(|x| x.s == "{") {
                j += 2;
                out.push((t[j].line, t[close(t, j) - 1].line));
            }
        }
    }
    out
}

/// Item-level `impl`, `trait` and `mod` blocks: `(name, body open, body close)` token indices.
/// An `impl` is named by its self type's last path segment (before generics and any `where`
/// clause), a `trait` or `mod` by its name. An `impl` in argument or return position
/// (`x: impl Trait`) is not a block.
fn impl_blocks(t: &[Tok]) -> Vec<(String, usize, usize)> {
    let mut out = Vec::new();
    for k in 0..t.len() {
        let is_impl = t[k].s == "impl" && (k == 0 || ["}", ";", "]", "{", "unsafe"].contains(&t[k - 1].s.as_str()));
        let named = (t[k].s == "trait" || t[k].s == "mod") && t.get(k + 1).is_some_and(|x| is_ident(&x.s));
        if !is_impl && !named {
            continue;
        }
        // The body is the first `{` outside brackets and generics; the header ends at `where`.
        let (mut j, mut depth, mut for_at, mut head_end) = (k + 1, 0i32, None, None);
        while j < t.len() {
            match t[j].s.as_str() {
                "(" | "[" => {
                    j = close(t, j);
                    continue;
                }
                "<" => depth += 1,
                ">" => depth -= 1,
                "for" if depth == 0 && head_end.is_none() => for_at = Some(j),
                "where" if depth == 0 => head_end = head_end.or(Some(j)),
                "{" if depth == 0 => break,
                ";" if depth == 0 => break,
                _ => {}
            }
            j += 1;
        }
        if j >= t.len() || t[j].s != "{" {
            continue;
        }
        let end = head_end.unwrap_or(j);
        let name = if named {
            t[k + 1].s.clone()
        } else {
            // The self type: after `for`, or after the impl's generics; its last path segment.
            let mut s = for_at.map_or(k + 1, |f| f + 1);
            if for_at.is_none() && t[s].s == "<" {
                let mut d = 0i32;
                while s < end {
                    d += i32::from(t[s].s == "<") - i32::from(t[s].s == ">");
                    s += 1;
                    if d == 0 {
                        break;
                    }
                }
            }
            let mut name = String::new();
            while s < end && t[s].s != "<" {
                if is_ident(&t[s].s) && !["mut", "dyn"].contains(&t[s].s.as_str()) {
                    name = t[s].s.clone();
                }
                s += 1;
            }
            name
        };
        out.push((name, j, close(t, j) - 1));
    }
    out
}

/// `(name, first line, last line)` of the items a [`TAPE_HOME`] entry can name: `struct`/`enum`
/// items and functions, each qualified by every enclosing `mod`, `impl` (its self type), `trait`
/// and function, joined by `::` (`Pinned::build_tape`, `outer::inner`); a trait method without a
/// body covers its declaration. Waivers are line ranges: an item nested in an allowlisted function
/// is part of it, and an item sharing a line with another would waive it too (the tree is
/// rustfmt-formatted: one item per line).
fn tape_items(t: &[Tok]) -> Vec<(String, usize, usize)> {
    let mut scopes = impl_blocks(t);
    // `(name, keyword index, first line, last line)` before qualification.
    let mut raw: Vec<(String, usize, usize, usize)> = Vec::new();
    for k in 0..t.len() {
        let item = (t[k].s == "struct" || t[k].s == "enum") && t.get(k + 1).is_some_and(|x| is_ident(&x.s)) && (k == 0 || t[k - 1].s != "::");
        if let Some(e) = (k + 2..t.len()).find(|&j| t[j].s == ";" || t[j].s == "{").filter(|_| item) {
            let last = if t[e].s == "{" { t[close(t, e) - 1].line } else { t[e].line };
            raw.push((t[k + 1].s.clone(), k, t[k].line, last));
        }
        if t[k].s == "fn" && t.get(k + 1).is_some_and(|x| is_ident(&x.s)) {
            let Some(p) = (k + 2..t.len()).find(|&j| t[j].s == "(") else { continue };
            let mut j = close(t, p);
            while j < t.len() && t[j].s != "{" && t[j].s != ";" {
                j = if t[j].s == "(" || t[j].s == "[" { close(t, j) } else { j + 1 };
            }
            if j >= t.len() {
                continue;
            }
            let last = if t[j].s == "{" {
                scopes.push((t[k + 1].s.clone(), j, close(t, j) - 1));
                t[close(t, j) - 1].line
            } else {
                t[j].line
            };
            raw.push((t[k + 1].s.clone(), k, t[k].line, last));
        }
    }
    raw.into_iter()
        .map(|(n, k, a, b)| {
            let mut outer: Vec<&(String, usize, usize)> = scopes.iter().filter(|(_, o, c)| *o < k && k < *c).collect();
            outer.sort_by_key(|(_, o, _)| *o);
            let path: Vec<&str> = outer.iter().map(|(m, _, _)| m.as_str()).chain([n.as_str()]).collect();
            (path.join("::"), a, b)
        })
        .collect()
}

/// `(type, method, the names its return type holds by value)` for the methods of the `impl`
/// blocks under `src/` of `krates` that take `self` (`Self` read as the type): a method returning a shaped
/// type is a constructor of it, which [`SCOPED_HOMES`] items may call only for types they may
/// build.
fn ctor_methods(files: &[(String, String)], krates: &[&str]) -> Vec<(String, String, Vec<String>)> {
    let mut out = Vec::new();
    for (path, text) in files {
        if path == SELF || !krates.contains(&path.split('/').next().unwrap_or("")) || !path.contains("/src/") {
            continue;
        }
        let source = lexed(text);
        let (lines, toks) = (&source.lines[..], &source.toks[..]);
        for &(ref name, a, _) in source.items() {
            let segs: Vec<&str> = name.split("::").collect();
            let [.., ty, m] = segs[..] else { continue };
            let Some(k) = toks.iter().position(|x| x.line == a && x.s == "fn") else { continue };
            let Some(open) = (k..toks.len()).find(|&j| toks[j].s == "{" || toks[j].s == ";") else { continue };
            // `self` as the first parameter.
            let Some(paren) = (k..open).find(|&j| toks[j].s == "(") else { continue };
            let first_end = (paren + 1..open).find(|&j| toks[j].s == "," || toks[j].s == ")").unwrap_or(open);
            let takes_self = toks[paren + 1..first_end].iter().any(|x| x.s == "self");
            // Lifetimes dropped, so `&'a T` reads as a borrow.
            let raw = return_type(&lines, a).unwrap_or_default();
            let mut ret = String::new();
            let mut chars = raw.chars().peekable();
            while let Some(c) = chars.next() {
                if c == '\'' {
                    while chars.peek().is_some_and(|c| c.is_alphanumeric() || *c == '_') {
                        chars.next();
                    }
                } else {
                    ret.push(c);
                }
            }
            let held: Vec<String> = words_of(&ret)
                .iter()
                .filter(|(p, _)| !ret[..*p].trim_end().trim_end_matches(['[', '(']).ends_with('&'))
                .map(|(_, x)| if *x == "Self" { ty.to_string() } else { x.to_string() })
                .collect();
            if takes_self {
                out.push((ty.to_string(), m.to_string(), held));
            }
        }
    }
    out
}

/// Whether `t[k]` is inside the parentheses of a `matches!(..)`.
fn in_matches(t: &[Tok], k: usize) -> bool {
    // Only the pattern: after the scrutinee's top-level comma, before any guard, and not inside
    // a block.
    let mut depth = 0i32;
    let mut comma = false;
    for j in (0..k).rev() {
        match t[j].s.as_str() {
            ")" | "]" | "}" => depth += 1,
            "(" | "[" | "{" if depth > 0 => depth -= 1,
            "if" if depth == 0 && !comma => return false,
            "," if depth == 0 => comma = true,
            "(" => return comma && j >= 2 && t[j - 1].s == "!" && t[j - 2].s == "matches",
            "[" | "{" => return false,
            _ => {}
        }
    }
    false
}

/// The lines in tokens `t` on lines `a..=b` where a [`SCOPED_HOMES`] item names a shaped type
/// outside `builds` and `names`, uses a type of `names` (not of `builds`) as a path outside a
/// pattern (`T::f`, `<T as Tr>::f`, `<T>::f`, a literal `T { .. }`, and in `use`), or calls a
/// method `.m(..)` or
/// `.m::<..>(..)` ([`ctor_methods`]) returning a visible shaped type outside `builds`, unless
/// that `Type::m` is one of the file's [`SCOPED_COLLISIONS`] (`excused`).
#[allow(clippy::too_many_arguments)]
fn scoped_foreign(
    t: &[Tok],
    a: usize,
    b: usize,
    seen: &[String],
    builds: &[&str],
    names: &[&str],
    ctors: &[(String, String, Vec<String>)],
    excused: &[&str],
) -> Vec<usize> {
    let mut out = Vec::new();
    let first = t.partition_point(|x| x.line < a);
    for k in (first..t.len()).take_while(|&k| t[k].line <= b) {
        let s = t[k].s.as_str();
        let own = builds.contains(&s);
        if seen.iter().any(|x| x == s) && !own {
            let next = t.get(k + 1).map_or("", |x| x.s.as_str());
            // `<T as Tr>::f`, `<a::T>::f` (also `Vec<T>::new()`: refused too, failing closed).
            let qualified = next == "as" || (next == ">" && t.get(k + 2).is_some_and(|x| x.s == "::"));
            // A struct literal `T { .. }` (not a declaration, an impl head or a return type).
            let prev = if k > 0 { t[k - 1].s.as_str() } else { "" };
            let literal = next == "{" && !["->", "impl", "for", "struct", "enum", "union", "trait", "dyn"].contains(&prev);
            let path_use = next == "::" || qualified || literal;
            let end = path_end(t, k) + 1;
            let end = if t.get(end).is_some_and(|x| x.s == "(" || x.s == "{") { close(t, end) } else { end };
            if !names.contains(&s) || qualified || in_use(t, k) || (path_use && !in_pattern(t, k, end) && !in_matches(t, k)) {
                out.push(t[k].line);
            }
        }
        if s == "." && t.get(k + 2).is_some_and(|x| x.s == "(" || x.s == "::") {
            let m = t[k + 1].s.as_str();
            // A listed collision excuses the call only in an entry that may build a type with a
            // method of that name.
            let collides = ctors.iter().any(|(t2, n2, _)| n2 == m && builds.contains(&t2.as_str()));
            let builds_other = ctors.iter().any(|(ty, n, held)| {
                n == m
                    && held.iter().any(|r| seen.contains(r) && !builds.contains(&r.as_str()))
                    && !(collides && excused.contains(&format!("{ty}::{n}").as_str()))
            });
            if builds_other {
                out.push(t[k].line);
            }
        }
    }
    out
}

/// The exemption lists a scan honours (the constants, or variations of them in tests).
#[derive(Clone)]
struct Exempt<'a> {
    authoring: Vec<(&'a str, &'a str)>,
    tape_home: Vec<(&'a str, &'a str)>,
    /// `(file, item, types it may build, types it may only name)` of the [`SCOPED_HOMES`] items
    /// (also in `tape_home`).
    scoped: Vec<(&'a str, &'a str, &'a [&'a str], &'a [&'a str])>,
    /// `(file, Type::method)` of [`SCOPED_COLLISIONS`].
    collisions: Vec<(&'a str, &'a str)>,
    ffi_transmute: Vec<&'a str>,
    recompile_check: Vec<(&'a str, &'a str)>,
    fixtures: Vec<&'a str>,
    values: Vec<(&'a str, &'a str)>,
    names: Vec<(&'a str, &'a str)>,
    captures: Vec<(&'a str, &'a str)>,
}

impl<'a> Exempt<'a> {
    /// The entries of one file. A scan of the file sees no others.
    fn of(&self, path: &str) -> Exempt<'a> {
        let mut ex = self.clone();
        ex.authoring.retain(|x| x.0 == path);
        ex.tape_home.retain(|x| x.0 == path);
        ex.scoped.retain(|x| x.0 == path);
        ex.collisions.retain(|x| x.0 == path);
        ex.ffi_transmute.retain(|x| *x == path);
        ex.recompile_check.retain(|x| x.0 == path);
        ex.fixtures.retain(|x| *x == path);
        ex.values.retain(|x| x.0 == path);
        ex.names.retain(|x| x.0 == path);
        ex.captures.retain(|x| x.0 == path);
        ex
    }
}

impl Exempt<'static> {
    fn real() -> Self {
        Exempt {
            authoring: AUTHORING_ALLOWLIST.iter().flat_map(|(p, fns, _)| fns.iter().map(move |f| (*p, *f))).collect(),
            tape_home: TAPE_HOME
                .iter()
                .flat_map(|(p, items, _)| items.iter().map(move |i| (*p, *i)))
                .chain(SCOPED_HOMES.iter().flat_map(|(p, items, _, _, _)| items.iter().map(move |i| (*p, *i))))
                .collect(),
            scoped: SCOPED_HOMES
                .iter()
                .flat_map(|(p, items, builds, names, _)| items.iter().map(move |i| (*p, *i, *builds, *names)))
                .collect(),
            collisions: SCOPED_COLLISIONS.iter().map(|(p, m, _)| (*p, *m)).collect(),
            ffi_transmute: FFI_TRANSMUTE_ALLOWLIST.iter().map(|(p, _)| *p).collect(),
            recompile_check: RECOMPILE_CHECK_ALLOWLIST.iter().flat_map(|(p, fns, _)| fns.iter().map(move |f| (*p, *f))).collect(),
            fixtures: ENGINE_TEST_FIXTURES.iter().map(|(p, _)| *p).collect(),
            values: VALUE_TYPES.iter().map(|(p, n, _)| (*p, *n)).collect(),
            names: NAMED_OTHERWISE.iter().map(|(p, n, _)| (*p, *n)).collect(),
            captures: CAPTURES.iter().map(|(p, n, _)| (*p, *n)).collect(),
        }
    }
}

/// Scan `(path relative to crates/, source)` pairs. Violations in [`OPEN_MOVES`] files are
/// included; [`law1_violations`] is the gate's verdict.
pub fn scan(files: &[(String, String)]) -> Vec<Violation> {
    scan_with(files, &Exempt::real())
}

/// Whether an open move accounts for `x`: an authoring rule, inside one of its items.
fn in_open_move(files: &[(String, String)], (path, items, _, _): &(&str, &[&str], usize, &str), x: &Violation) -> bool {
    x.path == *path
        && AUTHORING_RULES.contains(&x.rule)
        && files.iter().find(|(p, _)| p == path).is_some_and(|(_, text)| {
            lexed(text).items().iter().any(|(n, a, b)| items.contains(&n.as_str()) && *a < x.line && x.line <= *b + 1)
        })
}

/// The violations that fail the gate: all of them, except the authoring sites of open moves.
pub fn law1_violations(files: &[(String, String)], v: Vec<Violation>) -> Vec<Violation> {
    v.into_iter().filter(|x| !OPEN_MOVES.iter().any(|m| in_open_move(files, m, x))).collect()
}

/// The repository's files, relative to its root, that a registered emission job writes: a
/// program of this repository makes them from its source, Git ignores them, and
/// `scripts/check-artifacts` refuses a commit in which either fails.
static EMITTED: LazyLock<HashSet<String>> = LazyLock::new(|| {
    let registry = std::process::Command::new("python3")
        .current_dir(crates_dir().join("../.."))
        .args(["-B", "scripts/registries.py", "artifacts"])
        .output()
        .expect("read the emission registry");
    assert!(registry.status.success(), "{}", String::from_utf8_lossy(&registry.stderr));
    let table = String::from_utf8(registry.stdout).expect("UTF-8 emission registry");
    let mut rows = table.lines().filter(|l| !l.is_empty() && !l.starts_with('#'));
    assert_eq!(rows.next().and_then(|h| h.split('\t').nth(5)), Some("outputs"), "the columns of the emission registry");
    rows.flat_map(|l| l.split('\t').nth(5).expect("outputs").split(' ').map(str::to_string)).collect()
});

/// Whether the file that `path` (relative to `crates/`) names by `name` is one a job writes: an
/// include is relative to the file it is in, a read to the crate.
fn emitted(path: &str, name: &str) -> bool {
    let dir = Path::new(path).parent().unwrap_or(Path::new(""));
    let krate = Path::new(path.split('/').next().unwrap_or(""));
    [dir, krate].iter().any(|from| {
        let mut out: Vec<String> = Vec::new();
        for c in Path::new("dsig-v2/crates").join(from).join(name).components() {
            match c {
                Component::ParentDir => drop(out.pop()),
                Component::Normal(x) => out.push(x.to_string_lossy().into_owned()),
                _ => {}
            }
        }
        EMITTED.contains(&out.join("/"))
    })
}

/// The paths that the include or read on line `n` names. In `concat!("a/", $name, ".b")` inside a
/// `macro_rules!`, `$name` is each literal the file passes to that macro.
fn paths_read(lines: &[Line], n: usize) -> Vec<String> {
    let line = &lines[n];
    if !(line.code.contains("concat!") && line.code.contains('$')) {
        return line.strs.clone();
    }
    let Some(at) = (0..n).rev().find(|&k| lines[k].code.contains("macro_rules!")) else { return line.strs.clone() };
    let w = words_of(&lines[at].code);
    let Some(name) = w.iter().position(|x| x.1 == "macro_rules").and_then(|k| w.get(k + 1)) else { return line.strs.clone() };
    let [head, tail] = &line.strs[..] else { return line.strs.clone() };
    let call = format!("{}!(\"\")", name.1);
    let given = lines.iter().filter(|l| l.code.contains(&call)).flat_map(|l| l.strs.first());
    let paths: Vec<String> = given.map(|x| format!("{head}{x}{tail}")).collect();
    if paths.is_empty() { line.strs.clone() } else { paths }
}

/// What the scan of one file needs to know of all of them. Of the exemptions it depends on the
/// value types and the scoped homes' crates alone.
struct World {
    ir: Vec<String>,
    fields: Vec<String>,
    shaped: Vec<(String, String)>,
    ctors: Vec<(String, String, Vec<String>)>,
    own: HashMap<String, HashSet<String>>,
}

impl World {
    fn of(files: &[(String, String)], ex: &Exempt) -> Self {
        let ir = ir_types(files);
        let fields = field_types(files);
        let shaped = shaped_types(files, &Ctx { fields: &fields }, &ex.values);
        let mut krates: Vec<&str> = SCOPED_HOMES.iter().map(|(p, _, _, _, _)| p.split('/').next().unwrap_or("")).collect();
        krates.dedup();
        World { ctors: ctor_methods(files, &krates), own: own_names(files, &ir), ir, fields, shaped }
    }
}

fn scan_with(files: &[(String, String)], ex: &Exempt) -> Vec<Violation> {
    scan_in(files, &World::of(files, ex), ex)
}

fn scan_in(files: &[(String, String)], world: &World, ex: &Exempt) -> Vec<Violation> {
    let mut out = Vec::new();
    for (path, text) in files {
        scan_file(path, text, world, &ex.of(path), &mut out);
    }
    out
}

/// The violations of one file, given its own exemptions ([`Exempt::of`]).
fn scan_file(path: &String, text: &str, world: &World, ex: &Exempt, out: &mut Vec<Violation>) {
    let World { ir, fields, shaped, ctors, own } = world;
    let ctx = Ctx { fields };
    if path == SELF {
        return;
    }
    let home = IR_HOME.contains(&path.as_str());
    let transmute_ok = ex.ffi_transmute.contains(&path.as_str());
    let source = lexed(text);
    let (lines, toks) = (&source.lines[..], &source.toks[..]);
    // Line ranges where authoring rules are waived: allowlisted functions and tape-home
    // items; and, for the gate-polynomial rules only, the test modules of engine fixtures.
    let mut waived: Vec<(usize, usize)> = Vec::new();
    let mut recompile_waived: Vec<(usize, usize)> = Vec::new();
    for (name, a, b) in authoring_ranges(&source) {
        if ex.authoring.contains(&(path.as_str(), name.as_str())) {
            waived.push((a, b));
        }
        if ex.recompile_check.contains(&(path.as_str(), name.as_str())) {
            recompile_waived.push((a, b));
        }
    }
    // The constraint-shaped types the file can name, aliases included.
    let seen = if home {
        Vec::new()
    } else {
        let mut seen = visible(&shaped, path, &uses(&toks, path.split('/').next().unwrap_or("")));
        // `use ..::OpenHypergraph as G;` and `type G = OpenHypergraph;` name a shaped type too.
        for k in 1..toks.len().saturating_sub(1) {
            let renamed = toks[k].s == "as" && seen.contains(&toks[k - 1].s);
            let aliased = toks[k].s == "type"
                && toks.get(k + 2).is_some_and(|x| x.s == "=")
                && toks.get(path_end(&toks, k + 3)).is_some_and(|x| seen.contains(&x.s));
            if let Some(n) = toks.get(k + 1).filter(|x| (renamed || aliased) && is_ident(&x.s) && !seen.contains(&x.s)) {
                seen.push(n.s.clone());
            }
        }
        seen
    };
    // Lines where a scoped-home item names, path-uses or builds a shaped type its entry
    // does not let it build.
    let mut foreign: Vec<usize> = Vec::new();
    for &(ref name, a, b) in source.items() {
        if ex.tape_home.contains(&(path.as_str(), name.as_str())) {
            let entry = ex.scoped.iter().find(|(p, i, _, _)| *p == path.as_str() && *i == name.as_str());
            let excused: Vec<&str> = ex.collisions.iter().filter(|(p, _)| *p == path.as_str()).map(|(_, m)| *m).collect();
            let outside = entry
                .map_or_else(Vec::new, |(_, _, builds, names)| scoped_foreign(&toks, a, b, &seen, builds, names, &ctors, &excused));
            if outside.is_empty() {
                waived.push((a, b));
            }
            foreign.extend(outside);
        }
    }
    let fixture = if ex.fixtures.contains(&path.as_str()) { test_modules(&toks) } else { Vec::new() };
    let mut flag = |line: usize, rule: &'static str| {
        let inside = |r: &[(usize, usize)]| r.iter().any(|&(a, b)| a <= line && line <= b);
        if AUTHORING_RULES.contains(&rule) && (home || inside(&waived)) {
            return;
        }
        if rule == "descriptor-json-in-rust" && inside(&recompile_waived) {
            return;
        }
        if rule.starts_with("gate-polynomial") && inside(&fixture) {
            return;
        }
        let v = Violation { path: path.clone(), line: line + 1, rule };
        if !out.contains(&v) {
            out.push(v);
        }
    };
    for line in foreign {
        flag(line, "scoped-home-foreign-type");
    }
    let file_code: String = lines.iter().map(|l| l.code.as_str()).collect::<Vec<_>>().join("\n");
    // IR aliases (`use ..::ir::Expr as Shape;`, `type Shape = Expr;`) are IR types here too.
    let mine = own.get(path.split('/').next().unwrap_or(""));
    let mut ir: Vec<String> = ir.iter().filter(|n| !mine.is_some_and(|m| m.contains(*n))).cloned().collect();
    loop {
        let before = ir.len();
        for k in 0..toks.len() {
            let renamed = toks[k].s == "as" && k > 0 && ir.contains(&toks[k - 1].s);
            // `type Y = X;` or `type Y = a::b::X;`
            let aliased = toks[k].s == "type"
                && toks.get(k + 2).is_some_and(|x| x.s == "=")
                && toks.get(path_end(&toks, k + 3)).is_some_and(|x| ir.contains(&x.s));
            if let Some(n) = toks.get(k + 1).filter(|_| renamed || aliased).filter(|x| is_ident(&x.s) && !ir.contains(&x.s)) {
                ir.push(n.s.clone());
            }
        }
        if ir.len() == before {
            break;
        }
    }
    if !home {
        for (name, line, rule) in shaped_items(&items(&toks), &ctx) {
            if !ex.values.contains(&(path.as_str(), name.as_str())) {
                flag(line, rule);
            }
        }
        shaped_code(&toks, &ctx, &seen, &mut flag);
    }
    if !home && file_code.contains("from_canonical_dcbor") {
        // A `Cbor::Map(..)`/`Cbor::Array(..)` value expression (not a pattern) in a file that
        // loads descriptors: a descriptor assembled in Rust.
        let mut cbor = vec!["Cbor".to_string()];
        for k in 1..toks.len() {
            if let Some(n) = toks.get(k + 1).filter(|_| toks[k].s == "as" && toks[k - 1].s == "Cbor") {
                cbor.push(n.s.clone());
            }
        }
        let builds = (0..toks.len()).any(|k| {
            let ctor = cbor.contains(&toks[k].s)
                && toks.get(k + 1).is_some_and(|x| x.s == "::")
                && toks.get(k + 2).is_some_and(|x| ["Map", "Array", "Text", "Uint", "Bytes"].contains(&x.s.as_str()))
                && toks.get(k + 3).is_some_and(|x| x.s == "(");
            if !ctor {
                return false;
            }
            let after = close(&toks, k + 3);
            let next = toks.get(after).map_or("", |x| x.s.as_str());
            let next2 = toks.get(after + 1).map_or("", |x| x.s.as_str());
            let pattern = next == "=>" || next == "|" || next == "else" || (next == "=" && next2 != "=")
                || (k > 0 && ["let", "|"].contains(&toks[k - 1].s.as_str()));
            !pattern
        });
        if builds {
            flag(0, "descriptor-dcbor-built-in-rust");
        }
    }
    let mut in_pub_struct = false;
    for (n, line) in lines.iter().enumerate() {
        let code = line.code.as_str();
        let w = words_of(code);
        for k in 0..w.len() {
            let (pos, word) = w[k];
            let prev = if k > 0 { w[k - 1].1 } else { "" };
            let next = w.get(k + 1).map_or("", |x| x.1);
            let rest = code[pos + word.len()..].trim_start();
            if ["struct", "enum", "union", "trait", "type"].contains(&word)
                && !home
                && camel_words(next).iter().any(|cw| AST_WORDS.contains(&cw.as_str()))
                && !ex.names.contains(&(path.as_str(), next))
            {
                flag(n, "ast-type-outside-ir");
            }
            if word == "fn" && !home {
                let parts: Vec<&str> = next.split('_').collect();
                if parts.iter().any(|p| BUILD_VERBS.contains(p)) && parts.iter().any(|p| BUILD_NOUNS.contains(p)) {
                    flag(n, "constraint-builder-fn");
                }
                let ret = return_type(&lines, n).unwrap_or_default();
                let doc = preceding_doc(&lines, n);
                if (ret == "Ext5" || ret == "Fp")
                    && (parts.iter().any(|p| POLY_NAME_WORDS.contains(p)) || POLY_DOC_WORDS.iter().any(|d| doc.contains(d)))
                {
                    flag(n, "hand-written-constraint-polynomial");
                }
            }
            // The IR's types are structs: `PlanChoice::Table` is a variant of another type.
            let variant = code[..pos].strip_suffix("::").is_some_and(|b| {
                words_of(b).last().is_some_and(|(p, x)| p + x.len() == b.len() && x.starts_with(|c: char| c.is_uppercase()))
            });
            if !home && !variant && ir.iter().any(|t| t == word) {
                // A return type (`-> &'a X {`) names the type, it does not build one.
                let before = &code[..pos];
                let in_return_type = before.rfind("->").is_some_and(|r| !before[r..].contains(['{', '=', ';']));
                let decl = ["struct", "enum", "impl", "for", "union", "trait"].contains(&prev) || in_return_type;
                let ctor = (rest.starts_with('{') || rest.starts_with('(')) && !decl;
                let path_use = rest.starts_with("::")
                    && !(word == "PiopDescriptor"
                        && rest.starts_with("::from_canonical_dcbor"));
                if ctor || path_use {
                    flag(n, "ir-constructed-outside-loader");
                }
            }
            if word == "impl" {
                let tail = &code[pos..];
                let builds = ["Default", "Clone", "From", "TryFrom", "FromStr", "Deserialize"]
                    .iter()
                    .any(|tr| words_of(tail).iter().any(|(_, x)| x == tr));
                let target = tail.rsplit_once(" for ").map(|(_, t)| t.trim().trim_end_matches('{').trim());
                if builds && target.is_some_and(|t| ir.iter().any(|x| x == words_of(t).first().map_or("", |w| w.1))) {
                    flag(n, "ir-builder-impl");
                }
            }
            if word == "transmute" && !transmute_ok {
                flag(n, "transmute");
            }
        }
        if home {
            if code.contains("#[derive(") && (code.contains("Default") || code.contains("Clone")) {
                let decl = lines[n + 1..].iter().map(|l| l.code.trim()).find(|c| !c.is_empty() && !c.starts_with("#["));
                if decl.is_some_and(|d| d.contains("struct ") || (d.starts_with("enum ") && !d.starts_with("pub"))) {
                    flag(n, "ir-derives-builder");
                }
            }
            let t = code.trim();
            if t.starts_with("pub struct ") && t.ends_with('{') {
                in_pub_struct = true;
            } else if in_pub_struct && t.starts_with('}') {
                in_pub_struct = false;
            } else if in_pub_struct && t.starts_with("pub") {
                flag(n, "ir-public-field");
            }
            if t.starts_with("pub struct ") && t.contains("(pub") {
                flag(n, "ir-public-field");
            }
            if words_of(code).iter().any(|(_, x)| *x == "fn")
                && t.starts_with("pub")
                && !code.contains("fn from_canonical_dcbor")
            {
                let ret = return_type(&lines, n).unwrap_or_default();
                let by_value = words_of(&ret).iter().any(|(p, x)| {
                    (*x == "Self" || ir.iter().any(|t| t == x)) && !ret[..*p].trim_end().trim_end_matches(['[', '(']).ends_with('&')
                });
                if by_value {
                    flag(n, "ir-public-constructor");
                }
            }
        }
        if !home {
            for s in &line.strs {
                let s = &s.replace("\\\"", "\"");
                let key = DESCRIPTOR_KEYS.iter().any(|k| s == k || s.contains(&format!("\"{k}\"")));
                if key || DESCRIPTOR_OPS.iter().any(|op| s.contains(op)) {
                    flag(n, "descriptor-json-in-rust");
                }
            }
        }
        let reads = ["include_bytes", "include_str", "read", "read_to_string"].iter().any(|r| {
            w.iter().any(|(p, x)| x == r && code[p + x.len()..].trim_start().starts_with(['!', '(']))
        });
        let named: Vec<String> = paths_read(lines, n)
            .into_iter()
            .filter(|s| s.ends_with(".json") || s.ends_with(".cbor") || s.contains("descriptors/"))
            .collect();
        let descriptor_path = !named.is_empty();
        let captured = |s: &String| ex.captures.iter().any(|(p, end)| p == path && s.ends_with(end));
        if reads && !named.iter().all(|s| emitted(path, s) || captured(s)) {
            let lo = n.saturating_sub(4);
            let pinned = lines[lo..lines.len().min(n + 5)]
                .iter()
                .any(|l| l.strs.iter().any(|s| s.len() == 64 && s.bytes().all(|c| c.is_ascii_hexdigit())));
            if !pinned {
                flag(n, "unpinned-descriptor-include");
            }
        }
        let writes = ["write", "create"].iter().any(|r| w.iter().any(|(_, x)| x == r));
        if writes && descriptor_path {
            flag(n, "descriptor-written-from-rust");
        }
        if !home
            && path != "dsig-field/src/keccak.rs"
            && w.iter().any(|(_, x)| {
                matches!(
                    *x,
                    "PIN_DOMAIN"
                        | "DCBOR_PIN_DOMAIN"
                        | "IR_CACHE_PIN_DOMAIN"
                        | "DOMAIN_DESCRIPTOR_PIN"
                        | "DOMAIN_DESCRIPTOR_DCBOR_PIN"
                        | "DOMAIN_DESCRIPTOR_IR_CACHE"
                )
            })
        {
            flag(n, "pin-recomputed");
        }
        if !home
            && file_code.contains("from_canonical_dcbor")
            && w.iter().any(|(p, x)| {
                (*x == "concat" || *x == "format") && code[p + x.len()..].trim_start().starts_with('!')
            })
        {
            flag(n, "descriptor-json-in-rust");
        }
    }
    if !home
        && file_code.contains("from_canonical_dcbor")
        && words_of(&file_code).iter().any(|(_, x)| {
            let x = x.to_ascii_lowercase().replace('_', "");
            x == "0x21" || x == "0x21u8" || x == "33u8" || x == "0x25" || x == "0x25u8" || x == "37u8"
        })
    {
        flag(0, "pin-recomputed");
    }
}

fn crates_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().to_path_buf()
}

fn collect(dir: &Path, root: &Path, out: &mut Vec<(String, String)>) {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            if p.file_name().is_some_and(|n| n != "target") {
                collect(&p, root, out);
            }
        } else if p.extension().is_some_and(|e| e == "rs") {
            let rel = p.strip_prefix(root).unwrap().to_string_lossy().replace('\\', "/");
            out.push((rel, std::fs::read_to_string(&p).unwrap()));
        }
    }
}

fn tree() -> Vec<(String, String)> {
    static TREE: LazyLock<Vec<(String, String)>> = LazyLock::new(|| {
        let root = crates_dir();
        let mut files = Vec::new();
        collect(&root, &root, &mut files);
        files
    });
    TREE.clone()
}

fn show(v: &[Violation]) -> String {
    v.iter().map(|v| format!("  {}:{} {}", v.path, v.line, v.rule)).collect::<Vec<_>>().join("\n")
}

#[test]
fn the_tree_passes_the_gate() {
    let files = tree();
    assert!(files.iter().any(|(p, _)| p == "dsig-piop/src/ir.rs"));
    let v = law1_violations(&files, scan(&files));
    assert!(v.is_empty(), "Law #1 violations:\n{}", show(&v));
}

/// The open moves are reported, not hidden: each entry still authors a relation (so a finished
/// move must delete its entry), and only authoring rules are waived for it.
#[test]
fn open_moves_are_still_open() {
    let files = tree();
    let v = scan(&files);
    let paths: Vec<&str> = OPEN_MOVES.iter().map(|(p, ..)| *p).collect();
    assert_sorted_exact(&paths, &files, "OPEN_MOVES");
    let mut report = Vec::new();
    let mut wrong = Vec::new();
    for entry in OPEN_MOVES {
        let (p, items, pinned, row) = entry;
        let n = v.iter().filter(|x| in_open_move(&files, entry, x)).count();
        for item in *items {
            let alone = (*p, &[*item][..], 0, *row);
            assert!(v.iter().any(|x| in_open_move(&files, &alone, x)), "{p} {item} ({row}) is in OPEN_MOVES but authors nothing the gate sees");
        }
        assert!(n > 0, "{p} ({row}) is in OPEN_MOVES but authors nothing the gate sees: delete the entry");
        report.push(format!("  {p}: {n} authoring sites ({row})"));
        if n != *pinned {
            wrong.push(format!("  {p}: pinned {pinned}, found {n}"));
        }
    }
    eprintln!("Law #1 open moves (notes/law1-inventory.md):\n{}", report.join("\n"));
    assert!(wrong.is_empty(), "OPEN_MOVES counts changed (a new site fails; a removed one lowers the pin):\n{}", wrong.join("\n"));
}

#[test]
fn ir_types_are_found() {
    let ir = ir_types(&tree());
    for t in ["PiopDescriptor", "Table", "Column", "Expr", "PolyGate", "Bus", "BusTerm", "BeforeBound", "KeccakGkrCall"] {
        assert!(ir.iter().any(|x| x == t), "{t} missing from {ir:?}");
    }
}

#[test]
fn field_types_are_found() {
    let f = field_types(&tree());
    for t in ["Fp", "Ext5", "BinExt", "GF2_64"] {
        assert!(f.iter().any(|x| x == t), "{t} missing from {f:?}");
    }
}

fn assert_sorted_exact(paths: &[&str], files: &[(String, String)], what: &str) {
    let mut sorted = paths.to_vec();
    sorted.sort();
    sorted.dedup();
    assert_eq!(paths, sorted.as_slice(), "{what} must be sorted and duplicate-free");
    for p in paths {
        assert!(p.ends_with(".rs") && !p.contains('*') && !p.contains(".."), "{p} is not an exact file path");
        assert!(files.iter().any(|(f, _)| f == p), "{p} does not exist");
    }
}

/// The real tree, scanned with one exemption less at a time.
struct Without {
    files: Vec<(String, String)>,
    world: World,
    base: Vec<Violation>,
}

impl Without {
    /// For each entry of the list that `list` picks: `check(entry, what dropping it adds to the
    /// real scan)`. An entry is of one file, and the scan of another does not see it
    /// ([`Exempt::of`]), so that file is scanned again.
    fn each<T>(
        &self,
        list: impl for<'e> Fn(&'e mut Exempt<'static>) -> &'e mut Vec<T>,
        file: impl Fn(&T) -> &'static str,
        check: impl Fn(T, Vec<Violation>),
    ) {
        for k in 0..list(&mut Exempt::real()).len() {
            let mut ex = Exempt::real();
            let entry = list(&mut ex).remove(k);
            let path = file(&entry).to_string();
            let mut v = Vec::new();
            scan_file(&path, self.text(&path), &self.world, &ex.of(&path), &mut v);
            v.retain(|x| !self.base.contains(x));
            check(entry, v);
        }
    }

    fn text(&self, path: &str) -> &str {
        &self.files.iter().find(|(f, _)| f == path).unwrap().1
    }
}

#[test]
fn allowlist_entries_exist_are_exact_and_each_is_needed() {
    let files = tree();
    let real = Exempt::real();
    let world = World::of(&files, &real);
    let base = scan_in(&files, &world, &real);
    let without = Without { files: files.clone(), world, base };
    let base = &without.base;
    let allow_paths: Vec<&str> = AUTHORING_ALLOWLIST.iter().map(|(p, _, _)| *p).collect();
    assert_sorted_exact(&allow_paths, &files, "AUTHORING_ALLOWLIST");
    assert_sorted_exact(&real.ffi_transmute, &files, "FFI_TRANSMUTE_ALLOWLIST");
    assert_sorted_exact(&real.fixtures, &files, "ENGINE_TEST_FIXTURES");
    let tape_paths: Vec<&str> = TAPE_HOME.iter().map(|(p, _, _)| *p).collect();
    assert_sorted_exact(&tape_paths, &files, "TAPE_HOME");
    for (p, items, _) in TAPE_HOME {
        let mut sorted = items.to_vec();
        sorted.sort();
        sorted.dedup();
        assert_eq!(*items, sorted.as_slice(), "TAPE_HOME items of {p} must be sorted and duplicate-free");
    }
    let scoped_paths: Vec<&str> = SCOPED_HOMES.iter().map(|(p, _, _, _, _)| *p).collect();
    let mut dedup = scoped_paths.clone();
    dedup.dedup();
    assert_sorted_exact(&dedup, &files, "SCOPED_HOMES");
    for (p, items, builds, names, _) in SCOPED_HOMES {
        assert!(!builds.iter().any(|t| names.contains(t)), "SCOPED_HOMES {p}: a type both built and only named");
        let tys: Vec<&str> = builds.iter().chain(names.iter()).copied().collect();
        for (what, xs) in [("items", items), ("built types", builds), ("named types", names)] {
            let mut sorted = xs.to_vec();
            sorted.sort();
            sorted.dedup();
            assert_eq!(*xs, sorted.as_slice(), "SCOPED_HOMES {what} of {p} must be sorted and duplicate-free");
        }
        assert!(!TAPE_HOME.iter().any(|(q, _, _)| q == p), "{p} is in TAPE_HOME and SCOPED_HOMES");
        let (_, text) = files.iter().find(|(f, _)| f == p).unwrap();
        let source = lexed(text);
        let toks = &source.toks[..];
        let its = source.items();
        // Every type an entry allows is named by one of its items.
        for ty in &tys {
            let named = its
                .iter()
                .filter(|(n, _, _)| items.contains(&n.as_str()))
                .any(|(_, a, b)| toks.iter().any(|x| *a <= x.line && x.line <= *b && x.s == *ty));
            assert!(named, "SCOPED_HOMES {p}: no item names {ty}");
        }
    }
    let mut all_scoped: Vec<(&str, &str)> = real.scoped.iter().map(|(p, i, _, _)| (*p, *i)).collect();
    all_scoped.sort();
    let n = all_scoped.len();
    all_scoped.dedup();
    assert_eq!(n, all_scoped.len(), "an item is in two SCOPED_HOMES entries");
    // A listed collision is a constructor of a type some entry of the file may not build, a type
    // that entry may build has a method of the same name, and dropping it adds violations.
    let krates: Vec<&str> = SCOPED_HOMES.iter().map(|(p, _, _, _, _)| p.split('/').next().unwrap_or("")).collect();
    let ctors = ctor_methods(&files, &krates);
    for (p, tm, _) in SCOPED_COLLISIONS {
        let (ty, m) = tm.split_once("::").unwrap();
        let real_collision = SCOPED_HOMES.iter().filter(|e| e.0 == *p).any(|(_, _, builds, _, _)| {
            ctors.iter().any(|(t, n, held)| t == ty && n == m && held.iter().any(|r| !builds.contains(&r.as_str())))
                && ctors.iter().any(|(t, n, _)| n == m && builds.contains(&t.as_str()))
        });
        assert!(real_collision, "{p} {tm} is not a constructor colliding with a method of a type the file may build");
    }
    without.each(
        |ex| &mut ex.collisions,
        |e| e.0,
        |(p, tm), v| assert!(!v.is_empty() && v.iter().all(|x| x.path == p), "{p} {tm} is listed but not needed, or reaches other files: {v:?}"),
    );
    assert!(!base.iter().any(|v| v.rule == "scoped-home-foreign-type"), "{:?}", base.iter().filter(|v| v.rule == "scoped-home-foreign-type").collect::<Vec<_>>());
    // A tape-home item waives only the authoring rules, only inside that item, and each needs
    // it: dropping one must add violations, all inside the item.
    without.each(|ex| &mut ex.tape_home, |e| e.0, |(path, item), v| {
        assert!(!v.is_empty(), "{path}::{item} is a tape-home item but needs no exemption");
        let text = without.text(path);
        let ranges: Vec<(usize, usize)> =
            lexed(text).items().iter().cloned().filter(|(n, _, _)| n == item).map(|(_, a, b)| (a, b)).collect();
        // A name shared by two items (a second impl's method on the same type, an item that
        // reuses an allowlisted name in the same scope) would inherit the waiver: refuse it.
        assert_eq!(ranges.len(), 1, "{path}::{item} names {} items; a tape-home item must be unique", ranges.len());
        assert!(
            v.iter().all(|x| x.path == path && AUTHORING_RULES.contains(&x.rule) && ranges.iter().any(|&(a, b)| a < x.line && x.line <= b + 1)),
            "{path}::{item} tape-home exemption reaches outside the item: {v:?}"
        );
    });
    for p in IR_HOME {
        assert!(files.iter().any(|(f, _)| f == p), "{p} does not exist");
    }
    // Remove each entry in turn: the tree must then fail on exactly that file, so no entry is
    // dead weight and none covers more than itself.
    // An authoring entry waives exactly the named functions: dropping one function must add
    // violations, all inside that function.
    without.each(|ex| &mut ex.authoring, |e| e.0, |(path, func), v| {
        assert!(!v.is_empty(), "{path}::{func} is on the allowlist but needs no exemption");
        let text = without.text(path);
        let ranges: Vec<(usize, usize)> =
            authoring_ranges(&lexed(text)).into_iter().filter(|(n, _, _)| n == func).map(|(_, a, b)| (a, b)).collect();
        assert!(
            v.iter().all(|x| x.path == path && AUTHORING_RULES.contains(&x.rule) && ranges.iter().any(|&(a, b)| a < x.line && x.line <= b + 1)),
            "{path}::{func} exemption reaches outside the function: {v:?}"
        );
    });
    without.each(|ex| &mut ex.ffi_transmute, |e| e, |removed, v| {
        assert!(!v.is_empty(), "{removed} is on the FFI allowlist but needs no exemption");
        assert!(v.iter().all(|x| x.path == removed && x.rule == "transmute"), "{removed} exemption hides others: {v:?}");
    });
    let recomp_paths: Vec<&str> = RECOMPILE_CHECK_ALLOWLIST.iter().map(|(p, _, _)| *p).collect();
    assert_sorted_exact(&recomp_paths, &files, "RECOMPILE_CHECK_ALLOWLIST");
    without.each(|ex| &mut ex.recompile_check, |e| e.0, |(path, func), v| {
        assert!(!v.is_empty(), "{path}::{func} is on RECOMPILE_CHECK_ALLOWLIST but needs no exemption");
        let text = without.text(path);
        let ranges: Vec<(usize, usize)> =
            fn_ranges(&lexed(text).toks).into_iter().filter(|(n, _, _)| n == func).map(|(_, a, b)| (a, b)).collect();
        assert!(
            v.iter().all(|x| x.path == path && x.rule == "descriptor-json-in-rust" && ranges.iter().any(|&(a, b)| a < x.line && x.line <= b + 1)),
            "{path}::{func} recompile-check exemption reaches outside the function or hides other rules: {v:?}"
        );
    });
    // A fixture entry waives only lines inside that file's `#[cfg(test)]` modules.
    without.each(|ex| &mut ex.fixtures, |e| e, |removed, v| {
        assert!(!v.is_empty(), "{removed} is an engine fixture but needs no exemption");
        let text = without.text(removed);
        let mods = test_modules(&lexed(text).toks);
        assert!(
            v.iter().all(|x| x.path == removed && mods.iter().any(|&(a, b)| a < x.line && x.line <= b + 1)),
            "{removed} fixture exemption reaches outside its test modules: {v:?}"
        );
    });
    // A value type is exempt as one (file, type) pair; dropping it flags the type itself (and,
    // through propagation, whatever holds or returns it).
    for k in 0..real.values.len() {
        let mut ex = real.clone();
        let (removed, ty) = ex.values.remove(k);
        let v = scan_with(&files, &ex);
        let text = without.text(removed);
        let at: Vec<usize> = fn_ranges(&lexed(text).toks).into_iter().filter(|(n, _, _)| n == ty).map(|(_, a, _)| a + 1).collect();
        assert!(
            v.iter().any(|x| x.path == removed && ["recursive-expression-type", "index-arena-expression-type"].contains(&x.rule) && at.contains(&x.line)),
            "{removed}::{ty} is a value type but is not constraint-shaped: {v:?}"
        );
    }
    // A name or a capture is waived for one type, or one path, of one file.
    for (what, list) in [("NAMED_OTHERWISE", &real.names), ("CAPTURES", &real.captures)] {
        assert!(list.windows(2).all(|w| w[0] < w[1]), "{what} must be sorted and duplicate-free");
    }
    without.each(|ex| &mut ex.names, |e| e.0, |(path, ty), v| {
        assert!(!v.is_empty(), "{path} {ty} is in NAMED_OTHERWISE but needs no exemption");
        let named = |x: &Violation| {
            let line = &lexed(without.text(path)).lines[x.line - 1].code;
            x.path == path && x.rule == "ast-type-outside-ir" && words_of(line).iter().any(|w| w.1 == ty)
        };
        assert!(v.iter().all(named), "{path} {ty} hides others: {v:?}");
    });
    without.each(|ex| &mut ex.captures, |e| e.0, |(path, end), v| {
        assert!(!v.is_empty(), "{path} {end} is in CAPTURES but needs no exemption");
        assert!(v.iter().all(|x| x.path == path && x.rule == "unpinned-descriptor-include"), "{path} {end} hides others: {v:?}");
        assert!(end.ends_with(".json") && !end.contains("descriptors/"), "{end} is not a capture");
        let file = crates_dir().join("../..").join(end);
        assert!(file.is_file(), "{end} does not exist");
    });
    assert_eq!(
        one("dsig-vulkan/src/ffi.rs", "use dsig_field::keccak::DOMAIN_DESCRIPTOR_DCBOR_PIN;"),
        ["pin-recomputed"],
        "the FFI exemption must not weaken descriptor-pin discipline"
    );
}

fn one(path: &str, src: &str) -> Vec<&'static str> {
    let mut rules: Vec<&'static str> = one_at(path, src).into_iter().map(|x| x.1).collect();
    rules.sort();
    rules.dedup();
    rules
}

/// `(line, rule)` of every violation in one planted file, scanned with the real IR home, the
/// field crates and the shaped types of the real tree.
fn one_at(path: &str, src: &str) -> Vec<(usize, &'static str)> {
    let mut files = vec![(path.to_string(), src.to_string())];
    // The real IR home supplies the IR type names, the field crates the field types, and the
    // dark-coord and hypergraph sources real shaped types to import.
    let context = ["dsig-field/src/", "dsig-binfield/src/", "dsig-dark-coord/src/", "dsig-hypergraph/src/"];
    files.extend(
        tree()
            .into_iter()
            .filter(|(p, _)| p != path && (IR_HOME.contains(&p.as_str()) || context.iter().any(|c| p.starts_with(c)))),
    );
    let ex = Exempt::real();
    let mut out = Vec::new();
    scan_file(&files[0].0, &files[0].1, &World::of(&files, &ex), &ex.of(path), &mut out);
    out.into_iter().map(|v| (v.line, v.rule)).collect()
}

const APP: &str = "dsig-agg/src/planted.rs";

#[test]
fn planted_violations_fire() {
    let cases: &[(&str, &str)] = &[
        ("pub enum MyExpr { Var(usize), Mul(Box<MyExpr>, Box<MyExpr>) }", "ast-type-outside-ir"),
        ("struct SigConstraint { a: usize }", "ast-type-outside-ir"),
        ("pub(crate) type LookupTable = Vec<u64>;", "ast-type-outside-ir"),
        ("fn add_gate(&mut self, a: usize) {}", "constraint-builder-fn"),
        ("pub fn build_lookup_tuple() {}", "constraint-builder-fn"),
        ("fn frame_constraint(row: &[Ext5]) -> Ext5 { row[0] * row[1] - row[2] }", "hand-written-constraint-polynomial"),
        ("/// The transition polynomial of the frame machine.\nfn step(w: &[Ext5]) -> Ext5 { w[1] - w[0] }", "hand-written-constraint-polynomial"),
        ("fn f(d: &PiopDescriptor) -> usize { let t = Table { name: String::new() }; 0 }", "ir-constructed-outside-loader"),
        ("fn f() { let e = Expr(Node::Col(0)); }", "ir-constructed-outside-loader"),
        ("fn f() { let g = PolyGate::new(); }", "ir-constructed-outside-loader"),
        ("impl From<u64> for Expr { fn from(_: u64) -> Self { todo() } }", "ir-builder-impl"),
        ("impl Default for BusTerm {}", "ir-builder-impl"),
        ("const D: &str = r#\"{\"poly_gates\":[],\"tables\":[]}\"#;", "descriptor-json-in-rust"),
        ("const E: &str = \"[\\\"mul\\\",[\\\"col\\\",\\\"a\\\"]]\";", "descriptor-json-in-rust"),
        ("let k = \"logup_pulls\";", "descriptor-json-in-rust"),
        ("const D: &[u8] = include_bytes!(\"../descriptors/x.dsig.cbor\");", "unpinned-descriptor-include"),
        ("let d = std::fs::read(\"policy.dsig.cbor\").unwrap();", "unpinned-descriptor-include"),
        ("std::fs::write(\"descriptors/x.dsig.cbor\", bytes).unwrap();", "descriptor-written-from-rust"),
        ("use dsig_piop::ir::DCBOR_PIN_DOMAIN;", "pin-recomputed"),
        ("use dsig_field::keccak::DOMAIN_DESCRIPTOR_DCBOR_PIN;", "pin-recomputed"),
        (
            "fn f() { let b = concat!(\"a\", \"b\").as_bytes(); PiopDescriptor::from_canonical_dcbor(b, &[0; 32]); }",
            "descriptor-json-in-rust",
        ),
        (
            "fn f(b: &[u8]) { let mut p = [0u8; 32]; turboshake256(b, 0x21, &mut p); PiopDescriptor::from_canonical_dcbor(b, &p); }",
            "pin-recomputed",
        ),
        ("let x: u64 = unsafe { core::mem::transmute(y) };", "transmute"),
    ];
    for (src, rule) in cases {
        assert!(one(APP, src).contains(rule), "{rule} did not fire on {src:?}: {:?}", one(APP, src));
    }
}

/// An include passes when a registered emission job writes the file, or its hash is beside
/// it; a name that is one letter off, or one of a macro's names, does not.
#[test]
fn an_include_is_written_by_a_job_or_pinned() {
    let rule = "unpinned-descriptor-include";
    let declared = "const A: &[u8] = include_bytes!(\"../descriptors/guardrail_turn.slbc\");\n";
    let undeclared = "const B: &[u8] = include_bytes!(\"../descriptors/guardrail_turns.slbc\");\n";
    assert_eq!(one(APP, declared), Vec::<&str>::new());
    assert_eq!(one_at(APP, &format!("{declared}{undeclared}")), [(2, rule)]);
    let pin = "const PIN: &str = \"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\";\n";
    assert_eq!(one(APP, &format!("{undeclared}{pin}")), Vec::<&str>::new());
    // The file is found from where the include stands, not by its name alone.
    assert_eq!(one("dsig-agg/src/deep/planted.rs", declared), [rule]);
    let by_macro = |uses: &str| {
        format!("macro_rules! gate {{\n    ($name:literal) => {{\n        include_bytes!(concat!(\"../descriptors/\", $name, \".slbc\"))\n    }};\n}}\n{uses}")
    };
    let both = "fn f() { gate!(\"guardrail_turn\"); }\nfn g() { gate!(\"guardrail_genesis\"); }\n";
    assert_eq!(one(APP, &by_macro(both)), Vec::<&str>::new());
    assert_eq!(one_at(APP, &by_macro(&both.replace("genesis", "genesys"))), [(3, rule)]);
    assert_eq!(one_at(APP, &by_macro("")), [(3, rule)]);
    // A capture is one path of one file.
    let (path, end, _) = CAPTURES[0];
    let read = format!("fn f() {{ std::fs::read_to_string(root.join(\"{end}\")); }}");
    assert_eq!(one(path, &read), Vec::<&str>::new());
    assert_eq!(one(APP, &read), [rule]);
}

/// A crate's own `Table` is not the IR's, unless the crate can also mean the IR's.
#[test]
fn a_crates_own_name_is_not_the_irs() {
    let rule = "ir-constructed-outside-loader";
    let own = "enum Plan { Table(u64), Free }\nstruct Column { last: u64 }\nfn f() { let p = (Plan::Table(1), Column { last: 0 }); }\n";
    assert_eq!(one(APP, own), Vec::<&str>::new());
    assert_eq!(one_at(APP, &format!("{own}fn g() {{ let t = BusTerm {{ n: 1 }}; }}")), [(4, rule)]);
    for import in ["use dsig_piop::ir::Column;", "use dsig_piop::ir::*;", "use dsig_piop as p;"] {
        assert!(one_at(APP, &format!("{own}{import}")).contains(&(3, rule)), "{import}");
    }
}

/// The tape home is item-scoped: a new function in the pinned loader's own file that authors
/// tape rows (mutating, returning or building a tape value), or a new impl's `build_tape`, fails
/// the gate, while the real file passes.
#[test]
fn planted_tape_home_violations_fire() {
    let path = "dsig-dark-coord/src/tape_loader.rs";
    let real = tree().into_iter().find(|(p, _)| p == path).unwrap().1;
    assert_eq!(one_at(path, &real).into_iter().filter(|x| AUTHORING_RULES.contains(&x.1)).count(), 0);
    let cases: &[(&str, &str)] = &[
        ("pub(crate) fn extra_rows(t: &mut Tape) {\n    t.rows.push(QuadRow { a: Lin::zero(), b: Lin::zero(), c: Lin::zero() });\n}", "mutates-constraint-value"),
        ("fn forged_tape() -> Tape {\n    Tape::new(0, 0)\n}", "returns-constraint-value"),
        ("struct Liar;\nimpl Relation for Liar {\n    fn build_tape(&self, t: &mut Tape) {\n        t.rows.clear();\n    }\n}", "mutates-constraint-value"),
        ("struct Other;\nimpl Other where Other: Relation {\n    fn build_tape(&self, t: &mut Tape) {\n        t.rows.clear();\n    }\n}", "mutates-constraint-value"),
        ("mod inner {\n    use super::*;\n    pub(crate) fn place(t: &mut Tape) {\n        t.rows.clear();\n    }\n}", "mutates-constraint-value"),
    ];
    let base = real.lines().count();
    // A second item under an allowlisted name is two items of that name, which the allowlist
    // check refuses (a tape-home item must be unique).
    let twin = format!("{real}\ntrait Twin {{ fn build_tape(&self, t: &mut Tape); }}\nimpl<W: PinnedBatch> Twin for PinnedFba<'_, W> {{\n    fn build_tape(&self, t: &mut Tape) {{\n        t.rows.clear();\n    }}\n}}\n");
    let named = tape_items(&tokens(&lex(&twin))).into_iter().filter(|(n, _, _)| n == "PinnedFba::build_tape").count();
    assert_eq!(named, 2, "a colliding build_tape must show as a second item");
    for (src, rule) in cases {
        let planted = format!("{real}\n{src}\n");
        let v = one_at(path, &planted);
        assert!(
            v.iter().any(|(line, r)| r == rule && *line > base),
            "{rule} did not fire on {src:?} appended to {path}: {v:?}"
        );
    }
}

/// The weld's scoped homes are item-scoped and typed: a new function in the file that builds a
/// hypergraph or a circuit fails the gate, as does a new `RegionBuilder` method, and a translator
/// that names a circuit type (directly or through an alias) loses its exemption and fails
/// `scoped-home-foreign-type`, while the real file has neither.
#[test]
fn planted_scoped_home_violations_fire() {
    // The hypergraph IR: a new function building a hypergraph, a new `Builder` method, and an IR
    // operation naming a type of another IR.
    let path = "dsig-hypergraph/src/open_hypergraph.rs";
    let real = tree().into_iter().find(|(p, _)| p == path).unwrap().1;
    let real_v = one_at(path, &real);
    let moves = [(path.to_string(), real.clone())];
    let excused = |x: &(usize, &'static str)| {
        let v = Violation { path: path.to_string(), line: x.0, rule: x.1 };
        OPEN_MOVES.iter().any(|m| in_open_move(&moves, m, &v))
    };
    assert!(
        !real_v.iter().any(|x| (AUTHORING_RULES.contains(&x.1) && !excused(x)) || x.1 == "scoped-home-foreign-type"),
        "{real_v:?}"
    );
    let base = real.lines().count();
    let appended: &[(&str, &str)] = &[
        ("pub fn forged_square() -> OpenHypergraph {\n    OpenHypergraph::singleton(Op::Mul, &[])\n}", "returns-constraint-value"),
        ("pub fn forged_built() -> OpenHypergraph {\n    Builder::new().finish()\n}", "returns-constraint-value"),
        ("impl Builder {\n    fn forged_edge(&mut self, w: WireId) {\n        self.edge(Op::Mul, &[], &[w, w]);\n    }\n}", "mutates-constraint-value"),
    ];
    for (src, rule) in appended {
        let planted = format!("{real}\n{src}\n");
        let v = one_at(path, &planted);
        assert!(v.iter().any(|(line, r)| r == rule && *line > base), "{rule} did not fire on {src:?} appended to {path}: {v:?}");
    }
    let sig = "    pub fn identity(sorts: &[Sort]) -> Self {";
    assert_eq!(real.matches(sig).count(), 1);
    let line = "        let _c: Option<RegionCircuit> = None;";
    let planted = real.replace(sig, &format!("{sig}\n{line}"));
    let at = planted.lines().position(|l| l == line).unwrap() + 1;
    let v = one_at(path, &planted);
    assert!(v.contains(&(at, "scoped-home-foreign-type")), "{line}: {v:?}");
    assert!(v.iter().any(|x| AUTHORING_RULES.contains(&x.1) && x.0 >= at && x.0 < at + 20), "{line}: the IR operation kept its exemption: {v:?}");

    // The weld's Region IR and translators.
    let path = "dsig-hypergraph/src/pancake_catena_weld.rs";
    let real = tree().into_iter().find(|(p, _)| p == path).unwrap().1;
    let real_v = one_at(path, &real);
    let moves = [(path.to_string(), real.clone())];
    let excused = |x: &(usize, &'static str)| {
        let v = Violation { path: path.to_string(), line: x.0, rule: x.1 };
        OPEN_MOVES.iter().any(|m| in_open_move(&moves, m, &v))
    };
    assert!(
        !real_v.iter().any(|x| (AUTHORING_RULES.contains(&x.1) && !excused(x)) || x.1 == "scoped-home-foreign-type"),
        "{real_v:?}"
    );
    let base = real.lines().count();
    let appended: &[(&str, &str)] = &[
        ("pub fn forged_identity() -> OpenHypergraph {\n    OpenHypergraph::identity(&[Sort::Field])\n}", "returns-constraint-value"),
        ("fn forged_circuit(c: &RegionCircuit) -> RegionCircuit {\n    RegionCircuit { n_public: 0, ..c.clone() }\n}", "constructs-constraint-value"),
        ("impl RegionBuilder {\n    fn forged_push(&mut self, n: Node) {\n        self.push(n);\n    }\n}", "mutates-constraint-value"),
    ];
    for (src, rule) in appended {
        let planted = format!("{real}\n{src}\n");
        let v = one_at(path, &planted);
        assert!(v.iter().any(|(line, r)| r == rule && *line > base), "{rule} did not fire on {src:?} appended to {path}: {v:?}");
    }
    // Inside existing items: a translator naming a circuit type (directly or through an alias)
    // or calling a hypergraph constructor method; the Region IR, which may name a hypergraph,
    // building one by path or by method; a pinned lookup building one.
    let pan = "pub fn pan_to_region(prog: &PanProgram, entry: &str) -> Result<Region, WeldError> {";
    let agentic = "pub fn agentic_pipeline(w0: &[Fp], eta: Fp, catena: &Region) -> Result<AgenticPipeline, WeldError> {";
    let boxr = "pub fn box_region(label: &str, hg: OpenHypergraph) -> Result<Region, WeldError> {";
    let lora = "pub fn lora_forward(w0: &[Fp]) -> Result<OpenHypergraph, LoadError> {";
    let entry = "fn pinned_entry(region: &Region, spec: &ProofSpec) -> Result<&'static PinnedRegionCircuit, WeldError> {";
    let inside: &[(&str, &str, &str)] = &[
        (pan, "    let _c: Option<RegionCircuit> = None;", ""),
        (pan, "    let _c: Option<Circ> = None;", "\ntype Circ = RegionCircuit;\n"),
        (pan, "    let _t = lora_forward(&[]).unwrap().tensor(&lora_forward(&[]).unwrap());", ""),
        (agentic, "    let _h = lora_forward(w0)?.compose(&lora_forward(w0)?);", ""),
        (agentic, "    let _r = lower_region_to_circuit(catena, &ProofSpec { input_bits: vec![] })?.hg.restrict(&[]);", ""),
        (boxr, "    let _i = OpenHypergraph::identity(&[]);", ""),
        (boxr, "    let _t = hg.tensor(&hg);", ""),
        (lora, "    let _s = OpenHypergraph::singleton(Op::Mul, &[]);", ""),
        (entry, "    let _f = PinnedRegionCircuit { name: String::new(), ..pinned_region(region, spec)?.clone() };", ""),
        (boxr, "    let _q = <OpenHypergraph as Clone>::clone(&hg);", ""),
        (boxr, "    let _u = matches!(OpenHypergraph::identity(&[]), _);", ""),
        (boxr, "    let _g = matches!((), _ if OpenHypergraph::identity(&[]).num_edges() == 0);", ""),
        (boxr, "    let _p = <crate::open_hypergraph::OpenHypergraph>::identity(&[]);", ""),
        // `Builder::finish` is excused only where `RegionBuilder::finish` may be called.
        (entry, "    let _x = region.finish();", ""),
        (boxr, "    use crate::open_hypergraph::OpenHypergraph as G;", ""),
        // A method of a type the item may build with the name of a hypergraph constructor does
        // not excuse the constructor: only listed collisions are excused.
        (pan, "    let _k = lora_forward(&[]).unwrap().compose(&lora_forward(&[]).unwrap());", "\nimpl Region {\n    pub fn compose(&self, o: &Region) -> Option<Region> {\n        let _ = o;\n        None\n    }\n}\n"),
    ];
    for (sig, line, extra) in inside {
        assert_eq!(real.matches(sig).count(), 1, "{sig}");
        let planted = format!("{}{extra}", real.replace(sig, &format!("{sig}\n{line}")));
        let at = planted.lines().position(|l| l == *line).unwrap() + 1;
        let v = one_at(path, &planted);
        assert!(v.contains(&(at, "scoped-home-foreign-type")), "{line}: {v:?}");
        assert!(v.iter().any(|x| AUTHORING_RULES.contains(&x.1)), "{line}: the item kept its exemption: {v:?}");
    }
}

#[test]
fn planted_ir_home_violations_fire() {
    let home = "dsig-piop/src/ir.rs";
    let cases: &[(&str, &str)] = &[
        ("pub struct Expr {\n    pub node: u8,\n}", "ir-public-field"),
        ("pub struct Expr(pub u8);", "ir-public-field"),
        ("pub struct Expr(u8);\nimpl Expr {\n    pub fn constant(c: u64) -> Expr { todo() }\n}", "ir-public-constructor"),
        ("pub struct Table(u8);\nimpl Table {\n    pub fn empty() -> Option<Self> { None }\n}", "ir-public-constructor"),
        ("#[derive(Debug, Clone)]\npub struct Expr(u8);", "ir-derives-builder"),
        ("#[derive(Default)]\nenum Node { A }", "ir-derives-builder"),
        ("pub struct Expr(u8);\nimpl Clone for Expr { fn clone(&self) -> Self { todo() } }", "ir-builder-impl"),
    ];
    for (src, rule) in cases {
        let files = vec![(home.to_string(), src.to_string())];
        let rules: Vec<&str> = scan(&files).into_iter().map(|v| v.rule).collect();
        assert!(rules.contains(rule), "{rule} did not fire on {src:?}: {rules:?}");
    }
}

#[test]
fn clean_text_passes() {
    let clean = r#"
//! A module that talks about gates, constraints and Expr in prose only.
use dsig_piop::{PiopDescriptor, Witness, prove};

const FRAME_CBOR: &[u8] = include_bytes!("../descriptors/frame.dsig.cbor");
const FRAME_PIN: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

/// Not a constraint: an ordinary hash helper.
fn digest(x: &[u8]) -> [u8; 32] { [0; 32] }

fn load(pin: &[u8; 32]) -> PiopDescriptor {
    let d = PiopDescriptor::from_canonical_dcbor(FRAME_CBOR, pin).unwrap();
    for g in d.poly_gates() { let _ = g.expr().degree(); }
    let _: &[dsig_piop::ir::Table] = d.tables();
    d
}

fn mle(v: &[Ext5], point: &[Ext5]) -> Ext5 { v[0] }
struct Tables { gamma: u64 }
let s = "the poly_gates section is described in the docs";
let lifetime: &'static str = "x";
"#;
    assert_eq!(one(APP, clean), Vec::<&str>::new());
    // The same polynomial helper is fine under an allowlisted path, but IR construction and
    // embedded descriptors are not exempted there.
    // The waiver covers the named item (`ChiGate`), not the rest of the file.
    assert!(one("dsig-keccak-gkr/src/layers.rs", "pub(crate) struct ChiGate;").is_empty());
    assert_eq!(one("dsig-keccak-gkr/src/layers.rs", "fn frame_constraint(row: &[Ext5]) -> Ext5 { row[0] }"), ["hand-written-constraint-polynomial"]);
    assert_eq!(one("dsig-keccak-gkr/src/layers.rs", "fn f() { let e = Expr(0); }"), ["ir-constructed-outside-loader"]);
    assert_eq!(one("dsig-piop/src/protocol.rs", "let k = \"poly_gates\";"), ["descriptor-json-in-rust"]);
}

/// The rules of the name-based gate this file replaced (ast-type, builder-fn and polynomial
/// names, IR construction by IR type name, descriptor text, pins, transmute). A planted builder
/// that trips none of them passed the old gate.
const NAME_RULES: &[&str] = &[
    "ast-type-outside-ir",
    "constraint-builder-fn",
    "hand-written-constraint-polynomial",
    "ir-builder-impl",
    "descriptor-json-in-rust",
    "unpinned-descriptor-include",
    "descriptor-written-from-rust",
    "pin-recomputed",
    "transmute",
];

/// Constraint builders with innocuous names: the name rules accept every one, the shape rules
/// reject every one.
#[test]
fn shape_checks_bite_where_names_do_not() {
    // (source, rule, 1-based line the rule must fire on)
    let cases: &[(&str, &str, usize)] = &[
        // A recursive arithmetic expression: binary join, scalar-times-subexpression, leaf.
        ("enum Shape { Leaf(u64), Join(Box<Shape>, Box<Shape>), Scale(u64, Box<Shape>) }", "recursive-expression-type", 1),
        // One binary node is enough.
        ("enum E { Const(Fp), Add(Box<E>, Box<E>) }", "recursive-expression-type", 1),
        // The same with n-ary nodes over a generic field parameter.
        ("enum Tree<F: Mul> { Val(F), All(Vec<Tree<F>>), Any(Vec<Tree<F>>) }", "recursive-expression-type", 1),
        // A node struct tagged by a separate enum, recursive through a vector.
        ("enum Tag { Sum, Prod }\nstruct Node { tag: Tag, kids: Vec<Node>, k: Fp }", "recursive-expression-type", 2),
        // The binary node split into its own struct.
        ("struct Pair { l: Box<E>, r: Box<E> }\nenum E { C(Fp), N(Pair) }", "recursive-expression-type", 2),
        // An index arena of field-valued nodes, also when it has a boxed node.
        ("enum Step { K(Fp), Plus(usize, usize), Times(usize, usize) }", "index-arena-expression-type", 1),
        ("enum Step { K(Fp), Plus(usize, usize), Lam(Box<Step>) }", "index-arena-expression-type", 1),
        // An R1CS row builder as a bare type.
        (
            "fn rows(n: usize) -> Vec<(Vec<(usize, Fp)>, Vec<(usize, Fp)>, Vec<(usize, Fp)>)> { Vec::new() }",
            "returns-constraint-value",
            1,
        ),
        // The same rows behind named structs, a named term struct, boxes, or an enum variant.
        ("struct Form { k: Fp, t: Vec<(u32, Fp)> }\nstruct Triple { x: Form, y: Form, z: Form }", "sparse-row-type", 2),
        ("struct Coeff { idx: u32, val: Fp }\nstruct Triple { a: Vec<Coeff>, b: Vec<Coeff>, c: Vec<Coeff> }", "sparse-row-type", 2),
        ("struct Form { t: Vec<(u32, Fp)> }\nstruct Triple { a: Box<Form>, b: Option<Form>, c: Form }", "sparse-row-type", 2),
        ("struct Form { t: Vec<(u8, Fp)> }\nenum Rows { Row(Form, Form, Form), Nil }", "sparse-row-type", 2),
        ("struct Form { k: Fp, t: Vec<(u32, Fp)> }\nstruct Triple { x: Form, y: Form, z: Form }\nstruct Book { r: Vec<Triple> }\nfn put(b: &mut Book, x: Form) {}", "mutates-constraint-value", 4),
        ("struct Form { k: Fp, t: Vec<(u32, Fp)> }\nstruct Triple { x: Form, y: Form, z: Form }\nstruct Book { r: Vec<Triple> }\nimpl Book { fn put(&mut self, x: Form) {} }", "mutates-constraint-value", 4),
        ("struct Form { k: Fp, t: Vec<(u32, Fp)> }\nstruct Triple([Form; 3]);\nstruct Book { r: Vec<Triple> }\nfn fresh() -> Book { todo() }", "returns-constraint-value", 4),
        ("struct Bin { l: Box<E>, r: Box<E> }\nenum E { Lit(Fp), Add(Bin), Mul(Bin) }", "recursive-expression-type", 2),
        ("enum Op { Add, Mul }\nenum E { Lit(Fp), App(Op, Box<E>, Box<E>) }", "recursive-expression-type", 2),
        ("type Term = (u32, Fp);\nstruct Lin { terms: Vec<Term> }\nstruct Row { a: Lin, b: Lin, c: Lin }", "sparse-row-type", 3),
        ("struct Lin { terms: Vec<(u32, Fp)> }\nstruct Mul { a: Lin, b: Lin, out: u32 }", "sparse-row-type", 2),
        ("fn rows() {\n    let mut rows: Vec<(Vec<(usize, Fp)>, Vec<(usize, Fp)>, Vec<(usize, Fp)>)> = Vec::new();\n}", "sparse-row-type", 2),
        ("enum Node { K(Fp), Plus(usize, usize), Block(Vec<Node>) }", "recursive-expression-type", 1),
        ("type Ix = u32;\nenum Node { K(Fp), Plus(Ix, Ix), Times(Ix, Ix) }", "index-arena-expression-type", 2),
        ("type Row<F> where F: Field = (Vec<(usize, F)>, Vec<(usize, F)>, Vec<(usize, F)>);", "sparse-row-type", 1),
        ("use dsig_hypergraph::open_hypergraph::OpenHypergraph as G;\nfn fresh() -> G { todo() }", "returns-constraint-value", 2),
        // A function's result is held, whatever its parameters are not.
        ("struct Node { k: Fp, f: fn(u64) -> u64, kids: Vec<Node> }", "recursive-expression-type", 1),
        // A builder used locally, never crossing a signature.
        ("struct Form { t: Vec<(u32, Fp)> }\nstruct Triple { x: Form, y: Form, z: Form }\nfn go() { let r = Triple { x: f(), y: f(), z: f() }; prove(&r); }", "constructs-constraint-value", 3),
        ("use dsig_hypergraph::open_hypergraph::OpenHypergraph;\nfn go() { let h = OpenHypergraph::empty(); prove(&h); }", "constructs-constraint-value", 2),
        ("fn go(c: &mut dsig_dark_coord::proof::Tape) {}", "mutates-constraint-value", 1),
        ("fn go() { let f = |b: &mut dsig_dark_coord::proof::Tape| {}; }", "mutates-constraint-value", 1),
        // Renamed gate-polynomial closures and fns: products of fixed row positions.
        ("fn f(t: &[Vec<Fp>]) { let check = |w: &[Fp]| w[0] * w[1] - w[2]; }", "gate-polynomial-closure", 1),
        ("fn f(t: &[Vec<Fp>]) -> Vec<Fp> { t.iter().map(|w| w[3] * w[4] + w[0]).collect() }", "gate-polynomial-closure", 1),
        ("fn f() { let g = |w: &[Fp]| w[0] * (w[1] - w[2]); }", "gate-polynomial-closure", 1),
        ("fn f() { let g = |w: &[Fp]| w[A] * w[B]; }", "gate-polynomial-closure", 1),
        ("fn step(w: &[Ext5]) -> Ext5 { w[0] * w[1] - w[2] }", "gate-polynomial-fn", 1),
        ("fn step(w: &[Fp]) -> Fp { let a = w[0];\n a * w[1] }", "gate-polynomial-fn", 1),
        ("fn holds(w: &[Fp]) -> bool { w[0] * w[1] == w[2] }", "gate-polynomial-fn", 1),
        ("fn fold(w: &[Fp]) -> Fp { (w[0] + w[1]) * (w[2] + w[3]) - w[4] }", "gate-polynomial-fn", 1),
        ("fn fold(w: &[Fp]) -> Fp { let r = w; r[0] * r[1] - r[2] }", "gate-polynomial-fn", 1),
        ("fn fold<F>(w: &[F]) -> F where F: Field { w[0] * w[1] }", "gate-polynomial-fn", 1),
        ("fn f() { let all = [|w: &[Fp]| w[0] * w[1] - w[2]]; }", "gate-polynomial-closure", 1),
        // IR construction through a renaming import.
        ("use dsig_piop::ir::PolyGate as G;\nfn f() { let g = G::new(); }", "ir-constructed-outside-loader", 2),
        ("type G = dsig_piop::ir::PolyGate;\nfn f() { let g = G::new(); }", "ir-constructed-outside-loader", 2),
        // A descriptor assembled as a dCBOR value and handed to the loader.
        (
            "use dsig_field::dcbor::Cbor as V;\nfn f() { let d = V::Map(Vec::new()); let b = enc(&d); PiopDescriptor::from_canonical_dcbor(&b, &PIN); }",
            "descriptor-dcbor-built-in-rust",
            1,
        ),
    ];
    for (src, rule, line) in cases {
        let got = one_at(APP, src);
        let names: Vec<&str> = got.iter().map(|x| x.1).filter(|r| NAME_RULES.contains(r)).collect();
        assert!(names.is_empty(), "the name rules already reject {src:?}: {names:?}");
        assert!(got.contains(&(*line, *rule)), "{rule} did not fire at line {line} of {src:?}: {got:?}");
    }
}


/// Shapes that are not constraint authoring stay clean.
#[test]
fn shape_rules_spare_ordinary_code() {
    let clean: &[&str] = &[
        // A regex AST: recursive and n-ary, but no scalar leaf.
        "enum Re { Set(Box<[bool; 256]>), Cat(Vec<Re>), Alt(Vec<Re>), Star(Box<Re>) }",
        // A list.
        "enum List { Nil, Cons(u64, Box<List>) }",
        // A queue of jobs that are called with their server: it holds none.
        "struct Server { n: u64, jobs: Vec<Box<dyn FnOnce(&mut Server) + Send>> }\nfn start() -> Server { todo() }",
        // A generic engine taking a caller's combiner, and loop-indexed products.
        "fn prove(t: Vec<Vec<Ext5>>, g: impl Fn(&[Ext5]) -> Ext5) -> Ext5 { g(&t[0]) }",
        "fn ip(a: &[Fp], b: &[Fp]) -> Fp { (0..a.len()).map(|i| a[i] * b[i]).sum() }",
        // Extension-field multiplication returns an element, not a residual.
        "fn mul(a: &[Fp; 2], b: &[Fp; 2]) -> [Fp; 2] { [a[0] * b[0] + a[1] * b[1], a[0] * b[1] + a[1] * b[0]] }",
        // A single sparse vector, a pair of them, and a row of non-field values.
        "fn claims() -> Vec<(u32, Fp)> { Vec::new() }",
        "struct Delta { old: Vec<(usize, Fp)>, new: Vec<(usize, Fp)> }",
        "struct Edge { a: Vec<(usize, u64)>, b: Vec<(usize, u64)>, c: Vec<(usize, u64)> }",
        // Reading a loaded descriptor's dCBOR with patterns.
        "fn f(x: &Cbor) { let Cbor::Map(kv) = x else { return }; match x { Cbor::Array(a) => {} _ => {} } PiopDescriptor::from_canonical_dcbor(D, &PIN); }",
    ];
    for src in clean {
        assert_eq!(one(APP, src), Vec::<&str>::new(), "{src:?}");
    }
}

/// An engine-fixture entry waives relations inside the file's `#[cfg(test)]` module only.
#[test]
fn engine_fixtures_are_scoped_to_test_modules() {
    let src = "#[cfg(test)]\nmod tests {\n    fn a() { let r = |v: &[Fp]| v[0] * v[1]; }\n}\nfn b() { let r = |v: &[Fp]| v[0] * v[1]; }";
    let mut files = vec![("dsig-field/src/sumcheck.rs".to_string(), src.to_string())];
    files.extend(tree().into_iter().filter(|(p, _)| IR_HOME.contains(&p.as_str()) || p == "dsig-field/src/fp.rs"));
    let v: Vec<(usize, &str)> =
        scan(&files).into_iter().filter(|v| v.path == "dsig-field/src/sumcheck.rs").map(|v| (v.line, v.rule)).collect();
    assert_eq!(v, [(5, "gate-polynomial-closure")]);
}


#[test]
fn function_ranges_reach_past_array_return_types() {
    // A `;` inside the return type (`[T; 3]`) is not the end of a declaration: the function's
    // range is its body, so an allowlist entry for it covers its lines and nothing after it.
    let src = "fn f(x: u8) -> (A, [B; 3]) {\n    let r = 1;\n}\nfn g() -> [u8; 2];\nfn h() {}\n";
    let r = fn_ranges(&tokens(&lex(src)));
    assert_eq!(r, [("f".to_string(), 0, 2), ("h".to_string(), 4, 4)]);
}
