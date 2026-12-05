//! Data-parallel open hypergraphs over `F_p`, composed `Optic + Shout` lookup proofs,
//! `Ternary Bonsai 2.5 27B` self-adjoint Hadamard-1024 provers, slotted e-graphs, semiring-graded
//! coeffects, and dynamic compilation through the native Lean compiler `dsigc`.
//!
//! * [`open_hypergraph`]: morphisms of a symmetric monoidal category as flat CSR arrays (no
//!   pointers), with tensor, cospan composition, topological layering for segmented evaluation,
//!   and partial evaluation with hash-consed common-subexpression elimination.
//! * [`dsigc`]: persistent `dsigc serve` bridge to the verified Lean compilers (`lowerChecked`,
//!   `toOptic`, `trainingStep`, `chainLink`, model/certificate compilers).
//! * [`coeffects`]: semiring-graded affine usage + tropical noise/width coeffect checker
//!   (`Usage × WidthGrade`, mirroring `lean/Dsig/Compiler/Coeffects.lean`).
//! * [`optic_adjoint`]: the optic functor `f -> (fwd, rev)` with minimal forward residuals, and
//!   a sumcheck prover that runs the same reverse pass on the verifier's random functional: one
//!   commitment (the leaf wires), whatever the depth.
//! * [`chained_training`]: `K` SGD steps as a chain of hiding commitments `C(W_0) -> ... -> C(W_K)`,
//!   each step a Libra-masked reverse-adjoint proof that reads `W_t` and `W_{t+1}` from them.
//! * [`reverse_ad_grad`]: the SGD step `(y, L, dL/dW, dL/dx, W - eta dL/dW)` of a hypergraph, built
//!   from the optic's reverse leg and proved as one reverse-adjoint sumcheck (inputs committed only).
//! * [`shout_lookup`]: read-only memory checking with `d`-dimensional virtual one-hot addresses
//!   (Shout), committing `{0, 1}` indicator columns over `F_p` and running every sumcheck over
//!   `E`.
//! * [`optic_shout`]: `Optic + Shout` proofs of hypergraphs with lookup hyperedges (the region
//!   circuits' range checks).
//! * [`ternary_bonsai`]: `Ternary Bonsai 2.5 27B` (`prism_hadamard_qwen35`, `K = 5120`,
//!   `N = 17408`, `block = 1024`) self-adjoint Hadamard-1024 + `g128` ternary `Optic` prover
//!   (`0` butterfly muls, `0` committed butterfly wires, degree-3 trit validity `w(w-1)(w+1)=0`).
//! * [`pancake_catena_weld`]: one open region hypergraph (`Gamma`/`Theta` regions, word nodes
//!   with Pancake semantics, `F_p` boxes) between Pancake source, Catena kernels (regions built by
//!   the `dsig-catena` crate from the upstream catena-lang compiler) and catgrad hypergraphs:
//!   lowered dynamically via `dsigc` to one `Optic + Shout` proof, and emitted back as `panLang`
//!   source.
//! * [`slotted_egraph`]: Slotted E-Graphs + Cranelift-style Acyclic E-Graphs (`AeGraph`),
//!   multi-backend cost-model extraction, and RFC 8949 §4.2 `dCBOR` certificates (`EqSatCert`).
//!
//! Every polynomial commitment is `dsig-whir`; every challenge comes from `dsig_field::Transcript`.

#![deny(warnings)]
#![allow(clippy::chunks_exact_to_as_chunks)]

pub mod chained_training;
pub mod coeffects;
pub mod condenser_slash;
pub mod dsigc;
pub mod open_hypergraph;
pub mod optic_adjoint;
pub mod optic_shout;
pub mod pancake_catena_weld;
pub mod reverse_ad_grad;
pub mod scalar;
pub mod seeded_garble_lut;
pub mod shout_lookup;
pub mod slotted_egraph;
pub mod ternary_bonsai;
pub mod zero_copy_parser;

pub use coeffects::{
    Coeffect, CoeffectError, Usage, WidthGrade, check_hg_coeffects, check_hg_coeffects_default,
    check_region_coeffects, fanout,
};
pub use condenser_slash::{
    CondenserError, CondenserFunction, CondenserProver, CondenserSpec, CondenserStep,
    CondenserStepProof, CondenserStepReceipt, CondenserStepStatement, Conviction,
    prove_condenser_step, verify_condenser_step,
};
pub use dsigc::{DsigcError, compile_cert};
pub use optic_shout::{
    OneHotLookup, OpticShoutError, OpticShoutProof, prove_optic_with_shout,
    verify_optic_with_shout,
};
pub use open_hypergraph::loader::{
    LoadError, PinnedStep, bench_circuit, link_of, load_pinned_bundle, load_pinned_optics,
    model_circuit, optic_of, step_of, test_circuit, test_circuits, test_optic, test_optics,
    to_optic,
};
pub use open_hypergraph::{HgError, Layers, Op, OpenHypergraph, QTerm, Sort, WireId};
pub use optic_adjoint::{
    AdjointError, AdjointProof, OpticHypergraph, prove_optic_adjoint, verify_optic_adjoint,
};
pub use scalar::Scalar;
pub use shout_lookup::{ShoutError, ShoutParams, ShoutProof};
pub use slotted_egraph::{
    AeGraph, AppliedId, CertRule, CertStep, ClassId, CostModel, EqSatCert, ExtractedNode,
    SlotId, SlottedEGraph, SlottedEnode, TableBackendChoice, decode_cert_dcbor, encode_cert_dcbor,
};
pub use ternary_bonsai::{
    BONSAI_FULL_ATTN_LAYERS, BONSAI_GROUP_SIZE, BONSAI_HADAMARD_BLOCK, BONSAI_HADAMARD_STAGES,
    BONSAI_HIDDEN_SIZE, BONSAI_INTERMEDIATE_SIZE, BONSAI_LINEAR_ATTN_LAYERS, BONSAI_NUM_LAYERS,
    BonsaiPublicOpticProof, BonsaiVerifyError, BonsaiWitnessTritProof, HadamardBonsaiStats,
    TernaryGroupMatrix, apply_rotated_hadamard, fwht_blocks_in_place, prove_bonsai_public_optic,
    prove_bonsai_witness_trits, pull_rotated_hadamard_cotangent, verify_bonsai_public_optic,
    verify_bonsai_witness_trits,
};
