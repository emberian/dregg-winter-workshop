//! Data-parallel open hypergraphs over `F_p`, composed `Optic + Shout` lookup proofs,
//! `Ternary Bonsai 2.5 27B` self-adjoint Hadamard-1024 provers, slotted e-graphs, semiring-graded
//! coeffects, and dynamic compilation through the native Lean compiler `dsigc`.
//!
//! * [`open_hypergraph`]: morphisms of a symmetric monoidal category as flat CSR arrays (no
//!   pointers), with tensor, cospan composition, topological layering for segmented evaluation,
//!   and partial evaluation with hash-consed common-subexpression elimination.
//! * [`dsigc`]: persistent `dsigc serve` bridge to the verified Lean compilers (`lowerChecked`,
//!   `toOptic`, `trainingStep`, `chainLink`, model/certificate compilers), and the pinned bundle
//!   of their responses that answers a pinned request without the compiler.
//! * [`kernel_receipt`]: receipts for pinned kernels (`Optic + Shout` compute on a region,
//!   chained SGD steps on committed weights), bound to a kernel digest and a caller context.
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
//! * [`clear_infer`]: proofs in the clear that a public model generated tokens: the forward pass
//!   and sampling rule of a token as a Lean-emitted integer program (`lean/Dsig/Infer`), one
//!   `Optic + Shout` proof for a step or for a block of tokens, and the same circuit evaluated as
//!   the bit-exact recomputation.
//! * [`ternary_bonsai`]: `Ternary Bonsai 2.5 27B` (`prism_hadamard_qwen35`, `K = 5120`,
//!   `N = 17408`, `block = 1024`) self-adjoint Hadamard-1024 + `g128` ternary `Optic` prover
//!   (`0` butterfly muls, `0` committed butterfly wires, degree-3 trit validity `w(w-1)(w+1)=0`).
//! * [`pancake_catena_weld`]: one open region hypergraph (`Gamma`/`Theta` regions, word nodes
//!   with Pancake semantics, `F_p` boxes) between Pancake source, Catena kernels (regions built by
//!   the `dsig-catena` crate from the upstream catena-lang compiler) and catgrad hypergraphs:
//!   lowered dynamically via `dsigc` to one `Optic + Shout` proof, and emitted back as `panLang`
//!   source.
//! * [`umem_ports`]: a region kernel bound to `Umem` pages by coeffect-typed ports (`!` ROM cells
//!   shared freely, RAM cells owned by one reader and one writer, one-shot RAM values graded
//!   `One`), proved as one `Optic + Shout` step from pre-page images to post-page images.
//! * [`veiled_region`]: the same region kernels and `Umem` steps over hidden port cells: lookups
//!   lowered to committed one-hot selectors, proved by the masked reverse-adjoint sumcheck, pages
//!   held as carried zero-knowledge WHIR commitments, no ported word shown to the verifier.
//! * [`slotted_egraph`]: Slotted E-Graphs + Cranelift-style Acyclic E-Graphs (`AeGraph`),
//!   multi-backend cost-model extraction, and RFC 8949 §4.2 `dCBOR` certificates (`EqSatCert`).
//!
//! Every polynomial commitment is `dsig-whir`; every challenge comes from `dsig_field::Transcript`.

#![deny(warnings)]
#![allow(clippy::chunks_exact_to_as_chunks)]

pub mod chained_training;
pub mod clear_infer;
pub mod coeffects;
pub mod dsigc;
pub mod kernel_receipt;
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
pub mod umem_ports;
pub mod veiled_region;
pub mod zero_copy_parser;

pub use coeffects::{
    Coeffect, CoeffectError, Usage, WidthGrade, check_hg_coeffects, check_hg_coeffects_default,
    check_region_coeffects, fanout,
};
pub use dsigc::{DsigcError, compile_cert};
pub use kernel_receipt::{
    ChainKernel, ChainedLearningReceipt, CoeffectCertificate, HypergraphComputeReceipt, KernelDigest,
    ReceiptError, RegionKernel, prove_chained_learning, prove_compute, verify_chained_learning,
    verify_compute,
};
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
