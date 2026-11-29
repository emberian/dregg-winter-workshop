//! Data-parallel open hypergraphs over `F_p`, real `Catena` `.hex` lowering with composed
//! `Optic + Shout` Euclidean division proofs, `Ternary Bonsai 2.5 27B` self-adjoint Hadamard-1024
//! provers, slotted e-graphs, and Pay-Per-Bit Transpose-Dual `Row-SIS` commitments.
//!
//! * [`open_hypergraph`]: morphisms of a symmetric monoidal category as flat CSR arrays (no
//!   pointers), with tensor, cospan composition, topological layering for segmented evaluation,
//!   and partial evaluation with hash-consed common-subexpression elimination.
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
//! * [`cospan_hexpr`] & [`catena_lowering`]: complete `hexpr/src/grammar.pest` + Catena `.hex`
//!   module parser (`#` comments, dotted/symbolic ops, `(theory ...)`, `(def ...)`, `[...]`
//!   spiders, `!closure`), reference `u64` oracle, and composed `Optic + Shout` proofs for real
//!   `qwen35_tile_hip.hex` and quantized group-projection / GDN delta kernels.
//! * [`ternary_bonsai`]: `Ternary Bonsai 2.5 27B` (`prism_hadamard_qwen35`, `K = 5120`,
//!   `N = 17408`, `block = 1024`) self-adjoint Hadamard-1024 + `g128` ternary `Optic` prover
//!   (`0` butterfly muls, `0` committed butterfly wires, degree-3 trit validity `w(w-1)(w+1)=0`).
//! * [`row_sis`]: inner-Ajtai Pay-Per-Bit Transpose-Dual `Row-SIS` commitment (`T = A * M^T mod p61`,
//!   `kappa = 768` binary / `768..=1152` general, balanced `rows = 2^{floor(log_n / 2)}`), skipping
//!   `0` entries (`0` ops) and using pure additions on `{0, 1}` entries.
//! * [`pancake_catena_weld`]: one open region hypergraph (`Gamma`/`Theta` regions, word nodes
//!   with Pancake semantics, `F_p` boxes) between Pancake source, Catena `.hex` and catgrad
//!   hypergraphs: lowered to one `Optic + Shout` proof, and emitted back as `panLang` source.
//! * [`slotted_egraph`]: Slotted E-Graphs + Cranelift-style Acyclic E-Graphs (`AeGraph`),
//!   multi-backend cost-model extraction, and RFC 8949 §4.2 `dCBOR` certificates (`EqSatCert`).
//!
//! Every polynomial commitment is `dsig-whir` or inner-Ajtai `row_sis`; every challenge comes from
//! `dsig_field::Transcript`.

#![deny(warnings)]
#![allow(clippy::chunks_exact_to_as_chunks)]

pub mod catena_lowering;
pub mod chained_training;
pub mod cospan_hexpr;
pub mod open_hypergraph;
pub mod optic_adjoint;
pub mod pancake_catena_weld;
pub mod proofcell_catena;
pub mod reverse_ad_grad;
pub mod row_sis;
pub mod scalar;
pub mod shout_lookup;
pub mod slotted_egraph;
pub mod ternary_bonsai;

pub use catena_lowering::{
    CatenaType, LoweredCatenaKernel, OpticShoutError, OpticShoutProof,
    QWEN35_QUANTIZED_GROUP_DELTA_HEX, QWEN35_TILE_HIP_HEX, eval_catena_u64, lower_catena_def,
    prove_optic_with_shout, verify_optic_with_shout,
};
pub use cospan_hexpr::{
    CatenaArrowDecl, CatenaDef, CatenaModule, CatenaTheory, FiniteFunction, Hexpr, HexprError,
    IndexedCoproduct, LVar, OpWithPayload, StrictOpenHypergraph, format_hexpr, interpret_hexpr,
    interpret_hexpr_with, parse_hexpr, parse_hexprs,
};
pub use open_hypergraph::loader::{LoadError, load_pinned_bundle, test_circuit, test_circuits};
pub use open_hypergraph::{Builder, HgError, Layers, Op, OpenHypergraph, QTerm, Sort, WireId};
pub use optic_adjoint::{
    AdjointError, AdjointProof, OpticHypergraph, prove_optic_adjoint, to_optic,
    verify_optic_adjoint,
};
pub use proofcell_catena::{
    CapKind, CatenaError, CatenaOp, Cell, ClosureRegion, Isomorphism, Permutation, Proof,
    ProofEvalError, ProofObj, RegionDepKind, Rewrite, check_capabilities,
    classify_region_dependencies, emit_proofcell_from_rewrites, eval_proofcell,
    find_closure_regions, parse_catena_flat_hexpr,
};
pub use row_sis::{
    BINARY_NORM_BOUND, BinaryRowSisProof, GENERAL_KAPPA, GENERAL_NORM_BOUND, KAPPA, MAX_ROWS,
    RowSisCommitStats, RowSisCommitment, RowSisError, RowSisFpState, RowSisKey, RowSisOpening,
    RowSisShape, binary_norm_bound, commit_binary, commit_fp, general_kappa, general_norm_bound,
    open_fp, prove_binary_opening, prove_fp_opening, required_kappa, verify_binary_opening,
    verify_fp_opening, verify_opening_core,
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
    TernaryGroupMatrix, apply_rotated_hadamard, construct_hadamard_hypergraph,
    fwht_blocks_in_place, prove_bonsai_public_optic, prove_bonsai_witness_trits,
    pull_rotated_hadamard_cotangent, verify_bonsai_public_optic, verify_bonsai_witness_trits,
};
