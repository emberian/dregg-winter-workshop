//! Data-parallel open hypergraphs over `F_p`, post-`egglog` slotted e-graphs, Pay-Per-Bit
//! Transpose-Dual `Row-SIS` commitments, and the proof systems they compile to.
//!
//! * [`open_hypergraph`]: morphisms of a symmetric monoidal category as flat CSR arrays (no
//!   pointers), with tensor, cospan composition, topological layering for segmented evaluation,
//!   and partial evaluation with hash-consed common-subexpression elimination.
//! * [`optic_adjoint`]: the optic functor `f -> (fwd, rev)` with minimal forward residuals, and
//!   a sumcheck prover that runs the same reverse pass on the verifier's random functional: one
//!   commitment (the leaf wires), whatever the depth.
//! * [`shout_lookup`]: read-only memory checking with `d`-dimensional virtual one-hot addresses
//!   (Shout), committing `{0, 1}` indicator columns over `F_p` and running every sumcheck over
//!   `E`.
//! * [`row_sis`]: inner-Ajtai Pay-Per-Bit Transpose-Dual `Row-SIS` commitment (`T = A * M^T mod p61`,
//!   `KAPPA = 384`), skipping `0` entries (`0` ops) and using pure additions on `{0, 1}` entries
//!   paired with a degree-2 booleanity zerocheck, plus 4-digit signed base-`2^16` folding with
//!   zero `mod p61` wrap-around (`O(sqrt(N))` inner opening without outer `LaBRADOR`/`Akita`).
//! * [`slotted_egraph`]: PLDI-2025-style Slotted E-Graphs + Cranelift-style Acyclic E-Graphs
//!   (`AeGraph`), multi-backend `~>PIOP` cost-model extraction, and RFC 8949 §4.2 `dCBOR`
//!   translation-validation certificates (`EqSatCert`).
//!
//! Every polynomial commitment is `dsig-whir` or inner-Ajtai `row_sis`; every challenge comes from
//! `dsig_field::Transcript`.

#![deny(warnings)]
#![allow(clippy::chunks_exact_to_as_chunks)]

pub mod cospan_hexpr;
pub mod open_hypergraph;
pub mod optic_adjoint;
pub mod proofcell_catena;
pub mod row_sis;
pub mod scalar;
pub mod shout_lookup;
pub mod slotted_egraph;
pub mod sumcheck;

pub use cospan_hexpr::{
    FiniteFunction, HExpr, HExprError, IndexedCoproduct, OpWithPayload, StrictOpenHypergraph,
    format_hexpr, interpret_hexpr, parse_hexpr,
};
pub use open_hypergraph::{Builder, HgError, Layers, Op, OpenHypergraph, QTerm, Sort, WireId};
pub use optic_adjoint::{AdjointError, AdjointProof, OpticHypergraph, prove_optic_adjoint, to_optic, verify_optic_adjoint};
pub use proofcell_catena::{
    CapKind, CatenaError, CatenaOp, Cell, ClosureRegion, Isomorphism, Permutation, Proof,
    ProofEvalError, ProofObj, RegionDepKind, Rewrite, check_capabilities,
    classify_region_dependencies, emit_proofcell_from_rewrites, eval_proofcell,
    find_closure_regions,
};
pub use row_sis::{
    BINARY_NORM_BOUND, BinaryRowSisProof, GENERAL_NORM_BOUND, KAPPA, MAX_ROWS, RowSisCommitStats,
    RowSisCommitment, RowSisError, RowSisFpState, RowSisKey, RowSisOpening, commit_binary,
    commit_fp, open_fp, prove_binary_opening, verify_binary_opening, verify_opening_core,
};
pub use scalar::Scalar;
pub use shout_lookup::{ShoutError, ShoutParams, ShoutProof};
pub use slotted_egraph::{
    AeGraph, AppliedId, CertRule, CertStep, ClassId, CostModel, EqSatCert, ExtractedNode,
    LookupBackendChoice, SlotId, SlottedEGraph, SlottedEnode, decode_cert_dcbor, encode_cert_dcbor,
};
