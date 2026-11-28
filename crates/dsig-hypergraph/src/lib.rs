//! Data-parallel open hypergraphs over `F_p` and the proof systems they compile to.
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
//!
//! Every polynomial commitment is `dsig-whir`; every challenge comes from
//! `dsig_field::Transcript`.

#![deny(warnings)]

pub mod open_hypergraph;
pub mod optic_adjoint;
pub mod scalar;
pub mod shout_lookup;
pub mod sumcheck;

pub use open_hypergraph::{Builder, HgError, Layers, Op, OpenHypergraph, QTerm, Sort, WireId};
pub use optic_adjoint::{AdjointError, AdjointProof, OpticHypergraph, prove_optic_adjoint, to_optic, verify_optic_adjoint};
pub use scalar::Scalar;
pub use shout_lookup::{ShoutError, ShoutParams, ShoutProof};
