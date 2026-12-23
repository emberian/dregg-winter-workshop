// SPDX-License-Identifier: AGPL-3.0-or-later
//! Receipts that a window of requests went through a network of routed mixture-of-experts blocks with
//! packed `MXFP4` weights, and the bridge screen they support.
//!
//! [`net::forward`] is the network: integers throughout, every rounding fixed. It takes its matrix
//! products from a [`net::Products`]. The prover's computes them from the weights. The verifier's reads
//! them from the receipt and keeps each as a claim, so routing, normalization, activation functions,
//! gating and residuals are recomputed by the verifier with the prover's own code, and what remains to
//! be proved is that the claimed products are the committed weights' ([`receipt`], over
//! `dsig_projection`). Lean: `Dreggference.Moe.Receipt`.
//!
//! * Only the experts some request was routed to are read, by the prover and by an auditor.
//! * A window of `K` requests makes one pass over each matrix it uses and, for a verifier without the
//!   weights, one opening of each group of matrices.
//! * The activations are in the receipt in the clear. Weights that must stay private cannot be proved
//!   this way: `d` independent rows of `X` and `Y = X W^T` determine `W`
//!   (`Dreggference.Moe.PublicRows.rows_determine_weights`). [`private`] is for those.
//!
//! The blocks have no attention. A request is one vector, or in a hybrid network, whose blocks have a recurrent
//! memory ([`memory`]), one token of the window's sequence.

#![deny(warnings)]

pub mod memory;
pub mod net;
pub mod private;
pub mod receipt;
pub mod screen;
