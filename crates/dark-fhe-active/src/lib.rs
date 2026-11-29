// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Active security for the threshold Matrix-LWE side of the 3-custodian mesh (`Q5`, `d_LWE = 2048`).
//!
//! Threat model: three custodians, at most one malicious, security with abort. The semi-honest protocol
//! (`dark_pouw::bonsai_ternary_pouw`) lets a custodian publish any key share, any body share and feed any
//! partial decryption into the joint rounding. Here:
//!
//! - [`wf`]: a published key share `P = A_key S + E mod Q5` comes with a proof that it is a Matrix-LWE
//!   sample with ternary secret and error, built on the lattice PCS of `dsig-lattice-pcs`.
//! - [`coheld`]: every secret a custodian uses is co-held, as an additive component, with each peer. The
//!   key-share components are tied to the proved key share. Body shares and partial decryptions are checked
//!   against fingerprints of the components, with a key the publisher does not know.
//! - [`gate`]: [`gate::Checked`] is the only form in which a published share reaches ciphertext assembly or
//!   mask release.
//! - [`decrypt`]: assembly, release and the client's opening, with flooding inside a checked bound.
//!
//! Open, and stated where it applies: the key-share proof is not hiding ([`wf`]); the checked partial
//! decryptions are opened to a client, while the layer pipeline needs them as inputs of its joint rounding.

pub mod coheld;
pub mod decrypt;
pub mod gate;
pub mod party;
pub mod wf;
pub mod wire;
pub mod zq;
