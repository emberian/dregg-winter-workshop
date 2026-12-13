// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Active security for the threshold Matrix-LWE side of the 3-custodian mesh (`Q5`, `d_LWE = 2560`), as a
//! standalone protocol with a client and a miner.
//!
//! Threat model: three custodians, at most one malicious, security with abort. The core lives in
//! `dark_pouw::coheld5` (re-exported here), which the 3-custodian pipeline uses too:
//!
//! - [`coheld`]: pair-derived key shares (short by construction), co-held per-batch components, and fingerprint
//!   checks of body shares and partial decryptions under a key the publisher does not know.
//! - [`gate`]: [`gate::Checked`] is the only form in which a published share reaches ciphertext assembly or
//!   mask release.
//! - [`decrypt`]: assembly, settlement, release and the client's opening (a test harness: it opens the phase).

pub use dark_pouw::coheld5::{fp as coheld, gate, zq};

pub mod celeritas_argand;
pub mod decrypt;
pub mod party;
pub mod wire;
