//! Bounded dark coordination & optimization protocols with succinct (`< 500 KiB`) collaborative
//! `dsig-whir` + Libra-masked quadratic sumcheck proofs.
//!
//! Independent custodian roles communicate over authenticated private ring links (`UnixRing`).
//! The batch-auction evaluation is secure with abort against one actively deviating custodian
//! (every multiplication verified before any opening, `active`); the collaborative prover
//! still trusts each custodian's products. The public proof rejects forged clearings.
#![forbid(unsafe_code)]
#![deny(warnings)]

mod active;
pub mod cce;
mod circuit;
pub mod optcert;
pub mod committee;
pub mod dark_dispatch;
pub mod dark_fba;
pub mod gr128_flow_fba;
mod poseidon2;
mod proof;
pub mod shielded_fba;
pub mod tape_loader;
mod witness;

pub use dsig_field::keccak::Digest;
pub use proof::Proof;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Shape,
    Admission,
    Share,
    Certificate,
    Entropy,
    Channel,
    Encoding,
    /// A custodian's messages are inconsistent with the protocol (a multiplication or an
    /// opened value failed verification).
    Deviation,
}
