//! Bounded dark coordination & optimization protocols with succinct (`< 500 KiB`) collaborative
//! `dsig-whir` + Libra-masked quadratic sumcheck proofs.
//!
//! Independent custodian roles communicate over authenticated private ring links (`UnixRing`),
//! preserving 1-of-3 passive share confidentiality while emitting a succinct public Rung-5
//! integrity proof that rejects all forged clearings (`377 / 1,125` `residual_trust` alternatives).
#![forbid(unsafe_code)]
#![deny(warnings)]

mod circuit;
pub mod committee;
pub mod dark_dispatch;
pub mod dark_fba;
mod gadgets;
mod poseidon2;
mod proof;
pub mod tape_loader;

pub use dsig_field::keccak::Digest;
pub use proof::Proof;

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Shape,
    Admission,
    Share,
    Certificate,
    Entropy,
    Channel,
    Encoding,
}
