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
pub mod authmesh_gate;
#[cfg(all(test, unix))]
mod bundle_proof;
pub mod cce;
mod circuit;
pub mod optcert;
pub mod committee;
pub mod cuckoo_module_ble;
pub mod dark_dispatch;
pub mod dark_fba;
pub mod gate_slot;
pub mod gr128_flow_fba;
pub mod lwe_estimator;
pub mod pq_adaptor_sig;
pub mod pq_ptlc;
pub mod pq_vdf;
pub mod prefix_market;
mod proof;
pub mod proof_workpool;
pub mod rlwe_ipfe;
mod seal;
pub mod sec_gated_release;
pub mod tape_loader;
pub mod vole_psi;
mod witness;

pub use dsig_field::keccak::Digest;
pub use lwe_estimator::{
    assert_lwe_security_tier, core_svp_quantum_bits, estimate_lwe_usvp_bkz_blocksize,
};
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
