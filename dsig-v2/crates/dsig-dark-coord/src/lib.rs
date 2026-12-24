//! Private coordination: three custodians clear an auction over replicated shares and prove the public
//! result (`dark_fba`, `committee`), and in this crate's tests also an equilibrium (`cce`, which no
//! program can link yet); any `t` of `N` clear a dispatch, each by itself (`dark_dispatch`);
//! a `(t, N)` committee releases a key or an escrow on a condition (`sec_gated_release`,
//! `gate_slot`); post-quantum adaptor signatures and payment hops (`pq_adaptor_sig`, `pq_ptlc`); a
//! sequential beacon (`pq_vdf`); uniform-price clearing of one book or several coupled ones over
//! `(t, N)` shares (`side_aware_clear`); and exact optimisation certificates (`optcert`).
//!
//! The three-custodian evaluation and the collaborative prover are secure with abort against one
//! deviating custodian: every multiplication is verified before a dependent opening (`active`,
//! `committee::Role::verified_dot_ext5_batch`). An abort names nobody. `UnixRing` frames messages
//! over stream sockets the caller has authenticated; it authenticates nobody itself.
#![forbid(unsafe_code)]
#![deny(warnings)]

mod active;
pub mod authmesh_gate;
#[cfg(all(test, unix))]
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
mod rijndael256;
pub mod rlwe_ipfe;
mod seal;
pub mod sec_gated_release;
pub mod side_aware_clear;
mod siv;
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
