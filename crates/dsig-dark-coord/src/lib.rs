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
mod poseidon2;
mod proof;
pub mod tape_loader;
mod witness;

pub use dsig_field::keccak::Digest;
pub use proof::Proof;

/// Width of the `Poseidon2` permutation state shared by the native, MPC and R1CS paths.
pub const POSEIDON2_WIDTH: usize = poseidon2::WIDTH;

/// Apply the width-16 `Poseidon2` permutation (`x^3` S-box, `4 + 22 + 4` rounds) in place.
pub fn poseidon2_permute(state: &mut [dsig_field::Fp; POSEIDON2_WIDTH]) {
    poseidon2::permute_fp(state);
}

/// S-box outputs of one permutation: `4 x 16` initial, `22` internal, `4 x 16` terminal.
pub const POSEIDON2_SBOXES: usize = 2 * poseidon2::RF_HALF * poseidon2::WIDTH + poseidon2::RP;

/// [`poseidon2_permute`], appending the [`POSEIDON2_SBOXES`] S-box outputs to `sboxes` in
/// application order.
pub fn poseidon2_permute_traced(state: &mut [dsig_field::Fp; POSEIDON2_WIDTH], sboxes: &mut Vec<dsig_field::Fp>) {
    poseidon2::permute_fp_traced(state, sboxes);
}

/// The permutation's round constants in application order: `4 x 16` initial external, `22`
/// internal, `4 x 16` terminal external.
pub fn poseidon2_round_constants() -> Vec<dsig_field::Fp> {
    let rc = poseidon2::consts();
    let mut out = Vec::with_capacity(2 * poseidon2::RF_HALF * poseidon2::WIDTH + poseidon2::RP);
    out.extend(rc.ext_init.iter().flatten());
    out.extend(rc.internal.iter());
    out.extend(rc.ext_term.iter().flatten());
    out
}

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
