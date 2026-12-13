//! Zero-knowledge hiding mode for [`crate::XorAndCo`] via [`dsig_slab::hidden::Coprocessor`].
//!
//! [`crate::XorAndCo`] implements [`dsig_slab::hidden::Coprocessor`] directly with zero `b = 1`
//! blinding rows, zero blinding wires, and no separate hiding twin. Under
//! [`dsig_slab::zk::ZkSlabProver::run_hidden`] / [`dsig_slab::zk::ZkSlabVerifier::run_hidden`]
//! (paired with [`dsig_slab::zk::ZkPcsMode::Uniform`]):
//!
//! * Every sumcheck round message, the three outer finals `(a~(rho), b~(rho), c~(rho))`, and the
//!   segment claim `m~(rho')` are one-time padded by committed slots of the mask bank.
//! * The single product `a~(rho) * b~(rho)` in the outer final check is discharged by the
//!   deferred linear product check (`products = 1`, three bank slots).
//! * The outer and inner checks become sparse linear queries on the mask bank, folded together
//!   with the padded claim batch into a single coset `BinPcs` opening (`UniformPlan`, `J = 16`).

use dsig_binfield::BinExt;
use dsig_binfield::poly::eq_table;
use dsig_slab::hidden::{FieldPayload, HiddenProof};

/// Sealed pure-`BinExt` proof payload for [`crate::XorAndCo`] (`products = 1`).
pub type XorAndHiddenPayload = FieldPayload<1>;

/// Sealed hiding proof produced by `ZkSlabProver::run_hidden(&xorand_co, ..)`.
pub type XorAndHiddenProof = HiddenProof<XorAndHiddenPayload>;

const _: () = dsig_slab::zk::assert_hiding::<XorAndHiddenProof>();

/// Maximum retries on [`dsig_slab::zk::ZkSlabError::GeneralPosition`] when opening under
/// [`dsig_slab::zk::ZkPcsMode::Uniform`] (per-attempt failure probability `< 2^-252`).
pub const MAX_GP_RETRIES: usize = 16;

/// `m~(point)` of the segment bits `m` (tests and distinguishers).
pub fn segment_eval(m: &[bool], point: &[BinExt]) -> BinExt {
    m.iter().zip(eq_table(point)).fold(BinExt::ZERO, |a, (&b, e)| if b { a + e } else { a })
}
