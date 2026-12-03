//! `dsig-piop`: the Law #1 descriptor interpreter and its multilinear PIOP.
//!
//! **Law #1.** Constraint systems are authored in Lean and emitted as canonical dCBOR descriptors;
//! this crate contains no constraint-authoring code. It (a) loads a descriptor whose bytes match
//! a pinned digest ([`PiopDescriptor::from_canonical_dcbor`] is the only way to obtain any IR
//! value: every [`ir`] type has private fields and no public constructor), and (b) interprets it
//! to prove and verify. The test fixtures under `descriptors/` are canonical RFC 8949 §4.2
//! `.dsig.cbor` descriptors; swapping in Lean-emitted bytes changes only the file and its pin.
//! `tests/law1_ast_gate.rs` scans every crate's Rust source for constraint authoring outside the
//! loader.
//!
//! **Descriptor.** Tables of committed, public and preprocessed columns, and over them:
//! `poly_gates` (polynomials vanishing on every row), `logup_pulls` (tuples of one table looked
//! up in another with a multiplicity column), `linmem_buses` (signed multiset equalities),
//! `before_bounds` (strict descent `lower < upper` as a range lookup of `upper - lower - 1`),
//! and `keccak_gkr_calls` (bit-table boundaries handed to the Keccak GKR coprocessor; parsed and
//! validated here, proved elsewhere). An optional `second_phase` names a challenge and the
//! committed and public columns fixed only after it; only the hiding mode ([`zk`]) proves such a
//! descriptor, and the plain mode refuses it ([`WitnessError::SecondPhase`]).
//!
//! **Protocol.** Fiat–Shamir over [`dsig_field::Transcript`], challenges in `Ext5`.
//! 1. The statement (pin, public columns) is absorbed; each table's committed columns are bound
//!    through an [`Oracle`].
//! 2. Per table, the gates are batched by powers of `gamma` into one `eq(tau, x)`-weighted
//!    zerocheck sumcheck of degree `max gate degree + 1`.
//! 3. Every LogUp pull, LinMem bus and Before bound is a fractional-sum identity
//!    `sum_terms sum_rows num / (alpha - sum_k beta^k tuple_k) = 0`. Per table, all terms on it
//!    run one batched LogUp-GKR; the verifier checks each bus's roots inverse-free (`N = 0`,
//!    `D != 0`). There are no helper columns and no verifier inversions.
//! 4. Public and preprocessed columns are evaluated by the verifier; committed columns become
//!    [`EvalClaim`]s, returned by both [`prove`] and [`verify`] for the commitment scheme,
//!    together with one [`KeccakObligation`] per `keccak_gkr_calls` entry, which this PIOP
//!    does not check and the caller must discharge.

#![deny(warnings)]

// The shared integration-test fixtures (`tests/common`) name this crate `dsig_piop`; the unit
// tests of `zk` load them too.
#[cfg(test)]
extern crate self as dsig_piop;
#[cfg(test)]
#[path = "../tests/common/mod.rs"]
mod test_common;

pub mod ir;
mod logup;
mod oracle;
mod proof;
mod protocol;
mod prover;
mod sumcheck;
mod verifier;
mod witness;
pub mod zk;

pub use ir::{DescriptorError, PiopDescriptor};
pub use oracle::{Claims, Commitment, EvalClaim, IDEAL_ORACLE_DOMAIN, IdealOracle, KeccakObligation, Oracle, OracleError};
pub use proof::{MAX_COMMITMENT_BYTES, Proof};
pub use prover::{prove, prove_deferring};
pub use verifier::{VerifyError, verify, verify_deferring};
pub use witness::{Phase2Public, PublicInputs, Witness, WitnessError};
pub use dsig_whir::SecurityTier;
pub use zk::{
    KeccakPending, LinkedTailTarget, ZkCommitted, ZkPhase2, ZkPiopProof, ZkVerifyError, commit_zk, commit_zk_with_target, prove_zk,
    prove_zk_os, prove_zk_os_with_tier, prove_zk_with_tier, verify_zk_closed, verify_zk_closed_with_tier, verify_zk_open,
    verify_zk_open_with_tier, verify_zk2_closed, verify_zk2_closed_with_target, verify_zk2_open, verify_zk2_open_with_target,
};
