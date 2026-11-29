//! Private cross-characteristic bit-vector opening (`Fp61/Ext5 <-> GF(2^64)/BinExt`).
//!
//! Given a private bit-vector `b in {0, 1}^N` (`N = 2^L`) committed once in the hiding mode of `dsig-whir` over
//! `Fp61`, [`prove_ring_switch`] and [`verify_ring_switch`] jointly prove:
//! 1. `b~(r_p) = v_p` over `Ext5 = Fp61[X]/(X^5 - X - 5)`, and
//! 2. `sum_{i=0}^{N-1} b_i * eq_bin(r_bin, i) = v_bin` over `BinExt = GF(2^64)[Y]/(Y^5 + Y^2 + 1)`,
//!
//! with **zero seam hashing** and **`O(320 * sqrt(N))` (`< 3 ms`)** verifier complexity via a
//! two-stage tensor-split parity-quotient decomposition and `lambda_s` combiner. It is designed to
//! be honest-verifier zero knowledge (a `Libra` coupled sumcheck bridge, 1-bit hypercube column
//! blinding, and the hiding mode of `dsig-whir`), but that is by construction: no composed
//! zero-knowledge theorem exists. Lean has fixed-coin simulator bijections for the masked
//! sumcheck and the coupled bridge (`Dsig.Crypto.HalfDimRingSwitch`:
//! `libra_masked_sumcheck_simulator_bijection`, `coupled_libra_bridge_affine_bijection`), each
//! relative to a shared final value. WHIR's hiding is not stated in Lean, and the composition is
//! not mechanised.
//!
//! [`bitz_bridge`] is the BitZ (ePrint 2026/2141) alternative: the bits are committed once at one
//! bit per bit in `BinPcs`, the `Ext5` claim becomes `5 * 2^l2` masked integer column sums proven
//! in the exponent of a generator of `GF(2^320)^*` by a batched grand-product GKR
//! ([`bitz_gkr`]), and the residual `GF(2^320)` claim joins the table's single `BinPcs` opening
//! ([`prove_keccak_bitz`] shares it with a Keccak-GKR). Its integer round is masked and has a Lean
//! simulator bound; its GKR, leaf sumchecks and `BinPcs` openings are not, so it is not HVZK as a
//! whole (see the module's zero-knowledge section for the list). [`bitz_zk`] designs the
//! zero-knowledge version and tracks which components exist ([`bitz_gkr::prove_zk`] is one);
//! none of them is wired into [`bitz_bridge`]. Until a composed zero-knowledge bridge exists,
//! the route designed to be zero knowledge for an `Ext5` claim on bits is [`prove_ring_switch`]
//! (zero knowledge by construction, composition not mechanised).

#![deny(warnings)]

pub mod bitz_bridge;
pub mod bitz_gkr;
pub mod bitz_zk;
mod libra;
pub mod params;
pub mod prover;
pub mod seam;
pub mod tables;
pub mod verifier;

pub use params::{
    CoupledSumcheckProof, RingSwitchClaim, RingSwitchError, RingSwitchParams, RingSwitchProof,
    WitnessCommitment, WitnessState, commit_bits, commit_bits_os,
};
pub use prover::{prove_ring_switch, prove_ring_switch_os};
pub use seam::{
    BitzKeccakProof, DualSeamProof, bitz_keccak_params, prove_keccak_bitz, verify_keccak_bitz, SeamError, bits_from_words, prove_dual_committed_seam, verify_dual_committed_seam,
    verify_keccak_hvzk_via_ring_switch,
};
pub use verifier::{WhirClaims, verify_ring_switch, verify_ring_switch_piop};
