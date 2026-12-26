//! A zero-knowledge WebAuthn assertion verifier on the semantic zkVM (`docs/SEMANTIC_ZKVM.md`).
//!
//! The relation is `PanZk.Passkey.Relation.verifies` (`lean/PanZk/Passkey/Relation.lean`): an
//! assertion for a public RP ID, challenge and origin, signed by the credential behind a public
//! key commitment, passes the checks of WebAuthn L3 §7.2.
//!
//! * **Zero-knowledge composed proof ([`zk_passkey::ZkPasskeySystem`]):** the binary half
//!   ([`binary_half::BinaryHalf`]: the lowered glue, SHA-256 compressions and the
//!   reachability-pruned `clientDataJSON` DFA for any valid origin and
//!   `1 <= prefix_len < cdj_len <= 512`) is proved on the `GF(2^64)` `ZkSlab` spine via
//!   `run_hidden` + `ZKU1` (single coset `BinPcs` opening, zero `b = 1` blinding
//!   rows) and linked to native `Circle-P256` ECDSA by a 3-repetition `GF(2^128)` Frigo–shelat MAC
//!   over only the 768 interface bits `(qx, qy, e)`, under fresh one-time-padded MAC masks. This is
//!   the crate's one proof engine; [`zk_passkey::STANDARD128_PROOF_BUDGET_BYTES`] is its
//!   proof-size budget.
#![deny(warnings)]
pub mod schedule;
pub mod json;
pub mod statement;
pub mod artifacts;
pub mod cdj_xorand;
pub mod glue_gen;
pub mod mac;
pub mod binary_half;
pub mod zk_passkey;
pub mod delegation;
pub mod prf_custody;
pub use zeroize::Zeroizing;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PasskeyError {
    Artifact(String),
    /// The assertion does not fit the statement's shape, or no honest run exists for it.
    Witness(String),
    /// Cryptographic entropy was unavailable or all-zero.
    Entropy(String),
    Prove(String),
    Rejected { coprocessor: &'static str, reason: String },
}
