//! A zero-knowledge WebAuthn assertion verifier on the semantic zkVM (`docs/SEMANTIC_ZKVM.md`).
//!
//! The relation is `PanZk.Passkey.Relation.verifies` (`lean/PanZk/Passkey/Relation.lean`): an
//! assertion for a public RP ID, challenge and origin, signed by the credential behind a public
//! key commitment, passes the checks of WebAuthn L3 §7.2.
//!
//! * **Zero-knowledge composed proof ([`zk_passkey::ZkPasskeySystem`]):** combines the compact
//!   prefix-folded VOLE-in-the-head binary half ([`vole::VoleSystem`], proving the lowered glue,
//!   SHA-256 compressions, and reachability-pruned `clientDataJSON` DFA for any valid origin and
//!   `1 <= prefix_len < cdj_len <= 512`) with the hiding WHIR P-256 ECDSA + 3-repetition
//!   `GF(2^128)` Frigo–shelat MAC link (`p256_ecdsa_a_linked`), bridging only the 768 interface
//!   bits `(qx, qy, e)` under fresh one-time-padded MAC masks.
#![deny(warnings)]
pub mod schedule;
pub mod json;
pub mod statement;
pub mod artifacts;
pub mod cdj_xorand;
pub mod glue_gen;
pub mod mac;
pub mod vole;
pub mod zk_passkey;
pub mod delegation;
pub use zeroize::Zeroizing;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PasskeyError {
    Artifact(String),
    /// The assertion does not fit the statement's shape, or no honest run exists for it.
    Witness(String),
    Prove(String),
    Rejected { coprocessor: &'static str, reason: String },
}
