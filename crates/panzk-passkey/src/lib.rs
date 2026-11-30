//! A zero-knowledge WebAuthn assertion verifier on the semantic zkVM (`docs/SEMANTIC_ZKVM.md`).
//!
//! The relation is `PanZk.Passkey.Relation.verifies` (`lean/PanZk/Passkey/Relation.lean`): an
//! assertion for a public RP ID, challenge and origin, signed by the credential behind a public
//! key commitment, passes the checks of WebAuthn L3 §7.2. The construction follows the design of
//! the vertical slice (`crates/panzk-zkvm`): Pancake glue as a compiled gate table, and every
//! heavy step a coprocessor on the same committed bit table.

#![deny(warnings)]
pub mod ecdsa;
pub mod schedule;
pub mod sha;
pub mod json;
pub mod statement;
pub mod system;
pub mod artifacts;
