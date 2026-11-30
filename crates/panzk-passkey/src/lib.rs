//! A WebAuthn assertion verifier on the semantic zkVM (`docs/SEMANTIC_ZKVM.md`), meant to be
//! zero-knowledge and not yet: it is sound (see the chain in `lean/PanZk/Passkey/Chain.lean`), but
//! it runs the spine's plain commitment and the coprocessors' non-hiding provers, so a proof is not
//! simulated and reveals more than the statement. The hiding spine (§2.1) and zero-knowledge modes
//! for Twist, the SHA-256 and P-256 descriptors and the automaton are what it waits for.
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
pub mod cdj_xorand;
pub mod mac;
pub mod vole;
