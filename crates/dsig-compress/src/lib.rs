//! `dsig-compress`: an outer `Akita` / `LaBRADOR` wrap for proofs whose bulk is the opening of
//! one committed bit table. This crate is being landed in pieces: [`batch`], then [`bridge`].

#![deny(warnings)]

pub mod batch;
pub mod bridge;

pub use batch::{BatchError, BatchProof, BinClaim, prove_batch, verify_batch};
pub use bridge::{BridgeClaim, BridgeError, BridgeProof, prove_bridge, verify_bridge};
