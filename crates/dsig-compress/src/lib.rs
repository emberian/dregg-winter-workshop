//! `dsig-compress`: an outer `Akita` / `LaBRADOR` wrap for proofs whose bulk is the opening of
//! one committed bit table. This crate is being landed in pieces; [`batch`] is the first.

#![deny(warnings)]

pub mod batch;

pub use batch::{BatchError, BatchProof, BinClaim, prove_batch, verify_batch};
