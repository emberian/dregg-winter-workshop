// SPDX-License-Identifier: AGPL-3.0-or-later
//! Relayed network transport that separates who is talking from whom they talk to. All key
//! exchange is hybrid `ML-KEM-768 + Decaf448`.
//!
//! Two transports, for two needs:
//!
//! - [`blind_stream`]: a byte stream through two relays, for long sessions. The first relay sees the
//!   client's address, the second the server's, neither both. Someone watching the network on both
//!   sides of a relay can still match streams by timing.
//! - [`hornet`] packets sent through a [`conveyor`]: fixed-size cells over three relays, one per
//!   client and clock tick, shuffled in batches filled up with cover cells. This is the one to use
//!   against an observer of several links.
//!
//! Around them:
//!
//! - [`coded`]: spread one payload over `n` relay-disjoint circuits so that any `k` cells recover it.
//! - [`stamps`]: anonymous prepaid passes. A mint signs a batch of blinded commitments; a client
//!   later proves in zero knowledge that one of them is its own and reveals a nullifier.
//! - [`relay_pay`]: pay each relay per forwarded cell from its own hash chain, with no identifier
//!   shared between hops.
//! - [`descriptor`]: relay addresses and keys, signed with both Ed448 and ML-DSA-44.

#![forbid(unsafe_code)]

#[cfg(not(target_arch = "wasm32"))]
pub mod blind_stream;
pub mod coded;
pub mod conveyor;
pub mod descriptor;
pub mod hornet;
pub mod relay_pay;
pub mod stamps;
pub mod wallet;
