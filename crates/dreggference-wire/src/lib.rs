// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure `#![no_std]` + `alloc` cryptographic primitives, deterministic wire codecs, and stateful
//! chunkable verifiers for `dreggference` — zero Solana dependencies.
//!
//! Byte-exact compatibility targets:
//! - `Fp61`, `Ring71` (144-slot CRT), `TurboSHAKE256` + `Transcript`, canonical Golomb-Rice
//!   `unpack_l2_witness` / `unpack_wide`, and `OuterLab` verifier matching `dsig-v2`.
//! - `ErasureReceipt` (`1,072 B` custodian-attested = `688 B` `B61Ext5` core + `prev_commits`
//!   state chain + 3 custodian Ed25519 pubkeys + 3 strict Ed25519 signatures) and `WinningTileProof`
//!   / `Ptq1WeightOpening` (`block_admissible` full/off-diag/Kronecker rank checks) matching `hfhss`.

#![cfg_attr(not(feature = "std"), no_std)]
#![allow(clippy::manual_is_multiple_of, clippy::needless_range_loop)]

extern crate alloc;

pub mod codec;
pub mod ed25519_strict;
pub mod erasure;
pub mod fp;
pub mod keccak;
pub mod outer_lab;
pub mod pouw;
pub mod protocol;
pub mod ring71;
