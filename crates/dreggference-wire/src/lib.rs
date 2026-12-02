// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure `#![no_std]` + `alloc` cryptographic primitives, deterministic wire codecs, and stateful
//! chunkable verifiers for `dreggference` — zero Solana dependencies.
//!
//! Byte-exact compatibility targets:
//! - `Fp61`, `Ring71` (144-slot CRT), `TurboSHAKE256` + `Transcript`, canonical Golomb-Rice
//!   `unpack_l2_witness` / `unpack_wide`, and `OuterLab` verifier matching `dsig-v2`.
//! - `ErasureReceipt` (`688 B`, `B61Ext5` + per-custodian transcript tags) and `WinningTileProof`
//!   / `Ptq1WeightOpening` (`block_admissible` full/off-diag/Kronecker rank checks) matching `hfhss`.

#![cfg_attr(not(feature = "std"), no_std)]

extern crate alloc;

pub mod codec;
pub mod erasure;
pub mod fp;
pub mod keccak;
pub mod outer_lab;
pub mod pouw;
pub mod protocol;
pub mod ring71;
