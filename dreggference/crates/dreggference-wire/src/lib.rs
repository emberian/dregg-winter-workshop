// SPDX-License-Identifier: AGPL-3.0-or-later
//! Zero-alloc `#![no_std]` wire layouts and codecs for `dreggference`, importing cryptographic
//! primitives directly from `dsig-field` and `hfhss-wire`.

#![cfg_attr(not(feature = "std"), no_std)]
#![allow(clippy::manual_is_multiple_of, clippy::needless_range_loop)]

#[cfg(feature = "alloc")]
extern crate alloc;

pub use dsig_field::fp::{Fp, P};
pub use dsig_field::keccak::turboshake256;
pub use hfhss_wire::col_dispute;
pub use hfhss_wire::fp61::{Prime, P61, PRIMES18};
pub use hfhss_wire::keccak::{self, ds, merkle_verify, node_hash, Digest, TurboShake256};

#[cfg(feature = "alloc")]
pub use hfhss_wire::erasure;
#[cfg(feature = "alloc")]
pub use hfhss_wire::pouw;

pub mod anon_pool;
mod blake3_const;
#[cfg(feature = "evm-proof")]
pub mod cohort;
pub mod coreceipt_flash;
pub mod fiat_escrow;
pub mod ed25519_strict;
pub mod ed448_slash;
pub mod hop_slash;
pub mod interchain;
pub mod solana_fill;
pub use dregg_mldsa44 as mldsa44;
pub mod operator_endpoint;
pub mod pay_channel;
pub mod pool5;
pub mod pool5_association;
#[cfg(feature = "std")]
pub mod pool5_banked;
#[cfg(feature = "alloc")]
pub mod pool5_discovery;
pub mod pool5_joinsplit;
pub mod pool5_memo;
#[cfg(feature = "evm-proof")]
pub mod evm_joinsplit;
pub mod pool5_joinsplit_evm;
pub mod pool5_ledger;
pub mod pool5_payword;
pub mod pool5_short;
pub mod pool_spend;
pub mod pq_receipt;
pub mod protocol;
pub mod receipt;
pub mod scan_slash;
#[cfg(feature = "alloc")]
pub mod service_offer;
pub mod spine_outbox;
pub mod spine_vault;
pub mod statement;
pub mod tab_escrow;
pub mod zku1_sub;

/// The shared `PayWord` tick / voucher core (`DTIK0001` / `DVCH0001`, single-block `Keccak-256`).
pub use dregg_tab as tab_voucher;

pub use dregg_id;
