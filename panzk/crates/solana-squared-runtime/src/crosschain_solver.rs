// SPDX-License-Identifier: AGPL-3.0-or-later
//! Settlement of an order that the Solana vault filled. The gate's anchor
//! publisher, the solver and the owner of the note have separate keys.

pub mod admission;
pub mod sweep;

type Word = [u8; 32];
type Address = [u8; 20];

mod evm;
pub mod service;

#[cfg(feature = "slot-receipts")]
mod receipts;
