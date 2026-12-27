// SPDX-License-Identifier: AGPL-3.0-or-later
//! Wallet policy for the VM's ML-DSA book.
pub use panzk_vm::mldsa_book::*;
use dsig_realcrypto::mldsa65;
use crate::solana_squared::{pq_wallet::WALLET_CTX, step::wide};

/// The arrays of the signature `sig` by `pk` of the 32 bytes `d` with 18 zeros after them, in the wallets' context: what Lean `sigProg` checks. `None` where FIPS 204 does not accept it, or takes more of a hash than the regions do.
pub fn lay(pk: &[u8], d: &[u64; 4], sig: &[u8], roots: &[u64; 256]) -> Option<Vec<u64>> {
    let m = mldsa65::format_message(&wide(d), WALLET_CTX)?;
    lay_formatted(pk, m, sig, roots)
}
