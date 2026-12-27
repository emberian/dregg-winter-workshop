// SPDX-License-Identifier: AGPL-3.0-or-later
//! The terms of an order that leaves the ledger for a payment on an EVM chain ([`super::reverse_order`]), and what the account that holds its lamports is called.
//!
//! The browser wallet (`dreggference/web/wallet-ext`) includes this file. It makes the terms itself, with a refund note of its own, so the account that a user's
//! lamports go to is one that the receivers' code pays back to that user.

use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle as _};

use super::Digest;
use super::shielded_note::{Hash, bytes};
use super::step::{Root, home_of, short};
use crate::bushel_host::digest50;

const MEMO_TAG: &[u8; 13] = b"DRGXC/MEMO/v1";

/// What an order's terms say of a note's sealed record: the encapsulation and the body that its owner finds it by.
pub fn memo_digest(ciphertext: &[u8], body: &[u8; 40]) -> Hash {
    HostKeccak256.keccak256_slices(&[MEMO_TAG, &(ciphertext.len() as u32).to_be_bytes(), ciphertext, body])
}

/// One program key for every order. What an order is, its first commitment says, and so its address.
pub fn reverse_order_digest() -> Digest {
    digest50(b"solana-squared.vk.reverse-order/v1", &[])
}

pub fn reverse_order_vk() -> Root {
    short(&reverse_order_digest())
}

/// What the user asks for, and what it gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Terms {
    /// The EVM chain, and the `OrderDelivery` contract on it.
    pub chain_id: u64,
    pub delivery: [u8; 20],
    pub recipient: [u8; 20],
    /// Zero for the chain's own coin.
    pub asset: [u8; 20],
    /// Base units of the asset. The receipt is of exactly these.
    pub amount: u128,
    /// The last time of the payment, in Unix seconds of that chain's blocks.
    pub expiry: u64,
    /// What is locked, and what of it the ledger has for the transaction that settles, either way.
    pub lamports: u64,
    pub fee: u64,
    /// The account of notes, the note there that has `lamports - fee` back, and the digest of the record by which its owner finds it (zero for none).
    pub notes: Root,
    pub refund: Hash,
    pub memo: Hash,
    pub nonce: [u8; 32],
}

/// Where an order is. Its lamports are in the account at `Funded` alone.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    Open = 0,
    Funded = 1,
    Closed = 2,
}

/// Past any time in seconds. One in milliseconds would lock the lamports for good.
const LATEST: u64 = 1 << 40;

fn word(b: &[u8]) -> [u8; 32] {
    let mut w = [0; 32];
    w[32 - b.len()..].copy_from_slice(b);
    w
}

impl Terms {
    pub const LEN: usize = 8 + 3 * 20 + 16 + 3 * 8 + 4 * 32;

    pub fn to_bytes(&self) -> [u8; Self::LEN] {
        [
            &self.chain_id.to_le_bytes()[..], &self.delivery, &self.recipient, &self.asset, &self.amount.to_le_bytes(), &self.expiry.to_le_bytes(),
            &self.lamports.to_le_bytes(), &self.fee.to_le_bytes(), &bytes(&self.notes), &self.refund, &self.memo, &self.nonce,
        ].concat().try_into().expect("fixed widths")
    }

    pub fn from_bytes(b: &[u8; Self::LEN]) -> Self {
        let mut r = &b[..];
        fn take<const N: usize>(r: &mut &[u8]) -> [u8; N] {
            let (x, rest) = r.split_first_chunk().expect("fixed widths");
            *r = rest;
            *x
        }
        Terms {
            chain_id: u64::from_le_bytes(take(&mut r)), delivery: take(&mut r), recipient: take(&mut r), asset: take(&mut r), amount: u128::from_le_bytes(take(&mut r)),
            expiry: u64::from_le_bytes(take(&mut r)), lamports: u64::from_le_bytes(take(&mut r)), fee: u64::from_le_bytes(take(&mut r)),
            notes: std::array::from_fn(|_| u64::from_le_bytes(take(&mut r))), refund: take(&mut r), memo: take(&mut r), nonce: take(&mut r),
        }
    }

    /// Whether an account may be made for them.
    pub fn fits(&self) -> Result<(), String> {
        let good = self.delivery != [0; 20] && self.recipient != [0; 20] && self.recipient != self.delivery && self.amount != 0 && self.expiry != 0 && self.expiry < LATEST
            && self.lamports > self.fee && i64::try_from(self.lamports).is_ok();
        if good { Ok(()) } else { Err("not the terms of a payment".into()) }
    }

    /// What the order has to leave to whoever is paid.
    pub fn pays(&self) -> Option<u64> {
        self.lamports.checked_sub(self.fee).filter(|n| *n != 0)
    }

    pub fn commitment(&self, at: Stage) -> Root {
        short(&digest50(b"solana-squared.reverse-order/state/v1", &[&self.to_bytes(), &[at as u8]]))
    }

    /// The account in the ledger.
    pub fn address(&self) -> Root {
        home_of(&reverse_order_vk(), None, &self.commitment(Stage::Open), 0)
    }

    /// What the payment on the other chain names it by. It has the ledger `inst` in it: the same terms in two ledgers are two payments.
    pub fn order(&self, inst: &Root) -> [u8; 32] {
        HostKeccak256.keccak256_slices(&[b"DRGXC/REVERSE/v1", &bytes(inst), &self.to_bytes()])
    }

    /// The slot of `OrderDelivery` where the receipt is: `keccak256(abi.encode(order, token, recipient, amount, deadline))`.
    pub fn slot(&self, inst: &Root) -> [u8; 32] {
        HostKeccak256.keccak256(self.words(inst).as_flattened())
    }

    fn words(&self, inst: &Root) -> [[u8; 32]; 5] {
        [self.order(inst), word(&self.asset), word(&self.recipient), word(&self.amount.to_be_bytes()), word(&self.expiry.to_be_bytes())]
    }

    /// The call that pays it, by which `claimant` has the lamports on Solana. For the chain's own coin the call carries the amount.
    pub fn deliver_call(&self, inst: &Root, claimant: &[u8; 32]) -> Vec<u8> {
        let selector = HostKeccak256.keccak256(b"deliver(bytes32,address,address,uint256,uint64,bytes32)");
        [&selector[..4], self.words(inst).as_flattened(), claimant].concat()
    }
}
