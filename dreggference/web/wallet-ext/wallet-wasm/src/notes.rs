// SPDX-License-Identifier: AGPL-3.0-or-later
//! `DRGPOOL5` notes: payment addresses that nobody can link (`dsig_realcrypto::mlkem_diversified`), the payments to them, and the
//! nullifiers they are spent under.
//!
//! A payment is a record: a note's commitment, a ciphertext to an address of the payee, and [`BODY`] bytes of the note's asset,
//! amount and salt under a pad of the ciphertext's key. The note's owner is the address's owner root. A record counts only where
//! its note has the commitment, so a wrong key or changed bytes find nothing.

use dreggference_wire::pool5::{DrgPool5Note, pool5_nullifier, pool5_pk_prf};
use dsig_field::keccak::shake256_parts;
use dsig_realcrypto::mlkem_diversified::{ADDRESS_BYTES, Address, CT_BYTES, Wallet, encapsulate};
use zeroize::Zeroizing;

use crate::json::{Bytes, Hex, Num};

/// Asset, amount, salt.
pub const BODY: usize = 32 + 8 + 24;

pub struct NoteKeys {
    spend: Zeroizing<[u8; 32]>,
    view: Wallet,
}

record! {
    /// A payment as it is published.
    #[derive(Clone, Debug)]
    pub struct Record {
        pub commitment: Hex<32>,
        pub leaf_index: Num,
        pub ciphertext: Bytes,
        pub body: Hex<BODY>,
    }
}

record! {
    /// What is paid.
    #[derive(Clone, Debug)]
    pub struct Payment {
        pub asset: Hex<32>,
        pub amount: Num,
        pub salt: Hex<24>,
    }
}

record! {
    /// A note that is this wallet's, with all that opens it but the spend key.
    #[derive(Clone, Debug)]
    pub struct Found {
        pub commitment: Hex<32>,
        pub leaf_index: Num,
        pub owner_root: Hex<32>,
        pub guardian_root: Hex<32>,
        pub nullifier: Hex<32>,
        pub asset: Hex<32>,
        pub amount: Num,
        pub salt: Hex<24>,
    }
}

record! {
    #[derive(Debug)]
    pub struct Receiving {
        pub address: Bytes,
        pub owner_root: Hex<32>,
    }
}

fn masked(key: &[u8; 32], body: &[u8; BODY]) -> [u8; BODY] {
    let mut pad = [0; BODY];
    shake256_parts(&[b"solana2-wallet/note-body/v1", key], &mut pad);
    std::array::from_fn(|i| pad[i] ^ body[i])
}

impl NoteKeys {
    pub fn new(spend: &[u8; 32], view: &[u8; 32]) -> Self {
        NoteKeys { spend: Zeroizing::new(*spend), view: Wallet::from_seed(view, &pool5_pk_prf(spend)) }
    }

    pub fn address(&self, nonce: u64) -> Receiving {
        let a = self.view.address(&self.view.index(&nonce.to_le_bytes()));
        Receiving { owner_root: Hex(a.owner_root()), address: Bytes(a.0.to_vec()) }
    }

    fn open(&self, r: &Record, scope: &[u8; 32]) -> Option<Found> {
        let (index, key) = self.view.decapsulate(<&[u8; CT_BYTES]>::try_from(&r.ciphertext.0[..]).ok()?)?;
        let body = masked(&key, &r.body.0);
        let payment = Payment {
            asset: Hex(body[..32].try_into().expect("32 bytes")),
            amount: Num(u64::from_le_bytes(body[32..40].try_into().expect("8 bytes"))),
            salt: Hex(body[40..].try_into().expect("24 bytes")),
        };
        let owner_root = self.view.address(&index).owner_root();
        if DrgPool5Note::standard(payment.asset.0, payment.amount.0, owner_root, payment.salt.0).commitment() != r.commitment.0 {
            return None;
        }
        Some(Found {
            commitment: r.commitment,
            leaf_index: r.leaf_index,
            owner_root: Hex(owner_root),
            guardian_root: Hex(self.view.guardian_root(&index)),
            nullifier: Hex(pool5_nullifier(&self.spend, &r.commitment.0, r.leaf_index.0, scope)),
            asset: payment.asset,
            amount: payment.amount,
            salt: payment.salt,
        })
    }

    pub fn scan(&self, records: &[Record], scope: &[u8; 32]) -> Vec<Found> {
        records.iter().filter_map(|r| self.open(r, scope)).collect()
    }
}

/// A record that pays `p` to `address`. The leaf's index is the tree's to give.
pub fn pay(address: &[u8], p: &Payment, random: &[u8; 32]) -> Result<Record, String> {
    let address = Address(<[u8; ADDRESS_BYTES]>::try_from(address).map_err(|_| "Not a payment address.")?);
    let (key, ct) = encapsulate(&address, random).map_err(|_| "Not a payment address.")?;
    let body: [u8; BODY] = [&p.asset.0[..], &p.amount.0.to_le_bytes(), &p.salt.0].concat().try_into().expect("64 bytes");
    let note = DrgPool5Note::standard(p.asset.0, p.amount.0, address.owner_root(), p.salt.0);
    Ok(Record { commitment: Hex(note.commitment()), leaf_index: Num(0), ciphertext: Bytes(ct.to_vec()), body: Hex(masked(&key, &body)) })
}
