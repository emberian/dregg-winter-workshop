// SPDX-License-Identifier: AGPL-3.0-or-later
//! `DRGPOOL5` notes: payment addresses that nobody can link (`dsig_realcrypto::mlkem_diversified`), the payments to them, and the
//! nullifiers they are spent under. A payment is the engine's `NoteRecord`: a record counts only where its note has the commitment, so
//! a wrong key or changed bytes find nothing.

use dreggference_wire::pool5::{pool5_nullifier, pool5_pk_prf};
use dsig_field::keccak::digest50_framed as digest50;
use dsig_realcrypto::mlkem_diversified::{ADDRESS_BYTES, Address, CT_BYTES, Wallet};
use zeroize::{Zeroize, Zeroizing};
use std::cell::RefCell;
use dreggference_wire::pool5::DrgPool5Note;

use crate::engine::held;
use crate::engine::shielded_note::{NoteRecord, Owned, pay_to};
use crate::json::{Bytes, Hex, Num};

pub struct NoteKeys {
    spend: Zeroizing<[u8; 32]>,
    view: Wallet,
    scan: RefCell<Discovery>,
}

// The spend key stays in NoteKeys. Only matching openings and the public records reviewed so far are retained.
#[derive(Default)]
struct Discovery {
    asset: u64,
    records: Vec<Record>,
    found: Vec<(DrgPool5Note, [u8; 32])>,
}

impl Drop for Discovery {
    fn drop(&mut self) {
        for (note, guard) in &mut self.found {
            note.salt.zeroize();
            note.amount.zeroize();
            guard.zeroize();
        }
    }
}

record! {
    /// A payment as it is published.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Record {
        pub commitment: Hex<32>,
        pub leaf_index: Num,
        pub ciphertext: Bytes,
        pub body: Hex<40>,
        /// Of a swap's payout, what it was paid and what came back of the offer, sealed to its owner.
        pub sealed: Option<Bytes>,
    }
}

record! {
    /// What is paid: an asset by its id in the ledger, lamports being `0`.
    #[derive(Clone, Debug)]
    pub struct Payment {
        pub asset: Num,
        pub amount: Num,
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

impl From<NoteRecord> for Record {
    fn from(r: NoteRecord) -> Self {
        Record { commitment: Hex(r.cm), leaf_index: Num(0), ciphertext: Bytes(r.kem.to_vec()), body: Hex(r.body), sealed: None }
    }
}

pub fn address(b: &[u8]) -> Result<Address, String> {
    <[u8; ADDRESS_BYTES]>::try_from(b).map(Address).map_err(|_| "Not a payment address.".into())
}

impl NoteKeys {
    pub fn new(spend: &[u8; 32], view: &[u8; 32]) -> Self {
        NoteKeys { scan: RefCell::default(), spend: Zeroizing::new(*spend), view: Wallet::from_seed(view, &pool5_pk_prf(spend)) }
    }

    pub fn at(&self, nonce: u64) -> Address {
        self.view.address(&self.view.index(&nonce.to_le_bytes()))
    }

    /// Diversified payment address at `nonce` together with its `guardian_policy_root`.
    pub fn at_with_guard(&self, nonce: u64) -> (Address, [u8; 32]) {
        let d = self.view.index(&nonce.to_le_bytes());
        (self.view.address(&d), self.view.guardian_root(&d))
    }

    pub fn address(&self, nonce: u64) -> Receiving {
        let a = self.at(nonce);
        Receiving { owner_root: Hex(a.owner_root()), address: Bytes(a.0.to_vec()) }
    }

    /// 32 bytes only this wallet can make, for the use `of` in the spend `spend`.
    pub fn secret(&self, of: &[u8], spend: &[&[u8]]) -> [u8; 32] {
        let parts = [&[&self.spend[..], of], spend].concat();
        digest50(b"solana2-wallet/spend-secret/v1", &parts)[..32].try_into().expect("32 bytes")
    }

    /// The note of `r` with what spends it, when it is this wallet's.
    pub fn own(&self, r: &Record) -> Option<Owned> {
        Self::read(r)?.open(&self.view, &self.spend)
    }

    /// The notes of `r` that are this wallet's, in an account of lamports and `asset`: of a swap's payout also what came back of the offer.
    pub fn own_all(&self, r: &Record, asset: u64) -> Vec<Owned> {
        match &r.sealed {
            None => self.own(r).into_iter().collect(),
            Some(s) => {
                Self::read(r).map_or_else(Vec::new, |x| x.open_payout(&self.view, &self.spend, &s.0, [0, asset]))
            }
        }
    }

    pub fn discovered(&self, records: &[Record], asset: u64) -> Vec<Owned> {
        let mut scan = self.scan.borrow_mut();
        if scan.asset != asset || !records.starts_with(&scan.records) {
            *scan = Discovery { asset, records: Vec::new(), found: Vec::new() };
        }
        for record in &records[scan.records.len()..] {
            scan.found.extend(self.own_all(record, asset).into_iter().map(|o| (o.note, o.guard)));
            scan.records.push(record.clone());
        }
        scan.found.iter().map(|&(note, guard)| Owned { note, guard, key: *self.spend }).collect()
    }

    fn read(r: &Record) -> Option<NoteRecord> {
        let kem = <&[u8; CT_BYTES]>::try_from(&r.ciphertext.0[..]).ok()?;
        Some(NoteRecord { kem: Box::new(*kem), body: r.body.0, cm: r.commitment.0 })
    }

    /// The seed of a payment link that is sealed to an address of this wallet.
    pub fn opens(&self, envelope: &[u8]) -> Option<Zeroizing<[u8; 32]>> {
        crate::naming::mail::open(&self.view, envelope)
    }

    /// What this wallet has of the piece `of` of a collection, if it holds it.
    pub fn holds(&self, envelope: &held::Envelope, of: &held::Record) -> Option<held::Held> {
        envelope.open(&self.view, &pool5_pk_prf(&self.spend), of)
    }

    /// `job` with the key that moves the piece.
    pub fn moves(&self, job: held::MoveJob) -> held::MoveJob {
        held::MoveJob { sk: *self.spend, ..job }
    }

    pub fn nullifier(&self, commitment: &[u8; 32], at: u64, scope: &[u8; 32]) -> [u8; 32] {
        pool5_nullifier(&self.spend, commitment, at, scope)
    }

    pub fn scan(&self, records: &[Record], scope: &[u8; 32]) -> Vec<Found> {
        let found = |r: &Record| {
            let Owned { note, guard, .. } = self.own(r)?;
            Some(Found {
                commitment: r.commitment,
                leaf_index: r.leaf_index,
                owner_root: Hex(note.owner_root),
                guardian_root: Hex(guard),
                nullifier: Hex(self.nullifier(&r.commitment.0, r.leaf_index.0, scope)),
                asset: Hex(note.asset_id),
                amount: Num(note.amount),
                salt: Hex(note.salt),
            })
        };
        records.iter().filter_map(found).collect()
    }
}

/// A record that pays `p` to `to`. The leaf's index is the tree's to give.
pub fn pay(to: &[u8], p: &Payment, random: &[u8; 32]) -> Result<Record, String> {
    pay_to(&address(to)?, p.asset.0, p.amount.0, random).map(|x| x.1.into()).map_err(|_| "Not a payment address.".into())
}
