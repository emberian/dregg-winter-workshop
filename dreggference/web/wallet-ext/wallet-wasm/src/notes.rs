// SPDX-License-Identifier: AGPL-3.0-or-later
//! `DRGPOOL5` notes: payment addresses that nobody can link (`dsig_realcrypto::mlkem_diversified`), the payments to them, and the
//! nullifiers they are spent under. A payment is the engine's `NoteRecord`: a record counts only where its note has the commitment, so
//! a wrong key or changed bytes find nothing.

use dreggference_wire::pool5::{pool5_nullifier, pool5_pk_prf};
use dsig_field::keccak::digest50_framed as digest50;
use dsig_realcrypto::mlkem_diversified::{Address, Wallet};
use zeroize::{Zeroize, Zeroizing};
use std::{cell::RefCell, collections::{HashMap, HashSet}, rc::Rc};
use sha2::{Digest as _, Sha256};
use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree};

use crate::engine::held;
use crate::engine::shielded_note::{NoteRecord, Owned, sync};
use crate::json::{Bytes, Hex, Num};

pub struct NoteKeys {
    spend: Zeroizing<[u8; 32]>,
    view: Wallet,
    scan: RefCell<Discovery>,
    claims: RefCell<Discovery>,
}

// The spend key stays in NoteKeys. Only matching openings and the public records reviewed so far are retained.
#[derive(Default)]
struct Discovery {
    scope: [u8; 32],
    asset: Option<u64>,
    leaves: Vec<Hex<32>>,
    positions: HashMap<[u8; 32], usize>,
    spent: Vec<Hex<32>>,
    gone: HashSet<[u8; 32]>,
    hashes: [Sha256; 3],
    records: Vec<Record>,
    found: Vec<(DrgPool5Note, [u8; 32])>,
}

impl Discovery {
    // Hash each append-only stream independently. Identical prefixes give
    // the same cursor even when delivered across different batch boundaries.
    fn digest(&self) -> Hex<32> {
        let mut h = Sha256::new();
        h.update(b"solana2-wallet/history/v1");
        h.update(self.scope);
        h.update(self.asset.unwrap_or_default().to_le_bytes());
        for stream in &self.hashes {
            h.update(stream.clone().finalize());
        }
        Hex(h.finalize().into())
    }
}

impl Record {
    fn hash_into(&self, h: &mut Sha256) {
        h.update(self.commitment.0);
        h.update(self.leaf_index.0.to_le_bytes());
        h.update(self.body.0);
        h.update((self.ciphertext.0.len() as u64).to_le_bytes());
        h.update(&self.ciphertext.0);
        h.update([self.sealed.is_some() as u8]);
        if let Some(b) = &self.sealed {
            h.update((b.0.len() as u64).to_le_bytes());
            h.update(&b.0);
        }
    }
}

/// A tree depends on the ordered commitments alone. Compare the actual
/// leaves before sharing a root, including on equal-length replacements.
/// The two slots keep a pool payment from evicting the market it pays.
pub(crate) fn prefix_tree(leaves: &[Hex<32>], market: bool) -> Option<Rc<SparsePool5Tree>> {
    type Prefix = (Vec<Hex<32>>, Rc<SparsePool5Tree>);
    thread_local! {
        static PREFIX: RefCell<[Option<Prefix>; 2]> = const { RefCell::new([None, None]) };
    }
    PREFIX.with_borrow_mut(|slots| {
        let cache = &mut slots[market as usize];
        if !cache.as_ref().is_some_and(|(old, _)| leaves.starts_with(old)) {
            *cache = Some((Vec::new(), Rc::new(SparsePool5Tree::new(POOL5_QUAD_DEPTH)?)));
        }
        let (old, tree) = cache.as_mut()?;
        for leaf in &leaves[old.len()..] {
            Rc::make_mut(tree).insert(leaf.0)?;
            old.push(*leaf);
        }
        Some(Rc::clone(tree))
    })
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
    pub told struct Record {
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
    sync::base_address(b).ok_or_else(|| "Not a payment address.".into())
}

impl NoteKeys {
    pub fn new(spend: &[u8; 32], view: &[u8; 32]) -> Self {
        NoteKeys { scan: RefCell::default(), claims: RefCell::default(), spend: Zeroizing::new(*spend), view: Wallet::from_seed(view, &pool5_pk_prf(spend)) }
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

    /// A full snapshot may rebase the cache. A tail must name exactly the
    /// prefix we have, and repeat its entire overlap, before any mutation.
    pub(crate) fn discover(
        &self, scope: &[u8; 32], asset: Option<u64>, leaves: &[Hex<32>], spent: &[Hex<32>], records: &[Record],
        from: [usize; 3], prefix: Option<Hex<32>>,
    ) -> Option<(Hex<32>, Vec<crate::spend::Mine>)> {
        let mut scan = if asset.is_some() { self.scan.borrow_mut() } else { self.claims.borrow_mut() };
        let [l, s, r] = from;
        let matches = scan.scope == *scope && scan.asset == asset
            && scan.leaves.get(l..).is_some_and(|old| leaves.starts_with(old))
            && scan.spent.get(s..).is_some_and(|old| spent.starts_with(old))
            && scan.records.get(r..).is_some_and(|old| records.starts_with(old));
        match prefix {
            Some(p) if !matches || scan.digest() != p => return None,
            None if from != [0; 3] => return None,
            None if !matches => {
                *scan = Discovery::default();
                scan.scope = *scope;
                scan.asset = asset;
            }
            _ => {}
        }
        for leaf in &leaves[scan.leaves.len() - l..] {
            let at = scan.leaves.len();
            scan.positions.entry(leaf.0).or_insert(at);
            scan.leaves.push(*leaf);
            scan.hashes[0].update(leaf.0);
        }
        for nf in &spent[scan.spent.len() - s..] {
            scan.gone.insert(nf.0);
            scan.spent.push(*nf);
            scan.hashes[1].update(nf.0);
        }
        for record in &records[scan.records.len() - r..] {
            let opened = match asset {
                Some(asset) => self.own_all(record, asset),
                None => self.own(record).into_iter().collect(),
            };
            scan.found.extend(opened.into_iter().map(|o| (o.note, o.guard)));
            scan.records.push(record.clone());
            record.hash_into(&mut scan.hashes[2]);
        }
        // A record can arrive before its leaf. Use the first committed
        // position, never a position asserted by the record.
        let mine = scan.found.iter().filter_map(|&(note, guard)| {
            if note.amount == 0 { return None }
            let cm = note.commitment();
            let at = *scan.positions.get(&cm)?;
            let nullifier = self.nullifier(&cm, at as u64, scope);
            let owned = Owned { note, guard, key: *self.spend };
            Some(crate::spend::Mine { owned, at: at as u32, nullifier, spent: scan.gone.contains(&nullifier) })
        }).collect();
        Some((scan.digest(), mine))
    }

    fn read(r: &Record) -> Option<NoteRecord> {
        let kem = sync::kem(&r.ciphertext.0)?;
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
    use dsig_realcrypto::mlkem_diversified::ADDRESS_BYTES;
    if to.len() != ADDRESS_BYTES { return Err("Use the private reader to pay a split-key address.".into()); }
    crate::engine::shielded_note::pay_to(&address(to)?, p.asset.0, p.amount.0, random).map(|x| x.1.into()).map_err(|_| "Not a payment address.".into())
}

impl NoteKeys {
    /// For the local note reader only. Use the binary job port so no
    /// spending or viewing key, or string encoding of a seed, is handed on.
    pub(crate) fn mirror_job(&self, vault: &[u8;32], epoch: u64, pin: &[u8;32]) -> Zeroizing<Vec<u8>> {
        let seed = sync::epoch_seed(&self.spend, vault, epoch);
        Zeroizing::new([&vault[..], &epoch.to_le_bytes(), pin, &seed[..]].concat())
    }

    /// Pack unspent notes for a receipt-based (`SSQESCN1`) or direct (`SSQESCD1`) vault into a zeroized
    /// job for the lazy-loaded `escape.wasm` prover. Zero spend keys leave WASM.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn frozen_escape_job(
        &self,
        direct: bool,
        instance: &[u8; 32],
        vault: &[u8; 32],
        state_root: &[u8; 32],
        inbox: u64,
        to: &[u8; 32],
        exit_verifier: &[u8; 32],
        exit_tier: u8,
        notes_account: &[u8; 32],
        scope: &[u8; 32],
        leaves: &[Hex<32>],
        spent: &[Hex<32>],
        records: &[Record],
        pool_asset: Option<u64>,
        bridged: &[(u64, [u8; 32], u8, &[u8])],
        key_shown: &[u8],
        notes_opening: &[u8],
        told_json: &[u8],
        seed: &[u8; 32],
    ) -> Result<(Option<Zeroizing<Vec<u8>>>, Vec<crate::intent::FrozenNoteOut>), String> {
        let tree = prefix_tree(leaves, false).ok_or("could not build notes tree")?;
        let root = tree.root();
        // One wallet owns few of the records, so each of its notes is looked for in the lists as they are.
        let mut picked: Vec<(Owned, u32, [u8; 32], [u8; 32], u8, &[u8], _)> = Vec::new();
        for r in records {
            let owned_list = match pool_asset {
                Some(a) if a != 0 => self.own_all(r, a),
                _ => self.own(r).into_iter().collect(),
            };
            for o in owned_list {
                if o.note.amount == 0 || o.note.app_tag != [0; 32] {
                    continue;
                }
                let cm = o.note.commitment();
                let Some(at) = leaves.iter().position(|l| l.0 == cm) else { continue };
                let nf = self.nullifier(&cm, at as u64, scope);
                if spent.iter().any(|x| x.0 == nf) || picked.iter().any(|p| p.2 == nf) {
                    continue;
                }
                let mut mint = [0u8; 32];
                let mut decimals = 0u8;
                let mut bridge_opening: &[u8] = &[];
                if o.note.asset_id != [0u8; 32] {
                    let found = bridged.iter().find(|(a, _, _, _)| {
                        crate::engine::shielded_note::note_asset(*a) == o.note.asset_id
                    });
                    let Some((_, m, d, bo)) = found else {
                        return Err("A private note holds a bridged token whose mint opening was not provided.".into());
                    };
                    mint = *m;
                    decimals = *d;
                    bridge_opening = *bo;
                }
                let (path, _) = tree.opening(at as u32).ok_or("could not open note in tree")?;
                picked.push((o, at as u32, nf, mint, decimals, bridge_opening, path));
            }
        }
        if picked.is_empty() {
            return Ok((None, Vec::new()));
        }
        let push_frame = |buf: &mut Vec<u8>, slice: &[u8]| {
            buf.extend_from_slice(&(slice.len() as u32).to_le_bytes());
            buf.extend_from_slice(slice);
        };
        let mut buf = Zeroizing::new(Vec::with_capacity(256 + key_shown.len() + notes_opening.len() + told_json.len() + picked.len() * 1_800));
        buf.extend_from_slice(if direct { b"SSQESCD1" } else { b"SSQESCN1" });
        buf.extend_from_slice(instance);
        buf.extend_from_slice(vault);
        buf.extend_from_slice(state_root);
        buf.extend_from_slice(&inbox.to_le_bytes());
        buf.extend_from_slice(to);
        buf.extend_from_slice(exit_verifier);
        buf.push(exit_tier);
        buf.extend_from_slice(notes_account);
        buf.extend_from_slice(scope);
        buf.extend_from_slice(&root);
        buf.extend_from_slice(seed);
        push_frame(&mut buf, key_shown);
        push_frame(&mut buf, notes_opening);
        push_frame(&mut buf, told_json);
        buf.extend_from_slice(&(picked.len() as u32).to_le_bytes());

        let mut summary = Vec::with_capacity(picked.len());
        for (o, at, nf, mint, decimals, bo, path) in picked {
            buf.extend_from_slice(&self.spend[..]);
            buf.extend_from_slice(&o.guard);
            buf.extend_from_slice(&o.note.owner_root);
            buf.extend_from_slice(&o.note.asset_id);
            buf.extend_from_slice(&o.note.amount.to_le_bytes());
            buf.extend_from_slice(&o.note.salt);
            buf.extend_from_slice(&at.to_le_bytes());
            buf.extend_from_slice(&nf);
            buf.extend_from_slice(&mint);
            buf.push(decimals);
            push_frame(&mut buf, bo);
            buf.push(path.len() as u8);
            for s in &path {
                buf.push(s.position);
                for sib in &s.siblings {
                    buf.extend_from_slice(sib);
                }
            }
            summary.push(crate::intent::FrozenNoteOut {
                nullifier: Hex(nf),
                amount: Num(o.note.amount),
                mint: (mint != [0u8; 32]).then_some(Hex(mint)),
                decimals,
            });
        }
        Ok((Some(buf), summary))
    }
}
