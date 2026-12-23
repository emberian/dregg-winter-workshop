// SPDX-License-Identifier: AGPL-3.0-or-later
//! A shielded account's notes as their owner holds them: the account's key, offers, payments to an address, and what a spend is of.
//! [`super::shielded_amm`] is the account that takes them, and `shielded_spend` proves the spends.
//!
//! The browser wallet (`dreggference/web/wallet-ext`) includes this file, so the notes, the tags and the bindings it shows its user are
//! those a receiver checks. It needs hashes alone, no prover.

use dreggference_wire::pool_spend::{QuadStep, quad_path_root};
use dreggference_wire::pool5::{DrgPool5Note, POOL5_NOTE_PREIMAGE_LEN, POOL5_QUAD_DEPTH, SparsePool5Tree, pool5_nullifier, pool5_owner_root, pool5_pk_prf};
use dsig_binfield::BinZkProfile;
use dsig_field::keccak::{shake256_parts, turboshake256};
use dsig_realcrypto::mlkem_diversified::{Address, CT_BYTES, Wallet, encapsulate};
use zeroize::Zeroizing;

use super::step::Root;
use super::{Asset, Digest, Key, NATIVE};
use crate::bushel_host::digest50;

pub type Hash = [u8; 32];

/// `"DRGSWAP/1"` (Lean `termsTagBytes`).
pub(super) const TERMS_TAG: &[u8] = b"DRGSWAP/1";

pub fn words(b: &Hash) -> Root {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

pub fn bytes(w: &Root) -> Hash {
    std::array::from_fn(|i| w[i / 8].to_le_bytes()[i % 8])
}

fn hash32(tag: &[u8], parts: &[&[u8]]) -> Hash {
    digest50(tag, parts)[..32].try_into().expect("32 bytes")
}

/// The id of an asset inside a note.
pub fn note_asset(a: Asset) -> Hash {
    bytes(&[a, 0, 0, 0])
}

// --- The account ---

/// What a shielded account is under.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShieldedKey {
    /// The one asset beside lamports.
    pub asset: Asset,
    /// The account of the public pool it trades with.
    pub pool: Key,
    /// What rounding may leave of lamports and of the asset in one swap. It stays in the account's port and is nobody's.
    pub slack: [u64; 2],
    /// The least lamports and the least tokens a swap moves: the price of a few units is all rounding (Lean
    /// `tooth_price_of_a_dust_order`).
    pub floor: u64,
    /// Slots of a nullifier epoch (`super::routed_nullifiers`).
    pub epoch_slots: u64,
}

/// The nullifiers' ladder of every shielded account (`shielded_amm::LADDER`): runs of up to `2^8` epochs, blocks of up to `2^16`
/// values.
pub const LADDER_LEVELS: u32 = 8;
pub const LADDER_DEPTH: usize = 16;

/// The digests of the circuits of a spend and of a clearing, for who holds neither circuit. The tests of `prover-wasm` hold them against
/// the circuits.
pub const CIRCUITS: [Digest; 2] = [
    [
        0xc5, 0xd6, 0xb2, 0x9c, 0x19, 0xf2, 0x9f, 0xe8, 0xc1, 0x9e, 0xd2, 0x98, 0x39, 0xe9, 0x9b, 0xb6, 0xf5,
        0xf8, 0x45, 0xd6, 0x6c, 0x53, 0x21, 0x2f, 0xb6, 0x23, 0x89, 0x75, 0x02, 0x82, 0xba, 0x48, 0x69, 0x57,
        0x7e, 0x13, 0xda, 0xf6, 0x29, 0x78, 0xff, 0x8c, 0x03, 0x51, 0x81, 0x9c, 0xf0, 0x28, 0xcb, 0x43,
    ],
    [
        0xd4, 0xf7, 0x9f, 0xba, 0x87, 0x81, 0x7a, 0x1f, 0x8c, 0xc7, 0x3f, 0x75, 0xbb, 0x93, 0x59, 0x9c, 0xc5,
        0xd1, 0x60, 0xd4, 0x01, 0x79, 0x04, 0xfb, 0x3d, 0x48, 0xcc, 0x72, 0x35, 0x49, 0x80, 0xfe, 0x84, 0xba,
        0xa8, 0x51, 0x06, 0xc5, 0xb5, 0x7a, 0x65, 0x05, 0xc9, 0xee, 0xcc, 0xa8, 0x4b, 0xaa, 0xc2, 0x7b,
    ],
];

impl ShieldedKey {
    /// The key's digest, for the digests of the spend circuit and the clearing circuit.
    pub fn digest_of(&self, circuits: [&Digest; 2]) -> Digest {
        let w: Vec<u8> = [self.asset, self.slack[0], self.slack[1], self.floor, self.epoch_slots, LADDER_LEVELS as u64, LADDER_DEPTH as u64]
            .iter()
            .flat_map(|w| w.to_le_bytes())
            .collect();
        digest50(b"solana-squared.vk.shielded/v2", &[circuits[0], circuits[1], &self.pool, &w])
    }

    /// The nullifier epoch of a slot.
    pub fn epoch(&self, slot: u64) -> u64 {
        slot / self.epoch_slots.max(1)
    }
}

/// What an account's notes are scoped to: the ledger and the account.
pub fn scope(inst: &Root, address: &Root) -> Hash {
    hash32(b"solana-squared.shielded-scope/v1", &[&bytes(inst), &bytes(address)])
}

/// What a swap's intents are bound to: the account, its key and the last slot they are good in.
pub fn swap_binding(scope: &Hash, key: &Digest, until: u64) -> Hash {
    hash32(b"solana-squared.intent/v1", &[scope, key, &until.to_le_bytes()])
}

pub fn exit_binding(scope: &Hash, to: &Root, lamports: u64, fee: u64) -> Hash {
    hash32(b"solana-squared.shielded-exit/v1", &[scope, &bytes(to), &lamports.to_le_bytes(), &fee.to_le_bytes()])
}

// --- Notes ---

/// A note and what spends it.
#[derive(Clone, Copy, Debug)]
pub struct Owned {
    pub note: DrgPool5Note,
    pub key: Hash,
    /// The root of the owner's guardian policy.
    pub guard: Hash,
}

/// Who owns the notes that `key` spends.
pub fn owner_of(key: &Hash, guard: &Hash) -> Hash {
    pool5_owner_root(&pool5_pk_prf(key), guard)
}

/// What an owner asks: `amount` of one asset for at least `least` of the other. Whoever clears a batch is told it; a receiver is not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Offer {
    /// Gives tokens for lamports; otherwise lamports for tokens.
    pub sell: bool,
    pub amount: u64,
    pub least: u64,
    /// Who the payout note is of.
    pub owner: Hash,
    pub salt_in: [u8; 24],
    pub salt_out: [u8; 24],
}

impl Offer {
    fn assets(&self, asset: Asset) -> [Hash; 2] {
        let mut a = [NATIVE, asset].map(note_asset);
        if self.sell {
            a.reverse();
        }
        a
    }

    /// The intent note (Lean `Intent.note`).
    pub fn note(&self, asset: Asset) -> DrgPool5Note {
        let [give, want] = self.assets(asset);
        let mut app_tag = [0; 32];
        turboshake256(&[TERMS_TAG, &self.owner, &self.least.to_le_bytes(), &self.salt_out, &want].concat(), 0x1f, &mut app_tag);
        DrgPool5Note { asset_id: give, amount: self.amount, owner_root: self.owner, app_tag, salt: self.salt_in }
    }

    /// The note `paid` is paid by (Lean `Intent.payout`). Its owner knows it from the rate, which is public.
    pub fn payout(&self, asset: Asset, paid: u64) -> DrgPool5Note {
        DrgPool5Note::standard(self.assets(asset)[1], paid, self.owner, self.salt_out)
    }

    /// What it is paid when the account moves `moved` (Lean `Rate.pays`).
    pub fn paid(&self, moved: [i64; 2]) -> Option<u64> {
        let [a, b] = moved.map(|n| n.unsigned_abs() as u128);
        let (n, d) = if self.sell { (a, b) } else { (b, a) };
        u64::try_from((self.amount as u128 * n).checked_div(d)?).ok()
    }
}

// --- Paying a note to an address ---

/// A note paid to a diversified ML-KEM-1024 address: the encapsulation, and the note's asset and amount under its key. The salt is
/// drawn from the key and the owner root is the address's, so whoever decapsulates has the whole note, and checks it against the
/// commitment, which is public.
#[derive(Clone, Debug)]
pub struct NoteRecord {
    pub kem: Box<[u8; CT_BYTES]>,
    pub body: [u8; 40],
    pub cm: Hash,
}

/// The salt and the pad of the body, from the encapsulated key.
fn record_keys(k: &[u8; 32]) -> ([u8; 24], [u8; 40]) {
    let mut out = [0u8; 64];
    shake256_parts(&[b"solana-squared.note-record/v1", k], &mut out);
    (out[..24].try_into().expect("24 bytes"), out[24..].try_into().expect("40 bytes"))
}

/// Pay `amount` of `asset` to `addr`: the note, and the record its owner finds it by. `m` is the payer's fresh randomness.
pub fn pay_to(addr: &Address, asset: Asset, amount: u64, m: &[u8; 32]) -> Result<(DrgPool5Note, NoteRecord), String> {
    let (k, kem) = encapsulate(addr, m).map_err(|e| format!("an address: {e:?}"))?;
    let (salt, pad) = record_keys(&k);
    let note = DrgPool5Note::standard(note_asset(asset), amount, addr.owner_root(), salt);
    let mut body = [0u8; 40];
    body[..32].copy_from_slice(&note.asset_id);
    body[32..].copy_from_slice(&amount.to_le_bytes());
    body.iter_mut().zip(pad).for_each(|(b, p)| *b ^= p);
    Ok((note, NoteRecord { kem: Box::new(kem), body, cm: note.commitment() }))
}

impl NoteRecord {
    /// The note, when it is paid to an address of `wallet`: `sk` is the key whose `pool5_pk_prf` the wallet was made with, and the
    /// guardian root is the address's (Lean `accepted_payment_owner_branch`).
    ///
    /// The record of a swap's payout is made before anybody knows what is paid. When the payout is made its commitment is `cm` and its
    /// amount `paid`, which follows from the public rate ([`Offer::paid`]).
    pub fn open(&self, wallet: &Wallet, sk: &Hash, paid: Option<u64>) -> Option<Owned> {
        let (d, k) = wallet.decapsulate(&self.kem)?;
        let (salt, pad) = record_keys(&k);
        let body: [u8; 40] = std::array::from_fn(|i| self.body[i] ^ pad[i]);
        let guard = wallet.guardian_root(&d);
        let amount = paid.unwrap_or(u64::from_le_bytes(body[32..].try_into().expect("8 bytes")));
        let note = DrgPool5Note::standard(body[..32].try_into().expect("32 bytes"), amount, owner_of(sk, &guard), salt);
        (note.commitment() == self.cm).then_some(Owned { note, key: *sk, guard })
    }
}

/// The notes of `records` paid to addresses of `wallet`, each with its position and what spends it.
pub fn receive(wallet: &Wallet, sk: &Hash, records: &[NoteRecord]) -> Vec<(usize, Owned)> {
    records.iter().enumerate().filter_map(|(i, r)| Some((i, r.open(wallet, sk, None)?))).collect()
}

// --- A spend, before it is proved ---

/// All that a proof of a spend is made from.
#[derive(Clone, Debug)]
pub struct Spending {
    pub scope: Hash,
    pub binding: Hash,
    /// What is spent, where it is in the account's tree, and the tree's root.
    pub owned: Owned,
    pub at: u32,
    pub path: Vec<QuadStep>,
    pub root: Hash,
    /// What it becomes, all of the note's asset, and the lamports that leave.
    pub made: [DrgPool5Note; 3],
    pub out: u64,
}

impl Spending {
    /// Spend `owned`, at `at` in `tree`. `None` when it is not there.
    pub fn new(scope: Hash, binding: Hash, owned: &Owned, at: u32, tree: &SparsePool5Tree, made: [DrgPool5Note; 3], out: u64) -> Option<Self> {
        let (path, root) = tree.opening(at)?;
        let s = Spending { scope, binding, owned: *owned, at, path, root, made, out };
        (quad_path_root(&owned.note.commitment(), &s.path) == root).then_some(s)
    }

    /// The nullifier the note is spent under.
    pub fn nullifier(&self) -> Hash {
        pool5_nullifier(&self.owned.key, &self.owned.note.commitment(), self.at.into(), &self.scope)
    }
}

/// The notes an intent makes: the intent note, the change under `change` (its owner and salt), and an empty one. `None` when the note
/// has less than the offer, or another asset.
pub fn intent_notes(asset: Asset, owned: &Owned, offer: &Offer, (owner, salt): (Hash, [u8; 24])) -> Option<[DrgPool5Note; 3]> {
    let intent = offer.note(asset);
    let left = owned.note.amount.checked_sub(offer.amount).filter(|_| intent.asset_id == owned.note.asset_id)?;
    let mut none = salt;
    none[0] ^= 1;
    Some([intent, DrgPool5Note::standard(intent.asset_id, left, owner, salt), DrgPool5Note::standard(intent.asset_id, 0, owner, none)])
}

/// The notes an exit of `out` lamports makes: the change under `change`, and two empty ones.
pub fn exit_notes(owned: &Owned, out: u64, (owner, salt): (Hash, [u8; 24])) -> Option<[DrgPool5Note; 3]> {
    let left = owned.note.amount.checked_sub(out).filter(|_| owned.note.asset_id == note_asset(NATIVE))?;
    Some(std::array::from_fn(|i| {
        let mut s = salt;
        s[0] ^= i as u8;
        DrgPool5Note::standard(note_asset(NATIVE), if i == 0 { left } else { 0 }, owner, s)
    }))
}

/// A spend for a prover elsewhere on the owner's device, as the wallet hands it to `prover.wasm`. It has the owner's key.
#[derive(Clone, Debug)]
pub struct Job {
    pub profile: BinZkProfile,
    /// The proof's randomness.
    pub seed: Hash,
    /// The digest of the circuit the account's key names.
    pub circuit: Digest,
    pub spending: Spending,
}

const JOB_TAG: &[u8; 8] = b"SSQSPND1";
/// The profiles a ledger may ask for, by their number in a job.
pub const PROFILES: [BinZkProfile; 2] = [BinZkProfile::Everyday80, BinZkProfile::Standard128];

impl Job {
    pub fn to_bytes(&self) -> Option<Zeroizing<Vec<u8>>> {
        let s = &self.spending;
        // At its whole size at once: no copy with the key is left behind.
        let mut b = Zeroizing::new(Vec::with_capacity(4096));
        b.extend(JOB_TAG);
        b.push(PROFILES.iter().position(|p| *p == self.profile)? as u8);
        b.extend(self.seed);
        b.extend(self.circuit);
        [&s.scope, &s.binding, &s.owned.key, &s.owned.guard, &s.root].into_iter().for_each(|h| b.extend(h));
        b.extend(s.at.to_le_bytes());
        b.extend(s.out.to_le_bytes());
        [&s.owned.note, &s.made[0], &s.made[1], &s.made[2]].into_iter().for_each(|n| b.extend(n.preimage()));
        s.path.iter().for_each(|p| b.extend(p.siblings.as_flattened()));
        Some(b)
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        struct Reader<'a>(&'a [u8]);
        impl Reader<'_> {
            fn take<const N: usize>(&mut self) -> Option<[u8; N]> {
                let (a, rest) = self.0.split_first_chunk::<N>()?;
                self.0 = rest;
                Some(*a)
            }
            fn note(&mut self) -> Option<DrgPool5Note> {
                DrgPool5Note::from_preimage(&self.take::<POOL5_NOTE_PREIMAGE_LEN>()?)
            }
        }
        let mut r = Reader(b.strip_prefix(JOB_TAG)?);
        let profile = *PROFILES.get(r.take::<1>()?[0] as usize)?;
        let (seed, circuit) = (r.take()?, r.take()?);
        let (scope, binding, key, guard, root) = (r.take()?, r.take()?, r.take()?, r.take()?, r.take()?);
        let (at, out) = (u32::from_le_bytes(r.take()?), u64::from_le_bytes(r.take()?));
        let owned = Owned { note: r.note()?, key, guard };
        let made = [r.note()?, r.note()?, r.note()?];
        let step = |r: &mut Reader<'_>, l: usize| Some(QuadStep { position: (at >> (2 * l)) as u8 & 3, siblings: [r.take()?, r.take()?, r.take()?] });
        let path = (0..POOL5_QUAD_DEPTH).map(|l| step(&mut r, l)).collect::<Option<_>>()?;
        r.0.is_empty().then_some(Job { profile, seed, circuit, spending: Spending { scope, binding, owned, at, path, root, made, out } })
    }
}
