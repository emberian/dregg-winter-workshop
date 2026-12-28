// SPDX-License-Identifier: AGPL-3.0-or-later
//! Showing something about one's notes to one reader. Of each note, as the user chooses:
//!
//! * **innocence**: that the wallet holds a note which is in a publisher's clean set and outside its bad set, by the engine's own proof
//!   (`solana_squared::credentials::Innocence`), made on this device. The reader gets a name of the note, which is good for this
//!   reader and this challenge alone, and nothing of its commitment, place, amount, asset or owner. (A spent note stays its owner's: the
//!   proof does not say whether the note was spent, so neither does the wallet);
//! * **opening**: the note itself, whose commitment the reader computes again.
//!
//! The statement names the reader, its challenge and the last second it is good for. The proofs' memo is the statement's digest, so the
//! notes' owner says no other. Where a note is opened the wallet's device signs the statement too, under a context of its own, so it is
//! no approval of anything. That key is the same for every reader, so a disclosure that opens nothing does not have it.
//!
//! This module has no verifier of proofs. [`Disclosure::verify`] checks all the rest and answers what `prover-wasm`'s `check` is to be
//! asked: the disclosure holds when that does too.

use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH};
use dreggference_wire::pool5_joinsplit::{pool5_assoc_clean_leaf, pool5_assoc_gap_leaf};
use dreggference_wire::pool_spend::quad_node_hash;
use dsig_field::keccak::digest50_framed as digest50;
use dsig_realcrypto::mldsa65;
use zeroize::Zeroizing;

use crate::credentials::Sets;
use crate::engine::Digest;
use crate::engine::credentials::{HeldCheck, HeldNotes, Sets as Roots};
use crate::engine::shielded_note::{CIRCUITS, Job, Spending, note_asset};
use crate::intent::{Effect, Pins, Review, info, of_asset, warn};
use crate::json::{Bytes, Hex, Num, hex};
use crate::notes::NoteKeys;
use crate::spend::{Mine, Profile, Shielded};

/// The FIPS 204 context of a disclosure.
pub const CTX: &[u8] = b"dregg/pq-disclosure/v1";
/// The most notes of a disclosure, and the most of them that are proved innocent: a proof takes seconds.
const NOTES: usize = 64;
const PROVED: usize = 8;

record! {
    /// A note to show: whole, or that it is innocent.
    #[derive(Clone, Debug)]
    pub struct Choice {
        commitment: Hex<32>,
        opening: bool,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Request {
        /// The reader's origin, as the browser names it.
        audience: String,
        challenge: Hex<32>,
        /// Unix seconds.
        expires: Num,
        of: Shielded,
        /// The association sets that the reader goes by, and their roots.
        sets: Sets,
        clean_root: Hex<32>,
        bad_gap_root: Hex<32>,
        choices: Vec<Choice>,
    }
}

record! {
    /// A note of this wallet that can be shown.
    #[derive(Clone, Debug)]
    pub struct Disclosable {
        commitment: Hex<32>,
        leaf_index: Num,
        asset: Hex<32>,
        amount: Num,
        /// Whether the sets take it, so that its innocence can be proved.
        innocent: bool,
    }
}

/// Depth of the singleton association tree binding a whole-note [`Opening`] to its exact `(leaf_index, commitment)`.
const OPENED_POI_DEPTH: usize = 2;

fn singleton_roots(leaf_index: u64, commitment: &[u8; 32]) -> Roots {
    let z0 = [0u8; 32];
    let z1 = quad_node_hash(&[z0; 4]);
    let root_of_slot0 = |leaf0: [u8; 32]| {
        let l1 = quad_node_hash(&[leaf0, z0, z0, z0]);
        quad_node_hash(&[l1, z1, z1, z1])
    };
    Roots {
        clean_root: root_of_slot0(pool5_assoc_clean_leaf(leaf_index, commitment)),
        bad_gap_root: root_of_slot0(pool5_assoc_gap_leaf(0, u64::MAX)),
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Opening {
        commitment: Hex<32>,
        leaf_index: Num,
        asset: Hex<32>,
        amount: Num,
        owner_root: Hex<32>,
        salt: Hex<24>,
        /// Scoped note identifier under `reader_scope(audience, challenge)`, proved in ZK to match `(commitment, leaf_index, owner_root)`.
        name: Hex<32>,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Statement {
        audience: String,
        challenge: Hex<32>,
        expires: Num,
        /// The root of the account's notes, which the reader compares with one it knows.
        anchor: Hex<32>,
        depth: usize,
        clean_root: Hex<32>,
        bad_gap_root: Hex<32>,
        profile: Profile,
        /// The innocent notes' names for this reader.
        names: Vec<Hex<32>>,
        pub openings: Vec<Opening>,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Disclosure {
        pub statement: Statement,
        /// Of each name, `Innocence::to_bytes`. The prover makes them.
        pub proofs: Vec<Bytes>,
        /// Where a note is opened, the device's key and signature.
        pub public_key: Option<Bytes>,
        pub signature: Option<Bytes>,
    }
}

record! {
    /// A disclosure of which everything holds but what `checks` are of.
    #[derive(Clone, Debug)]
    pub struct Verified {
        /// How many innocent notes are shown, and how many whole ones.
        innocent: usize,
        opened: usize,
        /// Each for `prover.wasm`'s `ssq_check`. The disclosure holds when every one of them does.
        checks: Vec<Bytes>,
    }
}

/// What a reader's notes have their names under. It is no pool's scope, so a name is no nullifier.
fn reader_scope(audience: &str, challenge: &[u8; 32]) -> [u8; 32] {
    digest50(b"solana2-wallet.reader-scope/v1", &[audience.as_bytes(), challenge])[..32].try_into().expect("32 bytes")
}

fn distinct<T: PartialEq>(l: &[T]) -> bool {
    l.iter().enumerate().all(|(i, x)| !l[..i].contains(x))
}

impl Opening {
    fn holds(&self) -> bool {
        self.commitment.0 != [0; 32]
            && self.name.0 != [0; 32]
            && self.leaf_index.0 < (1u64 << (2 * POOL5_QUAD_DEPTH))
            && DrgPool5Note::standard(self.asset.0, self.amount.0, self.owner_root.0, self.salt.0).commitment() == self.commitment.0
    }
}

impl Statement {
    pub fn digest(&self) -> Digest {
        let numbers = [self.expires.0, self.depth as u64, self.profile as u64, self.names.len() as u64, self.openings.len() as u64].map(u64::to_le_bytes);
        let roots = [self.challenge.0, self.anchor.0, self.clean_root.0, self.bad_gap_root.0];
        let names: Vec<u8> = self.names.iter().flat_map(|n| n.0).collect();
        let one = |o: &Opening| [&o.commitment.0[..], &o.leaf_index.0.to_le_bytes(), &o.asset.0, &o.amount.0.to_le_bytes(), &o.owner_root.0, &o.salt.0, &o.name.0].concat();
        let openings: Vec<u8> = self.openings.iter().flat_map(one).collect();
        digest50(b"solana2-wallet.disclosure/v2", &[self.audience.as_bytes(), numbers.as_flattened(), roots.as_flattened(), &names, &openings])
    }

    /// What the owner of each innocent note names in its proof.
    fn memo(&self) -> [u8; 32] {
        self.digest()[..32].try_into().expect("32 bytes")
    }
}

/// A disclosure read, before it is made.
pub struct Reading {
    pub statement: Statement,
    effects: Vec<Effect>,
    sets: Sets,
    /// The innocent notes, each as a spend under the reader's scope that is never made.
    held: Vec<Spending>,
    /// Whole-note openings, each also proved owned and anchored in `statement.anchor` under the reader's scope.
    opened: Vec<Spending>,
}

/// The unspent notes of the wallet in `of`, and which of them `sets` take.
pub fn disclosable(of: &Shielded, pins: &Pins, sets: &Sets, keys: &NoteKeys) -> Result<Vec<Disclosable>, String> {
    let one = |m: Mine| {
        let commitment = m.owned.note.commitment();
        Disclosable { commitment: Hex(commitment), leaf_index: Num(m.at.into()), asset: Hex(m.owned.note.asset_id), amount: Num(m.owned.note.amount), innocent: sets.takes(m.at, &commitment) }
    };
    Ok(of.mine(keys, &of.scope(pins)?).into_iter().filter(|m| !m.spent).map(one).collect())
}

impl Request {
    /// Make the statement. A note that the sets do not take is refused here: the wallet says nothing it cannot prove.
    pub fn read(&self, pins: &Pins, keys: &NoteKeys) -> Result<Reading, String> {
        let commitments: Vec<_> = self.choices.iter().map(|c| c.commitment).collect();
        if commitments.is_empty() || commitments.len() > NOTES || !distinct(&commitments) {
            return Err(format!("Choose between one note and {NOTES}."));
        }
        if self.choices.len() > PROVED {
            return Err(format!("At most {PROVED} notes can be shown at once."));
        }
        let (mine, scope) = (self.of.mine(keys, &self.of.scope(pins)?), reader_scope(&self.audience, &self.challenge.0));
        let tree = self.of.tree().ok_or("The account's notes are no tree.")?;
        let mut effects = vec![info("Reader", self.audience.clone()), info("Good until", format!("{} (Unix time)", self.expires.0))];
        let (mut held, mut opened, mut names, mut openings) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for c in &self.choices {
            let m = mine.iter().find(|m| !m.spent && m.owned.note.commitment() == c.commitment.0).ok_or("One of these notes is not an unspent note of this wallet.")?;
            let (n, at) = (&m.owned.note, m.at);
            let has = if n.asset_id == note_asset(0) { of_asset(0, n.amount) } else { format!("{} of asset {}", n.amount, hex(&n.asset_id[..8])) };
            let nothing = [DrgPool5Note::standard(n.asset_id, 0, [0; 32], [0; 24]); 3];
            let s = Spending::new(scope, [0; 32], &m.owned, at, tree.as_ref(), nothing, 0).ok_or("The note is not in the account's tree.")?;
            if c.opening {
                let o = Opening { commitment: c.commitment, leaf_index: Num(at.into()), asset: Hex(n.asset_id), amount: Num(n.amount), owner_root: Hex(n.owner_root), salt: Hex(n.salt), name: Hex(s.nullifier()) };
                if !o.holds() {
                    return Err("The note is of a kind that this wallet does not open.".into());
                }
                effects.push(warn("Learns the whole of", format!("your note of {has}: that it is note {} at place {}, its amount, its asset and its owner root", hex(&c.commitment.0[..8]), at)));
                opened.push(s);
                openings.push(o);
            } else {
                if !self.sets.takes(at, &c.commitment.0) {
                    return Err("The note is not in the clean set, or it is in the bad set.".into());
                }
                names.push(Hex(s.nullifier()));
                held.push(s);
                effects.push(info("Learns", format!("that you hold a note of the clean set which is not in the bad set. It is your note of {has}, and the reader is told neither that, nor its place, nor its owner")));
            }
        }
        if !held.is_empty() {
            effects.push(warn("Knows such a note by", "a name that is made for this reader and this challenge. Elsewhere the note has another"));
            effects.push(info("Is not told", "whether the note has been spent since"));
        }
        effects.push(if openings.is_empty() {
            info("Signed by", "no key of this wallet: the proof is the note's owner's")
        } else {
            warn("Signed by", "this wallet's ML-DSA key, which is the same for every reader")
        });
        let anchor = Hex(tree.root());
        let statement = Statement {
            audience: self.audience.clone(), challenge: self.challenge, expires: self.expires, anchor, depth: self.sets.depth(), clean_root: self.clean_root, bad_gap_root: self.bad_gap_root,
            profile: self.of.profile, names, openings,
        };
        let memo = statement.memo();
        held.iter_mut().chain(&mut opened).for_each(|s| s.binding = memo);
        Ok(Reading { statement, effects, sets: self.sets.clone(), held, opened })
    }

    /// What the reader learns.
    pub fn review(&self, pins: &Pins, keys: &NoteKeys) -> Result<Review, String> {
        let r = self.read(pins, keys)?;
        Ok(Review { title: "Show something about your notes".into(), shown: Hex(r.statement.digest()), effects: r.effects, refused: None, blockhash: None })
    }
}

/// The mode of [`HeldNotes`]: a note is shown on the clean list and off the bad one.
const BOTH_LISTS: u8 = 2;

impl Reading {
    /// The prover's job, of the innocent notes and whole-note openings in order, each with the randomness `seed` gives. `None` when nothing is to be proved.
    pub fn job(&self, seed: impl Fn(u8) -> [u8; 32]) -> Result<Option<Zeroizing<Vec<u8>>>, String> {
        if self.held.is_empty() && self.opened.is_empty() {
            return Ok(None);
        }
        let base = self.held.len();
        let seed = &seed;
        let make = |offset: usize| {
            let profile = self.statement.profile.of();
            move |(i, s): (usize, &Spending)| Job { profile, seed: seed((offset + i) as u8), circuit: CIRCUITS[0], spending: s.clone() }
        };
        let job = HeldNotes {
            memo: self.statement.memo(),
            sets: self.sets.lists(),
            notes: self.held.iter().enumerate().map(make(0)).collect(),
            opened: self.opened.iter().enumerate().map(make(base)).collect(),
            mode: BOTH_LISTS,
        };
        job.to_bytes().map(Some).ok_or_else(|| "The ledger's proofs have parameters this wallet does not know.".into())
    }
}

impl Disclosure {
    /// The reader's check, but for its own challenge, name, clock, sets and anchor, and for the proofs, which are in [`Verified::checks`].
    pub fn verify(&self) -> Result<Verified, String> {
        let s = &self.statement;
        let opened: Vec<_> = s.openings.iter().map(|o| o.commitment).collect();
        let opened_indices: Vec<_> = s.openings.iter().map(|o| o.leaf_index).collect();
        let all_names: Vec<_> = s.names.iter().copied().chain(s.openings.iter().map(|o| o.name)).collect();
        let total = all_names.len();
        if total == 0 || total > NOTES || total > PROVED {
            return Err("The disclosure is of no notes, or of too many.".into());
        }
        if total != self.proofs.len() || !distinct(&all_names) || !distinct(&opened) || !distinct(&opened_indices) {
            return Err("The disclosure does not have one proof for each note.".into());
        }
        if !s.openings.iter().all(Opening::holds) {
            return Err("The opening is of another note.".into());
        }
        let signed = match (&self.public_key, &self.signature) {
            (None, None) => opened.is_empty(),
            (Some(k), Some(g)) => !opened.is_empty() && mldsa65::verify(&k.0, &s.digest(), CTX, &g.0),
            _ => false,
        };
        if !signed {
            return Err("The signature is not of this disclosure.".into());
        }
        let (memo, scope, sets) = (s.memo(), reader_scope(&s.audience, &s.challenge.0), Roots { clean_root: s.clean_root.0, bad_gap_root: s.bad_gap_root.0 });
        let innocent_checks = s.names.iter().zip(&self.proofs[..s.names.len()]).map(|(name, proof)| {
            Bytes(HeldCheck { profile: s.profile.of(), depth: s.depth, sets, scope, anchor: s.anchor.0, memo, name: name.0, innocence: proof.0.clone(), mode: BOTH_LISTS }.to_bytes())
        });
        let opened_checks = s.openings.iter().zip(&self.proofs[s.names.len()..]).map(|(o, proof)| {
            let single_sets = singleton_roots(o.leaf_index.0, &o.commitment.0);
            Bytes(HeldCheck { profile: s.profile.of(), depth: OPENED_POI_DEPTH, sets: single_sets, scope, anchor: s.anchor.0, memo, name: o.name.0, innocence: proof.0.clone(), mode: BOTH_LISTS }.to_bytes())
        });
        Ok(Verified { innocent: s.names.len(), opened: opened.len(), checks: innocent_checks.chain(opened_checks).collect() })
    }
}
