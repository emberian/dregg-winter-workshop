// SPDX-License-Identifier: AGPL-3.0-or-later
//! The directory of names. Its account is in every ledger from genesis, under a key that takes proofs alone ([`bound`]): a change of the directory is
//! a claim of the batch, and a batch whose proof does not show it does not settle. The same account commits to the studio's collection and to the
//! doors that take a credential ([`Frame`](panzk_zkvm::solana_squared::step::closing::directory::Frame)).
//!
//! [`v2`] has the operations: who may register or change a name, and what a lease costs. A payment to a name is a shielded note to the key that the name's
//! record has under `/pay`, and nothing here knows of it.
//!
//! [`is_names`] keeps the account from every other action.

pub mod bound;
pub mod studio_bound;
pub mod v2;

use std::sync::Arc;

use dsig_field::keccak::digest50_framed;
use oblivious_naming::forced::{Taken, Uploads};
use oblivious_naming::{MAX_TX_BYTES, kept, ledger};
use panzk_zkvm::solana_squared::collection::{Book as Studio, CollectionKey, STUDIO as NAME};
use panzk_zkvm::solana_squared::evidence::Proof;
use panzk_zkvm::solana_squared::step::claims::key_of;
use panzk_zkvm::solana_squared::step::{Batch, Ledger, Root, wide};
use panzk_zkvm::solana_squared::{Account, VkAccount};
use serde_json::{Value, json};

use crate::wire::{BinReader, BinWriter};

/// Bytes of a piece without its proof, at most.
const MOST_PIECE: usize = 1 << 13;
/// Names, claims and votes of one batch together, each of which is a proof to make.
pub const MOST: usize = 16;
/// Pieces that one batch mints or moves.
pub const MOST_PIECES: usize = 4;
/// Pieces that the studio has room for.
pub const STUDIO: u64 = 1 << panzk_zkvm::solana_squared::collection::DEPTH;
pub(crate) const SALT: u64 = u64::from_le_bytes(*b"ssq-name");
/// The last words but one of a batch's data that has names.
const MARK: u64 = u64::from_le_bytes(*b"ssq-dir3");

/// Why the node refuses what no proof of a batch says yet.
pub const NOT_BUILT: &str = "is not built yet: no proof of a batch says it";

pub(crate) fn short_digest(label: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    digest50_framed(label, parts)[..32].try_into().expect("32 bytes")
}

/// The directory's account, the same on every ledger.
pub fn account() -> Root {
    key_of(&ledger::ACCOUNT)
}

/// Whether `k` is the directory's account: nobody's action has it.
pub fn is_names(k: &Root) -> bool {
    *k == account()
}

/// The account, as every ledger begins with it.
pub fn genesis(env: &bound::BoundDirectoryEnv) -> Vec<(Root, Account)> {
    vec![env.genesis_account()]
}

fn held(l: &Ledger) -> Option<&VkAccount> {
    l.get(&account())?.as_vk()
}

/// The directory between batches, and the registrations that L1's queue has begun to bring.
#[derive(Clone)]
pub struct Names {
    scope: [u8; 32],
    pub(crate) v2: Arc<v2::State>,
    pub uploads: Arc<Uploads>,
}

impl Names {
    /// The scope of the directory of the ledger `inst`.
    pub fn scope(inst: &Root) -> [u8; 32] {
        ledger::scope(wide(inst)[..32].try_into().expect("32 bytes"))
    }

    pub fn new(inst: &Root, env: &bound::BoundDirectoryEnv) -> Self {
        Names { scope: Self::scope(inst), v2: Arc::new(v2::State::genesis(env.genesis_directory())), uploads: Arc::default() }
    }

    /// The scope of this directory.
    pub fn here(&self) -> &[u8; 32] {
        &self.scope
    }

    /// What a reader opens the account with: the frame that the account commits to, and the directory under it. With `whole`, its records too.
    pub fn view(&self, env: &bound::BoundDirectoryEnv, studio: &Studio, whole: bool) -> Result<Value, String> {
        Ok(json!({
            "key_hex": hex::encode(ledger::ACCOUNT),
            "boundFrame": env.frame_json(self, studio),
            "v2": self.v2.metadata(&self.scope, whole)?,
        }))
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.bytes(&self.uploads.to_bytes());
        self.v2.write(&mut w);
        w.finish()
    }

    pub fn from_bytes(inst: &Root, b: &[u8], env: &bound::BoundDirectoryEnv) -> Option<Self> {
        let mut r = BinReader::new(b);
        let uploads = Uploads::from_bytes(r.slice(b.len())?)?;
        let scope = Self::scope(inst);
        let v2 = v2::State::read(&scope, &mut r, env.genesis_directory())?;
        r.is_empty().then(|| Names { scope, v2: Arc::new(v2), uploads: Arc::new(uploads) })
    }
}

/// The studio of a ledger where nobody has minted.
pub fn studio() -> Studio {
    Studio::new(CollectionKey::new(NAME))
}

/// What the proofs of the studio's pieces are bound to on the ledger of `inst`.
pub fn studio_of(inst: &Root) -> [u8; 50] {
    kept::studio(wide(inst)[..32].try_into().expect("32 bytes"))
}

/// Whether the ledger's account commits to these.
pub fn held_by(names: &Names, of: &Studio, l: &Ledger, env: &bound::BoundDirectoryEnv) -> bool {
    held(l).is_some_and(|v| v.vk == wide(&env.key.bound_vk()) && v.commitment == wide(&env.frame(names, of).commitment()))
}

/// What came of something that L1 ordered for the directory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Outcome {
    /// The name is registered.
    Done = 0,
    /// It did not become whole in its time.
    Unfinished = 1,
    /// Whoever asked for the name was not the first.
    Taken = 2,
    FeeSpent = 3,
    /// Anything else that the directory refuses.
    Refused = 4,
}

impl Outcome {
    const ALL: [Outcome; 5] = {
        use Outcome::*;
        [Done, Unfinished, Taken, FeeSpent, Refused]
    };
}

/// What a batch does to the directory.
#[derive(Clone, Default)]
pub struct Book {
    v2_ops: Vec<Vec<u8>>,
    /// Size of the one accepted Configure in this batch, including its parameters.
    setup_bytes: usize,
    /// A lease ends in this batch's slot.
    v2_expiry: bool,
    /// The claims of the changes, which are in the batch and which the child's program has run on. [`Book::seal`] proves them.
    pub(crate) pending_bound: Vec<bound::PendingBoundEdit>,
    pub(crate) pending_studio: Vec<studio_bound::PendingStudio>,
    /// What came of what L1 ordered, by what each upload goes by ([`oblivious_naming::forced::upload`]).
    ordered: Vec<([u8; 32], Outcome)>,
    /// The pieces minted and moved, without their proofs.
    pieces: Vec<Vec<u8>>,
    /// What changed at the doors. Their account is not the directory's, so these are published and need no seal.
    doors: Vec<crate::doors::Entry>,
    acts: usize,
}

impl Book {
    /// Whether the batch says nothing of names.
    pub fn is_empty(&self) -> bool {
        !self.moves() && self.ordered.is_empty() && self.pieces.is_empty() && self.doors.is_empty()
    }

    /// Whether the directory changes, so that it has to come to the batch's slot ([`Self::seal`]). An upload that came to nothing changes none of it, and pieces and doors have claims of their own.
    pub fn moves(&self) -> bool {
        self.v2_expiry || !self.v2_ops.is_empty()
    }

    fn room(&self) -> Result<(), String> {
        if self.acts < MOST { Ok(()) } else { Err("this batch has all the names, claims and votes it can: send it for the next".into()) }
    }

    /// What a leg of the doors did, for the batch's data.
    pub(crate) fn push_door_entry(&mut self, e: crate::doors::Entry) -> Result<(), String> {
        self.room()?;
        self.doors.push(e);
        self.acts += 1;
        Ok(())
    }

    pub(crate) fn record_studio(&mut self, body: Vec<u8>, pending: studio_bound::PendingStudio) {
        self.pieces.push(body);
        self.pending_studio.push(pending);
    }

    /// Take in the entry at `place` of L1's queue, which is for the directory. Where it makes an upload whole, here is what the upload goes by, and the operation in it: a change of the
    /// directory is a claim of the batch, which this book cannot make, so the caller runs it, before any action of the batch, and says what came of it ([`Self::answer`]).
    pub fn ordered(names: &mut Arc<Names>, payload: &[u8], place: u64) -> Option<([u8; 32], Vec<u8>)> {
        // Most entries are of nothing here, and copy nothing.
        let mut uploads = names.uploads.clone();
        match Arc::make_mut(&mut uploads).take(payload, place) {
            Taken::Nothing => None,
            Taken::Kept => {
                Arc::make_mut(names).uploads = uploads;
                None
            }
            Taken::Whole(id, op) => {
                Arc::make_mut(names).uploads = uploads;
                Some((id, op))
            }
        }
    }

    /// Say what came of the upload `id`.
    pub(crate) fn answer(&mut self, id: [u8; 32], what: Outcome) {
        self.ordered.push((id, what));
    }

    /// Drop the uploads that are not whole and for which the next entry of L1's queue, the one at `place`, is too late.
    pub fn unfinished(&mut self, names: &mut Arc<Names>, place: u64) {
        if names.uploads.over(place) {
            let over = Arc::make_mut(&mut Arc::make_mut(names).uploads).drop_over(place);
            self.ordered.extend(over.into_iter().map(|id| (id, Outcome::Unfinished)));
        }
    }

    /// Record VM-verified deferred directory and Studio proofs where `prove`, and close the
    /// directory in the batch's slot: one claim more, of the seal, where no act of the batch has
    /// brought the directory to that slot. An act does so with its clock, and a closing takes in the
    /// proofs of a clock and an act together, but not a third. Heavy lane-18 proving runs
    /// off the sequencer actor thread inside `core::prove_span`.
    #[allow(clippy::too_many_arguments)]
    pub fn seal(
        &self,
        names: &mut Arc<Names>,
        studio: &Studio,
        batch: &mut Batch,
        proofs: &mut Vec<Option<Proof>>,
        recursive: &mut bool,
        env: &bound::BoundDirectoryEnv,
        seq: u64,
        prove: bool,
        _entropy: [u8; 32],
    ) -> Result<(), String> {
        let slot = batch.ledger().slot;
        let inst = *batch.instance();
        if self.pending_studio.len() != self.pieces.len() {
            return Err("a piece without its claim".into());
        }
        let mut shown = |idx: usize, proof| proofs.get_mut(idx).map(|at| *at = Some(proof)).ok_or("missing place for the proof of a claim of the directory's account");
        if prove {
            for pending in &self.pending_studio {
                let claim = batch.claims().get(pending.claim_idx).ok_or("missing Studio claim")?;
                shown(pending.claim_idx, studio_bound::show_studio(env, &inst, claim, pending)?)?;
            }
            for pending in &self.pending_bound {
                let claim = batch.claims().get(pending.claim_idx).ok_or("missing directory claim")?;
                shown(pending.claim_idx, bound::show_pending_edit(env, &inst, claim, pending)?)?;
            }
        }
        *recursive |= !self.pieces.is_empty() || !self.pending_bound.is_empty();
        if !self.moves() || !self.pending_bound.is_empty() && names.v2.machine.slot() == slot {
            return Ok(());
        }
        // The seal moves the directory's slot and nothing of its metadata.
        let before = names.v2.clone();
        let next = before.closed(names.here(), slot)?;
        Arc::make_mut(names).v2 = next;
        bound::append_directory_seal(env, &before.machine, &before.bound_meta(), studio, batch, proofs, seq, slot, prove)?;
        *recursive = true;
        Ok(())
    }

    /// The claims of [`Self::seal`] on a trial batch, without a proof. `names` stay as they are.
    pub(crate) fn preview_seal(&self, names: &Names, studio: &Studio, batch: &mut Batch, env: &bound::BoundDirectoryEnv, seq: u64) -> Result<(), String> {
        if !self.moves() {
            return Ok(());
        }
        let mut proofs = vec![None; batch.claims().len()];
        self.seal(&mut Arc::new(names.clone()), studio, batch, &mut proofs, &mut false, env, seq, false, [0; 32])
    }

    pub(crate) fn configures(&self) -> bool {
        self.setup_bytes != 0
    }

    /// The step does not read the setup file. Reserve room for all other
    /// entries as before, including framing and any partial block.
    pub(crate) fn advice_blocks(&self) -> usize {
        self.published().len() - self.setup_bytes / 32
    }

    /// What of this goes into the batch's data: blocks of four words, of which the last ends in a mark and the number of words before the two.
    pub fn published(&self) -> Vec<Root> {
        if self.is_empty() {
            return vec![];
        }
        let mut w = BinWriter::new();
        w.u32(self.ordered.len() as u32);
        for (id, what) in &self.ordered {
            w.fixed(id);
            w.u8(*what as u8);
        }
        w.u32(self.v2_ops.len() as u32);
        self.v2_ops.iter().for_each(|b| w.bytes(b));
        w.u32(self.pieces.len() as u32);
        self.pieces.iter().for_each(|p| w.bytes(p));
        w.u32(self.doors.len() as u32);
        self.doors.iter().for_each(|e| w.bytes(&e.to_bytes()));
        let mut b = w.finish();
        b.resize((b.len() + 16).next_multiple_of(32) - 16, 0);
        let words = b.len() as u64 / 8;
        b.extend(MARK.to_le_bytes());
        b.extend(words.to_le_bytes());
        let words: Vec<u64> = b.as_chunks::<8>().0.iter().map(|w| u64::from_le_bytes(*w)).collect();
        words.as_chunks::<4>().0.to_vec()
    }
}

/// What a batch published of what it did to the directory.
#[derive(Debug, Default)]
pub struct Published {
    /// What came of what L1 ordered, by what each upload goes by.
    pub ordered: Vec<([u8; 32], Outcome)>,
    /// The operations, in order ([`v2::Op::encode`]).
    pub v2_ops: Vec<Vec<u8>>,
    /// [`Given::body`] of each piece minted or moved.
    pub pieces: Vec<Vec<u8>>,
    /// What changed at the doors, in order.
    pub doors: Vec<crate::doors::Entry>,
}

/// It, from the data after a batch's tape, where `accounts` words of accounts follow it. `None` where there is some that does not read.
pub fn published_in(data: &[u8], accounts: usize) -> Option<Published> {
    let data = data.get(..data.len().checked_sub(accounts.checked_mul(8)?)?)?;
    let (rest, count) = data.split_last_chunk::<8>()?;
    let (rest, mark) = rest.split_last_chunk::<8>()?;
    if u64::from_le_bytes(*mark) != MARK {
        return Some(Published::default());
    }
    let from = rest.len().checked_sub(usize::try_from(u64::from_le_bytes(*count)).ok()?.checked_mul(8)?)?;
    let mut r = BinReader::new(&rest[from..]);
    let ordered = (0..r.u32()?).map(|_| Some((r.fixed()?, *Outcome::ALL.get(usize::from(r.u8()?))?))).collect::<Option<_>>()?;
    let v2_ops = (0..r.u32()?).map(|_| r.vec(MAX_TX_BYTES)).collect::<Option<_>>()?;
    let pieces = (0..r.u32()?).map(|_| r.vec(MOST_PIECE)).collect::<Option<_>>()?;
    let doors = (0..r.u32()?).map(|_| crate::doors::Entry::from_bytes(r.slice(crate::doors::MOST_ENTRY)?)).collect::<Option<_>>()?;
    Some(Published { ordered, v2_ops, pieces, doors })
}

#[cfg(test)]
mod tests {
    use super::*;
    use oblivious_naming::forced::{UPLOAD_ENTRIES, upload};

    /// An upload that comes to nothing is answered for in the batch's data, and moves no account: whoever sends manifests to L1 has nobody prove anything.
    #[test]
    fn an_upload_that_ends_is_said_and_moves_nothing() {
        let env = bound::test_env([7; 4]);
        let mut names = Arc::new(Names::new(&[7; 4], &env));
        let mut book = Book::default();
        let (id, entries) = upload(&[5; 9_000]).unwrap();
        let before = names.clone();
        assert!(Book::ordered(&mut names, b"nothing of names", 4).is_none());
        assert!(Arc::ptr_eq(&names, &before));
        assert!(Book::ordered(&mut names, &entries[0], 5).is_none());
        let back = Names::from_bytes(&[7; 4], &names.to_bytes(), &env).unwrap();
        assert_eq!((back.uploads.len(), back.to_bytes()), (1, names.to_bytes()));
        book.unfinished(&mut names, 5 + UPLOAD_ENTRIES);
        assert!(book.is_empty() && names.uploads.len() == 1);
        book.unfinished(&mut names, 6 + UPLOAD_ENTRIES);
        assert!(!book.is_empty() && !book.moves() && names.uploads.is_empty());
        let data: Vec<u8> = book.published().iter().flatten().flat_map(|w| w.to_le_bytes()).collect();
        assert_eq!(published_in(&data, 0).unwrap().ordered, [(id, Outcome::Unfinished)]);
        assert!(Outcome::ALL.iter().enumerate().all(|(i, o)| *o as usize == i));
    }

    #[test]
    fn a_whole_upload_is_given_to_whoever_runs_it() {
        let env = bound::test_env([7; 4]);
        let mut names = Arc::new(Names::new(&[7; 4], &env));
        let op = [b"DRGNAM02".as_slice(), &[1; 5_000]].concat();
        let (id, entries) = upload(&op).unwrap();
        let came: Vec<_> = entries.iter().zip(1..).filter_map(|(e, place)| Book::ordered(&mut names, e, place)).collect();
        assert_eq!(came, [(id, op)]);
        assert!(names.uploads.is_empty());
    }
}
