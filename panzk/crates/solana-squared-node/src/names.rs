// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the committee keeps beside the ledger, with its root in the state of one account: a directory of handles with sealed payment links beside it, the
//! studio's collection of generative pieces ([`panzk_zkvm::solana_squared::collection`]), and the doors that take a credential ([`crate::doors`]).
//!
//! **Where the root is.** The directory ([`oblivious_naming`]) is no part of the ledger's program. Its root, with the chain of the letters and the studio's state, is the commitment of
//! an account ([`commitment`]), so whoever checks an account under a batch's header ([`light_verify`](panzk_zkvm::solana_squared::step::settle::light_verify))
//! has the root that the batch left, and every later batch keeps it until a name changes. A batch that changes names moves the account once, at its end ([`Book::seal`]).
//!
//! **Who may change it.** The account's keys are no secret ([`key_of_generation`]): everybody computes them. What makes a change good is that whoever makes the batch again
//! gets the same root: each registration carries the proof that `obliviousNameCircuit` is satisfied, and [`Names`] applies it by the directory's own rules; each piece carries the proof of its
//! RISC-V program, and the collection its own rules. No other action may touch the account ([`is_names`]). So a wrong directory or collection needs a quorum of the committee.
//! Every ledger begins with all of these accounts ([`genesis`]). An account's place in a ledger is the first four bytes of its address, and these addresses are known to all,
//! so a place that waited to be taken could be taken by anybody's deposit of one lamport to an address that begins like it.
//! L1's proof does not speak of them: it says that the account's state is what the batch made it, and not what that state is of. A batch on a vault whose proofs L1
//! checks leaves no claim to be shown, so a piece there is a move here and not a leg of a collection's own account.
//!
//! **What is public.** Each registration's key, owner root and sealed record. The key is a function of the name: a guess can be tested.
//!
//! **Letters.** On this ledger the payee signs too, so a payer pays an account that a fresh seed opens, and leaves the seed, sealed to the payment address in the payee's
//! record ([`oblivious_naming::mail`]). The last [`KEPT`] are kept. One that is gone before it was read is not money lost: the payer has the seed too.

use std::collections::VecDeque;
use std::sync::{Arc, OnceLock};

use dsig_binfield::BinZkProfile;
use dsig_field::keccak::digest50_framed;
use dsig_slab::micro_voleith::MicroVoleithProfile;
use oblivious_naming::kept;
use oblivious_naming::ledger::{self, DEPTH};
use oblivious_naming::mail::ENVELOPE_BYTES;
use oblivious_naming::{MAX_TX_BYTES, ObliviousDirectory, SEALED_ENTRY_WIRE_BYTES, SealedDirectoryEntry, ZeroRevealProofBackend, ZeroRevealTx};
use panzk_zkvm::solana_squared::collection::{Book as Studio, CollectionKey, Given, STUDIO as NAME};
use panzk_zkvm::solana_squared::step::{self, Auth, Batch, KEY_DEPTH, Keys, Ledger, Moves, Root, StepLeg, Transaction, tx_of, wide};
use panzk_zkvm::solana_squared::Account;
use panzk_zkvm::solana_squared::step::claims::key_of;

use crate::doors::{DoorAct, Doors, DoorsEnv};
use crate::wire::{BinReader, BinWriter};

/// Slots of the ledger that an entry of the forced queue may wait. Nothing on this ledger puts one there yet: no action does, and no entry of L1's queue carries a registration.
const WINDOW: u64 = 16;
/// Bytes of a piece without its proof, at most.
const MOST_PIECE: usize = 1 << 13;
/// Letters that are kept.
pub const KEPT: usize = 256;
/// Names and letters of one batch: each registration is a proof to check for every member.
pub const MOST: usize = 16;
/// Pieces that one batch mints or moves, and pieces of a studio: each takes 5 KB of every state that a batch leaves.
pub const MOST_PIECES: usize = 4;
pub const STUDIO: u64 = 512;
/// Accounts one after another ([`ledger::ACCOUNTS`]), each good for [`UPDATES`] batches that change names, one of them for handing on: 16,368 batches in all. An instance has no last batch, so names, letters
/// and pieces end before it does.
const GENERATIONS: u64 = 16;
const UPDATES: u64 = 1 << KEY_DEPTH;
/// The state in which each account waits for its turn, and the one it is left in when the next takes its place.
const FRESH: Root = [u64::from_le_bytes(*b"ssqnames"), 0, 0, 0];
pub const MOVED: Root = [u64::from_le_bytes(*b"ssqnames"), 1, 0, 0];
const SALT: u64 = u64::from_le_bytes(*b"ssq-name");
/// The last words but one of a batch's data that has names.
const MARK: u64 = u64::from_le_bytes(*b"ssq-dir1");

/// The keys of the directory's account number `g`. Everybody has them.
fn key_of_generation(g: u64) -> &'static Keys {
    static K: [OnceLock<Keys>; GENERATIONS as usize] = [const { OnceLock::new() }; GENERATIONS as usize];
    K[g as usize].get_or_init(|| Keys::new(short_digest(b"solana-squared.names-key/v1", &[&g.to_le_bytes()])))
}

fn short_digest(label: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    digest50_framed(label, parts)[..32].try_into().expect("32 bytes")
}

/// The account number `g`: the home of that key.
pub fn account(g: u64) -> Root {
    key_of(&ledger::ACCOUNTS[g as usize])
}

/// Whether `k` is the directory's account, now or later: nobody's action has it.
pub fn is_names(k: &Root) -> bool {
    (0..GENERATIONS).any(|g| account(g) == *k)
}

/// The accounts, as every ledger begins with them.
pub fn genesis() -> Vec<(Root, Account)> {
    std::thread::scope(|s| {
        let made: Vec<_> = (0..GENERATIONS).map(|g| s.spawn(move || (account(g), step::account(&key_of_generation(g).vk(), &FRESH)))).collect();
        made.into_iter().map(|t| t.join().expect("the keys of an account")).collect()
    })
}

/// Whether nothing kept has changed yet, so that the account at `k` has no root.
pub fn untouched(l: &Ledger, k: &Root) -> bool {
    l.get(k).and_then(|a| a.as_vk()).is_none_or(|v| v.commitment == wide(&FRESH))
}

/// The account that has the root now: the first that was not left.
pub fn current(l: &Ledger) -> Option<(u64, Root)> {
    (0..GENERATIONS).map(|g| (g, account(g))).find(|(_, k)| l.get(k).and_then(|a| a.as_vk()).is_some_and(|v| v.commitment != wide(&MOVED)))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Letter {
    pub number: u64,
    pub envelope: Vec<u8>,
}

/// The tiers of a name's proof that a network of this profile takes: none that is weaker than what the network says of its other proofs. Whoever registers names the tier in the proof.
fn accepted(profile: BinZkProfile) -> &'static [ZeroRevealProofBackend] {
    use ZeroRevealProofBackend::{MicroVoleith, UniformPlan};
    // The other two tiers of `MicroVoleith` are for classical adversaries.
    static FULL: [ZeroRevealProofBackend; 3] = [MicroVoleith(MicroVoleithProfile::Qrom128), UniformPlan(BinZkProfile::Standard128), UniformPlan(BinZkProfile::Everyday80)];
    match profile {
        BinZkProfile::Everyday80 => &FULL,
        _ => &FULL[..2],
    }
}

/// The directory and the letters between two batches.
#[derive(Clone)]
pub struct Names {
    pub dir: ObliviousDirectory,
    letters: VecDeque<Letter>,
    sent: u64,
    /// The chain of all letters so far.
    mail: [u8; 32],
}

impl Names {
    pub fn scope(inst: &Root) -> [u8; 32] {
        ledger::scope(wide(inst)[..32].try_into().expect("32 bytes"))
    }

    pub fn new(inst: &Root) -> Result<Self, String> {
        let dir = ObliviousDirectory::new(Self::scope(inst), DEPTH, WINDOW).map_err(|e| format!("{e:?}"))?;
        Ok(Names { dir, letters: VecDeque::new(), sent: 0, mail: [0; 32] })
    }

    /// The names' part of the account's state: of the directory's root digest, the letters' chain and their number.
    pub fn digest(&self) -> [u8; 32] {
        ledger::names(&self.dir.directory_root(), &self.mail, self.sent)
    }

    pub fn letters(&self) -> impl Iterator<Item = &Letter> {
        self.letters.iter()
    }

    /// The letters' chain and number, which open [`Self::commitment`] beside the root.
    pub fn mail(&self) -> ([u8; 32], u64) {
        (self.mail, self.sent)
    }

    fn apply(&mut self, tx: &ZeroRevealTx, profile: BinZkProfile) -> Result<SealedDirectoryEntry, String> {
        let slot = self.dir.apply_tx(tx, accepted(profile)).map_err(|e| format!("the directory refuses it: {e:?}"))?;
        Ok(self.dir.entry_at_slot(slot).expect("the entry it just made").clone())
    }

    fn post(&mut self, envelope: &[u8]) -> Letter {
        let letter = Letter { number: self.sent, envelope: envelope.to_vec() };
        self.mail = ledger::letter_after(&self.mail, envelope);
        self.sent += 1;
        self.letters.push_back(letter.clone());
        if self.letters.len() > KEPT {
            self.letters.pop_front();
        }
        letter
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.bytes(&self.dir.to_bytes().expect("a directory of handles alone"));
        w.u64(self.sent);
        w.fixed(&self.mail);
        w.u32(self.letters.len() as u32);
        self.letters.iter().for_each(|l| w.fixed::<ENVELOPE_BYTES>(l.envelope[..].try_into().expect("an envelope")));
        w.finish()
    }

    pub fn from_bytes(inst: &Root, b: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(b);
        let dir = ObliviousDirectory::from_bytes(r.slice(b.len())?).filter(|d| d.directory_scope() == Self::scope(inst) && d.depth() == DEPTH)?;
        let (sent, mail, n) = (r.u64()?, r.fixed()?, u64::from(r.u32()?));
        if n > KEPT as u64 || n > sent {
            return None;
        }
        let letters = (sent - n..sent).map(|number| Some(Letter { number, envelope: r.fixed::<ENVELOPE_BYTES>()?.to_vec() })).collect::<Option<_>>()?;
        r.is_empty().then_some(Names { dir, letters, sent, mail })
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

/// What the account's state is. `doors` is [`crate::doors::Doors::digest`].
pub fn commitment(names: &Names, studio: &Studio, doors: &[u8; 32]) -> Root {
    key_of(&ledger::state(&names.digest(), &studio.state().commitment(), doors))
}

/// Whether the ledger's account has the state of these; an account that waits for its first root goes with a directory and a studio nobody has touched, and `closed`, the doors where nobody came.
pub fn held_by(names: &Names, of: &Studio, doors: &[u8; 32], closed: &[u8; 32], inst: &Root, l: &Ledger) -> bool {
    let at = current(l).and_then(|(_, k)| Some(l.get(&k)?.as_vk()?.commitment)).filter(|c| *c != wide(&FRESH));
    at.unwrap_or_else(|| Names::new(inst).map_or([0; 50], |n| wide(&commitment(&n, &studio(), closed)))) == wide(&commitment(names, of, doors))
}

/// What a batch does to what is kept.
#[derive(Clone, Default)]
pub struct Book {
    entries: Vec<SealedDirectoryEntry>,
    letters: Vec<Letter>,
    /// The directory is another than before, if only by what waited and was refused.
    moved: bool,
    /// The pieces minted and moved, without their proofs.
    pieces: Vec<Vec<u8>>,
    /// What changed at the doors, and how many acts did it.
    doors: Vec<crate::doors::Entry>,
    acts: usize,
}

impl Book {
    pub fn is_empty(&self) -> bool {
        !self.moved && self.letters.is_empty() && self.pieces.is_empty() && self.doors.is_empty()
    }

    fn room(&self) -> Result<(), String> {
        if self.entries.len() + self.letters.len() + self.acts < MOST { Ok(()) } else { Err("this batch has all the names, letters and claims it can: send it for the next".into()) }
    }

    /// Register or change a name.
    pub fn name(&mut self, names: &mut Arc<Names>, tx: &[u8], profile: BinZkProfile) -> Result<(), String> {
        self.room()?;
        if tx.len() > MAX_TX_BYTES {
            return Err("a name's transaction is not that long".into());
        }
        let tx = ZeroRevealTx::from_bytes(tx).ok_or("not a name's transaction")?;
        // What does not check costs no copy of the directory.
        oblivious_naming::verify_zero_reveal_action(&tx.statement, &tx.proof, accepted(profile)).map_err(|e| format!("the proof: {e:?}"))?;
        self.entries.push(Arc::make_mut(names).apply(&tx, profile)?);
        self.moved = true;
        Ok(())
    }

    pub fn letter(&mut self, names: &mut Arc<Names>, envelope: &[u8]) -> Result<u64, String> {
        self.room()?;
        if envelope.len() != ENVELOPE_BYTES {
            return Err("not a sealed link".into());
        }
        let l = Arc::make_mut(names).post(envelope);
        self.letters.push(l);
        Ok(self.letters.last().expect("it was pushed").number)
    }

    /// Do what somebody asks for at a door: what they are told.
    pub fn door(&mut self, doors: &mut Arc<Doors>, env: &DoorsEnv, a: &DoorAct) -> Result<serde_json::Value, String> {
        self.room()?;
        let mut next = Doors::clone(doors);
        let (e, told) = next.act(env, a)?;
        *doors = Arc::new(next);
        self.doors.push(e);
        self.acts += 1;
        Ok(told)
    }

    /// Notes came to the shielded account at the places from `from` on.
    pub fn notes(&mut self, doors: &mut Arc<Doors>, env: &DoorsEnv, from: u64, made: &[[u8; 32]], clean: bool) {
        if env.pool.is_some() {
            self.doors.extend(Arc::make_mut(doors).notes(env, from, made, clean));
        }
    }

    /// Mint a piece or move one ([`Given::to_bytes`]): its number.
    pub fn piece(&mut self, studio: &mut Arc<Studio>, inst: &Root, given: &[u8], profile: BinZkProfile) -> Result<u64, String> {
        if self.pieces.len() == MOST_PIECES {
            return Err("this batch has all the pieces it can: no room left for it in this one, send it for the next".into());
        }
        let given = Given::from_bytes(given).ok_or("not a piece")?;
        let (body, count) = (given.body(), studio.state().count);
        let number = match &given {
            Given::New(_) if count == STUDIO => return Err("the studio is full".into()),
            Given::New(_) => count,
            Given::On(h) => h.number,
        };
        let leg = studio.place(given)?;
        Arc::make_mut(studio).take(&studio_of(inst), &[0; 50], &leg, profile)?;
        self.pieces.push(body);
        Ok(number)
    }

    /// What waits in the directory's forced queue goes before anything else of a batch.
    pub fn forced(&mut self, names: &mut Arc<Names>, profile: BinZkProfile) {
        if names.dir.forced_box_len() == 0 {
            return;
        }
        self.moved = true;
        let n = Arc::make_mut(names);
        for o in n.dir.drain_all_forced(accepted(profile)) {
            if let oblivious_naming::ForcedDrainOutcome::Included { slot_idx, .. } = o {
                self.entries.extend(n.dir.entry_at_slot(slot_idx).cloned());
            }
        }
    }

    /// Close the directory's epoch where a name changed, and leave its root in the ledger. The batch is number `seq`, in the ledger's slot.
    pub fn seal(&self, names: &mut Arc<Names>, studio: &Studio, doors: &[u8; 32], batch: &mut Batch, seq: u64) -> Result<(), String> {
        if self.is_empty() {
            return Ok(());
        }
        let slot = batch.ledger().slot;
        let n = Arc::make_mut(names);
        // A letter leaves the directory and its epoch as they are, so nobody makes the tables of look-ups again for it.
        if self.moved {
            n.dir.finalize_epoch(slot).map_err(|e| format!("the directory: {e:?}"))?;
        }
        let state = commitment(n, studio, doors);
        let (mut g, mut key) = current(batch.ledger()).ok_or("the directory's accounts are used up")?;
        let nonce = |b: &Batch, k: &Root| b.ledger().get(k).and_then(|a| a.as_vk()).map(|v| v.nonce);
        if nonce(batch, &key) == Some(UPDATES - 1) {
            if g + 1 == GENERATIONS {
                return Err("the directory's accounts are used up".into());
            }
            step(batch, g, key, MOVED, seq, 1)?;
            (g, key) = (g + 1, account(g + 1));
        }
        step(batch, g, key, state, seq, 0)
    }

    /// What of this goes into the batch's data: blocks of four words, of which the last ends in a mark and the number of words before the two.
    pub fn published(&self) -> Vec<Root> {
        if self.is_empty() {
            return vec![];
        }
        let mut w = BinWriter::new();
        w.u32(self.entries.len() as u32);
        self.entries.iter().for_each(|e| w.fixed::<SEALED_ENTRY_WIRE_BYTES>(e.to_bytes()[..].try_into().expect("an entry")));
        w.u32(self.letters.len() as u32);
        self.letters.iter().for_each(|l| w.fixed::<ENVELOPE_BYTES>(l.envelope[..].try_into().expect("an envelope")));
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

/// Move the directory's account to `state`. It has no lamports and pays no fee.
fn step(batch: &mut Batch, g: u64, key: Root, state: Root, seq: u64, which: u64) -> Result<(), String> {
    let moves = Moves::lamports(0);
    let salt = [seq, SALT, which, 0];
    let tx = tx_of(&salt, &[], std::iter::once(key));
    let digest = batch.leg_digest(&tx, &key, &state, &moves).ok_or("the directory's account")?;
    let nonce = batch.ledger().get(&key).and_then(|a| a.as_vk()).ok_or("the directory's account")?.nonce;
    let auth = Auth::Signed(key_of_generation(g).sign(nonce, &digest).ok_or("the directory's account is used up")?);
    batch.transaction(&Transaction { salt, legs: vec![StepLeg { key, commitment: state, moves, auth }], ..Transaction::default() }).map_err(|e| format!("{e:?}"))
}

/// What a batch published of what it changed.
#[derive(Debug, Default)]
pub struct Published {
    pub entries: Vec<SealedDirectoryEntry>,
    pub letters: Vec<Vec<u8>>,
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
    let entries = (0..r.u32()?).map(|_| SealedDirectoryEntry::from_bytes(&r.fixed::<SEALED_ENTRY_WIRE_BYTES>()?).ok()).collect::<Option<_>>()?;
    let letters = (0..r.u32()?).map(|_| Some(r.fixed::<ENVELOPE_BYTES>()?.to_vec())).collect::<Option<_>>()?;
    let pieces = (0..r.u32()?).map(|_| r.vec(MOST_PIECE)).collect::<Option<_>>()?;
    let doors = (0..r.u32()?).map(|_| crate::doors::Entry::from_bytes(r.slice(crate::doors::MOST_ENTRY)?)).collect::<Option<_>>()?;
    Some(Published { entries, letters, pieces, doors })
}

#[cfg(test)]
mod tests {
    use super::*;
    use panzk_zkvm::solana_squared::step::home_of;

    #[test]
    fn the_accounts_are_the_homes_of_their_keys() {
        let homes: Vec<String> = (0..GENERATIONS).map(|g| hex::encode(crate::book::address_of(&home_of(&key_of_generation(g).vk(), None, &FRESH, 0)))).collect();
        let written: Vec<String> = ledger::ACCOUNTS.iter().map(hex::encode).collect();
        assert_eq!(written, homes);
    }
}
