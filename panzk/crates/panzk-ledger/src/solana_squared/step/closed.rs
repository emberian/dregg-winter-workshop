// SPDX-License-Identifier: AGPL-3.0-or-later
//! A batch and the checks of what it claims, in one run (Lean `SolanaSquaredBook/Closed`).
//!
//! The step book leaves a digest of claims, and a receiver needs what shows each of them; L1 carries every claimed transaction out
//! ([`super::l1_claims`]). The [`closed_book`] has the step book's regions, a new entry, and a region that checks a claim: the entry runs the
//! step, walks the claims, and returns the step's outputs with zero where their digest was. So its proof is one of a batch without claims.
//! The statement has the step's form, and L1 checks it by its program for the step's proofs under another key.
//!
//! What it checks is an [`Order`]: a message its signer signed above, when it was posted ([`Batch::call`]), of one System transfer, or of one `Transfer` of the SPL Token
//! program by the owner of the account. The second is the program's deployed bytecode run, by proof (Lean `paid_is_execution`).
//!
//! And what a key says (Lean `Says`). The step's own region reads the one-time signature of a leg. Here are a leg under a key of several one-time keys, as many of
//! which sign as the key asks ([`key_of_several`]); the present key's consent to a change of key, by its signature or by those of its several ([`consent_of`] is what
//! they sign: the claim with the instance, [`seal`]); and a floor that is a list of the keys an account may have ([`KeyList`]), in which the next key is shown at its
//! place. And a leg under a key that is a program ([`program`]): the lane of that program runs it on the leg and on a message that stays here.
//! The extended Mosaic book returns a commitment to the ordered directory
//! edits. [`ClosedZk::verify_directory`] replays those native openings against
//! the receiver's Judge. Ordinary verification and L1 closure require zero.
//! [`Closed::of`] names the first claim that is of none of these; such a batch is settled with its claims.

use std::sync::OnceLock;

use dsig_binfield::{BinZkProfile, Destination};
use dsig_solana_wire::ledger_run::Crossing;

use super::claims::{Claim, EvItem, message_salt};
use super::keys::{Keys, Signature};
use super::l1::{L1Proof, Opening1};
use super::{Auth, Batch, FUEL, KEY_DEPTH, LIMIT, Ledger, Moves, Root, StepError, StepLeg, Transaction, ZERO, batch_statement, chain, chain_from, h, narrow, record, tx_of, wide};
use crate::sem_vm::{SemExecution, SemHidingPolicy, SemOutcome, SemProveOptions, SemTileCounts, SemVmError, SemVmProgram, SemVmZkProof, StateAbi};
use crate::bushel_host::digest50;
use crate::solana_slot::account_proof::AccountInfoSnapshot;
use crate::solana_slot::partial_zk::SPL_TOKEN_PROGRAM_ID;
use crate::solana_squared::atomic::book::Outcome;
use crate::solana_squared::atomic::panel;
use crate::solana_squared::evidence::{StepChain, step_account};
use crate::solana_squared::{Account, Digest, VkAccount};

#[path = "mosaic.rs"]
pub mod mosaic;
#[path = "closed_directory.rs"]
pub mod directory;

#[path = "closed_program.rs"]
pub mod program;
#[path = "custody.rs"]
pub mod custody;
#[path = "custody_room.rs"]
pub mod custody_room;
#[path = "custody_span.rs"]
pub mod custody_span;

use program::{Hint, Lane, ProgramKey};

const CLOSED_SEMSTATE: &[u8] = include_bytes!("../../../../panzk-zkvm/artifacts/sem_vm/solana_squared_closed_step.semstate");

/// The program, as Lean emits it.
pub fn closed_book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(CLOSED_SEMSTATE).expect("the emitted closed step book loads");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 4, nouts: 13 }));
        b
    })
}

/// Lean `feeW`.
pub const FEE: u64 = 5_000;
/// Lean `rEnd`, `rSent`, `rPaid`, `rConsent`, `rFloor`, `rLeg`, `rAgreed`; and `rProg`, the lane of the first program.
const END: u64 = 26;
const SENT: u64 = 27;
const PAID: u64 = 28;
const CONSENT: u64 = 29;
const LISTED: u64 = 30;
const LEG: u64 = 31;
const AGREED: u64 = 32;
const PROGRAM: u64 = 34;
/// Lean `listDepth`.
pub const LIST_DEPTH: usize = 10;
/// The words of the header that have where the claims' tape is and where the instance's opening: cell `9`.
const CLAIMS_AT: usize = 18;
const NAMES_AT: usize = 19;

/// A legacy message of one System transfer, which its payer signs alone (Lean `Sent`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Transfer {
    pub src: Root,
    pub dst: Root,
    /// What it has in place of a recent blockhash.
    pub life: Root,
    pub lamports: u64,
}

impl Transfer {
    /// Its bytes.
    pub fn message(&self) -> Vec<u8> {
        let mut m = vec![1, 0, 1, 3];
        [self.src, self.dst, ZERO, self.life].as_flattened().iter().for_each(|w| m.extend(w.to_le_bytes()));
        m.extend([1, 2, 2, 0, 1, 12, 2, 0, 0, 0]);
        m.extend(self.lamports.to_le_bytes());
        m
    }

    /// The transfer that `message` is, if it is one.
    pub fn read(message: &[u8]) -> Option<Self> {
        let w = |at: usize| Some(u64::from_le_bytes(message.get(at..at + 8)?.try_into().ok()?));
        let r = |at: usize| Some([w(at)?, w(at + 8)?, w(at + 16)?, w(at + 24)?]);
        let t = Transfer { src: r(4)?, dst: r(36)?, life: r(100)?, lamports: w(142)? };
        (t.message() == message).then_some(t)
    }
}

/// A legacy message of one `Transfer` of the Token program, which the owner of the first account pays for and signs alone (Lean `Paid`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TokenTransfer {
    pub payer: Root,
    pub src: Root,
    pub dst: Root,
    pub life: Root,
    pub amount: u64,
}

fn words_of(b: &[u8]) -> Vec<u64> {
    b.chunks(8).map(|c| c.iter().rev().fold(0, |w, b| w << 8 | u64::from(*b))).collect()
}

fn root_at(message: &[u8], at: usize) -> Option<Root> {
    words_of(message.get(at..at + 32)?).try_into().ok()
}

impl TokenTransfer {
    pub fn message(&self) -> Vec<u8> {
        let mut m = vec![1, 0, 1, 4];
        let program = words_of(&SPL_TOKEN_PROGRAM_ID).try_into().expect("32 bytes");
        [self.payer, self.src, self.dst, program, self.life].as_flattened().iter().for_each(|w| m.extend(w.to_le_bytes()));
        m.extend([1, 3, 3, 1, 2, 0, 9, 3]);
        m.extend(self.amount.to_le_bytes());
        m
    }

    pub fn read(message: &[u8]) -> Option<Self> {
        let amount = u64::from_le_bytes(message.get(172..180)?.try_into().ok()?);
        let t = TokenTransfer { payer: root_at(message, 4)?, src: root_at(message, 36)?, dst: root_at(message, 68)?, life: root_at(message, 132)?, amount };
        (t.message() == message).then_some(t)
    }
}

/// A message that an entry of the queue ordered, and for a transfer of tokens the two accounts as they were: the ledger has the digests of their data.
#[derive(Clone, Debug, Default)]
pub struct Order {
    pub message: Vec<u8>,
    pub accounts: Vec<AccountInfoSnapshot>,
}

/// What an instance's digest is made of ([`super::super::evidence::StepChain::instance`]): its identity above, and the digest of the configuration by which its
/// messages name it. A ledger whose instance names a checker of floors has another form, which the program does not open.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Opening {
    pub id: Digest,
    pub chain: Digest,
}

impl Opening {
    pub fn of(chain: &StepChain) -> Option<Self> {
        chain.floors.is_none().then_some(Opening { id: chain.id, chain: chain.solana? })
    }

    pub fn instance(&self) -> Root {
        super::instance_of(&digest50(b"solana-squared.step-solana/v1", &[&self.id, &self.chain]))
    }

    /// The lifetime of the message number `nonce` of this instance.
    pub fn life(&self, nonce: u64) -> Root {
        let [a, b, c, _] = super::short(&self.chain);
        [a, b, c, nonce]
    }

    pub(super) fn words(&self) -> Vec<u64> {
        [words_of(&self.id), words_of(&self.chain), words_of(super::step_book().book_digest())].concat()
    }
}

/// What the holder of a key signs of a claim that names no instance (Lean `sealOf`).
pub fn seal(claim: &Root, inst: &Root) -> Root {
    chain(&[*claim, *inst, [12, 0, 0, 0]])
}

/// The digest of a key of several before its tail: the chain of its members' keys from a block of its own, which has how many of them sign.
fn members_digest(threshold: u64, members: &[Root]) -> Root {
    chain_from([13, threshold, 0, 0], members)
}

/// The key of the one-time keys `members`, of which `threshold` sign (Lean `quorumKey`): `None` unless that is one or more and no more than there are, as no
/// such key says anything. A key that is in the list twice signs for two. Each signs with the number that is the account's count, as a key of one does: so a
/// member's keys are for one account of one instance, and of the generation in which the account has this key: the next is of the members' next keys.
///
/// A key of one is the root of a tree of [`KEY_DEPTH`] levels over one-time keys, and the program takes a digest for one wherever a path of that many levels
/// leads from it to a one-time key. So this digest ends in as many blocks of its own: no member's key is a subtree of it, and none signs for all (Lean
/// `several_is_not_one`).
pub fn key_of_several(threshold: u64, members: &[Root]) -> Option<Root> {
    (1..=members.len() as u64).contains(&threshold).then(|| chain_from(members_digest(threshold, members), &[[15, 0, 0, 0]; KEY_DEPTH]))
}

/// What the present key of the account at `key` signs for it to have the key `next`, as the ledger of `b` now is: with its one-time key for the account's nonce.
pub fn consent_of(b: &Batch, key: &Root, next: &Root) -> Option<Root> {
    let v = record(key, b.ledger().get(key)?)?;
    let claim = Claim::Consent { vk: v[1], key: *key, next: *next, nonce: v[2][1] };
    Some(seal(&claim.digest(&b.inst)?, &b.inst))
}

/// The keys that an account under a floor may have (Lean `listOf`): a tree of [`LIST_DEPTH`] levels over them.
#[derive(Clone, Debug)]
pub struct KeyList {
    levels: Vec<Vec<Root>>,
}

impl KeyList {
    /// `None` for more keys than the tree has places.
    pub fn new(keys: &[Root]) -> Option<Self> {
        if keys.len() > 1 << LIST_DEPTH {
            return None;
        }
        let mut level = keys.to_vec();
        level.resize(1 << LIST_DEPTH, ZERO);
        let mut levels = Vec::new();
        while level.len() > 1 {
            let next = level.chunks_exact(2).map(|c| h(c[0], c[1])).collect();
            levels.push(std::mem::replace(&mut level, next));
        }
        levels.push(level);
        Some(KeyList { levels })
    }

    /// The floor of an account that may have these keys and no other.
    pub fn floor(&self) -> Root {
        chain(&[self.levels[LIST_DEPTH][0], [14, 0, 0, 0]])
    }

    /// Where `key` is in the list, with the siblings there.
    pub fn shows(&self, key: &Root) -> Option<Shown> {
        let place = self.levels[0].iter().position(|k| k == key)?;
        let path = (0..LIST_DEPTH).map(|l| self.levels[l][(place >> l) ^ 1]).collect();
        Some(Shown::Listed { root: self.levels[LIST_DEPTH][0], place: place as u64, path })
    }
}

/// What shows a claim to the program.
#[derive(Clone, Debug)]
pub enum Shown {
    /// A proof of the registered venue relation and the private inputs for the closed book.
    Mosaic(Box<mosaic::Presentation>),
    /// Evidence of writes: the message that an entry of the queue ordered.
    Order(Order),
    /// A change of key: the one-time signature of the account's present key, of [`consent_of`].
    Signed(Signature),
    /// A leg or a change of key under a [`key_of_several`]: the threshold, and each member's key with its signature if it signs. As many sign as the threshold, and
    /// no more: the program counts down, and refuses one more.
    Several { threshold: u64, members: Vec<(Root, Option<Signature>)> },
    /// A floor that lists keys: the list's root, the key's place in it and the siblings there ([`KeyList::shows`]).
    Listed { root: Root, place: u64, path: Vec<Root> },
    /// A leg under a key that is a program: the key, the message the program takes the leg on, and the signatures it asks for.
    Program { key: ProgramKey, message: Vec<Root>, signatures: Vec<Signature> },
    /// The same, of a leg that the program refuses: what its lane would be told.
    #[cfg(test)]
    Told { key: ProgramKey, message: Vec<Root>, signatures: Vec<Signature> },
}

impl From<Order> for Shown {
    fn from(o: Order) -> Self {
        Shown::Order(o)
    }
}

/// The claims' tape as it is made: lanes, and the digests that their pointers are to.
#[derive(Default)]
struct Lanes {
    tape: Vec<u64>,
    far: Vec<Root>,
    refs: Vec<usize>,
    /// Cells kept after the digests, the words of the tape that point to them, and their own words that point to digests.
    cells: Vec<[u64; 2]>,
    to_cells: Vec<usize>,
    from_cells: Vec<(usize, usize)>,
}

impl Lanes {
    /// A word of the tape that points to digests kept after it.
    fn far(&mut self, l: &[Root]) {
        self.refs.push(self.tape.len());
        self.tape.push(self.far.len() as u64);
        self.far.extend(l);
    }

    fn signature(&mut self, s: &Signature) {
        self.far(&s.shown);
        self.far(&s.path);
    }

    /// The digest of the key before its tail, then a lane a member: its key, whether it signs and the signature's salt, and the signature.
    fn members(&mut self, threshold: u64, members: &[(Root, Option<Signature>)]) {
        self.tape.extend(members_digest(threshold, &members.iter().map(|m| m.0).collect::<Vec<_>>()));
        for (k, s) in members {
            self.tape.extend(k);
            match s {
                Some(s) => {
                    self.tape.extend([1, s.salt]);
                    self.signature(s);
                }
                None => self.tape.extend([0; 4]),
            }
        }
    }

    /// A cell kept after the digests, each of whose words is a number or points to digests.
    fn cell(&mut self, words: [Result<u64, &[Root]>; 2]) {
        let at = self.cells.len();
        let mut word = |(w, x): (usize, Result<u64, &[Root]>)| match x {
            Ok(n) => n,
            Err(l) => {
                self.from_cells.push((at, w));
                self.far.extend(l);
                (self.far.len() - l.len()) as u64
            }
        };
        let [a, b] = words;
        let cell = [word((0, a)), word((1, b))];
        self.cells.push(cell);
    }

    /// What the lane of a program reads of a leg: the table of its tapes, and its hints. The tape's two words point to them.
    fn program(&mut self, lane: &Lane) {
        self.to_cells.extend([self.tape.len(), self.tape.len() + 1]);
        self.tape.extend([self.cells.len() as u64, (self.cells.len() + lane.tapes.len()) as u64]);
        // A tape without words is where the next digest is kept, or the first of these cells: an address of the arena, which nothing is read from.
        lane.tapes.iter().for_each(|t| self.cell([Err(&t[..]), Ok(t.len() as u64)]));
        for hint in &lane.hints {
            match hint {
                Hint::Words(a, b) => self.cell([Ok(*a), Ok(*b)]),
                Hint::Signature(i) => self.cell([Err(&lane.signatures[*i].shown[..]), Err(&lane.signatures[*i].path[..])]),
            }
        }
    }

    /// The lane of a leg under the key `by`, which is a program, and what that lane reads.
    fn program_leg(&mut self, leg: &Claim, by: &ProgramKey, lane: &Lane) -> Option<()> {
        let Claim::Leg { tx, key, commitment, moves, before, vk, nonce, slot } = leg else { return None };
        let [lamports, asset, amount, _] = moves.words();
        self.tape.extend([&[PROGRAM + by.program as u64, 0, 0, 0][..], tx, key, commitment, &[lamports, asset, amount, by.asset], before, vk, &[*nonce, *slot]].concat());
        self.program(lane);
        Some(())
    }

    /// The lane of `claim`, which `shown` shows. `None` for a claim that the program does not check so.
    fn claim(&mut self, claim: &Claim, shown: &Shown, names: &Opening) -> Option<()> {
        match (claim, shown) {
            (Claim::Evidence { .. }, Shown::Order(o)) => self.tape.extend(sent(claim, &o.message, names).or_else(|| paid(claim, o, names))?),
            (Claim::Consent { vk, key, next, nonce }, Shown::Signed(s)) => {
                self.tape.extend([&[CONSENT, 0, 0, 0][..], vk, key, next, &[*nonce, s.salt]].concat());
                self.signature(s);
            }
            (Claim::Consent { vk, key, next, nonce }, Shown::Several { threshold, members }) if (1..=members.len() as u64).contains(threshold) => {
                self.tape.extend([&[AGREED, 0, 0, 0][..], vk, key, next, &[*nonce, 0, *threshold, members.len() as u64]].concat());
                self.members(*threshold, members);
            }
            (Claim::Leg { tx, key, commitment, moves, before, vk, nonce, slot }, Shown::Several { threshold, members }) if (1..=members.len() as u64).contains(threshold) => {
                let [lamports, asset, amount, _] = moves.words();
                let counts = [*nonce, *slot, *threshold, members.len() as u64];
                self.tape.extend([&[LEG, 0, 0, 0][..], tx, key, commitment, &[lamports, asset, amount, 0], before, vk, &counts].concat());
                self.members(*threshold, members);
            }
            #[cfg(test)]
            (Claim::Leg { before, commitment, moves, .. }, Shown::Told { key: by, message, signatures }) => {
                let lane = Lane::told(by, before, commitment, &claim.digest(&names.instance())?, moves, message, signatures, true)?;
                self.program_leg(claim, by, &lane)?;
            }
            (Claim::Leg { before, commitment, moves, vk, .. }, Shown::Program { key: by, message, signatures }) if by.vk() == Some(*vk) => {
                let lane = Lane::of(by, before, commitment, &claim.digest(&names.instance())?, moves, message, signatures)?;
                self.program_leg(claim, by, &lane)?;
            }
            (Claim::Floor { floor, vk }, Shown::Listed { root, place, path }) if path.len() == LIST_DEPTH => {
                self.tape.extend([&[LISTED, 0, 0, 0][..], floor, vk, root, &[*place]].concat());
                self.far(path);
                self.tape.extend([0, 0]);
            }
            _ => return None,
        }
        Some(())
    }
}

/// A batch whose every claim the program checks.
#[derive(Clone)]
pub struct Closed {
    mosaic: bool,
    batch: Batch,
    names: Opening,
    /// The claims' tape, for a batch whose own ends at a multiple of two cells; the digests it points to, which come after it; and its words that point.
    tape: Vec<u64>,
    far: Vec<Root>,
    refs: Vec<usize>,
    /// Cells after the digests, the words of the tape that point to them, and their words that point to digests.
    cells: Vec<[u64; 2]>,
    to_cells: Vec<usize>,
    from_cells: Vec<(usize, usize)>,
}

/// Lamports of an account of the System program without data.
fn wallet(a: &Account) -> Option<u64> {
    match a {
        Account::Svm { lamports, token: None, data } if narrow(data)? == super::EMPTY_DATA => Some(*lamports),
        _ => None,
    }
}

/// What the lane of `claim` reads, when it is the evidence of the message `message`.
fn sent(claim: &Claim, message: &[u8], names: &Opening) -> Option<Vec<u64>> {
    let t = Transfer::read(message)?;
    let Claim::Evidence { tx, slot, fee: FEE, items } = claim else { return None };
    let [EvItem::Posted, EvItem::Write { key: k, old: Some(a), new: a_ }, EvItem::Write { key: j, old: b, new: b_ }] = &items[..] else { return None };
    let (l, l_, m_) = (wallet(a)?, wallet(a_)?, wallet(b_)?);
    let m = b.as_ref().map_or(Some(0), wallet)?;
    let ran = names.life(t.life[3]) == t.life
        && *tx == tx_of(&message_salt(message), &[], [*k, *j].into_iter())
        && (*k, *j) == (t.src, t.dst)
        && l.checked_sub(FEE).and_then(|l| l.checked_sub(t.lamports)) == Some(l_)
        && m.checked_add(t.lamports) == Some(m_);
    ran.then(|| [&[SENT, 0, 0, 0][..], &t.src, &t.dst, &t.life, &[t.lamports, l, m, b.is_some() as u64, *slot, 0, 0, 0]].concat())
}

/// Tokens of one asset in an account, its lamports and the digest of its data.
fn tokens(a: &Account) -> Option<(u64, u64, u64, Root)> {
    match a {
        Account::Svm { lamports, token: Some((asset, n)), data } => Some((*lamports, *asset, *n, narrow(data)?)),
        _ => None,
    }
}

/// What the lane of a transfer of tokens reads.
fn paid(claim: &Claim, o: &Order, names: &Opening) -> Option<Vec<u64>> {
    let t = TokenTransfer::read(&o.message)?;
    let Claim::Evidence { tx, slot, fee: FEE, items } = claim else { return None };
    let [EvItem::Posted, EvItem::Write { key: p, old: Some(l), new: l_ }, EvItem::Write { key: k, old: Some(a), new: a_ }, EvItem::Write { key: j, old: Some(b), new: b_ }] = &items[..]
    else {
        return None;
    };
    let (l, l_, a, a_, b, b_) = (wallet(l)?, wallet(l_)?, tokens(a)?, tokens(a_)?, tokens(b)?, tokens(b_)?);
    // The data the digests are of.
    let data = |k: &Root, was: (u64, u64, u64, Root)| {
        let s = o.accounts.iter().find(|s| s.pubkey[..] == wide(k)[..32])?;
        (tokens(&step_account(s).ok()?) == Some(was)).then(|| words_of(&s.data))
    };
    let (own, other) = (data(k, a)?, data(j, b)?);
    let ran = names.life(t.life[3]) == t.life
        && *tx == tx_of(&message_salt(&o.message), &[], [*p, *k, *j].into_iter())
        && (*p, *k, *j) == (t.payer, t.src, t.dst)
        && own[4..8] == t.payer
        && own[..4] == other[..4]
        && l.checked_sub(FEE) == Some(l_)
        && a.2.checked_sub(t.amount).map(|n| (a.0, a.1, n, a.3)) == Some(a_)
        && b.2.checked_add(t.amount).map(|n| (b.0, b.1, n, b.3)) == Some(b_);
    let amounts = [t.amount, l, a.2, a.0, b.2, b.0, *slot, 0];
    ran.then(|| [&[PAID, 0, 0, 0][..], &t.payer, &t.src, &t.dst, &t.life, &amounts, &own[..4], &own[9..], &other[4..8], &other[9..]].concat())
}

impl Closed {
    /// `orders` has the message of each claim of `batch`, and `names` opens its instance.
    pub fn new(batch: Batch, names: Opening, orders: &[Order]) -> Result<Self, String> {
        Self::of(batch, names, &orders.iter().cloned().map(Shown::Order).collect::<Vec<_>>())
    }

    /// `shown` has what shows each claim of `batch`, and `names` opens its instance.
    pub fn of(batch: Batch, names: Opening, shown: &[Shown]) -> Result<Self, String> {
        if names.instance() != batch.inst {
            return Err("a batch of another instance".into());
        }
        if batch.claims.len() != shown.len() {
            return Err(format!("{} shown of {} claims", shown.len(), batch.claims.len()));
        }
        let mut lanes = Lanes::default();
        for (i, (c, s)) in batch.claims.iter().zip(shown).enumerate() {
            if let Shown::Mosaic(presentation) = s {
                presentation.append(&batch.inst, c, &mut lanes.tape).map_err(|e| format!("claim {i}: {e}"))?;
                continue;
            }
            let what = "a transfer that the queue ordered, a leg or a change of key that the key says, a leg that the program its key is takes, or a key that the floor lists";
            lanes.claim(c, s, &names).ok_or_else(|| format!("claim {i} is not one that the program checks: {what}"))?;
        }
        lanes.tape.extend([END, 0, 0, 0]);
        let Lanes { tape, far, refs, cells, to_cells, from_cells } = lanes;
        let mosaic = shown.iter().any(|s| matches!(s, Shown::Mosaic(_)));
        Ok(Closed { mosaic, batch, names, tape, far, refs, cells, to_cells, from_cells })
    }

    pub fn ledger(&self) -> &Ledger {
        self.batch.ledger()
    }

    pub fn batch(&self) -> &Batch {
        &self.batch
    }

    /// The book whose key and activation counts this batch needs for L1.
    pub fn program(&self) -> &'static SemVmProgram {
        if self.mosaic { mosaic::book() } else { closed_book() }
    }

    fn arena(&self) -> Vec<u64> {
        self.arena_with(&[])
    }

    /// The arena, with the words `after` in the cells that follow the instance's opening ([`custody`]).
    fn arena_with(&self, after: &[u64]) -> Vec<u64> {
        let mut a = self.batch.arena();
        a.resize(a.len().next_multiple_of(4), 0);
        a[NAMES_AT] = a.len() as u64 / 2;
        a.extend(self.names.words());
        a.extend(after);
        // The claims' lanes begin at an even cell.
        a.resize(a.len().next_multiple_of(4), 0);
        a[CLAIMS_AT] = a.len() as u64 / 2;
        let at = a.len();
        a.extend(&self.tape);
        // Digests are pairs of cells from an even one: the tape is whole lanes, of four words each. The cells come after them.
        let far = a.len() as u64 / 2;
        let cells = far + 2 * self.far.len() as u64;
        self.refs.iter().for_each(|i| a[at + i] = far + 2 * a[at + i]);
        self.to_cells.iter().for_each(|i| a[at + i] += cells);
        a.extend(self.far.as_flattened());
        let mut kept = self.cells.clone();
        self.from_cells.iter().for_each(|(i, w)| kept[*i][*w] = far + 2 * kept[*i][*w]);
        a.extend(kept.as_flattened());
        a
    }

    fn execute(&self, arena: Vec<u64>) -> Result<SemExecution, StepError> {
        let exec = self.program().execute_with_args(0, 0, 0, &self.batch.inst, FUEL, self.batch.pre, arena)?;
        if exec.statement.outcome != SemOutcome::Ok {
            return Err(StepError::Refused);
        }
        Ok(exec)
    }

    /// Run with no outside receipts. Directory edits use [`Self::run_directory`].
    pub fn run(&self) -> Result<SemExecution, StepError> {
        self.run_checked(ZERO)
    }

    /// The public output must name exactly the checks the receiver performed.
    pub fn run_directory(&self, checks: &directory::Checks<'_, impl directory::Judge>) -> Result<SemExecution, StepError> {
        self.run_checked(checks.digest(&self.batch.inst).map_err(|_| StepError::Refused)?)
    }

    fn run_checked(&self, expected: Root) -> Result<SemExecution, StepError> {
        let exec = self.execute(self.arena())?;
        if exec.statement.settled_root != self.batch.ledger.root() {
            return Err(StepError::Shape("a ledger that is not the one the program leaves"));
        }
        if exec.statement.outs[1..5] != expected {
            return Err(StepError::Shape("wrong or missing directory openings"));
        }
        Ok(exec)
    }

    /// Close the batch with a hiding proof for whoever holds the ledger's root before, and the ledger after it. The proof names no claim, and what showed each
    /// of them stays with its maker: the messages, the keys and their signatures.
    pub fn prove(self, profile: BinZkProfile, entropy: [u8; 32]) -> Result<(ClosedZk, Ledger), StepError> {
        self.prove_checked(profile, entropy, ZERO)
    }

    /// A receipt-bearing proof. Supply the same openings in claim order to
    /// [`ClosedZk::verify_directory`]. The plain verifier only accepts zero.
    pub fn prove_directory(self, profile: BinZkProfile, entropy: [u8; 32],
        checks: &directory::Checks<'_, impl directory::Judge>) -> Result<(ClosedZk, Ledger), StepError> {
        let expected = checks.digest(&self.batch.inst).map_err(|_| StepError::Refused)?;
        self.prove_checked(profile, entropy, expected)
    }

    fn prove_checked(self, profile: BinZkProfile, entropy: [u8; 32], expected: Root) -> Result<(ClosedZk, Ledger), StepError> {
        let exec = self.run_checked(expected)?;
        let s = &exec.statement;
        let proof = self.program().prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(profile, Destination::Offchain), entropy))?;
        Ok((ClosedZk { mosaic: self.mosaic, post: s.settled_root, acts: s.outs[0], ret0: s.ret0, fuel_out: s.fuel_out, proof }, self.batch.ledger))
    }

    /// Close the batch with a proof for L1 in a room of the counts `room`, and the ledger after it. The proof names no claim.
    pub fn prove_l1(self, opening: Opening1, room: &SemTileCounts, entropy: [u8; 32]) -> Result<(L1Proof, Ledger), StepError> {
        Ok((L1Proof::of(self.program(), self.run()?, opening, room, entropy)?, self.batch.ledger))
    }
}

/// A closed batch, proved ([`Closed::prove`]).
#[derive(Clone, Debug)]
pub struct ClosedZk {
    /// Select one of the two fixed book keys.
    pub mosaic: bool,
    /// The ledger's root after.
    pub post: Root,
    /// How many actions it has.
    pub acts: u64,
    pub ret0: u64,
    pub fuel_out: u64,
    pub proof: SemVmZkProof,
}

impl ClosedZk {
    /// Check that a batch of the instance `inst` takes the ledger under `pre` to one under `self.post`, taking in `deposits` and paying `exits`, in order.
    /// The base book has Lean theorem `closed_settles`. The venue extension also checks the registered SLBC rows.
    pub fn verify(&self, inst: &Root, pre: &Root, deposits: &[Crossing], exits: &[Crossing], profile: BinZkProfile) -> Result<(), SemVmError> {
        self.verify_checked(inst, pre, deposits, exits, profile, ZERO)
    }

    /// The account and certificate verifier are chosen by the receiver.
    /// Rebuild the public digest without trusting any result from the sender.
    pub fn verify_directory(&self, inst: &Root, pre: &Root, deposits: &[Crossing], exits: &[Crossing],
        profile: BinZkProfile, checks: &directory::Checks<'_, impl directory::Judge>) -> Result<(), SemVmError> {
        let expected = checks.digest(inst).map_err(SemVmError::InvalidStatement)?;
        self.verify_checked(inst, pre, deposits, exits, profile, expected)
    }

    fn verify_checked(&self, inst: &Root, pre: &Root, deposits: &[Crossing], exits: &[Crossing],
        profile: BinZkProfile, expected: Root) -> Result<(), SemVmError> {
        if deposits.iter().chain(exits).any(|x| x.lamports() >= LIMIT) {
            return Err(SemVmError::InvalidStatement("an amount the program does not take".into()));
        }
        let st = batch_statement(inst, pre, &self.post, self.acts, &expected, [deposits, exits], [super::FUEL, self.ret0, self.fuel_out]);
        let program = if self.mosaic { mosaic::book() } else { closed_book() };
        program.verify(&st, &self.proof, &SemHidingPolicy::new(profile, Destination::Offchain))
    }
}

/// How many items of each kind a room of closed batches has.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Room {
    pub ticks: usize,
    /// Deposits to Solana accounts and free addresses, and to accounts of keys.
    pub credits: usize,
    pub deposits: usize,
    /// Deposits to an address that shares the first digit of its place with an account ([`super::l1::Room`]). A room without would leave a vault an entry that its proofs cannot take in.
    pub shared: usize,
    /// Orders of lamports, and of tokens.
    pub lamports: usize,
    pub tokens: usize,
    pub registers: usize,
    /// Entries of tokens of a registered mint above, which stay with an account, and exits of such tokens, in the first transaction.
    pub brings: usize,
    pub sends: usize,
    /// Fees drawn for whoever settles ([`super::Batch::draw`]). A batch needs one at most.
    pub draws: usize,
    /// Transactions of legs, and their exits.
    pub transactions: usize,
    pub exits: usize,
    /// Legs of all transactions together, each of which has one or more: under keys of one, and under keys of several.
    pub legs: usize,
    pub several: usize,
    /// Changes of key that a key of one signs, and that a key of several agrees to; and how many of them are under a floor.
    pub signed: usize,
    pub agreed: usize,
    pub floors: usize,
    /// Members of a key of several, and how many of them sign. What counts is all the members, and all the signatures, that the batch shows.
    pub members: usize,
    pub signers: usize,
    /// Legs by which a panel of arbiters has an account pay ([`crate::solana_squared::atomic::panel`]). Each is in a transaction of its own, with a leg under a key of one.
    pub panels: usize,
}

const NONE: Room = Room {
    ticks: 0, credits: 0, deposits: 0, shared: 0, lamports: 0, tokens: 0, registers: 0, brings: 0, sends: 0, draws: 0, transactions: 0, exits: 0, legs: 0, several: 0, signed: 0, agreed: 0, floors: 0, members: 0, signers: 0,
    panels: 0,
};

/// The rooms, by the names of the directories that their shapes and programs are in, beside the batches'. Each kind of item a room has costs every check in it, so
/// `closed` is for orders alone. `keyed` has every kind of claim that the program checks, so a batch may have orders and claims of keys, and it has every region that
/// `closed` has: the rows of its circuits serve both ([`super::l1::Programs`]). `panel` is for the accounts that a panel of arbiters lets go, whose lane is a wide circuit, and has rows of its own.
pub const ROOMS: [(&str, Room); 3] = [
    ("closed", Room { ticks: 4, credits: 8, shared: 4, lamports: 8, tokens: 8, ..NONE }),
    ("keyed", Room {
        ticks: 4, credits: 4, deposits: 4, shared: 4, lamports: 4, tokens: 4, registers: 4, transactions: 4, exits: 4, legs: 4, several: 4, signed: 2, agreed: 2, floors: 4, members: 5,
        signers: 3, ..NONE
    }),
    ("panel", Room { ticks: 4, credits: 4, deposits: 4, shared: 4, registers: 2, panels: 2, ..NONE }),
];

impl Room {
    /// A batch that fills it.
    fn full(&self) -> Result<Closed, StepError> {
        let names = Opening { id: [1; 50], chain: [2; 50] };
        let (b, shown) = self.fill(&names, &mut |b, to, n, mint| match mint {
            None => b.deposit(to, n),
            Some((mint, decimals)) => b.tokens(to, n, to, mint, decimals).map(drop),
        })?;
        Closed::of(b, names, &shown).map_err(|_| StepError::Shape("a room"))
    }

    /// The actions of a batch of the instance `names` opens that fills it, and what shows their claims. `enter` takes in an entry: for whom, how many
    /// lamports, or tokens of which mint above and with which decimals ([`custody_room`] makes a record of it).
    fn fill(&self, names: &Opening, enter: &mut dyn FnMut(&mut Batch, Root, u64, Option<(Root, u8)>) -> Result<(), StepError>) -> Result<(Batch, Vec<Shown>), StepError> {
        // The payer, whose account at 1 has tokens of the mint 3, as another's at 2 has.
        let (payer, mint) = ([1 << 20, 0, 0, 0], [3, 0, 0, 0]);
        let accounts = [([1 << 21, 0, 0, 0], payer), ([1 << 22, 0, 0, 0], [9, 0, 0, 0])].map(|(k, owner)| token_account(&k, &mint, &owner, 1, 1_000));
        let mut genesis = accounts.iter().map(|a| Ok((root_at(&a.pubkey, 0).expect("32 bytes"), empty(step_account(a).map_err(|_| StepError::Shape("a token account"))?)))).collect::<Result<Vec<_>, StepError>>()?;
        // An account for each leg, and one for each change of key: whether its key is of several. Every member has the same key, which signs once for each.
        let (legs, changes) = (self.several + self.legs, self.agreed + self.signed);
        if legs < self.transactions || changes < self.floors {
            return Err(StepError::Shape("a transaction without a leg, or a floor without a change of key"));
        }
        let of_several: Vec<bool> = [(true, self.several), (false, self.legs), (true, self.agreed), (false, self.signed)].iter().flat_map(|(s, n)| vec![*s; *n]).collect();
        let holder = |i: usize| -> Root { [1 << 24 | i as u64, 0, 0, 0] };
        let (keys, next, threshold) = (Keys::sizing(), [5; 4], self.signers as u64);
        let list = KeyList::new(&[next]).expect("a list of one key");
        for (i, several) in of_several.iter().enumerate() {
            let vk = if *several { key_of_several(threshold, &vec![keys.vk(); self.members]).ok_or(StepError::Shape("a key of several"))? } else { keys.vk() };
            let floor = (legs..legs + self.floors).contains(&i).then(|| wide(&list.floor()));
            genesis.push((holder(i), Account::Vk(VkAccount { vk: wide(&vk), floor, commitment: wide(&ZERO), port: Vec::new(), nonce: 0 })));
        }
        let sign = |m: &Root| keys.sign_change(0, m).expect("the first of its nonces");
        let agree = |m: &Root| Shown::Several { threshold, members: (0..self.members).map(|i| (keys.vk(), (i < self.signers).then(|| sign(m)))).collect() };

        let (one, other) = super::l1::SHARING;
        // In the panel room the first escrow itself shares the path split by the deposit.
        let nested_panel = self.shared > 0 && self.panels > 0;
        genesis.extend((self.shared > 0 && !nested_panel).then(|| (one, super::account(&keys.vk(), &ZERO))));

        // An account that a panel lets go, for each such leg, and one that it pays, whose holder has the same keys.
        let escrow = |i: usize| if i == 0 && nested_panel { one } else { [1 << 25 | i as u64, 0, 0, 0] };
        let payee = |i: usize| [1 << 26 | i as u64, 0, 0, 0];
        let trees: Vec<Keys> = (0..if self.panels > 0 { panel::SEATS as u8 } else { 0 }).map(|i| Keys::new([32 + i; 32])).collect();
        let sealers = panel::Sealers { answers: panel::SEATS as u64, trees: trees.iter().map(Keys::vk).collect() };
        let terms = panel::PanelTerms { root: sealers.root(), step: [6; 4], payee: keys.vk(), payer: keys.vk(), lamports: 0, asset: 0, amount: 0 };
        for i in 0..self.panels {
            genesis.extend([(escrow(i), super::account(&terms.vk(), &panel::OPEN)), (payee(i), super::account(&keys.vk(), &ZERO))]);
        }

        // The mint above whose tokens stay here.
        let above = ([6, 0, 0, 0], 6);
        let bridged: &[(Root, u8)] = if self.brings > 0 { &[above] } else { &[] };
        let mut b = Batch::new(names.instance(), &Ledger::genesis_of(genesis, &[next], &[], bridged)?);
        (0..self.ticks).for_each(|_| b.tick());
        let [src, dst] = accounts.each_ref().map(|a| root_at(&a.pubkey, 0).expect("32 bytes"));
        [src, dst].into_iter().take(self.credits).chain((2..self.credits).map(|_| payer)).try_for_each(|k| enter(&mut b, k, 1, None))?;
        let funded = if of_several.is_empty() { payee(0) } else { holder(0) };
        (0..self.deposits).try_for_each(|_| enter(&mut b, funded, self.exits as u64, None))?;
        (0..self.brings).try_for_each(|_| enter(&mut b, funded, self.sends.max(1) as u64, Some(above)))?;
        (0..self.draws).try_for_each(|_| b.draw(0))?;
        (0..self.shared).try_for_each(|_| b.deposit(other, 1))?;
        (0..self.registers as u64).try_for_each(|i| b.register([1 << 20 | i, 1, 0, 0]))?;
        let mut shown = Vec::new();
        for i in 0..self.lamports as u64 {
            let t = Transfer { src: payer, dst: [1 << 23 | i, 0, 0, 0], life: names.life(i), lamports: 1 };
            order(&mut b, &t, FEE + 1)?;
            shown.push(Shown::Order(Order { message: t.message(), accounts: vec![] }));
        }
        for i in 0..self.tokens as u64 {
            let t = TokenTransfer { payer, src, dst, life: names.life(1 << 32 | i), amount: 1 };
            order_tokens(&mut b, &t, FEE)?;
            let accounts = vec![token_account(&src, &mint, &payer, 1, 1_000 - i), token_account(&dst, &mint, &[9, 0, 0, 0], 1, 1_000 + i)];
            shown.push(Shown::Order(Order { message: t.message(), accounts }));
        }
        for t in 0..self.transactions {
            // The first pays every exit, with what was deposited for its first leg.
            let first = |n: usize| if t == 0 { n } else { 0 };
            let up = Crossing::token_back(payer, 1, above.1, above.0);
            let (salt, exits) = ([t as u64, 2, 0, 0], [vec![Crossing::value(payer, 1); first(self.exits)], vec![up; first(self.sends)]].concat());
            let mine: Vec<usize> = (t..legs).step_by(self.transactions).collect();
            let tx = tx_of(&salt, &exits, mine.iter().map(|i| holder(*i)));
            let mut made = Vec::new();
            for i in mine {
                let mut moves = Moves::lamports(if i == 0 { -(self.exits as i64) } else { 0 });
                if i == 0 && self.sends > 0 {
                    (moves.asset, moves.amount) = (super::l1_asset(&above.0, above.1), -(self.sends as i64));
                }
                let m = b.leg_digest(&tx, &holder(i), &ZERO, &moves).ok_or(StepError::NoAccount)?;
                let auth = if of_several[i] { Auth::Claimed } else { Auth::Signed(sign(&m)) };
                shown.extend(of_several[i].then(|| agree(&m)));
                made.push(StepLeg { key: holder(i), commitment: ZERO, moves, auth });
            }
            b.transaction(&Transaction { salt, legs: made, exits, ..Transaction::default() })?;
        }
        for i in 0..self.panels {
            let salt = [i as u64, 3, 0, 0];
            let (tx, none) = (tx_of(&salt, &[], [escrow(i), payee(i)].into_iter()), Moves::lamports(0));
            let digest = |b: &Batch, k: Root, to: &Root| b.leg_digest(&tx, &k, to, &none).ok_or(StepError::NoAccount);
            let outcome = Outcome::Commit;
            let seals = trees.iter().enumerate().map(|(i, k)| (i as u32, k.sign(0, &panel::sealed(&terms.step, 0, outcome, i as u32)).expect("the first of its keys"))).collect();
            let certificate = panel::Certificate { sealers: sealers.clone(), view: 0, outcome, seals };
            let action = panel::PanelMove::Take { certificate, signature: sign(&digest(&b, escrow(i), &panel::DONE)?) };
            shown.push(Shown::from(&panel::PanelLeg { terms, action }));
            let other = sign(&digest(&b, payee(i), &ZERO)?);
            let legs = vec![
                StepLeg { key: escrow(i), commitment: panel::DONE, moves: none, auth: Auth::Claimed },
                StepLeg { key: payee(i), commitment: ZERO, moves: none, auth: Auth::Signed(other) },
            ];
            b.transaction(&Transaction { salt, legs, ..Transaction::default() })?;
        }
        for i in legs..legs + changes {
            let m = consent_of(&b, &holder(i), &next).ok_or(StepError::NoAccount)?;
            b.upgrade(holder(i), next, Auth::Claimed)?;
            shown.push(if of_several[i] { agree(&m) } else { Shown::Signed(sign(&m)) });
            shown.extend((i < legs + self.floors).then(|| list.shows(&next).expect("the key it lists")));
        }
        Ok((b, shown))
    }

    /// The counts of every proof in this room.
    pub fn counts(&self) -> Result<SemTileCounts, StepError> {
        static COUNTS: [OnceLock<Result<SemTileCounts, StepError>>; ROOMS.len()] = [const { OnceLock::new() }; ROOMS.len()];
        super::l1::room_counts(self, &ROOMS, &COUNTS, || super::l1::counts_with_splits(&self.full()?.run()?, self.shared))
    }

    /// What `ssq-l1-emit` reads of the room ([`super::l1::Room::shape_files`]).
    pub fn shape_files(&self) -> Result<Vec<(&'static str, String)>, StepError> {
        let exec = self.full()?.run()?;
        let counts = super::l1::counts_with_splits(&exec, self.shared)?;
        super::l1::shape_files_of_run(closed_book(), exec, &counts)
    }
}

/// An account of the Token program at `key`: initialized, of `mint`, with `amount` for `owner`, and with no delegate.
fn token_account(key: &Root, mint: &Root, owner: &Root, lamports: u64, amount: u64) -> AccountInfoSnapshot {
    let b = |r: &Root| -> [u8; 32] { wide(r)[..32].try_into().expect("32 bytes") };
    let mut data = [&b(mint)[..], &b(owner), &amount.to_le_bytes(), &[0; 93]].concat();
    data[108] = 1;
    AccountInfoSnapshot { pubkey: b(key), lamports, owner: SPL_TOKEN_PROGRAM_ID, executable: false, data }
}

/// The account without its lamports, as a ledger begins with it.
fn empty(mut a: Account) -> Account {
    if let Account::Svm { lamports, .. } = &mut a {
        *lamports = 0;
    }
    a
}

/// Take in the entry of the queue that ordered `t` with `with` lamports for its payer, and run it.
pub fn order_tokens(b: &mut Batch, t: &TokenTransfer, with: u64) -> Result<(), StepError> {
    let shape = StepError::Shape("a transfer of tokens that does not run");
    let left = b.ledger().get(&t.payer).map_or(Some(0), wallet).and_then(|l| l.checked_add(with)?.checked_sub(FEE));
    let moved = |k: &Root, f: &dyn Fn(u64) -> Option<u64>| match b.ledger().get(k) {
        Some(Account::Svm { lamports, token: Some((a, n)), data }) => f(*n).map(|n| Account::Svm { lamports: *lamports, token: Some((*a, n)), data: *data }),
        _ => None,
    };
    let (from, to) = (moved(&t.src, &|n| n.checked_sub(t.amount)), moved(&t.dst, &|n| n.checked_add(t.amount)));
    let (Some(left), Some(from), Some(to)) = (left, from, to) else { return Err(shape) };
    let left = Account::Svm { lamports: left, token: None, data: wide(&super::EMPTY_DATA) };
    let writes = vec![(t.payer, left), (t.src, from), (t.dst, to)];
    b.call(t.payer, with, t.payer, &Transaction { salt: message_salt(&t.message()), writes, fee: FEE, ..Default::default() })
}

/// Take in the entry of the queue that ordered `t` with `with` lamports for its payer, and run it.
pub fn order(b: &mut Batch, t: &Transfer, with: u64) -> Result<(), StepError> {
    let lamports = |k: &Root| b.ledger().get(k).map_or(Some(0), wallet).ok_or(StepError::Shape("an account that is not a wallet"));
    let short = StepError::Shape("a payer without what it sends");
    let left = lamports(&t.src)?.checked_add(with).and_then(|l| l.checked_sub(FEE.checked_add(t.lamports)?)).ok_or(short)?;
    let more = lamports(&t.dst)?.checked_add(t.lamports).ok_or(StepError::Shape("an amount"))?;
    let of = |n| Account::Svm { lamports: n, token: None, data: wide(&super::EMPTY_DATA) };
    let writes = vec![(t.src, of(left)), (t.dst, of(more))];
    b.call(t.src, with, t.src, &Transaction { salt: message_salt(&t.message()), writes, fee: FEE, ..Default::default() })
}

#[cfg(test)]
#[path = "closed_tests.rs"]
pub(super) mod tests;
