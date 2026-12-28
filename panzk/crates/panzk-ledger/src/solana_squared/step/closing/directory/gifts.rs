// SPDX-License-Identifier: AGPL-3.0-or-later
//! The gifts that the directory's account holds for people who have not joined. Lean `GiftBoard`, `SolanaSquaredGiftLeg`.
//!
//! [`Gifts`] is the board with the leaves that its prover needs. [`GiftLeg`] is one act on it as a leg of the account, checked by the
//! same program that the batch's proof holds: `gift_lock`, `gift_approve`, `gift_graduate`, `gift_refund`. The board's root and the lamports
//! held are in [`DirectoryMeta`], and so in the account's commitment.

use std::collections::BTreeMap;
use std::sync::{Arc, OnceLock};

use dsig_field::keccak::Digest as Digest50;

use super::{Binding, DirectoryMeta, Frame, Pins, Request, WebOpening, commit_d50, web_due};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::solana_squared::oblivious_directory_account::{Mode, Registration};
use crate::solana_squared::NATIVE;
use crate::solana_squared::shielded_note::{Hash, hash32, note_asset, words};
use dreggference_wire::pool5::DrgPool5Note;
use crate::solana_squared::step::{
    FUEL, Moves, Root, StepError, ZERO, chain, h, tx_of,
    last_wire::{LastOpening, LastWireProof},
};
use crate::verifier_machine::Descriptor;

mod terms;
pub mod delivery;
pub use terms::*;

/// A lock bounds the incoming value and the sum *before* the addition (Lean `Act.Moves`).
pub const LIMIT: u64 = 1 << 62;

fn empty() -> &'static [Root; LEVELS + 1] {
    static ROOTS: OnceLock<[Root; LEVELS + 1]> = OnceLock::new();
    ROOTS.get_or_init(|| {
        let mut a = [ZERO; LEVELS + 1];
        for i in 0..LEVELS {
            a[i + 1] = h(a[i], a[i]);
        }
        a
    })
}

/// The salt of a payment that makes the one note `note` (`shielded_note::shield_salt`).
pub fn pay_salt(note: &Root, nonce: u64) -> Root {
    let note: Hash = std::array::from_fn(|i| note[i / 8].to_le_bytes()[i % 8]);
    words(&hash32(b"solana-squared.shield/v1", &[&note, &nonce.to_le_bytes()]))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Act {
    Lock(Terms),
    Approve(Terms, Payee),
    Graduate(Terms, Payee),
    Refund(Terms),
}

impl Act {
    pub fn terms(&self) -> &Terms {
        match self {
            Act::Lock(t) | Act::Approve(t, _) | Act::Graduate(t, _) | Act::Refund(t) => t,
        }
    }

    fn leaves(&self) -> (Root, Root) {
        match self {
            Act::Lock(t) => (ZERO, t.open_leaf()),
            Act::Approve(t, p) => (t.open_leaf(), t.approved_leaf(p)),
            Act::Graduate(t, p) => (t.approved_leaf(p), t.closed_leaf()),
            Act::Refund(t) => (t.open_leaf(), t.closed_leaf()),
        }
    }

    /// The lamports that the account gains.
    pub fn gain(&self) -> i64 {
        match self {
            Act::Lock(t) => t.value as i64,
            Act::Approve(..) => 0,
            Act::Graduate(t, _) | Act::Refund(t) => -(t.value as i64),
        }
    }

    /// The note that the act pays.
    pub fn pays(&self) -> Option<Root> {
        match self {
            Act::Lock(_) | Act::Approve(..) => None,
            Act::Graduate(_, p) => Some(p.note),
            Act::Refund(t) => Some(t.back),
        }
    }

    /// The transaction that this act has to be in, with `payer` for a lock. An approval may be in any.
    pub fn tx(&self, account: Root, nonce: u64, payer: Root) -> Option<Root> {
        match self {
            Act::Lock(t) => Some(tx_of(&t.open_leaf(), &[], [payer, account].into_iter())),
            Act::Approve(..) => None,
            Act::Graduate(t, _) | Act::Refund(t) => Some(tx_of(&pay_salt(&self.pays()?, nonce), &[], [account, t.notes].into_iter())),
        }
    }

    fn kind(&self) -> usize {
        match self {
            Act::Lock(_) => 0,
            Act::Approve(..) => 1,
            Act::Graduate(..) => 2,
            Act::Refund(_) => 3,
        }
    }
}

/// The shapes of the four programs in the account's key, after the directory's, the doors' and the studio's.
pub const GIFT_SHAPE_NAMES: [&str; 4] = ["gift_lock", "gift_approve", "gift_graduate", "gift_refund"];

#[derive(Clone)]
struct Node {
    digest: Root,
    kids: [Option<Arc<Node>>; 2],
}

/// A gift that is held.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Held {
    pub terms: Terms,
    pub payee: Option<Payee>,
}

/// The board, and the gifts that it holds by their ids. A closed leaf stays.
#[derive(Clone, Default)]
pub struct Gifts {
    top: Option<Arc<Node>>,
    held: u64,
    gifts: BTreeMap<Root, Held>,
}

impl Gifts {
    pub fn root(&self) -> Root {
        self.top.as_ref().map_or(empty()[LEVELS], |n| n.digest)
    }

    /// The lamports held, which are the sum of the values of [`Self::all`].
    pub fn held(&self) -> u64 {
        self.held
    }

    pub fn get(&self, id: &Root) -> Option<&Held> {
        self.gifts.get(id)
    }

    pub fn all(&self) -> impl Iterator<Item = (&Root, &Held)> {
        self.gifts.iter()
    }

    /// The siblings of the gift `id` from its leaf up, without the empty ones ([`board_root`]).
    pub fn path(&self, id: &Root) -> Option<[Option<Root>; LEVELS]> {
        let at = self.gifts.get(id)?.terms.place();
        let (mut n, mut path) = (self.top.as_ref()?, [None; LEVELS]);
        for level in (0..LEVELS).rev() {
            let side = (at >> level & 1) as usize;
            path[level] = n.kids[side ^ 1].as_ref().map(|s| s.digest);
            n = n.kids[side].as_ref()?;
        }
        Some(path)
    }

    fn leaf(&self, at: u64) -> Root {
        let mut n = self.top.as_ref();
        for level in (0..LEVELS).rev() {
            n = n.and_then(|n| n.kids[(at >> level & 1) as usize].as_ref());
        }
        n.map_or(ZERO, |n| n.digest)
    }

    /// The siblings of `at`, from the leaf up, and the tree with `value` there.
    fn put(node: Option<&Arc<Node>>, level: usize, at: u64, value: Root, path: &mut [Root; LEVELS]) -> Arc<Node> {
        if level == 0 {
            return Arc::new(Node { digest: value, kids: [None, None] });
        }
        let level = level - 1;
        let side = (at >> level & 1) as usize;
        let mut kids = node.map_or([None, None], |n| n.kids.clone());
        let next = Self::put(kids[side].as_ref(), level, at, value, path);
        let of = |k: &Option<Arc<Node>>| k.as_ref().map_or(empty()[level], |n| n.digest);
        path[level] = of(&kids[side ^ 1]);
        kids[side] = Some(next);
        Arc::new(Node { digest: h(of(&kids[0]), of(&kids[1])), kids })
    }

    /// The board after `act` in the slot `slot`, and the path of its leaf. These are the program's rules, so that a refusal has a reason.
    pub fn after(&self, act: &Act, slot: u64) -> Result<(Self, Box<[Root; LEVELS]>), &'static str> {
        let t = act.terms();
        let (prior, next) = act.leaves();
        if self.leaf(t.place()) != prior {
            return Err(match act {
                Act::Lock(_) => "a gift with this id is or was on the board",
                Act::Approve(..) => "no open gift of these terms: it was claimed, returned or never paid in",
                Act::Graduate(..) => "this claim is not approved, or was paid",
                Act::Refund(_) => "nothing to return: the gift was claimed, returned or never paid in",
            });
        }
        let held = match act {
            Act::Lock(_) => {
                if t.value == 0 || t.value >= LIMIT || self.held >= LIMIT {
                    return Err("a gift of no lamports, or more than the account may hold");
                }
                self.held + t.value
            }
            Act::Approve(..) => self.held,
            Act::Graduate(..) | Act::Refund(_) => self.held.checked_sub(t.value).ok_or("the account holds less than this gift")?,
        };
        match act {
            Act::Lock(_) | Act::Approve(..) if slot >= t.expires => return Err("the gift's term is over"),
            Act::Refund(_) if slot < t.expires => return Err("the gift's term is not over"),
            _ => {}
        }
        let mut path = Box::new([ZERO; LEVELS]);
        let top = Some(Self::put(self.top.as_ref(), LEVELS, t.place(), next, &mut path));
        let mut gifts = self.gifts.clone();
        match act {
            Act::Lock(t) => gifts.insert(t.id, Held { terms: *t, payee: None }),
            Act::Approve(t, p) => gifts.insert(t.id, Held { terms: *t, payee: Some(*p) }),
            Act::Graduate(t, _) | Act::Refund(t) => gifts.remove(&t.id),
        };
        Ok((Self { top, held, gifts }, path))
    }
}

/// What a claimant shows: the registration that the web account's challenge is of, and the opening of the gift's policy.
#[derive(Clone, Debug)]
pub struct Claim {
    /// Its fee nullifier is the approved leaf, and its mode [`Mode::WebAttested`].
    pub registration: Registration,
    pub identity: Root,
    pub salt: Root,
    pub home: Digest50,
    pub toprf: Digest50,
    /// The directory's authority down to the name of the receiver of web names, which never comes from a proof.
    pub authority: WebOpening,
}

impl Claim {
    pub fn statement(&self) -> Digest50 {
        self.registration.statement(&self.home, &self.toprf)
    }

    /// What the receiver of web names has to have settled.
    pub fn fact(&self) -> Root {
        web_due(&self.registration.name_key, &self.statement(), self.identity)
    }
}

/// What an act brings beside its terms. A payment and an approval open the note that they are of.
#[derive(Clone, Debug)]
pub enum Brings {
    /// The payer and the opening of the refund note, checked before accepting funds.
    Payer(Root, DrgPool5Note),
    Claim(Box<Claim>, DrgPool5Note),
    /// The seed that the release seats gave. From the term on a claimant is paid without one.
    Seed(Option<Root>, DrgPool5Note),
    Back(DrgPool5Note),
}

/// The opening of `cm`, a note of `value` lamports and of nothing else (Lean `noteOf`).
fn opening(n: &DrgPool5Note, cm: &Root, value: u64) -> Result<[Root; 2], StepError> {
    if words(&n.commitment()) != *cm || n.amount != value || n.asset_id != note_asset(NATIVE) || !n.is_standard() {
        return Err(StepError::Shape("not a note of this gift's value"));
    }
    let salt = |i: usize| u64::from_le_bytes(n.salt[8 * i..8 * i + 8].try_into().expect("8 bytes"));
    Ok([words(&n.owner_root), [salt(0), salt(1), salt(2), 0]])
}

/// One act as a leg of the account, before its proof.
pub struct GiftLeg {
    act: Act,
    binding: Binding,
    before: Frame,
    after: Frame,
    request: Option<Request>,
    arena: Vec<u64>,
}

fn d50_blocks(d: &Digest50, last: u64) -> [Root; 2] {
    let w = dsig_field::keccak::digest50_to_words(d);
    [[w[0], w[1], w[2], w[3]], [w[4], w[5], w[6], last]]
}

fn program(kind: usize) -> &'static SemVmProgram {
    static BOOKS: [OnceLock<SemVmProgram>; 4] = [const { OnceLock::new() }; 4];
    BOOKS[kind].get_or_init(|| {
        macro_rules! book {
            ($name:literal) => {
                include_bytes!(concat!("../../../../../../panzk-zkvm/artifacts/polytope_margin/", $name, ".semstate")).as_slice()
            };
        }
        let bytes = [book!("gift_lock"), book!("gift_approve"), book!("gift_graduate"), book!("gift_refund")][kind];
        let b = SemVmProgram::from_lean_state_book_bytes(bytes).expect("a gift's state book");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 4, nouts: 17 }));
        b
    })
}

/// The directory state beside the gift board. In the wire format, the reserved
/// `mail_root` and `mail_count` blocks hold the board root and lamports held.
#[derive(Clone, Copy, Debug)]
pub struct Beside {
    pub state: Root,
    pub meta: DirectoryMeta,
}

impl GiftLeg {
    /// `gifts` is the board that `beside.meta` commits to. The board after comes with the leg.
    pub fn new(pins: Pins, binding: Binding, before: Frame, beside: Beside, gifts: &Gifts, act: Act, brings: &Brings) -> Result<(Self, Gifts), StepError> {
        Self::prepare(pins, binding, before, beside, gifts, act, brings, None)
    }

    #[allow(clippy::too_many_arguments)]
    fn prepare(pins: Pins, binding: Binding, before: Frame, beside: Beside, gifts: &Gifts, act: Act,
               brings: &Brings, helper: Option<Root>) -> Result<(Self, Gifts), StepError> {
        let Beside { state, meta } = beside;
        if pins.config() != before.config || h(state, meta.commitment()) != before.directory || meta.mail_root != gifts.root() || meta.mail_count != gifts.held() {
            return Err(StepError::Refused);
        }
        let (next, path) = gifts.after(&act, binding.slot).map_err(StepError::Shape)?;
        let t = act.terms();
        let after = Frame { directory: h(state, DirectoryMeta { mail_root: next.root(), mail_count: next.held(), ..meta }.commitment()), ..before };
        let payer = if let Brings::Payer(p, _) = brings { *p } else { ZERO };
        let required = match helper {
            None => act.tx(binding.account, binding.nonce, payer),
            Some(pin) => Some(delivery::Payment::tx(&act, binding.account, binding.nonce, pin)?),
        };
        if required.is_some_and(|tx| tx != binding.tx) {
            return Err(StepError::Shape("the transaction is not the one of this gift"));
        }
        let mut b = [ZERO; 128];
        b[0] = binding.tx;
        b[1] = binding.account;
        b[2] = [binding.nonce, binding.slot, 0, 0];
        b[3..7].copy_from_slice(&[pins.authority, pins.edit, pins.gate, pins.studio]);
        b[8..12].copy_from_slice(&[state, before.studio, before.doors, binding.instance]);
        b[12..20].copy_from_slice(&meta.blocks());
        b[20..28].copy_from_slice(&t.blocks());
        if let Act::Approve(_, p) | Act::Graduate(_, p) = &act {
            b[28..31].copy_from_slice(&[p.note, p.memo, p.to]);
        }
        let mut request = None;
        match (&act, brings) {
            (Act::Lock(_), Brings::Payer(p, back)) => {
                b[31] = *p;
                b[54..56].copy_from_slice(&opening(back, &t.back, t.value)?);
            }
            (Act::Graduate(_, p), Brings::Seed(seed, n)) => {
                match seed {
                    Some(seed) if seed_lock(*seed, t.id) == t.lock => b[31] = *seed,
                    Some(_) => return Err(StepError::Shape("not the seed of this gift")),
                    None if binding.slot >= t.expires => {}
                    None => return Err(StepError::Shape("before the term a claimant is paid for the seats' seed")),
                }
                b[54..56].copy_from_slice(&opening(n, &p.note, t.value)?);
            }
            (Act::Refund(_), Brings::Back(n)) => b[54..56].copy_from_slice(&opening(n, &t.back, t.value)?),
            (Act::Approve(_, p), Brings::Claim(c, n)) => {
                b[54..56].copy_from_slice(&opening(n, &p.note, t.value)?);
                let r = &c.registration;
                if policy(c.identity, c.salt) != t.policy {
                    return Err(StepError::Shape("the gift is for another web account"));
                }
                if r.mode != Mode::WebAttested || words(&r.fee_nullifier) != t.approved_leaf(p) {
                    return Err(StepError::Shape("the registration does not name this claim"));
                }
                let u = &c.authority;
                if u.authority() != pins.authority || u.web_pin == ZERO || u.directory[..2] != [commit_d50(&c.toprf), commit_d50(&c.home)] {
                    return Err(StepError::Refused);
                }
                b[32] = c.identity;
                b[33] = c.salt;
                b[34..36].copy_from_slice(&d50_blocks(&r.name_key, 0));
                b[36..38].copy_from_slice(&d50_blocks(&c.home, 0));
                b[38..40].copy_from_slice(&d50_blocks(&c.toprf, 0));
                b[40..44].copy_from_slice(&[words(&r.owner_pin), words(&r.ciphertext_digest), words(&r.blob_digest), [r.lease_expiry, 0, 0, 0]]);
                b[44] = u.cred_shape;
                b[45..48].copy_from_slice(&u.directory[2..]);
                b[48..53].copy_from_slice(&u.policy);
                b[53] = u.web_pin;
                request = Some(Request { descriptor: u.web_pin, config: pins.config(), pre: ZERO, post: c.fact() });
            }
            _ => return Err(StepError::Refused),
        }
        b[64..].copy_from_slice(&path[..]);
        Ok((Self { act, binding, before, after, request, arena: b.as_flattened().to_vec() }, next))
    }

    pub fn after(&self) -> Frame {
        self.after
    }

    /// What the receiver of web names has to answer, for an approval.
    pub fn request(&self) -> Option<Request> {
        self.request
    }

    /// The place of the shape in [`GIFT_SHAPE_NAMES`].
    pub fn shape(&self) -> usize {
        self.act.kind()
    }

    pub fn moves(&self) -> Moves {
        Moves::lamports(self.act.gain())
    }

    fn outputs(&self) -> [u64; 17] {
        let mut out = self.binding.outputs();
        out[1] = self.act.gain() as u64;
        out
    }

    /// The program's own verdict on the leg, without the child of an approval, which only its proof brings.
    pub fn execute(&self, web: Option<(&Descriptor, &LastWireProof)>) -> Result<SemExecution, StepError> {
        let mut arena = self.arena.clone();
        match (self.request, web) {
            (None, None) => {}
            (Some(r), Some((desc, proof)))
                if desc.digest() == r.descriptor
                    && proof.statement.args == r.config
                    && proof.statement.pre_root == r.pre
                    && proof.statement.settled_root == r.post =>
            {
                arena[10] = desc.append_main_block(&mut arena, &proof.streams()?)?;
            }
            _ => return Err(StepError::Shape("missing or mismatched receiver of web names")),
        }
        let entry = if self.request.is_some() { 9 } else { 0 };
        let run = program(self.act.kind()).execute_with_args(entry, 0, 0, &self.before.config, FUEL, self.before.commitment(), arena)?;
        let s = &run.statement;
        if s.outcome != SemOutcome::Ok || s.settled_root != self.after.commitment() || s.outs != self.outputs() {
            return Err(StepError::Refused);
        }
        Ok(run)
    }

    /// The room of a shape is one for all its proofs.
    pub fn room(&self) -> SemTileCounts {
        if self.request.is_some() {
            // One fixed web receiver proof. Its descriptor needs 47,990 digest
            // blocks, 319,011 gate pairs, 29,295 lane-7 activations and
            // 3,703,928 arena words including the gift and the result spine.
            return SemTileCounts {
                activations: vec![1, 49_152, 5_120, 4_096, 32, 30_720, 327_680, 30_720, 3, 1],
                arena_words: 4 << 20,
                hash_ops: 256,
            };
        }
        SemTileCounts { activations: vec![1], arena_words: 1024, hash_ops: 256 }
    }

    pub fn prove(&self, web: Option<(&Descriptor, &LastWireProof)>, seed: [u8; 32]) -> Result<LastWireProof, StepError> {
        let run = self.execute(web)?;
        let room = self.room();
        if !SemTileCounts::of(&run).fits(&room) {
            return Err(StepError::Shape("a gift's proof exceeds its room"));
        }
        let opening = if self.request.is_some() { super::receivers::EDIT_OPENING } else { LastOpening::ROOM };
        Ok(LastWireProof::of(program(self.act.kind()), run, opening, &room, seed)?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const PINS: Pins = Pins { authority: [3; 4], edit: [4; 4], gate: [5; 4], studio: [6; 4] };
    const ACCOUNT: Root = [9, 10, 11, 12];
    const NOTES: Root = [8, 1, 1, 1];
    const ALICE: Root = [7, 7, 1, 2];
    const SEED: Root = [71, 72, 73, 74];

    fn terms(id: u64) -> Terms {
        Terms { id: [id, 2, 3, 4], policy: policy([21; 4], [22; 4]), sealed: [23; 4], lock: seed_lock(SEED, [id, 2, 3, 4]), notes: NOTES, back: cm(&note(24, 500)), back_memo: [25; 4], value: 500, expires: 20 }
    }

    fn note(owner: u8, amount: u64) -> DrgPool5Note {
        DrgPool5Note::standard(note_asset(NATIVE), amount, [owner; 32], [0x43; 24])
    }

    fn cm(n: &DrgPool5Note) -> Root {
        words(&n.commitment())
    }

    fn bob() -> Payee {
        Payee { note: cm(&note(31, 500)), memo: [32; 4], to: [33; 4] }
    }

    fn meta(gifts: &Gifts) -> DirectoryMeta {
        DirectoryMeta { gap_root: [1; 50], next_free: 1, rec_root: [2; 50], live_count: 0, nf_root: ZERO, meta_slot: 5, mail_count: gifts.held(), mail_root: gifts.root(), v2_chain: [6; 4] }
    }

    fn frame(pins: Pins, gifts: &Gifts) -> (Beside, Frame) {
        let beside = Beside { state: [40; 4], meta: meta(gifts) };
        (beside, Frame { directory: h(beside.state, beside.meta.commitment()), studio: [8; 4], doors: [9; 4], config: pins.config() })
    }

    fn at(act: &Act, slot: u64) -> Binding {
        Binding { instance: [1, 2, 3, 4], tx: act.tx(ACCOUNT, 8, ALICE).unwrap_or([55; 4]), nonce: 8, slot, account: ACCOUNT }
    }

    fn leg(gifts: &Gifts, act: Act, slot: u64, brings: Brings) -> Result<(GiftLeg, Gifts), StepError> {
        let (beside, before) = frame(PINS, gifts);
        GiftLeg::new(PINS, at(&act, slot), before, beside, gifts, act, &brings)
    }

    /// The program refuses the leg with one block of the arena changed. The native rules are not asked.
    fn trap(l: &GiftLeg, change: impl FnOnce(&mut [u64])) {
        let mut arena = l.arena.clone();
        change(&mut arena);
        let run = program(l.act.kind()).execute_with_args(0, 0, 0, &l.before.config, FUEL, l.before.commitment(), arena).unwrap();
        assert_ne!(run.statement.outcome, SemOutcome::Ok);
    }

    #[test]
    fn a_lock_takes_the_value_in_and_a_refund_returns_it_once() {
        let empty = Gifts::default();
        let t = terms(1);
        let (l, held) = leg(&empty, Act::Lock(t), 10, Brings::Payer(ALICE, note(24, 500))).unwrap();
        let run = l.execute(None).unwrap();
        assert_eq!(run.statement.outs[1], 500);
        println!("gift_lock {:?}", SemTileCounts::of(&run));
        assert_eq!((held.held(), held.all().count()), (500, 1));
        // Another payer, another amount, a term that is over, a leaf that is not empty: each by the program itself.
        trap(&l, |a| a[4 * 31] ^= 1);
        trap(&l, |a| a[4 * 27] += 1);
        trap(&l, |a| a[9] = 20);
        trap(&l, |a| a[4 * 64] ^= 1);
        assert!(leg(&empty, Act::Lock(t), 20, Brings::Payer(ALICE, note(24, 500))).is_err());
        assert!(leg(&held, Act::Lock(t), 10, Brings::Payer(ALICE, note(24, 500))).is_err());

        let (two, both) = leg(&held, Act::Lock(terms(2)), 10, Brings::Payer(ALICE, note(24, 500))).unwrap();
        two.execute(None).unwrap();
        assert_eq!(both.held(), 1000);
        // Whoever reads the board finds each gift at its place, and at no other leaf.
        for (id, g) in both.all() {
            let path = both.path(id).unwrap();
            assert_eq!(board_root(g.terms.open_leaf(), g.terms.place(), &path), both.root());
            assert_ne!(board_root(g.terms.closed_leaf(), g.terms.place(), &path), both.root());
        }
        assert!(both.path(&[90; 4]).is_none());

        assert!(leg(&both, Act::Refund(t), 19, Brings::Back(note(24, 500))).is_err());
        let (r, left) = leg(&both, Act::Refund(t), 20, Brings::Back(note(24, 500))).unwrap();
        let run = r.execute(None).unwrap();
        assert_eq!(run.statement.outs[1], (-500i64) as u64);
        println!("gift_refund {:?}", SemTileCounts::of(&run));
        trap(&r, |a| a[9] = 19);
        // Another note than the sender's: its transaction is another.
        trap(&r, |a| a[4 * 25] ^= 1);
        assert_eq!((left.held(), left.get(&t.id)), (500, None));
        for act in [Act::Refund(t), Act::Lock(t)] {
            assert!(leg(&left, act, 20, Brings::Back(note(24, 500))).is_err());
        }
        assert!(leg(&left, Act::Lock(Terms { expires: 90, ..t }), 20, Brings::Payer(ALICE, note(24, 500))).is_err(), "an id is used once");
    }

    fn claim(t: &Terms, p: &Payee) -> (Pins, Claim) {
        let note = |r: Root| -> [u8; 32] { std::array::from_fn(|i| r[i / 8].to_le_bytes()[i % 8]) };
        let c = Claim {
            registration: Registration {
                name_key: [0x31; 50], mode: Mode::WebAttested, owner_pin: [5; 32], ciphertext_digest: [12; 32], blob_digest: [13; 32],
                lease_expiry: 0, fee_nullifier: note(t.approved_leaf(p)),
            },
            identity: [21; 4], salt: [22; 4], home: [7; 50], toprf: [42; 50],
            authority: WebOpening { due: ZERO, cred_shape: [61; 4], directory: [commit_d50(&[42; 50]), commit_d50(&[7; 50]), [62; 4], [1, 2, 3, 0], [63; 4]],
                policy: [[2, 3, 10, 20], [64; 4], [65; 4], [66; 4], ZERO], web_pin: [67; 4] },
        };
        (Pins { authority: c.authority.authority(), ..PINS }, c)
    }

    /// An approval without its child stops at the child, and has asked it for this claim and no other.
    #[test]
    fn an_approval_asks_the_web_receiver_for_its_own_claim() {
        let t = terms(1);
        let (_, held) = leg(&Gifts::default(), Act::Lock(t), 10, Brings::Payer(ALICE, note(24, 500))).unwrap();
        let (pins, c) = claim(&t, &bob());
        let (beside, before) = frame(pins, &held);
        let act = Act::Approve(t, bob());
        let make = |act: Act, c: Claim, slot| GiftLeg::new(pins, at(&act, slot), before, beside, &held, act, &Brings::Claim(Box::new(c), note(31, 500)));
        let (l, _) = make(act, c.clone(), 11).unwrap();
        let ask = l.request().unwrap();
        assert_eq!((ask.descriptor, ask.pre, ask.post), ([67; 4], ZERO, c.fact()));
        assert!(l.execute(None).is_err());
        let mut arena = l.arena.clone();
        arena[10] = 1; // an odd base, which the verifier refuses
        let run = program(1).execute_with_args(9, 0, 0, &before.config, FUEL, before.commitment(), arena).unwrap();
        assert_ne!(run.statement.outcome, SemOutcome::Ok);
        assert!(run.hash_ops.iter().any(|(_, out)| *out == ask.post), "it did not come to the child");
        // Another note, another key for the seats, another account's gift, after the term.
        assert!(make(Act::Approve(t, Payee { note: [34; 4], ..bob() }), c.clone(), 11).is_err());
        assert!(make(Act::Approve(t, Payee { to: [34; 4], ..bob() }), c.clone(), 11).is_err());
        assert!(make(act, Claim { identity: [23; 4], ..c.clone() }, 11).is_err());
        assert!(make(act, c.clone(), 20).is_err());
        let mut other = c;
        other.authority.web_pin = [68; 4];
        assert!(make(act, other, 11).is_err());
    }

    #[test]
    fn a_graduation_pays_the_approved_note_once_for_the_seed() {
        let t = terms(1);
        let (_, held) = leg(&Gifts::default(), Act::Lock(t), 10, Brings::Payer(ALICE, note(24, 500))).unwrap();
        assert!(leg(&held, Act::Graduate(t, bob()), 12, Brings::Seed(Some(SEED), note(31, 500))).is_err(), "nobody was approved");
        let (approved, _) = held.after(&Act::Approve(t, bob()), 11).unwrap();
        assert!(approved.after(&Act::Approve(t, Payee { note: [35; 4], ..bob() }), 11).is_err());
        assert!(leg(&approved, Act::Refund(t), 90, Brings::Back(note(24, 500))).is_err(), "an approved gift does not go back");
        assert!(leg(&approved, Act::Graduate(t, bob()), 12, Brings::Seed(Some([1; 4]), note(31, 500))).is_err());
        assert!(leg(&approved, Act::Graduate(t, Payee { note: t.back, ..bob() }), 12, Brings::Seed(Some(SEED), note(31, 500))).is_err(), "the sender has the seed too");
        // Before expiry the program must actually check the seed.
        let (l, left) = leg(&approved, Act::Graduate(t, bob()), 19, Brings::Seed(Some(SEED), note(31, 500))).unwrap();
        let run = l.execute(None).unwrap();
        println!("gift_graduate {:?}", SemTileCounts::of(&run));
        assert_eq!(run.statement.outs[1], (-500i64) as u64);
        trap(&l, |a| a[4 * 31] ^= 1);
        trap(&l, |a| a[4 * 28] ^= 1);
        trap(&l, |a| a[4 * 24] ^= 1);
        // Silent seats hold him up until the term and no longer.
        assert!(leg(&approved, Act::Graduate(t, bob()), 19, Brings::Seed(None, note(31, 500))).is_err());
        let (late, _) = leg(&approved, Act::Graduate(t, bob()), 20, Brings::Seed(None, note(31, 500))).unwrap();
        let paid = late.execute(None).unwrap();
        assert_eq!(paid.statement.outs[1], (-500i64) as u64);
        assert_eq!(late.after(), l.after());
        let (later, _) = leg(&approved, Act::Graduate(t, bob()), 90, Brings::Seed(None, note(31, 500))).unwrap();
        later.execute(None).unwrap();
        trap(&late, |a| a[9] = 19);
        // The rest of a gift does not go to whoever has the batch's fees: a note of less is not of this gift.
        assert!(leg(&approved, Act::Graduate(t, bob()), 12, Brings::Seed(Some(SEED), note(31, 400))).is_err());
        trap(&l, |a| a[4 * 54] ^= 1);
        trap(&l, |a| a[4 * 55 + 2] ^= 1);
        assert_eq!((left.held(), left.all().count()), (0, 0));
        assert!(leg(&left, Act::Graduate(t, bob()), 90, Brings::Seed(Some(SEED), note(31, 500))).is_err());
        assert!(leg(&left, Act::Refund(t), 90, Brings::Back(note(24, 500))).is_err());
    }

    /// The program itself, and not only the rules before it, refuses to pay a note of 100 out of a gift of 500 and leave 400 for the fees.
    #[test]
    fn a_payment_is_of_a_note_of_the_whole_value() {
        let less = Terms { back: cm(&note(24, 100)), ..terms(1) };
        let empty = Gifts::default();
        assert!(leg(&empty, Act::Lock(less), 10, Brings::Payer(ALICE, note(24, 100))).is_err());
        // The board alone describes the transition, independent of a note opening.
        // Use it to challenge the payment program with a malformed starting leaf.
        let (held, _) = empty.after(&Act::Lock(less), 10).unwrap();
        assert!(leg(&held, Act::Refund(less), 20, Brings::Back(note(24, 100))).is_err());
        let whole = terms(1);
        let (lock, fair) = leg(&empty, Act::Lock(whole), 10, Brings::Payer(ALICE, note(24, 500))).unwrap();
        // Both notes have the same owner and salt. Bind the transaction to the short note too.
        trap(&lock, |a| {
            a[..4].copy_from_slice(&Act::Lock(less).tx(ACCOUNT, 8, ALICE).unwrap());
            a[4 * 25..4 * 26].copy_from_slice(&less.back);
        });
        let (l, _) = leg(&fair, Act::Refund(whole), 20, Brings::Back(note(24, 500))).unwrap();
        // The same run over the unfair gift: its terms, its leaf's path, its transaction, and the honest opening of its note.
        let (beside, before) = frame(PINS, &held);
        let (next, path) = held.after(&Act::Refund(less), 20).unwrap();
        let mut a = l.arena.clone();
        let mut put = |i: usize, r: Root| a[4 * i..4 * i + 4].copy_from_slice(&r);
        put(0, Act::Refund(less).tx(ACCOUNT, 8, ZERO).unwrap());
        before_blocks(&beside, &before).into_iter().for_each(|(i, r)| put(i, r));
        less.blocks().into_iter().enumerate().for_each(|(i, r)| put(20 + i, r));
        put(54, words(&note(24, 100).owner_root));
        path.iter().enumerate().for_each(|(i, r)| put(64 + i, *r));
        assert_eq!(next.held(), 0);
        let run = program(3).execute_with_args(0, 0, 0, &before.config, FUEL, before.commitment(), a).unwrap();
        assert_ne!(run.statement.outcome, SemOutcome::Ok);
    }

    fn before_blocks(beside: &Beside, before: &Frame) -> Vec<(usize, Root)> {
        let mut out = vec![(8, beside.state), (9, before.studio), (10, before.doors)];
        out.extend(beside.meta.blocks().into_iter().enumerate().map(|(i, r)| (12 + i, r)));
        out
    }

    #[test]
    fn the_salt_is_the_one_of_a_payment_into_notes() {
        use crate::solana_squared::shielded_note::shield_salt;
        let n = DrgPool5Note::standard(note_asset(NATIVE), 500, [0x21; 32], [0x43; 24]);
        assert_eq!(pay_salt(&words(&n.commitment()), 7), shield_salt(&[n], 7));
    }

    #[test]
    fn the_three_direct_shapes_prove_in_their_room() {
        let t = terms(1);
        let (l, held) = leg(&Gifts::default(), Act::Lock(t), 10, Brings::Payer(ALICE, note(24, 500))).unwrap();
        let p = l.prove(None, [1; 32]).unwrap();
        p.verify().unwrap();
        println!("gift_lock {} bytes", p.proof.to_bytes().len());
        let (r, _) = leg(&held, Act::Refund(t), 20, Brings::Back(note(24, 500))).unwrap();
        r.prove(None, [2; 32]).unwrap().verify().unwrap();
        let (approved, _) = held.after(&Act::Approve(t, bob()), 11).unwrap();
        let (g, _) = leg(&approved, Act::Graduate(t, bob()), 12, Brings::Seed(Some(SEED), note(31, 500))).unwrap();
        g.prove(None, [3; 32]).unwrap().verify().unwrap();
    }
}
