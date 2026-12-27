// SPDX-License-Identifier: AGPL-3.0-or-later
//! Accounts that are an owner's house: escrows, capabilities and voices by name, and money that moves by the owner's word
//! (Lean `PanZk.Bushel.SolanaSquaredHome`).
//!
//! The cells are of the home class (`PanZk.Bushel.Kit.home`), and what a call does to one is what the program Lean emitted for the class
//! does (`home_step.wprog`, `home_join.wprog`): nothing of the escrow, the capability or the voice is written here. Beside the cells a
//! house has lamports and tokens that are free of any escrow. A leg shows the house before and what is done, and its receiver does it
//! itself ([`HouseLeg::check`]).
//!
//! * **Calls** ([`Call`]) are done in order, each against what the last one left. One that the class or the house refuses changes nothing
//!   and leaves a [`RefusalReceipt`] (Lean `refused_is_still`). A leg with many calls is a session that settles at once.
//! * **Who calls.** A call names its caller by a number: `1` is the owner, then the accounts it let join, in order. The transaction's salt is
//!   the digest of the calls ([`salt`]), or a Solana message that has it ([`Opening`]), and the leg of each caller's account must sign the transaction, which the receiver of a batch
//!   checks at its end ([`super::fission::Book`]). A leg that is good without its holder knowing of the transaction (an order for a pool, a
//!   recovery that anybody finishes) is nobody's word here, and neither is a key's own signature that the ledger's program checks, of
//!   which the receiver sees nothing.
//! * **Trades.** The holder of a capability whose root is the owner trades with a pool of [`fission`](super::fission) out of what is free,
//!   within its grant (Lean `fill_within`): the capability's meter takes what the trade cost, and the order is one of the pool's proof.
//! * **Posts** ([`Post`]) need no order: an author, named by the house's key, signs one by itself, with no nonce and no state of the house,
//!   and any set of them in any order and number leaves the same house (Lean `orderless`). A posted call ([`Turn::posted`]) is done later, by
//!   whoever brings it. So a party of an escrow that has what the other signed needs nothing more of it.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

use dsig_field::keccak::digest50_to_words;
use dsig_solana_wire::ledger_run::{Crossing, bytes};

use super::evidence::{Address, Chain, instructs};
use super::fission::{Ask, Book, Order};
use super::operator::signed_by;
use super::pq_wallet::{DeviceKeys, Keyset, SignedApproval, check_signed};
use super::step::claims::message_tx;
use super::step::{LIMIT, Root, short, tx_of, wide};
use super::{Asset, Digest, Key, LegStatement, NATIVE, net};
use crate::bushel_host::digest50;
use crate::word_ivc::cycle::{StepProgram, class_step};

const STEP: [&[u8]; 2] = [include_bytes!("../../../panzk-zkvm/artifacts/home_step.wprog"), include_bytes!("../../../panzk-zkvm/artifacts/home_step.ports")];
const JOIN: [&[u8]; 2] = [include_bytes!("../../../panzk-zkvm/artifacts/home_join.wprog"), include_bytes!("../../../panzk-zkvm/artifacts/home_join.ports")];

/// A cell's words: its class, then the class's state (Lean `home`).
const CELL: usize = 52;
/// A call's words, and the words after them that no program reads.
const ARGS: usize = 42;
const HEADER: usize = 7;
const RESULTS: usize = 4;
/// Words of a call before its operands: its operation and its context.
const CONTEXT: usize = 8;

/// The owner's number (Lean `owner`).
pub const OWNER: u64 = 1;
/// The number of the first author.
pub const AUTHORS: u64 = 1 << 32;
/// The class word times 256 and the operation, of the operations this file calls by name.
pub const CAP_MINT: u64 = 2 << 8;
pub const CAP_DERIVE: u64 = CAP_MINT + 1;
pub const CAP_EXERCISE: u64 = CAP_MINT + 2;
pub const ESCROW_SETTLE: u64 = 3 << 8;
pub const ESCROW_EXPIRE: u64 = ESCROW_SETTLE + 2;
pub const ESCROW_OPEN: u64 = ESCROW_SETTLE + 3;
/// The operation a capability has to have for a trade (Lean `tradeBit`).
pub const TRADE: u64 = 1 << 32;

/// The 50 bytes of a cell's name, as its words.
pub type Name = [u64; 7];

/// The program of the class, and the one of its joins.
fn programs() -> &'static [StepProgram; 2] {
    static P: OnceLock<[StepProgram; 2]> = OnceLock::new();
    P.get_or_init(|| [STEP, JOIN].map(|[w, p]| class_step(w, p).expect("the emitted programs of the home load")))
}

/// Run `p` on `state` and `args`: the words after, and those it published. `None`: it has no step there.
fn run(p: &StepProgram, state: &[u64], args: &[u64]) -> Option<(Vec<u64>, Vec<u64>)> {
    let mut given = [state, args].concat();
    p.fill_hashes(&mut given).ok()?;
    let w = p.witness(&given).ok()?;
    p.program().check(state, &w).ok()?;
    Some((p.program().state_of(&w), p.program().public_of(&w)))
}

/// Who posts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Author {
    Signer(Address),
    /// A quorum of ML-DSA-65 devices.
    Devices(Keyset),
}

impl Author {
    fn digest(&self) -> Digest {
        match self {
            Author::Signer(pk) => digest50(b"solana-squared.house-author.signer/v1", &[pk]),
            Author::Devices(k) => k.digest(),
        }
    }
}

/// An account's key. It agrees to no other (Lean `Keys.of_sealed`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HouseKey {
    /// The owner's account.
    pub owner: Key,
    /// Who may post. They are in the key, for posts commute with everything only when what they need is in no state.
    pub authors: Vec<Author>,
}

impl HouseKey {
    pub fn digest(&self) -> Digest {
        let programs = digest50(b"solana-squared.house-programs/v1", &[STEP[0], STEP[1], JOIN[0], JOIN[1]]);
        let authors: Vec<u8> = self.authors.iter().flat_map(Author::digest).collect();
        digest50(b"solana-squared.vk.house/v1", &[&programs, &self.owner, &authors])
    }
}

/// The state (Lean `House`, with who joined it and its board).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct House {
    /// The accounts that call, the owner's first.
    pub members: Vec<Key>,
    pub cells: BTreeMap<Name, Vec<u64>>,
    pub free: BTreeMap<Asset, u64>,
    pub posts: BTreeSet<Digest>,
}

/// A call of a cell by its class's operation `tag`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Turn {
    pub cell: Name,
    pub caller: u64,
    pub tag: u64,
    /// The cell's sequence number, which makes a call good once.
    pub seq: u64,
    /// A second caller, or `0`.
    pub co: u64,
    pub operands: Vec<u64>,
    /// The capability by which the caller does this for the capability's root (Lean `HouseOp.act`), and its sequence number. The call is
    /// given the slice of the capability's grant.
    pub under: Option<(Name, u64)>,
    /// The callers are authors, and each posted this ([`Turn::body`]).
    pub posted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Call {
    /// The owner makes an account a member: whoever calls takes room in the house.
    Join(Key),
    Turn(Turn),
    /// The capability `parent` vouches for `child`, which was derived from it. The cells decide, so anybody may ask.
    Vouch { parent: Name, child: Name },
    /// Anybody pays in.
    Fund { asset: Asset, amount: u64 },
    /// The owner pays out.
    Pay { asset: Asset, amount: u64 },
    /// The holder of `cap` trades. The order has no fee: whoever trades has an account that pays it.
    Fill { cap: Name, caller: u64, seq: u64, order: Order },
}

fn put(out: &mut Vec<u8>, l: &[u64]) {
    l.iter().for_each(|w| out.extend(w.to_le_bytes()));
}

impl Turn {
    fn encode(&self, out: &mut Vec<u8>) {
        put(out, &self.cell);
        put(out, &[self.caller, self.tag, self.seq, self.co, self.posted as u64 | (self.under.is_some() as u64) << 1, self.operands.len() as u64]);
        put(out, &self.operands);
        if let Some((k, seq)) = &self.under {
            put(out, k);
            put(out, &[*seq]);
        }
    }

    /// What its callers post.
    pub fn body(&self) -> Digest {
        let mut b = Vec::new();
        self.encode(&mut b);
        digest50(b"solana-squared.house-turn/v1", &[&b])
    }
}

impl Call {
    fn encode(&self, out: &mut Vec<u8>) {
        match self {
            Call::Join(k) => {
                out.push(0);
                out.extend(k);
            }
            Call::Turn(t) => {
                out.push(1);
                t.encode(out);
            }
            Call::Vouch { parent, child } => {
                out.push(2);
                put(out, &[*parent, *child].concat());
            }
            Call::Fund { asset, amount } => {
                out.push(3);
                put(out, &[*asset, *amount]);
            }
            Call::Pay { asset, amount } => {
                out.push(4);
                put(out, &[*asset, *amount]);
            }
            Call::Fill { cap, caller, seq, order: o } => {
                out.push(5);
                put(out, cap);
                put(out, &[*caller, *seq]);
                out.extend(o.pool);
                put(out, &[o.asset, o.ask.sell as u64, o.ask.amount, o.ask.least, o.fee, o.until]);
            }
        }
    }
}

/// The salt of the transaction in which the house at `house` does `calls`, `number` telling apart equal ones. What a trade was paid is not
/// in it: whoever signs the transaction does before that is known, and has the order's least.
pub fn salt(house: &Key, calls: &[Call], number: u64) -> Root {
    let mut b = Vec::new();
    calls.iter().for_each(|c| c.encode(&mut b));
    short(&digest50(b"solana-squared.house-calls/v1", &[house, &(calls.len() as u64).to_le_bytes(), &b, &number.to_le_bytes()]))
}

/// What a message has of the calls it makes of the house at `house`, at the end of an instruction's data.
pub fn digest_of(house: &Key, calls: &[Call]) -> [u8; 32] {
    bytes(&salt(house, calls, 0))
}

/// Why a call is refused (Lean `HouseRefusal`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    /// The class's reason, by its code (`Why.code`).
    Class(u64),
    /// No operation has the call's tag, or it has too many operands.
    Unnamed,
    /// A cell opened under one name that says another.
    Misnamed,
    /// More than is free, or than an amount can be.
    Funds,
    /// Not an exercise under the owner's root for this trade, or no derivation.
    Grant,
    /// The account is a member.
    Member,
}

/// What a refused call leaves: whoever has the house checks it by doing the call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefusalReceipt {
    pub commitment: Digest,
    /// `0`: nobody in particular.
    pub caller: u64,
    pub era: u64,
    pub reason: Reason,
}

/// What some calls come to.
#[derive(Clone, Debug)]
pub struct Ran {
    pub after: House,
    pub moved: Vec<(Asset, i128)>,
    /// The accounts whose word the calls are.
    pub signers: BTreeSet<Key>,
    /// The orders of the trades, and what each was paid.
    pub trades: Vec<(Order, u64)>,
    /// By the place of the call.
    pub refused: BTreeMap<usize, RefusalReceipt>,
}

/// The name a cell says it has (Lean `nameOf`).
fn name_of(cell: &[u64]) -> Name {
    let at = match cell[0] {
        1 => 3,
        2 => 30,
        _ => 45,
    };
    cell[at..at + 7].try_into().expect("seven words")
}

/// Lean `movable`, and within what a ledger counts.
fn movable(n: u64) -> bool {
    n < LIMIT
}

impl House {
    pub fn new(owner: Key) -> Self {
        House { members: vec![owner], cells: BTreeMap::new(), free: BTreeMap::new(), posts: BTreeSet::new() }
    }

    pub fn commitment(&self) -> Digest {
        let mut b = Vec::new();
        put(&mut b, &[self.members.len() as u64]);
        b.extend(self.members.iter().flatten());
        put(&mut b, &[self.cells.len() as u64]);
        for (k, c) in &self.cells {
            put(&mut b, k);
            put(&mut b, c);
        }
        put(&mut b, &[self.free.len() as u64]);
        self.free.iter().for_each(|(a, n)| put(&mut b, &[*a, *n]));
        put(&mut b, &[self.posts.len() as u64]);
        b.extend(self.posts.iter().flatten());
        digest50(b"solana-squared.house/v1", &[&b])
    }

    /// The number of a member.
    pub fn number(&self, k: &Key) -> Option<u64> {
        self.members.iter().position(|m| m == k).map(|i| i as u64 + 1)
    }

    fn member(&self, caller: u64) -> Result<Key, String> {
        let at = caller.checked_sub(1).and_then(|i| usize::try_from(i).ok());
        at.and_then(|i| self.members.get(i)).copied().ok_or("a caller that is no member".into())
    }

    /// A call of the cell at `k` with `context` and `operands`: the cell after and the results, or why not.
    fn cell(&self, k: &Name, context: [u64; CONTEXT], operands: &[u64]) -> Result<(Vec<u64>, [u64; RESULTS]), Reason> {
        if operands.len() > ARGS - CONTEXT {
            return Err(Reason::Unnamed);
        }
        let mut args = [&context, operands].concat();
        args.resize(ARGS + HEADER, 0);
        let vacant = vec![0; CELL];
        let (after, published) = run(&programs()[0], self.cells.get(k).unwrap_or(&vacant), &args).ok_or(Reason::Unnamed)?;
        let results: [u64; RESULTS] = published[published.len() - RESULTS..].try_into().expect("four words");
        if results[0] != 0 { Err(Reason::Class(results[0])) } else { Ok((after, results)) }
    }

    fn pay_in(&mut self, a: Asset, n: u64) -> Result<(), Reason> {
        let f = self.free.entry(a).or_default();
        *f = f.checked_add(n).filter(|_| movable(n)).ok_or(Reason::Funds)?;
        self.free.retain(|_, n| *n != 0);
        Ok(())
    }

    fn pay_out(&mut self, a: Asset, n: u64) -> Result<(), Reason> {
        let f = self.free.entry(a).or_default();
        *f = f.checked_sub(n).filter(|_| movable(n)).ok_or(Reason::Funds)?;
        self.free.retain(|_, n| *n != 0);
        Ok(())
    }

    /// Do one call at the slot `era` (Lean `houseStep`), `paid` being what the trade was paid if it is one. What it moves is added to
    /// `moved`. The house is spoilt when it is refused.
    fn step(&mut self, era: u64, call: &Call, paid: u64, moved: &mut Vec<(Asset, i128)>) -> Result<(), Reason> {
        let context = |tag, caller, seq, co| [tag, caller, caller, 0, u64::MAX, era, seq, co];
        match call {
            Call::Join(k) if self.members.contains(k) => return Err(Reason::Member),
            Call::Join(k) => self.members.push(*k),
            Call::Turn(t) => {
                let mut words = context(t.tag, t.caller, t.seq, t.co);
                if let Some((cap, seq)) = &t.under {
                    let class = self.cells.get(&t.cell).map_or(0, |c| c[0]);
                    let operands = [&[1u64.checked_shl(t.tag as u32 % 256).unwrap_or(0), 0, class][..], &t.cell].concat();
                    let (after, [_, root, floor, ceil]) = self.cell(cap, context(CAP_EXERCISE, t.caller, *seq, 0), &operands)?;
                    if *cap == t.cell {
                        return Err(Reason::Grant);
                    }
                    self.cells.insert(*cap, after);
                    words[2..5].copy_from_slice(&[root, floor, ceil]);
                }
                let (after, [_, asset, amount, n]) = self.cell(&t.cell, words, &t.operands)?;
                if name_of(&after) != t.cell {
                    return Err(Reason::Misnamed);
                }
                // Only an escrow's results are a delta (Lean `homeDeltas`).
                if after[0] == 3 && n == 1 {
                    moved.push((asset, amount as i64 as i128));
                }
                self.cells.insert(t.cell, after);
            }
            Call::Vouch { parent, child } => {
                let (Some(p), Some(c)) = (self.cells.get(parent), self.cells.get(child)) else { return Err(Reason::Grant) };
                let (after, _) = run(&programs()[1], &[&p[..], c].concat(), &[0]).ok_or(Reason::Grant)?;
                self.cells.insert(*child, after);
            }
            Call::Fund { asset, amount } => {
                self.pay_in(*asset, *amount)?;
                moved.push((*asset, *amount as i128));
            }
            Call::Pay { asset, amount } => {
                self.pay_out(*asset, *amount)?;
                moved.push((*asset, -(*amount as i128)));
            }
            Call::Fill { cap, caller, seq, order } => {
                let (spends, gets) = if order.ask.sell { (order.asset, NATIVE) } else { (NATIVE, order.asset) };
                if order.fee != 0 || era > order.until || spends == gets {
                    return Err(Reason::Grant);
                }
                let cost = if paid == 0 { 0 } else { order.ask.amount };
                let operands = [&[TRADE, cost, spends][..], &digest50_to_words(&order.pool)].concat();
                let (after, [_, root, ..]) = self.cell(cap, context(CAP_EXERCISE, *caller, *seq, 0), &operands)?;
                if root != OWNER {
                    return Err(Reason::Grant);
                }
                self.cells.insert(*cap, after);
                self.pay_out(spends, cost)?;
                self.pay_in(gets, paid)?;
                moved.extend([(spends, -(cost as i128)), (gets, paid as i128)]);
            }
        }
        Ok(())
    }

    /// Do `calls` in order at the slot `era`, `paid` having what each trade among them was paid. An error is a call that is nobody's: by no
    /// member, or said to be posted and not.
    pub fn run(&self, era: u64, calls: &[Call], paid: &[u64]) -> Result<Ran, String> {
        let mut r = Ran { after: self.clone(), moved: Vec::new(), signers: BTreeSet::new(), trades: Vec::new(), refused: BTreeMap::new() };
        let mut paid = paid.iter().copied();
        for (i, call) in calls.iter().enumerate() {
            let (mut by, mut got) = (0, 0);
            match call {
                Call::Turn(t) => {
                    by = t.caller;
                    for c in [Some(t.caller), (t.co != 0).then_some(t.co)].into_iter().flatten() {
                        if t.posted {
                            let author = c.checked_sub(AUTHORS).ok_or("a posted call by no author")?;
                            if !r.after.posts.contains(&post_id(author, &t.body())) {
                                return Err("a call that was not posted".into());
                            }
                        } else {
                            r.signers.insert(r.after.member(c)?);
                        }
                    }
                }
                Call::Join(_) | Call::Pay { .. } => {
                    by = OWNER;
                    r.signers.insert(r.after.member(OWNER)?);
                }
                Call::Fill { caller, .. } => {
                    by = *caller;
                    r.signers.insert(r.after.member(*caller)?);
                    got = paid.next().ok_or("a trade and nothing it was paid")?;
                }
                Call::Vouch { .. } | Call::Fund { .. } => {}
            }
            let (mut next, mut moved) = (r.after.clone(), Vec::new());
            match next.step(era, call, got, &mut moved) {
                Ok(()) => {
                    r.after = next;
                    r.moved.extend(moved);
                    if let Call::Fill { order, .. } = call {
                        r.trades.push((*order, got));
                    }
                }
                Err(reason) => {
                    r.refused.insert(i, RefusalReceipt { commitment: r.after.commitment(), caller: by, era, reason });
                }
            }
        }
        if paid.next().is_some() { Err("what no trade was paid".into()) } else { Ok(r) }
    }
}

// --- Posts ---

/// What the board has of a post.
fn post_id(author: u64, body: &Digest) -> Digest {
    digest50(b"solana-squared.house-posted/v1", &[&author.to_le_bytes(), body])
}

/// Something an author signed for a house's board: the digest of a call it makes ([`Turn::body`]), or of anything else.
#[derive(Clone, Debug)]
pub struct Post {
    /// The author's place in the house's key.
    pub author: u32,
    pub body: Digest,
    pub signature: PostSignature,
}

#[derive(Clone, Debug)]
pub enum PostSignature {
    Signer([u8; 64]),
    Devices(SignedApproval),
}

impl Post {
    /// What the author signs, for the house at `house` in the ledger `inst`. No state, slot or number is in it.
    pub fn signed(inst: &Root, house: &Key, author: u32, body: &Digest) -> Digest {
        digest50(b"solana-squared.house-post/v1", &[&wide(inst), house, &author.to_le_bytes(), body])
    }

    fn check(&self, inst: &Root, house: &Key, key: &HouseKey, keys: &DeviceKeys) -> Result<(), String> {
        let signed = Self::signed(inst, house, self.author, &self.body);
        match (key.authors.get(self.author as usize), &self.signature) {
            (Some(Author::Signer(pk)), PostSignature::Signer(s)) if signed_by(pk, &signed, s) => Ok(()),
            (Some(Author::Devices(k)), PostSignature::Devices(a)) => check_signed(keys, k, &signed, a),
            _ => Err("a post that its author did not sign".into()),
        }
    }
}

// --- Legs ---

/// Where a transaction says what is called.
#[derive(Clone, Debug)]
pub enum Opening {
    /// The calls are its salt. Beside it is what it pays out, and the accounts it touches in its order.
    Salt { number: u64, exits: Vec<Crossing>, touched: Vec<Root> },
    /// It is a Solana message, in which an instruction for a deployed program names the house and ends in the digest of the calls
    /// ([`digest_of`]). `called` are the accounts with a leg, in the message's order. Its signers sign the transaction, and what the program
    /// does is done with the calls or not at all (Lean `called_by_solana`).
    Message { message: Vec<u8>, called: Vec<Root> },
}

#[derive(Clone, Debug)]
pub enum Action {
    Calls { calls: Vec<Call>, paid: Vec<u64>, by: Opening },
    /// Posts alone, which move nothing (Lean `confluent_leg_moves_nothing`).
    Posts(Vec<Post>),
}

/// A leg of such an account.
#[derive(Clone, Debug)]
pub struct HouseLeg {
    pub key: HouseKey,
    pub before: House,
    pub action: Action,
}

impl House {
    /// The house with some posts on its board, whoever signed them.
    pub fn posted(&self, posts: &[Post]) -> Self {
        let mut s = self.clone();
        s.posts.extend(posts.iter().map(|p| post_id(p.author as u64, &p.body)));
        s
    }
}

impl HouseLeg {
    /// Check the leg of the ledger `inst` that `st` states, whose account has this key, but for what `book` settles at the end: that the
    /// callers' accounts signed the transaction, and that the trades are the venues' (Lean `Host.Says` of `houseHost`).
    pub(super) fn check(&self, inst: &Root, solana: Option<&Chain>, keys: &DeviceKeys, book: &Book, st: &LegStatement) -> Result<(), String> {
        let named = |h: &House| wide(&short(&h.commitment()));
        if named(&self.before) != st.before || self.before.members.first() != Some(&self.key.owner) {
            return Err("not the house's state".into());
        }
        let (after, moved) = match &self.action {
            Action::Posts(posts) => {
                posts.iter().try_for_each(|p| p.check(inst, &st.key, &self.key, keys))?;
                (self.before.posted(posts), Vec::new())
            }
            Action::Calls { calls, paid, by } => {
                let (tx, touched) = match by {
                    Opening::Salt { number, exits, touched } => (tx_of(&salt(&st.key, calls, *number), exits, touched.iter().copied()), touched),
                    Opening::Message { message, called } => {
                        let chain = solana.ok_or("a message for a ledger that runs none")?;
                        if !instructs(chain, message, &st.key, &digest_of(&st.key, calls))? {
                            return Err("a message that does not ask for the calls".into());
                        }
                        (message_tx(chain, message, called)?, called)
                    }
                };
                if wide(&tx) != st.tx {
                    return Err("calls of another transaction".into());
                }
                // Whoever signed the transaction asked for the calls once.
                if touched.iter().filter(|k| wide(k) == st.key).count() != 1 {
                    return Err("a house with two legs in one transaction".into());
                }
                let r = self.before.run(st.slot, calls, paid)?;
                r.signers.iter().for_each(|k| book.calls(st.tx, *k));
                r.trades.iter().for_each(|(o, paid)| book.order(st.tx, o.pool, o.asset, &o.ask, *paid));
                (r.after, r.moved)
            }
        };
        if named(&after) != st.after {
            return Err("the house's state after".into());
        }
        let stated: Vec<(Asset, i128)> = st.deltas.iter().map(|d| (d.asset, d.delta as i128)).collect();
        if stated.iter().chain(&moved).any(|(a, _)| net(&stated, *a) != net(&moved, *a)) {
            return Err("the leg does not move what the calls do".into());
        }
        Ok(())
    }
}

/// The operands of a `mint`: the cell's name.
pub fn mint(name: &Name) -> Vec<u64> {
    let mut p = vec![0; 14];
    p.extend(name);
    p
}

/// What a capability derived from another grants (Lean `Cap.Grant`, whose root it has from its parent).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Grant {
    pub holder: u64,
    pub mask: u64,
    pub offset: u64,
    pub cap: u64,
    /// The last slot it is good in.
    pub expiry: u64,
}

impl Grant {
    /// The operands of a `derive` that lets the holder spend `spends` with the venue at `venue`, out of the owner's capability `parent`, which
    /// is at `epoch`.
    pub fn trades(&self, name: &Name, venue: &Key, spends: Asset, parent: &Name, epoch: u64) -> Vec<u64> {
        let scope = digest50_to_words(venue);
        let head = [self.holder, self.mask, self.offset, self.cap, self.expiry, 2, spends];
        [&head[..], &scope, name, &[OWNER, epoch], parent].concat()
    }
}

/// An order without a fee, as a house trades by.
pub fn order(pool: Key, asset: Asset, ask: Ask, until: u64) -> Order {
    Order { pool, asset, ask, fee: 0, until }
}

#[cfg(test)]
#[path = "home_tests.rs"]
mod tests;
