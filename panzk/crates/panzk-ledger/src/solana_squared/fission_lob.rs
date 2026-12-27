// SPDX-License-Identifier: AGPL-3.0-or-later
//! A limit-order book that makers and takers of one transaction trade on, and whose account moves once
//! (Lean `PanZk.Zkvm.ProofFission.Lob`).
//!
//! The book has [`SLOTS`] slots, each a resting quote of one maker of its ring, and its account holds what every quote needs: tokens for
//! an ask, lamports for a bid. An operation is a maker's, which puts its slot in a new state and settles what the old one held
//! ([`Quote`]: post, replace, take out what was paid, cancel), or a taker's ([`Ask`]), which goes through the other side's quotes by
//! price and then by time until it is used up. The proof has a lane for each quote that an order meets, and each lane looks at every
//! slot, so no order can be given a quote while a better one rests. As with the pools ([`super::fission`]) the book's one leg proves all of
//! a transaction's operations, and their digest ties them to what makers and takers signed.
//!
//! **Prices** are lamports for [`SCALE`] units of the token. What a taker is owed is rounded down and what a bid holds is rounded up, so
//! the escrow always has what the slots are owed (Lean `orderbook_backed`).
//!
//! **An order is filled whole or not at all**, as a pool's is. **The ring** is part of the account's key: a quote names its maker by a
//! number, and the receiver looks up whose account that is.

use std::sync::OnceLock;

use dsig_binfield::{BinZkProfile, Destination};

use super::fission::{self, Ask, PARTS, Pool, Terms, fee_of, moved};
use super::step::{LIMIT, Root, chain, narrow};
use super::{Asset, Digest, Key, LegStatement};
use crate::bushel_host::digest50;
use crate::sem_vm::{SemExecution, SemHidingPolicy, SemOutcome, SemProveOptions, SemVmError, SemVmProgram, SemVmZkProof, StateAbi};

pub mod personal;
pub mod shared;

const FUEL: u64 = 1 << 32;
/// Lean `lobPoolTag`.
const BOOK_TAG: u64 = u64::from_le_bytes(*b"lob-book");
/// Lean `slotCount`.
pub const SLOTS: usize = 8;
/// Prices are for this many units of the token (Lean `scale`).
pub const SCALE: u64 = 1_000_000;
/// The regions of the program: the end, a maker's operation, a taker's lane.
const END: u64 = 1;
const MAKE: u64 = 2;
const TAKE: u64 = 3;
/// The cell of the first operation.
const OPS_AT: u64 = 38;

/// The program, as Lean emits it.
pub fn book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/lob_fission.semstate"))
            .expect("the emitted book of an order book's operations loads");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 4, nouts: 7 }));
        b
    })
}

/// What an order book's account is under.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LobKey {
    /// Of takers alone.
    pub terms: Terms,
    pub asset: Asset,
    /// The accounts of the ring's makers. A quote names one by its number here and one more.
    pub makers: Vec<Key>,
}

impl LobKey {
    pub fn digest(&self) -> Digest {
        let words: Vec<u8> = self.terms.words().iter().chain([&self.asset]).flat_map(|w| w.to_le_bytes()).collect();
        digest50(b"solana-squared.vk.fissioned-orderbook/v1", &[book().book_digest(), &words, self.makers.as_flattened()])
    }

    /// The number that quotes name `maker` by.
    pub fn maker(&self, maker: &Key) -> Option<u64> {
        self.makers.iter().position(|k| k == maker).map(|i| i as u64 + 1)
    }
}

/// A resting quote, and what takers gave for it that its maker has not taken out: lamports for an ask, tokens for a bid.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Slot {
    /// `0` in a free slot.
    pub maker: u64,
    pub price: u64,
    /// Tokens still offered, or still wanted.
    pub qty: u64,
    /// When it was posted.
    pub seq: u64,
    pub owed: u64,
    pub ask: bool,
}

/// `⌈qty * price / SCALE⌉`.
fn cost(price: u64, qty: u64) -> u128 {
    (qty as u128 * price as u128).div_ceil(SCALE as u128)
}

impl Slot {
    /// What it holds of its maker's: lamports and tokens (Lean `quoteIn`, `baseIn`).
    pub fn holds(&self) -> [u128; 2] {
        if self.ask { [self.owed.into(), self.qty.into()] } else { [cost(self.price, self.qty), self.owed.into()] }
    }

    fn words(&self) -> [Root; 2] {
        [[self.maker, self.price, self.qty, self.seq << 1 | self.ask as u64], [self.owed, 0, 0, 0]]
    }
}

/// An order book (Lean `Orderbook`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Orderbook {
    /// The escrow, and beside it the takers' fees and the token's transfer fees.
    pub reserves: Pool,
    /// The place the next quote gets.
    pub next: u64,
    pub slots: [Slot; SLOTS],
}

/// What a maker asks its slot to be. `qty = 0` empties it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Quote {
    pub slot: u64,
    /// Tokens for lamports.
    pub ask: bool,
    pub price: u64,
    pub qty: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LobOp {
    Take { ask: Ask, limit: Option<u64> },
    Quote { maker: u64, quote: Quote },
}

impl From<Ask> for LobOp {
    fn from(ask: Ask) -> Self {
        LobOp::Take { ask, limit: None }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    /// What a taker is paid; `0` when its order is not filled.
    Paid(u64),
    /// What a maker gets back less what it puts in: lamports and tokens. Nothing when its quote is refused.
    Moved([i64; 2]),
}

impl Quote {
    /// The blocks of the operation in the digest of a proof's operations.
    pub fn blocks(&self, maker: u64, gained: [i64; 2]) -> Vec<Root> {
        vec![[self.ask as u64 | 0b110, self.price, self.qty, self.slot], [maker, gained[0] as u64, gained[1] as u64, 0]]
    }
}

impl LobOp {
    fn blocks(&self, a: &Answer) -> Vec<Root> {
        match (self, a) {
            (LobOp::Take { ask, limit }, Answer::Paid(n)) => fission::blocks(ask, limit.map(u128::from), *n),
            (LobOp::Quote { maker, quote }, Answer::Moved(g)) => quote.blocks(*maker, *g),
            _ => unreachable!("an answer of another kind of operation"),
        }
    }

    fn region(&self) -> u64 {
        if matches!(self, LobOp::Take { .. }) { TAKE } else { MAKE }
    }
}

/// What the lanes of one operation read.
#[derive(Clone, Debug)]
pub(super) struct Taken {
    answer: Answer,
    op: [u64; 8],
    /// The last word of each, the next region, is filled in when all are known.
    steps: Vec<Root>,
}

impl Orderbook {
    /// A book without quotes or funds.
    pub const EMPTY: Orderbook = Orderbook {
        reserves: Pool { lamports: 0, tokens: 0, fees: 0, withheld: 0 },
        next: 0,
        slots: [Slot { maker: 0, price: 0, qty: 0, seq: 0, owed: 0, ask: false }; SLOTS],
    };

    /// Lean `Lob.commitOf`.
    pub fn commitment(&self) -> Root {
        let slots = self.slots.iter().flat_map(Slot::words);
        chain(&[self.reserves.words(), [self.next, 0, 0, BOOK_TAG]].into_iter().chain(slots).collect::<Vec<_>>())
    }

    /// The lamports and the tokens its account must have.
    pub fn holds(&self) -> [u64; 2] {
        self.reserves.holds()
    }

    /// Lean `Orderbook.Ok`.
    pub fn ok(&self) -> bool {
        self.reserves.ok() && self.next < LIMIT && self.slots.iter().all(|s| s.price < LIMIT && s.qty < LIMIT && s.seq < LIMIT && s.owed < LIMIT)
    }

    /// Whether the escrow has what the slots hold (Lean `Backed`): every book that began empty is.
    pub fn backed(&self) -> bool {
        let sum = |i: usize| self.slots.iter().map(|s| s.holds()[i]).sum::<u128>();
        sum(0) <= self.reserves.lamports.into() && sum(1) <= self.reserves.tokens.into()
    }

    /// Carry out `op` (Lean `Lob.step`). `None` for one no lane takes: with a number over the limit.
    pub(super) fn apply(&mut self, t: &Terms, op: &LobOp) -> Option<Taken> {
        match op {
            LobOp::Take { ask, limit } => self.take(t, ask, *limit),
            LobOp::Quote { maker, quote } => self.quote(*maker, quote),
        }
    }

    fn quote(&mut self, maker: u64, q: &Quote) -> Option<Taken> {
        if q.price >= LIMIT || q.qty >= LIMIT {
            return None;
        }
        let old = self.slots.get(q.slot as usize).filter(|_| q.slot < SLOTS as u64);
        let was = old.copied().unwrap_or_default();
        let new = if q.qty == 0 { Slot::default() } else { Slot { maker, price: q.price, qty: q.qty, seq: self.next, owed: 0, ask: q.ask } };
        let small = |x: u128| u64::try_from(x).ok().filter(|n| *n < LIMIT);
        // What the two quantities cost, if they are bids.
        let bid = |s: &Slot| small(if s.ask { 0 } else { cost(s.price, s.qty) });
        let (was_cost, new_cost) = (bid(&was)?, bid(&new)?);
        let (out, inn) = (was.holds().map(|n| n as u64), new.holds().map(|n| n as u64));
        let crosses = |(i, s): (usize, &Slot)| {
            i as u64 != q.slot && s.qty != 0 && s.ask != q.ask && !(if q.ask { s.price < q.price } else { q.price < s.price })
        };
        let r = self.reserves;
        // One balance after, if it can be.
        let turn = |have: u64, apart: u64, i: usize| {
            let g = have + inn[i];
            (g + apart < LIMIT).then(|| g.checked_sub(out[i])).flatten()
        };
        let after = turn(r.lamports, r.fees, 0).zip(turn(r.tokens, r.withheld, 1));
        let own = was.qty == 0 && was.owed == 0 || was.maker == maker;
        let good = q.qty == 0 || q.price != 0 && !self.slots.iter().enumerate().any(crosses);
        let mut gained = [0; 2];
        if let Some((lamports, tokens)) = after.filter(|_| old.is_some() && own && good && self.next + 1 < LIMIT) {
            gained = std::array::from_fn(|i| out[i] as i64 - inn[i] as i64);
            self.reserves = Pool { lamports, tokens, ..r };
            self.next += (q.qty != 0) as u64;
            self.slots[q.slot as usize] = new;
        }
        let op = [q.ask as u64 | 0b110, q.price, q.qty, q.slot, maker, 0, 0, 0];
        Some(Taken { answer: Answer::Moved(gained), op, steps: vec![[was_cost, new_cost, 0, 0]] })
    }

    fn take(&mut self, t: &Terms, ask: &Ask, limit: Option<u64>) -> Option<Taken> {
        let Ask { sell, amount, least } = *ask;
        if t.fee.parts > PARTS || t.transfer.parts > PARTS || amount >= LIMIT {
            return None;
        }
        let (into, out_of) = if sell { (t.transfer, t.fee) } else { (t.fee, t.transfer) };
        let (raw_in, fee_in) = fee_of(into, amount);
        let net = amount - fee_in;
        let mut work = self.slots;
        let (mut used, mut gross) = (0u64, 0u64);
        let mut steps = Vec::new();
        let filled = loop {
            let rem = net - used;
            let rank = |s: &Slot| (if sell { !s.price } else { s.price }, s.seq);
            let best = work.iter_mut().filter(|s| s.qty != 0 && s.ask != sell).min_by_key(|s| rank(s));
            let found = best.is_some();
            let mut none = Slot::default();
            let s = best.unwrap_or(&mut none);
            let whole = if sell { s.qty <= rem } else { cost(s.price, s.qty) <= rem.into() };
            // The quotient, what the taker gives and what it gets.
            let (x, give, get) = if sell {
                let give = s.qty.min(rem);
                let x = u64::try_from(give as u128 * s.price as u128 / SCALE as u128).ok()?;
                (x, give, x)
            } else if whole {
                let x = cost(s.price, s.qty) as u64;
                (x, x, s.qty)
            } else {
                let x = u64::try_from((rem as u128 * SCALE as u128).checked_div(s.price.into())?).ok()?;
                (x, rem, x)
            };
            let owed = s.owed + give;
            let past = limit.is_some_and(|l| if sell { s.price < l } else { l < s.price });
            let live = found && !past && owed < LIMIT;
            (s.qty, s.owed) = (s.qty - if sell { give } else { get }, owed);
            used += give;
            gross = gross.checked_add(get).filter(|g| *g < LIMIT && get < LIMIT)?;
            let (raw_out, fee_out) = fee_of(out_of, gross);
            steps.push([x, raw_out, whole as u64, 0]);
            if !live {
                break None;
            }
            if used == net {
                break Some(fee_out);
            }
        };
        let (mut a, mut b) = ((self.reserves.lamports, self.reserves.fees), (self.reserves.tokens, self.reserves.withheld));
        if sell {
            std::mem::swap(&mut a, &mut b);
        }
        let mut paid = 0;
        if let Some(fee_out) = filled {
            let out = gross - fee_out;
            if a.0 + a.1 + amount < LIMIT && least <= out && out != 0 && gross <= b.0 {
                a = (a.0 + net, a.1 + fee_in);
                b = (b.0 - gross, b.1 + fee_out);
                if sell {
                    std::mem::swap(&mut a, &mut b);
                }
                self.reserves = Pool { lamports: a.0, fees: a.1, tokens: b.0, withheld: b.1 };
                (self.slots, paid) = (work, out);
            }
        }
        let op = [fission::how(ask, limit.is_some()), amount, least, raw_in, limit.unwrap_or(0), 0, 0, 0];
        Some(Taken { answer: Answer::Paid(paid), op, steps })
    }
}

/// A leg of an order book's account: the proof of the operations it took.
#[derive(Clone, Debug)]
pub struct LobLeg {
    pub key: LobKey,
    pub orders: u64,
    /// The digest of the operations with their answers.
    pub fills: Root,
    pub ret0: u64,
    pub fuel_out: u64,
    pub proof: SemVmZkProof,
}

/// What a run of operations comes to.
#[derive(Clone, Debug)]
pub struct Outcome {
    pub after: Orderbook,
    pub answers: Vec<Answer>,
    /// What the book's account gained in lamports and in its token.
    pub gained: [i64; 2],
    /// Lanes: one a maker's operation, and one for each quote a taker's order meets, or for finding none.
    pub steps: usize,
}

fn arena(book: &Orderbook, ops: &[LobOp], taken: &[Taken]) -> Vec<u64> {
    let steps_at = OPS_AT + 4 * taken.len() as u64;
    let mut a = [book.reserves.words(), [book.next, 0, 0, 0]].concat();
    a.extend(book.slots.iter().flat_map(Slot::words).flatten());
    a.extend([OPS_AT, steps_at, ops.first().map_or(END, LobOp::region), 0]);
    a.extend(taken.iter().flat_map(|t| t.op));
    for (i, t) in taken.iter().enumerate() {
        let after = ops.get(i + 1).map_or(END, LobOp::region);
        for (j, s) in t.steps.iter().enumerate() {
            a.extend([s[0], s[1], s[2], if j + 1 < t.steps.len() { TAKE } else { after }]);
        }
    }
    a
}

/// Run the program on operations, from what its lanes read.
fn execute(key: &LobKey, at: &Orderbook, ops: &[LobOp], taken: &[Taken]) -> Result<SemExecution, SemVmError> {
    book().execute_with_args(0, 0, 0, &key.terms.words(), FUEL, at.commitment(), arena(at, ops, taken))
}

fn apply_all(key: &LobKey, at: &Orderbook, ops: &[LobOp]) -> Option<(Orderbook, Vec<Taken>)> {
    if !at.ok() {
        return None;
    }
    let mut after = *at;
    let taken = ops.iter().map(|o| after.apply(&key.terms, o)).collect::<Option<_>>()?;
    Some((after, taken))
}

/// Run `ops` on the book `at`, in order.
pub fn run(key: &LobKey, at: &Orderbook, ops: &[LobOp]) -> Result<(Outcome, SemExecution), SemVmError> {
    let refuse = |e: &str| SemVmError::Execution(e.into());
    let (after, taken) = apply_all(key, at, ops).filter(|t| !t.1.is_empty()).ok_or(refuse("operations the book has no lane for"))?;
    let exec = execute(key, at, ops, &taken)?;
    if exec.statement.outcome != SemOutcome::Ok || exec.statement.settled_root != after.commitment() {
        return Err(refuse("the program does not take these operations so"));
    }
    let gained = std::array::from_fn(|i| after.holds()[i].wrapping_sub(at.holds()[i]) as i64);
    let steps = taken.iter().map(|t| t.steps.len()).sum();
    Ok((Outcome { after, answers: taken.iter().map(|t| t.answer).collect(), gained, steps }, exec))
}

/// The book after `ops`, and the answer to each, with nothing proved.
pub fn replay(key: &LobKey, at: &Orderbook, ops: &[LobOp]) -> Option<(Orderbook, Vec<Answer>)> {
    let (after, taken) = apply_all(key, at, ops)?;
    Some((after, taken.iter().map(|t| t.answer).collect()))
}

/// The book after takers' orders without a limit, and what each was paid.
pub fn replay_asks(key: &LobKey, at: &Orderbook, asks: &[Ask]) -> Option<(Orderbook, Vec<u64>)> {
    let (after, answers) = replay(key, at, &asks.iter().map(|a| (*a).into()).collect::<Vec<_>>())?;
    Some((after, answers.iter().map(|a| if let Answer::Paid(n) = a { *n } else { 0 }).collect()))
}

/// Prove that `ops` take the book `at` where [`run`] does.
pub fn prove(key: &LobKey, at: &Orderbook, ops: &[LobOp], profile: BinZkProfile, entropy: [u8; 32]) -> Result<(Outcome, LobLeg), SemVmError> {
    let (outcome, exec) = run(key, at, ops)?;
    let s = &exec.statement;
    let fills = chain(&ops.iter().zip(&outcome.answers).flat_map(|(o, a)| o.blocks(a)).collect::<Vec<_>>());
    let proof = book().prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(profile, Destination::Offchain), entropy))?;
    let leg = LobLeg { key: key.clone(), orders: ops.len() as u64, fills, ret0: s.ret0, fuel_out: s.fuel_out, proof };
    debug_assert_eq!(leg.statement(&at.commitment(), &outcome.after.commitment(), &outcome.gained), *s);
    Ok((outcome, leg))
}

impl LobLeg {
    fn statement(&self, before: &Root, after: &Root, gained: &[i64; 2]) -> crate::sem_vm::SemVmStatement {
        fission::statement(&self.key.terms, self.orders, &self.fills, [self.ret0, self.fuel_out], before, after, gained)
    }

    /// Check that the leg's operations take the book committed by `before` to the one committed by `after`, and move `gained` into its
    /// account (Lean `lobFissionBook_sound`).
    pub fn verify(&self, before: &Root, after: &Root, gained: &[i64; 2], profile: BinZkProfile) -> Result<(), SemVmError> {
        crate::checked::vm(book(), &self.statement(before, after, gained), &self.proof, profile, None)
    }

    /// Check the leg of a book's account that `st` states. The account's key is compared by the caller.
    pub fn verify_leg(&self, st: &LegStatement, profile: BinZkProfile) -> Result<(), String> {
        let root = |d: &Digest| narrow(d).ok_or("a book's commitment has 32 bytes");
        let gained = moved(st, self.key.asset)?;
        self.verify(&root(&st.before)?, &root(&st.after)?, &gained, profile).map_err(|e| format!("an order book's operations: {e:?}"))
    }
}

// --- Makers' operations ---

/// A quote its maker signs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MakerOrder {
    /// The book's account.
    pub book: Key,
    pub asset: Asset,
    /// The maker's number in the book's ring.
    pub maker: u64,
    pub quote: Quote,
    /// Lamports the maker pays the proposer, whether its quote is taken or refused.
    pub fee: u64,
    /// The last slot of the ledger it is good in.
    pub until: u64,
}

impl MakerOrder {
    /// What the owner of the account `owner` signs, `ledger` being the instance. The account's nonce makes it good once.
    pub(super) fn digest(&self, ledger: &Digest, owner: &Key, nonce: u64) -> Digest {
        let q = &self.quote;
        let words = [self.asset, self.maker, q.slot, q.ask as u64, q.price, q.qty, self.fee, self.until, nonce];
        let words: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        digest50(b"solana-squared.quote/v1", &[ledger, &self.book, owner, &words])
    }

    /// What the owner of `owner` signs for the step ledger `inst`.
    pub fn signed_digest(&self, inst: &Root, owner: &Root, nonce: u64) -> Digest {
        self.digest(&super::step::wide(inst), &super::step::wide(owner), nonce)
    }

    /// What the maker's account moves when the book answers with `gained`.
    pub fn moves(&self, gained: [i64; 2]) -> Option<[i64; 2]> {
        let fee = i64::try_from(self.fee).ok().filter(|f| *f < LIMIT as i64)?;
        Some([gained[0].checked_sub(fee)?, gained[1]])
    }
}

/// A leg of a maker's account by its quote.
#[derive(Clone, Debug)]
pub struct MakerFilled {
    pub signer: [u8; 32],
    pub order: MakerOrder,
    pub signature: [u8; 64],
    /// What the maker got back less what it put in.
    pub gained: [i64; 2],
}

#[cfg(test)]
#[path = "fission_lob_tests.rs"]
mod tests;
