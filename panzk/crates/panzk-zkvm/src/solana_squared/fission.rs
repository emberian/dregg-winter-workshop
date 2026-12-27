// SPDX-License-Identifier: AGPL-3.0-or-later
//! A constant-product pool that many orders of one transaction trade with, and whose account moves once
//! (Lean `PanZk.Zkvm.ProofFission`).
//!
//! The pool is an account of the ledger under the key [`PoolKey`]: its commitment is of its reserves ([`Pool`]), and its one leg in
//! the transaction is a proof that some orders, in some order, take the one commitment to the other and move what the leg moves.
//! The proof is of Lean's `cpmmFissionBook`, one lane an order, so the ledger's tree is opened at the pool once however many
//! orders there are. An order the pool would pay less than its owner takes leaves the pool as it was, and is a lane as well.
//!
//! **Whose orders they are.** An owner signs an [`Order`] before anybody knows what it will be paid. The leg of the owner's account
//! ([`Filled`]) shows the signature and moves what the order was paid; the pool's proof has as a public output the digest of its
//! orders with what each was paid. A receiver ([`Book`]) makes that digest again from the legs it saw. So every order of the proof
//! is one its owner signed, at the pool's price, and each leg by an order is of an order in the proof.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

use dsig_binfield::{BinZkProfile, Destination};

use super::basket_market::Store;
use super::fission_child::ProvedPool;
use super::fission_clmm::ranges::OrdersLeg;
use super::fission_lob::{LobLeg, MakerFilled};
use super::step::claims::leg_usage;
use super::step::{LIMIT, Root, chain, h, narrow, orders, wide};
use super::{Asset, Delta, Digest, Key, LegStatement, NATIVE};
use crate::bushel_host::digest50;
use crate::sem_vm::{SemExecution, SemHidingPolicy, SemOutcome, SemProveOptions, SemVmError, SemVmProgram, SemVmStatement, SemVmZkProof, StateAbi};

/// Rates are parts of this many (Lean `den`).
pub const PARTS: u64 = 10_000;
const FUEL: u64 = 1 << 32;
/// Lean `poolTag`.
const POOL_TAG: Root = [u64::from_le_bytes(*b"cpm-pool"), 0, 0, 0];

/// The program, as Lean emits it.
pub fn book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../artifacts/sem_vm/cpmm_fission.semstate"))
            .expect("the emitted book of orders loads");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 4, nouts: 7 }));
        b
    })
}

/// A fee of `parts` of [`PARTS`], rounded up, and never over `cap`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rate {
    pub parts: u64,
    pub cap: u64,
}

/// What a pool takes of an order (Lean `Terms`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Terms {
    /// The pool's own fee, of the lamports that come in or go out.
    pub fee: Rate,
    /// The transfer fee of the pool's token, as Token-2022 takes it of what is sent.
    pub transfer: Rate,
}

impl Terms {
    pub(super) fn words(&self) -> Root {
        [self.fee.parts, self.fee.cap, self.transfer.parts, self.transfer.cap]
    }

    /// Lean `Terms.Ok`.
    fn ok(&self) -> bool {
        self.fee.parts <= PARTS && self.transfer.parts <= PARTS
    }
}

/// What a pool's account is under.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolKey {
    pub terms: Terms,
    pub asset: Asset,
}

impl PoolKey {
    pub fn digest(&self) -> Digest {
        let words: Vec<u8> = self.terms.words().iter().chain([&self.asset]).flat_map(|w| w.to_le_bytes()).collect();
        digest50(b"solana-squared.vk.fissioned-pool/v1", &[book().book_digest(), &words])
    }
}

/// A pool: its reserves, and beside them what its fees and its token's transfer fees came to (Lean `Pool`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pool {
    pub lamports: u64,
    pub tokens: u64,
    pub fees: u64,
    pub withheld: u64,
}

/// An order as the pool sees it (Lean `Order`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ask {
    /// Tokens for lamports; otherwise lamports for tokens.
    pub sell: bool,
    pub amount: u64,
    /// The least its owner takes for `amount`.
    pub least: u64,
}

/// `⌈amount * r⌉` before and after the cap.
pub(super) fn fee_of(r: Rate, amount: u64) -> (u64, u64) {
    let f = (amount as u128 * r.parts as u128).div_ceil(PARTS as u128) as u64;
    (f, f.min(r.cap))
}

impl Pool {
    pub(super) fn words(&self) -> Root {
        [self.lamports, self.tokens, self.fees, self.withheld]
    }

    /// Lean `Pool.commitment`.
    pub fn commitment(&self) -> Root {
        h(self.words(), POOL_TAG)
    }

    /// The lamports and the tokens its account must have.
    pub fn holds(&self) -> [u64; 2] {
        [self.lamports.saturating_add(self.fees), self.tokens.saturating_add(self.withheld)]
    }

    /// Lean `Pool.Ok`.
    pub(super) fn ok(&self) -> bool {
        self.holds().iter().all(|h| *h < LIMIT)
    }

    /// Take `ask` (Lean `fill`): what it is paid, which is `0` when the pool stays as it was. Returned too are the two blocks the
    /// lane reads. `None` for an order no lane takes: one over the limit, or to a pool without reserves.
    pub(super) fn take(&mut self, t: &Terms, ask: &Ask) -> Option<(u64, [Root; 2])> {
        if !t.ok() || !self.ok() {
            return None;
        }
        let (mut a, mut b) = ((self.lamports, self.fees), (self.tokens, self.withheld));
        let (mut into, mut out_of) = (t.fee, t.transfer);
        if ask.sell {
            std::mem::swap(&mut a, &mut b);
            std::mem::swap(&mut into, &mut out_of);
        }
        if ask.amount >= LIMIT {
            return None;
        }
        let (raw_in, fee_in) = fee_of(into, ask.amount);
        let net = ask.amount - fee_in;
        let grown = a.0 + net;
        let quote = (b.0 as u128 * net as u128).checked_div(grown as u128)? as u64;
        let (raw_out, fee_out) = fee_of(out_of, quote);
        let out = quote - fee_out;
        let filled = grown + a.1 + fee_in < LIMIT && ask.least <= out && out != 0;
        if filled {
            a = (grown, a.1 + fee_in);
            b = (b.0 - quote, b.1 + fee_out);
            if ask.sell {
                std::mem::swap(&mut a, &mut b);
            }
            *self = Pool { lamports: a.0, fees: a.1, tokens: b.0, withheld: b.1 };
        }
        Some((if filled { out } else { 0 }, [[ask.sell as u64, ask.amount, ask.least, raw_in], [quote, raw_out, 0, 0]]))
    }
}

/// An order with what it was paid, as the proof's digest has it.
fn block(ask: &Ask, paid: u64) -> Root {
    [ask.sell as u64, ask.amount, ask.least, paid]
}

/// The first word of an order's block, for the pools that take orders with a price limit: bit 1 says that there is one.
pub(super) fn how(ask: &Ask, limited: bool) -> u64 {
    ask.sell as u64 | (limited as u64) << 1
}

/// An order with what it was paid, as the digest of a pool that takes limits has it (Lean `Slip.blocks`): one without a limit is
/// what [`block`] makes of it, and a limit is a second block.
pub(super) fn blocks(ask: &Ask, limit: Option<u128>, paid: u64) -> Vec<Root> {
    let mut l = vec![block(ask, paid)];
    if let Some(p) = limit {
        l[0][0] = how(ask, true);
        l.push([p as u64, (p >> 64) as u64, 0, 0]);
    }
    l
}

/// A leg of a pool's account: the proof of the orders it took.
#[derive(Clone, Debug)]
pub struct PoolLeg {
    pub key: PoolKey,
    /// The pool before them. The proof is of its commitment; the vault's program, which runs the order itself, is given it.
    pub pool: Pool,
    pub orders: u64,
    /// The digest of the orders with what each was paid.
    pub fills: Root,
    pub ret0: u64,
    pub fuel_out: u64,
    pub proof: SemVmZkProof,
}

/// What a run of orders comes to.
#[derive(Clone, Debug)]
pub struct Outcome {
    pub after: Pool,
    /// What each order was paid.
    pub paid: Vec<u64>,
    /// What the pool's account gained in lamports and in its token.
    pub gained: [i64; 2],
}

fn arena(pool: &Pool, blocks: &[[Root; 2]]) -> Vec<u64> {
    let mut a = pool.words().to_vec();
    a.extend([blocks.len() as u64, 0, 0, 0]);
    a.extend(blocks.as_flattened().as_flattened());
    a
}

/// Run the book on orders, from the blocks its lanes read.
fn execute(key: &PoolKey, pool: &Pool, blocks: &[[Root; 2]]) -> Result<SemExecution, SemVmError> {
    book().execute_with_args(0, 0, 0, &key.terms.words(), FUEL, pool.commitment(), arena(pool, blocks))
}

/// Run `asks` on `pool`, in order.
pub fn run(key: &PoolKey, pool: &Pool, asks: &[Ask]) -> Result<(Outcome, SemExecution), SemVmError> {
    let refuse = |e: &str| SemVmError::Execution(e.into());
    let mut after = *pool;
    let (paid, blocks): (Vec<_>, Vec<_>) = asks
        .iter()
        .map(|o| after.take(&key.terms, o))
        .collect::<Option<Vec<_>>>()
        .filter(|l| !l.is_empty())
        .ok_or(refuse("orders the pool has no lane for"))?
        .into_iter()
        .unzip();
    let exec = execute(key, pool, &blocks)?;
    if exec.statement.outcome != SemOutcome::Ok || exec.statement.settled_root != after.commitment() {
        return Err(refuse("the book does not take these orders so"));
    }
    let gained = std::array::from_fn(|i| after.holds()[i].wrapping_sub(pool.holds()[i]) as i64);
    Ok((Outcome { after, paid, gained }, exec))
}

/// The pool after `asks`, and what each was paid, with nothing proved: what a receiver that has the orders can do itself.
pub fn replay(key: &PoolKey, pool: &Pool, asks: &[Ask]) -> Option<(Pool, Vec<u64>)> {
    if !key.terms.ok() || !pool.ok() {
        return None;
    }
    let mut after = *pool;
    let paid = asks.iter().map(|o| after.take(&key.terms, o).map(|t| t.0)).collect::<Option<_>>()?;
    Some((after, paid))
}

/// Prove that `asks` take `pool` where [`run`] does.
pub fn prove(key: &PoolKey, pool: &Pool, asks: &[Ask], profile: BinZkProfile, entropy: [u8; 32]) -> Result<(Outcome, PoolLeg), SemVmError> {
    let (outcome, exec) = run(key, pool, asks)?;
    let s = &exec.statement;
    let fills = chain(&asks.iter().zip(&outcome.paid).map(|(o, p)| block(o, *p)).collect::<Vec<_>>());
    let proof = book().prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(profile, Destination::Offchain), entropy))?;
    let leg = PoolLeg { key: *key, pool: *pool, orders: asks.len() as u64, fills, ret0: s.ret0, fuel_out: s.fuel_out, proof };
    debug_assert_eq!(leg.statement(&pool.commitment(), &outcome.after.commitment(), &outcome.gained), *s);
    Ok((outcome, leg))
}

/// What a venue's proof states: `orders` with the digest `fills` take its commitment from `before` to `after` under `terms`, and
/// its account gains `gained`.
pub(super) fn statement(
    terms: &Terms, orders: u64, fills: &Root, [ret0, fuel_out]: [u64; 2], before: &Root, after: &Root, gained: &[i64; 2],
) -> SemVmStatement {
    SemVmStatement {
        entry_region: 0,
        arg0: 0,
        arg1: 0,
        fuel_limit: FUEL,
        pre_root: *before,
        ret0,
        fuel_out,
        outcome: SemOutcome::Ok,
        settled_root: *after,
        args: terms.words().to_vec(),
        outs: [&[orders, gained[0] as u64, gained[1] as u64][..], fills].concat(),
    }
}

impl PoolLeg {
    fn statement(&self, before: &Root, after: &Root, gained: &[i64; 2]) -> SemVmStatement {
        statement(&self.key.terms, self.orders, &self.fills, [self.ret0, self.fuel_out], before, after, gained)
    }

    /// Check that the leg's orders take the pool committed by `before` to the one committed by `after`, and move `gained` into its
    /// account (Lean `cpmmFissionBook_sound`).
    pub fn verify(&self, before: &Root, after: &Root, gained: &[i64; 2], profile: BinZkProfile) -> Result<(), SemVmError> {
        crate::checked::vm(book(), &self.statement(before, after, gained), &self.proof, profile, None)
    }

    /// Check the leg of a pool's account that `st` states. The account's key is compared by the caller.
    pub fn verify_leg(&self, st: &LegStatement, profile: BinZkProfile) -> Result<(), String> {
        let root = |d: &Digest| narrow(d).ok_or("a pool's commitment has 32 bytes");
        let gained = moved(st, self.key.asset)?;
        self.verify(&root(&st.before)?, &root(&st.after)?, &gained, profile).map_err(|e| format!("a pool's orders: {e:?}"))
    }
}

/// What a leg moves in lamports and in `asset`, when it moves nothing else.
pub(super) fn moved(st: &LegStatement, asset: Asset) -> Result<[i64; 2], String> {
    if asset == NATIVE || st.deltas.iter().any(|d| d.asset != NATIVE && d.asset != asset && d.delta != 0) {
        return Err("a leg of an asset the pool does not have".into());
    }
    let sum = |a| st.deltas.iter().filter(|d| d.asset == a).try_fold(0i64, |s, d| s.checked_add(d.delta)).ok_or("an amount");
    Ok([sum(NATIVE)?, sum(asset)?])
}

// --- Orders ---

/// An order its owner signs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Order {
    /// The pool's account.
    pub pool: Key,
    pub asset: Asset,
    pub ask: Ask,
    /// Lamports the owner pays the proposer, filled or not.
    pub fee: u64,
    /// The last slot it is good in.
    pub until: u64,
}

impl Order {
    /// What the owner of the account `st` states a leg of signs, `usage` naming the ledger. The account's nonce makes it good once.
    fn digest(&self, ledger: &Digest, owner: &Key, nonce: u64) -> Digest {
        let words = [self.asset, self.ask.sell as u64, self.ask.amount, self.ask.least, self.fee, self.until, nonce];
        let words: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        digest50(b"solana-squared.pool-order/v1", &[ledger, &self.pool, owner, &words])
    }

    /// What the owner of `owner` signs for the step ledger `inst`.
    pub fn signed_digest(&self, inst: &Root, owner: &Root, nonce: u64) -> Digest {
        self.digest(&wide(inst), &wide(owner), nonce)
    }

    /// What an account whose order was paid `paid` moves: lamports and tokens. `0`: it was not filled.
    pub fn moves(&self, paid: u64) -> Option<[i64; 2]> {
        let [amount, paid, fee] = [self.ask.amount, paid, self.fee].map(|n| i64::try_from(n).ok().filter(|n| *n < LIMIT as i64));
        let (amount, paid, fee) = (amount?, paid?, fee?);
        Some(match (paid, self.ask.sell) {
            (0, _) => [-fee, 0],
            (_, true) => [paid - fee, -amount],
            (_, false) => [-amount - fee, paid],
        })
    }
}

/// A leg of an owner's account by its order.
#[derive(Clone, Debug)]
pub struct Filled {
    pub signer: [u8; 32],
    pub order: Order,
    pub signature: [u8; 64],
    /// What the order was paid.
    pub paid: u64,
}

/// A leg of an owner's account by an order with a price limit: the pool may not go past it. A concentrated pool's is the square root
/// of its price in Q64.64, an order book's its price; a constant-product pool has none.
#[derive(Clone, Debug)]
pub struct Limited {
    pub filled: Filled,
    pub limit: u128,
}

impl Order {
    /// [`Self::digest`] of the order with a limit.
    fn limited_digest(&self, ledger: &Digest, owner: &Key, nonce: u64, limit: u128) -> Digest {
        digest50(b"solana-squared.limit-order/v1", &[&self.digest(ledger, owner, nonce), &limit.to_le_bytes()])
    }

    /// What the owner of `owner` signs for the step ledger `inst` when the order has a limit.
    pub fn signed_limited_digest(&self, inst: &Root, owner: &Root, nonce: u64, limit: u128) -> Digest {
        self.limited_digest(&wide(inst), &wide(owner), nonce, limit)
    }
}

/// A transaction, a venue's account in it and its token.
type Place = (Digest, Key, Asset);

/// Orders in their order: how many, and the blocks they and their answers make.
#[derive(Clone, Debug, Default)]
struct Slips {
    orders: u64,
    blocks: Vec<Root>,
}

/// What a venue's proof says of its orders, and the accounts of its makers.
#[derive(Clone, Debug)]
struct Proved {
    orders: u64,
    fills: Root,
    makers: Vec<Key>,
}

/// The orders of the legs a receiver saw, and what the venues' proofs say of theirs.
#[derive(Debug, Default)]
pub struct Book {
    pub(super) flow: RefCell<Option<std::sync::Arc<super::shielded_amm::OpenedFlow>>>,
    filled: RefCell<BTreeMap<Place, Slips>>,
    venues: RefCell<BTreeMap<Place, Proved>>,
    /// How many of a place's orders one-time keys signed ([`Self::ordered`]), and the venues whose proof another proof takes in ([`Self::proved`]).
    ordered: RefCell<BTreeMap<Place, u64>>,
    taken: RefCell<BTreeSet<Place>>,
    /// The makers whose quotes were seen: the number each quote names, and the account whose leg it is.
    makers: RefCell<Vec<(Place, u64, Key)>>,
    /// What private children pay for their orders, less what was delivered for them: by transaction and order, the lamports of each.
    owed: RefCell<BTreeMap<(Digest, Root, u64), i64>>,
    /// What the legs of markets of baskets leave to their stores, less what the stores moved: by transaction, market and asset.
    stores: RefCell<BTreeMap<Place, i128>>,
    /// The notes made of what others paid in, by transaction, account of notes and commitment, and those that boxes asked for ([`super::note_box`]).
    noted: RefCell<BTreeMap<(Digest, Key, [u8; 32]), u64>>,
    boxed: RefCell<BTreeMap<(Digest, Key, [u8; 32]), u64>>,
    /// The accounts whose legs' proofs sign their transactions, and those whose word a house's calls are ([`super::home`]).
    signed: RefCell<BTreeSet<(Digest, Key)>>,
    called: RefCell<BTreeSet<(Digest, Key)>>,
    /// Where a batch of a flow curve's orders crossed what they do not have of each other ([`Self::crossing`]), and the trades of self-funding venues, by transaction and token:
    /// what the venue's account took in of lamports and of the token ([`Self::traded`]).
    crossings: RefCell<BTreeSet<Place>>,
    traded: RefCell<BTreeMap<(Digest, Asset), Vec<(i128, i128)>>>,
}

impl Book {
    /// Check the leg of an owner's account, but for what [`Self::settle`] checks.
    pub(super) fn filled(&self, ledger: &Digest, st: &LegStatement, f: &Filled) -> Result<(), String> {
        self.owners(st, f, None, &f.order.digest(ledger, &st.key, st.nonce))
    }

    /// Check the leg of an account under one-time keys by an order that its holder signed, but for what [`Self::settle`] checks.
    pub(super) fn ordered(&self, inst: &Root, vk: &Digest, st: &LegStatement, f: &orders::Filled) -> Result<(), String> {
        let claim = narrow(&st.tx).and_then(|tx| f.claim(&tx)?.digest(inst)).ok_or("an order that is not paid so")?;
        if wide(&claim) != leg_usage(inst, vk, st) {
            return Err("another leg than the order's".into());
        }
        if !f.good(inst) {
            return Err("an order that its owner did not sign, or past its last slot".into());
        }
        let at = (st.tx, wide(&f.order.market), f.order.asset);
        *self.ordered.borrow_mut().entry(at).or_default() += 1;
        self.add(at, vec![f.slip()]);
        Ok(())
    }

    /// [`Self::filled`] for an order with a limit.
    pub(super) fn limited(&self, ledger: &Digest, st: &LegStatement, l: &Limited) -> Result<(), String> {
        self.owners(st, &l.filled, Some(l.limit), &l.filled.order.limited_digest(ledger, &st.key, st.nonce, l.limit))
    }

    fn owners(&self, st: &LegStatement, f: &Filled, limit: Option<u128>, signed: &Digest) -> Result<(), String> {
        if !super::operator::signed_by(&f.signer, signed, &f.signature) {
            return Err("the owner's signature of an order".into());
        }
        orders_leg(st, f.order.until, f.order.asset, f.order.moves(f.paid))?;
        self.add((st.tx, f.order.pool, f.order.asset), blocks(&f.order.ask, limit, f.paid));
        Ok(())
    }

    /// Check the leg of a maker's account by its quote, but for what [`Self::settle`] checks.
    pub(super) fn quoted(&self, ledger: &Digest, st: &LegStatement, m: &MakerFilled) -> Result<(), String> {
        if !super::operator::signed_by(&m.signer, &m.order.digest(ledger, &st.key, st.nonce), &m.signature) {
            return Err("the maker's signature of a quote".into());
        }
        orders_leg(st, m.order.until, m.order.asset, m.order.moves(m.gained))?;
        let at = (st.tx, m.order.book, m.order.asset);
        self.makers.borrow_mut().push((at, m.order.maker, st.key));
        self.add(at, m.order.quote.blocks(m.order.maker, m.gained));
        Ok(())
    }

    fn add(&self, at: Place, blocks: Vec<Root>) {
        let mut all = self.filled.borrow_mut();
        let slips = all.entry(at).or_default();
        slips.orders += 1;
        slips.blocks.extend(blocks);
    }

    /// An order of a leg that shows by itself what it asks ([`super::shielded_amm`]), and what it was paid.
    pub(super) fn order(&self, tx: Digest, pool: Key, asset: Asset, ask: &Ask, paid: u64) {
        self.add((tx, pool, asset), vec![block(ask, paid)]);
    }

    /// The order that a batch of a flow curve's orders leaves for the grains that they do not have of each other, and what it was paid. The pool's proof shows it as any other
    /// order ([`Self::order`]), or a self-funding venue's trade in the same transaction does ([`Self::traded`], [`Self::settle`]).
    pub(super) fn crossing(&self, tx: Digest, pool: Key, asset: Asset, ask: &Ask, paid: u64) {
        self.crossings.borrow_mut().insert((tx, pool, asset));
        self.order(tx, pool, asset, ask, paid);
    }

    /// A self-funding venue traded in `tx`, as its own leg shows ([`super::autopoietic_venue::AutopoieticLeg`]): its account took in `lamports` and `tokens` of `asset`, one of
    /// the two below nothing.
    pub(super) fn traded(&self, tx: Digest, asset: Asset, lamports: i128, tokens: i128) {
        self.traded.borrow_mut().entry((tx, asset)).or_default().push((lamports, tokens));
    }

    /// The proof of the leg of `key` in `tx` signs the transaction.
    pub(super) fn signs(&self, tx: Digest, key: Key) {
        self.signed.borrow_mut().insert((tx, key));
    }

    /// A house does something in `tx` on the word of the holder of `key`.
    pub(super) fn calls(&self, tx: Digest, key: Key) {
        self.called.borrow_mut().insert((tx, key));
    }

    /// A private child pays `lamports` for the order with the digest `order`.
    pub(super) fn owes(&self, tx: Digest, order: Root, lamports: u64) {
        *self.owed.borrow_mut().entry((tx, order, lamports)).or_default() += 1;
    }

    /// The notes of the order are made.
    pub(super) fn delivered(&self, tx: Digest, order: Root, lamports: u64) {
        *self.owed.borrow_mut().entry((tx, order, lamports)).or_default() -= 1;
    }

    /// The account `notes` makes `note` in `tx`.
    pub(super) fn makes_note(&self, tx: Digest, notes: Key, note: [u8; 32]) {
        *self.noted.borrow_mut().entry((tx, notes, note)).or_default() += 1;
    }

    /// A box in `tx` pays for `note` in the account `notes`.
    pub(super) fn asks_note(&self, tx: Digest, notes: Key, note: [u8; 32]) {
        *self.boxed.borrow_mut().entry((tx, notes, note)).or_default() += 1;
    }

    /// The leg `st` of a market of baskets leaves `rest` to its stores.
    pub(super) fn stores_owe(&self, st: &LegStatement, rest: &[Delta]) {
        rest.iter().for_each(|d| *self.stores.borrow_mut().entry((st.tx, st.key, d.asset)).or_default() += i128::from(d.delta));
    }

    /// Check the leg of a store, but for that its market's leg asks for it.
    pub(super) fn store(&self, st: &LegStatement, s: &Store) -> Result<(), String> {
        if st.after != st.before {
            return Err("a store changes no commitment".into());
        }
        let [lamports, amount] = moved(st, s.asset)?;
        if lamports != 0 {
            return Err("a store holds one good".into());
        }
        *self.stores.borrow_mut().entry((st.tx, s.market, s.asset)).or_default() -= i128::from(amount);
        Ok(())
    }

    /// Check the leg of a pool's account, and keep what it says of its orders.
    pub(super) fn pool(&self, st: &LegStatement, p: &PoolLeg, profile: BinZkProfile) -> Result<(), String> {
        p.verify_leg(st, profile)?;
        self.venue(st, p.key.asset, Proved { orders: p.orders, fills: p.fills, makers: Vec::new() })
    }

    /// Match against the receiver's descriptor for the book that executed these orders.
    pub(super) fn proved(&self, st: &LegStatement, p: &ProvedPool, cpmm: Option<Root>, venues: Option<[Root; 2]>) -> Result<(), String> {
        p.verify_leg(st, cpmm, venues)?;
        self.taken.borrow_mut().insert((st.tx, st.key, p.key.asset));
        self.venue(st, p.key.asset, Proved { orders: p.orders, fills: p.fills, makers: Vec::new() })
    }

    /// [`Self::pool`] for a concentrated-liquidity pool.
    pub(super) fn clmm(&self, st: &LegStatement, p: &OrdersLeg, profile: BinZkProfile) -> Result<(), String> {
        p.verify_leg(st, profile)?;
        let p = &p.proof;
        self.venue(st, p.key.asset, Proved { orders: p.orders, fills: p.fills, makers: Vec::new() })
    }

    /// [`Self::pool`] for an order book.
    pub(super) fn orderbook(&self, st: &LegStatement, p: &LobLeg, profile: BinZkProfile) -> Result<(), String> {
        p.verify_leg(st, profile)?;
        self.venue(st, p.key.asset, Proved { orders: p.orders, fills: p.fills, makers: p.key.makers.clone() })
    }

    fn venue(&self, st: &LegStatement, asset: Asset, said: Proved) -> Result<(), String> {
        match self.venues.borrow_mut().insert((st.tx, st.key, asset), said) {
            None => Ok(()),
            Some(_) => Err("a pool with two legs in one transaction".into()),
        }
    }

    /// Check that the legs by orders are the orders of the venues' proofs, all of them, in the proofs' order (Lean `batch_fills`,
    /// `clmm_batch_fills`, `lob_batch_fills`), each signed in the way that its venue's proof goes with, and that every quote is of the account its book's ring has under the maker's number.
    /// Every order a private child pays for is delivered, once. The stores of a market of baskets move what its leg leaves to them (Lean
    /// `stores_are_the_port`). Whoever a house was called by signed the transaction.
    pub fn settle(&self) -> Result<(), String> {
        if !self.called.borrow().is_subset(&self.signed.borrow()) {
            return Err("a house's call by an account that does not sign the transaction".into());
        }
        if self.owed.borrow().values().any(|n| *n != 0) {
            return Err("a child's order that is not delivered, or not paid for".into());
        }
        let noted = self.noted.borrow();
        if self.boxed.borrow().iter().any(|(k, n)| noted.get(k).is_none_or(|m| m < n)) {
            return Err("a box that pays for a note that is not made".into());
        }
        if self.stores.borrow().values().any(|n| *n != 0) {
            return Err("a market's stores do not move what its deposits do".into());
        }
        let (filled, venues) = (self.filled.borrow(), self.venues.borrow());
        // A batch's residual that no pool's proof is for crossed with a self-funding venue (Lean `VenueFlowCrossing`): a trade of the venue's in the transaction took the tokens
        // of a sale and gave what the order was paid, or gave the tokens of a purchase for no more lamports than the order has. That the trade is one by the venue's rule, with
        // its fee, is what the venue's own leg shows.
        let (crossings, traded) = (self.crossings.borrow(), self.traded.borrow());
        let gave = |sell: u64, amount: u64, paid: u64, (lamports, tokens): &(i128, i128)| match sell {
            1 => *tokens == i128::from(amount) && *lamports == -i128::from(paid),
            _ => *tokens == -i128::from(paid) && (0..=i128::from(amount)).contains(lamports),
        };
        let by_venue = |at: &Place, l: &Slips| {
            let trades = traded.get(&(at.0, at.2));
            crossings.contains(at) && !venues.contains_key(at) && l.orders == 1
                && matches!(&l.blocks[..], [[sell, amount, _, paid]] if trades.is_some_and(|t| t.iter().any(|t| gave(*sell, *amount, *paid, t))))
        };
        let filled: Vec<(&Place, &Slips)> = filled.iter().filter(|(at, l)| !by_venue(at, l)).collect();
        let same = |((a, l), (b, p)): ((&Place, &Slips), (&Place, &Proved))| a == b && l.orders == p.orders && chain(&l.blocks) == p.fills;
        if filled.len() != venues.len() || !filled.iter().copied().zip(venues.iter()).all(same) {
            return Err("the orders of a pool's proof are not the legs'".into());
        }
        // A proof of a batch takes a pool's proof in with the orders that one-time keys signed, and with no others; and it takes in no such order without its pool's.
        let (ordered, taken) = (self.ordered.borrow(), self.taken.borrow());
        if filled.iter().copied().any(|(at, l)| ordered.get(at).copied().unwrap_or(0) != if taken.contains(at) { l.orders } else { 0 }) {
            return Err("orders of another kind than their pool's proof goes with".into());
        }
        let ringed = |(at, n, key): &(Place, u64, Key)| {
            venues.get(at).and_then(|p| p.makers.get(usize::try_from(n.checked_sub(1)?).ok()?)).is_some_and(|k| k == key)
        };
        if self.makers.borrow().iter().all(ringed) { Ok(()) } else { Err("a quote under another maker's number".into()) }
    }
}

/// Check the leg `st` of an account by an order that is good until the slot `until` and moves `moves` of `asset`.
fn orders_leg(st: &LegStatement, until: u64, asset: Asset, moves: Option<[i64; 2]>) -> Result<(), String> {
    if st.slot > until {
        return Err("an order past its last slot".into());
    }
    if st.after != st.before {
        return Err("an order changes no commitment".into());
    }
    if Some(moved(st, asset)?) != moves {
        return Err("the leg does not move what the order was paid".into());
    }
    Ok(())
}

#[cfg(test)]
#[path = "fission_tests.rs"]
mod tests;
