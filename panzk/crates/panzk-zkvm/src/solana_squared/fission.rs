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
use std::collections::BTreeMap;
use std::sync::OnceLock;

use dsig_binfield::{BinZkProfile, Destination};

use super::step::{LIMIT, Root, chain, h, narrow, wide};
use super::{Asset, Digest, Key, LegStatement, NATIVE};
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
    fn words(&self) -> Root {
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
fn fee_of(r: Rate, amount: u64) -> (u64, u64) {
    let f = (amount as u128 * r.parts as u128).div_ceil(PARTS as u128) as u64;
    (f, f.min(r.cap))
}

impl Pool {
    fn words(&self) -> Root {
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
    fn ok(&self) -> bool {
        self.holds().iter().all(|h| *h < LIMIT)
    }

    /// Take `ask` (Lean `fill`): what it is paid, which is `0` when the pool stays as it was. Returned too are the two blocks the
    /// lane reads. `None` for an order no lane takes: one over the limit, or to a pool without reserves.
    fn take(&mut self, t: &Terms, ask: &Ask) -> Option<(u64, [Root; 2])> {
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

/// A leg of a pool's account: the proof of the orders it took.
#[derive(Clone, Debug)]
pub struct PoolLeg {
    pub key: PoolKey,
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
    let leg = PoolLeg { key: *key, orders: asks.len() as u64, fills, ret0: s.ret0, fuel_out: s.fuel_out, proof };
    debug_assert_eq!(leg.statement(&pool.commitment(), &outcome.after.commitment(), &outcome.gained), *s);
    Ok((outcome, leg))
}

impl PoolLeg {
    fn statement(&self, before: &Root, after: &Root, gained: &[i64; 2]) -> SemVmStatement {
        SemVmStatement {
            entry_region: 0,
            arg0: 0,
            arg1: 0,
            fuel_limit: FUEL,
            pre_root: *before,
            ret0: self.ret0,
            fuel_out: self.fuel_out,
            outcome: SemOutcome::Ok,
            settled_root: *after,
            args: self.key.terms.words().to_vec(),
            outs: [&[self.orders, gained[0] as u64, gained[1] as u64][..], &self.fills].concat(),
        }
    }

    /// Check that the leg's orders take the pool committed by `before` to the one committed by `after`, and move `gained` into its
    /// account (Lean `cpmmFissionBook_sound`).
    pub fn verify(&self, before: &Root, after: &Root, gained: &[i64; 2], profile: BinZkProfile) -> Result<(), SemVmError> {
        book().verify(&self.statement(before, after, gained), &self.proof, &SemHidingPolicy::new(profile, Destination::Offchain))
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

/// A transaction, a pool's account in it and the pool's token.
type Place = (Digest, Key, Asset);

/// The orders of the legs a receiver saw, and what the pools' proofs say of theirs.
#[derive(Debug, Default)]
pub struct Book {
    filled: RefCell<BTreeMap<Place, Vec<Root>>>,
    pools: RefCell<BTreeMap<Place, (u64, Root)>>,
    /// What private children pay for their orders, less what was delivered for them: by transaction and order, the lamports of each.
    owed: RefCell<BTreeMap<(Digest, Root, u64), i64>>,
}

impl Book {
    /// Check the leg of an owner's account, but for what [`Self::settle`] checks.
    pub(super) fn filled(&self, ledger: &Digest, st: &LegStatement, f: &Filled) -> Result<(), String> {
        if !super::operator::signed_by(&f.signer, &f.order.digest(ledger, &st.key, st.nonce), &f.signature) {
            return Err("the owner's signature of an order".into());
        }
        if st.slot > f.order.until {
            return Err("an order past its last slot".into());
        }
        if st.after != st.before {
            return Err("an order changes no commitment".into());
        }
        if Some(moved(st, f.order.asset)?) != f.order.moves(f.paid) {
            return Err("the leg does not move what the order was paid".into());
        }
        self.filled.borrow_mut().entry((st.tx, f.order.pool, f.order.asset)).or_default().push(block(&f.order.ask, f.paid));
        Ok(())
    }

    /// An order of a leg that shows by itself what it asks ([`super::shielded_amm`]), and what it was paid.
    pub(super) fn order(&self, tx: Digest, pool: Key, asset: Asset, ask: &Ask, paid: u64) {
        self.filled.borrow_mut().entry((tx, pool, asset)).or_default().push(block(ask, paid));
    }

    /// A private child pays `lamports` for the order with the digest `order`.
    pub(super) fn owes(&self, tx: Digest, order: Root, lamports: u64) {
        *self.owed.borrow_mut().entry((tx, order, lamports)).or_default() += 1;
    }

    /// The notes of the order are made.
    pub(super) fn delivered(&self, tx: Digest, order: Root, lamports: u64) {
        *self.owed.borrow_mut().entry((tx, order, lamports)).or_default() -= 1;
    }

    /// Check the leg of a pool's account, and keep what it says of its orders.
    pub(super) fn pool(&self, st: &LegStatement, p: &PoolLeg, profile: BinZkProfile) -> Result<(), String> {
        p.verify_leg(st, profile)?;
        match self.pools.borrow_mut().insert((st.tx, st.key, p.key.asset), (p.orders, p.fills)) {
            None => Ok(()),
            Some(_) => Err("a pool with two legs in one transaction".into()),
        }
    }

    /// Check that the legs by orders are the orders of the pools' proofs, all of them, in the proofs' order (Lean `batch_fills`).
    /// Every order a private child pays for is delivered, once.
    pub(super) fn settle(&self) -> Result<(), String> {
        if self.owed.borrow().values().any(|n| *n != 0) {
            return Err("a child's order that is not delivered, or not paid for".into());
        }
        let ours: BTreeMap<_, _> = self.filled.borrow().iter().map(|(k, l)| (*k, (l.len() as u64, chain(l)))).collect();
        if ours == *self.pools.borrow() { Ok(()) } else { Err("the orders of a pool's proof are not the legs'".into()) }
    }
}

#[cfg(test)]
#[path = "fission_tests.rs"]
mod tests;
