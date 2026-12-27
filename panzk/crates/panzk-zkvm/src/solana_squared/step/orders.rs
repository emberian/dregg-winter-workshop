// SPDX-License-Identifier: AGPL-3.0-or-later
//! Orders that their owners signed with one-time keys, and a proof of the legs of all orders of one transaction on one market.
//!
//! The program is Lean's `PanZk.Zkvm.SolanaSquared.Book.ordersBook`. Who trades with a market cannot sign its own account's leg, because what the market
//! pays is known when the batch is made. It signs an [`Order`], with the one-time key of the count its account has: that key has then signed its one message, as
//! it has when it signs a leg. The leg moves what the order was paid, or, unfilled, the fee alone (Lean `Filled.Good.takes`).
//!
//! A proof states a stretch of the batch's claims, from the chain of claims before the orders' legs to the chain after them, and names the orders with what each
//! was paid as the market's proof does ([`crate::solana_squared::fission`]). [`super::closing`] takes the two together. The proof hides nothing: whoever makes the batch has the
//! orders.

use std::sync::OnceLock;

use super::claims::Claim;
use super::last_wire::{LastOpening, LastWireProof};
use super::{FUEL, Keys, LIMIT, Moves, Root, Signature, StepError, ZERO, chain, h, sig_ok};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};

/// The most orders of a proof: every proof is padded to as many.
pub const ORDERS: usize = 8;

/// What an owner signs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Order {
    /// The market's account.
    pub market: Root,
    pub asset: u64,
    /// The asset for lamports; otherwise lamports for the asset.
    pub sell: bool,
    pub amount: u64,
    /// The least the owner takes for `amount`.
    pub least: u64,
    /// Lamports for the maker of the batch, filled or not.
    pub fee: u64,
    /// The last slot it is good in.
    pub last: u64,
}

impl Order {
    /// The digest that the owner of the account `key` of the ledger `inst` signs, for the count `nonce` (Lean `Filled.blocks`).
    pub fn said(&self, inst: &Root, key: &Root, nonce: u64) -> Root {
        self.said_with_limit(inst, key, nonce, None)
    }

    /// Bit one in the direction word commits to the presence of a price.
    /// The two limbs follow the nonce block, in the venue's order.
    pub fn said_with_limit(&self, inst: &Root, key: &Root, nonce: u64, limit: Option<u128>) -> Root {
        let how = self.sell as u64 | ((limit.is_some() as u64) << 1);
        let base = chain(&[*inst, *key, self.market, [self.asset, how, self.amount, self.least], [self.fee, self.last, nonce, 20]]);
        limit.map_or(base, |p| h(base, [p as u64, (p >> 64) as u64, 0, 0]))
    }

    /// What the account's leg moves when the order is paid `paid`. `None` for numbers the program does not take.
    pub fn moves(&self, paid: u64) -> Option<Moves> {
        if [self.amount, paid, self.fee].iter().any(|n| *n >= LIMIT) || (paid != 0 && paid < self.least) {
            return None;
        }
        let (amount, paid, fee) = (self.amount as i64, paid as i64, self.fee as i64);
        let (lamports, tokens) = match (paid, self.sell) {
            (0, _) => (0, 0),
            (_, true) => (paid, -amount),
            (_, false) => (-amount, paid),
        };
        Some(Moves { lamports: lamports - fee, asset: self.asset, amount: tokens })
    }
}

/// An order in a batch: its owner's account as it is, what it was paid and in which slot, and the signature, which has the count it is for.
#[derive(Clone, Debug)]
pub struct Filled {
    pub key: Root,
    pub commitment: Root,
    pub vk: Root,
    pub order: Order,
    /// Q64.64 square-root price for a concentrated pool, integer price for a book.
    pub limit: Option<u128>,
    pub paid: u64,
    pub slot: u64,
    pub signature: Signature,
}

impl Filled {
    /// The claim that the owner's leg leaves in the transaction `tx`.
    pub fn claim(&self, tx: &Root) -> Option<Claim> {
        Some(Claim::Leg {
            tx: *tx,
            key: self.key,
            commitment: self.commitment,
            moves: self.order.moves(self.paid)?,
            before: self.commitment,
            vk: self.vk,
            nonce: self.signature.nonce,
            slot: self.slot,
        })
    }

    /// Whether the owner signed the order for the ledger `inst`, and it is in time.
    pub fn good(&self, inst: &Root) -> bool {
        self.slot <= self.order.last && sig_ok(&self.vk, self.signature.nonce, &self.order.said_with_limit(inst, &self.key, self.signature.nonce, self.limit), &self.signature)
    }

    /// The order with what it was paid, as the market's proof has it.
    pub(in super::super) fn slips(&self) -> Vec<Root> {
        let o = self.order;
        super::super::fission::blocks(&super::super::fission::Ask { sell: o.sell, amount: o.amount, least: o.least }, self.limit, self.paid)
    }
}

/// A single authorization of an ordered block of cash and goods claims.
/// The anchor immediately follows them in the batch. Its transaction is
/// distinct from the payment transactions and its last output is the receipt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Group {
    pub market: Root,
    pub tx: Root,
    pub receipt: Root,
}

impl Group {
    /// Statements signed by all funding accounts commit to *every* claim.
    /// Hash from zero for signatures, separately from the batch prefix:
    /// an unrelated earlier closing may already have consumed that prefix.
    fn digest(claims: &[Claim], inst: &Root) -> Option<Root> {
        if !(2..=ORDERS).contains(&claims.len()) { return None; }
        let mut keys = std::collections::BTreeSet::new();
        let mut owners = std::collections::BTreeSet::new();
        let mut slot = None;
        let mut net = std::collections::BTreeMap::new();
        let mut digest = ZERO;
        for claim in claims {
            let Claim::Leg { key, vk, before, commitment, moves, slot: at, .. } = claim else { return None };
            if before != commitment || !keys.insert(key) || !owners.insert(vk) || slot.replace(*at).is_some_and(|s| s != *at) {
                return None;
            }
            let delta = match moves.asset {
                0 if moves.amount == 0 => moves.lamports,
                a if a != 0 && moves.lamports == 0 && moves.amount != 0 => moves.amount,
                _ => return None,
            };
            *net.entry(moves.asset).or_insert(0i128) += i128::from(delta);
            digest = h(digest, claim.digest(inst)?);
        }
        net.values().all(|&v| v == 0).then_some(digest)
    }

    pub fn said(&self, inst: &Root, claims: &[Claim], i: usize) -> Option<Root> {
        let Claim::Leg { key, nonce, slot, .. } = claims.get(i)? else { return None };
        let all = Self::digest(claims, inst)?;
        Some(chain(&[*inst, self.market, self.tx, self.receipt, all, *key, [*nonce, *slot, 0, 0x3150524747535353]]))
    }

    pub fn verify(&self, inst: &Root, claims: &[Claim], signatures: &[Signature]) -> Result<(), String> {
        if signatures.len() != claims.len() || !(2..=ORDERS).contains(&claims.len()) {
            return Err("one signature per account of the complete payment group".into());
        }
        for (i, s) in signatures.iter().enumerate() {
            let Claim::Leg { vk, nonce, .. } = &claims[i] else { return Err("expected a payment leg".into()) };
            let said = self.said(inst, claims, i).ok_or("invalid payment group")?;
            if !sig_ok(vk, *nonce, &said, s) { return Err("invalid signature of the complete payment group".into()); }
        }
        Ok(())
    }

    fn arena(&self, inst: &Root, claims: &[Claim], signatures: &[Signature]) -> Option<Vec<u64>> {
        let digest = Self::digest(claims, inst)?;
        if signatures.len() != claims.len() { return None; }
        let mut a = [self.tx, self.market, [0, 0, 10, claims.len() as u64], digest, self.receipt].concat();
        let mut cell = 10 + 12 * claims.len() as u64;
        for (c, s) in claims.iter().zip(signatures) {
            let Claim::Leg { key, before, vk, nonce, slot, moves, tx, .. } = c else { return None };
            let path = cell + 2 * s.shown.len() as u64;
            a.extend_from_slice([*key, *before, *vk, [*nonce, *slot, moves.lamports as u64, moves.asset],
                [moves.amount as u64, s.salt, cell, path], *tx].as_flattened());
            cell = path + 2 * s.path.len() as u64;
        }
        for s in signatures {
            a.extend_from_slice(s.shown.as_flattened());
            a.extend_from_slice(s.path.as_flattened());
        }
        Some(a)
    }

    pub fn prove(&self, inst: &Root, prefix: &Root, claims: &[Claim], signatures: &[Signature], entropy: [u8; 32]) -> Result<LastWireProof, StepError> {
        self.verify(inst, claims, signatures).map_err(|_| StepError::Refused)?;
        let exec = execute(inst, prefix, self.arena(inst, claims, signatures).ok_or(StepError::Refused)?)?;
        let post = claims.iter().try_fold(*prefix, |acc, c| c.digest(inst).map(|d| h(acc, d))).ok_or(StepError::Refused)?;
        if exec.statement.settled_root != post || exec.statement.outs != [&[claims.len() as u64][..], &self.tx, &self.market, &[0], &self.receipt].concat() {
            return Err(StepError::Refused);
        }
        Ok(LastWireProof::of(orders_book(), exec, LastOpening::ROOM, room(), entropy)?)
    }
}


/// The program, as Lean emits it.
pub fn orders_book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../../artifacts/sem_vm/solana_squared_orders.semstate")).expect("the emitted book loads");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 4, nouts: 14 }));
        b
    })
}

/// The run's heap (Lean `txAt`, `poolAt`, `assetAt`): what all orders are of, then fourteen cells an order, then the signatures.
pub(super) fn arena(tx: &Root, orders: &[Filled]) -> Option<Vec<u64>> {
    const HEAD: usize = 12;
    const EACH: usize = 28;
    let first = &orders.first()?.order;
    let records = HEAD + EACH * orders.len();
    let roots: usize = orders.iter().map(|f| f.signature.shown.len() + f.signature.path.len()).sum();
    let mut a = Vec::with_capacity(records + 4 * roots);
    a.extend_from_slice([*tx, first.market, [first.asset, 0, HEAD as u64 / 2, orders.len() as u64]].as_flattened());
    // The signatures follow all records. Each root occupies two cells.
    let mut cell = (records / 2) as u64;
    for f in orders {
        let (o, s) = (&f.order, &f.signature);
        let path = cell + 2 * s.shown.len() as u64;
        a.extend_from_slice([f.key, f.commitment, f.vk].as_flattened());
        a.extend([s.nonce, f.slot, o.sell as u64, o.amount, o.least, f.paid, o.fee, o.last, s.salt, cell, path, u64::from(f.limit.is_some())]);
        let limit = f.limit.unwrap_or_default();
        // Digest pointers start at an even cell, including the next order and first signature.
        a.extend([limit as u64, (limit >> 64) as u64, 0, 0]);
        cell = path + 2 * s.path.len() as u64;
    }
    for f in orders {
        a.extend_from_slice(f.signature.shown.as_flattened());
        a.extend_from_slice(f.signature.path.as_flattened());
    }
    Some(a)
}

pub(super) fn execute(inst: &Root, before: &Root, arena: Vec<u64>) -> Result<SemExecution, StepError> {
    let exec = orders_book().execute_with_args(0, 0, 0, inst, FUEL, *before, arena)?;
    if exec.statement.outcome == SemOutcome::Ok { Ok(exec) } else { Err(StepError::Refused) }
}

/// Run the program on `orders`, all on one market in the transaction `tx` of a batch of the ledger `inst`, whose claims before theirs chain to `before`.
pub fn run(inst: &Root, tx: &Root, before: &Root, orders: &[Filled]) -> Result<SemExecution, StepError> {
    let one = |f: &Filled| (f.order.market, f.order.asset) == (orders[0].order.market, orders[0].order.asset);
    if orders.is_empty() || orders[0].order.asset == 0 || orders.len() > ORDERS || !orders.iter().all(one) {
        return Err(StepError::Shape("orders that are not of one market, or too many"));
    }
    let legs = orders.iter().map(|f| f.claim(tx)?.digest(inst)).collect::<Option<Vec<_>>>().ok_or(StepError::Shape("an order that is not paid so"))?;
    let exec = execute(inst, before, arena(tx, orders).ok_or(StepError::Shape("no order"))?)?;
    let s = &exec.statement;
    if s.settled_root != legs.iter().fold(*before, |a, y| h(a, *y)) || s.outs[10..] != chain(&orders.iter().flat_map(Filled::slips).collect::<Vec<_>>()) {
        return Err(StepError::Shape("other legs than the program makes"));
    }
    Ok(exec)
}

/// The counts that every proof is padded to: those of [`ORDERS`] orders.
pub fn room() -> &'static SemTileCounts {
    static ROOM: OnceLock<SemTileCounts> = OnceLock::new();
    ROOM.get_or_init(|| {
        let mut counts = SemTileCounts::of(&full().expect("orders that their owner signed"));
        counts.activations[5] = ORDERS;
        counts.arena_words += 8;
        counts.hash_ops += 2 * ORDERS;
        counts
    })
}

fn full() -> Result<SemExecution, StepError> {
    let (keys, inst, key) = (Keys::sizing(), [1; 4], [2, 0, 0, 0]);
    let order = Order { market: [3, 0, 0, 0], asset: 1, sell: false, amount: 1, least: 1, fee: 0, last: 0 };
    let filled = |nonce| {
        let signature = keys.sign(nonce, &order.said(&inst, &key, nonce))?;
        Some(Filled { key, commitment: ZERO, vk: keys.vk(), order, limit: None, paid: 1, slot: 0, signature })
    };
    let orders = (0..ORDERS as u64).map(filled).collect::<Option<Vec<_>>>().ok_or(StepError::Shape("a key for each order"))?;
    run(&inst, &ZERO, &ZERO, &orders)
}

/// [`run`], proved for the one verifier.
pub fn prove(inst: &Root, tx: &Root, before: &Root, orders: &[Filled], entropy: [u8; 32]) -> Result<LastWireProof, StepError> {
    Ok(LastWireProof::of(orders_book(), run(inst, tx, before, orders)?, LastOpening::ROOM, room(), entropy)?)
}

/// What Lean reads of the shape of these proofs, `(name, text)`: the same of every one.
pub fn shape_files() -> Result<Vec<(&'static str, String)>, StepError> {
    Ok(LastWireProof::of(orders_book(), full()?, LastOpening::ROOM, room(), [0; 32])?.files()?)
}

#[cfg(test)]
#[path = "orders_tests.rs"]
mod tests;
