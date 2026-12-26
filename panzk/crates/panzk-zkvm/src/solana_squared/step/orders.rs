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
        chain(&[*inst, *key, self.market, [self.asset, self.sell as u64, self.amount, self.least], [self.fee, self.last, nonce, 20]])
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
        self.slot <= self.order.last && sig_ok(&self.vk, self.signature.nonce, &self.order.said(inst, &self.key, self.signature.nonce), &self.signature)
    }

    /// The order with what it was paid, as the market's proof has it.
    pub(in super::super) fn slip(&self) -> Root {
        [self.order.sell as u64, self.order.amount, self.order.least, self.paid]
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

/// The run's heap (Lean `txAt`, `poolAt`, `assetAt`): what all orders are of, then twelve cells an order, then the signatures.
pub(super) fn arena(tx: &Root, orders: &[Filled]) -> Option<Vec<u64>> {
    const HEAD: usize = 12;
    const EACH: usize = 24;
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
        a.extend([s.nonce, f.slot, o.sell as u64, o.amount, o.least, f.paid, o.fee, o.last, s.salt, cell, path, 0]);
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
    if orders.is_empty() || orders.len() > ORDERS || !orders.iter().all(one) {
        return Err(StepError::Shape("orders that are not of one market, or too many"));
    }
    let legs = orders.iter().map(|f| f.claim(tx)?.digest(inst)).collect::<Option<Vec<_>>>().ok_or(StepError::Shape("an order that is not paid so"))?;
    let exec = execute(inst, before, arena(tx, orders).ok_or(StepError::Shape("no order"))?)?;
    let s = &exec.statement;
    if s.settled_root != legs.iter().fold(*before, |a, y| h(a, *y)) || s.outs[10..] != chain(&orders.iter().map(Filled::slip).collect::<Vec<_>>()) {
        return Err(StepError::Shape("other legs than the program makes"));
    }
    Ok(exec)
}

/// The counts that every proof is padded to: those of [`ORDERS`] orders.
pub fn room() -> &'static SemTileCounts {
    static ROOM: OnceLock<SemTileCounts> = OnceLock::new();
    ROOM.get_or_init(|| SemTileCounts::of(&full().expect("orders that their owner signed")))
}

fn full() -> Result<SemExecution, StepError> {
    let (keys, inst, key) = (Keys::sizing(), [1; 4], [2, 0, 0, 0]);
    let order = Order { market: [3, 0, 0, 0], asset: 1, sell: false, amount: 1, least: 1, fee: 0, last: 0 };
    let filled = |nonce| {
        let signature = keys.sign(nonce, &order.said(&inst, &key, nonce))?;
        Some(Filled { key, commitment: ZERO, vk: keys.vk(), order, paid: 1, slot: 0, signature })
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
