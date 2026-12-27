// SPDX-License-Identifier: AGPL-3.0-or-later
//! One maker per personal listing. Each operation is a transaction with
//! the market first, the maker or taker second and no other recipients.
//! The owner is part of the opening even when the last slot is empty.

use super::*;
use super::super::step::{h, tx_of, Moves};
use super::super::step::last_wire::{LastOpening, LastWireProof};
use crate::sem_vm::SemTileCounts;
use std::sync::OnceLock;

pub const NAME: &str = "lob-personal";

pub fn program() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let p = SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../../../panzk-zkvm/artifacts/sem_vm/lob_personal.semstate"))
            .expect("the emitted personal listing");
        assert_eq!(p.state_abi(), Some(StateAbi { nargs: 4, nouts: 17 }));
        p
    })
}

pub fn room() -> SemTileCounts {
    let steps = SLOTS + 1;
    SemTileCounts {
        activations: vec![1, 1, 1, steps, 1],
        arena_words: 76 + 32 + 8 + 4 * steps + 20 + 40,
        hash_ops: 2 * (2 + 2 * SLOTS) + 2 * steps + 9,
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Listing {
    pub owner: Root,
    pub book: Orderbook,
}

impl Listing {
    pub fn commitment(&self) -> Root { h(self.owner, self.book.commitment()) }
}

#[derive(Clone, Copy, Debug)]
pub struct Action {
    pub market: Root,
    pub actor: Root,
    pub op: LobOp,
    pub once: u64,
}

#[derive(Clone, Debug)]
pub struct Fill {
    pub after: Listing,
    pub answer: Answer,
    pub moves: Moves,
    pub salt: Root,
    pub tx: Root,
}

impl Fill {
    /// The owner's or taker's exact leg, including the batch fee.
    pub fn other(&self, fee: u64) -> Option<Moves> {
        Some(Moves {
            lamports: self.moves.lamports.checked_neg()?.checked_sub(i64::try_from(fee).ok()?)?,
            asset: self.moves.asset,
            amount: self.moves.amount.checked_neg()?,
        })
    }
}

fn prepare(at: Listing, key: &fission::PoolKey, a: Action) -> Result<(Fill, Taken), SemVmError> {
    let bad = || SemVmError::Execution("invalid personal listing operation".into());
    match a.op {
        LobOp::Quote { maker: 1, .. } if a.actor == at.owner => {}
        LobOp::Take { limit: Some(_), .. } => {}
        _ => return Err(bad()),
    }
    if !at.book.ok() || !at.book.backed() || a.actor == a.market || key.asset == 0 {
        return Err(bad());
    }
    let mut after = at;
    let taken = after.book.apply(&key.terms, &a.op).ok_or_else(bad)?;
    if !after.book.backed() || matches!(a.op, LobOp::Quote { .. }) && after.book == at.book {
        return Err(bad());
    }
    let gain = |i: usize| after.book.holds()[i].wrapping_sub(at.book.holds()[i]) as i64;
    let moves = Moves { lamports: gain(0), asset: key.asset, amount: gain(1) };
    let salt = h(chain(&a.op.blocks(&taken.answer)), [a.once, 0, 0, 0]);
    let tx = tx_of(&salt, &[], [a.market, a.actor].into_iter());
    Ok((Fill { after, answer: taken.answer, moves, salt, tx }, taken))
}

pub fn preview(at: Listing, key: &fission::PoolKey, a: Action) -> Result<Fill, SemVmError> {
    prepare(at, key, a).map(|p| p.0)
}

fn heap(at: Listing, a: Action, taken: Taken, inst: Root, nonce: u64, slot: u64) -> Vec<u64> {
    let blocks = a.op.blocks(&taken.answer);
    let mut heap = arena(&at.book, &[a.op], &[taken]);
    let first = 2 * OPS_AT as usize;
    heap[first - 4] += 16;
    heap[first - 3] += 16;
    let mut metadata = [at.book.commitment(), at.owner, a.market, a.actor, inst, blocks[0], blocks[1]].concat();
    metadata.extend([nonce, slot, a.once, 0]); // Cell 52: (nonce, slot); Cell 53: (once, 0). Keep the next digest on an even cell.
    heap.splice(first..first, metadata);
    heap
}

pub fn run(at: Listing, key: &fission::PoolKey, a: Action, inst: Root, nonce: u64, slot: u64) -> Result<(Fill, SemExecution), SemVmError> {
    let (f, taken) = prepare(at, key, a)?;
    let exec = program().execute_with_args(4, 0, 0, &key.terms.words(), FUEL, at.commitment(), heap(at, a, taken, inst, nonce, slot))?;
    let expected = [&[1, f.moves.lamports as u64, f.moves.amount as u64][..], &f.tx, &[nonce, slot], &a.market, &inst].concat();
    if exec.statement.outcome != SemOutcome::Ok || exec.statement.settled_root != f.after.commitment()
        || exec.statement.outs != expected || !SemTileCounts::of(&exec).fits(&room())
    {
        return Err(SemVmError::Execution("the personal listing did not prove this transaction".into()));
    }
    Ok((f, exec))
}

pub fn prove(at: Listing, key: &fission::PoolKey, a: Action, inst: Root, nonce: u64, slot: u64, entropy: [u8; 32]) -> Result<(Fill, LastWireProof), SemVmError> {
    let (f, exec) = run(at, key, a, inst, nonce, slot)?;
    Ok((f, LastWireProof::of(program(), exec, LastOpening::ROOM, &room(), entropy)?))
}

pub fn shape_files() -> Result<Vec<(&'static str, String)>, SemVmError> {
    let none = fission::Rate { parts: 0, cap: LIMIT };
    let key = fission::PoolKey { terms: Terms { fee: none, transfer: none }, asset: 1 };
    let at = Listing { owner: [1; 4], book: Orderbook::EMPTY };
    let op = LobOp::Quote { maker: 1, quote: Quote { slot: 0, ask: true, price: SCALE, qty: 100 } };
    let a = Action { market: [2; 4], actor: at.owner, op, once: 0 };
    prove(at, &key, a, [3; 4], 0, 0, [0; 32])?.1.files()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn post_fill_cancel_and_collect_bind_the_maker() {
        let none = fission::Rate { parts: 0, cap: LIMIT };
        let key = fission::PoolKey { terms: Terms { fee: none, transfer: none }, asset: 17 };
        let (owner, market, buyer, inst) = ([1; 4], [2; 4], [3; 4], [4; 4]);
        for ask in [true, false] {
            let at = Listing { owner, book: Orderbook::EMPTY };
            let quote = |qty, once| Action { market, actor: owner, op: LobOp::Quote { maker: 1, quote: Quote { slot: 0, ask, price: SCALE, qty } }, once };
            let (post, _) = run(at, &key, quote(100, 0), inst, 0, 3).unwrap();
            assert_eq!(post.after.book.slots[0].qty, 100);
            let op = LobOp::Take { ask: Ask { sell: !ask, amount: 40, least: 40 }, limit: Some(SCALE) };
            let trade = |once| Action { market, actor: buyer, op, once };
            let (take, _) = run(post.after, &key, trade(10), inst, 1, 3).unwrap();
            assert_eq!(take.answer, Answer::Paid(40));
            // Two equal takes with the same `once` give one `tx`; distinct `once` values give distinct `tx`s.
            let (same, _) = run(post.after, &key, trade(10), inst, 1, 3).unwrap();
            assert_eq!((same.salt, same.tx), (take.salt, take.tx));
            let (again, _) = run(post.after, &key, trade(11), inst, 1, 3).unwrap();
            assert_ne!(again.salt, take.salt);
            assert_ne!(again.tx, take.tx);
            let rest = take.after;
            assert_eq!((rest.book.slots[0].qty, rest.book.slots[0].owed), (60, 40));
            let (claim, _) = run(rest, &key, quote(60, 1), inst, 2, 3).unwrap();
            assert_eq!(claim.answer, Answer::Moved(if ask { [40, 0] } else { [0, 40] }));
            let (cancel, _) = run(claim.after, &key, quote(0, 2), inst, 3, 3).unwrap();
            assert_eq!(cancel.answer, Answer::Moved(if ask { [0, 60] } else { [60, 0] }));
            assert_eq!(cancel.after.book.holds(), [0, 0]);
            let (_, taken) = prepare(rest, &key, quote(0, 7)).unwrap();
            let honest = heap(rest, quote(0, 7), taken, inst, 2, 3);
            let good_exec = program().execute_with_args(4, 0, 0, &key.terms.words(), FUEL, rest.commitment(), honest.clone()).unwrap();
            // Bypass prepare. Substituting the owner, the actor or either
            // receipt block must fail in the emitted program itself.
            for i in [40, 44, 48, 50] {
                let mut h = honest.clone();
                h[2*i] ^= 1;
                let exec = program().execute_with_args(4, 0, 0, &key.terms.words(), FUEL, rest.commitment(), h);
                assert!(!exec.is_ok_and(|e| e.statement.outcome == SemOutcome::Ok), "changed cell {i}");
            }
            // Changing `once` in the arena alone changes the committed `tx` output (words 3..7).
            let mut changed_once = honest.clone();
            changed_once[2 * 53] ^= 1;
            let alt_exec = program().execute_with_args(4, 0, 0, &key.terms.words(), FUEL, rest.commitment(), changed_once).unwrap();
            assert_eq!(alt_exec.statement.outcome, SemOutcome::Ok);
            assert_ne!(alt_exec.statement.outs[3..7], good_exec.statement.outs[3..7]);
        }
    }
}
