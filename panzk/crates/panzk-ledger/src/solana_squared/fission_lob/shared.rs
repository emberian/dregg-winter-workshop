// SPDX-License-Identifier: AGPL-3.0-or-later
//! The bound, multi-maker book. See ProofFission.OrderbookShared.
//! IDs are one-based sequences. The storage index is never a signing identity.
//! Quotes use the ID as maker and projected slot zero. A zero quantity collects
//! all proceeds and returns any outstanding inventory. A taker signs the exact
//! answer as well as its limit, so a changed answer needs a new signature.
use super::super::step::{
    Moves, h,
    last_wire::{LastOpening, LastWireProof},
    tx_of,
};
use super::*;
use crate::sem_vm::SemTileCounts;

pub const NAME: &str = "lob-shared";
pub const CAPACITY: usize = 256;
pub const K: usize = 3;
pub const MIN_QUOTE: u64 = 100_000_000;
pub const MIN_BASE: u64 = 100_000;
const TAG: u64 = 0x31626f6c63647373;
const OPS: usize = 72 + 52 * K;
const ABSENT: [u64; 2] = [u64::MAX; 2];

pub fn program() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let p = SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../../../panzk-zkvm/artifacts/sem_vm/lob_shared.semstate"))
            .expect("emitted shared order book");
        assert_eq!(p.state_abi(), Some(StateAbi { nargs: 4, nouts: 17 }));
        p
    })
}

pub fn room() -> SemTileCounts {
    SemTileCounts {
        activations: vec![1, 1, 1, K, 1],
        arena_words: 2 * OPS + 8 + 4 * K + 20 + 40,
        hash_ops: 4 * (2 + 2 * SLOTS) + 2 * K + 2 * 5 + K * (2 + 8 * 7) + 7,
    }
}

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Receipt {
    pub owner: Root,
    pub once: u64,
    pub slot: Slot,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Node {
    // Price and twice sequence plus side. A live bid has nonzero price,
    // and every live sequence is below 2^62, so absence is unambiguous.
    pub ask: [u64; 2],
    pub bid: [u64; 2],
    pub orders: Root,
    pub fills: Root,
}

impl Receipt {
    fn node(self) -> Node {
        let s = self.slot;
        let [order, _] = s.words();
        Node {
            ask: if s.ask && s.qty != 0 { [s.price, order[3]] } else { ABSENT },
            bid: if !s.ask && s.qty != 0 { [!s.price, order[3]] } else { ABSENT },
            orders: h(self.owner, order),
            fills: [s.owed, self.once, 0, 0],
        }
    }
}

impl Node {
    fn best(self) -> Root {
        [self.ask[0], self.ask[1], self.bid[0], self.bid[1]]
    }
    fn fork(l: Self, r: Self) -> Self {
        Self { ask: l.ask.min(r.ask), bid: l.bid.min(r.bid), orders: h(h(l.best(), l.orders), h(r.best(), r.orders)), fills: h(l.fills, r.fills) }
    }
    fn write(self, out: &mut Vec<u64>) {
        out.extend(self.best());
        out.extend(self.orders);
        out.extend(self.fills);
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Book {
    pub reserves: Pool,
    pub next: u64,
    pub min_quote: u64,
    pub min_base: u64,
    pub leaves: Box<[Receipt; CAPACITY]>,
}

impl Default for Book {
    fn default() -> Self {
        Self { reserves: Orderbook::EMPTY.reserves, next: 0, min_quote: MIN_QUOTE, min_base: MIN_BASE, leaves: Box::new([Receipt::default(); CAPACITY]) }
    }
}

impl Book {
    pub fn ok(&self) -> bool {
        let mut ids = std::collections::BTreeSet::new();
        let mut total = [0u128; 2];
        let (mut bid, mut ask) = (0, u64::MAX);
        if !(1..LIMIT).contains(&self.min_quote) || !(1..LIMIT).contains(&self.min_base) || !self.reserves.ok() || self.next >= LIMIT - 1 {
            return false;
        }
        for r in self.leaves.iter() {
            let s = r.slot;
            if s.maker == 0 {
                if *r != Receipt::default() {
                    return false;
                }
                continue;
            }
            if s.price == 0
                || s.price >= LIMIT
                || s.qty >= LIMIT
                || s.owed >= LIMIT
                || s.seq >= self.next
                || s.maker != s.seq + 1
                || !ids.insert(s.maker)
                || (s.qty == 0 && s.owed == 0)
            {
                return false;
            }
            if s.qty != 0 {
                if s.ask {
                    ask = ask.min(s.price);
                } else {
                    bid = bid.max(s.price);
                }
            }
            for (all, held) in total.iter_mut().zip(s.holds()) {
                *all += held;
            }
        }
        bid < ask && total[0] <= self.reserves.lamports.into() && total[1] <= self.reserves.tokens.into()
    }

    fn tree(&self) -> Vec<Node> {
        let free = Receipt::default().node();
        let mut nodes = vec![free; 2 * CAPACITY];
        for (i, r) in self.leaves.iter().enumerate() {
            if r.slot.maker != 0 {
                nodes[CAPACITY + i] = r.node();
            }
        }
        for i in (1..CAPACITY).rev() {
            nodes[i] = Node::fork(nodes[2 * i], nodes[2 * i + 1]);
        }
        nodes
    }

    pub fn root(&self) -> Node {
        self.tree()[1]
    }

    fn bind(&self, n: Node) -> Root {
        chain(&[self.reserves.words(), [self.next, self.min_quote, self.min_base, TAG], n.best(), n.orders, n.fills])
    }

    pub fn commitment(&self) -> Root {
        self.bind(self.root())
    }

    pub fn receipt(&self, id: u64) -> Option<&Receipt> {
        self.leaves.iter().find(|r| id != 0 && r.slot.maker == id)
    }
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
    pub after: Book,
    pub answer: Answer,
    pub moves: Moves,
    pub salt: Root,
    pub tx: Root,
    pub steps: usize,
}

impl Fill {
    pub fn other(&self, fee: u64) -> Option<Moves> {
        Some(Moves {
            lamports: self.moves.lamports.checked_neg()?.checked_sub(i64::try_from(fee).ok()?)?,
            asset: self.moves.asset,
            amount: self.moves.amount.checked_neg()?,
        })
    }
}

fn invalid(reason: &str) -> SemVmError {
    SemVmError::Execution(reason.into())
}

struct Projection {
    before: Orderbook,
    after: Orderbook,
    indices: Vec<usize>,
    taken: Taken,
    fill: Fill,
}

fn prepare(at: &Book, key: &fission::PoolKey, a: Action) -> Result<Projection, SemVmError> {
    if !at.ok() || key.asset == 0 || a.market == a.actor {
        return Err(invalid("shared book opening or actor"));
    }
    let mut before = Orderbook { reserves: at.reserves, next: at.next, ..Orderbook::EMPTY };
    let mut indices = match a.op {
        LobOp::Quote { maker, quote: q } if q.slot == 0 && maker != 0 => {
            let i = if q.qty != 0 {
                if (q.ask && q.qty < at.min_base) || u128::from(q.price) * u128::from(q.qty) < u128::from(at.min_quote) * u128::from(SCALE) {
                    return Err(invalid("shared book minimum deposit"));
                }
                if maker != at.next + 1 || at.next >= LIMIT - 2 {
                    return Err(invalid("shared book sequence changed"));
                }
                if at.leaves.iter().any(|r| {
                    let s = r.slot;
                    s.qty != 0 && s.ask != q.ask && if q.ask { s.price >= q.price } else { s.price <= q.price }
                }) {
                    return Err(invalid("post would cross the book"));
                }
                at.leaves.iter().position(|r| r.slot.maker == 0).ok_or_else(|| invalid("shared book full"))?
            } else {
                at.leaves.iter().position(|r| r.slot.maker == maker && r.owner == a.actor).ok_or_else(|| invalid("no such receipt for this owner"))?
            };
            vec![i]
        }
        LobOp::Take { ask, limit: Some(_) } if ask.amount != 0 => {
            let mut v: Vec<usize> = (0..CAPACITY)
                .filter(|&i| {
                    let s = at.leaves[i].slot;
                    s.qty != 0 && s.ask != ask.sell
                })
                .collect();
            v.sort_unstable_by_key(|&i| {
                let s = at.leaves[i].slot;
                (if ask.sell { !s.price } else { s.price }, s.seq)
            });
            v.truncate(K);
            v
        }
        _ => return Err(invalid("expected a receipt ID or a signed taker limit")),
    };
    for (s, &i) in before.slots.iter_mut().zip(&indices) {
        *s = at.leaves[i].slot;
    }
    let mut after = before;
    let taken = after.apply(&key.terms, &a.op).ok_or_else(|| invalid("book amount out of range"))?;
    match taken.answer {
        Answer::Paid(0) => return Err(invalid("order not filled within limit and three makers")),
        Answer::Moved(_) if before == after => return Err(invalid("refused quote")),
        _ => {}
    }
    // Do not open the next quote after a partial fill. It is not the new winner.
    indices.truncate(taken.steps.len());
    before.slots[indices.len()..].fill(Slot::default());
    after.slots[indices.len()..].fill(Slot::default());
    let mut out = at.clone();
    out.reserves = after.reserves;
    out.next = after.next;
    for (&i, &slot) in indices.iter().zip(&after.slots) {
        out.leaves[i] = if slot.maker == 0 {
            Receipt::default()
        } else if at.leaves[i].slot.maker == 0 {
            Receipt { owner: a.actor, once: a.once, slot }
        } else {
            Receipt { slot, ..at.leaves[i] }
        };
    }
    if !out.ok() {
        return Err(invalid("shared book balances"));
    }
    let gain = |i: usize| after.holds()[i].wrapping_sub(before.holds()[i]) as i64;
    let moves = Moves { lamports: gain(0), asset: key.asset, amount: gain(1) };
    let salt = h(chain(&a.op.blocks(&taken.answer)), [a.once, 0, 0, 0]);
    let tx = tx_of(&salt, &[], [a.market, a.actor].into_iter());
    let fill = Fill { after: out, answer: taken.answer, moves, salt, tx, steps: taken.steps.len() };
    Ok(Projection { before, after, indices, taken, fill })
}

pub fn preview(at: &Book, key: &fission::PoolKey, a: Action) -> Result<Fill, SemVmError> {
    Ok(prepare(at, key, a)?.fill)
}

fn advice(at: &Book, a: Action, p: &Projection, inst: Root, nonce: u64, slot: u64) -> (Root, Vec<u64>) {
    let mut nodes = at.tree();
    let pre = at.bind(nodes[1]);
    let mut heap = arena(&p.before, &[a.op], std::slice::from_ref(&p.taken));
    let ops = heap.split_off(2 * OPS_AT as usize);
    heap[5] = at.min_quote;
    heap[6] = at.min_base;
    heap[72] = OPS as u64;
    heap[73] = OPS as u64 + 4;
    heap.extend([nonce, slot, a.once, 0]);
    heap.extend([a.market, a.actor, inst].into_iter().flatten());
    heap.extend(a.op.blocks(&p.taken.answer).into_iter().flatten());
    nodes[1].write(&mut heap);
    heap.extend(p.after.reserves.words());
    heap.extend([p.after.next, 0, 0, 0]);
    heap.extend(p.after.slots[..K].iter().flat_map(Slot::words).flatten());
    for &i in &p.indices {
        let new = p.fill.after.leaves[i];
        let who = if new.slot.maker == 0 { at.leaves[i] } else { new };
        heap.extend(who.owner);
        heap.extend([i as u64, who.once, 0, 0]);
        let mut j = i + CAPACITY;
        nodes[j] = new.node();
        while j > 1 {
            nodes[j ^ 1].write(&mut heap);
            j /= 2;
            nodes[j] = Node::fork(nodes[2 * j], nodes[2 * j + 1]);
        }
    }
    heap.resize(2 * OPS, 0);
    heap.extend(ops);
    (pre, heap)
}

pub fn run(at: &Book, key: &fission::PoolKey, a: Action, inst: Root, nonce: u64, slot: u64) -> Result<(Fill, SemExecution), SemVmError> {
    let p = prepare(at, key, a)?;
    let (pre, heap) = advice(at, a, &p, inst, nonce, slot);
    let exec = program().execute_with_args(4, 0, 0, &key.terms.words(), FUEL, pre, heap)?;
    let f = p.fill;
    let expected = [&[1, f.moves.lamports as u64, f.moves.amount as u64][..], &f.tx, &[nonce, slot], &a.market, &inst].concat();
    let counts = SemTileCounts::of(&exec);
    if exec.statement.outcome != SemOutcome::Ok
        || exec.statement.settled_root != f.after.commitment()
        || exec.statement.outs != expected
        || !counts.fits(&room())
    {
        return Err(invalid(&format!("shared book statement mismatch {:?} {counts:?}", exec.statement.outcome)));
    }
    Ok((f, exec))
}

pub fn prove(
    at: &Book,
    key: &fission::PoolKey,
    a: Action,
    inst: Root,
    nonce: u64,
    slot: u64,
    entropy: [u8; 32],
) -> Result<(Fill, LastWireProof), SemVmError> {
    let (f, exec) = run(at, key, a, inst, nonce, slot)?;
    Ok((f, LastWireProof::of(program(), exec, LastOpening::ROOM, &room(), entropy)?))
}

pub fn shape_files() -> Result<Vec<(&'static str, String)>, SemVmError> {
    let none = fission::Rate { parts: 0, cap: 0 };
    let key = fission::PoolKey { terms: Terms { fee: none, transfer: none }, asset: 1 };
    let op = LobOp::Quote { maker: 1, quote: Quote { slot: 0, ask: true, price: SCALE, qty: MIN_QUOTE } };
    let a = Action { market: [2; 4], actor: [1; 4], op, once: 0 };
    let now = std::time::Instant::now();
    let (_, proof) = prove(&Book::default(), &key, a, [3; 4], 0, 0, [0; 32])?;
    let elapsed = now.elapsed();
    eprintln!(
        "shared book {:?}, {} region rows, {} proof bytes, {} ms",
        room(),
        program().regions().iter().zip(room().activations).map(|(r, n)| r.system.num_rows() * n).sum::<usize>(),
        proof.proof.to_bytes().len(),
        elapsed.as_millis()
    );
    proof.files()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn empty_book() -> Book {
        Book { min_quote: 100_000, ..Default::default() }
    }
    fn key() -> fission::PoolKey {
        let none = fission::Rate { parts: 0, cap: 0 };
        fission::PoolKey { terms: Terms { fee: none, transfer: none }, asset: 17 }
    }
    fn quote(id: u64, ask: bool, price: u64, qty: u64) -> Action {
        Action { market: [999; 4], actor: [id; 4], once: u64::from(qty == 0), op: LobOp::Quote { maker: id, quote: Quote { slot: 0, ask, price, qty } } }
    }
    fn take(sell: bool, amount: u64, limit: u64) -> Action {
        Action { market: [999; 4], actor: [998; 4], once: 1, op: LobOp::Take { ask: Ask { sell, amount, least: 1 }, limit: Some(limit) } }
    }

    #[test]
    fn three_receipts_two_prices_partial_and_reuse() {
        let mut at = empty_book();
        let run_one = |b: &Book, a, i| run(b, &key(), a, [8; 4], i, 9).unwrap().0;
        for (i, p) in [(1, 2), (2, 1), (3, 1)] {
            at = run_one(&at, quote(i, true, p * SCALE, 100000), i - 1).after;
        }
        assert!(preview(&at, &key(), take(false, 300000, SCALE)).is_err());
        assert!(preview(&at, &key(), quote(4, false, SCALE, 100_000)).is_err());
        let first = run_one(&at, take(false, 120000, SCALE), 3);
        assert_eq!(first.after.receipt(2).unwrap().slot.owed, 100000);
        assert_eq!(first.after.receipt(3).unwrap().slot.owed, 20000);
        let f = run_one(&at, take(false, 300000, 2 * SCALE), 3);
        assert_eq!((f.steps, f.answer), (3, Answer::Paid(250000)));
        at = f.after;
        for (id, gain) in [(3, [100000, 0]), (1, [100000, 50000]), (2, [100000, 0])] {
            let cancel = quote(id, true, 0, 0);
            assert!(preview(&at, &key(), Action { actor: [77; 4], ..cancel }).is_err());
            let f = run_one(&at, cancel, id + 4);
            assert_eq!(f.answer, Answer::Moved(gain));
            at = f.after;
            assert!(preview(&at, &key(), cancel).is_err());
        }
        assert_eq!(at.reserves.holds(), [0, 0]);
        at = run_one(&at, quote(4, false, 3 * SCALE, 100000), 8).after;
        assert!(preview(&at, &key(), quote(1, true, 0, 0)).is_err());
        at = run_one(&at, take(true, 20000, 3 * SCALE), 9).after;
        assert_eq!(run_one(&at, quote(4, false, 0, 0), 10000).answer, Answer::Moved([240000, 20000]));
    }

    #[test]
    fn winners_across_all_256_leaves_and_fourth_refusal() {
        for sell in [false, true] {
            let mut at = empty_book();
            for id in 1..=CAPACITY as u64 {
                let p = if sell { id / 2 + 1 } else { 130 - id / 2 };
                at = preview(&at, &key(), quote(id, !sell, p * SCALE, 100000)).unwrap().after;
            }
            // Storage order disagrees with both time and price.
            at.leaves.swap(254, 5);
            at.leaves.swap(255, 177);
            let mut reference: Vec<_> = at.leaves.iter().map(|r| r.slot).collect();
            let mut amount = 0;
            let mut gross = 0;
            let limit = if sell { 1 } else { 200 * SCALE };
            for count in 1..=4 {
                let s = reference.iter_mut().filter(|s| s.qty != 0).min_by_key(|s| (if sell { !s.price } else { s.price }, s.seq)).unwrap();
                let q = s.qty;
                let pay = q * (s.price / SCALE);
                s.qty -= q;
                s.owed = if sell { q } else { pay };
                amount += s.owed;
                gross += if sell { pay } else { q };
                let res = run(&at, &key(), take(sell, amount, limit), [8; 4], count, 0);
                if count > K as u64 {
                    assert!(res.is_err());
                    break;
                }
                let f = res.unwrap().0;
                assert_eq!(f.answer, Answer::Paid(gross));
                assert_eq!(f.after.leaves.iter().map(|r| r.slot).collect::<Vec<_>>(), reference);
            }
        }
    }

    #[test]
    fn authenticated_paths_and_maker_are_checked_by_the_emitted_book() {
        let a = quote(1, true, SCALE, MIN_BASE);
        let b = preview(&empty_book(), &key(), a).unwrap().after;
        for act in [quote(1, true, 0, 0), take(false, 10000, SCALE)] {
            let p = prepare(&b, &key(), act).unwrap();
            let (root, heap) = advice(&b, act, &p, [3; 4], 1, 4);
            for cell in [50, 52, 54, 60, 72, 74, 76, 78, 80, 118, 120, 122] {
                let mut changed = heap.clone();
                changed[2 * cell] ^= 1;
                let result = program().execute_with_args(4, 0, 0, &key().terms.words(), FUEL, root, changed);
                assert!(!result.is_ok_and(|e| e.statement.outcome == SemOutcome::Ok), "cell {cell}");
            }
        }
    }

    // Construct the inner receipt independently. The wrapper must enforce
    // the full tree's winner, other side and maker, even if Lob alone
    // accepts the projected slots.
    fn raw_projection(at: &Book, a: Action, ids: &[usize]) -> bool {
        let mut before = Orderbook { reserves: at.reserves, next: at.next, ..Orderbook::EMPTY };
        for (s, &i) in before.slots.iter_mut().zip(ids) {
            *s = at.leaves[i].slot;
        }
        let mut after = before;
        let taken = after.apply(&key().terms, &a.op).unwrap();
        let mut out = at.clone();
        out.reserves = after.reserves;
        out.next = after.next;
        for (&i, &slot) in ids.iter().zip(&after.slots) {
            out.leaves[i] = if slot.maker == 0 {
                Receipt::default()
            } else if at.leaves[i].slot.maker == 0 {
                Receipt { owner: a.actor, once: a.once, slot }
            } else {
                Receipt { slot, ..at.leaves[i] }
            };
        }
        let fill = Fill { after: out, answer: taken.answer, moves: Moves::lamports(0), salt: [0; 4], tx: [0; 4], steps: taken.steps.len() };
        let p = Projection { before, after, indices: ids.to_vec(), taken, fill };
        let (pre, arena) = advice(at, a, &p, [3; 4], 0, 1);
        program().execute_with_args(4, 0, 0, &key().terms.words(), FUEL, pre, arena).is_ok_and(|e| e.statement.outcome == SemOutcome::Ok)
    }

    #[test]
    fn two_takers_in_one_slot_bind_their_actual_payouts() {
        let mut b = Book::default();
        for (id, tick) in [(1, 1), (2, 2)] {
            b = preview(&b, &key(), quote(id, true, tick * SCALE, MIN_QUOTE)).unwrap().after;
        }
        let first = take(false, MIN_QUOTE, 2 * SCALE);
        let second = Action { actor: [997; 4], ..first };
        let quoted = preview(&b, &key(), second).unwrap();
        let maker = b.receipt(1).unwrap().owner;
        let (f, _) = run(&b, &key(), first, [8; 4], 2, 7).unwrap();
        let (g, _) = run(&f.after, &key(), second, [8; 4], 3, 7).unwrap();
        assert_eq!(quoted.answer, Answer::Paid(MIN_QUOTE));
        assert_eq!(g.answer, Answer::Paid(MIN_QUOTE / 2));
        assert_ne!(g.tx, quoted.tx);
        assert_eq!(g.after.receipt(1).unwrap().owner, maker);
        assert_eq!(g.after.receipt(1).unwrap().slot.owed, MIN_QUOTE);
        assert_eq!(g.after.receipt(2).unwrap().slot.owed, MIN_QUOTE);
    }

    #[test]
    fn both_sides_meet_the_pinned_notional_and_asks_the_base_floor() {
        let a = Book::default();
        let lower = Book { min_quote: MIN_QUOTE - 1, ..a.clone() };
        assert_ne!(a.commitment(), lower.commitment());
        for ask in [false, true] {
            let op = quote(1, ask, SCALE, MIN_QUOTE - 1);
            assert!(raw_projection(&lower, op, &[0]));
            assert!(!raw_projection(&a, op, &[0]));
            assert!(raw_projection(&a, quote(1, ask, SCALE, MIN_QUOTE), &[0]));
        }
        assert!(!raw_projection(&a, quote(1, true, 2000 * SCALE, MIN_BASE - 1), &[0]));
        // Both sides of this comparison exceed one 64-bit word.
        let high = Book { min_quote: 1 << 50, ..a };
        assert!(raw_projection(&high, quote(1, true, 1 << 50, SCALE), &[0]));
        assert!(!raw_projection(&high, quote(1, true, 1 << 50, SCALE - 1), &[0]));
    }

    #[test]
    fn minimum_only_applies_to_the_posted_leg() {
        for ask in [false, true] {
            let empty = empty_book();
            let min = if ask { MIN_BASE } else { 100_000 };
            let too_small = quote(1, ask, SCALE, min - 1);
            assert!(preview(&empty, &key(), too_small).is_err());
            assert!(!raw_projection(&empty, too_small, &[0]));
            let b = run(&empty, &key(), quote(1, ask, SCALE, min), [3; 4], 0, 0).unwrap().0.after;
            let action = take(!ask, min - 1, if ask { u64::MAX } else { 0 });
            let rest = run(&b, &key(), action, [3; 4], 1, 0).unwrap().0.after;
            assert_eq!(rest.leaves[0].slot.qty, 1);
            let release = run(&rest, &key(), quote(1, ask, 0, 0), [3; 4], 2, 0).unwrap().0;
            assert_eq!(release.after.reserves.holds(), [0, 0]);
        }
    }

    #[test]
    fn emitted_wrapper_checks_priority_crossing_owner_and_budget() {
        let mut b = empty_book();
        for (id, tick) in [(1, 2), (2, 1), (3, 1), (4, 3)] {
            b = preview(&b, &key(), quote(id, true, tick * SCALE, 100000)).unwrap().after;
        }
        assert!(raw_projection(&b, take(false, 100000, 2 * SCALE), &[1]));
        assert!(!raw_projection(&b, take(false, 100000, 2 * SCALE), &[0]));
        assert!(!raw_projection(&b, take(false, 100000, 2 * SCALE), &[2]));
        assert!(!raw_projection(&b, take(false, 500000, 3 * SCALE), &[1, 2, 0]));
        assert!(!raw_projection(&b, take(false, 1, 0), &[1]));
        assert!(!raw_projection(&b, quote(5, false, SCALE, 100000), &[4]));
        assert!(raw_projection(&b, quote(2, true, 0, 0), &[1]));
        let wrong = Action { actor: [91; 4], ..quote(2, true, 0, 0) };
        assert!(!raw_projection(&b, wrong, &[1]));
    }
}
