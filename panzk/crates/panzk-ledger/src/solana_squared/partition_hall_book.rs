// SPDX-License-Identifier: AGPL-3.0-or-later
//! One binary batch of a named partition's bearer claims. The two
//! prices sum to the price of one lot of complete sets. This room
//! does not mint sets or discard legs.
use super::*;
use crate::solana_squared::step::Moves;

pub const SHAPE: &str = "general_partition_hall";
pub const ORDERS: usize = 8;
const ZERO: Root = [0; 4];

pub(super) fn book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| load(include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/general_partition_hall.semstate"), 17))
}

#[derive(Clone, Copy)]
pub struct BatchKey {
    pub issuer: Root,
    pub q: u64,
    pub lot: u64,
    pub closes: u64,
    pub deadline: u64,
}

impl BatchKey {
    fn fields(&self) -> [Root; 3] {
        [[0x48414c4c3031, self.q, self.closes, self.deadline], self.issuer, [self.lot, ORDERS as u64, 0, 0]]
    }

    pub fn registration(&self, shape: Root) -> Result<ProvenKey, String> {
        if self.issuer[0] == 0 || self.closes >= self.deadline
            || !self.lot.checked_mul(self.q).is_some_and(|p| (1..LIMIT).contains(&p)) {
            return Err("invalid batch terms".into());
        }
        Ok(ProvenKey { shapes: vec![shape, RIGHTS_MARK], terms: chain(&self.fields()), asset: 0 })
    }
}

/// The two low bits of mask indicate which goods the order covers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Order {
    pub owner: Root,
    pub mask: u64,
    pub lots: u64,
    pub limit: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Row {
    order: Order,
    sell: bool,
    credit: Root,
}

fn product(a: u64, b: u64) -> Result<u64, String> {
    a.checked_mul(b).filter(|v| *v < LIMIT).ok_or_else(|| "order value outside the ledger".into())
}

impl Row {
    fn words(&self) -> Root {
        [u64::from(self.sell), self.order.mask, self.order.lots, self.order.limit]
    }

    fn allocate(&self, key: &BatchKey, x: u64, prices: [u64; 2]) -> Result<Root, String> {
        let o = self.order;
        let value = |i: usize, n: u64| if o.mask & (1 << i) == 0 { 0 } else { n };
        let p = value(0, prices[0]) + value(1, prices[1]);
        if x > o.lots || (p < o.limit && x != o.lots) || (p > o.limit && x != 0) {
            return Err("allocation away from demand".into());
        }
        let n = product(x, key.lot)?;
        let cash = if self.sell { product(p, o.lots - x)? }
            else { self.credit[0].checked_sub(product(p, x)?).ok_or("negative refund")? };
        Ok([cash, value(0, n), value(1, n), 0])
    }
}

#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct State {
    cleared: bool,
    rows: Vec<Row>,
}

impl State {
    pub fn cleared(&self) -> bool { self.cleared }

    pub fn rows(&self) -> impl Iterator<Item = (Order, bool, Root)> + '_ {
        self.rows.iter().map(|r| (r.order, r.sell, r.credit))
    }

    /// The receiver must still compare the resulting commitment to the ledger.
    pub fn restore(cleared: bool, rows: Vec<(Order, bool, Root)>) -> Option<Self> {
        if rows.len() > ORDERS || rows.iter().any(|(o, _, c)| o.owner[0] == 0 || o.lots == 0
            || !(1..=3).contains(&o.mask) || o.limit >= LIMIT || c[3] != 0) { return None; }
        let rows = rows.into_iter().map(|(order, sell, credit)| Row { order, sell, credit }).collect();
        let state = Self { cleared, rows };
        state.fields().ok()?;
        Some(state)
    }

    fn fields(&self) -> Result<[Root; 3], String> {
        let mut total = [0u64; 3];
        let mut root = ZERO;
        for r in &self.rows {
            for (v, n) in total.iter_mut().zip(r.credit) {
                *v = v.checked_add(n).filter(|v| *v < LIMIT).ok_or("hall balance")?;
            }
            root = h(h(h(root, r.order.owner), r.words()), r.credit);
        }
        Ok([[u64::from(self.cleared), self.rows.len() as u64, total[0], 0], root, [total[1], total[2], 0, 0]])
    }

    fn open(&self) -> Result<[Root; 2], String> {
        let [header, rows, totals] = self.fields()?;
        Ok([header, h(rows, totals)])
    }

    pub fn commitment(&self, key: &BatchKey) -> Result<Root, String> {
        let [header, rows] = self.open()?;
        Ok(h(h(key.registration(ZERO)?.terms, header), rows))
    }

    pub fn owed(&self, index: usize) -> Option<(Root, Root)> {
        self.rows.get(index).map(|r| (r.order.owner, r.credit))
    }
}

pub enum Action {
    Bid(Order),
    Offer(Order),
    /// Allocations are what buyers receive and sellers retain.
    Clear { keeper: Root, prices: [u64; 2], allocations: Vec<u64> },
    Take(usize),
}

pub struct Plan {
    pub run: Run,
    pub place: Place,
    pub after: State,
    pub participant: Root,
    pub moves: Moves,
    pub rights: StepRightsBook,
    pub salt: Root,
    pub number: u64,
}

pub fn plan(k: &BatchKey, s: &State, action: &Action, mut place: Place) -> Result<Plan, String> {
    let terms = k.registration(ZERO)?.terms;
    let old = s.open()?;
    let mut after = s.clone();
    let (mut o, mut c) = (ZERO, ZERO);
    let mut fills = vec![];
    let (a, who) = match action {
        Action::Bid(order) | Action::Offer(order) => {
            let sell = matches!(action, Action::Offer(_));
            if s.cleared || s.rows.len() >= ORDERS || place.slot >= k.closes || !(1..=3).contains(&order.mask)
                || order.lots == 0 || order.limit >= LIMIT || (!sell && order.limit == 0) {
                return Err("closed or invalid order".into());
            }
            let units = product(order.lots, k.lot)?;
            if sell {
                for i in 0..2 { if order.mask & (1 << i) != 0 { c[1+i] = units; } }
            } else { c[0] = product(order.limit, order.lots)?; }
            let row = Row { order: *order, sell, credit: c };
            o = row.words();
            after.rows.push(row);
            ([o[0], old[0][1], 0, 0], order.owner)
        }
        Action::Clear { keeper, prices, allocations } => {
            if s.cleared || s.rows.is_empty() || s.rows.len() != allocations.len()
                || !(k.closes..k.deadline).contains(&place.slot)
                || prices[0].checked_add(prices[1]) != Some(k.lot * k.q) {
                return Err("wrong batch, prices or window".into());
            }
            let mut balance = [0i128; 3];
            for (r, &x) in after.rows.iter_mut().zip(allocations) {
                let new = r.allocate(k, x, *prices)?;
                for i in 0..3 { balance[i] += i128::from(new[i]) - i128::from(r.credit[i]); }
                r.credit = new;
            }
            if balance != [0; 3] { return Err("unbalanced clearing".into()); }
            after.cleared = true;
            fills.clone_from(allocations);
            ([2, 0, prices[0], prices[1]], *keeper)
        }
        Action::Take(i) => {
            if *i >= s.rows.len() || (!s.cleared && place.slot < k.deadline) { return Err("no available deposit".into()); }
            let row = after.rows.remove(*i);
            o = row.words();
            c = row.credit;
            ([3, *i as u64, 0, 0], row.order.owner)
        }
    };
    let home = place.key;
    if who[0] == 0 || home[0] == 0 || who == home || home == k.issuer || who == k.issuer {
        return Err("hall, participant and issuer must be distinct".into());
    }
    let new = after.open()?;
    let mut rights = StepRightsBook::default();
    let mut our = ZERO;
    let mut their = ZERO;
    let take = a[0] == 3;
    for (kind, n) in [(0, c[1]), (1, c[2])] {
        if n == 0 { continue; }
        let (from, to) = if take { (home, who) } else { (who, home) };
        let pair = StepRightsBook::transfer(k.issuer, kind, from, to, n).map_err(|e| format!("{e:?}"))?;
        rights.0.extend(pair.0);
        let delta = if take { -(n as i64) } else { n as i64 };
        our = h(h(our, k.issuer), [kind, delta as u64, 0, 0]);
        their = h(h(their, k.issuer), [kind, (-delta) as u64, 0, 0]);
    }
    let number = if take { (1 << 63) | a[1] } else { o[3] };
    let mut names = vec![home, who];
    let salt = if rights.0.is_empty() {
        chain(&[[0x48414c4c504159, a[0], a[1], 0], home, who, o, a, new[1]])
    } else {
        names.extend(rights.keys());
        names.push(chain(&[[28, 0, 0, 0], ZERO, ZERO, [5, 0, 0, 0]]));
        chain(&[[26, number, 0, 0], home, our, who, their])
    };
    let tx = tx_of(&salt, &[], names.into_iter());
    if place.tx != ZERO && place.tx != tx { return Err("wrong hall transaction".into()); }
    place.tx = tx;
    let mut heap = header(place.outs());
    heap.extend(k.fields().as_flattened());
    heap.extend(old.as_flattened());
    heap.extend(new.as_flattened());
    heap.extend([a, who, o, c].as_flattened());
    heap.extend(rights.keys().flatten());
    heap.resize(76, 0);
    if a[0] < 2 {
        let [_, rows, totals] = s.fields()?;
        heap.extend(rows);
        heap.extend(totals);
    } else {
        for (i, r) in s.rows.iter().enumerate() {
            heap.extend([r.order.owner, r.words(), r.credit, [fills.get(i).copied().unwrap_or(0), 0, 0, 0]].as_flattened());
        }
    }
    let moves = Moves::lamports(new[0][2] as i64 - old[0][2] as i64);
    let mut outputs = vec![new[0][1], moves.lamports as u64, 0];
    outputs.extend(place.outs());
    let run = Run { program: book(), terms, before: s.commitment(k)?, after: after.commitment(k)?, outputs, heap };
    Ok(Plan { run, place, after, participant: who, moves, rights, salt, number })
}

fn place(slot: u64) -> Place {
    Place { inst: [7; 4], slot, key: [5; 4], nonce: 0, tx: ZERO }
}

fn full() -> Result<(BatchKey, State, Plan), String> {
    let k = BatchKey { issuer: [17; 4], q: 5, lot: 2, closes: 10, deadline: 20 };
    let mut s = State::default();
    for i in 0..ORDERS {
        let o = Order { owner: [21 + i as u64; 4], mask: 3, lots: 2, limit: if i%2 == 0 {5} else {15} };
        let action = if i%2 == 0 { Action::Offer(o) } else { Action::Bid(o) };
        s = plan(&k, &s, &action, place(1))?.after;
    }
    let clear = Action::Clear { keeper: [43; 4], prices: [4, 6], allocations: [0, 2].repeat(ORDERS/2) };
    let done = plan(&k, &s, &clear, place(10))?;
    Ok((k, s, done))
}

pub fn room() -> &'static SemTileCounts {
    static ROOM: OnceLock<SemTileCounts> = OnceLock::new();
    ROOM.get_or_init(|| {
        let (k, s, p) = full().expect("sizing batch");
        let mut r = p.run.room().expect("clear fits");
        let offer = Action::Offer(s.rows[0].order);
        let add = plan(&k, &State::default(), &offer, place(1)).expect("sizing offer");
        let take = plan(&k, &p.after, &Action::Take(1), place(11)).expect("sizing take");
        for action in [add, take] {
            let n = action.run.room().expect("claim movement fits");
            for (a, b) in r.activations.iter_mut().zip(n.activations) { *a = (*a).max(b); }
            r.hash_ops = r.hash_ops.max(n.hash_ops);
            r.arena_words = r.arena_words.max(n.arena_words);
        }
        r
    })
}

pub fn shape_files() -> Result<Vec<(&'static str, String)>, String> {
    full()?.2.run.prove(room(), [91; 32])?.files().map_err(|e| format!("hall descriptor: {e:?}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn checked(p: &Plan) {
        assert!(SemTileCounts::of(&p.run.execute().unwrap()).fits(room()));
    }

    #[test]
    fn crossed_baskets_withdraw_and_timeout() {
        let (k, s, mut p) = full().unwrap();
        checked(&p);
        assert_eq!(p.after.owed(0).unwrap().1, [20, 0, 0, 0]);
        assert_eq!(p.after.owed(1).unwrap().1, [10, 4, 4, 0]);
        for i in [0, 5, 16, 20, 28, 30, 32, 36, 38, 40, 44, 46, 47, 76, 80, 81, 82, 83, 84, 88, 104] {
            p.run.heap[i] ^= 1;
            assert!(p.run.execute().is_err(), "changed clearing word {i}");
            p.run.heap[i] ^= 1;
        }
        let mut remaining = p.after;
        while !remaining.rows.is_empty() {
            let t = plan(&k, &remaining, &Action::Take(0), place(15)).unwrap();
            checked(&t);
            remaining = t.after;
        }
        assert!(plan(&k, &remaining, &Action::Take(0), place(15)).is_err());
        assert!(plan(&k, &s, &Action::Take(1), place(19)).is_err());
        let t = plan(&k, &s, &Action::Take(1), place(20)).unwrap();
        checked(&t);
        assert_eq!(t.moves.lamports, -30);
        let seller = plan(&k, &s, &Action::Take(0), place(20)).unwrap();
        checked(&seller);
        assert_eq!(seller.rights.0.len(), 4);
        let mut proof = p.run.prove(room(), [75; 32]).unwrap();
        proof.statement.outs[1] ^= 1;
        assert!(proof.verify().is_err());
    }

    #[test]
    fn cannot_overfill_a_bearer_column() {
        let (mut k, _, _) = full().unwrap();
        k.lot = 1;
        let offer = |lots| Action::Offer(Order { owner: [40; 4], mask: 1, lots, limit: 3 });
        let first = plan(&k, &State::default(), &offer(LIMIT - 2), place(1)).unwrap();
        checked(&first);
        assert!(plan(&k, &first.after, &offer(2), place(2)).is_err());
        let mut last = plan(&k, &first.after, &offer(1), place(2)).unwrap();
        checked(&last);
        // Rebuild the entire transcript of the same deposit from a
        // hypothetical opening containing LIMIT-1 rather than LIMIT-2.
        let prior = plan(&k, &State::default(), &offer(LIMIT - 1), place(1)).unwrap().after;
        let [_, rows, totals] = prior.fields().unwrap();
        last.run.before = prior.commitment(&k).unwrap();
        last.run.heap[32..36].copy_from_slice(&h(rows, totals));
        last.run.heap[76..80].copy_from_slice(&rows);
        last.run.heap[80..84].copy_from_slice(&totals);
        let row = &last.after.rows[1];
        let post = h(h(h(h(rows, row.order.owner), row.words()), row.credit), [LIMIT, 0, 0, 0]);
        last.run.heap[40..44].copy_from_slice(&post);
        last.run.after = h(h(last.run.terms, last.after.open().unwrap()[0]), post);
        assert!(last.run.execute().is_err());
    }

    #[test]
    fn complementary_bids_match_an_interval_offer() {
        let (k, _, _) = full().unwrap();
        let maker = Order { owner: [40; 4], mask: 3, lots: 1, limit: 9 };
        let mut p = plan(&k, &State::default(), &Action::Offer(maker), place(0)).unwrap();
        checked(&p);
        assert_eq!(p.rights.0.len(), 4);
        for i in [48, 52, 53, 54, 55, 57, 58, 60, 64, 68, 72] {
            p.run.heap[i] ^= 1;
            assert!(p.run.execute().is_err(), "changed offer word {i}");
            p.run.heap[i] ^= 1;
        }
        for mask in 1..=2 {
            let o = Order { owner: [40+mask; 4], mask, lots: 1, limit: if mask == 1 { 5 } else { 7 } };
            p = plan(&k, &p.after, &Action::Bid(o), place(8)).unwrap();
            checked(&p);
        }
        let action = |prices, allocations| Action::Clear { keeper: [43; 4], prices, allocations };
        for a in [action([4,6], vec![0,1]), action([4,6], vec![0,0,1]), action([3,6], vec![0,1,1])] {
            assert!(plan(&k, &p.after, &a, place(10)).is_err());
        }
        let clear = action([4,6], vec![0,1,1]);
        assert!(plan(&k, &p.after, &clear, place(9)).is_err());
        assert!(plan(&k, &p.after, &clear, place(20)).is_err());
        let done = plan(&k, &p.after, &clear, place(10)).unwrap();
        checked(&done);
        let alternate = action([3,7], vec![0,1,1]);
        let other = plan(&k, &p.after, &alternate, place(10)).unwrap();
        checked(&other);
        assert_ne!(other.place.tx, done.place.tx);
        assert!(plan(&k, &p.after, &alternate, done.place).is_err());
        assert!(plan(&k, &done.after, &clear, place(10)).is_err());
        for (i, credit) in [[10,0,0,0], [1,2,0,0], [1,0,2,0]].into_iter().enumerate() {
            assert_eq!(done.after.owed(i).unwrap().1, credit);
            checked(&plan(&k, &done.after, &Action::Take(i), place(11)).unwrap());
        }
    }
}
