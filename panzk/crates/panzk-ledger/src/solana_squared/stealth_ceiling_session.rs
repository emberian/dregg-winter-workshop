// SPDX-License-Identifier: AGPL-3.0-or-later
//! Passive, whole-lot CoW orders that rest over several batches.
//!
//! Each RSS machine holds two adjacent components. Reshares require private,
//! authenticated point-to-point links and independent fresh pair seeds.
//! At settlement the venue pins the *ordered residual human flow* for this
//! escrow, after priority allocation, separately from the prover's opening.
//! Neither the committee nor this module authenticates that input tape.
//! Wrap replay in the settlement proof and spend the escrow exactly once.
#![forbid(unsafe_code)]

use super::compact_dark_order::{CompactMarket, Hash, OrderTerms, OrderWitness};
use super::compact_dark_order::KeeperMintCap;
use super::flow_curve::{FlowSide, Q1, add_mod, mul_mod, sub_mod};
use super::flow_keeper::{FlowClear, GRAINS};
use super::shielded_note::hash32;
use dreggference_wire::pool5::DrgPool5Note;
use dsig_field::keccak::{FieldStream, TurboShake256};
use dsig_field::rng::XofRng;
use zeroize::Zeroizing;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    Terms,
    Range,
    Tape,
    Escrow,
    Output,
    Share,
    Entropy,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PriceLadder {
    /// Atoms per grain. There are GRAINS grains in one whole lot.
    pub prices: [u64; 128],
    pub size: u64,
}

impl PriceLadder {
    fn check(&self) -> Result<(), Error> {
        if self.size == 0
            || self.prices[0] == 0
            || self.prices.windows(2).any(|p| p[0] > p[1])
            || self.prices[127].max(self.size) > u64::MAX / GRAINS
        {
            return Err(Error::Range);
        }
        Ok(())
    }

    fn absorb(&self, h: &mut TurboShake256) {
        h.absorb_u64(self.size);
        for &p in &self.prices {
            h.absorb_u64(p);
        }
    }

    fn collateral(&self, o: &OrderWitness) -> u64 {
        GRAINS
            * match o.side {
                FlowSide::Sell => self.size,
                FlowSide::Buy => self.prices[o.limit_tick as usize],
            }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StealthCeilingTerms {
    pub order: OrderTerms,
    pub max_lots_per_batch: u64,
    pub start_batch: u64,
    pub horizon_batches: u64,
    /// This version refuses curve liquidity, including a bid above the floor.
    pub passive_cow_only: bool,
}

/// The public tape contains only prices, rations and an attested threshold bit.
/// The book is responsible for allocating passive rations from human flow only.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StealthBatchClear {
    pub batch: u64,
    pub clear: FlowClear,
    pub k_passive_buy: u64,
    pub k_passive_sell: u64,
    pub crowd_ok: bool,
}
pub type Clear = StealthBatchClear;

/// This public cap keeps an entire maximal order below Q1 even after repricing.
pub const MAX_PRICE: u64 = (Q1 - 1) / ((1u64 << 30) * GRAINS);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u64)]
pub enum StealthHorizon {
    H8 = 8,
    H16 = 16,
    H64 = 64,
    H256 = 256,
}

impl StealthBatchClear {
    pub fn from_locked(
        batch: u64,
        clear: FlowClear,
        k_passive_buy: u64,
        k_passive_sell: u64,
        qualifying_orders: usize,
        min_crowd_orders: usize,
    ) -> Result<Self, Error> {
        if min_crowd_orders < 2 {
            return Err(Error::Terms);
        }
        let crowd_ok = qualifying_orders >= min_crowd_orders;
        if !crowd_ok && (k_passive_buy != 0 || k_passive_sell != 0) {
            return Err(Error::Tape);
        }
        Ok(Self {
            batch,
            clear,
            k_passive_buy,
            k_passive_sell,
            crowd_ok,
        })
    }

    fn check(&self, l: &PriceLadder) -> Result<(), Error> {
        let c = self.clear;
        if c.tick >= 128
            || c.size != l.size
            || !(1..=MAX_PRICE).contains(&c.price)
            || c.k_buy > GRAINS
            || c.k_sell > GRAINS
            || self.k_passive_buy > GRAINS
            || self.k_passive_sell > GRAINS
            || (!self.crowd_ok && (self.k_passive_sell != 0 || self.k_passive_buy != 0))
        {
            return Err(Error::Tape);
        }
        Ok(())
    }
}

impl StealthCeilingTerms {
    /// Private book adapter. Retick against the original absolute limit.
    /// Return no slice if the whole current ladder is outside that limit.
    pub fn slice(
        &self,
        locked: &PriceLadder,
        current: &PriceLadder,
        remaining_grains: u64,
    ) -> Result<Option<(FlowSide, u8, u64)>, Error> {
        let o = &self.order.witness;
        o.check().map_err(|_| Error::Terms)?;
        locked.check()?;
        current.check()?;
        if !self.passive_cow_only || current.size != locked.size || remaining_grains > o.lots * GRAINS {
            return Err(Error::Terms);
        }
        let amount = self.max_lots_per_batch.min(remaining_grains / GRAINS);
        if amount == 0 {
            return Ok(None);
        }
        let limit = locked.prices[o.limit_tick as usize];
        let tick = match o.side {
            FlowSide::Sell => current.prices.iter().position(|&p| p >= limit),
            FlowSide::Buy => current.prices.iter().rposition(|&p| p <= limit),
        };
        Ok(tick.map(|i| (o.side, i as u8, amount)))
    }

    pub fn intent_commitment(&self, market: &CompactMarket, locked: &PriceLadder) -> Hash {
        let mut h = TurboShake256::new(0x1f);
        h.absorb(b"DRGCEIL1")
            .absorb_u64(self.max_lots_per_batch)
            .absorb_u64(self.start_batch)
            .absorb_u64(self.horizon_batches)
            .absorb_u64(u64::from(self.passive_cow_only))
            .absorb_u64(
                locked
                    .prices
                    .get(self.order.witness.limit_tick as usize)
                    .copied()
                    .unwrap_or(0),
            )
            .absorb(&self.order.intent_commitment(market));
        h.digest32()
    }

    pub fn escrow_cm(&self, market: &CompactMarket, locked: &PriceLadder) -> Hash {
        let mut note = self.order.escrow_note(market);
        note.app_tag = self.intent_commitment(market, locked);
        note.commitment()
    }

    pub fn validate(&self, m: &CompactMarket, l: &PriceLadder) -> Result<u64, Error> {
        m.check().map_err(|_| Error::Terms)?;
        l.check()?;
        let o = &self.order.witness;
        o.check().map_err(|_| Error::Terms)?;
        let unit = l.collateral(o);
        // No residue-field wrap in either cumulative leg, even at the best tick.
        let worst = GRAINS * l.prices[127].max(l.size);
        if l.prices[127] > MAX_PRICE
            || !self.passive_cow_only
            || !(1..=o.lots).contains(&self.max_lots_per_batch)
            || !matches!(self.horizon_batches, 8 | 16 | 64 | 256)
            || o.lots > (Q1 - 1) / worst
            || self.order.cap.collateral_per_lot != unit
            || self.order.cap.escrow_amount != o.lots * unit
        {
            return Err(Error::Terms);
        }
        self.start_batch.checked_add(self.horizon_batches).ok_or(Error::Range)
    }
}

pub fn tape_commitment(escrow: &Hash, l: &PriceLadder, tape: &[Clear]) -> Hash {
    let mut h = TurboShake256::new(0x1f);
    h.absorb(b"DRGTAPE1").absorb(escrow);
    l.absorb(&mut h);
    h.absorb_u64(tape.len() as u64);
    for c in tape {
        h.absorb_u64(c.batch)
            .absorb_u64(c.clear.tick.into())
            .absorb_u64(c.clear.price)
            .absorb_u64(c.clear.size)
            .absorb_u64(c.clear.k_buy)
            .absorb_u64(c.clear.k_sell)
            .absorb_u64(c.k_passive_buy)
            .absorb_u64(c.k_passive_sell)
            .absorb_u64(c.crowd_ok.into());
    }
    h.digest32()
}

/// Prover-side opening. Only the commitments should be published.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Horizon {
    pub remaining_grains: u64,
    pub money: u64,
    pub goods: u64,
}

impl Horizon {
    pub fn notes(&self, m: &CompactMarket, t: &StealthCeilingTerms) -> [Hash; 2] {
        [
            t.order.money_note(m, self.money).commitment(),
            t.order.goods_note(m, self.goods).commitment(),
        ]
    }
}

/// Reference trace for the horizon relation. Never called by the online tracker.
pub fn run_stealth_ceiling(
    m: &CompactMarket,
    l: &PriceLadder,
    t: &StealthCeilingTerms,
    tape: &[Clear],
) -> Result<Horizon, Error> {
    t.validate(m, l)?;
    if tape.len() as u64 != t.horizon_batches {
        return Err(Error::Tape);
    }
    replay_prefix(m, l, t, tape)
}

/// A venue may close a halted window at its authenticated prefix. The prefix
/// length must come from the book clock, never from a committee-supplied tape.
pub fn replay_prefix(
    m: &CompactMarket,
    l: &PriceLadder,
    t: &StealthCeilingTerms,
    tape: &[Clear],
) -> Result<Horizon, Error> {
    t.validate(m, l)?;
    if tape.len() as u64 > t.horizon_batches {
        return Err(Error::Tape);
    }
    let o = &t.order.witness;
    let mut left = o.lots * GRAINS;
    let mut money = 0;
    let mut goods = 0;
    for (i, c) in tape.iter().enumerate() {
        c.check(l)?;
        if c.batch != t.start_batch + i as u64 {
            return Err(Error::Tape);
        }
        let ration = match o.side {
            FlowSide::Sell if c.clear.price >= l.prices[o.limit_tick as usize] => c.k_passive_sell,
            FlowSide::Buy if c.clear.price <= l.prices[o.limit_tick as usize] => c.k_passive_buy,
            _ => 0,
        };
        let fill = (left / GRAINS).min(t.max_lots_per_batch) * ration;
        money += fill * c.clear.price;
        goods += fill * c.clear.size;
        left -= fill;
    }
    let escrow = t.order.cap.escrow_amount;
    match o.side {
        FlowSide::Sell => goods = escrow - goods,
        FlowSide::Buy => money = escrow - money,
    }
    Ok(Horizon {
        remaining_grains: left,
        money,
        goods,
    })
}

/// Private authenticated book output, consumed only inside the prover.
/// Counts are after active priority and the venue's spot eligibility filter.
/// Never include these raw counts in the public clearing tape.
pub struct BookRow {
    pub batch: u64,
    pub clear: FlowClear,
    pub active_buy_grains: u128,
    pub active_sell_grains: u128,
    pub passive_buy_lots: u64,
    pub passive_sell_lots: u64,
    pub qualifying_orders: usize,
    pub min_crowd_orders: usize,
}

impl BookRow {
    pub fn public_clear(&self) -> Result<Clear, Error> {
        let share = |excess: u128, lots: u64| {
            if self.qualifying_orders < self.min_crowd_orders {
                return 0;
            }
            excess
                .checked_div(u128::from(lots))
                .unwrap_or(0)
                .min(u128::from(GRAINS)) as u64
        };
        let buy = self.active_buy_grains;
        let sell = self.active_sell_grains;
        Clear::from_locked(
            self.batch,
            self.clear,
            share(sell.saturating_sub(buy), self.passive_buy_lots),
            share(buy.saturating_sub(sell), self.passive_sell_lots),
            self.qualifying_orders,
            self.min_crowd_orders,
        )
    }
}

/// Prover composition point. Supply the authenticated book independently of the
/// opening. Recomputing both a false tape and its pins cannot change this input.
pub fn verify_book_horizon(
    pins: &HorizonPins,
    m: &CompactMarket,
    l: &PriceLadder,
    t: &StealthCeilingTerms,
    book: &[BookRow],
    notes: &[Hash; 2],
) -> Result<(), Error> {
    if book.len() as u64 != t.horizon_batches {
        return Err(Error::Tape);
    }
    let tape = book.iter().map(BookRow::public_clear).collect::<Result<Vec<_>, _>>()?;
    verify_horizon(pins, m, l, t, &tape, notes)
}

/// Values supplied by the locked book, independent of the submitted opening.
pub struct HorizonPins {
    pub escrow_cm: Hash,
    pub tape_cm: Hash,
    pub settlement_batch: u64,
}

pub fn verify_horizon(
    pins: &HorizonPins,
    m: &CompactMarket,
    l: &PriceLadder,
    t: &StealthCeilingTerms,
    tape: &[Clear],
    notes: &[Hash; 2],
) -> Result<(), Error> {
    if t.escrow_cm(m, l) != pins.escrow_cm {
        return Err(Error::Escrow);
    }
    if t.validate(m, l)? != pins.settlement_batch || tape_commitment(&pins.escrow_cm, l, tape) != pins.tape_cm {
        return Err(Error::Tape);
    }
    if run_stealth_ceiling(m, l, t, tape)?.notes(m, t) != *notes {
        return Err(Error::Output);
    }
    Ok(())
}

// Dealerless (1,3) RSS, a cyclic allocation of the nine products in FlowZeroLeakRss.
// Seat i holds additive components i and i+1. There is no global share vector
// in a machine, and only the horizon exposes a reconstruction operation.
#[derive(Clone, Copy, Default)]
struct Share(u64, u64);

impl Share {
    fn plus(self, y: Self) -> Self {
        Self(add_mod(self.0, y.0, Q1), add_mod(self.1, y.1, Q1))
    }
    fn minus(self, y: Self) -> Self {
        Self(sub_mod(self.0, y.0, Q1), sub_mod(self.1, y.1, Q1))
    }
    fn times(self, k: u64) -> Self {
        Self(mul_mod(self.0, k, Q1), mul_mod(self.1, k, Q1))
    }
}

const WIDTH: usize = 39;
type Bits = [Share; WIDTH];

fn whole_lots(grains: &Bits) -> Bits {
    let mut out = [Share::default(); WIDTH];
    out[..31].copy_from_slice(&grains[8..]);
    out
}

fn value(bits: &Bits) -> Share {
    bits.iter().rev().fold(Share::default(), |n, b| n.times(2).plus(*b))
}

/// Send only to i-1, receive only from i+1, over ordered private links.
/// On transport error discard the entire run, including pair seeds.
pub trait TrioChannel {
    fn exchange(&mut self, to_previous: u64) -> Result<u64, Error>;

    /// Override to send every independent product of the layer in one packet.
    fn exchange_layer(&mut self, words: Vec<u64>) -> Result<Vec<u64>, Error> {
        words.into_iter().map(|word| self.exchange(word)).collect()
    }
}

pub struct TrioSeat<C> {
    seat: usize,
    previous: FieldStream,
    next: FieldStream,
    channel: C,
}

impl<C: TrioChannel> TrioSeat<C> {
    /// Fresh independent, pairwise agreed seeds for this escrow and run only.
    pub fn new(seat: usize, escrow: &Hash, previous: Hash, next: Hash, channel: C) -> Result<Self, Error> {
        if seat >= 3 || previous == next || previous == [0; 32] || next == [0; 32] {
            return Err(Error::Share);
        }
        let stream = |seed: Hash| {
            let mut h = TurboShake256::new(0x1f);
            h.absorb(b"DRGRSS01").absorb(escrow).absorb(&seed);
            h.reader()
        };
        Ok(Self {
            seat,
            previous: stream(previous),
            next: stream(next),
            channel,
        })
    }

    fn public(&self, x: u64) -> Share {
        Share(if self.seat == 0 { x } else { 0 }, if self.seat == 2 { x } else { 0 })
    }

    fn products(&mut self, pairs: &[(Share, Share)]) -> Result<Vec<Share>, Error> {
        let mut outgoing = Vec::with_capacity(pairs.len());
        for &(x, y) in pairs {
            let local = add_mod(mul_mod(x.0, add_mod(y.0, y.1, Q1), Q1), mul_mod(x.1, y.0, Q1), Q1);
            let pad = sub_mod(self.next.next_below(Q1), self.previous.next_below(Q1), Q1);
            outgoing.push(add_mod(local, pad, Q1));
        }
        let incoming = self.channel.exchange_layer(outgoing.clone())?;
        if incoming.len() != outgoing.len() || incoming.iter().any(|&v| v >= Q1) {
            return Err(Error::Share);
        }
        Ok(outgoing.into_iter().zip(incoming).map(|(a, b)| Share(a, b)).collect())
    }

    // Parallel prefix subtraction. Each bit transforms the incoming borrow b
    // to g + p*b, with g = (!x & y), p = (x == y). Compose at doubling
    // distances, so the entire word needs only seven exchanges. The top
    // propagate bit also indicates equality of the two inputs.
    fn subtract(&mut self, x: &Bits, y: &Bits) -> Result<(Bits, Share, Share), Error> {
        let one = self.public(1);
        let pairs: Vec<_> = (0..WIDTH).map(|i| (x[i], y[i])).collect();
        let xy = self.products(&pairs)?;
        let mut g: Bits = std::array::from_fn(|i| y[i].minus(xy[i]));
        let mut prop: Bits = std::array::from_fn(|i| one.minus(x[i]).minus(y[i]).plus(xy[i].times(2)));
        for d in [1, 2, 4, 8, 16, 32] {
            let mut layer = Vec::with_capacity(2 * (WIDTH - d));
            for i in d..WIDTH {
                layer.push((prop[i], g[i - d]));
                layer.push((prop[i], prop[i - d]));
            }
            let z = self.products(&layer)?;
            for i in d..WIDTH {
                g[i] = g[i].plus(z[2 * (i - d)]);
                prop[i] = z[2 * (i - d) + 1];
            }
        }
        let diff = std::array::from_fn(|i| {
            let borrow = if i == 0 { Share::default() } else { g[i - 1] };
            x[i].minus(y[i]).minus(borrow).plus(g[i].times(2))
        });
        Ok((diff, g[WIDTH - 1], prop[WIDTH - 1]))
    }

    fn minimum(&mut self, a: &Bits, b: &Bits) -> Result<Bits, Error> {
        let lt = self.subtract(a, b)?.1;
        let pairs: Vec<_> = (0..WIDTH).map(|i| (lt, a[i].minus(b[i]))).collect();
        let adjustment = self.products(&pairs)?;
        Ok(std::array::from_fn(|i| b[i].plus(adjustment[i])))
    }

    // A carry-save tree reduces the complement of the balance plus nine
    // shifted partial products to two words. Every layer compresses triples
    // in parallel. Arithmetic here is modulo 2^39, independent of Q1.
    fn subtract_parts(&mut self, balance: &Bits, parts: [Bits; 9]) -> Result<Bits, Error> {
        let one = self.public(1);
        let mut rows = vec![balance.map(|b| one.minus(b))];
        rows.extend(parts);
        while rows.len() > 2 {
            let n = rows.len() / 3;
            let mut pairs = Vec::with_capacity(n * WIDTH);
            for triple in rows.chunks_exact(3) {
                for i in 0..WIDTH {
                    pairs.push((triple[0][i], triple[1][i]));
                }
            }
            let ab = self.products(&pairs)?;
            pairs.clear();
            for (j, triple) in rows.chunks_exact(3).enumerate() {
                for i in 0..WIDTH {
                    let xor = triple[0][i].plus(triple[1][i]).minus(ab[j * WIDTH + i].times(2));
                    pairs.push((xor, triple[2][i]));
                }
            }
            let extra = self.products(&pairs)?;
            let mut next = rows[3 * n..].to_vec();
            for j in 0..n {
                let mut sum = [Share::default(); WIDTH];
                let mut carry = [Share::default(); WIDTH];
                for i in 0..WIDTH {
                    let k = j * WIDTH + i;
                    sum[i] = pairs[k].0.plus(pairs[k].1).minus(extra[k].times(2));
                    if i + 1 < WIDTH {
                        carry[i + 1] = ab[k].plus(extra[k]);
                    }
                }
                next.push(sum);
                next.push(carry);
            }
            rows = next;
        }
        // ~(x+y) = ~x-y. The true result fits since fill <= offer * 256.
        Ok(self.subtract(&rows[0].map(|b| one.minus(b)), &rows[1])?.0)
    }
}

/// One party's pre-curve aggregate input. The two components stay at that seat.
#[derive(Clone)]
pub struct SharedOffer {
    seat: usize,
    escrow: Hash,
    batch: u64,
    pub sell: [u64; 2],
    pub limit_tick: [u64; 2],
    pub lots: [u64; 2],
}

impl SharedOffer {
    /// Private relation only. Check the cyclic replicas and the zero difference
    /// against the exact slice derived inside the prover. No public offer opens.
    pub fn binds(views: &[Self; 3], escrow: Hash, batch: u64, t: &StealthCeilingTerms, remaining: u64) -> bool {
        let consistent = |get: fn(&Self) -> [u64; 2], expected: u64| {
            let [a, b, c] = views.each_ref().map(get);
            a[0] < Q1
                && b[0] < Q1
                && c[0] < Q1
                && a[1] == b[0]
                && b[1] == c[0]
                && c[1] == a[0]
                && add_mod(a[0], b[0], Q1) == sub_mod(expected, c[0], Q1)
        };
        let w = &t.order.witness;
        let lots = t.max_lots_per_batch.min(remaining / GRAINS);
        lots < Q1
            && views
                .iter()
                .enumerate()
                .all(|(i, v)| v.seat == i && v.escrow == escrow && v.batch == batch)
            && consistent(|v| v.sell, u64::from(w.side == FlowSide::Sell))
            && consistent(|v| v.limit_tick, u64::from(w.limit_tick))
            && consistent(|v| v.lots, lots)
    }
}

pub struct StealthCeilingTracker {
    escrow: Hash,
    seat: usize,
    next_batch: u64,
    end: u64,
    sell: Share,
    tick: Bits,
    limit_price: Bits,
    cap: Bits,
    remaining: Bits,
    money: Share,
    goods: Share,
    ladder: PriceLadder,
}

/// Input sharing is done once by the trader. No committee member receives all three views.
pub fn share_ceiling(
    m: &CompactMarket,
    l: &PriceLadder,
    t: &StealthCeilingTerms,
) -> Result<[StealthCeilingTracker; 3], Error> {
    let end = t.validate(m, l)?;
    let mut rng = XofRng::from_os().map_err(|_| Error::Entropy)?;
    let mut seed = Zeroizing::new([0u8; 32]);
    rng.fill(&mut *seed);
    let mut h = TurboShake256::new(0x1f);
    h.absorb(b"DRGINP01").absorb(&*seed);
    let mut stream = h.reader();
    let mut split = |x| {
        let a = stream.next_below(Q1);
        let b = stream.next_below(Q1);
        let c = sub_mod(x, add_mod(a, b, Q1), Q1);
        [Share(a, b), Share(b, c), Share(c, a)]
    };
    let o = &t.order.witness;
    let sell = split(u64::from(o.side == FlowSide::Sell));
    let mut bits = |x: u64| -> [Bits; 3] {
        let columns: [[Share; 3]; WIDTH] = std::array::from_fn(|i| split((x >> i) & 1));
        std::array::from_fn(|p| std::array::from_fn(|i| columns[i][p]))
    };
    let tick = bits(o.limit_tick.into());
    let limit_price = bits(l.prices[o.limit_tick as usize]);
    let cap = bits(t.max_lots_per_batch);
    let remaining = bits(o.lots * GRAINS);
    Ok(std::array::from_fn(|seat| StealthCeilingTracker {
        escrow: t.escrow_cm(m, l),
        seat,
        next_batch: t.start_batch,
        end,
        sell: sell[seat],
        tick: tick[seat],
        limit_price: limit_price[seat],
        cap: cap[seat],
        remaining: remaining[seat],
        money: Share::default(),
        goods: Share::default(),
        ladder: l.clone(),
    }))
}

#[derive(Clone)]
pub struct HorizonShare {
    seat: usize,
    remaining: Share,
    money: Share,
    goods: Share,
}

impl StealthCeilingTracker {
    pub fn offer<C: TrioChannel>(&self, p: &mut TrioSeat<C>) -> Result<SharedOffer, Error> {
        if self.next_batch >= self.end || self.seat != p.seat {
            return Err(Error::Share);
        }
        let lots = value(&p.minimum(&whole_lots(&self.remaining), &self.cap)?);
        let tick = value(&self.tick);
        Ok(SharedOffer {
            seat: self.seat,
            escrow: self.escrow,
            batch: self.next_batch,
            sell: [self.sell.0, self.sell.1],
            limit_tick: [tick.0, tick.1],
            lots: [lots.0, lots.1],
        })
    }

    /// Consuming the state prevents continuing with a partially advanced transcript.
    pub fn advance<C: TrioChannel>(mut self, p: &mut TrioSeat<C>, c: Clear) -> Result<Self, Error> {
        if self.seat != p.seat || self.next_batch != c.batch || c.batch >= self.end {
            return Err(Error::Tape);
        }
        c.check(&self.ladder)?;
        let price: Bits = std::array::from_fn(|i| p.public((c.clear.price >> i) & 1));
        let (_, below, equal) = p.subtract(&price, &self.limit_price)?;
        let one = p.public(1);
        // Eligible sells require price >= limit, buys require price <= limit.
        let eligible = p.products(&[(self.sell, one.minus(below)), (one.minus(self.sell), below.plus(equal))])?;
        let offer = p.minimum(&whole_lots(&self.remaining), &self.cap)?;
        let before = value(&self.remaining);
        // Ration is public on both sides. Multiply each offer bit by
        // each side selector once, then route locally by public ration bits.
        let mut pairs = Vec::with_capacity(62);
        for &bit in &offer[..31] {
            pairs.push((bit, eligible[0]));
            pairs.push((bit, eligible[1]));
        }
        let selected = p.products(&pairs)?;
        let mut parts = [[Share::default(); WIDTH]; 9];
        for (j, part) in parts.iter_mut().enumerate() {
            for i in 0..31 {
                part[i + j] = selected[2 * i]
                    .times((c.k_passive_sell >> j) & 1)
                    .plus(selected[2 * i + 1].times((c.k_passive_buy >> j) & 1));
            }
        }
        self.remaining = p.subtract_parts(&self.remaining, parts)?;
        let grains = before.minus(value(&self.remaining));
        self.money = self.money.plus(grains.times(c.clear.price));
        self.goods = self.goods.plus(grains.times(c.clear.size));
        self.next_batch += 1;
        Ok(self)
    }

    pub fn finish(self) -> Result<HorizonShare, Error> {
        if self.next_batch != self.end {
            return Err(Error::Tape);
        }
        Ok(HorizonShare {
            seat: self.seat,
            remaining: value(&self.remaining),
            money: self.money,
            goods: self.goods,
        })
    }
}

/// Prover-side only. Check all replicated components and the independent replay
/// before the opening can be used to mint the two notes.
pub fn settle_shared(
    shares: [HorizonShare; 3],
    pins: &HorizonPins,
    m: &CompactMarket,
    l: &PriceLadder,
    t: &StealthCeilingTerms,
    tape: &[Clear],
) -> Result<[Hash; 2], Error> {
    let open = |get: fn(&HorizonShare) -> Share| {
        let mut sum = 0;
        for i in 0..3 {
            let a = get(&shares[i]);
            if shares[i].seat != i || a.1 != get(&shares[(i + 1) % 3]).0 {
                return Err(Error::Share);
            }
            sum = add_mod(sum, a.0, Q1);
        }
        Ok(sum)
    };
    let replay = run_stealth_ceiling(m, l, t, tape)?;
    let mut money = open(|s| s.money)?;
    let mut goods = open(|s| s.goods)?;
    let spent = if t.order.witness.side == FlowSide::Sell {
        &mut goods
    } else {
        &mut money
    };
    *spent = t.order.cap.escrow_amount.checked_sub(*spent).ok_or(Error::Share)?;
    if replay
        != (Horizon {
            remaining_grains: open(|s| s.remaining)?,
            money,
            goods,
        })
    {
        return Err(Error::Share);
    }
    let notes = replay.notes(m, t);
    verify_horizon(pins, m, l, t, tape, &notes)?;
    Ok(notes)
}

pub fn session_fee_note(
    market: &CompactMarket,
    w: &OrderWitness,
    cap: &KeeperMintCap,
) -> Result<DrgPool5Note, Error> {
    Ok(DrgPool5Note {
        asset_id: market.money,
        amount: super::flow_keeper::clearing_fee(w.lots, false).ok_or(Error::Range)?,
        owner_root: cap.escrow_owner,
        app_tag: hash32(b"DRGLAUNCH/FEE/v1", &[&market.digest(), &cap.salt_in]),
        salt: cap.salt_in,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::mpsc::{self, Receiver, Sender};

    const MARKET: CompactMarket = CompactMarket {
        venue: [9; 32],
        money: [1; 32],
        goods: [2; 32],
    };

    fn ladder() -> PriceLadder {
        PriceLadder {
            prices: std::array::from_fn(|i| 78_061 + i as u64),
            size: 1,
        }
    }

    fn order(side: FlowSide, lots: u64) -> OrderWitness {
        OrderWitness {
            side,
            limit_tick: 64,
            flags: 0,
            lots,
            blinding: [33; 32],
        }
    }

    fn terms(side: FlowSide) -> StealthCeilingTerms {
        let witness = order(side, 10_000);
        let unit = ladder().collateral(&witness);
        let cap = KeeperMintCap {
            collateral_per_lot: unit,
            escrow_amount: witness.lots * unit,
            fee_cm: [5; 32],
            money_owner: [6; 32],
            goods_owner: [7; 32],
            salt_out: [8; 24],
            escrow_owner: [9; 32],
            salt_in: [10; 24],
        };
        StealthCeilingTerms {
            order: OrderTerms { witness, cap },
            max_lots_per_batch: 2500,
            start_batch: 40,
            horizon_batches: 8,
            passive_cow_only: true,
        }
    }

    fn tape() -> Vec<Clear> {
        [
            (78_125, 0),
            (77_000, 256),
            (78_125, 256),
            (80_000, 128),
            (80_000, 0),
            (80_000, 256),
            (80_000, 256),
            (80_000, 256),
        ]
        .into_iter()
        .enumerate()
        .map(|(i, (price, k))| Clear {
            batch: 40 + i as u64,
            clear: FlowClear {
                tick: 64,
                price,
                size: 1,
                k_buy: 256,
                k_sell: 256,
            },
            k_passive_buy: k,
            k_passive_sell: k,
            crowd_ok: k != 0,
        })
        .collect()
    }

    struct Link {
        out: Sender<Vec<u64>>,
        incoming: Receiver<Vec<u64>>,
        rounds: usize,
    }
    impl TrioChannel for Link {
        fn exchange(&mut self, msg: u64) -> Result<u64, Error> {
            Ok(self.exchange_layer(vec![msg])?[0])
        }
        fn exchange_layer(&mut self, words: Vec<u64>) -> Result<Vec<u64>, Error> {
            self.rounds += 1;
            self.out.send(words).map_err(|_| Error::Share)?;
            self.incoming.recv().map_err(|_| Error::Share)
        }
    }

    fn run_trio(t: &StealthCeilingTerms, rows: &[Clear]) -> [HorizonShare; 3] {
        let views = share_ceiling(&MARKET, &ladder(), t).unwrap();
        let (tx, rx): (Vec<_>, Vec<_>) = (0..3).map(|_| mpsc::channel()).unzip();
        let escrow = t.escrow_cm(&MARKET, &ladder());
        // Fixture pair seeds only. In deployment each link supplies its own.
        let edge = [[11; 32], [12; 32], [13; 32]];
        std::thread::scope(|scope| {
            let handles: Vec<_> = views
                .into_iter()
                .zip(rx)
                .enumerate()
                .map(|(i, (mut view, incoming))| {
                    let prev = (i + 2) % 3;
                    let ch = Link {
                        out: tx[prev].clone(),
                        incoming,
                        rounds: 0,
                    };
                    scope.spawn(move || {
                        let mut seat = TrioSeat::new(i, &escrow, edge[prev], edge[i], ch).unwrap();
                        for &row in rows {
                            let _slice = view.offer(&mut seat).unwrap();
                            view = view.advance(&mut seat, row).unwrap();
                        }
                        assert_eq!(seat.channel.rounds, rows.len() * (8 + 34));
                        view.finish().unwrap()
                    })
                })
                .collect();
            drop(tx);
            let mut it = handles.into_iter();
            std::array::from_fn(|_| it.next().unwrap().join().unwrap())
        })
    }

    #[test]
    fn unwind_200k_eight_batches_without_intermediate_openings() {
        let l = ladder();
        let mut t = terms(FlowSide::Sell);
        let rows = tape();
        let escrow_cm = t.escrow_cm(&MARKET, &l);
        let pins = HorizonPins {
            escrow_cm,
            tape_cm: tape_commitment(&escrow_cm, &l, &rows),
            settlement_batch: 48,
        };
        // 10,000 lots at $20, in millionths of a dollar. A quiet slot and a
        // below-floor slot are skipped. 7,500 lots receive price improvement.
        assert_eq!(t.order.witness.lots * GRAINS * l.prices[64], 200_000_000_000);
        let mut lower = l.clone();
        lower.prices.iter_mut().for_each(|p| *p -= 1);
        assert_ne!(t.escrow_cm(&MARKET, &l), t.escrow_cm(&MARKET, &lower));
        let h = run_stealth_ceiling(&MARKET, &l, &t, &rows).unwrap();
        assert_eq!((h.remaining_grains, h.money, h.goods), (0, 203_600_000_000, 0));
        let notes = settle_shared(run_trio(&t, &rows), &pins, &MARKET, &l, &t, &rows).unwrap();
        assert_eq!(notes, h.notes(&MARKET, &t));
        let mut bad = rows.clone();
        bad[3].clear.price -= 1;
        let forged = run_stealth_ceiling(&MARKET, &l, &t, &bad).unwrap().notes(&MARKET, &t);
        assert_eq!(verify_horizon(&pins, &MARKET, &l, &t, &bad, &forged), Err(Error::Tape));
        bad.swap(0, 1);
        assert!(run_stealth_ceiling(&MARKET, &l, &t, &bad).is_err());
        let skim = Horizon {
            money: h.money - 1,
            ..h
        }
        .notes(&MARKET, &t);
        assert_eq!(verify_horizon(&pins, &MARKET, &l, &t, &rows, &skim), Err(Error::Output));
        t.order.cap.money_owner[0] ^= 1;
        assert_eq!(
            verify_horizon(&pins, &MARKET, &l, &t, &rows, &notes),
            Err(Error::Escrow)
        );
        t.horizon_batches = 7;
        assert!(run_stealth_ceiling(&MARKET, &l, &t, &rows[..7]).is_err());
        assert!(Clear::from_locked(40, rows[0].clear, 0, 1, 1, 2).is_err());
    }

    #[test]
    fn fixed_book_rejects_self_pinned_unbacked_fill() {
        let l = ladder();
        let t = terms(FlowSide::Sell);
        let book: Vec<_> = tape()
            .iter()
            .map(|c| BookRow {
                batch: c.batch,
                clear: c.clear,
                active_buy_grains: 0,
                active_sell_grains: 0,
                passive_buy_lots: 2500,
                passive_sell_lots: 2500,
                qualifying_orders: 2,
                min_crowd_orders: 2,
            })
            .collect();
        let single = BookRow {
            min_crowd_orders: 1,
            qualifying_orders: 1,
            active_buy_grains: u128::from(GRAINS),
            passive_sell_lots: 1,
            ..book[0]
        };
        assert_eq!(single.public_clear(), Err(Error::Terms));
        let mut rows: Vec<_> = book.iter().map(|b| b.public_clear().unwrap()).collect();
        let escrow_cm = t.escrow_cm(&MARKET, &l);
        let mut pins = HorizonPins {
            escrow_cm,
            tape_cm: tape_commitment(&escrow_cm, &l, &rows),
            settlement_batch: 48,
        };
        let refund = Horizon {
            money: 0,
            goods: t.order.cap.escrow_amount,
            remaining_grains: 10_000 * GRAINS,
        };
        verify_book_horizon(&pins, &MARKET, &l, &t, &book, &refund.notes(&MARKET, &t)).unwrap();
        rows[0].k_passive_sell = 1;
        pins.tape_cm = tape_commitment(&escrow_cm, &l, &rows);
        let forged = run_stealth_ceiling(&MARKET, &l, &t, &rows).unwrap().notes(&MARKET, &t);
        assert_eq!(
            verify_book_horizon(&pins, &MARKET, &l, &t, &book, &forged),
            Err(Error::Tape)
        );
    }

    #[test]
    fn buy_refunds_price_improvement_and_all_fractional_dust() {
        let l = ladder();
        let mut t = terms(FlowSide::Buy);
        t.max_lots_per_batch = 1;
        let mut rows = tape();
        rows[1].k_passive_buy = 127;
        rows[2].k_passive_buy = 0;
        let h = run_stealth_ceiling(&MARKET, &l, &t, &rows).unwrap();
        assert_eq!(h.goods, 127);
        assert_eq!(h.money + 127 * 77_000, t.order.cap.escrow_amount);
        assert_eq!(h.remaining_grains + 127, 10_000 * GRAINS);
        let escrow_cm = t.escrow_cm(&MARKET, &l);
        let pins = HorizonPins {
            escrow_cm,
            tape_cm: tape_commitment(&escrow_cm, &l, &rows),
            settlement_batch: 48,
        };
        assert_eq!(
            settle_shared(run_trio(&t, &rows), &pins, &MARKET, &l, &t, &rows).unwrap(),
            h.notes(&MARKET, &t)
        );
        rows[0].k_passive_buy = 1;
        assert!(run_stealth_ceiling(&MARKET, &l, &t, &rows).is_err());
    }

    #[test]
    fn every_horizon_accepts_quiet_rows_and_returns_all_principal() {
        for h in [8, 16, 64, 256] {
            let l = ladder();
            let mut t = terms(FlowSide::Sell);
            t.horizon_batches = h;
            let rows: Vec<_> = (0..h)
                .map(|i| Clear {
                    batch: t.start_batch + i,
                    ..tape()[0]
                })
                .collect();
            let cm = t.escrow_cm(&MARKET, &l);
            let pins = HorizonPins {
                escrow_cm: cm,
                settlement_batch: t.start_batch + h,
                tape_cm: tape_commitment(&cm, &l, &rows),
            };
            let refund = Horizon {
                money: 0,
                goods: t.order.cap.escrow_amount,
                remaining_grains: t.order.witness.lots * GRAINS,
            };
            verify_horizon(&pins, &MARKET, &l, &t, &rows, &refund.notes(&MARKET, &t)).unwrap();
            assert_eq!(
                run_stealth_ceiling(&MARKET, &l, &t, &rows).unwrap().remaining_grains,
                refund.remaining_grains
            );
        }
    }
}
