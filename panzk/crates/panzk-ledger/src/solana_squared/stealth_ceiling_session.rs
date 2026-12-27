// SPDX-License-Identifier: AGPL-3.0-or-later
//! Passive, whole-lot CoW orders and a funded MVH1 trading pocket.
//!
//! Each RSS machine holds two adjacent components. Reshares require private,
//! authenticated point-to-point links and independent fresh pair seeds.
//! At settlement the venue pins the *ordered residual human flow* for this
//! escrow, after priority allocation, separately from the prover's opening.
//! Neither the committee nor this module authenticates that input tape.
//! Wrap replay in the settlement proof and spend the escrow exactly once.
//! Session admission likewise requires a funded, unique current commitment.
#![forbid(unsafe_code)]

use super::compact_dark_order::{CompactMarket, Hash, OrderTerms, OrderWitness, pack_order_q1};
use super::compact_dark_order::{KeeperMintCap, ORDER_WITNESS_BYTES};
use super::flow_curve::{FlowSide, Q1, add_mod, mul_mod, sub_mod};
use super::flow_keeper::{FlowClear, GRAINS};
use super::lattice_tibe::{
    Ciphertext, IdentityKey, KeyBounds, MasterPubKey, Mpk, RingCtx, TibeBatchId, TibeSealJob, decrypt,
};
use super::shielded_note::{hash32, owner_of};
use dreggference_wire::pool5::DrgPool5Note;
use dsig_field::keccak::{FieldStream, PI_SRC, RC12, RHO, TurboShake256};
use dsig_field::rng::XofRng;
use dsig_slab::micro_voleith::{MicroVoleithProfile, MicroVoleithProof, MicroVoleithProver};
use dsig_slab::turboshake_block;
use dsig_slab::word_ops::{MaskCode, ShiftOp, WordLin, WordSystem};
use zeroize::{Zeroize, Zeroizing};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    Terms,
    Range,
    Tape,
    Escrow,
    Output,
    Share,
    Entropy,
    Balance,
    Stale,
    Proof,
    Seal,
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

// MVH1 admission. Public I/O is exactly four four-word digests. All linear
// constants are fixed tags, Keccak constants, masks or the public price table.
type W = WordLin;

fn words(h: &Hash) -> [u64; 4] {
    std::array::from_fn(|i| u64::from_le_bytes(h[8 * i..8 * i + 8].try_into().unwrap()))
}

fn digest(w: [u64; 4]) -> Hash {
    std::array::from_fn(|i| w[i / 8].to_le_bytes()[i % 8])
}

fn broadcast(i: usize, bit: u8) -> W {
    W::shifted(
        i,
        ShiftOp::Rsm {
            rot: (bit + 1) & 63,
            ash: 63,
            mask: MaskCode {
                k: 6,
                start: 0,
                lenm1: 63,
            },
        },
    )
}

struct Circuit {
    sys: WordSystem,
    witness: Zeroizing<Vec<u64>>,
    ports: Vec<usize>,
}

impl Circuit {
    fn alloc(&mut self, value: u64) -> usize {
        let i = self.witness.len();
        self.witness.push(value);
        self.sys.word_count += 1;
        i
    }

    fn gate(&mut self, a: W, b: W, bias: W) -> usize {
        let val = (a.eval(&self.witness) & b.eval(&self.witness)) ^ bias.eval(&self.witness);
        let out = self.alloc(val);
        self.sys.push_lin(&a, &b, &bias.xor_with(&W::word(out)));
        out
    }

    fn select(&mut self, mask: W, yes: W, no: W) -> W {
        W::word(self.gate(mask, yes.xor_with(&no), no))
    }

    fn zero(&mut self, x: W) {
        self.sys.push_lin(&W::zero(), &W::zero(), &x);
    }

    // The carry-out vector c satisfies c = a xor ((a xor b) & (a xor (c << 1))).
    // Constrain the top carry separately, including for nonce and final debit.
    fn bind_add(&mut self, a: W, b: W, sum: W) {
        let x = a.eval(&self.witness);
        let y = b.eval(&self.witness);
        let c = self.alloc((x & y) | ((x | y) & !x.wrapping_add(y)));
        let incoming = W::shifted(c, ShiftOp::Sll(1));
        let ab = a.xor_with(&b);
        self.sys.push_lin(&ab, &a.xor_with(&incoming), &a.xor_with(&W::word(c)));
        self.zero(ab.xor_with(&incoming).xor_with(&sum));
        self.zero(W::shifted(c, ShiftOp::Srl(63)));
    }

    // One-block TurboSHAKE256, domain 0x1f. Each chi output is a word.
    // Fold theta, rho, pi and iota into the three linear forms of each row.
    fn hash(&mut self, tag: &[u8; 8], msg: &[usize]) -> [usize; 4] {
        assert!(msg.len() <= 15);
        let mut state = [None; 25];
        let mut constants = [0u64; 25];
        constants[0] = u64::from_le_bytes(*tag);
        for (i, &idx) in msg.iter().enumerate() {
            state[i + 1] = Some(idx);
        }
        constants[msg.len() + 1] = 0x1f;
        constants[16] ^= 1 << 63;
        for rc in RC12 {
            let b: [W; 25] = std::array::from_fn(|i| {
                let src = PI_SRC[i];
                let x = src % 5;
                let mut w = W::zero();
                let mut lane = |j: usize, r: u32| {
                    w.constant ^= constants[j].rotate_left(r);
                    if let Some(idx) = state[j] {
                        w.terms.push((idx, ShiftOp::Rotr64(((64 - r) & 63) as u8)));
                    }
                };
                lane(src, RHO[src]);
                for y in 0..5 {
                    lane((x + 4) % 5 + 5 * y, RHO[src]);
                    lane((x + 1) % 5 + 5 * y, RHO[src] + 1);
                }
                w
            });
            state = std::array::from_fn(|i| {
                let row = i - i % 5;
                let a = b[row + (i + 1) % 5].xor_with(&W::from_const(u64::MAX));
                let bias = b[i].xor_with(&W::from_const(if i == 0 { rc } else { 0 }));
                Some(self.gate(a, b[row + (i + 2) % 5].clone(), bias))
            });
            constants.fill(0);
        }
        std::array::from_fn(|i| state[i].unwrap())
    }

    // A step is encoded without loss by two 64-bit activity masks and the
    // common lot count. Compare 128 constant tick indices to the packed tick
    // in parallel. Equality belongs to both buy and sell curves.
    fn flags(&mut self, packed: usize, half: usize) -> usize {
        let ones = W::from_const(u64::MAX);
        let sell = broadcast(packed, 7);
        let mut prefix = sell.xor_with(&ones);
        for i in 0..7 {
            let indices = (0..64).fold(0u64, |acc, j| acc | ((((half * 64 + j) >> i & 1) as u64) << j));
            let limit = broadcast(packed, i);
            let equal = limit.xor_with(&W::from_const(!indices));
            prefix = self.select(equal, prefix, limit);
        }
        self.gate(sell, ones, prefix)
    }

    fn bind_roots(&mut self) {
        let pk = self.hash(b"DRGKEY01", &[0, 1, 2, 3]);
        for start in [8, 11] {
            let salt = if start == 8 { 4 } else { 19 };
            let cm = self.hash(
                b"DRGSESS1",
                &[
                    pk[0],
                    pk[1],
                    pk[2],
                    pk[3],
                    start,
                    start + 1,
                    start + 2,
                    salt,
                    salt + 1,
                    salt + 2,
                    salt + 3,
                ],
            );
            self.ports.extend(cm);
        }
    }

    fn cancellation(input: &[u64; 23]) -> Self {
        let mut c = Self {
            sys: WordSystem::new(23),
            witness: Zeroizing::new(input.to_vec()),
            ports: Vec::new(),
        };
        for i in [8, 9] {
            c.zero(W::shifted(i, ShiftOp::Srl(62)));
            c.zero(W::word(i).xor_with(&W::word(i + 3)));
        }
        c.bind_add(W::word(10), W::from_const(1), W::word(13));
        c.bind_roots();
        c
    }

    fn build(l: &PriceLadder, input: &[u64; 23], escrow: &Hash) -> Self {
        let mut c = Self {
            sys: WordSystem::new(23),
            witness: Zeroizing::new(input.to_vec()),
            ports: Vec::new(),
        };
        // secret[4], salt[4], money, tokens, nonce, next money/tokens/nonce, packed, blind[4], next salt[4].
        let packed = 14;
        let side = broadcast(packed, 7);
        let lots = W::shifted(packed, ShiftOp::Srl(8));
        let less = c.alloc(lots.eval(&c.witness).wrapping_sub(1));
        c.zero(W::shifted(less, ShiftOp::Srl(30)));
        c.bind_add(W::word(less), W::from_const(1), lots);
        for i in [8, 9, 11, 12] {
            c.zero(W::shifted(i, ShiftOp::Srl(62)));
        }
        c.bind_add(W::word(10), W::from_const(1), W::word(13));

        // Pinned prices, private index. Neither the system nor the public
        // input list depends on which price or balance the trader used.
        let mut prices = l.prices.map(|p| W::from_const(p * GRAINS + CLEARING_FEE)).to_vec();
        for bit in 0..7 {
            prices = prices
                .chunks_exact(2)
                .map(|pair| c.select(broadcast(packed, bit), pair[1].clone(), pair[0].clone()))
                .collect();
        }
        let cost = c.gate(
            side.clone(),
            prices[0].xor_with(&W::from_const(l.size * GRAINS)),
            prices[0].clone(),
        );
        // 31 x 32 integer multiplication. All partial sums fit below 2^62.
        let mut total = W::zero();
        for i in 0..31 {
            let part = W::word(c.gate(broadcast(packed, 8 + i), W::shifted(cost, ShiftOp::Sll(i)), W::zero()));
            let sum = W::word(c.alloc(total.eval(&c.witness).wrapping_add(part.eval(&c.witness))));
            c.bind_add(total, part, sum.clone());
            total = sum;
        }
        let sell_cost = W::word(c.gate(side, total.clone(), W::zero()));
        c.bind_add(W::word(11), total.xor_with(&sell_cost), W::word(8));
        c.bind_add(W::word(12), sell_cost, W::word(9));

        let lo = c.flags(packed, 0);
        let hi = c.flags(packed, 1);
        c.bind_roots();
        let cm = words(escrow).map(|x| c.alloc(x));
        let order = c.hash(
            b"DRGORD01",
            &[packed, lo, hi, 15, 16, 17, 18, cm[0], cm[1], cm[2], cm[3]],
        );
        c.ports.extend(order);
        c.ports.extend(cm);
        c
    }

    fn public(&self, tap: &SessionTap) -> Vec<(usize, u64)> {
        self.ports
            .iter()
            .copied()
            .zip(
                [tap.session_cm, tap.next_session_cm, tap.order_cm, tap.escrow_cm]
                    .iter()
                    .flat_map(words),
            )
            .collect()
    }
}

/// State is local to the wallet. Fund its initial commitment once and pin the
/// session to this market in the outer ledger. Balances use atoms, not lots.
pub struct VoleSessionPocket {
    secret: Hash,
    salt: Hash,
    money: u64,
    tokens: u64,
    nonce: u64,
}

impl Drop for VoleSessionPocket {
    fn drop(&mut self) {
        self.secret.zeroize();
        self.salt.zeroize();
        self.money.zeroize();
        self.tokens.zeroize();
        self.nonce.zeroize();
    }
}

pub const CLEARING_FEE: u64 = super::flow_keeper::CLEARING_FEE;

pub struct SessionContext {
    /// Inclusive expiry. batch is the stable seal identity, not the eventual execution slot.
    pub signed_until_batch: u64,
    pub market: CompactMarket,
    pub ladder: PriceLadder,
    pub batch: TibeBatchId,
    pub mpk_digest: Hash,
}

impl SessionContext {
    fn check(&self) -> Result<(), Error> {
        self.market.check().map_err(|_| Error::Terms)?;
        self.ladder.check()?;
        if self.signed_until_batch < self.batch.seq
            || self.ladder.prices[127].max(self.ladder.size) * GRAINS > u32::MAX as u64 - CLEARING_FEE
        {
            return Err(Error::Range);
        }
        Ok(())
    }
}

pub struct SessionTap {
    pub session_cm: Hash,
    pub next_session_cm: Hash,
    pub order_cm: Hash,
    pub escrow_cm: Hash,
    pub proof: Vec<u8>,
    pub ciphertext: Vec<u8>,
}

pub fn step_vector(order: &OrderWitness) -> Result<[u64; 128], Error> {
    order.check().map_err(|_| Error::Terms)?;
    Ok(std::array::from_fn(|i| match order.side {
        FlowSide::Sell if i >= order.limit_tick as usize => order.lots,
        FlowSide::Buy if i <= order.limit_tick as usize => order.lots,
        _ => 0,
    }))
}

fn order_commitment(o: &OrderWitness, escrow: &Hash) -> Result<Hash, Error> {
    let curve = step_vector(o)?;
    let packed = pack_order_q1(o.side, o.limit_tick, o.lots).map_err(|_| Error::Terms)?;
    let mut data = [0; 11];
    data[0] = packed;
    for (i, &qty) in curve.iter().enumerate() {
        data[1 + i / 64] |= u64::from(qty != 0) << (i % 64);
    }
    data[3..7].copy_from_slice(&words(&o.blinding));
    data[7..].copy_from_slice(&words(escrow));
    Ok(digest(turboshake_block::hash(b"DRGORD01", &data)))
}

impl VoleSessionPocket {
    /// The caller supplies independently sampled wallet secret and salt.
    pub fn new(secret: Hash, money: u64, tokens: u64, nonce: u64, salt: Hash) -> Result<Self, Error> {
        if money >= 1 << 62 || tokens >= 1 << 62 || secret == [0; 32] || salt == [0; 32] {
            return Err(Error::Range);
        }
        Ok(Self {
            secret,
            salt,
            money,
            tokens,
            nonce,
        })
    }

    pub fn commitment(&self) -> Hash {
        let pk = turboshake_block::hash(b"DRGKEY01", &words(&self.secret));
        let mut data = Zeroizing::new([0; 11]);
        data[..4].copy_from_slice(&pk);
        data[4..7].copy_from_slice(&[self.money, self.tokens, self.nonce]);
        data[7..].copy_from_slice(&words(&self.salt));
        digest(turboshake_block::hash(b"DRGSESS1", &*data))
    }

    /// Wallet-only balance view. Never include these numbers in the statement.
    pub fn balances(&self) -> (u64, u64) {
        (self.money, self.tokens)
    }

    /// The wallet, not the venue, fixes the two DRGPOOL5 output owners.
    /// Derive the owner from this pocket key and the empty guardian policy.
    pub fn funding(&self, ctx: &SessionContext, o: &OrderWitness) -> Result<OrderTerms, Error> {
        ctx.check()?;
        o.check().map_err(|_| Error::Terms)?;
        let unit = ctx.ladder.collateral(o);
        let owner = owner_of(&self.secret, &[0; 32]);
        let salt = |tag: &[u8]| -> [u8; 24] {
            let d = hash32(tag, &[&self.salt, &o.blinding, &self.nonce.to_le_bytes()]);
            d[..24].try_into().unwrap()
        };
        let mut cap = KeeperMintCap {
            money_owner: owner,
            goods_owner: owner,
            escrow_owner: owner,
            salt_in: salt(b"DRGTIN01"),
            salt_out: salt(b"DRGTOUT1"),
            escrow_amount: unit.checked_mul(o.lots).ok_or(Error::Range)?,
            collateral_per_lot: unit,
            fee_cm: [0; 32],
        };
        cap.fee_cm = session_fee(ctx, o, &cap)?;
        Ok(OrderTerms {
            witness: o.clone(),
            cap,
        })
    }

    fn debit(&self, l: &PriceLadder, o: &OrderWitness) -> Result<Self, Error> {
        let fee = if o.side == FlowSide::Buy { CLEARING_FEE } else { 0 };
        let spend = o.lots.checked_mul(l.collateral(o) + fee).ok_or(Error::Range)?;
        let mut money = self.money;
        let mut tokens = self.tokens;
        let bal = if o.side == FlowSide::Sell {
            &mut tokens
        } else {
            &mut money
        };
        *bal = bal.checked_sub(spend).ok_or(Error::Balance)?;
        self.advance(money, tokens)
    }

    fn advance(&self, money: u64, tokens: u64) -> Result<Self, Error> {
        let mut h = TurboShake256::new(0x1f);
        h.absorb(b"DRGSALT1")
            .absorb(&self.secret)
            .absorb(&self.salt)
            .absorb_u64(self.nonce);
        Self::new(
            self.secret,
            money,
            tokens,
            self.nonce.checked_add(1).ok_or(Error::Range)?,
            h.digest32(),
        )
    }

    fn state_input(&self, next: &Self) -> Zeroizing<[u64; 23]> {
        let mut a = Zeroizing::new([0; 23]);
        a[..4].copy_from_slice(&words(&self.secret));
        a[4..8].copy_from_slice(&words(&self.salt));
        a[8..14].copy_from_slice(&[self.money, self.tokens, self.nonce, next.money, next.tokens, next.nonce]);
        a[19..].copy_from_slice(&words(&next.salt));
        a
    }

    fn inputs(&self, next: &Self, o: &OrderWitness) -> Result<Zeroizing<[u64; 23]>, Error> {
        let mut a = self.state_input(next);
        a[14] = pack_order_q1(o.side, o.limit_tick, o.lots).map_err(|_| Error::Terms)?;
        a[15..19].copy_from_slice(&words(&o.blinding));
        Ok(a)
    }

    /// Advance a never-included order's root after expiry. The two balances
    /// are unchanged. A competing admission makes this cancellation stale.
    pub fn cancel_expired(
        &self,
        profile: MicroVoleithProfile,
        ctx: &SessionContext,
        height: u64,
    ) -> Result<(Self, SessionCancel), Error> {
        ctx.check()?;
        if height <= ctx.signed_until_batch {
            return Err(Error::Stale);
        }
        let next = self.advance(self.money, self.tokens)?;
        let mut cancel = SessionCancel {
            session_cm: self.commitment(),
            next_session_cm: next.commitment(),
            proof: Vec::new(),
        };
        let c = Circuit::cancellation(&self.state_input(&next));
        let proof = MicroVoleithProver::prove_word_system(
            profile,
            &c.sys,
            &cancel.io(&c),
            &c.witness,
            &SessionCancel::statement(ctx),
        )
        .map_err(|_| Error::Proof)?;
        cancel.proof = proof.to_bytes();
        Ok((next, cancel))
    }

    /// Keep the old pocket until admission succeeds. Each order must carry
    /// a fresh, high-entropy blinding independent of the wallet secret.
    pub fn prove(
        &self,
        profile: MicroVoleithProfile,
        ctx: &SessionContext,
        mpk: &MasterPubKey,
        order: &OrderWitness,
    ) -> Result<(Self, SessionTap), Error> {
        ctx.check()?;
        order.check().map_err(|_| Error::Terms)?;
        if order.blinding == [0; 32] || mpk.digest() != ctx.mpk_digest {
            return Err(Error::Terms);
        }
        let next = self.debit(&ctx.ladder, order)?;
        let funded = self.funding(ctx, order)?;
        let escrow_cm = funded.escrow_note(&ctx.market).commitment();
        let mut tap = SessionTap {
            session_cm: self.commitment(),
            next_session_cm: next.commitment(),
            order_cm: order_commitment(order, &escrow_cm)?,
            escrow_cm,
            proof: Vec::new(),
            ciphertext: Vec::new(),
        };
        let mut seed = Zeroizing::new([0; 32]);
        XofRng::from_os().map_err(|_| Error::Entropy)?.fill(&mut *seed);
        tap.ciphertext = tap.seal(ctx, mpk, &funded, *seed)?;
        let input = self.inputs(&next, order)?;
        let c = Circuit::build(&ctx.ladder, &input, &tap.escrow_cm);
        let proof = MicroVoleithProver::prove_word_system(
            profile,
            &c.sys,
            &c.public(&tap),
            &c.witness,
            &tap.statement(ctx),
        )
        .map_err(|_| Error::Proof)?;
        tap.proof = proof.to_bytes();
        Ok((next, tap))
    }
}

pub struct SessionCancel {
    pub session_cm: Hash,
    pub next_session_cm: Hash,
    pub proof: Vec<u8>,
}

impl SessionCancel {
    fn io(&self, c: &Circuit) -> Vec<(usize, u64)> {
        c.ports
            .iter()
            .copied()
            .zip(words(&self.session_cm).into_iter().chain(words(&self.next_session_cm)))
            .collect()
    }

    fn statement(ctx: &SessionContext) -> Hash {
        let mut h = TurboShake256::new(0x1f);
        h.absorb(b"DRGCAN01")
            .absorb(&ctx.market.digest())
            .absorb(&ctx.batch.to_identity_bytes())
            .absorb_u64(ctx.signed_until_batch)
            .absorb(&ctx.mpk_digest);
        ctx.ladder.absorb(&mut h);
        h.digest32()
    }

    pub fn apply(
        &self,
        profile: MicroVoleithProfile,
        ctx: &SessionContext,
        current: &mut Hash,
        height: u64,
    ) -> Result<(), Error> {
        ctx.check()?;
        if height <= ctx.signed_until_batch
            || self.session_cm != *current
            || self.session_cm == self.next_session_cm
        {
            return Err(Error::Stale);
        }
        let c = Circuit::cancellation(&[0; 23]);
        let proof = MicroVoleithProof::from_bytes(&self.proof).ok_or(Error::Proof)?;
        MicroVoleithProver::verify_word_system(profile, &c.sys, &self.io(&c), &Self::statement(ctx), &proof)
            .map_err(|_| Error::Proof)?;
        *current = self.next_session_cm;
        Ok(())
    }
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

fn session_fee(ctx: &SessionContext, w: &OrderWitness, cap: &KeeperMintCap) -> Result<Hash, Error> {
    if w.side == FlowSide::Sell {
        return Ok([0; 32]);
    }
    Ok(session_fee_note(&ctx.market, w, cap)?.commitment())
}

impl SessionTap {
    /// Only the funded opening committed by this proof may enter the book.
    pub fn check_funding(&self, ctx: &SessionContext, terms: &OrderTerms) -> Result<(), Error> {
        ctx.check()?;
        let o = &terms.witness;
        o.check().map_err(|_| Error::Terms)?;
        let cap = &terms.cap;
        let unit = ctx.ladder.collateral(o);
        if cap.collateral_per_lot != unit
            || cap.escrow_amount != unit.checked_mul(o.lots).ok_or(Error::Range)?
            || session_fee(ctx, o, cap)? != cap.fee_cm
            || terms.escrow_note(&ctx.market).commitment() != self.escrow_cm
            || order_commitment(o, &self.escrow_cm)? != self.order_cm
        {
            return Err(Error::Escrow);
        }
        Ok(())
    }

    fn aad(&self, ctx: &SessionContext) -> Hash {
        let mut h = TurboShake256::new(0x1f);
        h.absorb(b"DRGTAP01")
            .absorb(&ctx.market.digest())
            .absorb(&ctx.batch.to_identity_bytes())
            .absorb_u64(ctx.signed_until_batch)
            .absorb(&ctx.mpk_digest)
            .absorb(&self.session_cm)
            .absorb(&self.next_session_cm)
            .absorb(&self.order_cm)
            .absorb(&self.escrow_cm);
        ctx.ladder.absorb(&mut h);
        h.digest32()
    }

    fn statement(&self, ctx: &SessionContext) -> Hash {
        let mut h = TurboShake256::new(0x1f);
        h.absorb(b"DRGMVH01").absorb(&self.aad(ctx)).absorb(&self.ciphertext);
        h.digest32()
    }

    fn seal(
        &self,
        ctx: &SessionContext,
        mpk: &MasterPubKey,
        funded: &OrderTerms,
        seed: Hash,
    ) -> Result<Vec<u8>, Error> {
        let mut job = TibeSealJob {
            mpk_bytes: mpk.to_bytes(),
            expected_mpk_digest: ctx.mpk_digest,
            id_bytes: ctx.batch.to_identity_bytes().to_vec(),
            aad: self.aad(ctx).to_vec(),
            seed,
            plaintext: [funded.witness.to_bytes().as_slice(), funded.cap.to_bytes().as_slice()].concat(),
        };
        let ct = job.execute();
        job.seed.zeroize();
        job.plaintext.zeroize();
        ct.map_err(|_| Error::Seal)
    }

    /// Pre-lock proof check. The verifier regenerates the rows using no
    /// witness, and pins the profile, old root, market, batch, table and ciphertext.
    pub fn verify(&self, profile: MicroVoleithProfile, ctx: &SessionContext, current: &Hash) -> Result<(), Error> {
        self.verify_at(profile, ctx, current, ctx.batch.seq)
    }

    pub fn verify_at(
        &self,
        profile: MicroVoleithProfile,
        ctx: &SessionContext,
        current: &Hash,
        actual_batch: u64,
    ) -> Result<(), Error> {
        if !(ctx.batch.seq..=ctx.signed_until_batch).contains(&actual_batch) {
            return Err(Error::Stale);
        }
        if self.session_cm != *current || self.session_cm == self.next_session_cm {
            return Err(Error::Stale);
        }
        ctx.check()?;
        let c = Circuit::build(&ctx.ladder, &[0; 23], &self.escrow_cm);
        let proof = MicroVoleithProof::from_bytes(&self.proof).ok_or(Error::Proof)?;
        MicroVoleithProver::verify_word_system(profile, &c.sys, &c.public(self), &self.statement(ctx), &proof)
            .map_err(|_| Error::Proof)
    }

    /// Post-lock acceptance. Reject an unrelated seal before consuming the
    /// current commitment. Persist this update atomically with order insertion.
    pub fn admit(
        &self,
        profile: MicroVoleithProfile,
        ctx: &SessionContext,
        current: &mut Hash,
        actual_batch: u64,
        current_ladder: &PriceLadder,
        ring: &RingCtx,
        mpk: &Mpk,
        bounds: &KeyBounds,
        key: &IdentityKey,
    ) -> Result<OrderTerms, Error> {
        // This ladder is read from the live book, independently of the signed
        // context. Retrying in another slot cannot change the absolute limit.
        if current_ladder != &ctx.ladder {
            return Err(Error::Stale);
        }
        self.verify_at(profile, ctx, current, actual_batch)?;
        if mpk.digest != ctx.mpk_digest {
            return Err(Error::Seal);
        }
        let ct = Ciphertext::from_bytes(&ring.params, &self.ciphertext).ok_or(Error::Seal)?;
        let pt = Zeroizing::new(
            decrypt(
                ring,
                mpk,
                bounds,
                &ctx.batch.to_identity_bytes(),
                key,
                &ct,
                &self.aad(ctx),
            )
            .map_err(|_| Error::Seal)?,
        );
        let (raw, cap) = pt.split_at_checked(ORDER_WITNESS_BYTES).ok_or(Error::Seal)?;
        let terms = OrderTerms {
            witness: OrderWitness::from_bytes(raw).map_err(|_| Error::Seal)?,
            cap: KeeperMintCap::from_bytes(cap).map_err(|_| Error::Seal)?,
        };
        self.check_funding(ctx, &terms)?;
        *current = self.next_session_cm;
        Ok(terms)
    }
}

#[cfg(test)]
mod tests {
    use super::super::lattice_tibe::{
        PoolSampler, ShamirCtx, TibeProfile, TibeSetup, public_epoch_seeds, reopen_with_seed, run_epoch_dkg,
    };
    use super::*;
    use std::sync::mpsc::{self, Receiver, Sender};
    use std::time::Instant;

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

    fn pocket() -> VoleSessionPocket {
        VoleSessionPocket::new([7; 32], 5_000_000_000, 100_000, 17, [8; 32]).unwrap()
    }

    #[test]
    fn private_rows_reject_forged_slack_nonce_and_order() {
        let l = ladder();
        let p = pocket();
        let blank = Circuit::build(&l, &[0; 23], &[0; 32]);
        for side in [FlowSide::Buy, FlowSide::Sell] {
            for tick in [0, 1, 63, 64, 126, 127] {
                let o = OrderWitness {
                    side,
                    limit_tick: tick,
                    flags: 0,
                    lots: 17,
                    blinding: [91; 32],
                };
                let next = p.debit(&l, &o).unwrap();
                let input = p.inputs(&next, &o).unwrap();
                let c = Circuit::build(&l, &input, &[77; 32]);
                assert!(c.sys.eval_check(&c.witness));
                assert_eq!(blank.sys.to_bytes(), c.sys.to_bytes());
                let outputs: Vec<_> = c.ports.iter().map(|&i| c.witness[i]).collect();
                assert_eq!(
                    outputs,
                    [
                        p.commitment(),
                        next.commitment(),
                        order_commitment(&o, &[77; 32]).unwrap(),
                        [77; 32]
                    ]
                    .iter()
                    .flat_map(words)
                    .collect::<Vec<_>>()
                );
                for (i, v) in [(8, 1), (9, 0), (13, p.nonce), (14, 0), (14, (1u64 << 38) + 256)] {
                    let mut forged = *input;
                    forged[i] = v;
                    let bad = Circuit::build(&l, &forged, &[77; 32]);
                    assert!(!bad.sys.eval_check(&bad.witness));
                }
            }
        }
        assert!(matches!(p.debit(&l, &order(FlowSide::Buy, 250)), Err(Error::Balance)));
        let mut replay = pocket();
        replay.nonce = u64::MAX;
        assert!(matches!(replay.debit(&l, &order(FlowSide::Sell, 1)), Err(Error::Range)));
    }

    fn setup() -> (SessionContext, MasterPubKey) {
        let params = TibeProfile::PR4096N4.params();
        let setup = TibeSetup::try_new(params, 4, 1).unwrap();
        let ring = RingCtx::new(params);
        let shamir = ShamirCtx::new(params.q, 4);
        let sampler = PoolSampler::new(&params);
        let (a, t) = public_epoch_seeds(&MARKET.venue, 1, &[0x66; 32]);
        let seeds: Vec<_> = (0..4).map(|i| (i, [0x10 + i as u8; 32])).collect();
        let mpk = run_epoch_dkg(&setup, &ring, &shamir, &sampler, a, t, &seeds)
            .unwrap()
            .mpk;
        let batch = TibeBatchId {
            instance: MARKET.venue,
            epoch: 1,
            seq: 40,
            batch_id: [22; 32],
        };
        (
            SessionContext {
                market: MARKET,
                ladder: ladder(),
                batch,
                signed_until_batch: 42,
                mpk_digest: mpk.digest(),
            },
            mpk,
        )
    }

    #[test]
    fn expired_order_advances_without_spending() {
        use MicroVoleithProfile::Fast128;
        let (ctx, _) = setup();
        let p = pocket();
        let mut root = p.commitment();
        assert!(matches!(p.cancel_expired(Fast128, &ctx, 42), Err(Error::Stale)));
        let (next, cancel) = p.cancel_expired(Fast128, &ctx, 43).unwrap();
        assert_eq!((next.money, next.tokens, next.nonce), (p.money, p.tokens, p.nonce + 1));
        assert_eq!(cancel.apply(Fast128, &ctx, &mut root, 42), Err(Error::Stale));
        cancel.apply(Fast128, &ctx, &mut root, 43).unwrap();
        assert_eq!(root, next.commitment());
        assert_eq!(cancel.apply(Fast128, &ctx, &mut root, 44), Err(Error::Stale));
    }

    #[test]
    fn mvh1_both_profiles_private_session_bench() {
        use MicroVoleithProfile::{Fast128, Qrom128};
        let (ctx, mpk) = setup();
        let mut p = pocket();
        for (profile, side, bytes) in [(Fast128, FlowSide::Buy, 192768), (Qrom128, FlowSide::Sell, 392592)] {
            let mut o = order(side, 17);
            o.blinding[0] = profile.id() + 10;
            let current = p.commitment();
            let start = Instant::now();
            let (next, mut tap) = p.prove(profile, &ctx, &mpk, &o).unwrap();
            let tap_us = start.elapsed().as_micros();
            assert_eq!(&tap.proof[..4], b"MVH1");
            let decoded = MicroVoleithProof::from_bytes(&tap.proof).unwrap();
            assert_eq!(decoded.byte_len(), tap.proof.len());
            let start = Instant::now();
            tap.verify_at(profile, &ctx, &current, 41).unwrap();
            let verify_us = start.elapsed().as_micros();
            let seed = [55; 32];
            let funded = p.funding(&ctx, &o).unwrap();
            let start = Instant::now();
            let sealed = tap.seal(&ctx, &mpk, &funded, seed).unwrap();
            let seal_us = start.elapsed().as_micros();
            let ring = RingCtx::new(mpk.profile.params());
            let ct = Ciphertext::from_bytes(&ring.params, &sealed).unwrap();
            let plain = reopen_with_seed(
                &ring,
                &Mpk::new(&ring, mpk.clone()),
                &ctx.batch.to_identity_bytes(),
                &ct,
                &tap.aad(&ctx),
                &seed,
            )
            .unwrap();
            assert_eq!(plain[..ORDER_WITNESS_BYTES], o.to_bytes());
            assert_eq!(plain[ORDER_WITNESS_BYTES..], funded.cap.to_bytes());
            tap.check_funding(&ctx, &funded).unwrap();
            let mut wrong = funded.clone();
            wrong.cap.goods_owner[0] ^= 1;
            assert_eq!(tap.check_funding(&ctx, &wrong), Err(Error::Escrow));
            let input = p.inputs(&next, &o).unwrap();
            let c = Circuit::build(&ctx.ladder, &input, &tap.escrow_cm);
            let io = c.public(&tap);
            let stmt = tap.statement(&ctx);
            let start = Instant::now();
            let proof = MicroVoleithProver::prove_word_system(profile, &c.sys, &io, &c.witness, &stmt).unwrap();
            let prove_us = start.elapsed().as_micros();
            eprintln!(
                "DF2 {profile:?} words={} rows={} bytes={} prove_us={prove_us} seal_us={seal_us} tap_us={tap_us} verify_us={verify_us} threads={:?}",
                c.sys.word_count,
                c.sys.num_rows(),
                tap.proof.len(),
                std::env::var("DSIG_THREADS")
            );
            assert_eq!(proof.to_bytes().len(), bytes);
            assert_eq!(tap.proof.len(), bytes);
            assert_eq!(tap.next_session_cm, next.commitment());
            assert_eq!(tap.verify_at(profile, &ctx, &current, 43), Err(Error::Stale));
            assert_eq!(tap.verify(profile, &ctx, &next.commitment()), Err(Error::Stale));
            tap.escrow_cm[0] ^= 1;
            assert!(tap.verify(profile, &ctx, &current).is_err());
            tap.escrow_cm[0] ^= 1;
            tap.order_cm[1] ^= 1;
            assert!(tap.verify(profile, &ctx, &current).is_err());
            tap.order_cm[1] ^= 1;
            tap.ciphertext[0] ^= 1;
            assert!(tap.verify(profile, &ctx, &current).is_err());
            tap.ciphertext[0] ^= 1;
            let i = tap.proof.len() / 2;
            tap.proof[i] ^= 1;
            assert!(tap.verify(profile, &ctx, &current).is_err());
            let mut forged = *input;
            forged[if side == FlowSide::Sell { 9 } else { 8 }] = 1;
            let bad = Circuit::build(&ctx.ladder, &forged, &tap.escrow_cm);
            let bad_io: Vec<_> = bad.ports.iter().map(|&i| (i, bad.witness[i])).collect();
            assert!(
                MicroVoleithProver::prove_word_system(profile, &bad.sys, &bad_io, &bad.witness, &stmt).is_err()
            );
            p = next;
        }
    }
}
