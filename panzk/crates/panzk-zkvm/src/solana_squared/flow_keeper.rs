// SPDX-License-Identifier: AGPL-3.0-or-later
//! What settles the orders of a flow curve in the block that clears them (Lean `PanZk.Pool.FlowKeeperSettle`).
//!
//! A batch of [`super::flow_curve`] opens to the sum of its orders. So a clearing says at which tick everybody trades and which part of the
//! orders at that tick is served ([`FlowClear`]), and somebody has to pay each owner. An owner that signs once and closes its laptop gives a
//! *keeper* the opening of its escrow note, a [`KeeperFillCap`]. The keeper makes of the escrow two notes, one of money and one of goods, whether
//! the order was filled or not ([`KeeperFillCap::mint`]), and proves it (`super::flow_settle`).
//!
//! **What a keeper can do and what it reads.** There is no spend key in a capability, and who is paid is in the escrow note's tag, so a keeper
//! can pay nobody else and no other amount (Lean `keeper_zero_theft_authority`). It does read the order: its side, size and limit, and which notes
//! it is paid by. An owner gives the capability to whom it lets read that, and it is never part of a public action.
//!
//! **Nothing is rounded.** A lot is [`GRAINS`] grains; a grain costs a whole number of units of money and holds a whole number of units of
//! goods. What a batch comes to is then linear in its orders, and is read off the sums it opens to ([`FlowClear::bought`], [`FlowClear::sold`]).
//!
//! It needs hashes alone, so the browser wallet includes this file.

use dreggference_wire::pool5::DrgPool5Note;
use dsig_field::keccak::TurboShake256;
use zeroize::Zeroize;

use super::flow_curve::{AggregateExcessDemand, FLOW_MAX_AGGREGATE_LOTS, FLOW_TICKS, FlowError, FlowOrderSpec, FlowSide, flow_escrow_app_tag};

type Hash = [u8; 32];

/// Grains of a lot (Lean `grains`).
pub const GRAINS: u64 = 256;
/// Lamports set aside per buy lot in a clearing with a reserve (Lean `FlowReserve.clearingFee`).
pub const CLEARING_FEE: u64 = 5_000;

/// A reserve-bearing venue charges submitted buy lots only when their escrow spend lands.
/// L1 follows the original two-change-output rule and keeps no reserve.
pub fn clearing_fee(lots: u64, on_l1: bool) -> Option<u64> {
    lots.checked_mul(if on_l1 { 0 } else { CLEARING_FEE })
}

/// Lean `termsTagBytes`.
pub const TERMS_TAG: &[u8; 11] = b"DRGFKEEP/v1";
const CAP_MAGIC: &[u8; 8] = b"FLOWCAP1";

/// Who an order's notes are of: their owners, which are a diversified address's, and the salt of both.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FlowPayee {
    pub money_owner: Hash,
    pub goods_owner: Hash,
    pub salt: [u8; 24],
}

/// The digest of an order and of who is paid (Lean `Order.terms`): what [`flow_escrow_app_tag`] is of, beside the venue and the collateral.
pub fn flow_terms(spec: &FlowOrderSpec, to: &FlowPayee) -> Hash {
    let mask = if spec.side == FlowSide::Sell { u64::MAX } else { 0 };
    let mut out = [0; 32];
    let mut hash = TurboShake256::new(0x1f);
    hash.absorb(TERMS_TAG).absorb(&to.money_owner).absorb(&to.goods_owner).absorb(&to.salt);
    hash.absorb_u64(mask).absorb_u64(spec.limit_tick.into()).absorb_u64(spec.lot_qty);
    hash.squeeze(&mut out);
    out
}

/// The prices of a venue: what a grain costs at each tick, and what it holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FlowLadder {
    /// Units of money that a grain costs at tick 0, and what each tick adds.
    pub base: u64,
    pub step: u64,
    /// Units of goods in a grain.
    pub size: u64,
}

impl FlowLadder {
    pub fn price(&self, tick: u8) -> Option<u64> {
        self.step.checked_mul(tick.into())?.checked_add(self.base).filter(|p| *p != 0 && self.size != 0)
    }

    /// The ladder of a pool with this much of each: about half way up is its price, and a tick is a sixty-fourth of it.
    pub fn around(money: u64, goods: u64) -> Self {
        let mut size = 1u64 << 12;
        let mid = |size: u64| u128::from(size) * u128::from(money) / u128::from(goods.max(1));
        while mid(size) < 64 && size < 1 << 40 {
            size *= 2;
        }
        let step = u64::try_from(mid(size) / 64).unwrap_or(u64::MAX >> 8).clamp(1, u64::MAX >> 8);
        FlowLadder { base: step, step, size }
    }

    /// What an escrow holds for each lot: all that a lot costs its owner at the limit or better.
    pub fn collateral(&self, side: FlowSide, limit: u8) -> Option<u64> {
        if side == FlowSide::Sell { self.size } else { self.price(limit)? }.checked_mul(GRAINS)
    }
}

/// What a batch cleared at (Lean `Clear`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FlowClear {
    pub tick: u8,
    pub price: u64,
    pub size: u64,
    /// The grains of each lot that the buyers and the sellers whose limit is the tick get, at most [`GRAINS`].
    pub k_buy: u64,
    pub k_sell: u64,
}

/// What a batch asks for and offers at a tick, and of these what its other ticks do: the orders that are filled whole.
struct At {
    demand: u64,
    past_demand: u64,
    supply: u64,
    past_supply: u64,
}

fn at(agg: &AggregateExcessDemand, tick: u8) -> At {
    let t = usize::from(tick);
    At {
        demand: agg.buy_demand_by_tick[t],
        past_demand: agg.buy_demand_by_tick.get(t + 1).copied().unwrap_or(0),
        supply: agg.sell_supply_by_tick[t],
        past_supply: t.checked_sub(1).map_or(0, |u| agg.sell_supply_by_tick[u]),
    }
}

/// The first tick above which no more is asked for than is offered at it (Lean `clearing_tick_exists`). No tick trades more, and none but the orders
/// of the tick itself has to be rationed (`clears_most`).
pub fn clearing_tick(agg: &AggregateExcessDemand) -> u8 {
    (0..FLOW_TICKS as u8).find(|t| at(agg, *t).past_demand <= at(agg, *t).supply).expect("nobody asks for anything above the last tick")
}

impl FlowClear {
    /// Clear at `tick`, with these rations.
    pub fn new(ladder: &FlowLadder, tick: u8, k_buy: u64, k_sell: u64) -> Option<Self> {
        let c = FlowClear { tick, price: ladder.price(tick)?, size: ladder.size, k_buy, k_sell };
        c.well_formed().then_some(c)
    }

    pub fn well_formed(&self) -> bool {
        usize::from(self.tick) < FLOW_TICKS && self.price != 0 && self.size != 0 && self.k_buy <= GRAINS && self.k_sell <= GRAINS
    }

    /// The clearings to try, in order. The shorter side is filled whole, and of the longer one the orders at the tick get what is left. That is
    /// a whole number of grains for all of them, or it is not: then the first takes the grains too few and the second those too many, and
    /// the difference, less than a grain for each lot at the tick, is the venue's to take or to give.
    pub fn candidates(ladder: &FlowLadder, agg: &AggregateExcessDemand) -> Vec<Self> {
        let tick = clearing_tick(agg);
        let a = at(agg, tick);
        let (long, past, short) = if a.demand >= a.supply { (a.demand, a.past_demand, a.supply) } else { (a.supply, a.past_supply, a.demand) };
        if short == 0 {
            // [`Self::nothing`] is what these come to.
            return vec![];
        }
        let (some, all) = (u128::from(GRAINS) * u128::from(short.saturating_sub(past)), u128::from(long - past));
        let few = some.checked_div(all).map_or(GRAINS, |k| k as u64);
        let more = if all != 0 && some % all != 0 { few + 1 } else { few };
        let mut k = vec![few, more];
        k.dedup();
        k.into_iter().filter_map(|k| if a.demand >= a.supply { Self::new(ladder, tick, k, GRAINS) } else { Self::new(ladder, tick, GRAINS, k) }).collect()
    }

    /// The clearing of sums in which nobody meets anybody, for which there is no candidate: at the clearing tick, with no grain for any order. Every order is whole on the other side of the tick or at it, so it
    /// gets nothing and has all of its escrow back.
    fn nothing(ladder: &FlowLadder, agg: &AggregateExcessDemand) -> Option<Self> {
        let c = Self::new(ladder, clearing_tick(agg), 0, 0)?;
        (c.bought(agg) == 0 && c.sold(agg) == 0).then_some(c)
    }

    /// The clearings of orders that wait for their owners: the [`Self::candidates`], and where there is none that of sums in which nobody meets anybody.
    pub fn clearings(ladder: &FlowLadder, agg: &AggregateExcessDemand) -> Vec<Self> {
        let c = Self::candidates(ladder, agg);
        if c.is_empty() { Self::nothing(ladder, agg).into_iter().collect() } else { c }
    }

    /// Grains that the batch's buyers get (Lean `boughtOf`).
    pub fn bought(&self, agg: &AggregateExcessDemand) -> u128 {
        let a = at(agg, self.tick);
        u128::from(GRAINS) * u128::from(a.past_demand) + u128::from(self.k_buy) * u128::from(a.demand - a.past_demand)
    }

    /// Grains that its sellers give (Lean `soldOf`).
    pub fn sold(&self, agg: &AggregateExcessDemand) -> u128 {
        let a = at(agg, self.tick);
        u128::from(GRAINS) * u128::from(a.past_supply) + u128::from(self.k_sell) * u128::from(a.supply - a.past_supply)
    }

    /// The grains of a lot that an order gets (Lean `Order.share`).
    pub fn share(&self, side: FlowSide, limit: u8) -> u64 {
        let (inside, k) = match side {
            FlowSide::Buy => (self.tick < limit, self.k_buy),
            FlowSide::Sell => (limit < self.tick, self.k_sell),
        };
        if inside { GRAINS } else if limit == self.tick { k } else { 0 }
    }

    /// The tick, the price, the size and the two rations: 33 bytes.
    pub fn to_bytes(&self) -> [u8; 33] {
        let mut b = [self.tick; 33];
        b[1..].copy_from_slice([self.price, self.size, self.k_buy, self.k_sell].map(u64::to_le_bytes).as_flattened());
        b
    }

    pub fn from_bytes(b: &[u8; 33]) -> Option<Self> {
        let w = |i: usize| u64::from_le_bytes(b[1 + 8 * i..9 + 8 * i].try_into().expect("8 bytes"));
        let c = FlowClear { tick: b[0], price: w(0), size: w(1), k_buy: w(2), k_sell: w(3) };
        c.well_formed().then_some(c)
    }
}

/// What a keeper is given to settle an order: the opening of its escrow note (Lean `Order`). It spends nothing.
#[derive(Clone, PartialEq, Eq)]
pub struct KeeperFillCap {
    pub venue_id: Hash,
    pub spec: FlowOrderSpec,
    /// What the escrow holds for each lot at least.
    pub collateral_per_lot: u64,
    /// The escrow note's amount, owner and salt. What it is of follows from the side.
    pub amount: u64,
    pub owner: Hash,
    pub salt: [u8; 24],
    pub to: FlowPayee,
}

/// It has an order in the clear: a log is told that there is one, and not which.
impl core::fmt::Debug for KeeperFillCap {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("KeeperFillCap(..)")
    }
}

impl Drop for KeeperFillCap {
    fn drop(&mut self) {
        self.spec.lot_qty.zeroize();
        self.spec.limit_tick.zeroize();
        self.amount.zeroize();
        self.salt.zeroize();
        self.to.salt.zeroize();
    }
}

/// The two notes an order is paid by.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeeperMint {
    pub money: DrgPool5Note,
    pub goods: DrgPool5Note,
}

impl KeeperFillCap {
    pub const WIRE_BYTES: usize = 8 + 32 + 1 + 1 + 3 * 8 + 32 + 24 + 32 + 32 + 24;

    fn asset<'a>(&self, money: &'a Hash, goods: &'a Hash) -> &'a Hash {
        if self.spec.side == FlowSide::Sell { goods } else { money }
    }

    /// The escrow note's tag (Lean `Order.flowTag`).
    pub fn app_tag(&self) -> Hash {
        flow_escrow_app_tag(&self.venue_id, &flow_terms(&self.spec, &self.to), self.collateral_per_lot)
    }

    /// The escrow note (Lean `Order.note`), where `money` pays for `goods`.
    pub fn escrow(&self, money: &Hash, goods: &Hash) -> DrgPool5Note {
        DrgPool5Note { asset_id: *self.asset(money, goods), amount: self.amount, owner_root: self.owner, app_tag: self.app_tag(), salt: self.salt }
    }

    /// Third output of the order spend. Admission proves this commitment beside the escrow.
    /// When the batch spends it, the amount goes to ledger fees and this output never enters the tree.
    pub fn fee_note(&self, escrow: &DrgPool5Note) -> Option<DrgPool5Note> {
        let lots = if self.spec.side == FlowSide::Buy { self.spec.lot_qty } else { 0 };
        Some(DrgPool5Note { amount: clearing_fee(lots, false)?, app_tag: escrow.commitment(), ..*escrow })
    }

    /// The third spend output. L1 still inserts a zero change note and follows no reserve.
    pub fn third_output(&self, escrow: &DrgPool5Note, on_l1: bool) -> Option<DrgPool5Note> {
        if on_l1 {
            let mut salt = escrow.salt;
            salt[0] ^= 1;
            Some(DrgPool5Note::standard(escrow.asset_id, 0, escrow.owner_root, salt))
        } else {
            self.fee_note(escrow)
        }
    }

    /// Whether the escrow pays for the order at every tick that can clear it (Lean `Order.funded`).
    pub fn funded(&self, ladder: &FlowLadder) -> Result<(), FlowError> {
        let FlowOrderSpec { side, lot_qty, limit_tick } = self.spec;
        if usize::from(limit_tick) >= FLOW_TICKS {
            return Err(FlowError::InvalidTick(limit_tick));
        }
        if lot_qty == 0 || lot_qty > FLOW_MAX_AGGREGATE_LOTS {
            return Err(FlowError::ZeroQuantity);
        }
        let least = ladder.collateral(side, limit_tick).ok_or(FlowError::InvalidParameters)?;
        let need = lot_qty.checked_mul(self.collateral_per_lot.max(least)).ok_or(FlowError::AggregateVolumeOverflow)?;
        if self.collateral_per_lot < least || self.amount < need {
            return Err(FlowError::InsufficientEscrowCollateral { have: self.amount, need });
        }
        Ok(())
    }

    /// The grains the order gets, what they take of its escrow, and what they pay it.
    pub fn fill(&self, c: &FlowClear) -> Option<(u64, u64, u64)> {
        let grains = self.spec.lot_qty.checked_mul(c.share(self.spec.side, self.spec.limit_tick))?;
        let (gives, gets) = if self.spec.side == FlowSide::Sell { (c.size, c.price) } else { (c.price, c.size) };
        let spent = grains.checked_mul(gives).filter(|n| *n <= self.amount)?;
        Some((grains, spent, grains.checked_mul(gets)?))
    }

    /// **The rule** (Lean `Order.mint`): the money note and the goods note of the order in a batch that cleared at `c`. An owner that kept its own capability finds its notes by
    /// the same rule, from the clearing, which is public.
    pub fn mint(&self, c: &FlowClear, money: &Hash, goods: &Hash) -> Option<KeeperMint> {
        let (_, spent, got) = self.fill(c)?;
        let left = self.amount - spent;
        let (m, g) = if self.spec.side == FlowSide::Sell { (got, left) } else { (left, got) };
        Some(KeeperMint {
            money: DrgPool5Note::standard(*money, m, self.to.money_owner, self.to.salt),
            goods: DrgPool5Note::standard(*goods, g, self.to.goods_owner, self.to.salt),
        })
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = Vec::with_capacity(Self::WIRE_BYTES);
        self.append_to(&mut b);
        b
    }

    fn append_to(&self, b: &mut Vec<u8>) {
        b.extend(CAP_MAGIC);
        b.extend(self.venue_id);
        b.extend([self.spec.side as u8, self.spec.limit_tick]);
        [self.spec.lot_qty, self.collateral_per_lot, self.amount].iter().for_each(|n| b.extend(n.to_le_bytes()));
        b.extend(self.owner);
        b.extend(self.salt);
        b.extend(self.to.money_owner);
        b.extend(self.to.goods_owner);
        b.extend(self.to.salt);
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, FlowError> {
        struct Reader<'a>(&'a [u8]);
        impl Reader<'_> {
            fn take<const N: usize>(&mut self) -> Result<[u8; N], FlowError> {
                let (a, rest) = self.0.split_first_chunk::<N>().ok_or(FlowError::MalformedWireBytes)?;
                self.0 = rest;
                Ok(*a)
            }
            fn n(&mut self) -> Result<u64, FlowError> {
                self.take().map(u64::from_le_bytes)
            }
        }
        let mut r = Reader(b.strip_prefix(CAP_MAGIC).filter(|_| b.len() == Self::WIRE_BYTES).ok_or(FlowError::MalformedWireBytes)?);
        let venue_id = r.take()?;
        let [side, limit_tick] = r.take()?;
        let side = FlowSide::from_u8(side).ok_or(FlowError::MalformedWireBytes)?;
        if usize::from(limit_tick) >= FLOW_TICKS {
            return Err(FlowError::InvalidTick(limit_tick));
        }
        let (lot_qty, collateral_per_lot, amount) = (r.n()?, r.n()?, r.n()?);
        let spec = FlowOrderSpec { side, lot_qty, limit_tick };
        let (owner, salt) = (r.take()?, r.take()?);
        let to = FlowPayee { money_owner: r.take()?, goods_owner: r.take()?, salt: r.take()? };
        Ok(KeeperFillCap { venue_id, spec, collateral_per_lot, amount, owner, salt, to })
    }
}

/// An approved private job for the local prover. This frame contains opening material and must stay on the device.
pub const FLOW_SPEND_JOB: &[u8; 8] = b"SSQFLOW1";
/// Flow spend + `FlowOrderAdmission` proof job (includes market assets and price ladder).
pub const FLOW_ADMIT_SPEND_JOB: &[u8; 8] = b"SSQFLOW2";
/// Keeperless owner `FlowSelfSettle` proof job for one cleared escrow note.
pub const FLOW_SELF_SETTLE_JOB: &[u8; 8] = b"SSQSELF1";

impl KeeperFillCap {
    /// Both spend frames end with the capability and two length-prefixed byte strings.
    fn spend_frame(&self, header: &[&[u8]], epoch_key: &[u8], inner: &[u8]) -> Option<zeroize::Zeroizing<Vec<u8>>> {
        let key_len = u32::try_from(epoch_key.len()).ok()?;
        let inner_len = u32::try_from(inner.len()).ok()?;
        let fixed = header.iter().map(|p| p.len()).sum::<usize>() + Self::WIRE_BYTES + 2 * 4;
        let len = fixed.checked_add(epoch_key.len())?.checked_add(inner.len())?;
        let mut out = zeroize::Zeroizing::new(Vec::new());
        out.try_reserve_exact(len).ok()?;
        for part in header {
            out.extend_from_slice(part);
        }
        self.append_to(&mut out);
        out.extend(key_len.to_le_bytes());
        out.extend_from_slice(epoch_key);
        out.extend(inner_len.to_le_bytes());
        out.extend_from_slice(inner);
        Some(out)
    }

    pub fn spend_job(&self, until: u64, enc_seed: &[u8; 32], epoch_key: &[u8], inner: &[u8]) -> Option<zeroize::Zeroizing<Vec<u8>>> {
        self.spend_frame(&[FLOW_SPEND_JOB, &until.to_le_bytes(), enc_seed], epoch_key, inner)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn admit_spend_job(
        &self,
        money: Hash,
        goods: Hash,
        ladder: FlowLadder,
        most: u64,
        until: u64,
        enc_seed: &[u8; 32],
        epoch_key: &[u8],
        inner: &[u8],
    ) -> Option<zeroize::Zeroizing<Vec<u8>>> {
        let params = [ladder.base, ladder.step, ladder.size, most, until].map(u64::to_le_bytes);
        self.spend_frame(&[FLOW_ADMIT_SPEND_JOB, &money, &goods, params.as_flattened(), enc_seed], epoch_key, inner)
    }

    pub fn self_settle_job(
        &self,
        profile_idx: u8,
        seed: &[u8; 32],
        scope: &Hash,
        money: &Hash,
        goods: &Hash,
        clear: &FlowClear,
    ) -> zeroize::Zeroizing<Vec<u8>> {
        let mut out = zeroize::Zeroizing::new(Vec::with_capacity(8 + 1 + 32 * 4 + 33 + Self::WIRE_BYTES));
        out.extend(FLOW_SELF_SETTLE_JOB);
        out.push(profile_idx);
        out.extend(seed);
        out.extend(scope);
        out.extend(money);
        out.extend(goods);
        out.extend(clear.to_bytes());
        self.append_to(&mut out);
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const MONEY: Hash = [1; 32];
    const GOODS: Hash = [2; 32];
    const LADDER: FlowLadder = FlowLadder { base: 3, step: 2, size: 5 };

    fn cap(side: FlowSide, lot_qty: u64, limit_tick: u8, n: u8, over: u64) -> KeeperFillCap {
        let collateral_per_lot = LADDER.collateral(side, limit_tick).unwrap();
        KeeperFillCap {
            venue_id: [9; 32],
            spec: FlowOrderSpec { side, lot_qty, limit_tick },
            collateral_per_lot,
            amount: lot_qty * collateral_per_lot + over,
            owner: [n; 32],
            salt: [n; 24],
            to: FlowPayee { money_owner: [n ^ 0x40; 32], goods_owner: [n ^ 0x41; 32], salt: [n ^ 0x42; 24] },
        }
    }

    fn sums(caps: &[KeeperFillCap]) -> AggregateExcessDemand {
        let of = |side, meets: fn(u8, usize) -> bool| {
            std::array::from_fn(|t| caps.iter().filter(|c| c.spec.side == side && meets(c.spec.limit_tick, t)).map(|c| c.spec.lot_qty).sum())
        };
        AggregateExcessDemand {
            venue_id: [9; 32],
            log_seq: 0,
            buy_demand_by_tick: of(FlowSide::Buy, |l, t| t <= l.into()),
            sell_supply_by_tick: of(FlowSide::Sell, |l, t| usize::from(l) <= t),
        }
    }

    /// Batches drawn at random: every order has two notes, the notes and what the venue takes and gives are the escrows to the unit, both read off the sums alone, and
    /// what is left to the venue is less than a grain for each lot at the tick.
    #[test]
    fn a_batch_is_paid_to_the_unit() {
        let mut x = 7u64;
        let mut draw = |n: u64| {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (x >> 33) % n
        };
        let (mut part, mut none) = (0, 0);
        for _ in 0..400 {
            let ticks = 1 + draw(127);
            let caps: Vec<_> = (0..1 + draw(12))
                .map(|i| cap(if draw(2) == 0 { FlowSide::Buy } else { FlowSide::Sell }, 1 + draw(1000), draw(ticks + 1) as u8, i as u8, draw(3)))
                .collect();
            let agg = sums(&caps);
            let traded = |t: usize| agg.clearable_volume_at(t);
            assert_eq!(traded(clearing_tick(&agg).into()), (0..FLOW_TICKS).map(traded).max().unwrap());
            for c in FlowClear::candidates(&LADDER, &agg) {
                let (mut got, mut gave) = ([0u128; 2], [0u128; 2]);
                for k in &caps {
                    k.funded(&LADDER).unwrap();
                    let m = k.mint(&c, &MONEY, &GOODS).unwrap();
                    got[0] += u128::from(m.money.amount);
                    got[1] += u128::from(m.goods.amount);
                    gave[usize::from(k.spec.side == FlowSide::Sell)] += u128::from(k.amount);
                    match c.share(k.spec.side, k.spec.limit_tick) {
                        0 => {
                            none += 1;
                            assert_eq!(m.money.amount + m.goods.amount, k.amount);
                        }
                        GRAINS => {}
                        _ => part += 1,
                    }
                }
                let (bought, sold) = (c.bought(&agg), c.sold(&agg));
                assert_eq!(got[0] + bought * u128::from(c.price), gave[0] + sold * u128::from(c.price));
                assert_eq!(got[1] + sold * u128::from(c.size), gave[1] + bought * u128::from(c.size));
                let lots = caps.iter().filter(|k| k.spec.limit_tick == c.tick).map(|k| u128::from(k.spec.lot_qty)).sum::<u128>();
                assert!(bought.abs_diff(sold) < lots.max(1), "{c:?}");
            }
        }
        assert!(part > 50 && none > 50, "{part} {none}");
    }

    #[test]
    fn keeper_terms_match_known_answers_for_both_sides() {
        // TurboSHAKE256 of the contiguous encoding with domain 0x1f.
        let to = FlowPayee { money_owner: [1; 32], goods_owner: [2; 32], salt: [3; 24] };
        let terms = |side| flow_terms(&FlowOrderSpec { side, limit_tick: 64, lot_qty: 0x0102_0304 }, &to);
        assert_eq!(terms(FlowSide::Buy), [
            44, 223, 182, 179, 192, 200, 251, 117, 211, 136, 160, 131, 215, 148, 111, 202,
            182, 131, 62, 190, 239, 90, 233, 211, 9, 119, 243, 66, 57, 136, 51, 38,
        ]);
        assert_eq!(terms(FlowSide::Sell), [
            93, 90, 208, 96, 95, 143, 253, 247, 203, 57, 191, 90, 225, 67, 34, 43,
            187, 160, 160, 251, 25, 175, 99, 194, 209, 200, 49, 205, 113, 126, 126, 238,
        ]);
    }

    #[test]
    fn keeper_jobs_match_the_wire() {
        let c = cap(FlowSide::Sell, 7, 64, 3, 1);
        let seed = [5; 32];
        let key = vec![6; 102_732];
        let cap_bytes = c.to_bytes();
        let check = |job: &[u8], parts: &[&[u8]]| assert_eq!(job, parts.concat());
        for n in [0, 1, 2_048, 65_536] {
            let inner = vec![7; n];
            let mut tail = cap_bytes.clone();
            for part in [&key, &inner] {
                tail.extend((part.len() as u32).to_le_bytes());
                tail.extend_from_slice(part);
            }
            let job = c.spend_job(123, &seed, &key, &inner).unwrap();
            check(&job, &[b"SSQFLOW1", &123u64.to_le_bytes(), &seed, &tail]);
            let job = c.admit_spend_job(MONEY, GOODS, LADDER, 99, 123, &seed, &key, &inner).unwrap();
            let fields = [3, 2, 5, 99, 123].map(u64::to_le_bytes);
            check(&job, &[b"SSQFLOW2", &MONEY, &GOODS, fields.as_flattened(), &seed, &tail]);
        }
        let clear = FlowClear::new(&LADDER, 60, 128, GRAINS).unwrap();
        let job = c.self_settle_job(2, &seed, &[9; 32], &MONEY, &GOODS, &clear);
        check(&job, &[b"SSQSELF1", &[2], &seed, &[9; 32], &MONEY, &GOODS, &clear.to_bytes(), &cap_bytes]);
    }

    #[test]
    fn a_capability_is_read_back_and_names_one_escrow() {
        let c = cap(FlowSide::Buy, 250, 64, 3, 1);
        let b = c.to_bytes();
        assert_eq!(b.len(), KeeperFillCap::WIRE_BYTES);
        assert_eq!(KeeperFillCap::from_bytes(&b).unwrap(), c);
        assert!(KeeperFillCap::from_bytes(&b[1..]).is_err());
        // Whatever of it is another, the escrow note is another: who is paid as well.
        let note = c.escrow(&MONEY, &GOODS).commitment();
        for i in CAP_MAGIC.len()..b.len() {
            let mut other = b.clone();
            other[i] ^= 1;
            if let Ok(o) = KeeperFillCap::from_bytes(&other) {
                assert_ne!(o.escrow(&MONEY, &GOODS).commitment(), note, "byte {i}");
            }
        }
        assert!(KeeperFillCap { amount: c.amount - 2, ..c.clone() }.funded(&LADDER).is_err());
        assert!(KeeperFillCap { collateral_per_lot: c.collateral_per_lot - 1, ..c.clone() }.funded(&LADDER).is_err());
    }
}
