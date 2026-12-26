//! Single-good, bounded integer auction. Tick and volume follow ties-low
//! maximum volume. Allocation maximizes surplus and ranks marginal orders by
//! frozen slot. The canonical LP price is private and may differ from the tick.
use crate::active::Checked;
use crate::circuit::{Bits, Circuit, Clear, Replicated, Shares, share_word};
use crate::committee::{Channels, Physical, Role};
use crate::proof::{self, Relation};
use crate::seal;
use crate::tape_loader::{PinnedBatch, PinnedFba};
use crate::witness::Fill;
use crate::{Digest, Error, Proof};
use dsig_field::{Ext5, Fp, Transcript, fp::P, keccak::hash_leaf, rng::XofRng};
use std::array;

mod cert;
pub mod funded;

pub use cert::{BOOK_DOMAIN, DarkFbaClearingCert, DarkFbaError, EMPTY_TICK, FILL_DOMAIN, MAX_CERT_ORDERS, compute_book_root, compute_fill_root};

pub const K: usize = 64;
pub const MAX_SLOTS: usize = 65535;
const CELLS: usize = 2 * K;
const WORDS: usize = 6;
const ORDER_TAG: u64 = 0x46424101;
type W = Shares<u64>;
pub type Epoch = [u64; 2];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Order {
    pub buy: bool,
    pub tick: u8,
    pub quantity: u16,
}
impl Order {
    fn pack(self) -> Result<u64, Error> {
        if usize::from(self.tick) >= K || (self.quantity == 0 && (self.buy || self.tick != 0)) {
            return Err(Error::Admission);
        }
        Ok(u64::from(self.quantity) | (u64::from(self.tick) << 16) | (u64::from(self.buy) << 22))
    }

    /// The order in 3 bytes: `[qty_lo, qty_hi, tick | (buy << 6)]`.
    pub fn to_wire_bytes(self) -> Result<[u8; 3], Error> {
        let packed = self.pack()?;
        let le = packed.to_le_bytes();
        Ok([le[0], le[1], le[2]])
    }

    /// The order [`Self::to_wire_bytes`] writes as `bytes`, if there is one.
    pub fn from_wire_bytes(bytes: [u8; 3]) -> Result<Self, Error> {
        let quantity = u16::from_le_bytes([bytes[0], bytes[1]]);
        let flags = bytes[2];
        let tick = flags & 63;
        let side = flags >> 6;
        if side > 1 || (quantity == 0 && flags != 0) {
            return Err(Error::Encoding);
        }
        Ok(Self {
            buy: side == 1,
            tick,
            quantity,
        })
    }
}

/// Per-tick bid and ask quantity histograms of a book.
pub fn histogram(orders: &[Order]) -> ([u32; K], [u32; K]) {
    let mut bids = [0u32; K];
    let mut asks = [0u32; K];
    for o in orders {
        let side = if o.buy { &mut bids } else { &mut asks };
        side[usize::from(o.tick)] += u32::from(o.quantity);
    }
    (bids, asks)
}

/// The uniform-price scan of a bid/ask histogram.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HistogramScan {
    /// Maximum executable volume `max_t min(supply(<= t), demand(>= t))`.
    pub volume: u64,
    /// First tick achieving `volume` (`EMPTY_TICK` if `volume == 0`).
    pub first_best: u8,
    /// First tick whose cumulative supply covers the demand strictly above it: the LP dual
    /// (`EMPTY_TICK` if none).
    pub first_cross: u8,
}

/// Scan a bid/ask histogram once, low tick to high.
pub fn scan_histogram(bids: &[u32; K], asks: &[u32; K]) -> HistogramScan {
    let mut demand: u64 = bids.iter().map(|&q| u64::from(q)).sum();
    let mut supply = 0u64;
    let mut scan = HistogramScan {
        volume: 0,
        first_best: EMPTY_TICK,
        first_cross: EMPTY_TICK,
    };
    for t in 0..K {
        supply += u64::from(asks[t]);
        let vol = supply.min(demand);
        if vol > scan.volume {
            scan.volume = vol;
            scan.first_best = t as u8;
        }
        demand -= u64::from(bids[t]);
        if scan.first_cross == EMPTY_TICK && supply >= demand {
            scan.first_cross = t as u8;
        }
    }
    scan
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Manifest {
    pub order: Digest,
    pub packets: [Digest; 3],
}
#[derive(Clone)]
pub struct Packet {
    cells: [Fp; CELLS],
    witness: [u64; WORDS],
    salt: [u8; 32],
}
/// The owner's secret of an admitted order: the committed words of its row, whose second word
/// pads the cleared note.
pub struct OwnerKey([u64; WORDS]);
impl OwnerKey {
    /// The verified batch supplies the uniform payment tick. Low 16 bits are
    /// fill lots, high bits are the original packed order.
    pub fn open(&self, ciphertext: u64) -> (u64, u16) {
        let plain = self.0[1] ^ ciphertext;
        (plain >> 16, plain as u16)
    }

    /// The opening of the order's admission commitment. Publishing it reveals this order and
    /// its fill to anyone holding the verified batch; no other order is affected.
    pub fn opening(&self) -> OrderOpening {
        OrderOpening(self.0)
    }
}

/// The committed words of one admitted order row, published by its owner to settle its fill.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OrderOpening(pub [u64; 6]);

/// Check an owner's opening of slot `slot` against the admitted manifest row `m` and the slot's
/// note in a verified [`PublicBatch`], and return the order and the lots it was filled. The
/// opening is bound by the order commitment, and the note is bound to the committed row by the
/// batch proof, so a verified batch has exactly one order and fill per slot.
pub fn open_admitted_order(
    epoch: Epoch,
    slot: usize,
    m: &Manifest,
    note: u64,
    opening: &OrderOpening,
) -> Result<(Order, u16), Error> {
    let row = opening.0;
    if m.order != hash_words(&order_words::<Clear>(epoch, slot, &row)) {
        return Err(Error::Admission);
    }
    let packed = row[0];
    let plain = row[1] ^ note;
    if packed >> 23 != 0 || plain >> 16 != packed {
        return Err(Error::Certificate);
    }
    let order = Order {
        buy: (packed >> 22) & 1 == 1,
        tick: ((packed >> 16) & 63) as u8,
        quantity: packed as u16,
    };
    let fill = plain as u16;
    if fill > order.quantity {
        return Err(Error::Certificate);
    }
    Ok((order, fill))
}
fn order_words<C: Circuit>(epoch: Epoch, slot: usize, row: &[C::W]) -> Vec<C::W> {
    let mut msg = vec![
        C::W::public(ORDER_TAG),
        C::W::public(epoch[0]),
        C::W::public(epoch[1]),
        C::W::public(slot as u64),
    ];
    msg.extend_from_slice(row);
    msg
}
fn hash_words(words: &[u64]) -> Digest {
    seal::hash_u64s(words)
}
fn packet_hash(epoch: Epoch, slot: usize, party: usize, p: &Packet) -> Digest {
    let mut data = b"dark-fba/packet/v1".to_vec();
    for n in [epoch[0], epoch[1], slot as u64, party as u64] {
        data.extend(n.to_le_bytes());
    }
    data.extend(p.salt);
    for w in p.witness {
        data.extend(w.to_le_bytes());
    }
    for v in p.cells {
        data.extend(v.to_bytes());
    }
    hash_leaf(&data)
}

/// Trader-side code. Each destination receives only its indexed packet.
/// One-hot histogram differences expand to padded demand/supply step functions.
pub fn submit(
    epoch: Epoch,
    slot: usize,
    order: Order,
    rng: &mut XofRng,
) -> Result<(Manifest, [Packet; 3], OwnerKey), Error> {
    let packed = order.pack()?;
    let row = [
        packed,
        rng.next_u64(),
        rng.next_u64(),
        rng.next_u64(),
        rng.next_u64(),
        rng.next_u64(),
    ];
    let witness = row.map(|v| share_word(v, rng));
    let mut packets = array::from_fn(|i| {
        let mut salt = [0; 32];
        rng.fill(&mut salt);
        Packet {
            cells: [Fp::ZERO; CELLS],
            witness: array::from_fn(|k| witness[k].0[i]),
            salt,
        }
    });
    let index = usize::from(order.buy) * K + usize::from(order.tick);
    for k in 0..CELLS {
        let a = rng.fp();
        let b = rng.fp();
        let value = if k == index {
            Fp::new(order.quantity.into())
        } else {
            Fp::ZERO
        };
        for (p, x) in packets.iter_mut().zip([a, b, value - a - b]) {
            p.cells[k] = x;
        }
    }
    let m = Manifest {
        order: hash_words(&order_words::<Clear>(epoch, slot, &row)),
        packets: array::from_fn(|i| packet_hash(epoch, slot, i, &packets[i])),
    };
    Ok((m, packets, OwnerKey(row)))
}

fn extend_root(previous: Digest, m: &Manifest) -> Digest {
    let mut h = dsig_field::keccak::Sponge::new(12);
    h.absorb(b"dark-fba/admission/row/v1")
        .absorb(&previous)
        .absorb(&m.order);
    for d in &m.packets {
        h.absorb(d);
    }
    let mut out = [0; 50];
    h.finalize_into(dsig_field::keccak::DOMAIN_LEAF, &mut out);
    out
}
/// Root of the externally authenticated ordered admission log. Each order
/// commitment binds its epoch and sequence number inside the private relation.
pub fn admission_root(manifest: &[Manifest]) -> Digest {
    manifest
        .iter()
        .fold(hash_leaf(b"dark-fba/admission/v1"), extend_root)
}
pub struct Custodian {
    root: Digest,
    index: usize,
    cells: [Fp; CELLS],
    rows: Vec<[u64; WORDS]>,
    admitted: Vec<(Digest, Box<[Fp; CELLS]>)>,
    epoch: Option<Epoch>,
}
impl Custodian {
    pub fn new(index: usize) -> Result<Self, Error> {
        if index >= 3 {
            return Err(Error::Shape);
        }
        Ok(Self {
            root: admission_root(&[]),
            index,
            cells: [Fp::ZERO; CELLS],
            rows: Vec::new(),
            admitted: Vec::new(),
            epoch: None,
        })
    }
    /// Local-only reduction over a caller-authenticated, ordered admission manifest.
    pub fn ingest(&mut self, epoch: Epoch, m: &Manifest, p: Packet) -> Result<(), Error> {
        if self.rows.len() >= MAX_SLOTS {
            return Err(Error::Shape);
        }
        if self.epoch.is_some_and(|e| e != epoch) {
            return Err(Error::Share);
        }
        if packet_hash(epoch, self.rows.len(), self.index, &p) != m.packets[self.index] {
            return Err(Error::Share);
        }
        for (sum, x) in self.cells.iter_mut().zip(p.cells) {
            *sum += x;
        }
        self.root = extend_root(self.root, m);
        self.epoch = Some(epoch);
        self.admitted.push((m.order, Box::new(p.cells)));
        self.rows.push(p.witness);
        Ok(())
    }
}
pub(crate) fn field_value(c: &mut impl Physical, parts: [Fp; 3]) -> W {
    let v: [W; 3] = array::from_fn(|i| {
        Shares(array::from_fn(
            |j| if i == j { parts[i].value() } else { 0 },
        ))
    });
    let sum = c.add(v[0], v[1]);
    let mut s = c.add(sum, v[2]);
    for _ in 0..2 {
        let reduced = c.sub(s, W::public(P));
        s = c.select(reduced.shr(63), s, reduced);
    }
    s
}

/// Independent one-hot sketches per slot. A cell vector with two nonzero cells passes one
/// sketch with probability at most `3 / p` (see [`one_hot_sketches_vanish`]).
const SKETCHES: usize = 3;
type FpW = Shares<Fp>;

/// Public challenge rows `r_j ∈ Fp^CELLS`, expanded from jointly drawn coins revealed after
/// the admission root is fixed. Every role derives the same rows.
fn sketch_rows<C: Physical>(c: &mut C, root: &Digest) -> Result<[[Fp; CELLS]; SKETCHES], Error> {
    let coins: Vec<FpW> = (0..4).map(|_| c.coin_fp()).collect();
    let opened = c.reveal_fp_vec(&coins)?;
    let mut data = b"dark-fba/one-hot-sketch/v1".to_vec();
    data.extend(root);
    for v in opened {
        data.extend(v.to_bytes());
    }
    let mut seed = [0; 32];
    seed.copy_from_slice(&hash_leaf(&data)[..32]);
    let mut rng = XofRng::from_seed(seed);
    Ok(array::from_fn(|_| array::from_fn(|_| rng.fp())))
}

/// Shares of `Σ_k w(k) x_k` over a slot's replicated cell vector; absent components are zero.
fn moment(parts: [Option<&[Fp; CELLS]>; 3], w: impl Fn(usize) -> Fp) -> FpW {
    Shares(parts.map(|x| x.map_or(Fp::ZERO, |x| (0..CELLS).map(|k| w(k) * x[k]).sum())))
}

/// Opens `ρ (s_j^2 - z t_j)` for every slot and sketch, with `z = Σ x_k`, `s_j = Σ r_jk x_k`,
/// `t_j = Σ r_jk^2 x_k` and a fresh shared `ρ`, and reports whether all vanish.
///
/// `s_j^2 - z t_j = -Σ_{a<b} x_a x_b (r_ja - r_jb)^2`: identically zero when `x` has at most
/// one nonzero cell, and otherwise a nonzero quadratic in `r_j` (its `r_ja r_jb` coefficient is
/// `2 x_a x_b`), which vanishes at a uniform `r_j` with probability at most `2 / p`. The mask
/// adds `1 / p`. Honest slots open zeros; a failing slot opens a uniform value.
fn one_hot_sketches_vanish<C: Physical>(
    c: &mut C,
    slots: &[(FpW, [(FpW, FpW); SKETCHES])],
) -> Result<bool, Error> {
    let mut lhs = Vec::with_capacity(2 * SKETCHES * slots.len());
    let mut rhs = Vec::with_capacity(lhs.capacity());
    for (z, sketch) in slots {
        for (s, t) in sketch {
            lhs.extend([*s, *z]);
            rhs.extend([*s, *t]);
        }
    }
    let prods = c.mul_fp_vec(&lhs, &rhs);
    let errs: Vec<FpW> = prods.chunks_exact(2).map(|p| seal::sub_fp(p[0], p[1])).collect();
    let masks: Vec<FpW> = errs.iter().map(|_| c.coin_fp()).collect();
    let masked = c.mul_fp_vec(&errs, &masks);
    let opened = c.reveal_fp_vec(&masked)?;
    Ok(opened.into_iter().all(|v| v == Fp::ZERO))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Outcome {
    pub tick: u8,
    pub volume: u64,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicBatch {
    pub input_root: Digest,
    pub epoch: Epoch,
    pub outcome: Outcome,
    /// Authenticated note table in admission order.
    pub notes: Vec<u64>,
}
pub struct Candidate {
    pub public: PublicBatch,
    witness: Vec<W>,
    pub admission_and_gates: u64,
    pub crossing_and_gates: u64,
    pub settlement_and_gates: u64,
}
pub struct BatchProof {
    pub validity: Proof,
    pub deliveries: Vec<(u32, u64)>,
}

fn decoded<T: Bits>(packed: T) -> (T, T, T) {
    (
        packed.mask(65535),
        packed.shr(16).mask(63),
        packed.shr(22).mask(1),
    )
}
fn eligibility<C: Circuit>(c: &mut C, packed: C::W, d: C::W) -> (C::W, C::W, C::W) {
    let (_, tick, buy) = decoded(packed);
    let higher = c.lt(d, tick);
    let lower = c.lt(tick, d);
    let strict = c.select(buy, higher, lower);
    (buy, strict, higher.xor(lower).xor(C::W::public(1)))
}
/// Simulated authenticated private channels. Only the winning tick, volume and
/// one-time-padded note words are reconstructed. Output requires public verification.
pub fn evaluate(
    epoch: Epoch,
    parties: [&Custodian; 3],
    rng: &mut XofRng,
) -> Result<Candidate, Error> {
    evaluate_inner(epoch, parties.map(Some), &mut Replicated::new(rng), Admit::Full)
}

/// [`evaluate`] with every multiplication verified before any opening, so a custodian that
/// deviates in a message makes the evaluation fail with [`Error::Deviation`] before anything is
/// revealed ([`crate::active`]). [`evaluate_role`] always runs this way.
pub fn evaluate_active(
    epoch: Epoch,
    parties: [&Custodian; 3],
    rng: &mut XofRng,
) -> Result<Candidate, Error> {
    let mut engine = Replicated::new(rng);
    evaluate_inner(epoch, parties.map(Some), &mut Checked::new(&mut engine), Admit::Full)
}

pub fn evaluate_role<L: Channels>(
    epoch: Epoch,
    own: &Custodian,
    adjacent: &Custodian,
    role: &mut Role<L>,
) -> Result<Candidate, Error> {
    if own.index != role.index || adjacent.index != (role.index + 1) % 3 {
        return Err(Error::Share);
    }
    let mut views = [None; 3];
    views[own.index] = Some(own);
    views[adjacent.index] = Some(adjacent);
    let mut domain = vec![epoch[0], epoch[1], own.rows.len() as u64];
    domain.extend(proof::to_words(&own.root));
    domain.extend(proof::to_words(&adjacent.root));
    role.agree(&domain)?;
    evaluate_inner(epoch, views, &mut Checked::new(role), Admit::Full)
}

/// Which admission checks run. Only [`Admit::Full`] is reachable outside the tests; the
/// weakened modes exist so the falsifiers can show what each dropped check would let through.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Admit {
    Full,
    #[cfg(test)]
    WithoutSketch,
    #[cfg(test)]
    WithoutFirstMoment,
    #[cfg(test)]
    WithoutTotal,
}

fn evaluate_inner<C: Physical>(
    epoch: Epoch,
    parties: [Option<&Custodian>; 3],
    c: &mut C,
    admit: Admit,
) -> Result<Candidate, Error> {
    #[cfg(not(test))]
    let Admit::Full = admit;
    let first = parties.iter().flatten().next().ok_or(Error::Shape)?;
    let n = first.rows.len();
    if n == 0
        || parties.iter().enumerate().any(|(i, v)| {
            v.is_some_and(|p| {
                p.index != i || p.rows.len() != n || p.epoch != Some(epoch) || p.root != first.root
            })
        })
    {
        return Err(Error::Shape);
    }
    let start = c.count();
    // Private admission is a separate communicating phase. Each slot's cell vector `x` must be
    // `qty e_index` for its sealed word. The challenge rows are drawn after the admission log
    // is closed, so no trader's cells depend on them.
    let rows = sketch_rows(c, &first.root)?;
    let squares = rows.map(|r| r.map(|v| v * v));
    let mut sketches = Vec::with_capacity(n);
    let mut seal_items = Vec::with_capacity(n);
    let mut bad = W::default();
    for slot in 0..n {
        let digest = first.admitted[slot].0;
        if parties
            .iter()
            .flatten()
            .any(|p| p.admitted[slot].0 != digest)
        {
            return Err(Error::Share);
        }
        let row: [W; WORDS] = array::from_fn(|k| {
            Shares(array::from_fn(|i| {
                parties[i].map_or(0, |p| p.rows[slot][k])
            }))
        });
        seal_items.push(([ORDER_TAG, epoch[0], epoch[1], slot as u64], row.to_vec(), digest));
        let (qty, tick, buy) = decoded(row[0]);
        bad = c.or(bad, row[0].shr(23));
        let pad = c.eq(qty, W::default());
        let extra = c.select(pad, row[0], W::default());
        bad = c.or(bad, extra);
        let index = tick.xor(buy.shl(6));
        let cells = |i: usize| parties[i].map(|p| &*p.admitted[slot].1);
        let parts: [Option<&[Fp; CELLS]>; 3] = array::from_fn(cells);
        // The moments bind the support to the sealed word: `Σ x = qty`, `Σ k x_k = qty index`.
        let total = field_value(c, moment(parts, |_| Fp::ONE).0);
        let at = field_value(c, moment(parts, |k| Fp::new(k as u64)).0);
        #[cfg(test)]
        let total = if admit == Admit::WithoutTotal { qty } else { total };
        bad = c.or(bad, total.xor(qty));
        let mut weighted = W::default();
        for b in 0..7 {
            let term = c.select(index.shr(b).mask(1), qty.shl(b), W::default());
            weighted = c.add(weighted, term);
        }
        #[cfg(test)]
        let weighted = if admit == Admit::WithoutFirstMoment { at } else { weighted };
        bad = c.or(bad, at.xor(weighted));
        let sketch = array::from_fn(|j| {
            (moment(parts, |k| rows[j][k]), moment(parts, |k| squares[j][k]))
        });
        sketches.push((moment(parts, |_| Fp::ONE), sketch));
    }
    let seals_ok = seal::check_seals_mpc(c, WORDS, &seal_items)?;
    let valid = c.eq(bad, W::default());
    #[cfg(test)]
    if admit == Admit::WithoutSketch {
        sketches.clear();
    }
    if !seals_ok || c.reveal(valid)? != 1 || !one_hot_sketches_vanish(c, &sketches)? {
        return Err(Error::Admission);
    }
    let admission_gates = c.count() - start;
    let mut demand = [Fp::ZERO; 3];
    for i in 0..3 {
        demand[i] = parties[i].map_or(Fp::ZERO, |p| p.cells[K..].iter().copied().sum());
    }
    let mut supply = [Fp::ZERO; 3];
    let mut volume = W::default();
    let mut price = W::public(K as u64);
    let mut dual = W::public(K as u64);
    let mut found = W::default();
    for k in 0..K {
        for i in 0..3 {
            supply[i] += parties[i].map_or(Fp::ZERO, |p| p.cells[k]);
        }
        let s = field_value(c, supply);
        let d = field_value(c, demand);
        let v = c.min(s, d);
        let better = c.lt(volume, v);
        volume = c.select(better, v, volume);
        price = c.select(better, W::public(k as u64), price);
        for i in 0..3 {
            demand[i] -= parties[i].map_or(Fp::ZERO, |p| p.cells[K + k]);
        }
        let strict_d = field_value(c, demand);
        let crossed = c.lt(s, strict_d).xor(W::public(1));
        let first = c.and(crossed, found.xor(W::public(1)));
        dual = c.select(first, W::public(k as u64), dual);
        found = c.or(found, crossed);
    }
    let crossing_and_gates = (c.count() - start) - admission_gates;
    // The LP price and fill witnesses stay shared through marginal allocation.
    let mut rows = Vec::with_capacity(n);
    let mut left = [volume; 2];
    for slot in 0..n {
        let row: [W; WORDS] = array::from_fn(|k| {
            Shares(array::from_fn(|i| {
                parties[i].map_or(0, |p| p.rows[slot][k])
            }))
        });
        let qty = decoded(row[0]).0;
        let (buy, strict, at) = eligibility(c, row[0], dual);
        let full = c.select(strict, qty, W::default());
        for (side, rem) in left.iter_mut().enumerate() {
            let x = c.select(buy.xor(W::public((1 - side) as u64)), full, W::default());
            *rem = c.sub(*rem, x);
        }
        rows.push((row, buy, at, full));
    }
    let mut witness = vec![dual];
    let mut notes_sh = Vec::with_capacity(n);
    for (row, buy, at, full) in rows {
        let qty = decoded(row[0]).0;
        let rem = c.select(buy, left[1], left[0]);
        let allowed = c.min(qty, rem);
        let marginal = c.select(at, allowed, W::default());
        for (side, rem) in left.iter_mut().enumerate() {
            let x = c.select(
                buy.xor(W::public((1 - side) as u64)),
                marginal,
                W::default(),
            );
            *rem = c.sub(*rem, x);
        }
        let fill = c.add(full, marginal);
        notes_sh.push(row[1].xor(row[0].shl(16)).xor(fill));
        witness.extend(row);
        witness.push(fill);
    }
    notes_sh.extend([price, volume]);
    let mut notes = c.reveal_vec(&notes_sh)?;
    let (price, volume) = (notes[n], notes[n + 1]);
    notes.truncate(n);
    let out = Outcome {
        tick: u8::try_from(price).map_err(|_| Error::Admission)?,
        volume,
    };
    c.status()?;
    Ok(Candidate {
        public: PublicBatch {
            input_root: first.root,
            epoch,
            outcome: out,
            notes,
        },
        witness,
        admission_and_gates: admission_gates,
        crossing_and_gates,
        settlement_and_gates: (c.count() - start) - crossing_and_gates - admission_gates,
    })
}

struct BatchRelation<'a> {
    manifest: &'a [Manifest],
    batch: &'a PublicBatch,
}
#[cfg(test)]
fn add_if<C: Circuit>(c: &mut C, sum: &mut C::W, bit: C::W, v: C::W) {
    let term = c.select(bit, v, C::W::default());
    *sum = c.add(*sum, term);
}

/// `OrderStmt.params`: the 8 header `u32` limbs of the order seal, the 13 digest limbs, bits
/// `0..39` of the note, the note's bits from 39 up, the public tick (`62` parameters total).
fn order_params(epoch: Epoch, slot: usize, digest: [Fp; seal::DIGEST_LIMBS], note: u64, tick: u64) -> Vec<Fp> {
    let mut v = seal::header_limbs([ORDER_TAG, epoch[0], epoch[1], slot as u64]).to_vec();
    v.extend(digest);
    v.extend((0..39).map(|b| Fp::new((note >> b) & 1)));
    v.extend([Fp::new(note >> 39), Fp::new(tick)]);
    v
}

/// `isZeroFromBits` over the low `bits` bits of `v`: the indicator `v = 0` and the six bits of
/// `64 z + Σ bits - 1`.
fn is_zero<C: Circuit>(f: &mut Fill<C>, v: C::W, bits: u32) -> C::W {
    let z = f.c.eq(v, C::W::default()).mask(1);
    f.push(z);
    let mut sum = C::W::default();
    for j in 0..bits {
        sum = f.add(sum, v.shr(j).mask(1));
    }
    let sixty_four = f.select(z, C::W::public(64), C::W::default());
    let total = f.add(sixty_four, sum);
    let u = f.c.sub(total, C::W::public(1));
    f.bits(u, 0, 6);
    z
}

/// `eligR`: `strict` and `at` of an order at reference tick `r`.
fn eligible<C: Circuit>(f: &mut Fill<C>, tick: C::W, buy: C::W, r: C::W, n: u32) -> (C::W, C::W) {
    let higher = f.lt(r, tick, n);
    let lower = f.lt(tick, r, n);
    let strict = f.select(buy, higher, lower);
    (strict, higher.xor(lower).xor(C::W::public(1)))
}

impl BatchRelation<'_> {
    /// Base witness in the placed templates' allocation order (`Fba.headB`, `orderB`, `tailB`):
    /// the parameters and interface inputs are not base wires of the batch. Only the relation's
    /// bits of each input word are read: bits `0..23` of the packed order word (the seal opens
    /// the digest through them, so a committed word with higher bits does not open) and bits
    /// `0..16` of the fill (the note carries no more).
    fn base<C: Circuit>(&self, c: &mut C, input: &[C::W]) -> Result<Vec<C::W>, Error> {
        if input.len() != self.width() {
            return Err(Error::Shape);
        }
        let mut f = Fill::new(c);
        let zero = C::W::default();
        let d = input[0];
        f.bits(d, 0, 6);
        f.push(d);
        let tick = C::W::public(self.batch.outcome.tick.into());
        // filled (sell, buy), demand, strict demand, supply, strict supply, earlier supply, closed.
        let mut st = [zero; 9];
        for row in input[1..].chunks_exact(WORDS + 1) {
            let (packed, fill_w) = (row[0], row[WORDS]);
            let qty = f.bits(packed, 0, 16);
            let t = f.bits(packed, 16, 6);
            let buy = f.bits(packed, 22, 1);
            let sell = f.not(buy);
            is_zero(&mut f, qty, 16);
            let fill = f.bits(fill_w, 0, 16);
            let diff = f.c.sub(qty, fill);
            let diff = f.bits(diff, 0, 16);
            let full = is_zero(&mut f, diff, 16);
            let short = f.not(full);
            for &w in &row[1..WORDS] {
                f.limbs(w);
            }
            f.seal_words(&[row[0].mask((1 << 23) - 1), row[1], row[2], row[3], row[4], row[5]]);
            let (strict, at) = eligible(&mut f, t, buy, d, 6);
            eligible(&mut f, t, buy, tick, 7);
            let elig = strict.xor(at);
            let add_if = |f: &mut Fill<C>, bit: C::W, sum: &mut C::W| {
                let term = f.select(bit, qty, zero);
                *sum = f.add(*sum, term);
            };
            let bid = f.and(buy, elig);
            add_if(&mut f, bid, &mut st[2]);
            let ask = f.and(sell, elig);
            add_if(&mut f, ask, &mut st[4]);
            let bid_s = f.and(buy, strict);
            add_if(&mut f, bid_s, &mut st[3]);
            let ask_s = f.and(sell, strict);
            add_if(&mut f, ask_s, &mut st[5]);
            let earlier = f.lt(t, tick, 7);
            let earlier = f.and(sell, earlier);
            add_if(&mut f, earlier, &mut st[6]);
            for (i, side) in [sell, buy].into_iter().enumerate() {
                let term = f.select(side, fill, zero);
                st[i] = f.add(st[i], term);
                let marginal = f.and(side, at);
                let stop = f.and(marginal, short);
                st[7 + i] = f.or(st[7 + i], stop);
            }
            for &v in &st {
                f.push(v);
            }
        }
        let volume = C::W::public(self.batch.outcome.volume);
        f.lt(st[4], st[2], 34);
        f.lt(st[4], st[3], 34);
        f.lt(st[5], st[2], 34);
        f.lt(zero, d, 7);
        f.lt(st[6], volume, 34);
        Ok(f.out)
    }

    /// The templates' parameter values for this statement; `None` if a digest is malformed.
    fn params(&self) -> Option<(Vec<Vec<Fp>>, u64)> {
        let b = self.batch;
        let orders = self
            .manifest
            .iter()
            .zip(&b.notes)
            .enumerate()
            .map(|(slot, (m, &note))| {
                Some(order_params(b.epoch, slot, seal::unpack_digest(&m.order), note, b.outcome.tick.into()))
            })
            .collect::<Option<Vec<_>>>()?;
        Some((orders, b.outcome.volume))
    }

    #[cfg(test)]
    fn residual(&self, c: &mut Clear, input: &[u64]) -> u64 {
        let d = input[0];
        let mut bad = d >> 6;
        let p = u64::from(self.batch.outcome.tick);
        let volume = self.batch.outcome.volume;
        let one = 1u64;
        let zero = 0u64;
        let mut filled = [zero; 2];
        let mut marginal_closed = [zero; 2];
        let (mut demand, mut strict_d, mut supply, mut strict_s, mut earlier_s) =
            (zero, zero, zero, zero, zero);
        for (slot, row) in input[1..].chunks_exact(WORDS + 1).enumerate() {
            let packed = row[0];
            let fill = row[WORDS];
            let (qty, tick, buy) = decoded(packed);
            let sell = buy ^ one;
            if hash_words(&order_words::<Clear>(self.batch.epoch, slot, &row[..WORDS]))
                != self.manifest[slot].order
            {
                bad |= 1;
            }
            bad = c.or(bad, packed.shr(23));
            let empty = c.eq(qty, zero);
            let pad = c.select(empty, packed, zero);
            bad = c.or(bad, pad);
            let over = c.lt(qty, fill);
            bad = c.or(bad, over);
            let note = row[1].xor(packed.shl(16)).xor(fill);
            bad = c.or(bad, note.xor(self.batch.notes[slot]));
            let (_, strict, at) = eligibility(c, packed, d);
            let inside = c.select(strict, qty.xor(fill), zero);
            bad = c.or(bad, inside);
            let outside = c.select(strict.xor(at).xor(one), fill, zero);
            bad = c.or(bad, outside);
            let (_, pstrict, pat) = eligibility(c, packed, p);
            let off_limit = c.select(pstrict.xor(pat).xor(one), fill, zero);
            bad = c.or(bad, off_limit);
            let eligible = strict.xor(at);
            let bid = c.and(buy, eligible);
            add_if(c, &mut demand, bid, qty);
            let ask = c.and(sell, eligible);
            add_if(c, &mut supply, ask, qty);
            let bid = c.and(buy, strict);
            add_if(c, &mut strict_d, bid, qty);
            let ask = c.and(sell, strict);
            add_if(c, &mut strict_s, ask, qty);
            let earlier = c.lt(tick, p);
            let earlier = c.and(sell, earlier);
            add_if(c, &mut earlier_s, earlier, qty);
            let short = c.lt(fill, qty);
            for (i, side) in [sell, buy].into_iter().enumerate() {
                add_if(c, &mut filled[i], side, fill);
                let marginal = c.and(side, at);
                let closed = c.and(marginal, marginal_closed[i]);
                let skipped = c.select(closed, fill, zero);
                bad = c.or(bad, skipped);
                let stop = c.and(marginal, short);
                marginal_closed[i] = c.or(marginal_closed[i], stop);
            }
        }
        for v in filled {
            bad = c.or(bad, v.xor(volume));
        }
        let v = c.min(supply, demand);
        bad = c.or(bad, v.xor(volume));
        let slope = c.lt(supply, strict_d);
        bad = c.or(bad, slope);
        let previous = c.lt(strict_s, demand).xor(one);
        let has_prev = c.lt(zero, d);
        let not_first = c.and(previous, has_prev);
        bad = c.or(bad, not_first);
        if self.batch.outcome.volume > 0 {
            let late = c.lt(earlier_s, volume).xor(one);
            bad = c.or(bad, late);
        }
        bad
    }
}
impl PinnedBatch for BatchRelation<'_> {
    fn width(&self) -> usize {
        1 + self.manifest.len() * (WORDS + 1)
    }
    fn statement(&self) -> Digest {
        let mut data = b"dark-fba/volume-low/surplus-slot/v2".to_vec();
        for x in self.batch.epoch {
            data.extend(x.to_le_bytes());
        }
        data.extend((self.manifest.len() as u64).to_le_bytes());
        for m in self.manifest {
            data.extend(m.order);
            for h in m.packets {
                data.extend(h);
            }
        }
        data.push(self.batch.outcome.tick);
        data.extend(self.batch.outcome.volume.to_le_bytes());
        for ct in &self.batch.notes {
            data.extend(ct.to_le_bytes());
        }
        hash_leaf(&data)
    }
    fn params(&self) -> Option<(Vec<Vec<Fp>>, u64)> {
        BatchRelation::params(self)
    }
    fn base<C: Circuit>(&self, c: &mut C, x: &[C::W]) -> Result<Vec<C::W>, Error> {
        BatchRelation::base(self, c, x)
    }
}
fn statement_shape(m: &[Manifest], b: &PublicBatch) -> bool {
    !m.is_empty()
        && m.len() <= MAX_SLOTS
        && b.input_root == admission_root(m)
        && b.notes.len() == m.len()
        && b.outcome.volume <= m.len() as u64 * u64::from(u16::MAX)
        && if b.outcome.volume == 0 {
            b.outcome.tick as usize == K
        } else {
            (b.outcome.tick as usize) < K
        }
}

pub fn prove(
    manifest: &[Manifest],
    candidate: &Candidate,
    rng: &mut XofRng,
) -> Result<BatchProof, Error> {
    if !statement_shape(manifest, &candidate.public) {
        return Err(Error::Certificate);
    }
    let rel = BatchRelation {
        manifest,
        batch: &candidate.public,
    };
    let validity = proof::prove(&PinnedFba(&rel), &candidate.witness, rng)?;
    let deliveries = candidate
        .public
        .notes
        .iter()
        .enumerate()
        .map(|(i, w)| (i as u32, *w))
        .collect();
    Ok(BatchProof {
        validity,
        deliveries,
    })
}

/// Independent custodian entry point. The witness contains just two adjacent
/// components at this host. Publication carries the ordinary public BatchProof.
pub fn prove_role<L: Channels>(
    manifest: &[Manifest],
    candidate: &Candidate,
    role: &mut Role<L>,
) -> Result<BatchProof, Error> {
    if !statement_shape(manifest, &candidate.public) {
        return Err(Error::Shape);
    }
    let rel = BatchRelation {
        manifest,
        batch: &candidate.public,
    };
    let validity = proof::prove_role(&PinnedFba(&rel), &candidate.witness, role)?;
    let deliveries = candidate
        .public
        .notes
        .iter()
        .enumerate()
        .map(|(i, w)| (i as u32, *w))
        .collect();
    Ok(BatchProof {
        validity,
        deliveries,
    })
}

/// Inverse-free logarithmic derivative of the characteristic polynomial.
fn characteristic(rows: impl Iterator<Item = (u32, u64)>, x: Ext5) -> (Ext5, Ext5) {
    let mut prod = Ext5::ONE;
    let mut deriv = Ext5::ZERO;
    for (i, w) in rows {
        let row = Ext5([
            Fp::new(i.into()),
            Fp::new(w as u32 as u64),
            Fp::new(w >> 32),
            Fp::ZERO,
            Fp::ZERO,
        ]);
        let factor = x - row;
        deriv = deriv * factor + prod;
        prod *= factor;
    }
    (prod, deriv)
}

pub fn verify(
    expected_epoch: Epoch,
    manifest: &[Manifest],
    b: &PublicBatch,
    p: &BatchProof,
) -> Result<(), Error> {
    if b.epoch != expected_epoch
        || !statement_shape(manifest, b)
        || p.deliveries.len() != manifest.len()
    {
        return Err(Error::Shape);
    }
    let rel = BatchRelation { manifest, batch: b };
    verify_deliveries(&rel, &p.deliveries)?;
    proof::verify(&PinnedFba(&rel), &p.validity)
}
fn verify_deliveries(rel: &BatchRelation, deliveries: &[(u32, u64)]) -> Result<(), Error> {
    let b = rel.batch;
    let manifest = rel.manifest;
    let mut fs = Transcript::new(b"dark-fba/cleared-note-logup/v1");
    fs.absorb_digest(b"batch", &PinnedFba(rel).statement());
    for (i, w) in deliveries {
        if *i as usize >= manifest.len() {
            return Err(Error::Shape);
        }
        fs.absorb(b"slot", &i.to_le_bytes());
        fs.absorb(b"note", &w.to_le_bytes());
    }
    let x = fs.challenge_ext();
    let (a, da) = characteristic(b.notes.iter().enumerate().map(|(i, w)| (i as u32, *w)), x);
    let (b, db) = characteristic(deliveries.iter().copied(), x);
    if a == Ext5::ZERO || b == Ext5::ZERO || da * b != db * a {
        return Err(Error::Certificate);
    }
    Ok(())
}

/// Gross flow after removing the common complete-set coordinate.
pub fn score_v2_q(a: &[u64]) -> u128 {
    let floor = a.iter().min().copied().unwrap_or(0);
    a.iter().map(|v| u128::from(v - floor)).sum()
}

/// Low-memory prover/verifier for large offline benchmarks. Every repetition
/// runs at the same parameters as the materialized proof returned by prove.
pub fn prove_verify_streamed(
    epoch: Epoch,
    m: &[Manifest],
    c: &Candidate,
    rng: &mut XofRng,
) -> Result<usize, Error> {
    if epoch != c.public.epoch || !statement_shape(m, &c.public) {
        return Err(Error::Shape);
    }
    let rel = BatchRelation {
        manifest: m,
        batch: &c.public,
    };
    let deliveries: Vec<_> = c
        .public
        .notes
        .iter()
        .enumerate()
        .map(|(i, w)| (i as u32, *w))
        .collect();
    verify_deliveries(&rel, &deliveries)?;
    let bytes = proof::streamed_check(&PinnedFba(&rel), &c.witness, rng)?;
    Ok(bytes + deliveries.len() * 12)
}

impl Packet {
    /// Fixed private-channel frame. Every slot carries both 64-tick columns.
    pub fn write_to(&self, w: &mut impl std::io::Write) -> std::io::Result<()> {
        w.write_all(&self.salt)?;
        for x in self.witness {
            w.write_all(&x.to_le_bytes())?;
        }
        for x in self.cells {
            w.write_all(&x.to_bytes())?;
        }
        Ok(())
    }
    pub fn read_from(r: &mut impl std::io::Read) -> Result<Self, Error> {
        let salt = proof::take(r)?;
        let mut witness = [0; WORDS];
        let mut cells = [Fp::ZERO; CELLS];
        for v in &mut witness {
            *v = u64::from_le_bytes(proof::take(r)?);
        }
        for x in &mut cells {
            *x = Fp::from_bytes(&proof::take(r)?).ok_or(Error::Encoding)?;
        }
        Ok(Self {
            salt,
            witness,
            cells,
        })
    }
}
impl BatchProof {
    pub fn write_to(&self, w: &mut impl std::io::Write) -> std::io::Result<()> {
        for (slot, note) in &self.deliveries {
            w.write_all(&slot.to_le_bytes())?;
            w.write_all(&note.to_le_bytes())?;
        }
        self.validity.write_to(w)
    }
}
/// Standalone streaming verification. The caller supplies the closed admission
/// manifest and the claimed public frame. Extra bytes and partial frames fail.
pub fn verify_encoded(
    epoch: Epoch,
    m: &[Manifest],
    b: &PublicBatch,
    r: &mut impl std::io::Read,
) -> Result<(), Error> {
    if b.epoch != epoch || !statement_shape(m, b) {
        return Err(Error::Shape);
    }
    let rel = BatchRelation {
        manifest: m,
        batch: b,
    };
    let mut rows = Vec::with_capacity(m.len());
    for _ in m {
        rows.push((
            u32::from_le_bytes(proof::take(r)?),
            u64::from_le_bytes(proof::take(r)?),
        ));
    }
    verify_deliveries(&rel, &rows)?;
    proof::read_checked(&PinnedFba(&rel), r, false).map(|_| ())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::open;
    fn fixture(
        orders: &[(bool, u8, u16)],
        rng: &mut XofRng,
    ) -> (Vec<Manifest>, Vec<OwnerKey>, [Custodian; 3]) {
        let mut p = array::from_fn(|i| Custodian::new(i).unwrap());
        let mut m = vec![];
        let mut keys = vec![];
        for (i, &(buy, tick, quantity)) in orders.iter().enumerate() {
            let (root, packets, key) = submit(
                [7, 9],
                i,
                Order {
                    buy,
                    tick,
                    quantity,
                },
                rng,
            )
            .unwrap();
            for (c, s) in p.iter_mut().zip(packets) {
                c.ingest([7, 9], &root, s).unwrap();
            }
            m.push(root);
            keys.push(key);
        }
        (m, keys, p)
    }
    #[test]
    fn prove_verify_settlement_and_reject_substitutions() {
        let mut rng = XofRng::from_seed([7; 32]);
        let (m, keys, ps) = fixture(&[(true, 10, 2), (false, 2, 1), (false, 0, 0)], &mut rng);
        let cand = evaluate([7, 9], ps.each_ref(), &mut rng).unwrap();
        assert_eq!(cand.public.outcome, Outcome { tick: 2, volume: 1 });
        assert_eq!(open(cand.witness[0]), 10);
        for (i, expected) in [1, 1, 0].into_iter().enumerate() {
            assert_eq!(keys[i].open(cand.public.notes[i]).1, expected);
        }
        // An owner's published opening gives its order and fill for its own slot and note only.
        let opened = open_admitted_order([7, 9], 0, &m[0], cand.public.notes[0], &keys[0].opening()).unwrap();
        assert_eq!(opened, (Order { buy: true, tick: 10, quantity: 2 }, 1));
        assert_eq!(open_admitted_order([7, 9], 1, &m[0], cand.public.notes[0], &keys[0].opening()), Err(Error::Admission));
        assert_eq!(open_admitted_order([7, 9], 0, &m[0], cand.public.notes[0], &keys[1].opening()), Err(Error::Admission));
        // The opening does not authenticate the note: that is the batch proof's job.
        assert_eq!(open_admitted_order([7, 9], 0, &m[0], cand.public.notes[0] ^ 3, &keys[0].opening()).unwrap().1, 2);
        assert_eq!(open_admitted_order([7, 9], 0, &m[0], cand.public.notes[0] ^ 2, &keys[0].opening()), Err(Error::Certificate));
        assert_eq!(open_admitted_order([7, 9], 0, &m[0], cand.public.notes[0] ^ (1 << 20), &keys[0].opening()), Err(Error::Certificate));
        let mut proof = prove(&m, &cand, &mut rng).unwrap();
        verify([7, 9], &m, &cand.public, &proof).unwrap();
        let mut alt = cand.public.clone();
        alt.outcome.tick = 3;
        assert!(verify([7, 9], &m, &alt, &proof).is_err());
        alt.outcome.volume = 2;
        assert!(verify([7, 9], &m, &alt, &proof).is_err());
        let mut changed = m.clone();
        changed[0].order[49] ^= 1;
        assert!(verify([7, 9], &changed, &cand.public, &proof).is_err());
        assert!(verify([7, 10], &m, &cand.public, &proof).is_err());
        proof.deliveries[1] = proof.deliveries[0];
        assert!(verify([7, 9], &m, &cand.public, &proof).is_err());
        proof.deliveries[1] = (1, cand.public.notes[1]);
        proof.validity.damage();
        assert!(verify([7, 9], &m, &cand.public, &proof).is_err());
    }
    #[test]
    fn side_aware_clamp_gives_the_fills_of_the_dark_auction() {
        use crate::side_aware_clear::{LimitOrder, clear_book};
        let mut rng = XofRng::from_seed([9; 32]);
        for i in 0..20 {
            // The first book is a seller ahead of a buyer at the same tick.
            let orders: Vec<(bool, u8, u16)> = if i == 0 {
                vec![(false, 4, 5), (true, 4, 5)]
            } else {
                (0..6)
                    .map(|_| {
                        let r = rng.next_u64();
                        (r & 1 == 1, 1 + (r >> 8 & 3) as u8, 1 + (r >> 16 & 7) as u16)
                    })
                    .collect()
            };
            let (_, keys, ps) = fixture(&orders, &mut rng);
            let cand = evaluate([7, 9], ps.each_ref(), &mut rng).unwrap();
            let fills: Vec<u64> =
                keys.iter().zip(&cand.public.notes).map(|(k, &note)| u64::from(k.open(note).1)).collect();
            let book: Vec<LimitOrder> = orders
                .iter()
                .map(|&(buy, tick, q)| LimitOrder { limit: tick.into(), quantity: q.into(), sell: !buy })
                .collect();
            let held = clear_book(&book, K).unwrap().held;
            let traded: Vec<u64> = book.iter().zip(held).map(|(o, h)| o.traded(h)).collect();
            assert_eq!(fills, traded, "{orders:?}");
        }
    }
    #[test]
    fn dual_face_and_positive_forgery_fail_the_relation_itself() {
        let mut rng = XofRng::from_seed([8; 32]);
        let (m, _, ps) = fixture(&[(true, 3, 4), (false, 1, 4)], &mut rng);
        let cand = evaluate([7, 9], ps.each_ref(), &mut rng).unwrap();
        let mut witness: Vec<_> = cand.witness.iter().copied().map(open).collect();
        let mut batch = cand.public.clone();
        let rel = BatchRelation {
            manifest: &m,
            batch: &batch,
        };
        assert_eq!(rel.residual(&mut Clear, &witness), 0);
        assert!(crate::proof::satisfied(&PinnedFba(&rel), &witness));
        witness[0] = 2;
        assert_ne!(rel.residual(&mut Clear, &witness), 0);
        assert!(!crate::proof::satisfied(&PinnedFba(&rel), &witness));
        witness[0] = 1;
        batch.outcome = Outcome { tick: 2, volume: 2 };
        for (i, row) in witness[1..].chunks_exact_mut(WORDS + 1).enumerate() {
            row[WORDS] = 2;
            batch.notes[i] = row[1] ^ (row[0] << 16) ^ 2;
        }
        let forged = BatchRelation { manifest: &m, batch: &batch };
        assert_ne!(forged.residual(&mut Clear, &witness), 0);
        assert!(!crate::proof::satisfied(&PinnedFba(&forged), &witness));
    }
    #[test]
    fn malformed_histogram_fails_even_after_recommitment() {
        let mut rng = XofRng::from_seed([1; 32]);
        let (mut m, mut packets, _) = submit(
            [7, 9],
            0,
            Order {
                buy: true,
                tick: 1,
                quantity: 5,
            },
            &mut rng,
        )
        .unwrap();
        packets[1].cells[12] += Fp::ONE;
        let mut p = array::from_fn(|i| Custodian::new(i).unwrap());
        let original = m.packets[1];
        m.packets[1] = packet_hash([7, 9], 0, 1, &packets[1]);
        assert_ne!(original, m.packets[1]);
        let mut forged = m.clone();
        forged.packets[1] = original;
        for (i, (c, s)) in p.iter_mut().zip(packets).enumerate() {
            if i == 1 {
                assert_ne!(packet_hash([7, 9], 0, i, &s), forged.packets[i]);
            }
            c.ingest([7, 9], &m, s).unwrap();
        }
        assert!(matches!(
            evaluate([7, 9], p.each_ref(), &mut rng),
            Err(Error::Admission)
        ));
    }
    /// A book whose slot 0 is the sealed buy `(tick 5, qty 4)` but carries the cell vector
    /// `cells` (plain values, re-shared and re-committed by the trader), next to an honest sell
    /// of 3 at tick 5.
    fn book_with_cells(cells: &[(usize, u64)], rng: &mut XofRng) -> [Custodian; 3] {
        book_with_sealed(Order { buy: true, tick: 5, quantity: 4 }, cells, rng)
    }
    /// [`book_with_cells`] with `sealed` as slot 0's sealed order.
    fn book_with_sealed(sealed: Order, cells: &[(usize, u64)], rng: &mut XofRng) -> [Custodian; 3] {
        let mut p: [Custodian; 3] = array::from_fn(|i| Custodian::new(i).unwrap());
        let (mut m, mut packets, _) = submit([7, 9], 0, sealed, rng).unwrap();
        for k in 0..CELLS {
            let v = cells.iter().find(|c| c.0 == k).map_or(Fp::ZERO, |c| Fp::new(c.1));
            packets[2].cells[k] = v - packets[0].cells[k] - packets[1].cells[k];
        }
        m.packets[2] = packet_hash([7, 9], 0, 2, &packets[2]);
        for (c, s) in p.iter_mut().zip(packets) {
            c.ingest([7, 9], &m, s).unwrap();
        }
        let (m, packets, _) = submit([7, 9], 1, Order { buy: false, tick: 5, quantity: 3 }, rng).unwrap();
        for (c, s) in p.iter_mut().zip(packets) {
            c.ingest([7, 9], &m, s).unwrap();
        }
        p
    }
    const BUY5: usize = K + 5;
    /// Falsifier of the one-hot sketch: the sealed buy of 4 at tick 5 split into 2 at tick 4 and 2
    /// at tick 6 has the sealed order's moments (`Σ x = 4`, `Σ k x_k = 4 (64 + 5)`), so the
    /// moment checks alone admit it, and the crossing then runs on a demand curve that is not
    /// the sealed book's: against a sell of 3 at tick 5 only 2 lots bid at tick 5, so it clears
    /// volume 2 where the sealed book clears 3. The full admission refuses it.
    #[test]
    fn split_order_passes_the_moments_and_fails_the_sketch() {
        let mut rng = XofRng::from_seed([41; 32]);
        let honest = book_with_cells(&[(BUY5, 4)], &mut rng);
        let cand = evaluate([7, 9], honest.each_ref(), &mut rng).unwrap();
        assert_eq!(cand.public.outcome, Outcome { tick: 5, volume: 3 });
        let split = book_with_cells(&[(BUY5 - 1, 2), (BUY5 + 1, 2)], &mut rng);
        assert!(matches!(evaluate([7, 9], split.each_ref(), &mut rng), Err(Error::Admission)));
        let weak = evaluate_inner([7, 9], split.each_ref().map(Some), &mut Replicated::new(&mut rng), Admit::WithoutSketch)
            .unwrap();
        assert_eq!(weak.public.outcome, Outcome { tick: 5, volume: 2 });
    }
    /// Falsifier of the first moment: a one-hot vector at the wrong tick (the sealed buy of 4 at
    /// tick 5 placed at tick 6) passes the sketch and the total, and the full admission refuses
    /// it; without the first-moment check it is admitted.
    #[test]
    fn shifted_order_fails_the_first_moment() {
        let mut rng = XofRng::from_seed([42; 32]);
        let shifted = book_with_cells(&[(BUY5 + 1, 4)], &mut rng);
        assert!(matches!(evaluate([7, 9], shifted.each_ref(), &mut rng), Err(Error::Admission)));
        let mut c = Replicated::new(&mut rng);
        assert!(evaluate_inner([7, 9], shifted.each_ref().map(Some), &mut c, Admit::WithoutFirstMoment).is_ok());
    }
    /// The admission's word-AND gate count for the 64-order bench book (`bench_dark_fba`'s
    /// orders) under `TurboSHAKE256` (`Keccak-p[1600, 12]`, 300 word-ANDs per order seal).
    /// `K` is a constant, so this does not vary the grid.
    #[test]
    fn admission_gate_count_of_the_bench_book() {
        let mut rng = XofRng::from_seed([5; 32]);
        let orders: Vec<(bool, u8, u16)> =
            (0..64).map(|i| (i % 2 == 0, ((i * 29 + i / 64) % 64) as u8, (1 + (i * 17) % 31) as u16)).collect();
        let (_, _, ps) = fixture(&orders, &mut rng);
        let cand = evaluate([7, 9], ps.each_ref(), &mut rng).unwrap();
        assert_eq!(cand.admission_and_gates, 33_164);
    }
    /// Falsifier of the total: at index 0 (a sell at tick 0) the first moment is zero whatever the
    /// cell holds, so only the total binds the quantity. The sealed sell of 4 carrying 3 lots is
    /// refused, and admitted without the total check.
    #[test]
    fn the_total_alone_binds_a_sell_at_tick_zero() {
        let mut rng = XofRng::from_seed([45; 32]);
        let sell0 = Order { buy: false, tick: 0, quantity: 4 };
        let honest = book_with_sealed(sell0, &[(0, 4)], &mut rng);
        assert!(evaluate([7, 9], honest.each_ref(), &mut rng).is_ok());
        let short = book_with_sealed(sell0, &[(0, 3)], &mut rng);
        assert!(matches!(evaluate([7, 9], short.each_ref(), &mut rng), Err(Error::Admission)));
        let mut c = Replicated::new(&mut rng);
        assert!(evaluate_inner([7, 9], short.each_ref().map(Some), &mut c, Admit::WithoutTotal).is_ok());
    }
    /// The total binds the quantity: one-hot at the right tick with 3 or `p - 4` lots (the
    /// negated quantity) instead of 4, and the all-zero vector, are refused.
    #[test]
    fn wrong_quantity_and_empty_vector_fail_admission() {
        let mut rng = XofRng::from_seed([43; 32]);
        for cells in [vec![(BUY5, 3)], vec![(BUY5, P - 4)], vec![]] {
            let book = book_with_cells(&cells, &mut rng);
            assert!(matches!(evaluate([7, 9], book.each_ref(), &mut rng), Err(Error::Admission)), "{cells:?}");
        }
    }
    /// The sketch on its own: zero on every one-hot vector and on zero, nonzero on each
    /// two-cell vector tried, including two cells whose values cancel in the total.
    #[test]
    fn one_hot_sketch_separates_support_sizes() {
        let mut rng = XofRng::from_seed([44; 32]);
        let mut c = Replicated::new(&mut rng);
        let rows = sketch_rows(&mut c, &[3; 50]).unwrap();
        let squares = rows.map(|r| r.map(|v| v * v));
        let slot = |cells: &[(usize, Fp)], rng: &mut XofRng| {
            let mut x = [[Fp::ZERO; CELLS]; 3];
            for k in 0..CELLS {
                let v = cells.iter().find(|c| c.0 == k).map_or(Fp::ZERO, |c| c.1);
                let (a, b) = (rng.fp(), rng.fp());
                (x[0][k], x[1][k], x[2][k]) = (a, b, v - a - b);
            }
            let parts = [Some(&x[0]), Some(&x[1]), Some(&x[2])];
            let sk = array::from_fn(|j| (moment(parts, |k| rows[j][k]), moment(parts, |k| squares[j][k])));
            (moment(parts, |_| Fp::ONE), sk)
        };
        let one = Fp::ONE;
        for cells in [vec![], vec![(0, one)], vec![(127, Fp::new(65535))], vec![(9, -one)]] {
            let s = slot(&cells, &mut rng);
            assert!(one_hot_sketches_vanish(&mut c, &[s]).unwrap(), "{cells:?}");
        }
        for cells in [vec![(0, one), (1, one)], vec![(3, one), (90, -one)], vec![(0, one), (64, one), (127, one)]] {
            let s = slot(&cells, &mut rng);
            assert!(!one_hot_sketches_vanish(&mut c, &[s]).unwrap(), "{cells:?}");
        }
    }
    /// Falsifier of the active evaluation on the auction: one custodian flips one bit of its message
    /// in one `AND` of the crossing. The semi-honest evaluation opens a wrong clearing without
    /// noticing; the active one, deviating at the same circuit gate (counted without the
    /// verification's own multiplications), refuses it. Honest, the active run opens the honest
    /// clearing, and it refuses a deviation at each of twelve multiplications spread over its
    /// whole run, verification multiplications included.
    #[test]
    fn one_deviating_custodian_is_caught_in_the_auction() {
        use crate::circuit::Deviation;
        let mut rng = XofRng::from_seed([71; 32]);
        let (_, _, ps) = fixture(&[(true, 10, 2), (false, 2, 1), (false, 0, 0)], &mut rng);
        let parties = || ps.each_ref().map(Some);
        let honest = evaluate([7, 9], ps.each_ref(), &mut rng).unwrap();
        let semi = |index: u64, rng: &mut XofRng| {
            let mut engine = Replicated::new(rng);
            engine.deviation = Some(Deviation::And { index, party: 1, delta: 1 });
            evaluate_inner([7, 9], parties(), &mut engine, Admit::Full).map(|c| c.public.outcome)
        };
        let active = |gate: Option<u64>, engine_dev: Option<Deviation>, rng: &mut XofRng| {
            let mut engine = Replicated::new(rng);
            engine.deviation = engine_dev;
            let mut checked = Checked::new(&mut engine);
            checked.gate_deviation = gate.map(|index| (index, 1, 1));
            let out = evaluate_inner([7, 9], parties(), &mut checked, Admit::Full).map(|c| c.public.outcome);
            (out, engine.gates)
        };
        let (out, total) = active(None, None, &mut rng);
        assert_eq!(out, Ok(honest.public.outcome));
        let start = honest.admission_and_gates;
        let wrong = (start..start + honest.crossing_and_gates)
            .find(|&index| matches!(semi(index, &mut rng), Ok(o) if o != honest.public.outcome))
            .expect("some crossing gate changes the clearing");
        assert_eq!(active(Some(wrong), None, &mut rng).0, Err(Error::Deviation));
        for k in 0..12 {
            let index = total * k / 12;
            let d = Deviation::Mul { index, party: (k % 3) as usize, delta: 1 << (k % 61) };
            assert_eq!(active(None, Some(d), &mut rng).0, Err(Error::Deviation), "multiplication {index}");
        }
    }
    #[test]
    fn tamper_fails_local_admission() {
        let mut rng = XofRng::from_seed([4; 32]);
        let (m, [mut a, _, _], _) = submit(
            [1, 2],
            0,
            Order {
                buy: false,
                tick: 3,
                quantity: 2,
            },
            &mut rng,
        )
        .unwrap();
        a.cells[0] += Fp::ONE;
        assert_eq!(
            Custodian::new(0).unwrap().ingest([1, 2], &m, a),
            Err(Error::Share)
        );
    }
    #[test]
    fn discrete_lp_oracle_agrees_on_three_order_books() {
        let mut rng = XofRng::from_seed([14; 32]);
        // Independently minimize the dual over all prices and allocate by sorted
        // order limits. Exercise both rationed sides and repeated marginal slots.
        for code in 0..729usize {
            let orders: [Order; 3] = array::from_fn(|i| {
                let v = (code / 9usize.pow(i as u32)) % 9;
                if v == 0 {
                    Order {
                        buy: false,
                        tick: 0,
                        quantity: 0,
                    }
                } else {
                    Order {
                        buy: v >= 5,
                        tick: (((v - 1) / 2) % 2 + 1) as u8,
                        quantity: ((v - 1) % 2 + 1) as u16,
                    }
                }
            });
            let lots = |o: &Order| u64::from(o.quantity);
            let volume_at = |p: u8| {
                let demand: u64 = orders
                    .iter()
                    .filter(|o| o.buy && o.tick >= p)
                    .map(lots)
                    .sum();
                let supply: u64 = orders
                    .iter()
                    .filter(|o| !o.buy && o.tick <= p)
                    .map(lots)
                    .sum();
                demand.min(supply)
            };
            let volume = (0..64).map(volume_at).max().unwrap();
            let tick = if volume == 0 {
                64
            } else {
                (0..64).find(|p| volume_at(*p) == volume).unwrap()
            };
            let objective = |p: u8| {
                orders
                    .iter()
                    .map(|o| {
                        let slack = if o.buy {
                            o.tick.saturating_sub(p)
                        } else {
                            p.saturating_sub(o.tick)
                        };
                        lots(o) * u64::from(slack)
                    })
                    .sum::<u64>()
            };
            let d = (0..64).min_by_key(|p| objective(*p)).unwrap();
            let mut fills = [0; 3];
            for side in [true, false] {
                let mut positions: Vec<_> = (0..3).filter(|i| orders[*i].buy == side).collect();
                positions.sort_by_key(|&i| {
                    if side {
                        63 - orders[i].tick
                    } else {
                        orders[i].tick
                    }
                });
                let mut left = volume;
                for i in positions {
                    fills[i] = left.min(lots(&orders[i]));
                    left -= fills[i];
                }
                assert_eq!(left, 0);
            }
            let realized: i64 = orders
                .iter()
                .zip(fills)
                .map(|(o, q)| {
                    let term = i64::from(o.tick) * q as i64;
                    if o.buy { term } else { -term }
                })
                .sum();
            assert_eq!(realized, objective(d) as i64);
            let mut manifest = vec![];
            let mut notes = vec![];
            let mut witness = vec![u64::from(d)];
            for (i, o) in orders.iter().enumerate() {
                let row = [o.pack().unwrap(), rng.next_u64(), 0, 0, 0, i as u64];
                manifest.push(Manifest {
                    order: hash_words(&order_words::<Clear>([1, 2], i, &row)),
                    packets: [[0; 50]; 3],
                });
                witness.extend(row);
                witness.push(fills[i]);
                notes.push(row[1] ^ (row[0] << 16) ^ fills[i]);
            }
            let batch = PublicBatch {
                epoch: [1, 2],
                input_root: admission_root(&manifest),
                outcome: Outcome { tick, volume },
                notes,
            };
            assert_eq!(
                BatchRelation {
                    manifest: &manifest,
                    batch: &batch
                }
                .residual(&mut Clear, &witness),
                0
            );
        }
    }
    #[test]
    fn wash_and_no_trade() {
        let before = [1, 0];
        let after = before.map(|v| v + 3);
        assert!(after.iter().sum::<u64>() > before.iter().sum::<u64>());
        assert_eq!(score_v2_q(&after), score_v2_q(&before));
        let mut rng = XofRng::from_seed([2; 32]);
        let (m, _, p) = fixture(&[(true, 2, 1), (false, 4, 9)], &mut rng);
        let cand = evaluate([7, 9], p.each_ref(), &mut rng).unwrap();
        assert_eq!(
            cand.public.outcome,
            Outcome {
                tick: 64,
                volume: 0
            }
        );
        let witness: Vec<_> = cand.witness.iter().copied().map(open).collect();
        assert_eq!(
            BatchRelation {
                manifest: &m,
                batch: &cand.public
            }
            .residual(&mut Clear, &witness),
            0
        );
    }
    /// The Rust composition of the three pinned templates is the Lean `Fba.batchTape` on the
    /// emitted sample statements (two orders at a positive volume, three at none), and the
    /// parameter vectors are `OrderStmt.params` of those statements.
    #[test]
    fn composed_batch_tape_matches_lean_batch_tape() {
        let kat = include_str!("../tests/kat/dark_circuits.kat.txt");
        let nums = |s: &str| -> Vec<u64> { s.split(',').map(|x| x.parse().unwrap()).collect() };
        let mut seen = vec![];
        for l in kat.lines().filter_map(|l| l.strip_prefix("fba ")) {
            let f: Vec<&str> = l.split(' ').collect();
            let n: usize = f[0].parse().unwrap();
            let e = nums(f[1]);
            let (tick, volume): (u64, u64) = (f[2].parse().unwrap(), f[3].parse().unwrap());
            let notes = nums(f[4]);
            let limbs: Vec<Fp> = nums(f[5]).into_iter().map(Fp::new).collect();
            let orders: Vec<Vec<Fp>> = (0..n)
                .map(|i| {
                    order_params(
                        [e[0], e[1]],
                        i,
                        limbs[seal::DIGEST_LIMBS * i..seal::DIGEST_LIMBS * (i + 1)].try_into().unwrap(),
                        notes[i],
                        tick,
                    )
                })
                .collect();
            let pin = crate::tape_loader::batch_tape_pin(&orders, volume).unwrap();
            assert_eq!(pin, crate::tape_loader::parse_pin_hex(f[6]).unwrap(), "{l}");
            seen.push(n);
        }
        assert_eq!(seen, [2, 3]);
        // A parameter vector of the wrong length composes nothing.
        assert!(crate::tape_loader::batch_tape_pin(&[vec![Fp::ZERO; 61]], 0).is_none());
    }
    /// `batch_tape` composes only statements `FbaBatchSound.batchR_sound` covers
    /// (`FbaStmt.Canon`): each malformed parameter vector or volume below is refused, and the
    /// well-formed one it is mutated from is composed.
    #[test]
    fn batch_tape_refuses_statements_outside_the_theorem() {
        let ok = |i: usize| order_params([7, 9], i, [Fp::new(3); seal::DIGEST_LIMBS], u64::MAX - i as u64, 5);
        let good = vec![ok(0), ok(1)];
        let pin = crate::tape_loader::batch_tape_pin;
        assert!(pin(&good, 4).is_some());
        let mutate = |f: &dyn Fn(&mut Vec<Vec<Fp>>)| {
            let mut v = good.clone();
            f(&mut v);
            v
        };
        let cases: [(&str, Vec<Vec<Fp>>, u64); 9] = [
            ("a note bit that is not a bit", mutate(&|v| v[1][21 + 7] = Fp::new(2)), 4),
            ("the first note bit not a bit", mutate(&|v| v[0][21] = Fp::new(2)), 4),
            ("the last note bit not a bit", mutate(&|v| v[0][59] = Fp::new(2)), 4),
            ("a parameter vector one too long", mutate(&|v| v[0].push(Fp::ZERO)), 4),
            ("a note top of 26 bits", mutate(&|v| v[0][60] = Fp::new(1 << 25)), 4),
            ("a public tick of 8 bits", mutate(&|v| { v[0][61] = Fp::new(128); v[1][61] = Fp::new(128) }), 4),
            ("orders at different public ticks", mutate(&|v| v[1][61] = Fp::new(6)), 4),
            ("a parameter vector of the wrong length", mutate(&|v| { v[1].pop(); }), 4),
            ("a 35-bit volume", good.clone(), 1 << 34),
        ];
        for (what, orders, volume) in cases {
            assert!(pin(&orders, volume).is_none(), "{what}");
        }
        // Accepted boundaries: no trade at tick 64, the largest public tick and note, the
        // largest volume.
        let at = |tick: u64, note: u64| vec![order_params([7, 9], 0, [Fp::new(3); seal::DIGEST_LIMBS], note, tick)];
        assert!(pin(&at(64, 0), 0).is_some());
        assert!(pin(&at(127, u64::MAX), (1 << 34) - 1).is_some());
        // The order count (`2^18` would let a 34-bit running sum wrap), on well-formed vectors.
        let one = ok(0);
        let wf = crate::tape_loader::batch_stmt_wf::<&[Fp]>;
        assert!(wf(&vec![&one[..]; (1 << 18) - 1], 0));
        assert!(!wf(&vec![&one[..]; 1 << 18], 0));
    }
    /// Falsifiers of the placed templates: the interface outputs of an order and the inlined note
    /// bits are rows of the batch tape. Forging any of the nine output wires of an order is
    /// rejected (its output row, and for the outputs read downstream also the next template's
    /// rows, see it), and so is stating a note one bit off (a low bit, the top of the inlined 39,
    /// and a high bit carried by the note's top parameter): the seal does not hash the note, so
    /// only the key rows, with their inlined note bits, reject it.
    #[test]
    fn order_outputs_and_note_bits_bind() {
        let mut rng = XofRng::from_seed([99; 32]);
        let (m, _, ps) = fixture(&[(true, 3, 4), (true, 2, 2), (false, 1, 5)], &mut rng);
        let cand = evaluate([7, 9], ps.each_ref(), &mut rng).unwrap();
        let w: Vec<u64> = cand.witness.iter().copied().map(open).collect();
        let rel = BatchRelation { manifest: &m, batch: &cand.public };
        let base = PinnedFba(&rel).fill_clear(&w).unwrap();
        assert!(crate::proof::satisfied_base(&PinnedFba(&rel), base.clone()));
        // Also verify expanded 12-round Keccak-p[1600, 12] seal R1CS accepts honest and rejects tampered digest.
        let mut expanded = crate::proof::Tape::new();
        PinnedFba(&rel).build_tape(&mut expanded);
        expanded.expand_seals();
        assert!(expanded.seals.is_empty() && !expanded.invalid);
        assert!(expanded.complete_clear(base.clone()).is_ok());
        let mut bad_m = m.clone();
        bad_m[0].order[0] ^= 1;
        let bad_rel = BatchRelation { manifest: &bad_m, batch: &cand.public };
        let mut bad_expanded = crate::proof::Tape::new();
        PinnedFba(&bad_rel).build_tape(&mut bad_expanded);
        bad_expanded.expand_seals();
        assert!(bad_expanded.complete_clear(base.clone()).is_err());
        // Head: six bits of `d` and `d`; then 126 + 384 = 510 base wires per order, its nine outputs last.
        for slot in 0..3 {
            for k in 0..9 {
                let mut forged = base.clone();
                forged[7 + 510 * slot + 501 + k] += Fp::ONE;
                assert!(!crate::proof::satisfied_base(&PinnedFba(&rel), forged), "order {slot} output {k}");
            }
        }
        for bit in [0, 16, 31, 38, 39, 63] {
            let mut batch = cand.public.clone();
            batch.notes[1] ^= 1 << bit;
            let rel = BatchRelation { manifest: &m, batch: &batch };
            assert!(!crate::proof::satisfied(&PinnedFba(&rel), &w), "note bit {bit}");
        }
    }
    /// Falsifier of the marginal ranking (`FbaBatchSound.Ranked`): two sells at the reference tick
    /// share a short side. Moving the shortfall from the later slot to the earlier one keeps
    /// every other check (the fills are within the quantities, both sides fill the volume, the
    /// notes follow the fills), so only the ranking rows (a marginal order after a short marginal
    /// order on its side is unfilled) reject it.
    #[test]
    fn marginal_ranking_binds_on_the_composed_tape() {
        let mut rng = XofRng::from_seed([21; 32]);
        let (m, _, ps) = fixture(&[(true, 1, 3), (false, 1, 2), (false, 1, 2)], &mut rng);
        let cand = evaluate([7, 9], ps.each_ref(), &mut rng).unwrap();
        assert_eq!(cand.public.outcome, Outcome { tick: 1, volume: 3 });
        let w: Vec<u64> = cand.witness.iter().copied().map(open).collect();
        assert_eq!(w[0], 1, "both sells are marginal");
        let fill = |w: &[u64], i: usize| w[1 + i * (WORDS + 1) + WORDS];
        assert_eq!([fill(&w, 0), fill(&w, 1), fill(&w, 2)], [3, 2, 1]);
        let rel = BatchRelation { manifest: &m, batch: &cand.public };
        assert!(crate::proof::satisfied(&PinnedFba(&rel), &w));
        let mut forged = w.clone();
        let mut batch = cand.public.clone();
        for (i, f) in [(1usize, 1u64), (2, 2)] {
            let base = 1 + i * (WORDS + 1);
            forged[base + WORDS] = f;
            batch.notes[i] = forged[base + 1] ^ (forged[base] << 16) ^ f;
        }
        let rel = BatchRelation { manifest: &m, batch: &batch };
        assert_ne!(rel.residual(&mut Clear, &forged), 0);
        assert!(!crate::proof::satisfied(&PinnedFba(&rel), &forged));
    }
    /// Falsifier of `OrderOk`'s empty quantity (`qty = 0 → packed = 0`): an order sealed with a zero
    /// quantity but a nonzero tick is refused, while the same book with the zero word is accepted.
    #[test]
    fn empty_quantity_word_binds_on_the_composed_tape() {
        let mut rng = XofRng::from_seed([22; 32]);
        let run = |packed: u64, rng: &mut XofRng| {
            let row = [packed, rng.next_u64(), 0, 0, 0, 0];
            let manifest = vec![Manifest {
                order: hash_words(&order_words::<Clear>([1, 2], 0, &row)),
                packets: [[0; 50]; 3],
            }];
            let mut witness = vec![0u64];
            witness.extend(row);
            witness.push(0);
            let batch = PublicBatch {
                epoch: [1, 2],
                input_root: admission_root(&manifest),
                outcome: Outcome { tick: K as u8, volume: 0 },
                notes: vec![row[1] ^ (row[0] << 16)],
            };
            let rel = BatchRelation { manifest: &manifest, batch: &batch };
            (rel.residual(&mut Clear, &witness), crate::proof::satisfied(&PinnedFba(&rel), &witness))
        };
        assert_eq!(run(0, &mut rng), (0, true));
        let (bad, ok) = run(5 << 16, &mut rng);
        assert_ne!(bad, 0);
        assert!(!ok);
    }
    #[test]
    fn every_forged_clearing_of_a_crossed_book_is_rejected() {
        // On a crossed 3-order book (two buys, one sell), every clearing `(tick in {1..4, 64},
        // buy fills f0 <= 4, f1 <= 2, sell fill f0 + f1 <= 5)` is tried against the composed tape
        // with every reference tick `d in 0..=4` (53 tuples): only the canonical one is accepted.
        // The side fills are equal by construction, so this does not exercise the filled = volume
        // rows; `order_outputs_and_note_bits_bind` forges the filled outputs directly.
        let mut rng = XofRng::from_seed([99; 32]);
        let orders = [(true, 3u8, 4u16), (true, 2, 2), (false, 1, 5)];
        let (m, _, ps) = fixture(&orders, &mut rng);
        let cand = evaluate([7, 9], ps.each_ref(), &mut rng).unwrap();
        let honest_w: Vec<u64> = cand.witness.iter().copied().map(open).collect();
        let mut accepted = 0usize;
        let mut forged_feasible_rejected = 0usize;
        for tick in [1u8, 2, 3, 4, 64] {
            for f0 in 0..=4u64 {
                for f1 in 0..=2u64 {
                    let f2 = f0 + f1;
                    if f2 > 5 {
                        continue;
                    }
                    let vol = f2;
                    if (vol == 0) != (tick == 64) {
                        continue;
                    }
                    let mut batch = cand.public.clone();
                    batch.outcome = Outcome { tick, volume: vol };
                    let mut any_accepted_for_tuple = false;
                    for d in 0..=4u64 {
                        let mut w = honest_w.clone();
                        w[0] = d;
                        for (i, fill) in [f0, f1, f2].into_iter().enumerate() {
                            let base = 1 + i * (WORDS + 1);
                            w[base + WORDS] = fill;
                            batch.notes[i] = w[base + 1] ^ (w[base] << 16) ^ fill;
                        }
                        let rel = BatchRelation { manifest: &m, batch: &batch };
                        if crate::proof::satisfied(&PinnedFba(&rel), &w) {
                            any_accepted_for_tuple = true;
                        }
                    }
                    if any_accepted_for_tuple {
                        accepted += 1;
                        assert_eq!((tick, vol, f0, f1), (1, 5, 4, 1));
                    } else if vol > 0 {
                        forged_feasible_rejected += 1;
                    }
                }
            }
        }
        assert_eq!(accepted, 1, "unique canonical clearing accepted");
        assert!(forged_feasible_rejected > 50);
    }
}

#[cfg(all(test, unix))]
mod isolated_roles {
    use super::*;
    use crate::committee::UnixRing;
    use std::fs::{self, File};
    use std::io::{BufReader, BufWriter, Write};
    use std::os::unix::{
        fs::DirBuilderExt,
        net::{UnixListener, UnixStream},
    };
    use std::path::{Path, PathBuf};
    use std::process::{Command, Stdio};
    use std::time::{Duration, Instant};

    const EPOCH: Epoch = [91, 3];
    const MODE: &str = "DSIG_DARK_ROLE_TEST";
    // Under slow-loop CI load with debug assertions, local WHIR R0 commitments and seal expansion
    // between ring exchanges can exceed 30s (observed ~203s total worker wall time on forge),
    // tripping a 30s SO_RCVTIMEO into a spurious `Error::Channel`.
    const SOCKET_TIMEOUT: Duration = Duration::from_secs(300);
    struct Scratch(PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) {
            for i in 0..3 {
                let _ = fs::remove_file(self.0.join(format!("peer-{i}")));
            }
            let _ = fs::remove_file(self.0.join("proof"));
            let _ = fs::remove_dir(&self.0);
        }
    }
    fn worker(i: usize, dir: &Path) {
        let listener = UnixListener::bind(dir.join(format!("peer-{i}"))).unwrap();
        let start = Instant::now();
        let next = loop {
            match UnixStream::connect(dir.join(format!("peer-{}", (i + 1) % 3))) {
                Ok(stream) => break stream,
                Err(_) if start.elapsed() < SOCKET_TIMEOUT => {
                    std::thread::sleep(Duration::from_millis(5))
                }
                Err(e) => panic!("peer setup failed: {e}"),
            }
        };
        let previous = listener.accept().unwrap().0;
        for socket in [&previous, &next] {
            socket
                .set_read_timeout(Some(SOCKET_TIMEOUT))
                .unwrap();
            socket
                .set_write_timeout(Some(SOCKET_TIMEOUT))
                .unwrap();
        }
        let mut role = Role::new(i, UnixRing::new(i, previous, next).unwrap()).unwrap();
        let mut own = Custodian::new(i).unwrap();
        let mut peer = Custodian::new((i + 1) % 3).unwrap();
        let mut m = Vec::new();
        let mut input = std::io::stdin().lock();
        for _ in 0..2 {
            let root = Manifest {
                order: proof::take(&mut input).unwrap(),
                packets: [
                    proof::take(&mut input).unwrap(),
                    proof::take(&mut input).unwrap(),
                    proof::take(&mut input).unwrap(),
                ],
            };
            own.ingest(EPOCH, &root, Packet::read_from(&mut input).unwrap())
                .unwrap();
            peer.ingest(EPOCH, &root, Packet::read_from(&mut input).unwrap())
                .unwrap();
            m.push(root);
        }
        let candidate = evaluate_role(EPOCH, &own, &peer, &mut role).unwrap();
        let proof = prove_role(&m, &candidate, &mut role).unwrap();
        verify(EPOCH, &m, &candidate.public, &proof).unwrap();
        if i == 0 {
            let mut out = BufWriter::new(File::create(dir.join("proof")).unwrap());
            out.write_all(&[candidate.public.outcome.tick]).unwrap();
            out.write_all(&candidate.public.outcome.volume.to_le_bytes())
                .unwrap();
            for note in candidate.public.notes {
                out.write_all(&note.to_le_bytes()).unwrap();
            }
            proof.write_to(&mut out).unwrap();
            out.flush().unwrap();
        }
    }
    #[test]
    fn public_proof_from_three_independent_socket_roles() {
        if let Ok(role) = std::env::var(MODE) {
            worker(
                role.parse().unwrap(),
                Path::new(&std::env::var("DSIG_DARK_SOCKET_DIR").unwrap()),
            );
            return;
        }
        let dir = PathBuf::from(format!(".dark-role-test-{}", std::process::id()));
        fs::DirBuilder::new().mode(0o700).create(&dir).unwrap();
        let scratch = Scratch(dir);
        let mut children: Vec<_> = (0..3)
            .map(|i| {
                let mut cmd = Command::new(std::env::current_exe().unwrap());
                cmd.args([
                    "--exact",
                    "dark_fba::isolated_roles::public_proof_from_three_independent_socket_roles",
                ])
                .env(MODE, i.to_string())
                .env("DSIG_DARK_SOCKET_DIR", &scratch.0);
                if std::env::var_os("RAYON_NUM_THREADS").is_none() {
                    cmd.env("RAYON_NUM_THREADS", "2");
                }
                cmd.stdin(Stdio::piped())
                    .stdout(Stdio::piped())
                    .stderr(Stdio::piped())
                    .spawn()
                    .unwrap()
            })
            .collect();
        let mut rng = XofRng::from_os().unwrap();
        let mut manifest = Vec::new();
        let mut keys = Vec::new();
        for (slot, buy) in [true, false].into_iter().enumerate() {
            let (m, packets, key) = submit(
                EPOCH,
                slot,
                Order {
                    buy,
                    tick: if buy { 4 } else { 2 },
                    quantity: 2,
                },
                &mut rng,
            )
            .unwrap();
            for (i, child) in children.iter_mut().enumerate() {
                let dst = child.stdin.as_mut().unwrap();
                dst.write_all(&m.order).unwrap();
                for h in m.packets {
                    dst.write_all(&h).unwrap();
                }
                packets[i].write_to(dst).unwrap();
                packets[(i + 1) % 3].write_to(dst).unwrap();
            }
            manifest.push(m);
            keys.push(key);
        }
        for child in &mut children {
            drop(child.stdin.take());
        }
        let outputs: Vec<_> = std::thread::scope(|s| {
            let handles: Vec<_> = children
                .into_iter()
                .map(|child| s.spawn(move || child.wait_with_output().unwrap()))
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for (i, result) in outputs.into_iter().enumerate() {
            assert!(
                result.status.success(),
                "role {i} failed ({:?}): {} {}",
                result.status.code(),
                String::from_utf8_lossy(&result.stdout),
                String::from_utf8_lossy(&result.stderr)
            );
        }
        let mut reader = BufReader::new(File::open(scratch.0.join("proof")).unwrap());
        let [tick] = proof::take(&mut reader).unwrap();
        let volume = u64::from_le_bytes(proof::take(&mut reader).unwrap());
        let notes = (0..2)
            .map(|_| u64::from_le_bytes(proof::take(&mut reader).unwrap()))
            .collect();
        let batch = PublicBatch {
            input_root: admission_root(&manifest),
            epoch: EPOCH,
            outcome: Outcome { tick, volume },
            notes,
        };
        verify_encoded(EPOCH, &manifest, &batch, &mut reader).unwrap();
        assert_eq!(batch.outcome, Outcome { tick: 2, volume: 2 });
        for (key, note) in keys.iter().zip(batch.notes) {
            assert_eq!(key.open(note).1, 2);
        }
    }

    #[test]
    fn active_tamper_in_collaborative_prover_aborts_before_producing_proof() {
        use crate::committee::TamperRing;
        use std::os::unix::net::UnixStream;
        use std::thread;

        let mut rng = XofRng::from_seed([0x9A; 32]);
        let mut manifest = Vec::new();
        let mut packets_by_party: [Vec<(Packet, Packet)>; 3] = [Vec::new(), Vec::new(), Vec::new()];
        for (slot, buy) in [true, false].into_iter().enumerate() {
            let (m, packets, _) = submit(
                EPOCH,
                slot,
                Order {
                    buy,
                    tick: if buy { 4 } else { 2 },
                    quantity: 2,
                },
                &mut rng,
            )
            .unwrap();
            for p in 0..3 {
                packets_by_party[p].push((packets[p].clone(), packets[(p + 1) % 3].clone()));
            }
            manifest.push(m);
        }

        let run_prover = |flip_offset_in_prove: Option<usize>| -> [Result<(PublicBatch, BatchProof, usize), Error>; 3] {
            let (s0_next, s1_prev) = UnixStream::pair().unwrap();
            let (s1_next, s2_prev) = UnixStream::pair().unwrap();
            let (s2_next, s0_prev) = UnixStream::pair().unwrap();
            let rings = [
                TamperRing::new(UnixRing::new(0, s0_prev, s0_next).unwrap(), None),
                TamperRing::new(UnixRing::new(1, s1_prev, s1_next).unwrap(), None),
                TamperRing::new(UnixRing::new(2, s2_prev, s2_next).unwrap(), None),
            ];
            let handles: Vec<_> = rings
                .into_iter()
                .zip(packets_by_party.clone())
                .enumerate()
                .map(|(i, (ring, pkts))| {
                    let m = manifest.clone();
                    thread::spawn(move || {
                        let mut role = Role::new(i, ring)?;
                        let mut own = Custodian::new(i)?;
                        let mut peer = Custodian::new((i + 1) % 3)?;
                        for (root, (p_own, p_peer)) in m.iter().zip(pkts) {
                            own.ingest(EPOCH, root, p_own)?;
                            peer.ingest(EPOCH, root, p_peer)?;
                        }
                        let candidate = evaluate_role(EPOCH, &own, &peer, &mut role)?;
                        let start_rotates = role.links_mut().rotates;
                        if i == 0
                            && let Some(off) = flip_offset_in_prove
                        {
                            role.links_mut().flip_on_rotate = Some((start_rotates + off, 0));
                        }
                        let proof = prove_role(&m, &candidate, &mut role)?;
                        let prove_rotates = role.links_mut().rotates - start_rotates;
                        Ok((candidate.public, proof, prove_rotates))
                    })
                })
                .collect();
            let mut out: Vec<_> = handles.into_iter().map(|h| h.join().unwrap()).collect();
            let r2 = out.pop().unwrap();
            let r1 = out.pop().unwrap();
            let r0 = out.pop().unwrap();
            [r0, r1, r2]
        };

        let honest = run_prover(None);
        let (ref pub_batch, ref honest_proof, prove_rotates) = *honest[0].as_ref().unwrap();
        verify(EPOCH, &manifest, pub_batch, honest_proof).unwrap();
        assert!(prove_rotates >= 8, "expected multiple prove_role rotates, got {prove_rotates}");

        // Active 1-bit tamper by custodian 0 at five points spanning witness completion (`Checked`),
        // `tree0`, `sc1` verified Ext5 dot-products, and `sc2` / WHIR openings must abort every
        // custodian with `Error::Deviation`.
        let probes = [
            0,
            prove_rotates / 4,
            prove_rotates / 2,
            (3 * prove_rotates) / 4,
            prove_rotates - 1,
        ];
        for off in probes {
            let res = run_prover(Some(off));
            for (p, r) in res.iter().enumerate() {
                assert_eq!(
                    r.as_ref().err(),
                    Some(&Error::Deviation),
                    "party {p} failed to abort with Deviation at prove_role rotate offset {off}/{prove_rotates}"
                );
            }
        }
    }
}
