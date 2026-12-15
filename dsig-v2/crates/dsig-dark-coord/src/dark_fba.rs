//! Single-good, bounded integer auction. Tick and volume follow ties-low
//! maximum volume. Allocation maximizes surplus and ranks marginal orders by
//! frozen slot. The canonical LP price is private and may differ from the tick.
use crate::active::Checked;
use crate::circuit::{Bits, Circuit, Clear, RandTape, Replicated, Shares, share_word};
use crate::committee::{Channels, Physical, Role};
use crate::proof::{self, Relation};
use crate::seal;
use crate::tape_loader::{PinnedBatch, PinnedFba};
use crate::witness::Fill;
use crate::{Digest, Error, Proof};
use dsig_certs::lrat_farkas::Inequality;
use dsig_field::{Ext5, Fp, Transcript, fp::P, keccak::hash_leaf, rng::XofRng};
use sha2::{Digest as Sha2Digest, Sha256};
use std::array;

pub mod funded;

pub const K: usize = 64;
pub const MAX_SLOTS: usize = 65535;
/// Wire state size in bytes for the on-chain Solana SBF verifier (`dreggference-darkfba`).
pub const DREGGFERENCE_FBA_STATE_SIZE: usize = 77;
/// Maximum batch size accepted by the on-chain Solana SBF verifier (`dreggference-darkfba`).
pub const DREGGFERENCE_FBA_MAX_ORDERS: usize = 2000;
/// SHA-256 domain tag for the frozen salted order-book commitment (`dreggference-darkfba`).
pub const DREGGFERENCE_FBA_BOOK_DOMAIN: &[u8] = b"dreggference/fba/book/v1";
/// SHA-256 domain tag for the settled fills commitment (`dreggference-darkfba`).
pub const DREGGFERENCE_FBA_FILL_DOMAIN: &[u8] = b"dreggference/fba/fills/v1";
/// 4-byte account-state magic header (`dreggference-darkfba`).
pub const DREGGFERENCE_FBA_MAGIC: &[u8] = b"FBA1";
/// Sentinel payment tick emitted when cleared volume is zero (`K = 64`).
pub const DREGGFERENCE_FBA_EMPTY_TICK: u8 = K as u8;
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

    /// Encode this order into the exact 3-byte little-endian wire layout verified by
    /// `dreggference-darkfba` (`[qty_lo, qty_hi, (tick & 63) | (buy << 6)]`).
    pub fn to_wire_bytes(self) -> Result<[u8; 3], Error> {
        let packed = self.pack()?;
        let le = packed.to_le_bytes();
        Ok([le[0], le[1], le[2]])
    }

    /// Decode a 3-byte wire order from `dreggference-darkfba` format, rejecting invalid
    /// side bits or non-canonical zero-quantity padding.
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
    /// First tick achieving `volume` (`DREGGFERENCE_FBA_EMPTY_TICK` if `volume == 0`).
    pub first_best: u8,
    /// First tick whose cumulative supply covers the demand strictly above it: the LP dual
    /// (`DREGGFERENCE_FBA_EMPTY_TICK` if none).
    pub first_cross: u8,
}

/// Scan a bid/ask histogram once, low tick to high.
pub fn scan_histogram(bids: &[u32; K], asks: &[u32; K]) -> HistogramScan {
    let mut demand: u64 = bids.iter().map(|&q| u64::from(q)).sum();
    let mut supply = 0u64;
    let mut scan = HistogramScan {
        volume: 0,
        first_best: DREGGFERENCE_FBA_EMPTY_TICK,
        first_cross: DREGGFERENCE_FBA_EMPTY_TICK,
    };
    for t in 0..K {
        supply += u64::from(asks[t]);
        let vol = supply.min(demand);
        if vol > scan.volume {
            scan.volume = vol;
            scan.first_best = t as u8;
        }
        demand -= u64::from(bids[t]);
        if scan.first_cross == DREGGFERENCE_FBA_EMPTY_TICK && supply >= demand {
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

// ============================================================================
// Single-process Ext5 active-MAC reference for sealed Dark FBA
// & Byte-Exact `dreggference-darkfba` Farkas Clearing Certificate
// ============================================================================

const DARK_FBA_CERT_MAGIC: &[u8; 4] = b"DFB1";
const VOLUME_BITS: usize = 28;
const TRIPLE_CHUNK: usize = 16_384;

/// Errors from the `Ext5` Dark FBA reference simulator and Farkas
/// clearing certificate verifier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DarkFbaError {
    /// Fresh clearing-session randomness was unavailable.
    Entropy,
    InvalidBatchSize,
    InvalidOrder { slot: usize },
    InvalidPrice { price: u8, dual: u8 },
    FillExceedsQuantity { slot: usize, fill: u16, quantity: u16 },
    UnbalancedFills { buy_filled: u32, sell_filled: u32 },
    IndividualRationalityViolation { slot: usize },
    ComplementarySlacknessViolation { slot: usize },
    MarginalPriorityViolation { slot: usize },
    NonOptimalClearing {
        claimed_price: u8,
        claimed_dual: u8,
        claimed_volume: u32,
    },
    SurplusDualityGap { realized: u64, dual_bound: u64 },
    BookRootMismatch,
    FillRootMismatch,
    FarkasLockFailed,
    Encoding,
    /// An integrity check failed. The simulator has no authenticated dispute transcript.
    AuthenticationFailed { phase: TamperPhase },
}

/// Simulator phase in which an integrity check failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TamperPhase {
    AdmissionShare,
    SpdzMacCheck,
    BeaverTripleSacrifice,
    ClearingReveal,
}

/// Compute the exact `dreggference-darkfba` frozen salted book SHA-256 commitment:
/// `SHA256("dreggference/fba/book/v1" || batch_address || (n as u16).to_le_bytes() || salt || packed_orders)`.
pub fn compute_book_root(
    batch_address: &[u8; 32],
    n: u16,
    salt: &[u8; 32],
    packed_orders: &[u8],
) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(DREGGFERENCE_FBA_BOOK_DOMAIN);
    h.update(batch_address);
    h.update(n.to_le_bytes());
    h.update(salt);
    h.update(packed_orders);
    h.finalize().into()
}

/// Compute the exact `dreggference-darkfba` settled fills SHA-256 commitment:
/// `SHA256("dreggference/fba/fills/v1" || batch_address || book_root || price || dual || volume_le || packed_fills)`.
pub fn compute_fill_root(
    batch_address: &[u8; 32],
    book_root: &[u8; 32],
    price: u8,
    dual: u8,
    volume: u32,
    packed_fills: &[u8],
) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(DREGGFERENCE_FBA_FILL_DOMAIN);
    h.update(batch_address);
    h.update(book_root);
    h.update([price, dual]);
    h.update(volume.to_le_bytes());
    h.update(packed_fills);
    h.finalize().into()
}

/// Compact primal-dual / Farkas optimality certificate for a uniform-price Frequent Batch
/// Auction (`N = 1..=2000`). Wire encodings match `dreggference-darkfba` byte-for-byte.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DarkFbaClearingCert {
    /// Solana batch state account address bound into `book_root` and `fill_root`.
    pub batch_address: [u8; 32],
    /// 32-byte salt prepended to the frozen order book before committing `book_root`.
    pub salt: [u8; 32],
    /// Frozen limit orders in admission order (3 bytes per order on the wire).
    pub orders: Vec<Order>,
    /// Cleared fill quantities `f_i in [0, Q_i]` in admission order (2 bytes per order).
    pub fills: Vec<u16>,
    /// Uniform payment tick `p*` (lowest maximum-volume tick, or `64` when `volume == 0`).
    pub price: u8,
    /// Canonical Farkas / LP dual price `d* in 0..64` (first tick where cumulative supply
    /// covers strictly higher demand). Compresses the `2N`-vector of box multipliers into 1 byte.
    pub dual: u8,
    /// Exact cleared volume `V* = sum_{buy} f_i = sum_{sell} f_i = max_t min(supply(t), demand(t))`.
    pub volume: u32,
    /// Exact realized trade surplus `sum_{buy} tick_i * f_i - sum_{sell} tick_i * f_i`, equal to
    /// the closed-form Farkas dual upper bound `sum_i lambda_i(d*) * Q_i`.
    pub surplus: u64,
    /// `SHA-256` book commitment matching `dreggference-darkfba::BOOK_DOMAIN`.
    pub book_root: [u8; 32],
    /// `SHA-256` settled fills commitment matching `dreggference-darkfba::FILL_DOMAIN`.
    pub fill_root: [u8; 32],
}

impl DarkFbaClearingCert {
    /// Non-negative dual upper-bound multiplier `lambda_i >= 0` for `f_i <= Q_i` at dual `d`.
    #[inline]
    pub fn dual_lambda(dual: u8, order: Order) -> u64 {
        if order.buy {
            u64::from(order.tick.saturating_sub(dual))
        } else {
            u64::from(dual.saturating_sub(order.tick))
        }
    }

    /// Non-negative dual lower-bound multiplier `mu_i >= 0` for `-f_i <= 0` at dual `d`.
    #[inline]
    pub fn dual_mu(dual: u8, order: Order) -> u64 {
        if order.buy {
            u64::from(dual.saturating_sub(order.tick))
        } else {
            u64::from(order.tick.saturating_sub(dual))
        }
    }

    /// Dual LP upper bound `D(d) = sum_i lambda_i(d) * Q_i`.
    pub fn dual_upper_bound(dual: u8, orders: &[Order]) -> u64 {
        orders
            .iter()
            .map(|&o| Self::dual_lambda(dual, o) * u64::from(o.quantity))
            .sum()
    }

    /// Realized signed primal surplus `sum_{buy} tick_i * f_i - sum_{sell} tick_i * f_i`.
    pub fn realized_surplus(orders: &[Order], fills: &[u16]) -> i128 {
        orders
            .iter()
            .zip(fills)
            .map(|(o, &f)| {
                let term = i128::from(o.tick) * i128::from(f);
                if o.buy { term } else { -term }
            })
            .sum()
    }

    /// Construct and self-verify a `DarkFbaClearingCert` from cleared batch data.
    pub fn from_cleared_book(
        batch_address: [u8; 32],
        salt: [u8; 32],
        orders: Vec<Order>,
        fills: Vec<u16>,
        price: u8,
        dual: u8,
        volume: u32,
    ) -> Result<Self, DarkFbaError> {
        let n = orders.len();
        if n == 0 || n > DREGGFERENCE_FBA_MAX_ORDERS || fills.len() != n {
            return Err(DarkFbaError::InvalidBatchSize);
        }
        let mut packed_orders = Vec::with_capacity(3 * n);
        for (slot, &o) in orders.iter().enumerate() {
            let b = o
                .to_wire_bytes()
                .map_err(|_| DarkFbaError::InvalidOrder { slot })?;
            packed_orders.extend_from_slice(&b);
        }
        let mut packed_fills = Vec::with_capacity(2 * n);
        for &f in &fills {
            packed_fills.extend_from_slice(&f.to_le_bytes());
        }
        let book_root = compute_book_root(&batch_address, n as u16, &salt, &packed_orders);
        let fill_root = compute_fill_root(
            &batch_address,
            &book_root,
            price,
            dual,
            volume,
            &packed_fills,
        );
        let realized = Self::realized_surplus(&orders, &fills);
        let surplus = u64::try_from(realized).map_err(|_| DarkFbaError::SurplusDualityGap {
            realized: 0,
            dual_bound: Self::dual_upper_bound(dual, &orders),
        })?;
        let cert = Self {
            batch_address,
            salt,
            orders,
            fills,
            price,
            dual,
            volume,
            surplus,
            book_root,
            fill_root,
        };
        cert.verify()?;
        Ok(cert)
    }

    /// Verify all primal-dual / Farkas optimality, individual rationality, volume conservation,
    /// marginal slot-priority, and SHA-256 wire commitment invariants.
    pub fn verify(&self) -> Result<(), DarkFbaError> {
        let n = self.orders.len();
        if n == 0 || n > DREGGFERENCE_FBA_MAX_ORDERS || self.fills.len() != n {
            return Err(DarkFbaError::InvalidBatchSize);
        }
        if self.price > DREGGFERENCE_FBA_EMPTY_TICK || self.dual >= DREGGFERENCE_FBA_EMPTY_TICK {
            return Err(DarkFbaError::InvalidPrice {
                price: self.price,
                dual: self.dual,
            });
        }

        let mut filled = [0u32; 2];
        let mut marginal_closed = [false; 2];
        let mut packed_orders = Vec::with_capacity(3 * n);
        let mut packed_fills = Vec::with_capacity(2 * n);

        for (slot, (&order, &fill)) in self.orders.iter().zip(&self.fills).enumerate() {
            let wire = order
                .to_wire_bytes()
                .map_err(|_| DarkFbaError::InvalidOrder { slot })?;
            packed_orders.extend_from_slice(&wire);
            packed_fills.extend_from_slice(&fill.to_le_bytes());
            if fill > order.quantity {
                return Err(DarkFbaError::FillExceedsQuantity {
                    slot,
                    fill,
                    quantity: order.quantity,
                });
            }
            let side = usize::from(order.buy);
            filled[side] += u32::from(fill);

            // (ii) Individual rationality at uniform clearing price `p*`.
            if fill != 0
                && (self.price == DREGGFERENCE_FBA_EMPTY_TICK
                    || (order.buy && order.tick < self.price)
                    || (!order.buy && order.tick > self.price))
            {
                return Err(DarkFbaError::IndividualRationalityViolation { slot });
            }

            // (iii) Complementary slackness at Farkas dual `d*` + marginal slot-priority.
            if order.tick == self.dual {
                if marginal_closed[side] && fill != 0 {
                    return Err(DarkFbaError::MarginalPriorityViolation { slot });
                }
                marginal_closed[side] |= fill < order.quantity;
            } else {
                let expected = if (order.tick > self.dual) == order.buy {
                    order.quantity
                } else {
                    0
                };
                if fill != expected {
                    return Err(DarkFbaError::ComplementarySlacknessViolation { slot });
                }
            }
        }

        // (i) Exact volume conservation: sum buy_fills == sum sell_fills.
        if filled[0] != filled[1] {
            return Err(DarkFbaError::UnbalancedFills {
                buy_filled: filled[1],
                sell_filled: filled[0],
            });
        }

        // Clearing tick & volume optimality (ties-low max volume, lowest dual crossing).
        let (bids, asks) = histogram(&self.orders);
        let scan = scan_histogram(&bids, &asks);
        if scan.first_best != self.price
            || scan.first_cross != self.dual
            || scan.volume != u64::from(filled[0])
            || scan.volume != u64::from(self.volume)
        {
            return Err(DarkFbaError::NonOptimalClearing {
                claimed_price: self.price,
                claimed_dual: self.dual,
                claimed_volume: self.volume,
            });
        }

        // Exact strong duality: realized primal surplus == closed-form Farkas dual bound.
        let dual_bound = Self::dual_upper_bound(self.dual, &self.orders);
        let realized_signed = Self::realized_surplus(&self.orders, &self.fills);
        let realized = u64::try_from(realized_signed).map_err(|_| DarkFbaError::SurplusDualityGap {
            realized: 0,
            dual_bound,
        })?;
        if realized != dual_bound || realized != self.surplus {
            return Err(DarkFbaError::SurplusDualityGap {
                realized,
                dual_bound,
            });
        }

        let expected_book = compute_book_root(
            &self.batch_address,
            n as u16,
            &self.salt,
            &packed_orders,
        );
        if expected_book != self.book_root {
            return Err(DarkFbaError::BookRootMismatch);
        }
        let expected_fill = compute_fill_root(
            &self.batch_address,
            &self.book_root,
            self.price,
            self.dual,
            self.volume,
            &packed_fills,
        );
        if expected_fill != self.fill_root {
            return Err(DarkFbaError::FillRootMismatch);
        }
        Ok(())
    }

    /// Materialize the exact integer Farkas infeasibility proof (`rows`, `multipliers`) showing
    /// that NO rational (or integer) feasible fill vector `f in [0, Q]` with balanced buys/sells
    /// can achieve strictly greater surplus `>= surplus + 1`.
    pub fn farkas_unsat_proof(&self) -> (Vec<Inequality>, Vec<i128>) {
        let n = self.orders.len();
        let mut rows = Vec::with_capacity(2 * n + 3);
        let mut mults = Vec::with_capacity(2 * n + 3);
        // Box upper bounds: f_i <= Q_i with multiplier lambda_i >= 0.
        for (i, &o) in self.orders.iter().enumerate() {
            let mut coeff = vec![0i128; n];
            coeff[i] = 1;
            rows.push(Inequality {
                coeff,
                bound: i128::from(o.quantity),
            });
            mults.push(i128::from(Self::dual_lambda(self.dual, o)));
        }
        // Box lower bounds: -f_i <= 0 with multiplier mu_i >= 0.
        for (i, &o) in self.orders.iter().enumerate() {
            let mut coeff = vec![0i128; n];
            coeff[i] = -1;
            rows.push(Inequality { coeff, bound: 0 });
            mults.push(i128::from(Self::dual_mu(self.dual, o)));
        }
        // Volume conservation: sum_buy f_i - sum_sell f_i <= 0 (multiplier d* >= 0).
        let bal_pos: Vec<i128> = self
            .orders
            .iter()
            .map(|o| if o.buy { 1 } else { -1 })
            .collect();
        let bal_neg: Vec<i128> = bal_pos.iter().map(|&c| -c).collect();
        rows.push(Inequality {
            coeff: bal_pos,
            bound: 0,
        });
        mults.push(i128::from(self.dual));
        rows.push(Inequality {
            coeff: bal_neg,
            bound: 0,
        });
        mults.push(0);
        // Strict-improvement cutoff: -Surplus(f) <= -(surplus + 1) (multiplier 1).
        let neg_surplus: Vec<i128> = self
            .orders
            .iter()
            .map(|o| {
                let t = i128::from(o.tick);
                if o.buy { -t } else { t }
            })
            .collect();
        rows.push(Inequality {
            coeff: neg_surplus,
            bound: -(i128::from(self.surplus) + 1),
        });
        mults.push(1);
        (rows, mults)
    }

    /// Check the same Farkas combination as `farkas_unsat_proof` in one
    /// pass. Every column has just two box terms, one signed balance term
    /// and one signed objective term. Only the upper box and cutoff rows
    /// contribute to the bound. Multipliers are nonnegative by construction.
    pub fn verify_farkas_unsat(&self) -> bool {
        let mut bound = -(i128::from(self.surplus) + 1);
        for &order in &self.orders {
            let lambda = i128::from(Self::dual_lambda(self.dual, order));
            let mu = i128::from(Self::dual_mu(self.dual, order));
            let signed = i128::from(self.dual) - i128::from(order.tick);
            if lambda - mu + (if order.buy { signed } else { -signed }) != 0 {
                return false;
            }
            // Lambda is at most 255 and quantities are u16. Even usize::MAX
            // entries on a 64-bit host fit well inside the i128 accumulator.
            bound += lambda * i128::from(order.quantity);
        }
        bound < 0
    }

    /// Encode the salted book witness bytes (`32 + 3 * N` bytes) expected by `dreggference-darkfba`.
    pub fn encode_book_bytes(&self) -> Result<Vec<u8>, DarkFbaError> {
        let mut out = Vec::with_capacity(32 + 3 * self.orders.len());
        out.extend_from_slice(&self.salt);
        for (slot, &o) in self.orders.iter().enumerate() {
            let wire = o
                .to_wire_bytes()
                .map_err(|_| DarkFbaError::InvalidOrder { slot })?;
            out.extend_from_slice(&wire);
        }
        Ok(out)
    }

    /// Encode the cleared fills bytes (`2 * N` bytes) expected by `dreggference-darkfba`.
    pub fn encode_fills_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(2 * self.fills.len());
        for &f in &self.fills {
            out.extend_from_slice(&f.to_le_bytes());
        }
        out
    }

    /// Build a witness account buffer starting with `offset` zero prefix bytes, followed by
    /// `salt || packed_orders` and (when `staged_fills == true`) `packed_fills`.
    pub fn encode_witness_account(
        &self,
        offset: u32,
        staged_fills: bool,
    ) -> Result<Vec<u8>, DarkFbaError> {
        let book = self.encode_book_bytes()?;
        let fills = if staged_fills {
            self.encode_fills_bytes()
        } else {
            Vec::new()
        };
        let mut out = vec![0u8; offset as usize];
        out.extend_from_slice(&book);
        out.extend_from_slice(&fills);
        Ok(out)
    }

    /// Encode `dreggference-darkfba` instruction `tag = 0` (`init`, 35 bytes).
    pub fn encode_init_ix(&self) -> Result<[u8; 35], DarkFbaError> {
        let n = u16::try_from(self.orders.len()).map_err(|_| DarkFbaError::InvalidBatchSize)?;
        if n == 0 || usize::from(n) > DREGGFERENCE_FBA_MAX_ORDERS {
            return Err(DarkFbaError::InvalidBatchSize);
        }
        let mut out = [0u8; 35];
        out[0] = 0;
        out[1..3].copy_from_slice(&n.to_le_bytes());
        out[3..35].copy_from_slice(&self.book_root);
        Ok(out)
    }

    /// Encode `dreggference-darkfba` instruction `tag = 1` (`settle` with staged fills, 7 bytes).
    pub fn encode_settle_ix_staged(&self, offset: u32) -> [u8; 7] {
        let mut out = [0u8; 7];
        out[0] = 1;
        out[1..5].copy_from_slice(&offset.to_le_bytes());
        out[5] = self.price;
        out[6] = self.dual;
        out
    }

    /// Encode `dreggference-darkfba` instruction `tag = 1` (`settle` with inline fills, `7 + 2 * N` bytes).
    pub fn encode_settle_ix_inline(&self, offset: u32) -> Vec<u8> {
        let mut out = Vec::with_capacity(7 + 2 * self.fills.len());
        out.extend_from_slice(&self.encode_settle_ix_staged(offset));
        for &f in &self.fills {
            out.extend_from_slice(&f.to_le_bytes());
        }
        out
    }

    /// Marginal lots filled at the dual tick `dual`: `(ask_marginal_lots, buy_marginal_lots)`.
    pub fn marginal_lots(&self) -> (u32, u32) {
        let mut ask = 0u32;
        let mut buy = 0u32;
        for (&o, &f) in self.orders.iter().zip(&self.fills) {
            if o.tick == self.dual {
                if o.buy {
                    buy += u32::from(f);
                } else {
                    ask += u32::from(f);
                }
            }
        }
        (ask, buy)
    }

    /// Encode `dreggference-darkfba` instruction `tag = 2` (single-packet book reveal + settle for
    /// `N <= 256`, `43 + 3 * N` bytes = `811 B` at `N = 256`):
    /// `[2, price, dual] || ask_marginal_lots:u32LE || buy_marginal_lots:u32LE || salt[32] || packed_orders[3*N]`.
    pub fn encode_settle_ix_single_packet(&self) -> Result<Vec<u8>, DarkFbaError> {
        if self.orders.is_empty() || self.orders.len() > 256 {
            return Err(DarkFbaError::InvalidBatchSize);
        }
        let (ask_marginal, buy_marginal) = self.marginal_lots();
        let book = self.encode_book_bytes()?;
        let mut out = Vec::with_capacity(11 + book.len());
        out.push(2);
        out.push(self.price);
        out.push(self.dual);
        out.extend_from_slice(&ask_marginal.to_le_bytes());
        out.extend_from_slice(&buy_marginal.to_le_bytes());
        out.extend_from_slice(&book);
        Ok(out)
    }

    /// Compute the exact 77-byte settled batch account state written by `dreggference-darkfba`.
    pub fn expected_settled_state(&self) -> [u8; DREGGFERENCE_FBA_STATE_SIZE] {
        let mut state = [0u8; DREGGFERENCE_FBA_STATE_SIZE];
        state[0..4].copy_from_slice(DREGGFERENCE_FBA_MAGIC);
        state[4..6].copy_from_slice(&(self.orders.len() as u16).to_le_bytes());
        state[6..38].copy_from_slice(&self.book_root);
        state[38] = 1;
        state[39] = self.price;
        state[40] = self.dual;
        state[41..45].copy_from_slice(&self.volume.to_le_bytes());
        state[45..77].copy_from_slice(&self.fill_root);
        state
    }

    /// Compact archival binary encoding (`148 + 5 * N` bytes).
    pub fn to_bytes(&self) -> Result<Vec<u8>, DarkFbaError> {
        let n = u16::try_from(self.orders.len()).map_err(|_| DarkFbaError::InvalidBatchSize)?;
        let mut out = Vec::with_capacity(148 + 5 * self.orders.len());
        out.extend_from_slice(DARK_FBA_CERT_MAGIC);
        out.extend_from_slice(&self.batch_address);
        out.extend_from_slice(&self.salt);
        out.extend_from_slice(&n.to_le_bytes());
        out.push(self.price);
        out.push(self.dual);
        out.extend_from_slice(&self.volume.to_le_bytes());
        out.extend_from_slice(&self.surplus.to_le_bytes());
        out.extend_from_slice(&self.book_root);
        out.extend_from_slice(&self.fill_root);
        for (slot, &o) in self.orders.iter().enumerate() {
            let wire = o
                .to_wire_bytes()
                .map_err(|_| DarkFbaError::InvalidOrder { slot })?;
            out.extend_from_slice(&wire);
        }
        for &f in &self.fills {
            out.extend_from_slice(&f.to_le_bytes());
        }
        Ok(out)
    }

    /// Decode a compact archival `DarkFbaClearingCert` and verify all invariants.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, DarkFbaError> {
        if bytes.len() < 148 || &bytes[0..4] != DARK_FBA_CERT_MAGIC {
            return Err(DarkFbaError::Encoding);
        }
        let mut batch_address = [0u8; 32];
        batch_address.copy_from_slice(&bytes[4..36]);
        let mut salt = [0u8; 32];
        salt.copy_from_slice(&bytes[36..68]);
        let n = u16::from_le_bytes([bytes[68], bytes[69]]) as usize;
        if n == 0 || n > DREGGFERENCE_FBA_MAX_ORDERS || bytes.len() != 148 + 5 * n {
            return Err(DarkFbaError::Encoding);
        }
        let price = bytes[70];
        let dual = bytes[71];
        let volume = u32::from_le_bytes(bytes[72..76].try_into().expect("4 bytes"));
        let surplus = u64::from_le_bytes(bytes[76..84].try_into().expect("8 bytes"));
        let mut book_root = [0u8; 32];
        book_root.copy_from_slice(&bytes[84..116]);
        let mut fill_root = [0u8; 32];
        fill_root.copy_from_slice(&bytes[116..148]);
        let orders_slice = &bytes[148..148 + 3 * n];
        let fills_slice = &bytes[148 + 3 * n..];
        let mut orders = Vec::with_capacity(n);
        for (slot, chunk) in orders_slice.chunks_exact(3).enumerate() {
            let o = Order::from_wire_bytes([chunk[0], chunk[1], chunk[2]])
                .map_err(|_| DarkFbaError::InvalidOrder { slot })?;
            orders.push(o);
        }
        let fills: Vec<u16> = fills_slice
            .chunks_exact(2)
            .map(|c| u16::from_le_bytes([c[0], c[1]]))
            .collect();
        let cert = Self {
            batch_address,
            salt,
            orders,
            fills,
            price,
            dual,
            volume,
            surplus,
            book_root,
            fill_root,
        };
        cert.verify()?;
        Ok(cert)
    }
}

/// One custodian's local replicated view `(own = i, next = (i + 1) % 3)` of an `Fp61` wire
/// authenticated with a `304`-bit `Ext5` SPDZ MAC (`m = alpha * x`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuthFpLocal {
    val_own: Fp,
    val_next: Fp,
    mac_own: Ext5,
    mac_next: Ext5,
}

impl AuthFpLocal {
    const ZERO: Self = Self {
        val_own: Fp::ZERO,
        val_next: Fp::ZERO,
        mac_own: Ext5::ZERO,
        mac_next: Ext5::ZERO,
    };

    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self {
            val_own: self.val_own + rhs.val_own,
            val_next: self.val_next + rhs.val_next,
            mac_own: self.mac_own + rhs.mac_own,
            mac_next: self.mac_next + rhs.mac_next,
        }
    }

    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Self {
            val_own: self.val_own - rhs.val_own,
            val_next: self.val_next - rhs.val_next,
            mac_own: self.mac_own - rhs.mac_own,
            mac_next: self.mac_next - rhs.mac_next,
        }
    }

    #[inline]
    fn scale(self, c: Fp) -> Self {
        Self {
            val_own: self.val_own * c,
            val_next: self.val_next * c,
            mac_own: self.mac_own.mul_base(c),
            mac_next: self.mac_next.mul_base(c),
        }
    }
}

/// Custodian `i`'s replicated share `(alpha_i, alpha_{(i+1)%3})` of the global `304`-bit `Ext5`
/// SPDZ MAC key `alpha = alpha_0 + alpha_1 + alpha_2`. No single custodian ever learns `alpha`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ext5MacKeyLocal {
    alpha_own: Ext5,
    alpha_next: Ext5,
}

/// Custodian `i`'s local sealed share of one submitted order slot (bit-decomposed order fields
/// plus 128-cell one-hot histogram, all authenticated under `Ext5` SPDZ MACs).
#[derive(Clone)]
pub struct Ext5OrderShare {
    qty_bits: [AuthFpLocal; 16],
    tick_bits: [AuthFpLocal; 6],
    buy_bit: AuthFpLocal,
    qty: AuthFpLocal,
    tick: AuthFpLocal,
    cells: Box<[AuthFpLocal; CELLS]>,
    packet_digest: [u8; 32],
}

#[derive(Clone, Copy, Debug)]
struct TripleFault {
    triple_idx: usize,
    delta_val: Fp,
    delta_mac: Ext5,
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OpeningKind {
    Mask,
    SacrificeValues,
    MacError,
    SacrificeError,
}

#[cfg(test)]
#[derive(Clone, Copy, Debug)]
enum ExtraTestFault {
    AdjacentMacCancel { triple_idx: usize, delta: Ext5 },
    SacrificeW(Ext5),
    ChangeOpening(OpeningKind),
    NonCanonicalFp61Bits,
}

/// One simulated custodian view with replicated shares `(i, (i+1)%3)` of the
/// Ext5 MAC key and admitted orders, plus the corresponding pairwise PRG seeds.
#[derive(Clone)]
pub struct Ext5Custodian {
    index: usize,
    epoch: Epoch,
    mac_key: Ext5MacKeyLocal,
    unit: AuthFpLocal,
    orders: Vec<Ext5OrderShare>,
    tape_own_seed: [u8; 32],
    tape_next_seed: [u8; 32],
    triple_fault: Option<TripleFault>,
    #[cfg(test)]
    extra_fault: Option<ExtraTestFault>,
}

impl Ext5Custodian {
    pub fn index(&self) -> usize {
        self.index
    }

    pub fn epoch(&self) -> Epoch {
        self.epoch
    }

    /// Return the per-slot SHA-256 admission packet digest committed by this custodian.
    pub fn packet_digest(&self, slot: usize) -> Option<[u8; 32]> {
        self.orders.get(slot).map(|o| o.packet_digest)
    }

    /// Adversarial helper: tamper with this custodian's `own` `Ext5` MAC share on `orders[slot].qty`.
    pub fn tamper_order_mac(&mut self, slot: usize, delta: Ext5) {
        self.orders[slot].qty.mac_own += delta;
    }

    /// Adversarial helper: tamper with BOTH `own` value and `own` `Ext5` MAC shares on `orders[slot].qty`.
    pub fn tamper_order_value_and_mac(&mut self, slot: usize, delta_val: Fp, delta_mac: Ext5) {
        self.orders[slot].qty.val_own += delta_val;
        self.orders[slot].qty.mac_own += delta_mac;
    }

    /// Adversarial helper: tamper with this custodian's `own` `Ext5` MAC share on a histogram cell.
    pub fn tamper_cell_mac(&mut self, slot: usize, cell: usize, delta: Ext5) {
        self.orders[slot].cells[cell].mac_own += delta;
    }

    /// Adversarial helper: tamper with this custodian's `own` global `Ext5` SPDZ MAC key share.
    pub fn tamper_mac_key(&mut self, delta: Ext5) {
        self.mac_key.alpha_own += delta;
    }

    /// Adversarial helper: instruct this custodian to inject `(delta_val, delta_mac)` during
    /// generation of the `triple_idx`-th Beaver triple in `clear_ext5_fba`.
    pub fn inject_triple_fault(&mut self, triple_idx: usize, delta_val: Fp, delta_mac: Ext5) {
        self.triple_fault = Some(TripleFault {
            triple_idx,
            delta_val,
            delta_mac,
        });
    }

    #[cfg(test)]
    fn inject_adjacent_mac_cancel_fault(&mut self, triple_idx: usize, delta: Ext5) {
        self.extra_fault = Some(ExtraTestFault::AdjacentMacCancel { triple_idx, delta });
    }

    #[cfg(test)]
    fn inject_sacrifice_w_fault(&mut self, delta: Ext5) {
        self.extra_fault = Some(ExtraTestFault::SacrificeW(delta));
    }

    #[cfg(test)]
    fn inject_non_canonical_fp61_bits(&mut self) {
        self.extra_fault = Some(ExtraTestFault::NonCanonicalFp61Bits);
    }
}

/// Statistics returned alongside a verified `DarkFbaClearingCert`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DarkFbaClearStats {
    pub num_orders: usize,
    pub authenticated_muls: usize,
    pub triples_verified: usize,
    pub spdz_mac_openings: usize,
    pub cert_bytes: usize,
    pub settle_ix_staged_bytes: usize,
    pub settle_ix_inline_bytes: usize,
    pub witness_book_bytes: usize,
}

/// Certificate and execution counts from the single-process Ext5 simulator.
#[derive(Clone, Debug)]
pub struct DarkFbaClearOutput {
    pub cert: DarkFbaClearingCert,
    pub stats: DarkFbaClearStats,
}

type AuthWire = [AuthFpLocal; 3];

/// Initialize the three local views, their pairwise PRG seeds, and replicated shares of the
/// Ext5 MAC key `alpha = alpha_0 + alpha_1 + alpha_2`.
pub fn setup_ext5_committee(epoch: Epoch, rng: &mut XofRng) -> [Ext5Custodian; 3] {
    let tape_seeds: [[u8; 32]; 3] = array::from_fn(|_| {
        let mut s = [0u8; 32];
        rng.fill(&mut s);
        s
    });
    let alpha_shares: [Ext5; 3] = array::from_fn(|i| {
        let mut t = RandTape::from_seed(tape_seeds[i]);
        t.ext5()
    });
    let unit_vals = [Fp::ONE, Fp::ZERO, Fp::ZERO];
    array::from_fn(|i| {
        let next = (i + 1) % 3;
        Ext5Custodian {
            index: i,
            epoch,
            mac_key: Ext5MacKeyLocal {
                alpha_own: alpha_shares[i],
                alpha_next: alpha_shares[next],
            },
            unit: AuthFpLocal {
                val_own: unit_vals[i],
                val_next: unit_vals[next],
                mac_own: alpha_shares[i],
                mac_next: alpha_shares[next],
            },
            orders: Vec::new(),
            tape_own_seed: tape_seeds[i],
            tape_next_seed: tape_seeds[next],
            triple_fault: None,
            #[cfg(test)]
            extra_fault: None,
        }
    })
}

/// Authenticate a 3-party replicated `Fp61` value under the custodians' replicated `Ext5` MAC
/// key `alpha` via a single replicated 3PC multiplication round (zero trusted dealer: neither the
/// trader nor any single custodian learns `alpha`).
fn authenticate_replicated_fp(
    keys: &[Ext5MacKeyLocal; 3],
    tapes: &mut [[RandTape; 2]; 3],
    val_shares: [Fp; 3],
) -> AuthWire {
    let mut m_own = [Ext5::ZERO; 3];
    for i in 0..3 {
        let j = (i + 1) % 3;
        let r_own = tapes[i][0].ext5();
        let r_next = tapes[i][1].ext5();
        m_own[i] = keys[i].alpha_own.mul_base(val_shares[i] + val_shares[j])
            + keys[i].alpha_next.mul_base(val_shares[i])
            + (r_own - r_next);
    }
    array::from_fn(|i| {
        let j = (i + 1) % 3;
        AuthFpLocal {
            val_own: val_shares[i],
            val_next: val_shares[j],
            mac_own: m_own[i],
            mac_next: m_own[j],
        }
    })
}

fn split_fp_shares(v: Fp, rng: &mut XofRng) -> [Fp; 3] {
    let s0 = rng.fp();
    let s1 = rng.fp();
    [s0, s1, v - s0 - s1]
}

fn derive_sub_seed(base: &[u8; 32], domain: &[u8], tag: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(domain);
    h.update(base);
    h.update(tag);
    h.finalize().into()
}

fn hash_auth_fp(h: &mut Sha256, w: AuthFpLocal) {
    h.update(w.val_own.to_bytes());
    h.update(w.val_next.to_bytes());
    h.update(w.mac_own.to_bytes());
    h.update(w.mac_next.to_bytes());
}

fn compute_ext5_packet_digest(
    epoch: Epoch,
    slot: usize,
    party: usize,
    qty_bits: &[AuthFpLocal; 16],
    tick_bits: &[AuthFpLocal; 6],
    qty: AuthFpLocal,
    tick: AuthFpLocal,
    buy_bit: AuthFpLocal,
    cells: &[AuthFpLocal; CELLS],
) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"dsig/dark-fba/ext5-packet/v2");
    h.update(epoch[0].to_le_bytes());
    h.update(epoch[1].to_le_bytes());
    h.update((slot as u64).to_le_bytes());
    h.update((party as u64).to_le_bytes());
    for &b in qty_bits {
        hash_auth_fp(&mut h, b);
    }
    for &b in tick_bits {
        hash_auth_fp(&mut h, b);
    }
    for w in [qty, tick, buy_bit] {
        hash_auth_fp(&mut h, w);
    }
    for &c in cells {
        hash_auth_fp(&mut h, c);
    }
    h.finalize().into()
}

/// Submit one sealed limit order to the 3-custodian committee: the trader splits its order bits
/// and 128-cell one-hot histogram into additive `Fp61` shares, and the 3 custodians authenticate
/// every share under their replicated `304`-bit `Ext5` SPDZ MAC key.
pub fn ingest_sealed_order(
    custodians: &mut [Ext5Custodian; 3],
    order: Order,
    rng: &mut XofRng,
) -> Result<(), DarkFbaError> {
    let slot = custodians[0].orders.len();
    if slot >= DREGGFERENCE_FBA_MAX_ORDERS
        || custodians.iter().enumerate().any(|(i, c)| {
            c.index != i || c.orders.len() != slot || c.epoch != custodians[0].epoch
        })
    {
        return Err(DarkFbaError::InvalidBatchSize);
    }
    order
        .to_wire_bytes()
        .map_err(|_| DarkFbaError::InvalidOrder { slot })?;

    let keys: [Ext5MacKeyLocal; 3] = array::from_fn(|i| custodians[i].mac_key);
    let mut tapes: [[RandTape; 2]; 3] = array::from_fn(|i| {
        [
            RandTape::from_seed(derive_sub_seed(
                &custodians[i].tape_own_seed,
                b"dsig/dark-fba/ingest/v1",
                &(slot as u64).to_le_bytes(),
            )),
            RandTape::from_seed(derive_sub_seed(
                &custodians[i].tape_next_seed,
                b"dsig/dark-fba/ingest/v1",
                &(slot as u64).to_le_bytes(),
            )),
        ]
    });

    let qty_bits_w: [AuthWire; 16] = array::from_fn(|b| {
        let bit = Fp::new(u64::from((order.quantity >> b) & 1));
        authenticate_replicated_fp(&keys, &mut tapes, split_fp_shares(bit, rng))
    });
    let tick_bits_w: [AuthWire; 6] = array::from_fn(|b| {
        let bit = Fp::new(u64::from((order.tick >> b) & 1));
        authenticate_replicated_fp(&keys, &mut tapes, split_fp_shares(bit, rng))
    });
    let buy_bit_w = authenticate_replicated_fp(
        &keys,
        &mut tapes,
        split_fp_shares(Fp::new(u64::from(order.buy)), rng),
    );
    let qty_w = authenticate_replicated_fp(
        &keys,
        &mut tapes,
        split_fp_shares(Fp::new(u64::from(order.quantity)), rng),
    );
    let tick_w = authenticate_replicated_fp(
        &keys,
        &mut tapes,
        split_fp_shares(Fp::new(u64::from(order.tick)), rng),
    );

    let active_cell = usize::from(order.buy) * K + usize::from(order.tick);
    let mut cells_by_party: [Box<[AuthFpLocal; CELLS]>; 3] =
        array::from_fn(|_| Box::new([AuthFpLocal::ZERO; CELLS]));
    for cell in 0..CELLS {
        let v = if cell == active_cell {
            Fp::new(u64::from(order.quantity))
        } else {
            Fp::ZERO
        };
        let w = authenticate_replicated_fp(&keys, &mut tapes, split_fp_shares(v, rng));
        for i in 0..3 {
            cells_by_party[i][cell] = w[i];
        }
    }

    let epoch = custodians[0].epoch;
    let [c0, c1, c2] = cells_by_party;
    for (i, cells) in [c0, c1, c2].into_iter().enumerate() {
        let qty_bits_i: [AuthFpLocal; 16] = array::from_fn(|b| qty_bits_w[b][i]);
        let tick_bits_i: [AuthFpLocal; 6] = array::from_fn(|b| tick_bits_w[b][i]);
        let digest = compute_ext5_packet_digest(
            epoch,
            slot,
            i,
            &qty_bits_i,
            &tick_bits_i,
            qty_w[i],
            tick_w[i],
            buy_bit_w[i],
            &cells,
        );
        custodians[i].orders.push(Ext5OrderShare {
            qty_bits: qty_bits_i,
            tick_bits: tick_bits_i,
            buy_bit: buy_bit_w[i],
            qty: qty_w[i],
            tick: tick_w[i],
            cells,
            packet_digest: digest,
        });
    }
    Ok(())
}

/// Three simultaneous commitments in the reference transcript. Fresh per-holder salts
/// prevent a digest of a small residual from serving as a dictionary oracle.
struct ShareCommitments {
    salts: [[u8; 32]; 3],
    digests: [blake3::Hash; 3],
}

impl ShareCommitments {
    fn digest(salt: &[u8; 32], party: usize, shares: &[Ext5]) -> blake3::Hash {
        let mut hash = blake3::Hasher::new_keyed(salt);
        hash.update(b"dsig/dark-fba/share-opening/v1");
        hash.update(&[party as u8]);
        for share in shares {
            hash.update(&share.to_bytes());
        }
        hash.finalize()
    }

    fn verify(&self, shares: [&[Ext5]; 3], phase: TamperPhase) -> Result<(), DarkFbaError> {
        if (0..3).all(|i| Self::digest(&self.salts[i], i, shares[i]) == self.digests[i]) {
            Ok(())
        } else {
            Err(DarkFbaError::AuthenticationFailed { phase })
        }
    }

    fn absorb(&self, fs: &mut Transcript) {
        for digest in &self.digests {
            fs.absorb(b"share-commitment", digest.as_bytes());
        }
    }
}

/// All three simulated custodian views and MAC keys, held in one process.
struct Ext5Session {
    epoch: Epoch,
    batch_address: [u8; 32],
    salt: [u8; 32],
    session_tag: [u8; 32],
    keys: [Ext5MacKeyLocal; 3],
    unit: AuthWire,
    tapes: [[RandTape; 2]; 3],
    faults: [Option<TripleFault>; 3],
    #[cfg(test)]
    extra_faults: [Option<ExtraTestFault>; 3],
    triples: Vec<(AuthWire, AuthWire, AuthWire)>,
    triple_cursor: usize,
    total_triples_generated: usize,
    authenticated_muls: usize,
    open_seq: u64,
    /// Deferred masked Beaver openings `(eps, del)` awaiting batched `304`-bit `Ext5` SPDZ MAC flush.
    pending_mac: Vec<AuthWire>,
}

impl Ext5Session {
    fn new(custodians: &[Ext5Custodian; 3], batch_address: &[u8; 32], salt: &[u8; 32], nonce: &[u8; 32]) -> Self {
        let epoch = custodians[0].epoch;
        let mut session_tag_h = Sha256::new();
        session_tag_h.update(b"dsig/dark-fba/ext5-session/v3");
        session_tag_h.update(epoch[0].to_le_bytes());
        session_tag_h.update(epoch[1].to_le_bytes());
        session_tag_h.update(nonce);
        session_tag_h.update(batch_address);
        session_tag_h.update(salt);
        for custodian in custodians {
            for order in &custodian.orders {
                session_tag_h.update(order.packet_digest);
            }
        }
        let tag: [u8; 32] = session_tag_h.finalize().into();
        let tapes = array::from_fn(|i| {
            [
                RandTape::from_seed(derive_sub_seed(
                    &custodians[i].tape_own_seed,
                    b"dsig/dark-fba/session/v1",
                    &tag,
                )),
                RandTape::from_seed(derive_sub_seed(
                    &custodians[i].tape_next_seed,
                    b"dsig/dark-fba/session/v1",
                    &tag,
                )),
            ]
        });
        Self {
            epoch,
            batch_address: *batch_address,
            salt: *salt,
            session_tag: tag,
            keys: array::from_fn(|i| custodians[i].mac_key),
            unit: array::from_fn(|i| custodians[i].unit),
            tapes,
            faults: array::from_fn(|i| custodians[i].triple_fault),
            #[cfg(test)]
            extra_faults: array::from_fn(|i| custodians[i].extra_fault),
            triples: Vec::new(),
            triple_cursor: 0,
            total_triples_generated: 0,
            authenticated_muls: 0,
            open_seq: 0,
            pending_mac: Vec::new(),
        }
    }

    #[inline]
    fn zero_wire(&self) -> AuthWire {
        [AuthFpLocal::ZERO; 3]
    }

    #[inline]
    fn public_wire(&self, c: Fp) -> AuthWire {
        self.scale_wire(self.unit, c)
    }

    #[inline]
    fn add_wire(&self, a: AuthWire, b: AuthWire) -> AuthWire {
        array::from_fn(|i| a[i].add(b[i]))
    }

    #[inline]
    fn sub_wire(&self, a: AuthWire, b: AuthWire) -> AuthWire {
        array::from_fn(|i| a[i].sub(b[i]))
    }

    #[inline]
    fn scale_wire(&self, a: AuthWire, c: Fp) -> AuthWire {
        array::from_fn(|i| a[i].scale(c))
    }

    #[inline]
    fn add_public(&self, a: AuthWire, c: Fp) -> AuthWire {
        self.add_wire(a, self.public_wire(c))
    }

    #[inline]
    fn not_bit(&self, b: AuthWire) -> AuthWire {
        self.sub_wire(self.unit, b)
    }

    /// Advance both copies of each pairwise tape and sum one draw per pair.
    fn joint_ext5_coin(&mut self) -> Ext5 {
        let mut own = [Ext5::ZERO; 3];
        for i in 0..3 {
            own[i] = self.tapes[i][0].ext5();
            let _next = self.tapes[i][1].ext5();
        }
        own[0] + own[1] + own[2]
    }

    fn commit_shares(&mut self, shares: [&[Ext5]; 3]) -> ShareCommitments {
        let salts = array::from_fn(|i| {
            let mut salt = [0; 32];
            for word in salt.chunks_exact_mut(8) {
                let r = self.tapes[i][0].next_u64() ^ self.tapes[i][1].next_u64();
                word.copy_from_slice(&r.to_le_bytes());
            }
            salt
        });
        let digests = array::from_fn(|i| ShareCommitments::digest(&salts[i], i, shares[i]));
        ShareCommitments { salts, digests }
    }

    #[cfg(test)]
    fn change_opening<T: AsMut<[Ext5]>>(&self, mut shares: [T; 3], kind: OpeningKind) -> [T; 3] {
        for (party, share) in shares.iter_mut().enumerate() {
            if matches!(self.extra_faults[party], Some(ExtraTestFault::ChangeOpening(k)) if k == kind) {
                share.as_mut()[0] += Ext5::ONE;
            }
        }
        shares
    }

    fn keys_agree(&self) -> bool {
        (0..3).all(|i| self.keys[i].alpha_next == self.keys[(i + 1) % 3].alpha_own)
    }

    fn shares_agree(w: &AuthWire) -> bool {
        (0..3).all(|i| {
            let j = (i + 1) % 3;
            w[i].val_next == w[j].val_own && w[i].mac_next == w[j].mac_own
        })
    }

    /// Check replicated overlaps before exposing a masked Beaver difference. Queue its MAC
    /// for the next batched opening, flushing at 65,536 wires.
    fn open_masked_and_defer(
        &mut self,
        wires: &[AuthWire],
        phase: TamperPhase,
    ) -> Result<Vec<Fp>, DarkFbaError> {
        if !self.keys_agree() || !wires.iter().all(Self::shares_agree) {
            return Err(DarkFbaError::AuthenticationFailed { phase });
        }
        if self.pending_mac.len() + wires.len() >= 65_536 {
            return self.open_batch_and_verify(wires, phase);
        }
        self.pending_mac.extend_from_slice(wires);
        Ok(wires
            .iter()
            .map(|w| w[0].val_own + w[1].val_own + w[2].val_own)
            .collect())
    }

    /// Verify overlap, the authenticated unit, and the batched MAC before releasing values.
    fn open_batch_and_verify(
        &mut self,
        wires: &[AuthWire],
        phase: TamperPhase,
    ) -> Result<Vec<Fp>, DarkFbaError> {
        self.open_seq += 1;
        let seq = self.open_seq;
        let pending = std::mem::take(&mut self.pending_mac);
        let unit = self.unit;
        let batch = || std::iter::once(&unit).chain(&pending).chain(wires);
        if !self.keys_agree() || !batch().all(Self::shares_agree) {
            return Err(DarkFbaError::AuthenticationFailed { phase });
        }

        let values: Vec<Fp> = batch().map(|w| w.iter().map(|s| s.val_own).sum()).collect();
        if values[0] != Fp::ONE {
            return Err(DarkFbaError::AuthenticationFailed { phase });
        }
        let errors: [Vec<Ext5>; 3] = array::from_fn(|i| {
            batch().zip(&values).map(|(w, &v)| w[i].mac_own - self.keys[i].alpha_own.mul_base(v)).collect()
        });
        let error_views = errors.each_ref().map(Vec::as_slice);
        let commitments = self.commit_shares(error_views);
        let mut b3 = blake3::Hasher::new();
        for v in &values {
            b3.update(&v.to_bytes());
        }
        let mut fs = Transcript::new(b"dsig/dark-fba/spdz-mac/v3");
        fs.absorb(b"epoch0", &self.epoch[0].to_le_bytes());
        fs.absorb(b"epoch1", &self.epoch[1].to_le_bytes());
        fs.absorb(b"batch_address", &self.batch_address);
        fs.absorb(b"salt", &self.salt);
        fs.absorb(b"session_tag", &self.session_tag);
        fs.absorb(b"total_len", &(values.len() as u64).to_le_bytes());
        fs.absorb(b"seq", &seq.to_le_bytes());
        commitments.absorb(&mut fs);
        fs.absorb(b"coin", &self.joint_ext5_coin().to_bytes());
        fs.absorb(b"vals_b3", b3.finalize().as_bytes());
        let chi = fs.challenge_ext();
        #[cfg(test)]
        let errors = self.change_opening(errors, OpeningKind::MacError);
        commitments.verify(errors.each_ref().map(Vec::as_slice), phase)?;
        let residual: Ext5 = errors.iter().map(|es| {
            es.iter().rev().fold(Ext5::ZERO, |acc, &e| acc * chi + e)
        }).sum();
        if residual != Ext5::ZERO {
            return Err(DarkFbaError::AuthenticationFailed { phase });
        }
        Ok(values[1 + pending.len()..].to_vec())
    }

    /// Generate authenticated triples and check their product and masked MAC residuals.
    fn refill_triples(&mut self, min_needed: usize) -> Result<(), DarkFbaError> {
        let count = min_needed.max(TRIPLE_CHUNK);
        let base_idx = self.total_triples_generated;

        let mut a_sh = Vec::with_capacity(count);
        let mut b_sh = Vec::with_capacity(count);
        let mut c_sh = Vec::with_capacity(count);
        let mut triples = Vec::with_capacity(count);

        for k in 0..count {
            let global_k = base_idx + k;
            let a_own: [Fp; 3] = array::from_fn(|i| {
                let v = self.tapes[i][0].fp();
                let _ = self.tapes[i][1].fp();
                v
            });
            let b_own: [Fp; 3] = array::from_fn(|i| {
                let v = self.tapes[i][0].fp();
                let _ = self.tapes[i][1].fp();
                v
            });
            let rp_own: [Fp; 3] = array::from_fn(|i| {
                let v = self.tapes[i][0].fp();
                let _ = self.tapes[i][1].fp();
                v
            });
            let mut c_own: [Fp; 3] = array::from_fn(|i| {
                let j = (i + 1) % 3;
                a_own[i] * (b_own[i] + b_own[j]) + a_own[j] * b_own[i] + (rp_own[i] - rp_own[j])
            });
            for i in 0..3 {
                if let Some(f) = self.faults[i]
                    && f.triple_idx == global_k
                {
                    c_own[i] += f.delta_val;
                }
            }

            let draw_ext_mask = |tapes: &mut [[RandTape; 2]; 3]| -> [Ext5; 3] {
                array::from_fn(|i| {
                    let v = tapes[i][0].ext5();
                    let _ = tapes[i][1].ext5();
                    v
                })
            };
            let ra = draw_ext_mask(&mut self.tapes);
            let rb = draw_ext_mask(&mut self.tapes);
            let rc = draw_ext_mask(&mut self.tapes);

            let make_mac = |vals: [Fp; 3], masks: [Ext5; 3], keys: &[Ext5MacKeyLocal; 3]| -> [Ext5; 3] {
                array::from_fn(|i| {
                    let j = (i + 1) % 3;
                    keys[i].alpha_own.mul_base(vals[i] + vals[j])
                        + keys[i].alpha_next.mul_base(vals[i])
                        + (masks[i] - masks[j])
                })
            };
            let ma = make_mac(a_own, ra, &self.keys);
            #[allow(unused_mut)]
            let mut mb = make_mac(b_own, rb, &self.keys);
            let mut mc = make_mac(c_own, rc, &self.keys);
            for i in 0..3 {
                if let Some(f) = self.faults[i]
                    && f.triple_idx == global_k
                {
                    mc[i] += f.delta_mac;
                }
                #[cfg(test)]
                if let Some(ExtraTestFault::AdjacentMacCancel { triple_idx, delta }) = self.extra_faults[i] {
                    if global_k == triple_idx {
                        mc[i] += delta;
                    } else if global_k == triple_idx + 1 {
                        mb[i] -= delta;
                    }
                }
            }

            let pack = |vs: [Fp; 3], ms: [Ext5; 3]| -> AuthWire {
                array::from_fn(|i| {
                    let j = (i + 1) % 3;
                    AuthFpLocal {
                        val_own: vs[i],
                        val_next: vs[j],
                        mac_own: ms[i],
                        mac_next: ms[j],
                    }
                })
            };
            a_sh.push(a_own);
            b_sh.push(b_own);
            c_sh.push(c_own);
            triples.push((pack(a_own, ma), pack(b_own, mb), pack(c_own, mc)));
        }

        // Step 1: 304-bit Ext5 batched Beaver-triple sacrifice check:
        //   w = sum_k u_k * b_k,  d_k = chi^{k+1} * a_k + u_k,
        //   check = sum_k chi^{k+1} * c_k + w - sum_k d_k * b_k == 0.
        let mut u_sh = Vec::with_capacity(count);
        let mut w_own = [Ext5::ZERO; 3];
        for k in 0..count {
            let u_own: [Ext5; 3] = array::from_fn(|i| {
                let v = self.tapes[i][0].ext5();
                let _ = self.tapes[i][1].ext5();
                v
            });
            for i in 0..3 {
                let j = (i + 1) % 3;
                w_own[i] += u_own[i].mul_base(b_sh[k][i] + b_sh[k][j])
                    + u_own[j].mul_base(b_sh[k][i]);
            }
            u_sh.push(u_own);
        }
        let rw: [Ext5; 3] = array::from_fn(|i| {
            let v = self.tapes[i][0].ext5();
            let _ = self.tapes[i][1].ext5();
            v
        });
        for i in 0..3 {
            w_own[i] += rw[i] - rw[(i + 1) % 3];
            #[cfg(test)]
            if let Some(ExtraTestFault::SacrificeW(delta)) = self.extra_faults[i] {
                w_own[i] += delta;
            }
        }

        if !self.keys_agree() {
            return Err(DarkFbaError::AuthenticationFailed { phase: TamperPhase::SpdzMacCheck });
        }

        let mut check_own = w_own;
        // Also batch-verify every triple's Ext5 MAC WITHOUT opening `alpha` or `(a, b, c)`
        // by masking linear combinations with fresh authenticated random Ext5 elements.
        let mask_val: [Ext5; 3] = array::from_fn(|i| {
            let v = self.tapes[i][0].ext5();
            let _ = self.tapes[i][1].ext5();
            v
        });
        let mask_r: [Ext5; 3] = array::from_fn(|i| {
            let v = self.tapes[i][0].ext5();
            let _ = self.tapes[i][1].ext5();
            v
        });
        let mask_mac: [Ext5; 3] = array::from_fn(|i| {
            let j = (i + 1) % 3;
            self.keys[i].alpha_own * (mask_val[i] + mask_val[j])
                + self.keys[i].alpha_next * mask_val[i]
                + (mask_r[i] - mask_r[j])
        });
        let masks: [[Ext5; 2]; 3] = array::from_fn(|i| [mask_val[i], mask_mac[i]]);
        let mask_views = masks.each_ref().map(|v| v.as_slice());
        let commits = self.commit_shares(mask_views);
        let mut fs = Transcript::new(b"dsig/dark-fba/triple-sacrifice/v1");
        fs.absorb(b"session", &self.session_tag);
        fs.absorb(b"first", &(base_idx as u64).to_le_bytes());
        fs.absorb(b"count", &(count as u64).to_le_bytes());
        commits.absorb(&mut fs);
        fs.absorb(b"coin", &self.joint_ext5_coin().to_bytes());
        let chi = fs.challenge_ext();
        let phase = TamperPhase::BeaverTripleSacrifice;
        #[cfg(test)]
        let masks = self.change_opening(masks, OpeningKind::Mask);
        commits.verify(masks.each_ref().map(|v| v.as_slice()), phase)?;
        let mut comb_val_own = masks.map(|pair| pair[0]);
        let mut comb_mac_own = masks.map(|pair| pair[1]);
        // Assign strictly disjoint consecutive monomial powers `(chi^{3k+1}, chi^{3k+2}, chi^{3k+3})`
        // to `(a_k, b_k, c_k)` (with `mask` at `chi^0`), matching `spdz_batch_mac_check_sound`.
        let gamma_b = chi;
        let gamma_c = chi.square();
        let step_mac = gamma_c * chi;

        let mut sac_pow = chi;
        let mut pow = chi;
        for k in 0..count {
            let d_pub = sac_pow.mul_base(a_sh[k][0] + a_sh[k][1] + a_sh[k][2])
                + (u_sh[k][0] + u_sh[k][1] + u_sh[k][2]);
            let p_b = pow * gamma_b;
            let p_c = pow * gamma_c;
            for i in 0..3 {
                check_own[i] += sac_pow.mul_base(c_sh[k][i]) - d_pub.mul_base(b_sh[k][i]);
                let (wa, wb, wc) = (&triples[k].0[i], &triples[k].1[i], &triples[k].2[i]);
                comb_val_own[i] +=
                    pow.mul_base(wa.val_own) + p_b.mul_base(wb.val_own) + p_c.mul_base(wc.val_own);
                comb_mac_own[i] += pow * wa.mac_own + p_b * wb.mac_own + p_c * wc.mac_own;
            }
            sac_pow *= chi;
            pow *= step_mac;
        }

        let openings: [[Ext5; 2]; 3] = array::from_fn(|i| [check_own[i], comb_val_own[i]]);
        let value_commitments = self.commit_shares(openings.each_ref().map(|v| v.as_slice()));
        #[cfg(test)]
        let openings = self.change_opening(openings, OpeningKind::SacrificeValues);
        value_commitments.verify(openings.each_ref().map(|v| v.as_slice()), phase)?;
        let sacrifice_ok = openings.iter().map(|pair| pair[0]).sum::<Ext5>() == Ext5::ZERO;
        let comb_val_pub: Ext5 = openings.iter().map(|pair| pair[1]).sum();
        let errors: [[Ext5; 1]; 3] = array::from_fn(|i| [comb_mac_own[i] - self.keys[i].alpha_own * comb_val_pub]);
        let error_commitments = self.commit_shares(errors.each_ref().map(|v| v.as_slice()));
        #[cfg(test)]
        let errors = self.change_opening(errors, OpeningKind::SacrificeError);
        error_commitments.verify(errors.each_ref().map(|v| v.as_slice()), phase)?;
        let mac_residual: Ext5 = errors.into_iter().flatten().sum();
        if !sacrifice_ok || mac_residual != Ext5::ZERO {
            return Err(DarkFbaError::AuthenticationFailed { phase: TamperPhase::BeaverTripleSacrifice });
        }

        self.total_triples_generated += count;
        self.triples = triples;
        self.triple_cursor = 0;
        Ok(())
    }

    fn take_triples(&mut self, n: usize) -> Result<Vec<(AuthWire, AuthWire, AuthWire)>, DarkFbaError> {
        let mut out = Vec::with_capacity(n);
        while out.len() < n {
            if self.triple_cursor == self.triples.len() {
                self.refill_triples(n - out.len())?;
            }
            let take = (self.triples.len() - self.triple_cursor).min(n - out.len());
            out.extend_from_slice(&self.triples[self.triple_cursor..self.triple_cursor + take]);
            self.triple_cursor += take;
        }
        Ok(out)
    }

    /// Batched actively-secure authenticated multiplication over `Fp61` with `Ext5` SPDZ MACs.
    fn mul_batch(&mut self, xs: &[AuthWire], ys: &[AuthWire]) -> Result<Vec<AuthWire>, DarkFbaError> {
        debug_assert_eq!(xs.len(), ys.len());
        let n = xs.len();
        if n == 0 {
            return Ok(Vec::new());
        }
        let triples = self.take_triples(n)?;
        let mut to_open = Vec::with_capacity(2 * n);
        for k in 0..n {
            to_open.push(self.sub_wire(xs[k], triples[k].0));
            to_open.push(self.sub_wire(ys[k], triples[k].1));
        }
        let opened = self.open_masked_and_defer(&to_open, TamperPhase::SpdzMacCheck)?;
        self.authenticated_muls += n;

        let mut out = Vec::with_capacity(n);
        for k in 0..n {
            let eps = opened[2 * k];
            let del = opened[2 * k + 1];
            let (a, b, c) = triples[k];
            let z = self.add_wire(
                self.add_wire(c, self.scale_wire(b, eps)),
                self.add_public(self.scale_wire(a, del), eps * del),
            );
            out.push(z);
        }
        Ok(out)
    }

    fn mul_one(&mut self, x: AuthWire, y: AuthWire) -> Result<AuthWire, DarkFbaError> {
        Ok(self.mul_batch(&[x], &[y])?[0])
    }

    /// Vectorized `select` on equal-length bit vectors (1 batched multiplication round!).
    fn select_bits(
        &mut self,
        cond: AuthWire,
        yes: &[AuthWire],
        no: &[AuthWire],
    ) -> Result<Vec<AuthWire>, DarkFbaError> {
        let k = yes.len();
        let conds = vec![cond; k];
        let diffs: Vec<AuthWire> = (0..k).map(|j| self.sub_wire(yes[j], no[j])).collect();
        let prods = self.mul_batch(&conds, &diffs)?;
        Ok((0..k).map(|j| self.add_wire(no[j], prods[j])).collect())
    }

    /// Authenticate a single custodian-owned bit `bit_val in {0, 1}` held exclusively by
    /// custodians `owner` and `(owner + 2) % 3` (custodian `(owner + 1) % 3` sees zero!).
    fn auth_owner_bit(&mut self, owner: usize, bit_val: u64) -> AuthWire {
        let mut vals = [Fp::ZERO; 3];
        vals[owner] = Fp::new(bit_val);
        authenticate_replicated_fp(&self.keys, &mut self.tapes, vals)
    }

    /// Batched subtraction of a public constant `c` from `m` lanes of `width`-bit authenticated
    /// vectors (`width = a_lanes[0].len()`), returning `(diff_lanes, borrow_out_per_lane)`.
    /// Uses only 1 authenticated multiplication per bit per lane because `c`'s bits are public.
    fn sub_pub_const_batch(
        &mut self,
        a_lanes: &[Vec<AuthWire>],
        c: u64,
    ) -> Result<(Vec<Vec<AuthWire>>, Vec<AuthWire>), DarkFbaError> {
        let m = a_lanes.len();
        let width = a_lanes[0].len();
        let two = Fp::new(2);
        let mut diffs = vec![vec![self.zero_wire(); width]; m];
        let mut bw = vec![self.zero_wire(); m];
        for j in 0..width {
            let pj = ((c >> j) & 1) == 1;
            if j == 0 {
                for idx in 0..m {
                    let a = a_lanes[idx][0];
                    if pj {
                        let not_a = self.not_bit(a);
                        diffs[idx][0] = not_a;
                        bw[idx] = not_a;
                    } else {
                        diffs[idx][0] = a;
                        bw[idx] = self.zero_wire();
                    }
                }
            } else {
                let eq_col: Vec<AuthWire> = (0..m)
                    .map(|idx| {
                        let a = a_lanes[idx][j];
                        if pj { a } else { self.not_bit(a) }
                    })
                    .collect();
                let eb = self.mul_batch(&eq_col, &bw)?;
                for idx in 0..m {
                    let eq = eq_col[idx];
                    let b_in = bw[idx];
                    diffs[idx][j] = self.add_wire(
                        self.sub_wire(self.sub_wire(self.unit, eq), b_in),
                        self.scale_wire(eb[idx], two),
                    );
                    bw[idx] = if pj {
                        self.add_wire(self.not_bit(a_lanes[idx][j]), eb[idx])
                    } else {
                        eb[idx]
                    };
                }
            }
        }
        Ok((diffs, bw))
    }

    /// Vectorized `select` across `m` independent lanes of `width`-bit vectors in 1 batched round.
    fn select_bits_batch(
        &mut self,
        conds: &[AuthWire],
        yes_lanes: &[Vec<AuthWire>],
        no_lanes: &[Vec<AuthWire>],
    ) -> Result<Vec<Vec<AuthWire>>, DarkFbaError> {
        let m = conds.len();
        let width = yes_lanes[0].len();
        let mut c_flat = Vec::with_capacity(m * width);
        let mut d_flat = Vec::with_capacity(m * width);
        for idx in 0..m {
            for j in 0..width {
                c_flat.push(conds[idx]);
                d_flat.push(self.sub_wire(yes_lanes[idx][j], no_lanes[idx][j]));
            }
        }
        let prods = self.mul_batch(&c_flat, &d_flat)?;
        let mut out = Vec::with_capacity(m);
        for idx in 0..m {
            let mut row = Vec::with_capacity(width);
            for j in 0..width {
                row.push(self.add_wire(no_lanes[idx][j], prods[idx * width + j]));
            }
            out.push(row);
        }
        Ok(out)
    }

    /// Exact zero-leakage `Fp61` (`P = 2^61 - 2^54 + 1`) bit decomposition of a batch of
    /// `AuthWire` values known to lie in `[0, 2^VOLUME_BITS)`. Sums the 3 canonical shares in
    /// 63-bit binary (`CSA + ripple`) and conditionally subtracts `P` twice, mirroring
    /// `dark_fba::field_value` completely inside `Ext5`-MAC authenticated MPC!
    fn fp61_to_bits_batch(
        &mut self,
        xs: &[AuthWire],
    ) -> Result<Vec<[AuthWire; VOLUME_BITS]>, DarkFbaError> {
        let m = xs.len();
        if m == 0 {
            return Ok(Vec::new());
        }
        let mut share_bits: Vec<[[AuthWire; 61]; 3]> = Vec::with_capacity(m);
        let mut all_bits = Vec::with_capacity(m * 3 * 61);
        let mut recomp_diffs = Vec::with_capacity(m);

        if !xs.iter().all(Self::shares_agree) {
            return Err(DarkFbaError::AuthenticationFailed { phase: TamperPhase::SpdzMacCheck });
        }

        for w in xs {
            let mut sum_fp = self.zero_wire();
            let party_bits: [[AuthWire; 61]; 3] = array::from_fn(|owner| {
                #[allow(unused_mut)]
                let mut raw = w[owner].val_own.value();
                #[cfg(test)]
                if matches!(self.extra_faults[owner], Some(ExtraTestFault::NonCanonicalFp61Bits))
                    && raw + P < (1u64 << 61)
                {
                    // Corrupt custodian submits `x_owner + P < 2^61`: congruent mod P, violates `< P`!
                    raw += P;
                }
                array::from_fn(|j| {
                    let bw = self.auth_owner_bit(owner, (raw >> j) & 1);
                    all_bits.push(bw);
                    sum_fp = self.add_wire(sum_fp, self.scale_wire(bw, Fp::new(1u64 << j)));
                    bw
                })
            });
            recomp_diffs.push(self.sub_wire(sum_fp, *w));
            share_bits.push(party_bits);
        }

        // Verify every extracted bit satisfies `b * (1 - b) == 0`, every owner's 61-bit integer
        // satisfies `< P` (for `P = 2^61 - 2^54 + 1`, `v < P` iff `(prod_{j=54..61} b_j) * (sum_{j=0..54} b_j) == 0`
        // in `Fp61`, zero-leakage because it opens identically to `0` for all canonical shares),
        // AND `sum_{owner, j} 2^j b_{owner,j} == x`.
        let one_minus: Vec<AuthWire> = all_bits.iter().map(|&b| self.not_bit(b)).collect();
        let bit_errs = self.mul_batch(&all_bits, &one_minus)?;

        let num_shares = m * 3;
        let mut p54_lhs = Vec::with_capacity(num_shares * 3);
        let mut p54_rhs = Vec::with_capacity(num_shares * 3);
        let mut b60_vec = Vec::with_capacity(num_shares);
        let mut lo_sums = Vec::with_capacity(num_shares);
        for sb in &share_bits {
            for bits in sb {
                p54_lhs.push(bits[54]);
                p54_rhs.push(bits[55]);
                p54_lhs.push(bits[56]);
                p54_rhs.push(bits[57]);
                p54_lhs.push(bits[58]);
                p54_rhs.push(bits[59]);
                b60_vec.push(bits[60]);
                let mut lo = self.zero_wire();
                for &b in &bits[..54] {
                    lo = self.add_wire(lo, b);
                }
                lo_sums.push(lo);
            }
        }
        let pairs = self.mul_batch(&p54_lhs, &p54_rhs)?;
        let mut q_lhs = Vec::with_capacity(num_shares * 2);
        let mut q_rhs = Vec::with_capacity(num_shares * 2);
        for s in 0..num_shares {
            q_lhs.push(pairs[3 * s]);
            q_rhs.push(pairs[3 * s + 1]);
            q_lhs.push(pairs[3 * s + 2]);
            q_rhs.push(b60_vec[s]);
        }
        let quads = self.mul_batch(&q_lhs, &q_rhs)?;
        let mut top_lhs = Vec::with_capacity(num_shares);
        let mut top_rhs = Vec::with_capacity(num_shares);
        for s in 0..num_shares {
            top_lhs.push(quads[2 * s]);
            top_rhs.push(quads[2 * s + 1]);
        }
        let top_all_ones = self.mul_batch(&top_lhs, &top_rhs)?;
        let canon_errs = self.mul_batch(&top_all_ones, &lo_sums)?;

        let mut checks = bit_errs;
        checks.extend(canon_errs);
        checks.extend(recomp_diffs);
        let opened = self.open_batch_and_verify(&checks, TamperPhase::SpdzMacCheck)?;
        if opened.iter().any(|&v| v != Fp::ZERO) {
            return Err(DarkFbaError::AuthenticationFailed { phase: TamperPhase::SpdzMacCheck });
        }

        // Step 1: Carry-Save Adder (CSA) reducing `x0 + x1 + x2` to two 62-bit integers `(A, B)`.
        let total_pos = m * 61;
        let mut p_vec = Vec::with_capacity(total_pos);
        let mut q_vec = Vec::with_capacity(total_pos);
        let mut r_vec = Vec::with_capacity(total_pos);
        for sb in &share_bits {
            for j in 0..61 {
                p_vec.push(sb[0][j]);
                q_vec.push(sb[1][j]);
                r_vec.push(sb[2][j]);
            }
        }
        let mut lhs1 = Vec::with_capacity(3 * total_pos);
        let mut rhs1 = Vec::with_capacity(3 * total_pos);
        lhs1.extend_from_slice(&p_vec);
        rhs1.extend_from_slice(&q_vec);
        lhs1.extend_from_slice(&q_vec);
        rhs1.extend_from_slice(&r_vec);
        lhs1.extend_from_slice(&p_vec);
        rhs1.extend_from_slice(&r_vec);
        let prod1 = self.mul_batch(&lhs1, &rhs1)?;
        let (pq, rest) = prod1.split_at(total_pos);
        let (qr, pr) = rest.split_at(total_pos);
        let pqr = self.mul_batch(pq, &r_vec)?;

        let two = Fp::new(2);
        let four = Fp::new(4);
        let mut a_bits = vec![[self.zero_wire(); 62]; m];
        let mut b_bits = vec![[self.zero_wire(); 62]; m];
        for idx in 0..m {
            for j in 0..61 {
                let k = idx * 61 + j;
                let pair_sum = self.add_wire(self.add_wire(pq[k], qr[k]), pr[k]);
                let p_q_r = self.add_wire(self.add_wire(p_vec[k], q_vec[k]), r_vec[k]);
                let s_bit = self.add_wire(
                    self.sub_wire(p_q_r, self.scale_wire(pair_sum, two)),
                    self.scale_wire(pqr[k], four),
                );
                let c_bit = self.sub_wire(pair_sum, self.scale_wire(pqr[k], two));
                a_bits[idx][j] = s_bit;
                b_bits[idx][j + 1] = c_bit;
            }
        }

        // Step 2: 63-bit parallel ripple-carry addition `S = A + B in [0, 3*P - 3] < 2^63`.
        let total62 = m * 62;
        let mut a_flat = Vec::with_capacity(total62);
        let mut b_flat = Vec::with_capacity(total62);
        for idx in 0..m {
            a_flat.extend_from_slice(&a_bits[idx]);
            b_flat.extend_from_slice(&b_bits[idx]);
        }
        let ab_flat = self.mul_batch(&a_flat, &b_flat)?;
        let mut sum_bits = vec![vec![self.zero_wire(); 63]; m];
        let mut carry = vec![self.zero_wire(); m];
        for j in 0..62 {
            if j == 0 {
                // `b_bits[idx][0]` is identically zero, so `sum[0] = a[0]` and `carry = 0`.
                for idx in 0..m {
                    sum_bits[idx][0] = a_bits[idx][0];
                    carry[idx] = self.zero_wire();
                }
            } else {
                let xor_ab: Vec<AuthWire> = (0..m)
                    .map(|idx| {
                        let ab = ab_flat[idx * 62 + j];
                        self.sub_wire(
                            self.add_wire(a_bits[idx][j], b_bits[idx][j]),
                            self.scale_wire(ab, two),
                        )
                    })
                    .collect();
                let xc = self.mul_batch(&xor_ab, &carry)?;
                for idx in 0..m {
                    let ab = ab_flat[idx * 62 + j];
                    sum_bits[idx][j] = self.sub_wire(
                        self.add_wire(xor_ab[idx], carry[idx]),
                        self.scale_wire(xc[idx], two),
                    );
                    carry[idx] = self.add_wire(ab, xc[idx]);
                }
            }
        }
        for idx in 0..m {
            sum_bits[idx][62] = carry[idx];
        }

        // Step 3: Two conditional subtractions of public modulus `P` (`S -> S % P in [0, P)`).
        let mut reduced = sum_bits;
        for _ in 0..2 {
            let (cand, borrow) = self.sub_pub_const_batch(&reduced, P)?;
            reduced = self.select_bits_batch(&borrow, &reduced, &cand)?;
        }

        // Step 4: Verify upper bits `VOLUME_BITS..63` are zero and return low `VOLUME_BITS` bits.
        let mut high_sums = Vec::with_capacity(m);
        let mut out = Vec::with_capacity(m);
        for idx in 0..m {
            let mut hi = self.zero_wire();
            for &b in &reduced[idx][VOLUME_BITS..63] {
                hi = self.add_wire(hi, b);
            }
            high_sums.push(hi);
            out.push(array::from_fn(|j| reduced[idx][j]));
        }
        let hi_open = self.open_batch_and_verify(&high_sums, TamperPhase::SpdzMacCheck)?;
        if hi_open.iter().any(|&v| v != Fp::ZERO) {
            return Err(DarkFbaError::InvalidBatchSize);
        }
        Ok(out)
    }

    /// Add two `B`-bit authenticated bit vectors (discarding carry-out; caller guarantees no wrap).
    fn add_bits(&mut self, a: &[AuthWire], b: &[AuthWire]) -> Result<Vec<AuthWire>, DarkFbaError> {
        let width = a.len();
        debug_assert_eq!(width, b.len());
        let two = Fp::new(2);
        let ab = self.mul_batch(a, b)?;
        let mut out = Vec::with_capacity(width);
        let mut carry = self.zero_wire();
        for j in 0..width {
            let xor_ab = self.sub_wire(self.add_wire(a[j], b[j]), self.scale_wire(ab[j], two));
            if j == 0 {
                out.push(xor_ab);
                carry = ab[0];
            } else {
                let xc = self.mul_one(xor_ab, carry)?;
                out.push(self.sub_wire(self.add_wire(xor_ab, carry), self.scale_wire(xc, two)));
                carry = self.add_wire(ab[j], xc);
            }
        }
        Ok(out)
    }

    /// Subtract two `B`-bit authenticated bit vectors, returning `(diff_bits, borrow_out)` where
    /// `borrow_out == 1` iff `a < b`.
    fn sub_bits_with_borrow(
        &mut self,
        a: &[AuthWire],
        b: &[AuthWire],
    ) -> Result<(Vec<AuthWire>, AuthWire), DarkFbaError> {
        let width = a.len();
        debug_assert_eq!(width, b.len());
        let two = Fp::new(2);
        let ab = self.mul_batch(a, b)?;
        let mut diff = Vec::with_capacity(width);
        let mut bw = self.zero_wire();
        for j in 0..width {
            // nb = (1 - a) * b = b - ab; eq = 1 - a - b + 2*ab.
            let nb = self.sub_wire(b[j], ab[j]);
            let eq = self.add_wire(
                self.sub_wire(self.sub_wire(self.unit, a[j]), b[j]),
                self.scale_wire(ab[j], two),
            );
            if j == 0 {
                diff.push(self.not_bit(eq));
                bw = nb;
            } else {
                let eb = self.mul_one(eq, bw)?;
                let d = self.add_wire(
                    self.sub_wire(self.sub_wire(self.unit, eq), bw),
                    self.scale_wire(eb, two),
                );
                diff.push(d);
                bw = self.add_wire(nb, eb);
            }
        }
        Ok((diff, bw))
    }

    /// Batched `a < b` comparison over `lanes` independent pairs of `width`-bit vectors.
    fn lt_bits_batch(
        &mut self,
        a_lanes: &[&[AuthWire]],
        b_lanes: &[&[AuthWire]],
    ) -> Result<Vec<AuthWire>, DarkFbaError> {
        let m = a_lanes.len();
        if m == 0 {
            return Ok(Vec::new());
        }
        let width = a_lanes[0].len();
        let two = Fp::new(2);
        let mut a_flat = Vec::with_capacity(m * width);
        let mut b_flat = Vec::with_capacity(m * width);
        for idx in 0..m {
            a_flat.extend_from_slice(a_lanes[idx]);
            b_flat.extend_from_slice(b_lanes[idx]);
        }
        let ab_flat = self.mul_batch(&a_flat, &b_flat)?;
        let mut bw = vec![self.zero_wire(); m];
        for j in 0..width {
            if j == 0 {
                for idx in 0..m {
                    bw[idx] = self.sub_wire(b_lanes[idx][0], ab_flat[idx * width]);
                }
            } else {
                let eq_col: Vec<AuthWire> = (0..m)
                    .map(|idx| {
                        let ab = ab_flat[idx * width + j];
                        self.add_wire(
                            self.sub_wire(
                                self.sub_wire(self.unit, a_lanes[idx][j]),
                                b_lanes[idx][j],
                            ),
                            self.scale_wire(ab, two),
                        )
                    })
                    .collect();
                let eb = self.mul_batch(&eq_col, &bw)?;
                for idx in 0..m {
                    let nb = self.sub_wire(b_lanes[idx][j], ab_flat[idx * width + j]);
                    bw[idx] = self.add_wire(nb, eb[idx]);
                }
            }
        }
        Ok(bw)
    }

    fn pub_bits(&self, value: u64, width: usize) -> Vec<AuthWire> {
        (0..width)
            .map(|j| {
                if (value >> j) & 1 == 1 {
                    self.unit
                } else {
                    self.zero_wire()
                }
            })
            .collect()
    }

    fn bits_to_fp(&self, bits: &[AuthWire]) -> AuthWire {
        let mut acc = self.zero_wire();
        for (j, &b) in bits.iter().enumerate() {
            acc = self.add_wire(acc, self.scale_wire(b, Fp::new(1u64 << j)));
        }
        acc
    }
}

/// Simulate the 3-custodian authenticated `Ext5` (`304`-bit SPDZ MAC) sealed Dark FBA clearing
/// protocol across `N = 1..=2000` limit orders and emit a byte-exact `DarkFbaClearingCert`.
///
/// Every admission check, histogram aggregation, 64-tick crossing (`p*`, `d*`, `V*`), and
/// price-priority / slot-priority partial fill allocation runs inside `Fp61` secret-shared MPC
/// authenticated with `Ext5` SPDZ MACs. This entry point holds all three views in one process.
/// A successful clear publishes the complete book, including unfilled orders. Network message
/// ordering and agreement are outside the simulation.
pub fn clear_ext5_fba(
    custodians: &[Ext5Custodian; 3],
    batch_address: [u8; 32],
    salt: [u8; 32],
) -> Result<DarkFbaClearOutput, DarkFbaError> {
    let n = custodians[0].orders.len();
    if n == 0
        || n > DREGGFERENCE_FBA_MAX_ORDERS
        || custodians.iter().enumerate().any(|(i, c)| {
            c.index != i || c.orders.len() != n || c.epoch != custodians[0].epoch
        })
    {
        return Err(DarkFbaError::InvalidBatchSize);
    }

    let mut nonce = [0u8; 32];
    XofRng::from_os().map_err(|_| DarkFbaError::Entropy)?.fill(&mut nonce);
    let mut s = Ext5Session::new(custodians, &batch_address, &salt, &nonce);
    // Verify global replicated `Ext5` MAC key & authenticated unit consistency across all
    // three custodian pairs before any Beaver triple generation or admission opening.
    let _ = s.open_batch_and_verify(&[], TamperPhase::SpdzMacCheck)?;

    // ------------------------------------------------------------------------
    // Phase 1: Actively-Secure Admission Verification (bits, canonical padding,
    // moments, and 3-sketch one-hot histogram binding — all under Ext5 MACs).
    // ------------------------------------------------------------------------
    let mut bit_wires = Vec::with_capacity(n * 23);
    let mut linear_zero_checks = Vec::with_capacity(n * 3);
    let mut qty_wires = Vec::with_capacity(n);
    let mut tick_wires = Vec::with_capacity(n);
    let mut buy_wires = Vec::with_capacity(n);
    let mut index_wires = Vec::with_capacity(n);
    let mut first_moments = Vec::with_capacity(n);

    // Random public sketch coefficients drawn from joint 3-party coins after admission closed.
    let sketch_seed = s.joint_ext5_coin().to_bytes();
    let mut sketch_rng = XofRng::from_seed(sketch_seed[..32].try_into().expect("32 bytes"));
    let sketch_r: [[Fp; CELLS]; SKETCHES] =
        array::from_fn(|_| array::from_fn(|_| sketch_rng.fp()));
    let sketch_r2: [[Fp; CELLS]; SKETCHES] = sketch_r.map(|row| row.map(|v| v * v));

    let mut sketch_z = Vec::with_capacity(n * SKETCHES);
    let mut sketch_s = Vec::with_capacity(n * SKETCHES);
    let mut sketch_t = Vec::with_capacity(n * SKETCHES);

    let mut asks_fp = [s.zero_wire(); K];
    let mut bids_fp = [s.zero_wire(); K];

    for slot in 0..n {
        let qty: AuthWire = array::from_fn(|i| custodians[i].orders[slot].qty);
        let tick: AuthWire = array::from_fn(|i| custodians[i].orders[slot].tick);
        let buy: AuthWire = array::from_fn(|i| custodians[i].orders[slot].buy_bit);
        let qbits: [AuthWire; 16] = array::from_fn(|b| array::from_fn(|i| custodians[i].orders[slot].qty_bits[b]));
        let tbits: [AuthWire; 6] = array::from_fn(|b| array::from_fn(|i| custodians[i].orders[slot].tick_bits[b]));

        bit_wires.extend_from_slice(&qbits);
        bit_wires.extend_from_slice(&tbits);
        bit_wires.push(buy);

        linear_zero_checks.push(s.sub_wire(s.bits_to_fp(&qbits), qty));
        linear_zero_checks.push(s.sub_wire(s.bits_to_fp(&tbits), tick));

        let idx = s.add_wire(tick, s.scale_wire(buy, Fp::new(K as u64)));
        qty_wires.push(qty);
        tick_wires.push(tick);
        buy_wires.push(buy);
        index_wires.push(idx);

        let mut total_cells = s.zero_wire();
        let mut moment1 = s.zero_wire();
        let mut sk_s_slot = [s.zero_wire(); SKETCHES];
        let mut sk_t_slot = [s.zero_wire(); SKETCHES];
        for c in 0..CELLS {
            let cell_w: AuthWire = array::from_fn(|i| custodians[i].orders[slot].cells[c]);
            total_cells = s.add_wire(total_cells, cell_w);
            if c > 0 {
                moment1 = s.add_wire(moment1, s.scale_wire(cell_w, Fp::new(c as u64)));
            }
            for j in 0..SKETCHES {
                sk_s_slot[j] = s.add_wire(sk_s_slot[j], s.scale_wire(cell_w, sketch_r[j][c]));
                sk_t_slot[j] = s.add_wire(sk_t_slot[j], s.scale_wire(cell_w, sketch_r2[j][c]));
            }
            if c < K {
                asks_fp[c] = s.add_wire(asks_fp[c], cell_w);
            } else {
                bids_fp[c - K] = s.add_wire(bids_fp[c - K], cell_w);
            }
        }
        linear_zero_checks.push(s.sub_wire(total_cells, qty));
        first_moments.push(moment1);
        for j in 0..SKETCHES {
            sketch_z.push(total_cells);
            sketch_s.push(sk_s_slot[j]);
            sketch_t.push(sk_t_slot[j]);
        }
    }

    // Batch 1: bit booleanness `b * (1 - b) == 0`, moment binding `qty * idx == moment1`,
    // and one-hot sketches `s_j^2 - z * t_j == 0`.
    let not_bits: Vec<AuthWire> = bit_wires.iter().map(|&b| s.not_bit(b)).collect();
    let mut mul_l = Vec::with_capacity(bit_wires.len() + n + 2 * sketch_s.len());
    let mut mul_r = Vec::with_capacity(mul_l.capacity());
    mul_l.extend_from_slice(&bit_wires);
    mul_r.extend_from_slice(&not_bits);
    mul_l.extend_from_slice(&qty_wires);
    mul_r.extend_from_slice(&index_wires);
    mul_l.extend_from_slice(&sketch_s);
    mul_r.extend_from_slice(&sketch_s);
    mul_l.extend_from_slice(&sketch_z);
    mul_r.extend_from_slice(&sketch_t);
    let mul_out = s.mul_batch(&mul_l, &mul_r)?;

    let (bit_errs, rest) = mul_out.split_at(bit_wires.len());
    let (qty_idx, rest) = rest.split_at(n);
    let (s_sq, z_t) = rest.split_at(sketch_s.len());

    let mut admit_zeros = Vec::with_capacity(
        linear_zero_checks.len() + bit_errs.len() + n + sketch_s.len(),
    );
    admit_zeros.extend_from_slice(&linear_zero_checks);
    admit_zeros.extend_from_slice(bit_errs);
    for slot in 0..n {
        admit_zeros.push(s.sub_wire(first_moments[slot], qty_idx[slot]));
    }
    // Mask each one-hot sketch residual by a fresh random replicated `Fp` factor before opening,
    // so honest slots open 0 and a malformed slot opens a uniform field element.
    let sketch_errs: Vec<AuthWire> = (0..sketch_s.len())
        .map(|k| s.sub_wire(s_sq[k], z_t[k]))
        .collect();
    let sketch_masks: Vec<AuthWire> = (0..sketch_s.len())
        .map(|_| {
            let sh: [Fp; 3] = array::from_fn(|i| {
                let v = s.tapes[i][0].fp();
                let _ = s.tapes[i][1].fp();
                v
            });
            authenticate_replicated_fp(&s.keys, &mut s.tapes, sh)
        })
        .collect();
    let masked_sketches = s.mul_batch(&sketch_errs, &sketch_masks)?;
    admit_zeros.extend_from_slice(&masked_sketches);

    // Also verify canonical empty-order padding: `qty == 0 => tick == 0 && buy == 0`.
    let zero16 = vec![s.zero_wire(); 16];
    let qbits_storage: Vec<[AuthWire; 16]> = (0..n)
        .map(|slot| array::from_fn(|b| array::from_fn(|i| custodians[i].orders[slot].qty_bits[b])))
        .collect();
    let z_refs: Vec<&[AuthWire]> = (0..n).map(|_| zero16.as_slice()).collect();
    let q_refs: Vec<&[AuthWire]> = qbits_storage.iter().map(|b| b.as_slice()).collect();
    let qty_pos = s.lt_bits_batch(&z_refs, &q_refs)?;
    let qty_zero: Vec<AuthWire> = qty_pos.iter().map(|&p| s.not_bit(p)).collect();
    let pad_errs = s.mul_batch(&qty_zero, &index_wires)?;
    admit_zeros.extend_from_slice(&pad_errs);

    let admit_opened = s.open_batch_and_verify(&admit_zeros, TamperPhase::SpdzMacCheck)?;
    if admit_opened.iter().any(|&v| v != Fp::ZERO) {
        return Err(DarkFbaError::InvalidOrder { slot: 0 });
    }

    // ------------------------------------------------------------------------
    // Phase 2: Exact Mersenne-61 Bit Decomposition of Aggregated Curve &
    // Oblivious 64-Tick Crossing (`price p*`, `dual d*`, `volume V*`).
    // ------------------------------------------------------------------------
    let mut curve_fp = Vec::with_capacity(2 * K);
    curve_fp.extend_from_slice(&asks_fp);
    curve_fp.extend_from_slice(&bids_fp);
    let curve_bits = s.fp61_to_bits_batch(&curve_fp)?;
    let (asks_bits, bids_bits) = curve_bits.split_at(K);

    // Cumulative supply[t] = sum_{j <= t} asks[j] and demand[t] = sum_{j >= t} bids[j].
    let mut supply_bits: Vec<Vec<AuthWire>> = Vec::with_capacity(K);
    for t in 0..K {
        if t == 0 {
            supply_bits.push(asks_bits[0].to_vec());
        } else {
            let next = s.add_bits(&supply_bits[t - 1], &asks_bits[t])?;
            supply_bits.push(next);
        }
    }
    let mut demand_bits: Vec<Vec<AuthWire>> = vec![Vec::new(); K];
    for t in (0..K).rev() {
        if t == K - 1 {
            demand_bits[t] = bids_bits[t].to_vec();
        } else {
            demand_bits[t] = s.add_bits(&demand_bits[t + 1], &bids_bits[t])?;
        }
    }
    let zero_vol = vec![s.zero_wire(); VOLUME_BITS];

    // Precompute `supply[t] < demand[t]` and `supply[t] < strict_demand[t]` across ALL 64 ticks
    // in a SINGLE batched comparison!
    let mut cmp_a: Vec<&[AuthWire]> = Vec::with_capacity(2 * K);
    let mut cmp_b: Vec<&[AuthWire]> = Vec::with_capacity(2 * K);
    for t in 0..K {
        cmp_a.push(&supply_bits[t]);
        cmp_b.push(&demand_bits[t]);
    }
    for t in 0..K {
        cmp_a.push(&supply_bits[t]);
        if t + 1 < K {
            cmp_b.push(&demand_bits[t + 1]);
        } else {
            cmp_b.push(&zero_vol);
        }
    }
    let cmp_res = s.lt_bits_batch(&cmp_a, &cmp_b)?;
    let (s_lt_d, s_lt_sd) = cmp_res.split_at(K);

    let mut best_vol = zero_vol.clone();
    let mut best_price = s.pub_bits(DREGGFERENCE_FBA_EMPTY_TICK as u64, 7);
    let mut dual_bits = s.pub_bits(DREGGFERENCE_FBA_EMPTY_TICK as u64, 7);
    let mut found = s.zero_wire();

    for t in 0..K {
        let vol_t = s.select_bits(s_lt_d[t], &supply_bits[t], &demand_bits[t])?;
        let better = s.lt_bits_batch(&[&best_vol], &[&vol_t])?[0];
        best_vol = s.select_bits(better, &vol_t, &best_vol)?;
        let t_bits = s.pub_bits(t as u64, 7);
        best_price = s.select_bits(better, &t_bits, &best_price)?;

        let crossed = s.not_bit(s_lt_sd[t]);
        let not_found = s.not_bit(found);
        let first = s.mul_one(crossed, not_found)?;
        dual_bits = s.select_bits(first, &t_bits, &dual_bits)?;
        found = s.add_wire(found, first);
    }

    // ------------------------------------------------------------------------
    // Phase 3: Oblivious Price-Priority + Frozen-Slot Marginal Fill Allocation.
    // ------------------------------------------------------------------------
    let tbits_storage: Vec<[AuthWire; 6]> = (0..n)
        .map(|slot| array::from_fn(|b| array::from_fn(|i| custodians[i].orders[slot].tick_bits[b])))
        .collect();
    let dual6 = &dual_bits[0..6];
    let mut elig_a: Vec<&[AuthWire]> = Vec::with_capacity(2 * n);
    let mut elig_b: Vec<&[AuthWire]> = Vec::with_capacity(2 * n);
    for slot in 0..n {
        elig_a.push(dual6);
        elig_b.push(&tbits_storage[slot]);
    }
    for slot in 0..n {
        elig_a.push(&tbits_storage[slot]);
        elig_b.push(dual6);
    }
    let elig_res = s.lt_bits_batch(&elig_a, &elig_b)?;
    let (higher, lower) = elig_res.split_at(n);

    // strict_i = buy_i ? higher_i : lower_i = lower_i + buy_i * (higher_i - lower_i).
    // at_i = 1 - higher_i - lower_i (disjoint).
    let diff_hl: Vec<AuthWire> = (0..n).map(|i| s.sub_wire(higher[i], lower[i])).collect();
    let b_diff = s.mul_batch(&buy_wires, &diff_hl)?;
    let strict_wires: Vec<AuthWire> = (0..n).map(|i| s.add_wire(lower[i], b_diff[i])).collect();
    let at_wires: Vec<AuthWire> = (0..n)
        .map(|i| s.sub_wire(s.sub_wire(s.unit, higher[i]), lower[i]))
        .collect();

    // Pass 1 (batched): strictly in-the-money full fills & total strict buy/sell volume.
    let buy_strict = s.mul_batch(&buy_wires, &strict_wires)?;
    let sell_strict: Vec<AuthWire> = (0..n)
        .map(|i| s.sub_wire(strict_wires[i], buy_strict[i]))
        .collect();
    let mut full_l = Vec::with_capacity(2 * n);
    let mut full_r = Vec::with_capacity(2 * n);
    full_l.extend_from_slice(&buy_strict);
    full_r.extend_from_slice(&qty_wires);
    full_l.extend_from_slice(&sell_strict);
    full_r.extend_from_slice(&qty_wires);
    let full_prods = s.mul_batch(&full_l, &full_r)?;
    let (full_buy, full_sell) = full_prods.split_at(n);
    let full_wires: Vec<AuthWire> = (0..n).map(|i| s.add_wire(full_buy[i], full_sell[i])).collect();

    let mut strict_buy_fp = s.zero_wire();
    let mut strict_sell_fp = s.zero_wire();
    for i in 0..n {
        strict_buy_fp = s.add_wire(strict_buy_fp, full_buy[i]);
        strict_sell_fp = s.add_wire(strict_sell_fp, full_sell[i]);
    }
    let strict_totals_bits = s.fp61_to_bits_batch(&[strict_buy_fp, strict_sell_fp])?;
    let (mut rem_buy, _) = s.sub_bits_with_borrow(&best_vol, &strict_totals_bits[0])?;
    let (mut rem_sell, _) = s.sub_bits_with_borrow(&best_vol, &strict_totals_bits[1])?;

    // Pass 2: marginal slot-priority partial fills (`min(qty_i, rem_side)` when `tick_i == dual`).
    let zero16_vec = vec![s.zero_wire(); 16];
    let mut fill_wires = Vec::with_capacity(n);
    for slot in 0..n {
        let buy_i = buy_wires[slot];
        let at_i = at_wires[slot];
        let rem = s.select_bits(buy_i, &rem_buy, &rem_sell)?;
        let mut qty28 = vec![s.zero_wire(); VOLUME_BITS];
        qty28[..16].copy_from_slice(&qbits_storage[slot]);
        let (diff, rem_lt_qty) = s.sub_bits_with_borrow(&rem, &qty28)?;
        // Since `allowed = min(qty, rem) <= qty < 2^16`, only low 16 bits are nonzero.
        let allowed16 = s.select_bits(rem_lt_qty, &rem[..16], &qbits_storage[slot])?;
        let marginal16 = s.select_bits(at_i, &allowed16, &zero16_vec)?;
        let rem_if_at = s.select_bits(rem_lt_qty, &zero_vol, &diff)?;
        let rem_after = s.select_bits(at_i, &rem_if_at, &rem)?;
        rem_buy = s.select_bits(buy_i, &rem_after, &rem_buy)?;
        rem_sell = s.select_bits(buy_i, &rem_sell, &rem_after)?;

        let marginal_fp = s.bits_to_fp(&marginal16);
        fill_wires.push(s.add_wire(full_wires[slot], marginal_fp));
    }

    // ------------------------------------------------------------------------
    // Phase 4: Final Active-Malicious Ext5 SPDZ MAC Verification & Reveal ->
    // Emit Byte-Exact `DarkFbaClearingCert`.
    // ------------------------------------------------------------------------
    let price_fp = s.bits_to_fp(&best_price);
    let dual_fp = s.bits_to_fp(&dual_bits);
    let volume_fp = s.bits_to_fp(&best_vol);

    let mut reveal_wires = Vec::with_capacity(3 + 4 * n);
    reveal_wires.push(price_fp);
    reveal_wires.push(dual_fp);
    reveal_wires.push(volume_fp);
    reveal_wires.extend_from_slice(&buy_wires);
    reveal_wires.extend_from_slice(&tick_wires);
    reveal_wires.extend_from_slice(&qty_wires);
    reveal_wires.extend_from_slice(&fill_wires);

    let opened = s.open_batch_and_verify(&reveal_wires, TamperPhase::ClearingReveal)?;
    let price = u8::try_from(opened[0].value()).map_err(|_| DarkFbaError::Encoding)?;
    let dual = u8::try_from(opened[1].value()).map_err(|_| DarkFbaError::Encoding)?;
    let volume = u32::try_from(opened[2].value()).map_err(|_| DarkFbaError::Encoding)?;

    let mut orders = Vec::with_capacity(n);
    let mut fills = Vec::with_capacity(n);
    for slot in 0..n {
        let buy_v = opened[3 + slot].value();
        let tick_v = opened[3 + n + slot].value();
        let qty_v = opened[3 + 2 * n + slot].value();
        let fill_v = opened[3 + 3 * n + slot].value();
        if buy_v > 1 || tick_v >= K as u64 || qty_v > u64::from(u16::MAX) || fill_v > u64::from(u16::MAX) {
            return Err(DarkFbaError::InvalidOrder { slot });
        }
        orders.push(Order {
            buy: buy_v == 1,
            tick: tick_v as u8,
            quantity: qty_v as u16,
        });
        fills.push(fill_v as u16);
    }

    let cert = DarkFbaClearingCert::from_cleared_book(
        batch_address,
        salt,
        orders,
        fills,
        price,
        dual,
        volume,
    )?;
    let cert_bytes = cert.to_bytes()?.len();
    let stats = DarkFbaClearStats {
        num_orders: n,
        authenticated_muls: s.authenticated_muls,
        triples_verified: s.total_triples_generated,
        spdz_mac_openings: s.open_seq as usize,
        cert_bytes,
        settle_ix_staged_bytes: 7,
        settle_ix_inline_bytes: 7 + 2 * n,
        witness_book_bytes: 32 + 3 * n,
    };
    Ok(DarkFbaClearOutput { cert, stats })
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
    /// The admission's word-AND gate count for the 64-order bench book (`bench_fba_admission`'s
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
    fn residual_trust_forged_clearing_rejected_across_1125_candidates() {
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
                Err(_) if start.elapsed() < Duration::from_secs(30) => {
                    std::thread::sleep(Duration::from_millis(5))
                }
                Err(e) => panic!("peer setup failed: {e}"),
            }
        };
        let previous = listener.accept().unwrap().0;
        for socket in [&previous, &next] {
            socket
                .set_read_timeout(Some(Duration::from_secs(30)))
                .unwrap();
            socket
                .set_write_timeout(Some(Duration::from_secs(30)))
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
        let mut children:Vec<_>=(0..3).map(|i|Command::new(std::env::current_exe().unwrap())
            .args(["--exact","dark_fba::isolated_roles::public_proof_from_three_independent_socket_roles"])
            .env(MODE,i.to_string()).env("DSIG_DARK_SOCKET_DIR",&scratch.0)
            .stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap()).collect();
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
        for child in children {
            let result = child.wait_with_output().unwrap();
            assert!(
                result.status.success(),
                "{} {}",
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

#[cfg(test)]
mod ext5_clearing_tests {
    use super::*;

    fn reference_clear(orders: &[Order]) -> (u8, u8, u32, Vec<u16>) {
        let (bids, asks) = histogram(orders);
        let HistogramScan {
            volume,
            first_best,
            first_cross,
        } = scan_histogram(&bids, &asks);
        let best_vol = u32::try_from(volume).unwrap();
        let mut fills = vec![0u16; orders.len()];
        let mut rem = [best_vol; 2];
        for (i, o) in orders.iter().enumerate() {
            let strict = if o.buy {
                o.tick > first_cross
            } else {
                o.tick < first_cross
            };
            if strict {
                fills[i] = o.quantity;
                rem[usize::from(o.buy)] -= u32::from(o.quantity);
            }
        }
        for (i, o) in orders.iter().enumerate() {
            if o.tick == first_cross {
                let side = usize::from(o.buy);
                let f = rem[side].min(u32::from(o.quantity)) as u16;
                fills[i] = f;
                rem[side] -= u32::from(f);
            }
        }
        assert_eq!(rem, [0, 0]);
        (first_best, first_cross, best_vol, fills)
    }

    fn sample_book(n: usize) -> Vec<Order> {
        (0..n)
            .map(|i| Order {
                buy: i % 2 == 0,
                tick: ((i * 19 + 7) % K) as u8,
                quantity: (1 + (i * 13 + 3) % 47) as u16,
            })
            .collect()
    }

    fn build_committee(orders: &[Order], seed: u8) -> [Ext5Custodian; 3] {
        let mut rng = XofRng::from_seed([seed; 32]);
        let mut custodians = setup_ext5_committee([2026, orders.len() as u64], &mut rng);
        for &o in orders {
            ingest_sealed_order(&mut custodians, o, &mut rng).unwrap();
        }
        custodians
    }

    #[test]
    fn funded_ext5_direct_payout_and_expiry() {
        use super::funded::*;
        let bid = Order { buy: true, tick: 5, quantity: 1 };
        let orders = [Order { buy: false, tick: 2, quantity: 1 }, bid, bid];
        let address = [0x42; 32];
        let salt = [0xa5; 32];
        let terms = Terms { lot: 10, base: 100, step: 5 };
        let locks = [0u8, 1, 2].map(|i| FundedOrder {
            order: orders[i as usize],
            held: Holdings {
                key: [i + 1; 32],
                owner: [i + 10; 32],
                goods: if i == 0 { 10 } else { 0 },
                quote: if i == 0 { 0 } else { 125 },
            },
            expiry: 8,
        });
        let freeze = |items: &[FundedOrder]| FundedBatch::freeze(address, salt, terms, items);
        let mut batch = freeze(&locks).unwrap();
        let cert = clear_ext5_fba(&build_committee(&orders, 7), address, salt).unwrap().cert;
        assert_eq!((cert.price, cert.dual), (2, 5));
        assert_eq!(cert.fills, [1, 1, 0]);
        let mut short = locks;
        short[1].held.quote -= 1;
        assert!(matches!(freeze(&short), Err(FundingError::WrongReserve)));
        assert!(matches!(freeze(&[locks[1]; 2]), Err(FundingError::DuplicateKey)));
        let mut edited = cert.clone();
        edited.fills.swap(1, 2);
        assert!(matches!(batch.settle(&edited, 7), Err(FundingError::InvalidCertificate(_))));
        assert_eq!(batch.recover(2, 7), Err(FundingError::StillLive));
        let issued = batch.settle(&cert, 7).unwrap();
        assert_eq!(issued, [
            Holdings { goods: 0, quote: 110, ..locks[0].held },
            Holdings { goods: 10, quote: 15, ..locks[1].held },
            locks[2].held,
        ]);
        assert_eq!(batch.settle(&cert, 7), Err(FundingError::SpentOrMissing));
        assert_eq!(batch.recover(1, 8), Err(FundingError::SpentOrMissing));

        let mut expired = freeze(&locks).unwrap();
        assert_eq!(expired.settle(&cert, 8), Err(FundingError::Expired));
        for (i, lock) in locks.iter().enumerate() {
            assert_eq!(expired.recover(i, 8), Ok(lock.held));
            assert_eq!(expired.recover(i, 8), Err(FundingError::SpentOrMissing));
        }
    }

    #[test]
    fn clearing_retries_and_distinct_admissions_use_separate_tapes() {
        let mut committee = build_committee(&sample_book(3), 7);
        let first_coin = |c: &[Ext5Custodian; 3], nonce: u8| {
            Ext5Session::new(c, &[0; 32], &[0; 32], &[nonce; 32]).joint_ext5_coin()
        };
        let original = first_coin(&committee, 1);
        assert_ne!(original, first_coin(&committee, 2));
        let order = Order { buy: true, tick: 63, quantity: u16::MAX };
        ingest_sealed_order(&mut committee, order, &mut XofRng::from_seed([8; 32])).unwrap();
        assert_ne!(original, first_coin(&committee, 1));
    }

    #[test]
    fn clears_16_64_and_256_orders_matching_reference_oracle_and_farkas_lock() {
        let batch_addr = [0x42u8; 32];
        let salt = [0xA5u8; 32];
        for &n in &[16usize, 64, 256] {
            let orders = sample_book(n);
            let custodians = build_committee(&orders, n as u8);
            let out = clear_ext5_fba(&custodians, batch_addr, salt).unwrap();
            let cert = &out.cert;

            let (exp_price, exp_dual, exp_vol, exp_fills) = reference_clear(&orders);
            assert_eq!(cert.price, exp_price, "N={n} price");
            assert_eq!(cert.dual, exp_dual, "N={n} dual");
            assert_eq!(cert.volume, exp_vol, "N={n} volume");
            assert_eq!(cert.fills, exp_fills, "N={n} fills");
            assert_eq!(cert.orders, orders, "N={n} orders");
            cert.verify().unwrap();
            assert!(cert.verify_farkas_unsat(), "N={n} Farkas UNSAT lock");
            for (dual, surplus) in [(cert.dual, cert.surplus), (0, 0), (255, 0), (cert.dual, 1)] {
                let mut trial = (*cert).clone();
                trial.dual = dual;
                trial.surplus = surplus;
                let (rows, weights) = trial.farkas_unsat_proof();
                assert_eq!(trial.verify_farkas_unsat(), dsig_certs::lrat_farkas::check_farkas_unsat(&rows, &weights));
            }

            // Check compact archival roundtrip and dreggference-darkfba wire encodings.
            let raw = cert.to_bytes().unwrap();
            assert_eq!(raw.len(), 148 + 5 * n);
            let decoded = DarkFbaClearingCert::from_bytes(&raw).unwrap();
            assert_eq!(&decoded, cert);

            let init_ix = cert.encode_init_ix().unwrap();
            assert_eq!(init_ix[0], 0);
            assert_eq!(u16::from_le_bytes([init_ix[1], init_ix[2]]) as usize, n);
            assert_eq!(&init_ix[3..35], &cert.book_root);

            let staged_ix = cert.encode_settle_ix_staged(16);
            assert_eq!(staged_ix[0], 1);
            assert_eq!(staged_ix[5], cert.price);
            assert_eq!(staged_ix[6], cert.dual);

            let inline_ix = cert.encode_settle_ix_inline(16);
            assert_eq!(inline_ix.len(), 7 + 2 * n);
            assert_eq!(&inline_ix[7..], cert.encode_fills_bytes().as_slice());

            let single_pkt_ix = cert.encode_settle_ix_single_packet().unwrap();
            assert_eq!(single_pkt_ix.len(), 43 + 3 * n);
            assert_eq!(single_pkt_ix[0], 2);
            assert_eq!(single_pkt_ix[1], cert.price);
            assert_eq!(single_pkt_ix[2], cert.dual);
            assert_eq!(&single_pkt_ix[11..], cert.encode_book_bytes().unwrap().as_slice());

            let witness_staged = cert.encode_witness_account(16, true).unwrap();
            assert_eq!(witness_staged.len(), 16 + 32 + 3 * n + 2 * n);

            let state = cert.expected_settled_state();
            assert_eq!(&state[0..4], DREGGFERENCE_FBA_MAGIC);
            assert_eq!(state[38], 1);
            assert_eq!(state[39], cert.price);
            assert_eq!(state[40], cert.dual);
            assert_eq!(u32::from_le_bytes(state[41..45].try_into().unwrap()), cert.volume);
            assert_eq!(&state[45..77], &cert.fill_root);
        }
    }

    #[test]
    fn rejects_tampered_custodian_mac() {
        let orders = sample_book(16);
        let batch_addr = [0x11u8; 32];
        let salt = [0x22u8; 32];
        let base = build_committee(&orders, 9);
        // Honest baseline succeeds.
        clear_ext5_fba(&base, batch_addr, salt).unwrap();

        let delta_ext = Ext5([Fp::new(13), Fp::new(29), Fp::ZERO, Fp::new(7), Fp::ONE]);

        for corrupt in 0..3 {
            // 1. Corrupt custodian's Ext5 MAC share on an order quantity.
            let mut c_mac = base.clone();
            c_mac[corrupt].tamper_order_mac(5, delta_ext);
            assert_eq!(
                clear_ext5_fba(&c_mac, batch_addr, salt).unwrap_err(),
                DarkFbaError::AuthenticationFailed { phase: TamperPhase::SpdzMacCheck },
                "custodian {corrupt} order MAC tamper"
            );

            // 2. Corrupt BOTH value share and forged MAC share on an order quantity.
            let mut c_both = base.clone();
            c_both[corrupt].tamper_order_value_and_mac(3, Fp::new(42), delta_ext);
            assert_eq!(
                clear_ext5_fba(&c_both, batch_addr, salt).unwrap_err(),
                DarkFbaError::AuthenticationFailed { phase: TamperPhase::SpdzMacCheck },
                "custodian {corrupt} simultaneous value+MAC forgery"
            );

            // 3. Corrupt an Ext5 MAC share on a histogram cell.
            let mut c_cell = base.clone();
            c_cell[corrupt].tamper_cell_mac(2, usize::from(orders[2].buy) * K + usize::from(orders[2].tick), delta_ext);
            assert_eq!(
                clear_ext5_fba(&c_cell, batch_addr, salt).unwrap_err(),
                DarkFbaError::AuthenticationFailed { phase: TamperPhase::SpdzMacCheck },
                "custodian {corrupt} histogram cell MAC tamper"
            );

            // 4. Corrupt custodian's global Ext5 MAC key share `alpha_own`.
            let mut c_key = base.clone();
            c_key[corrupt].tamper_mac_key(delta_ext);
            assert_eq!(
                clear_ext5_fba(&c_key, batch_addr, salt).unwrap_err(),
                DarkFbaError::AuthenticationFailed { phase: TamperPhase::SpdzMacCheck },
                "custodian {corrupt} MAC key tamper"
            );

            // 5. Inject a value deviation into a mid-circuit Beaver triple (caught by Ext5 sacrifice).
            let mut c_triple_val = base.clone();
            c_triple_val[corrupt].inject_triple_fault(17, Fp::ONE, Ext5::ZERO);
            assert_eq!(
                clear_ext5_fba(&c_triple_val, batch_addr, salt).unwrap_err(),
                DarkFbaError::AuthenticationFailed { phase: TamperPhase::BeaverTripleSacrifice },
                "custodian {corrupt} Beaver triple value deviation"
            );

            // 6. Inject a MAC deviation into a mid-circuit Beaver triple.
            let mut c_triple_mac = base.clone();
            c_triple_mac[corrupt].inject_triple_fault(23, Fp::ZERO, delta_ext);
            assert_eq!(
                clear_ext5_fba(&c_triple_mac, batch_addr, salt).unwrap_err(),
                DarkFbaError::AuthenticationFailed { phase: TamperPhase::BeaverTripleSacrifice },
                "custodian {corrupt} Beaver triple MAC deviation"
            );

            // 7. Inject a sacrifice `w_own` deviation during Beaver-triple refill.
            let mut c_w_fault = base.clone();
            c_w_fault[corrupt].inject_sacrifice_w_fault(delta_ext);
            assert_eq!(
                clear_ext5_fba(&c_w_fault, batch_addr, salt).unwrap_err(),
                DarkFbaError::AuthenticationFailed { phase: TamperPhase::BeaverTripleSacrifice },
                "custodian {corrupt} Beaver sacrifice w_own deviation"
            );
        }
    }

    #[test]
    fn changed_openings_abort_the_batch_and_sacrifice() {
        let committee = build_committee(&sample_book(4), 19);
        for party in 0..3 {
            let mut session = Ext5Session::new(&committee, &[0; 32], &[0; 32], &[4; 32]);
            for kind in [OpeningKind::Mask, OpeningKind::SacrificeValues, OpeningKind::SacrificeError] {
                session.extra_faults[party] = Some(ExtraTestFault::ChangeOpening(kind));
                assert_eq!(session.refill_triples(1), Err(DarkFbaError::AuthenticationFailed {
                    phase: TamperPhase::BeaverTripleSacrifice
                }));
                assert!(session.triples.is_empty());
            }
            session.extra_faults[party] = Some(ExtraTestFault::ChangeOpening(OpeningKind::MacError));
            let phase = TamperPhase::SpdzMacCheck;
            assert_eq!(session.open_batch_and_verify(&[], phase),
                Err(DarkFbaError::AuthenticationFailed { phase }));
        }
    }

    #[test]
    fn rejects_adjacent_triple_mac_cancellation() {
        let orders = sample_book(16);
        let batch_addr = [0x17u8; 32];
        let salt = [0x29u8; 32];
        let base = build_committee(&orders, 13);
        let delta = Ext5([Fp::new(41), Fp::new(7), Fp::new(19), Fp::ONE, Fp::new(3)]);
        for corrupt in 0..3 {
            // Inject `(+Delta, -Delta)` on `(triples[k].2[i].mac_own, triples[k+1].1[i].mac_own)`
            // which previously cancelled identically under overlapping monomial weights `chi^{k+4}`.
            let mut c = base.clone();
            c[corrupt].inject_adjacent_mac_cancel_fault(5, delta);
            assert_eq!(
                clear_ext5_fba(&c, batch_addr, salt).unwrap_err(),
                DarkFbaError::AuthenticationFailed { phase: TamperPhase::BeaverTripleSacrifice },
                "custodian {corrupt} adjacent triple (+Delta, -Delta) MAC cancellation"
            );
        }
    }

    #[test]
    fn rejects_non_canonical_fp61_share_bits() {
        let orders = sample_book(4);
        let batch_addr = [0x31u8; 32];
        let salt = [0x47u8; 32];
        let base = build_committee(&orders, 19);
        for corrupt in 0..3 {
            // Deterministic share vector `[7, 11, 13]` so every custodian has `x_owner + P < 2^61`,
            // congruent to `x_owner (mod P)` yet violating `< P`.
            let mut c = base.clone();
            c[corrupt].inject_non_canonical_fp61_bits();
            let mut s = Ext5Session::new(&c, &batch_addr, &salt, &[0x55; 32]);
            let wire = authenticate_replicated_fp(
                &s.keys,
                &mut s.tapes,
                [Fp::new(7), Fp::new(11), Fp::new(13)],
            );
            assert_eq!(
                s.fp61_to_bits_batch(&[wire]).unwrap_err(),
                DarkFbaError::AuthenticationFailed { phase: TamperPhase::SpdzMacCheck },
                "custodian {corrupt} non-canonical >= P share bit decomposition"
            );
        }
    }

    #[test]
    fn rejects_mev_underfill_of_in_the_money_order() {
        // Crossed book with strictly in-the-money buy (tick 50) and sell (tick 10),
        // plus marginal orders at tick 30.
        let orders = vec![
            Order { buy: true, tick: 50, quantity: 10 },
            Order { buy: true, tick: 30, quantity: 5 },
            Order { buy: false, tick: 10, quantity: 10 },
            Order { buy: false, tick: 30, quantity: 5 },
        ];
        let custodians = build_committee(&orders, 31);
        let honest = clear_ext5_fba(&custodians, [0x33; 32], [0x44; 32]).unwrap().cert;
        assert_eq!(honest.volume, 15);
        assert_eq!(honest.fills, vec![10, 5, 10, 5]);
        assert!(honest.verify_farkas_unsat());

        // MEV attack: underfill the strictly in-the-money buy (slot 0: 10 -> 9) and matching
        // sell (slot 2: 10 -> 9) to skim surplus, keeping fills balanced and individually rational.
        let mut forged = honest.clone();
        forged.fills[0] = 9;
        forged.fills[2] = 9;
        forged.volume = 14;
        forged.surplus = DarkFbaClearingCert::realized_surplus(&forged.orders, &forged.fills) as u64;
        forged.fill_root = compute_fill_root(
            &forged.batch_address,
            &forged.book_root,
            forged.price,
            forged.dual,
            forged.volume,
            &forged.encode_fills_bytes(),
        );
        assert!(
            forged.surplus < DarkFbaClearingCert::dual_upper_bound(forged.dual, &forged.orders),
            "MEV underfill creates strict positive duality gap"
        );
        assert_eq!(
            forged.verify(),
            Err(DarkFbaError::ComplementarySlacknessViolation { slot: 0 })
        );

        // MEV attack on strictly in-the-money sell (slot 2: 10 -> 9) while shifting buy fill to marginal slot.
        let mut forged_sell = honest.clone();
        forged_sell.fills[2] = 9;
        forged_sell.fills[1] = 4;
        forged_sell.volume = 14;
        forged_sell.surplus =
            DarkFbaClearingCert::realized_surplus(&forged_sell.orders, &forged_sell.fills) as u64;
        forged_sell.fill_root = compute_fill_root(
            &forged_sell.batch_address,
            &forged_sell.book_root,
            forged_sell.price,
            forged_sell.dual,
            forged_sell.volume,
            &forged_sell.encode_fills_bytes(),
        );
        assert_eq!(
            forged_sell.verify(),
            Err(DarkFbaError::ComplementarySlacknessViolation { slot: 2 })
        );
    }

    #[test]
    fn rejects_unbalanced_fills() {
        let orders = vec![
            Order { buy: true, tick: 40, quantity: 10 },
            Order { buy: true, tick: 25, quantity: 8 },
            Order { buy: false, tick: 15, quantity: 10 },
            Order { buy: false, tick: 25, quantity: 6 },
        ];
        let custodians = build_committee(&orders, 55);
        let honest = clear_ext5_fba(&custodians, [0x55; 32], [0x66; 32]).unwrap().cert;
        assert_eq!(honest.dual, 25);
        assert_eq!(honest.volume, 16);
        assert_eq!(honest.fills, vec![10, 6, 10, 6]);

        // Unbalanced buy > sell (inflate marginal buy fill from 6 -> 7, keeping 0 <= f <= Q and IR).
        let mut more_buys = honest.clone();
        more_buys.fills[1] = 7;
        more_buys.fill_root = compute_fill_root(
            &more_buys.batch_address,
            &more_buys.book_root,
            more_buys.price,
            more_buys.dual,
            more_buys.volume,
            &more_buys.encode_fills_bytes(),
        );
        assert_eq!(
            more_buys.verify(),
            Err(DarkFbaError::UnbalancedFills {
                buy_filled: 17,
                sell_filled: 16,
            })
        );

        // Unbalanced sell > buy (deflate marginal buy fill from 6 -> 5).
        let mut more_sells = honest.clone();
        more_sells.fills[1] = 5;
        more_sells.fill_root = compute_fill_root(
            &more_sells.batch_address,
            &more_sells.book_root,
            more_sells.price,
            more_sells.dual,
            more_sells.volume,
            &more_sells.encode_fills_bytes(),
        );
        assert_eq!(
            more_sells.verify(),
            Err(DarkFbaError::UnbalancedFills {
                buy_filled: 15,
                sell_filled: 16,
            })
        );
    }

    #[test]
    fn rejects_individual_rationality_marginal_priority_and_root_forgeries() {
        // Two marginal sells at tick 20 competing for remaining buy volume 3.
        let orders = vec![
            Order { buy: true, tick: 20, quantity: 3 },
            Order { buy: false, tick: 20, quantity: 2 },
            Order { buy: false, tick: 20, quantity: 2 },
        ];
        let custodians = build_committee(&orders, 77);
        let honest = clear_ext5_fba(&custodians, [0x77; 32], [0x88; 32]).unwrap().cert;
        assert_eq!(honest.fills, vec![3, 2, 1]);

        // Marginal slot-priority violation: give slot 1 fill=1 and slot 2 fill=2.
        let mut bad_prio = honest.clone();
        bad_prio.fills = vec![3, 1, 2];
        assert_eq!(
            bad_prio.verify(),
            Err(DarkFbaError::MarginalPriorityViolation { slot: 2 })
        );

        // Individual rationality violation: bump uniform payment price above buyer limit (20 -> 21).
        let mut bad_ir = honest.clone();
        bad_ir.price = 21;
        assert_eq!(
            bad_ir.verify(),
            Err(DarkFbaError::IndividualRationalityViolation { slot: 0 })
        );

        // Forged book_root & fill_root & truncated encoding.
        let mut bad_book = honest.clone();
        bad_book.book_root[0] ^= 1;
        assert_eq!(bad_book.verify(), Err(DarkFbaError::BookRootMismatch));

        let mut bad_fill = honest.clone();
        bad_fill.fill_root[31] ^= 1;
        assert_eq!(bad_fill.verify(), Err(DarkFbaError::FillRootMismatch));

        let mut raw = honest.to_bytes().unwrap();
        raw.pop();
        assert_eq!(DarkFbaClearingCert::from_bytes(&raw), Err(DarkFbaError::Encoding));
    }

    #[test]
    fn wire_limits_one_sided_books_and_maximum_surplus() {
        let bid = Order { buy: true, tick: 63, quantity: u16::MAX };
        let ask = Order { buy: false, tick: 0, quantity: u16::MAX };
        let pad = Order { buy: false, tick: 0, quantity: 0 };
        let cert = |orders, fills, price, dual, volume| {
            DarkFbaClearingCert::from_cleared_book([1; 32], [2; 32], orders, fills, price, dual, volume)
        };
        assert_eq!(cert(vec![], vec![], 64, 0, 0), Err(DarkFbaError::InvalidBatchSize));
        for (order, dual) in [(bid, 63), (ask, 0), (pad, 0)] {
            assert!(cert(vec![order], vec![0], 64, dual, 0).unwrap().verify_farkas_unsat());
        }
        assert!(Order { tick: 64, ..bid }.to_wire_bytes().is_err());
        assert!(Order::from_wire_bytes([1, 0, 0x80]).is_err());
        assert!(Order::from_wire_bytes([0, 0, 0x40]).is_err());
        let n = DREGGFERENCE_FBA_MAX_ORDERS;
        let orders = [vec![bid; n / 2], vec![ask; n / 2]].concat();
        let volume = (n / 2) as u32 * u32::from(u16::MAX);
        let max_book = cert(orders, vec![u16::MAX; n], 0, 0, volume).unwrap();
        assert_eq!(max_book.surplus, u64::from(volume) * 63);
    }

    #[test]
    fn handles_no_trade_and_zero_quantity_padding_orders() {
        let orders = vec![
            Order { buy: true, tick: 10, quantity: 5 },
            Order { buy: false, tick: 20, quantity: 7 },
            Order { buy: false, tick: 0, quantity: 0 },
            Order { buy: true, tick: 12, quantity: 3 },
        ];
        let custodians = build_committee(&orders, 88);
        let cert = clear_ext5_fba(&custodians, [0x99; 32], [0xAA; 32]).unwrap().cert;
        assert_eq!(cert.price, DREGGFERENCE_FBA_EMPTY_TICK);
        assert_eq!(cert.volume, 0);
        assert_eq!(cert.surplus, 0);
        assert_eq!(cert.fills, vec![0, 0, 0, 0]);
        cert.verify().unwrap();
        assert!(cert.verify_farkas_unsat());
    }
}
