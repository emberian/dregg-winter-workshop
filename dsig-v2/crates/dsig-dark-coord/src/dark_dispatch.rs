// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plants that serve a demand together, and tell nobody what they are (Lean `PanZk.Zkvm.ShieldedDispatch`, `DispatchPlan`, `DispatchShares`,
//! `DispatchCircuit`).
//!
//! `T` periods and `B` buses ([`Shape`]). A plant is on one bus, and runs at a level from 0 to 4 in each period; which level may follow which, and what each costs, are
//! its own tables ([`Plant`]). Prices are given, and there are proofs of two kinds:
//!
//! * a provider's ([`Provider::certify`]): that its plan is one its sealed plant can run, how far it is from a bound on all its plans at these prices, that a
//!   note is worth just what the plan is paid, and that its values are in the pieces it gave to the custodians;
//! * for each piece the proof of one custodian that holds it ([`Custodian::answer`]): the sum of that piece over the providers.
//!
//! The sums of the pieces add up to the demand, in words of twelve bits a bus, and to how far all plans together are from their bounds. [`verify`] compares
//! the first with the demand asked for, and the second with `epsilon` (Lean `accepted_dispatch`).
//!
//! **Custodians.** Any `threshold` of `seats` are enough ([`Committee`]). There is a piece for each set of `threshold - 1` of them, which all the others hold. So any
//! `threshold` of them hold every piece (Lean `any_t_have_all`), and fewer lack one, and see the same whatever the plans are (`fewer_see_nothing`). A custodian answers
//! alone, once, and multiplies nothing with anybody. [`collect`] takes for each piece the first answer whose proof holds: neither silence nor a wrong sum from
//! `seats - threshold` of them is in the way (`any_t_custodians_clear`), whatever the two numbers are.
//!
//! A provider may send pieces that are not those of its digests. A custodian sees that when they come ([`Custodian::ingest`]).

use std::sync::OnceLock;

use dreggference_wire::pool5::DrgPool5Note;
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::keccak::digest50_framed;
use dsig_field::rng::XofRng;
use dsig_slab::blinded_port::{digest50_pub_words, turboshake12_commit_trace};
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};

use crate::dark_fba::Epoch;
use crate::{Digest, Error};

/// Levels of a plant: 0 to 4.
pub const LEVELS: usize = 5;
/// Lean `shift`: four units at the highest price there may be.
const SHIFT: u64 = 1 << 17;
/// The highest price of a unit.
pub const MAX_PRICE: u16 = 1 << 15;
/// Demand of a bus in a period is below this.
pub const MAX_DEMAND: u16 = 1 << 12;
/// Lean `most`: plants of one dispatch. The circuits have room for [`room`].
const MOST: usize = 1023;
/// Lean `idle`: the steps to level 0.
const IDLE: u64 = 0x108421;
const PLANT_TAG: &[u8; 8] = b"DWPLANT1";
const PIECE_TAG: &[u8; 8] = b"DWPIECE1";
const SEAL: u8 = 0x1a;
/// Values that one seal has.
const PER_SEAL: usize = 11;

type Hash = [u8; 32];
type Salt = [u64; 4];

/// Periods, and buses in each.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Shape {
    pub periods: u16,
    pub buses: u16,
}

impl Shape {
    pub fn cells(&self) -> usize {
        usize::from(self.periods) * usize::from(self.buses)
    }
    /// Words of a period: one for five buses.
    fn groups(&self) -> usize {
        usize::from(self.buses).div_ceil(5)
    }
    /// A word for each period and five buses, and how far a plan is from its bound.
    fn values(&self) -> usize {
        usize::from(self.periods) * self.groups() + 1
    }
    fn seals(&self) -> usize {
        self.values().div_ceil(PER_SEAL)
    }
    fn width(&self) -> usize {
        PER_SEAL * self.seals()
    }
}

/// How many custodians there are, and how many of them are enough.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Committee {
    pub threshold: u8,
    pub seats: u8,
}

impl Committee {
    pub fn sound(&self) -> bool {
        self.threshold != 0 && self.threshold <= self.seats && self.seats <= 16
    }
    /// The sets of `threshold - 1` seats, each of which lacks the piece of its number (Lean `Committee.pieces`, in its order).
    pub fn pieces(&self) -> Vec<Vec<u8>> {
        fn choose(n: u8, k: u8) -> Vec<Vec<u8>> {
            match (n, k) {
                (_, 0) => vec![vec![]],
                (0, _) => vec![],
                _ => {
                    let with = choose(n - 1, k - 1).into_iter().map(|mut a| {
                        a.push(n - 1);
                        a
                    });
                    choose(n - 1, k).into_iter().chain(with).collect()
                }
            }
        }
        if self.sound() { choose(self.seats, self.threshold - 1) } else { vec![] }
    }
    fn held_by(&self, seat: u8) -> Vec<usize> {
        self.pieces().iter().enumerate().filter(|(_, lack)| !lack.contains(&seat)).map(|(a, _)| a).collect()
    }
}

/// A provider's circuit: the shape, the pieces, and Lean's `planCircuit` of them.
const PLANS: &[(Shape, usize, &[u8])] = &[
    (Shape { periods: 3, buses: 2 }, 3, include_bytes!("../descriptors/dispatch_plan_3x2_3.slbc")),
    (Shape { periods: 4, buses: 3 }, 3, include_bytes!("../descriptors/dispatch_plan_4x3_3.slbc")),
    (Shape { periods: 4, buses: 3 }, 10, include_bytes!("../descriptors/dispatch_plan_4x3_10.slbc")),
    (Shape { periods: 24, buses: 3 }, 3, include_bytes!("../descriptors/dispatch_plan_24x3_3.slbc")),
];
/// A custodian's circuit: the seals of a piece, the providers it has room for, and Lean's `sumCircuit` of them.
const SUMS: &[(usize, usize, &[u8])] = &[
    (1, 4, include_bytes!("../descriptors/dispatch_sum_1x4.slbc")),
    (1, 32, include_bytes!("../descriptors/dispatch_sum_1x32.slbc")),
    (1, 256, include_bytes!("../descriptors/dispatch_sum_1x256.slbc")),
    (3, 4, include_bytes!("../descriptors/dispatch_sum_3x4.slbc")),
    (3, 32, include_bytes!("../descriptors/dispatch_sum_3x32.slbc")),
    (3, 256, include_bytes!("../descriptors/dispatch_sum_3x256.slbc")),
];

fn load(bytes: &[u8]) -> LoadedSlabCircuit {
    LoadedSlabCircuit::from_slbc_bytes(bytes).expect("a circuit that Lean emits loads")
}

/// The circuit of a provider in a dispatch of this shape with these custodians, when it is among those emitted.
pub fn plan_circuit(shape: Shape, committee: Committee) -> Option<&'static LoadedSlabCircuit> {
    static LOADED: [OnceLock<LoadedSlabCircuit>; PLANS.len()] = [const { OnceLock::new() }; PLANS.len()];
    let pieces = committee.pieces().len();
    let i = PLANS.iter().position(|(s, p, _)| (*s, *p) == (shape, pieces))?;
    Some(LOADED[i].get_or_init(|| load(PLANS[i].2)))
}

fn sum_circuit(seals: usize, providers: usize) -> Option<(usize, &'static LoadedSlabCircuit)> {
    static LOADED: [OnceLock<LoadedSlabCircuit>; SUMS.len()] = [const { OnceLock::new() }; SUMS.len()];
    let i = SUMS.iter().position(|(c, m, _)| *c == seals && providers <= *m)?;
    Some((SUMS[i].1, LOADED[i].get_or_init(|| load(SUMS[i].2))))
}

/// The most providers that a dispatch of this shape has room for.
pub fn room(shape: Shape) -> usize {
    SUMS.iter().filter(|s| s.0 == shape.seals()).map(|s| s.1).max().unwrap_or(0).min(MOST)
}

/// The digest of all circuits that a dispatch of this shape is checked with.
pub fn circuits_digest(shape: Shape, committee: Committee) -> Option<Digest> {
    let plan = plan_circuit(shape, committee)?.digest50();
    let sums = SUMS.iter().filter(|s| s.0 == shape.seals()).map(|s| sum_circuit(s.0, s.1).expect("it is there").1.digest50().to_vec()).collect::<Vec<_>>();
    Some(digest50_framed(b"dark-dispatch/circuits/v2", &[&plan[..], &sums.concat()]))
}

/// A plant (Lean `Plant`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plant {
    pub bus: u16,
    /// The level it comes from.
    pub initial: u8,
    /// Bit `5 p + n`: level `n` may follow level `p`.
    pub on: u64,
    /// The same, in a period before which the plant was not there.
    pub start: u64,
    /// Bit `t`: it is there in period `t`.
    pub available: u64,
    /// What a period at level 1, 2, 3 and 4 costs.
    pub cost: [u16; 4],
}

/// A plant that is off or between two levels, and changes by so much a period.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    pub minimum: u8,
    pub capacity: u8,
    pub up: u8,
    pub down: u8,
}

impl Plant {
    /// A plant with `limits`. After a period in which it is not there it starts at any level.
    pub fn limited(bus: u16, initial: u8, limits: Limits, available: u64, cost: [u16; 4]) -> Self {
        let Limits { minimum, capacity, up, down } = limits;
        let table = |fits: &dyn Fn(u8, u8) -> bool| {
            let steps = (0..LEVELS as u8).flat_map(|p| (0..LEVELS as u8).map(move |n| (p, n)));
            steps.filter(|(p, n)| (*n == 0 || (minimum <= *n && *n <= capacity)) && fits(*p, *n)).fold(0, |t, (p, n)| t | 1 << (5 * p + n))
        };
        Plant { bus, initial, on: table(&|p, n| n <= p + up && p <= n + down), start: table(&|_, _| true), available, cost }
    }

    fn steps(&self, t: usize) -> u64 {
        let there = |t: usize| self.available >> t & 1 == 1;
        match (there(t), t == 0 || there(t - 1)) {
            (false, _) => IDLE,
            (true, true) => self.on,
            (true, false) => self.start,
        }
    }
    fn step(&self, t: usize, p: u8, n: u8) -> bool {
        self.steps(t) >> (5 * p + n) & 1 == 1
    }
    fn cost_of(&self, n: u8) -> u64 {
        if n == 0 { 0 } else { self.cost[usize::from(n) - 1].into() }
    }
    fn words(&self) -> [u64; 6] {
        let cost = self.cost.iter().rev().fold(0, |w, c| w << 16 | u64::from(*c));
        [self.bus.into(), self.initial.into(), self.on, self.start, self.available, cost]
    }

    /// The least that any plan costs from each period and level on, less what it is paid and with the shifts, and a plan that costs it.
    fn solve(&self, m: &Market) -> (Vec<[u64; LEVELS]>, Vec<u8>) {
        /// Over what any plan costs.
        const NONE: u64 = 1 << 32;
        let periods = usize::from(m.shape.periods);
        let (mut dp, mut choice) = (vec![[NONE; LEVELS]; periods + 1], vec![[0u8; LEVELS]; periods]);
        dp[periods] = [0; LEVELS];
        for t in (0..periods).rev() {
            for p in 0..LEVELS as u8 {
                for n in (0..LEVELS as u8).filter(|n| self.step(t, p, *n)) {
                    let all = self.cost_of(n) + SHIFT + dp[t + 1][usize::from(n)] - u64::from(n) * u64::from(m.price(t, self.bus));
                    if all < dp[t][usize::from(p)] {
                        (dp[t][usize::from(p)], choice[t][usize::from(p)]) = (all, n);
                    }
                }
            }
        }
        let mut level = self.initial;
        let plan = choice.iter().map(|c| {
            level = c[usize::from(level)];
            level
        });
        let plan = plan.collect();
        dp.truncate(periods);
        (dp, plan)
    }
}

/// What is asked for, and the prices that answer it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Market {
    pub shape: Shape,
    pub epoch: Epoch,
    /// Of each bus in the first period, then of each in the next.
    pub prices: Vec<u16>,
    pub demand: Vec<u16>,
    /// How far from the least cost the dispatch may be.
    pub epsilon: u32,
    /// Of the providers' notes.
    pub asset: Hash,
}

impl Market {
    fn check(&self, committee: Committee) -> Result<&'static LoadedSlabCircuit, Error> {
        let n = self.shape.cells();
        let ok = self.prices.len() == n && self.demand.len() == n && self.prices.iter().all(|p| *p <= MAX_PRICE) && self.demand.iter().all(|d| *d < MAX_DEMAND);
        plan_circuit(self.shape, committee).filter(|_| ok).ok_or(Error::Shape)
    }
    fn price(&self, t: usize, bus: u16) -> u16 {
        self.prices[t * usize::from(self.shape.buses) + usize::from(bus)]
    }
    /// Everything about it, for what a proof is bound to.
    fn digest(&self, committee: Committee) -> Digest {
        let words = |l: &[u16]| l.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
        let shape = [self.shape.periods, self.shape.buses, committee.threshold.into(), committee.seats.into()];
        let epoch: Vec<u8> = self.epoch.iter().flat_map(|w| w.to_le_bytes()).collect();
        digest50_framed(b"dark-dispatch/market/v2", &[&words(&shape), &epoch, &words(&self.prices), &words(&self.demand), &self.epsilon.to_le_bytes(), &self.asset])
    }
    /// Lean `wanted`: the demand of the buses from `5 g` on in period `t`.
    fn wanted(&self, t: usize, g: usize) -> u64 {
        let buses = usize::from(self.shape.buses);
        (0..5).filter(|j| 5 * g + j < buses).map(|j| u64::from(self.demand[t * buses + 5 * g + j]) << (12 * j)).sum()
    }
    fn plan_words(&self, place: usize, plant: &Digest, cm: &Hash, pieces: &[Digest]) -> Vec<u64> {
        let mut w = vec![self.epoch[0], self.epoch[1], place as u64];
        w.extend(self.prices.iter().map(|p| u64::from(*p)));
        w.extend(digest50_pub_words(plant));
        w.extend(words32(&self.asset));
        w.extend(words32(cm));
        pieces.iter().for_each(|d| w.extend(digest50_pub_words(d)));
        w
    }
}

fn words32(h: &Hash) -> [u64; 4] {
    std::array::from_fn(|i| u64::from_le_bytes(h[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

fn message(tag: &[u8; 8], words: &[u64]) -> Vec<u8> {
    tag.iter().copied().chain(words.iter().flat_map(|w| w.to_le_bytes())).collect()
}

/// The words of a seal's hash, and its digest.
fn sealed(tag: &[u8; 8], words: &[u64]) -> (Vec<u64>, Digest) {
    let trace = turboshake12_commit_trace(&message(tag, words), SEAL).expect("a seal is one block");
    let mut d = [0; 50];
    for (c, w) in d.chunks_mut(8).zip(trace[300..306].iter().chain([&trace[325]])) {
        c.copy_from_slice(&w.to_le_bytes()[..c.len()]);
    }
    (trace, d)
}

fn plant_words(epoch: Epoch, place: usize, plant: &Plant, salt: &Salt) -> Vec<u64> {
    [&[epoch[0], epoch[1], place as u64][..], &plant.words(), salt].concat()
}

fn piece_words(values: &[u64], seal: usize, salt: &Salt) -> Vec<u64> {
    [&values[PER_SEAL * seal..PER_SEAL * (seal + 1)], salt].concat()
}

/// A plant, its place among the providers, and the salt of its seal.
pub struct Provider {
    plant: Plant,
    salt: Salt,
    place: usize,
}

/// What a provider makes public when there are prices: its note, the digests of its pieces, one piece after the other, and the proof.
#[derive(Clone)]
pub struct PlanCertificate {
    pub cm: Hash,
    pub pieces: Vec<Digest>,
    pub proof: SlabCircuitProof,
}

/// A piece of a provider's values, with the salts of its seals.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Piece {
    pub number: usize,
    values: Vec<u64>,
    salts: Vec<Salt>,
}

/// What a provider sends one custodian, and nobody else: the pieces that it holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Packet(pub Vec<Piece>);

/// Who takes the credit, and the salt of the note.
#[derive(Clone, Copy)]
pub struct Payee {
    pub owner: Hash,
    pub salt: [u8; 24],
}

impl Provider {
    /// Seal a plant for the provider at `place`.
    pub fn enroll(shape: Shape, epoch: Epoch, place: usize, plant: Plant, rng: &mut XofRng) -> Result<(Self, Digest), Error> {
        let fits = plant.bus < shape.buses && usize::from(plant.initial) < LEVELS && shape.periods <= 64 && plant.on >> 25 == 0 && plant.start >> 25 == 0;
        if !fits {
            return Err(Error::Admission);
        }
        let salt = std::array::from_fn(|_| rng.next_u64());
        let digest = sealed(PLANT_TAG, &plant_words(epoch, place, &plant, &salt)).1;
        Ok((Provider { plant, salt, place }, digest))
    }

    /// The plan `plan`, or the best one at these prices: its proof, what each custodian gets, and the note. The bound is on all plans, so one that is not
    /// the best has a proof too, which says by how much it is not.
    pub fn certify(
        &self, m: &Market, committee: Committee, plan: Option<&[u8]>, to: Payee, profile: BinZkProfile, rng: &mut XofRng,
    ) -> Result<(PlanCertificate, Vec<Packet>, DrgPool5Note), Error> {
        let circuit = m.check(committee)?;
        let (v, shape) = (&self.plant, m.shape);
        let (dp, best) = v.solve(m);
        let q = plan.unwrap_or(&best);
        let before = |t: usize| if t == 0 { v.initial } else { q[t - 1] };
        if q.len() != usize::from(shape.periods) || (0..q.len()).any(|t| usize::from(q[t]) >= LEVELS || !v.step(t, before(t), q[t])) {
            return Err(Error::Admission);
        }
        let spent: u64 = q.iter().map(|n| v.cost_of(*n) + SHIFT).sum();
        let paid: u64 = q.iter().enumerate().map(|(t, n)| u64::from(*n) * u64::from(m.price(t, v.bus))).sum();
        let over = spent.checked_sub(paid + dp[0][usize::from(v.initial)]).ok_or(Error::Certificate)?;

        // The values, and their pieces.
        let mut values = Vec::with_capacity(shape.width());
        for n in q {
            values.extend((0..shape.groups()).map(|g| if usize::from(v.bus) / 5 == g { u64::from(*n) << (12 * (v.bus % 5)) } else { 0 }));
        }
        values.push(over);
        values.resize(shape.width(), 0);
        let count = committee.pieces().len();
        let mut pieces: Vec<Piece> = (0..count).map(|number| Piece {
            number,
            values: (0..shape.width()).map(|_| rng.next_u64()).collect(),
            salts: (0..shape.seals()).map(|_| std::array::from_fn(|_| rng.next_u64())).collect(),
        }).collect();
        for k in 0..shape.width() {
            let others = pieces[1..].iter().fold(0u64, |s, p| s.wrapping_add(p.values[k]));
            pieces[0].values[k] = values[k].wrapping_sub(others);
        }
        let note = DrgPool5Note::standard(m.asset, paid, to.owner, to.salt);
        let digests: Vec<Digest> = pieces.iter().flat_map(|p| (0..shape.seals()).map(|c| sealed(PIECE_TAG, &piece_words(&p.values, c, &p.salts[c])).1)).collect();
        let head = [m.epoch[0], m.epoch[1], self.place as u64];

        let trace = Trace::plan(m, v, &self.salt, head, q, &dp, over, &note, &values, &pieces);
        let plant = sealed(PLANT_TAG, &plant_words(m.epoch, self.place, v, &self.salt)).1;
        let (cm, place) = (note.commitment(), self.place);
        let public = m.plan_words(place, &plant, &cm, &digests);
        let mut witness = public.clone();
        witness.extend(trace.0);
        let proof = prove_slab_circuit(circuit, &public, &witness, &plan_binding(m, committee, place), profile, Destination::Offchain, rng).map_err(|_| Error::Certificate)?;
        let packets = (0..committee.seats).map(|seat| Packet(committee.held_by(seat).into_iter().map(|a| pieces[a].clone()).collect())).collect();
        Ok((PlanCertificate { cm, pieces: digests, proof }, packets, note))
    }
}

fn plan_binding(m: &Market, committee: Committee, place: usize) -> Digest {
    digest50_framed(b"dark-dispatch/plan/v2", &[&m.digest(committee), &(place as u64).to_le_bytes()])
}

/// The words of a trace, in the order in which Lean's builders allocate them.
struct Trace(Vec<u64>);

const ALL: u64 = u64::MAX;

fn mask(on: bool) -> u64 {
    if on { ALL } else { 0 }
}

/// The carries out of each bit of `a + b + first`.
fn carries(a: u64, b: u64, first: u64) -> u64 {
    let s = a.wrapping_add(b).wrapping_add(first);
    a & b | (a ^ b) & (a ^ b ^ s)
}

impl Trace {
    fn push(&mut self, x: u64) -> u64 {
        self.0.push(x);
        x
    }
    /// `oneHotW`.
    fn choose(&mut self, k: usize, l: usize) {
        (0..k).for_each(|i| self.0.extend([mask(i == l), mask(i >= l)]));
    }
    /// `pickW`.
    fn pick(&mut self, k: usize, l: usize, x: u64) -> u64 {
        self.0.extend((0..k).map(|i| if i < l { 0 } else { x }));
        x
    }
    /// `addModW`.
    fn add(&mut self, a: u64, b: u64) -> u64 {
        self.push(carries(a, b, 0));
        self.push(a.wrapping_add(b))
    }

    /// Lean `planBody`.
    #[allow(clippy::too_many_arguments)]
    fn plan(m: &Market, v: &Plant, salt: &Salt, head: [u64; 3], q: &[u8], dp: &[[u64; LEVELS]], over: u64, note: &DrgPool5Note, values: &[u64], pieces: &[Piece]) -> Self {
        let (shape, buses, bus) = (m.shape, usize::from(m.shape.buses), usize::from(v.bus));
        let mut w = Trace(vec![0, SHIFT]);
        w.choose(buses, bus);
        w.pick(buses, bus, bus as u64);
        let initial = usize::from(v.initial);
        w.choose(LEVELS, initial);
        w.pick(LEVELS, initial, initial as u64);
        w.0.extend(&v.words()[2..]);
        w.0.extend(salt);
        w.0.extend(sealed(PLANT_TAG, &[&head[..], &v.words(), salt].concat()).0);
        // `costsW`.
        let costs: [u64; LEVELS] = std::array::from_fn(|n| v.cost_of(n as u8) + SHIFT);
        for (n, c) in costs.iter().enumerate() {
            if n != 0 {
                w.push(c - SHIFT);
            }
            w.push(*c);
        }
        w.0.extend(dp.as_flattened());
        // `periodW`, period by period.
        let (mut paid, mut spent, mut from_) = (0, 0, initial);
        for (t, n) in q.iter().enumerate() {
            let there = |t: usize| v.available >> t & 1 == 1;
            w.push(mask(there(t)));
            if t != 0 {
                w.push(mask(there(t - 1)));
                w.push(if there(t - 1) { v.on } else { v.start });
            }
            let steps = w.push(v.steps(t));
            let price = w.pick(buses, bus, m.price(t, v.bus).into());
            (1..LEVELS as u64).for_each(|k| w.0.push(k * price));
            for n in 0..LEVELS {
                let after = dp.get(t + 1).map(|d| d[n]);
                let right = costs[n] + after.unwrap_or(0);
                let room = w.push(right - n as u64 * price);
                w.push(right);
                if after.is_some() {
                    w.push(right);
                }
                for (p, d) in dp[t].iter().enumerate() {
                    let on = w.push(mask(steps >> (5 * p + n) & 1 == 1));
                    let least = w.push(on & d);
                    w.push(carries(room, !least, 1));
                }
            }
            let l = usize::from(*n);
            w.choose(LEVELS, l);
            let row = w.pick(LEVELS, from_, steps >> (5 * from_));
            w.pick(LEVELS, l, row >> l);
            w.pick(LEVELS, l, costs[l]);
            spent = w.push(spent + costs[l]);
            w.pick(LEVELS, l, l as u64 * price);
            paid = w.push(paid + l as u64 * price);
            w.pick(LEVELS, l, l as u64);
            (0..shape.groups()).for_each(|g| {
                w.pick(buses, bus, values[t * shape.groups() + g]);
            });
            from_ = l;
        }
        let low = w.pick(LEVELS, initial, dp[0][initial]);
        w.0.extend([over, low + paid, low + paid + over]);
        debug_assert_eq!(low + paid + over, spent);
        // The note.
        w.0.extend(words32(&note.owner_root));
        w.0.extend([0; 4]);
        w.0.extend(note.salt.chunks(8).map(|c| u64::from_le_bytes(c.try_into().expect("8 bytes"))));
        w.0.extend(&turboshake12_commit_trace(&note.preimage(), 0x1f).expect("a note is one block")[..325]);
        // The pieces.
        pieces.iter().for_each(|p| w.0.extend(&p.values));
        for p in pieces {
            for (c, salt) in p.salts.iter().enumerate() {
                w.0.extend(salt);
                w.0.extend(sealed(PIECE_TAG, &piece_words(&p.values, c, salt)).0);
            }
        }
        for k in 0..shape.width() {
            pieces.iter().fold(0, |s, p| w.add(s, p.values[k]));
        }
        w
    }

    /// Lean `sumCircuit`, of the pieces `held` of the first providers of `room`.
    fn sum(seals: usize, room: usize, held: &[&Piece], digests: &[Vec<Digest>]) -> (Self, Vec<u64>) {
        let width = PER_SEAL * seals;
        let (mut w, mut total) = (Trace(vec![]), vec![0u64; width]);
        let none = Piece { number: 0, values: vec![0; width], salts: vec![[0; 4]; seals] };
        for i in 0..room {
            let p = held.get(i).copied().unwrap_or(&none);
            w.0.extend(&total);
            w.push(mask(i < held.len()));
            (0..seals).for_each(|c| w.0.extend(digests.get(i).map_or([0; 7], |d| digest50_pub_words(&d[c]))));
            w.0.extend(&p.values);
            for (c, salt) in p.salts.iter().enumerate() {
                w.0.extend(salt);
                w.0.extend(sealed(PIECE_TAG, &piece_words(&p.values, c, salt)).0);
            }
            for (s, x) in total.iter_mut().zip(&p.values) {
                *s = w.add(*s, *x);
            }
        }
        w.0.extend(&total);
        (w, total)
    }
}

/// A piece's sum over the providers, with the proof of one custodian that holds it.
#[derive(Clone)]
pub struct PieceSum {
    pub total: Vec<u64>,
    pub proof: SlabCircuitProof,
}

/// The digests of piece `a`, of each provider.
fn column(shape: Shape, plans: &[PlanCertificate], a: usize) -> Vec<Vec<Digest>> {
    plans.iter().map(|p| p.pieces[a * shape.seals()..(a + 1) * shape.seals()].to_vec()).collect()
}

/// Lean `sumPub`.
fn sum_words(shape: Shape, room: usize, digests: &[Vec<Digest>], total: &[u64]) -> Vec<u64> {
    let mut w = vec![0; shape.width()];
    for i in 0..room {
        w.push(mask(i < digests.len()));
        (0..shape.seals()).for_each(|c| w.extend(digests.get(i).map_or([0; 7], |d| digest50_pub_words(&d[c]))));
    }
    w.extend(total);
    w
}

fn sum_binding(m: &Market, committee: Committee, a: usize) -> Digest {
    digest50_framed(b"dark-dispatch/sum/v2", &[&m.digest(committee), &(a as u64).to_le_bytes()])
}

/// Whether the certificates are as many as a dispatch takes, and have the digests of all pieces.
fn check_plans(m: &Market, committee: Committee, plans: &[PlanCertificate]) -> Result<(), Error> {
    m.check(committee)?;
    let digests = committee.pieces().len() * m.shape.seals();
    if plans.is_empty() || plans.len() > room(m.shape) || plans.iter().any(|p| p.pieces.len() != digests) {
        return Err(Error::Shape);
    }
    Ok(())
}

/// A custodian, and the pieces it has of each provider.
#[derive(Clone)]
pub struct Custodian {
    seat: u8,
    committee: Committee,
    shape: Shape,
    held: Vec<Packet>,
}

impl Custodian {
    pub fn new(seat: u8, committee: Committee, shape: Shape) -> Result<Self, Error> {
        if !committee.sound() || seat >= committee.seats {
            return Err(Error::Shape);
        }
        Ok(Custodian { seat, committee, shape, held: vec![] })
    }

    /// Take the next provider's packet, when it is the pieces of its public digests that this seat holds. A custodian that holds one of them can give it on to another
    /// that holds it too.
    pub fn ingest(&mut self, plan: &PlanCertificate, packet: Packet) -> Result<(), Error> {
        let (seals, holds) = (self.shape.seals(), self.committee.held_by(self.seat));
        let is = |p: &Piece| {
            p.values.len() == self.shape.width() && p.salts.len() == seals
                && (0..seals).all(|c| plan.pieces.get(p.number * seals + c) == Some(&sealed(PIECE_TAG, &piece_words(&p.values, c, &p.salts[c])).1))
        };
        if !packet.0.iter().map(|p| p.number).eq(holds) || !packet.0.iter().all(is) {
            return Err(Error::Share);
        }
        self.held.push(packet);
        Ok(())
    }

    /// The pieces that this seat answers for.
    pub fn holds(&self) -> Vec<usize> {
        self.committee.held_by(self.seat)
    }

    /// The sum of piece `a` over the providers `plans`, whose packets came in this order.
    pub fn answer(&self, m: &Market, plans: &[PlanCertificate], a: usize, profile: BinZkProfile, rng: &mut XofRng) -> Result<PieceSum, Error> {
        check_plans(m, self.committee, plans)?;
        let held: Option<Vec<&Piece>> = self.held.iter().map(|p| p.0.iter().find(|p| p.number == a)).collect();
        let held = held.filter(|h| h.len() == plans.len()).ok_or(Error::Share)?;
        let seals = m.shape.seals();
        let (room, circuit) = sum_circuit(seals, plans.len()).ok_or(Error::Shape)?;
        let digests = column(m.shape, plans, a);
        let (trace, total) = Trace::sum(seals, room, &held, &digests);
        let public = sum_words(m.shape, room, &digests, &total);
        let proof = prove_slab_circuit(circuit, &public, &trace.0, &sum_binding(m, self.committee, a), profile, Destination::Offchain, rng);
        Ok(PieceSum { total, proof: proof.map_err(|_| Error::Certificate)? })
    }
}

/// Whether `s` is the sum of piece `a` over `plans`.
pub fn verify_sum(m: &Market, committee: Committee, plans: &[PlanCertificate], a: usize, s: &PieceSum, profile: BinZkProfile) -> Result<(), Error> {
    check_plans(m, committee, plans)?;
    if a >= committee.pieces().len() || s.total.len() != m.shape.width() {
        return Err(Error::Shape);
    }
    let (room, circuit) = sum_circuit(m.shape.seals(), plans.len()).ok_or(Error::Shape)?;
    let public = sum_words(m.shape, room, &column(m.shape, plans, a), &s.total);
    verify_slab_circuit(circuit, &public, &sum_binding(m, committee, a), profile, Destination::Offchain, &s.proof).map_err(|_| Error::Certificate)
}

/// The sum of every piece, in order.
#[derive(Clone)]
pub struct Balance(pub Vec<PieceSum>);

/// Take for each piece the first answer whose proof holds. An answer is a piece's number and its sum, from whomever. `Err` is a piece without one.
pub fn collect(m: &Market, committee: Committee, plans: &[PlanCertificate], answers: impl IntoIterator<Item = (usize, PieceSum)>, profile: BinZkProfile) -> Result<Balance, Error> {
    let mut sums: Vec<Option<PieceSum>> = vec![None; committee.pieces().len()];
    for (a, s) in answers {
        if sums.get(a).is_some_and(Option::is_none) && verify_sum(m, committee, plans, a, &s, profile).is_ok() {
            sums[a] = Some(s);
        }
    }
    sums.into_iter().collect::<Option<_>>().map(Balance).ok_or(Error::Share)
}

/// Check that these providers, whose sealed plants are `plants`, serve the demand of `m` within `epsilon` of the least cost (Lean `accepted_dispatch`).
pub fn verify(m: &Market, committee: Committee, plants: &[Digest], plans: &[PlanCertificate], balance: &Balance, profile: BinZkProfile) -> Result<(), Error> {
    check_plans(m, committee, plans)?;
    if plants.len() != plans.len() || balance.0.len() != committee.pieces().len() {
        return Err(Error::Shape);
    }
    if gap(m, balance)? > m.epsilon.into() {
        return Err(Error::Certificate);
    }
    let circuit = m.check(committee)?;
    for (place, (plant, c)) in plants.iter().zip(plans).enumerate() {
        verify_slab_circuit(circuit, &m.plan_words(place, plant, &c.cm, &c.pieces), &plan_binding(m, committee, place), profile, Destination::Offchain, &c.proof).map_err(|_| Error::Certificate)?;
    }
    balance.0.iter().enumerate().try_for_each(|(a, s)| verify_sum(m, committee, plans, a, s, profile))
}

/// How far the plans are from their bounds together, when they serve the demand.
pub fn gap(m: &Market, balance: &Balance) -> Result<u64, Error> {
    if balance.0.iter().any(|s| s.total.len() != m.shape.width()) {
        return Err(Error::Shape);
    }
    let all = |k: usize| balance.0.iter().fold(0u64, |x, s| x.wrapping_add(s.total[k]));
    let groups = m.shape.groups();
    let serves = (0..m.shape.values() - 1).all(|k| all(k) == m.wanted(k / groups, k % groups));
    if serves { Ok(all(m.shape.values() - 1)) } else { Err(Error::Certificate) }
}

#[cfg(test)]
#[path = "dark_dispatch_tests.rs"]
mod tests;
