//! Three periods, two isolated buses, integer 0..=4 output. Each provider
//! computes a five-state backward Bellman table privately. Bellman inequalities
//! certify lower bounds even when the submitted primal plan has a positive gap.
use crate::circuit::{Bits, Circuit, Clear, Replicated, Shares, share_word};
use crate::committee::{Channels, Physical, Role};
use crate::dark_fba::Epoch;
use crate::poseidon2;
use crate::proof;
use crate::witness::Fill;
use crate::tape_loader::{Pinned, PinnedWitness};
use crate::{Digest, Error, Proof};
use dsig_field::{Fp, keccak::hash_leaf, rng::XofRng};
use std::array;

const T: usize = 3;
const B: usize = 2;
const Q: usize = 4;
const SHIFT: u64 = 4 * 32768;
const PORT: usize = 7; // packed injections, cost, shifted lower bound, four salt words
const PLANT_TAG: u64 = 0x554301;
const PORT_TAG: u64 = 0x554302;

#[derive(Clone, Copy)]
pub struct Plant {
    pub bus: u8,
    pub minimum: u8,
    pub capacity: u8,
    pub up: u8,
    pub down: u8,
    pub initial: u8,
    pub available: [bool; T],
    pub first_width: u8,
    pub marginal: [u8; 2],
}
#[derive(Clone)]
pub struct Market {
    pub epoch: Epoch,
    pub prices: [[i16; B]; T],
    pub demand: [[u32; B]; T],
    pub epsilon: u32,
}
struct PrivatePlant {
    plant: Plant,
    salt: [u64; 4],
}
pub struct Provider {
    local: PrivatePlant,
    slot: usize,
}
pub struct LocalCertificate {
    pub port: Digest,
    pub proof: Proof,
}
#[derive(Clone)]
pub struct DispatchPacket {
    port: [u64; PORT],
    sums: [Fp; T * B + 2],
}
pub struct AggregateProof(pub Proof);

impl Plant {
    fn pack(&self) -> u64 {
        let mut w = self.bus as u64;
        for (i, v) in [
            self.minimum,
            self.capacity,
            self.up,
            self.down,
            self.initial,
            self.first_width,
        ]
        .into_iter()
        .enumerate()
        {
            w |= (v as u64) << (1 + 3 * i);
        }
        for (t, available) in self.available.iter().enumerate() {
            w |= u64::from(*available) << (19 + t);
        }
        w | (u64::from(self.marginal[0]) << 22) | (u64::from(self.marginal[1]) << 30)
    }
    fn valid(&self) -> bool {
        self.bus < 2
            && self.minimum <= self.capacity
            && self.capacity <= 4
            && self.up <= 4
            && self.down <= 4
            && self.initial <= self.capacity
            && (self.initial == 0 || self.initial >= self.minimum)
            && self.first_width <= self.capacity
    }
    fn step(&self, t: usize, prev: u8, q: u8) -> bool {
        if !self.available[t] {
            return q == 0;
        }
        (q == 0 || (self.minimum <= q && q <= self.capacity))
            && ((t > 0 && !self.available[t - 1]) || (q <= prev + self.up && prev <= q + self.down))
    }
    fn cost(&self, q: u8) -> u64 {
        u64::from(q.min(self.first_width)) * u64::from(self.marginal[0])
            + u64::from(q.saturating_sub(self.first_width)) * u64::from(self.marginal[1])
    }
    fn reduced(&self, market: &Market, t: usize, q: u8) -> u64 {
        (self.cost(q) as i64 + SHIFT as i64
            - i64::from(q) * i64::from(market.prices[t][self.bus as usize])) as u64
    }
    fn solve(&self, m: &Market) -> ([[u64; Q + 1]; T + 1], [u8; T]) {
        let mut dp = [[0; Q + 1]; T + 1];
        let mut choice = [[0; Q + 1]; T];
        // Unreachable states may have no outgoing path. A finite cap is a valid
        // lower potential there and exceeds the cost of every finite trajectory.
        for t in (0..T).rev() {
            for prev in 0..=Q {
                dp[t][prev] = 1 << 22;
                for q in 0..=Q {
                    if self.step(t, prev as u8, q as u8) {
                        let candidate = self.reduced(m, t, q as u8) + dp[t + 1][q];
                        if candidate < dp[t][prev] {
                            dp[t][prev] = candidate;
                            choice[t][prev] = q as u8;
                        }
                    }
                }
            }
        }
        let mut prev = self.initial;
        let plan = array::from_fn(|t| {
            prev = choice[t][prev as usize];
            prev
        });
        (dp, plan)
    }
}
fn tagged<W: Bits>(tag: u64, epoch: Epoch, slot: usize, words: &[W]) -> Vec<W> {
    let mut v = vec![
        W::public(tag),
        W::public(epoch[0]),
        W::public(epoch[1]),
        W::public(slot as u64),
    ];
    v.extend_from_slice(words);
    v
}
fn digest(words: &[u64]) -> Digest {
    poseidon2::hash_u64s(words)
}
fn check_seal_clear(msg: &[u64], expected: &Digest, bad: u64) -> u64 {
    if &digest(msg) == expected { bad } else { bad | 1 }
}
fn context(m: &Market) -> Vec<u8> {
    let mut v = b"dark-dispatch/3t-2b-4q/v1".to_vec();
    for x in m.epoch {
        v.extend(x.to_le_bytes());
    }
    for x in m.prices.iter().flatten() {
        v.extend(x.to_le_bytes());
    }
    for x in m.demand.iter().flatten() {
        v.extend(x.to_le_bytes());
    }
    v.extend(m.epsilon.to_le_bytes());
    v
}

struct Local<'a> {
    m: &'a Market,
    slot: usize,
    plant: Digest,
    port: Digest,
}
const LOCAL_WIDTH: usize = 5 + PORT + T + T * (Q + 1);

/// Table lookup by secret index 0..4. Invalid indices are rejected by the caller.
fn lookup<C: Circuit>(c: &mut C, i: C::W, table: &[C::W; 5]) -> C::W {
    let mut out = table[0];
    for (k, v) in table.iter().enumerate().skip(1) {
        let at = c.eq(i, C::W::public(k as u64));
        out = c.select(at, *v, out);
    }
    out
}
impl Local<'_> {
    /// The parameter values (`Dsig.DarkCoord.Dispatch.LocalStmt.params`). `None` if a digest is
    /// malformed.
    fn param_values(&self) -> Option<Vec<Fp>> {
        // The header limb pair of the slot is `(slot, 0)` (`LocalStmt.WF`: `slot < 2^32`).
        if self.slot >> 32 != 0 {
            return None;
        }
        Some(local_params(
            self.m.epoch,
            self.slot as u64,
            &self.m.prices,
            poseidon2::unpack_digest(&self.plant)?,
            poseidon2::unpack_digest(&self.port)?,
        ))
    }

    /// Base witness in the circuit's allocation order (`Dsig.DarkCoord.Dispatch.localB`).
    fn base<C: Circuit>(&self, c: &mut C, x: &[C::W]) -> Result<Vec<C::W>, Error> {
        if x.len() != LOCAL_WIDTH {
            return Err(Error::Shape);
        }
        let mut f = Fill::new(c);
        let zero = C::W::default();
        let a = x[0];
        let port = &x[5..5 + PORT];
        let qs = &x[5 + PORT..5 + PORT + T];
        let dp_w = &x[5 + PORT + T..];
        // `plantR`: the opening, its salts, then its validity.
        let bus = f.bits(a, 0, 1);
        let [min, cap, up, down, initial, width]: [C::W; 6] = array::from_fn(|i| f.bits(a, 1 + 3 * i as u32, 3));
        let avail: [C::W; T] = array::from_fn(|t| f.bits(a, 19 + t as u32, 1));
        let m0 = f.bits(a, 22, 8);
        let m1 = f.bits(a, 30, 8);
        for &sw in &x[1..5] {
            f.limbs(sw);
        }
        let four = C::W::public(4);
        for v in [cap, up, down] {
            f.lt(four, v, 4);
        }
        for v in [min, initial, width] {
            f.lt(cap, v, 4);
        }
        f.lt(zero, initial, 4);
        f.lt(initial, min, 4);
        for &sw in &port[3..PORT] {
            f.limbs(sw);
        }
        // `costsR`.
        let mut costs = [zero; Q + 1];
        for q in 0..Q {
            let cheap = f.lt(C::W::public(q as u64), width, 4);
            let next = f.select(cheap, m0, m1);
            costs[q + 1] = f.add(costs[q], next);
        }
        let dp: Vec<C::W> = dp_w.iter().map(|&d| f.bits(d, 0, 23)).collect();
        let plant = [min, cap, up, down];
        let mut prev = initial;
        for t in 0..T {
            let q = f.bits(qs[t], 0, 3);
            let av = avail[t];
            let not_av = f.not(av);
            let both = if t == 0 { av } else { f.and(av, avail[t - 1]) };
            in_step(&mut f, plant, not_av, both, prev, q);
            for next in 0..=Q {
                let pt = self.m.prices[t].map(|p| C::W::public((SHIFT as i64 - next as i64 * i64::from(p)) as u64));
                let shifted = f.select(bus, pt[1], pt[0]);
                let step_cost = f.add(costs[next], shifted);
                let rhs = if t + 1 < T { f.add(step_cost, dp[(t + 1) * (Q + 1) + next]) } else { step_cost };
                for prior in 0..=Q {
                    in_step(&mut f, plant, not_av, both, C::W::public(prior as u64), C::W::public(next as u64));
                    f.lt(rhs, dp[t * (Q + 1) + prior], 25);
                }
            }
            prev = q;
        }
        Ok(f.out)
    }

    pub(crate) fn residual(&self, c: &mut Clear, x: &[u64]) -> u64 {
        let zero = 0u64;
        let one = 1u64;
        let a = x[0];
        let port = &x[5..5 + PORT];
        let qs = &x[5 + PORT..5 + PORT + T];
        let dp = &x[5 + PORT + T..];
        let mut bad = check_seal_clear(
            &tagged(PLANT_TAG, self.m.epoch, self.slot, &x[..5]),
            &self.plant,
            a >> 38,
        );
        bad = check_seal_clear(
            &tagged(PORT_TAG, self.m.epoch, self.slot, port),
            &self.port,
            bad,
        );
        let bus = a.mask(1);
        let [min, cap, up, down, initial, width] =
            array::from_fn(|i| a.shr(1 + 3 * i as u32).mask(7));
        let four = 4u64;
        for v in [cap, up, down] {
            let over = c.lt(four, v);
            bad = c.or(bad, over);
        }
        for v in [min, initial, width] {
            let over = c.lt(cap, v);
            bad = c.or(bad, over);
        }
        let init_on = c.lt(zero, initial);
        let small = c.lt(initial, min);
        let invalid = c.and(init_on, small);
        bad = c.or(bad, invalid);
        let m0 = a.shr(22).mask(255);
        let m1 = a.shr(30).mask(255);
        let mut costs = [zero; 5];
        for q in 1..=Q {
            let cheap = c.lt((q - 1) as u64, width);
            let next = c.select(cheap, m0, m1);
            costs[q] = c.add(costs[q - 1], next);
        }
        for v in dp {
            bad = c.or(bad, v.shr(23));
        }
        let mut prev = initial;
        let mut injections = zero;
        let mut cost = zero;
        for t in 0..T {
            let q = qs[t];
            let avail = a.shr(19 + t as u32).mask(1);
            let both = if t == 0 {
                avail
            } else {
                c.and(avail, a.shr(18 + t as u32).mask(1))
            };
            let in_step = |c: &mut Clear, previous: u64, current: u64| {
                let lo = c.lt(current, min);
                let hi = c.lt(cap, current);
                let range = c.or(lo, hi);
                let forbidden = c.or(range, avail.xor(one));
                let on = c.lt(zero, current);
                let level = c.and(on, forbidden);
                let max_next = c.add(previous, up);
                let max_prev = c.add(current, down);
                let fast_up = c.lt(max_next, current);
                let fast_down = c.lt(max_prev, previous);
                let fast = c.or(fast_up, fast_down);
                let ramp = c.and(both, fast);
                c.or(level, ramp)
            };
            bad = c.or(bad, q.shr(3));
            let step = in_step(c, prev, q);
            bad = c.or(bad, step);
            prev = q;
            let inj = c.select(bus, q.shl(3), q);
            injections = injections.xor(inj.shl((6 * t) as u32));
            let charge = lookup(c, q, &costs);
            cost = c.add(cost, charge);
            for next in 0..=Q {
                let price_terms = self.m.prices[t]
                    .map(|p| (SHIFT as i64 - next as i64 * i64::from(p)) as u64);
                let shifted = c.select(bus, price_terms[1], price_terms[0]);
                let step_cost = c.add(costs[next], shifted);
                let rhs = if t + 1 < T {
                    c.add(step_cost, dp[(t + 1) * 5 + next])
                } else {
                    step_cost
                };
                for prior in 0..=Q {
                    let illegal = in_step(c, prior as u64, next as u64);
                    let over = c.lt(rhs, dp[t * 5 + prior]);
                    let violation = c.and(over, illegal.xor(one));
                    bad = c.or(bad, violation);
                }
            }
        }
        let init_row = dp[..5].try_into().unwrap();
        let lower = lookup(c, initial, init_row);
        for v in [
            port[0].xor(injections),
            port[1].xor(cost),
            port[2].xor(lower),
        ] {
            bad = c.or(bad, v);
        }
        bad
    }
}

/// `inStepR`: the indicator that level `cur` after `prev` is illegal, given the plant's
/// `[min, cap, up, down]` and the period's availability bits.
fn in_step<C: Circuit>(f: &mut Fill<'_, C>, plant: [C::W; 4], not_av: C::W, both: C::W, prev: C::W, cur: C::W) -> C::W {
    let [min, cap, up, down] = plant;
    let lo = f.lt(cur, min, 4);
    let hi = f.lt(cap, cur, 4);
    let range = f.or(lo, hi);
    let forbidden = f.or(range, not_av);
    let on = f.lt(C::W::default(), cur, 4);
    let level = f.and(on, forbidden);
    let max_next = f.add(prev, up);
    let max_prev = f.add(cur, down);
    let fast_up = f.lt(max_next, cur, 4);
    let fast_down = f.lt(max_prev, prev, 4);
    let fast = f.or(fast_up, fast_down);
    let ramp = f.and(both, fast);
    f.or(level, ramp)
}

impl PinnedWitness for Local<'_> {
    const NAME: &'static str = "dark-dispatch/local/v1";
    fn shape(&self) -> usize {
        1
    }
    fn width(&self) -> usize {
        LOCAL_WIDTH
    }
    fn statement(&self) -> Digest {
        let mut v = context(self.m);
        v.extend(b"/provider");
        v.extend((self.slot as u64).to_le_bytes());
        v.extend(self.plant);
        v.extend(self.port);
        hash_leaf(&v)
    }
    fn param_values(&self) -> Option<Vec<Fp>> {
        Local::param_values(self)
    }
    fn base<C: Circuit>(&self, c: &mut C, x: &[C::W]) -> Result<Vec<C::W>, Error> {
        Local::base(self, c, x)
    }
}

impl Provider {
    pub fn enroll(
        epoch: Epoch,
        slot: usize,
        plant: Plant,
        rng: &mut XofRng,
    ) -> Result<(Self, Digest), Error> {
        if !plant.valid() {
            return Err(Error::Admission);
        }
        let salt = array::from_fn(|_| rng.next_u64());
        let words = [plant.pack(), salt[0], salt[1], salt[2], salt[3]];
        Ok((
            Self {
                local: PrivatePlant { plant, salt },
                slot,
            },
            digest(&tagged(PLANT_TAG, epoch, slot, &words)),
        ))
    }
    /// Optional primal trajectory enables recovery when price-optimal local
    /// responses do not meet demand. Its cost is certified against the same lower bound.
    pub fn certify(
        &self,
        m: &Market,
        expected: Digest,
        primal: Option<[u8; T]>,
        rng: &mut XofRng,
    ) -> Result<(LocalCertificate, [DispatchPacket; 3]), Error> {
        let g = &self.local.plant;
        let (dp, optimal) = g.solve(m);
        let q = primal.unwrap_or(optimal);
        let mut previous = g.initial;
        let mut cost = 0;
        let mut packed = 0;
        for (t, v) in q.into_iter().enumerate() {
            if v > Q as u8 || !g.step(t, previous, v) {
                return Err(Error::Admission);
            }
            previous = v;
            cost += g.cost(v);
            packed |= u64::from(v) << (3 * (t * B + usize::from(g.bus)));
        }
        let lower = dp[0][usize::from(g.initial)];
        let port = [
            packed,
            cost,
            lower,
            rng.next_u64(),
            rng.next_u64(),
            rng.next_u64(),
            rng.next_u64(),
        ];
        let root = digest(&tagged(PORT_TAG, m.epoch, self.slot, &port));
        let mut witness = vec![g.pack()];
        witness.extend(self.local.salt);
        witness.extend(port);
        witness.extend(q.map(u64::from));
        for row in &dp[..T] {
            witness.extend(row);
        }
        let rel = Local {
            m,
            slot: self.slot,
            plant: expected,
            port: root,
        };
        if rel.residual(&mut Clear, &witness) != 0 {
            return Err(Error::Certificate);
        }
        let proof = proof::prove_local(&Pinned(&rel), &witness, rng)?;
        let shares = port.map(|x| share_word(x, rng));
        let mut packets = array::from_fn(|i| DispatchPacket {
            port: array::from_fn(|k| shares[k].0[i]),
            sums: [Fp::ZERO; 8],
        });
        let vals: [u64; 8] = array::from_fn(|k| match k {
            0..6 => (packed >> (3 * k)) & 7,
            6 => cost,
            _ => lower,
        });
        for (k, x) in vals.into_iter().enumerate() {
            let a = rng.fp();
            let b = rng.fp();
            for (p, v) in packets.iter_mut().zip([a, b, Fp::new(x) - a - b]) {
                p.sums[k] = v;
            }
        }
        Ok((LocalCertificate { port: root, proof }, packets))
    }
}
struct Balance<'a> {
    m: &'a Market,
    locals: &'a [LocalCertificate],
}

fn signed_fp(v: i64) -> Fp {
    if v >= 0 { Fp::new(v as u64) } else { -Fp::new(v.unsigned_abs()) }
}

/// `LocalStmt.params`: the prices `p[t][bus]` as field elements, the plant and port digest limbs,
/// and the permuted header states of the plant seal (five body words) and the port seal (seven).
fn local_params(epoch: Epoch, slot: u64, prices: &[[i16; B]; T], plant: [Fp; 6], port: [Fp; 6]) -> Vec<Fp> {
    let mut v: Vec<Fp> = prices.iter().flatten().map(|&p| signed_fp(i64::from(p))).collect();
    v.extend(plant);
    v.extend(port);
    v.extend(poseidon2::header_state([PLANT_TAG, epoch[0], epoch[1], slot], 5));
    v.extend(poseidon2::header_state([PORT_TAG, epoch[0], epoch[1], slot], PORT));
    v
}

/// `BalanceStmt.params`: the demand per `(period, bus)`, the gap cap, each port digest's limbs,
/// and the permuted header state of each provider's port seal.
fn balance_params(epoch: Epoch, demand: &[[u32; B]; T], gap: i64, digests: &[[Fp; 6]]) -> Vec<Fp> {
    let mut v: Vec<Fp> = demand.iter().flatten().map(|&d| Fp::new(u64::from(d))).collect();
    v.push(signed_fp(gap));
    for d in digests {
        v.extend(d);
    }
    for i in 0..digests.len() {
        v.extend(poseidon2::header_state([PORT_TAG, epoch[0], epoch[1], i as u64], PORT));
    }
    v
}

impl Balance<'_> {
    fn gap_cap(&self) -> i64 {
        // Sum demand * price is bounded by 6 * 2^32 * 2^15.
        let revenue: i64 = self
            .m
            .demand
            .iter()
            .flatten()
            .zip(self.m.prices.iter().flatten())
            .map(|(q, p)| i64::from(*q) * i64::from(*p))
            .sum();
        i64::from(self.m.epsilon) + revenue - self.locals.len() as i64 * (T as i64) * (SHIFT as i64)
    }

}
impl PinnedWitness for Balance<'_> {
    const NAME: &'static str = "dark-dispatch/balance/v1";
    fn shape(&self) -> usize {
        self.locals.len()
    }
    fn width(&self) -> usize {
        PORT * self.locals.len()
    }
    fn statement(&self) -> Digest {
        let mut v = context(self.m);
        v.extend(b"/balance");
        v.extend((self.locals.len() as u64).to_le_bytes());
        for loc in self.locals {
            v.extend(loc.port);
        }
        hash_leaf(&v)
    }
    /// The parameter values (`Dsig.DarkCoord.Dispatch.BalanceStmt.params`). `None` if a digest is
    /// malformed.
    fn param_values(&self) -> Option<Vec<Fp>> {
        let digests = self.locals.iter().map(|loc| poseidon2::unpack_digest(&loc.port)).collect::<Option<Vec<_>>>()?;
        Some(balance_params(self.m.epoch, &self.m.demand, self.gap_cap(), &digests))
    }

    /// Base witness in the circuit's allocation order (`balanceR`) after the parameters: per
    /// port the six 3-bit injection cells, the 14 high injection bits, the 16 cost bits, the 23
    /// lower-bound bits and the eight salt limbs, then the 52 bits of
    /// `gap - (sum cost - sum lower)`.
    fn base<C: Circuit>(&self, c: &mut C, x: &[C::W]) -> Result<Vec<C::W>, Error> {
        let bits = |out: &mut Vec<C::W>, w: C::W, lo: u32, count: u32| {
            out.extend((0..count).map(|j| w.shr(lo + j).mask(1)));
        };
        let mut out: Vec<C::W> = Vec::new();
        let (mut cost, mut lower) = (C::W::default(), C::W::default());
        for port in x.chunks_exact(PORT) {
            for k in 0..6 {
                bits(&mut out, port[0], 3 * k, 3);
            }
            bits(&mut out, port[0], 18, 14);
            bits(&mut out, port[1], 0, 16);
            bits(&mut out, port[2], 0, 23);
            for &sw in &port[3..PORT] {
                out.extend([sw.mask(0xFFFF_FFFF), sw.shr(32)]);
            }
            cost = c.add(cost, port[1].mask(0xFFFF));
            lower = c.add(lower, port[2].mask((1 << 23) - 1));
        }
        let excess = c.sub(cost, lower);
        let slack = c.sub(C::W::public(self.gap_cap() as u64), excess);
        bits(&mut out, slack, 0, 52);
        Ok(out)
    }
}
pub struct DispatchCustodian {
    ports: Vec<[u64; PORT]>,
    totals: [Fp; 8],
}
impl Default for DispatchCustodian {
    fn default() -> Self {
        Self {
            ports: Vec::new(),
            totals: [Fp::ZERO; 8],
        }
    }
}
impl DispatchCustodian {
    fn replica_digest(&self) -> Digest {
        let mut h = dsig_field::keccak::Sponge::new(12);
        h.absorb(b"dark-dispatch/replica/v1")
            .absorb(&(self.ports.len() as u64).to_le_bytes());
        for v in self.ports.iter().flatten() {
            h.absorb(&v.to_le_bytes());
        }
        for v in self.totals {
            h.absorb(&v.to_bytes());
        }
        let mut d = [0; 50];
        h.finalize_into(dsig_field::keccak::DOMAIN_LEAF, &mut d);
        d
    }
    pub fn ingest(&mut self, p: DispatchPacket) {
        for (s, x) in self.totals.iter_mut().zip(p.sums) {
            *s += x;
        }
        self.ports.push(p.port);
    }
}
pub fn certify_balance(
    m: &Market,
    locals: &[LocalCertificate],
    parties: [&DispatchCustodian; 3],
    rng: &mut XofRng,
) -> Result<AggregateProof, Error> {
    let x = balance_witness(locals, parties.map(Some), &mut Replicated::new(rng))?;
    Ok(AggregateProof(proof::prove(
        &Pinned(&Balance { m, locals }),
        &x,
        rng,
    )?))
}
pub fn certify_balance_role<L: Channels>(
    m: &Market,
    locals: &[LocalCertificate],
    own: &DispatchCustodian,
    adjacent: &DispatchCustodian,
    role: &mut Role<L>,
) -> Result<AggregateProof, Error> {
    let mut views = [None; 3];
    views[role.index] = Some(own);
    views[(role.index + 1) % 3] = Some(adjacent);
    let balance = Balance { m, locals };
    let rel = Pinned(&balance);
    role.agree(&proof::to_words(&balance.statement()))?;
    role.check_replicas(&own.replica_digest(), &adjacent.replica_digest())?;
    let x = balance_witness(locals, views, role)?;
    Ok(AggregateProof(proof::prove_role(&rel, &x, role)?))
}
fn balance_witness(
    locals: &[LocalCertificate],
    parties: [Option<&DispatchCustodian>; 3],
    c: &mut impl Physical,
) -> Result<Vec<Shares<u64>>, Error> {
    if locals.is_empty()
        || locals.len() > 65535
        || parties
            .iter()
            .flatten()
            .any(|p| p.ports.len() != locals.len())
    {
        return Err(Error::Shape);
    }
    // Equality opens one acceptance bit. A malformed share cannot publish a bus imbalance.
    let mut bad = Shares::default();
    for k in 0..8 {
        let v = crate::dark_fba::field_value(
            c,
            array::from_fn(|i| parties[i].map_or(Fp::ZERO, |p| p.totals[k])),
        );
        let mut matching = Shares::default();
        for s in 0..locals.len() {
            let w = if k < 6 { 0 } else { k - 5 };
            let part = Shares(array::from_fn(|i| parties[i].map_or(0, |p| p.ports[s][w])));
            let part = if k < 6 {
                part.shr(3 * k as u32).mask(7)
            } else {
                part
            };
            matching = c.add(matching, part);
        }
        bad = c.or(bad, v.xor(matching));
    }
    let consistent = c.eq(bad, Shares::default());
    if c.reveal(consistent) != 1 {
        return Err(Error::Share);
    }
    let x: Vec<_> = (0..locals.len())
        .flat_map(|slot| {
            (0..PORT).map(move |k| {
                Shares(array::from_fn(|i| {
                    parties[i].map_or(0, |p| p.ports[slot][k])
                }))
            })
        })
        .collect();
    c.status()?;
    Ok(x)
}
pub fn verify(
    m: &Market,
    expected_plants: &[Digest],
    locals: &[LocalCertificate],
    p: &AggregateProof,
) -> Result<(), Error> {
    verify_locals(m, expected_plants, locals)?;
    proof::verify(&Pinned(&Balance { m, locals }), &p.0)
}

fn verify_locals(
    m: &Market,
    expected_plants: &[Digest],
    locals: &[LocalCertificate],
) -> Result<(), Error> {
    if locals.len() != expected_plants.len() || locals.is_empty() || locals.len() > 65535 {
        return Err(Error::Shape);
    }
    for (i, (root, local)) in expected_plants.iter().zip(locals).enumerate() {
        proof::verify(
            &Pinned(&Local {
                m,
                slot: i,
                plant: *root,
                port: local.port,
            }),
            &local.proof,
        )?;
    }
    Ok(())
}

impl DispatchPacket {
    pub fn write_to(&self, w: &mut impl std::io::Write) -> std::io::Result<()> {
        for x in self.port {
            w.write_all(&x.to_le_bytes())?;
        }
        for x in self.sums {
            w.write_all(&x.to_bytes())?;
        }
        Ok(())
    }
    pub fn read_from(r: &mut impl std::io::Read) -> Result<Self, Error> {
        let mut port = [0; PORT];
        let mut sums = [Fp::ZERO; 8];
        for x in &mut port {
            *x = u64::from_le_bytes(proof::take(r)?);
        }
        for x in &mut sums {
            *x = Fp::from_bytes(&proof::take(r)?).ok_or(Error::Encoding)?;
        }
        Ok(Self { port, sums })
    }
}
impl LocalCertificate {
    pub fn write_to(&self, w: &mut impl std::io::Write) -> std::io::Result<()> {
        w.write_all(&self.port)?;
        self.proof.write_to(w)
    }
    pub fn read_checked(
        m: &Market,
        slot: usize,
        expected: Digest,
        r: &mut impl std::io::Read,
    ) -> Result<Self, Error> {
        let port = proof::take(r)?;
        let rel = Local {
            m,
            slot,
            plant: expected,
            port,
        };
        Ok(Self {
            port,
            proof: proof::read_checked(&Pinned(&rel), r, true)?.ok_or(Error::Encoding)?,
        })
    }
}
pub fn verify_balance_encoded(
    m: &Market,
    expected: &[Digest],
    locals: &[LocalCertificate],
    r: &mut impl std::io::Read,
) -> Result<(), Error> {
    verify_locals(m, expected, locals)?;
    proof::read_checked(&Pinned(&Balance { m, locals }), r, false).map(|_| ())
}

#[cfg(test)]
mod tests {
    use super::*;
    fn plant() -> Plant {
        Plant {
            bus: 0,
            minimum: 1,
            capacity: 4,
            up: 2,
            down: 2,
            initial: 0,
            available: [true; 3],
            first_width: 2,
            marginal: [4, 7],
        }
    }
    fn market() -> Market {
        Market {
            epoch: [4, 7],
            prices: [[3, -4]; 3],
            demand: [[1, 0], [0, 0], [1, 0]],
            epsilon: 2,
        }
    }
    #[test]
    fn full_local_and_shared_proofs_certify_positive_gap() {
        let mut rng = XofRng::from_seed([11; 32]);
        let mut m = market();
        m.demand[1][1] = 1;
        m.epsilon = 10;
        let mut locals = vec![];
        let mut roots = vec![];
        let mut parties: [DispatchCustodian; 3] = array::from_fn(|_| Default::default());
        for (slot, q) in [[1, 0, 1], [0, 1, 0]].into_iter().enumerate() {
            let g = Plant {
                bus: slot as u8,
                ..plant()
            };
            let (p, root) = Provider::enroll(m.epoch, slot, g, &mut rng).unwrap();
            let (local, packets) = p.certify(&m, root, Some(q), &mut rng).unwrap();
            for (c, packet) in parties.iter_mut().zip(packets) {
                let mut bytes = Vec::new();
                packet.write_to(&mut bytes).unwrap();
                c.ingest(DispatchPacket::read_from(&mut bytes.as_slice()).unwrap());
            }
            locals.push(local);
            roots.push(root);
        }
        #[cfg(unix)]
        let proof = std::thread::scope(|scope| {
            use crate::committee::UnixRing;
            use std::os::unix::net::UnixStream;
            let mut edges: [_; 3] = array::from_fn(|_| {
                let (a, b) = UnixStream::pair().unwrap();
                (Some(a), Some(b))
            });
            let jobs: Vec<_> = (0..3)
                .map(|i| {
                    let prev = edges[(i + 2) % 3].1.take().unwrap();
                    let next = edges[i].0.take().unwrap();
                    let own = &parties[i];
                    let peer = &parties[(i + 1) % 3];
                    let market = &m;
                    let certs = &locals;
                    scope.spawn(move || {
                        let mut role = Role::new(i, UnixRing::new(i, prev, next).unwrap()).unwrap();
                        certify_balance_role(market, certs, own, peer, &mut role).unwrap()
                    })
                })
                .collect();
            jobs.into_iter().map(|j| j.join().unwrap()).last().unwrap()
        });
        #[cfg(not(unix))]
        let proof = certify_balance(&m, &locals, parties.each_ref(), &mut rng).unwrap();
        verify(&m, &roots, &locals, &proof).unwrap();
        let mut tight = m.clone();
        tight.epsilon = 9;
        assert!(certify_balance(&tight, &locals, parties.each_ref(), &mut rng).is_err());
        let mut imbalance = m.clone();
        imbalance.demand[0][1] = 1;
        assert!(certify_balance(&imbalance, &locals, parties.each_ref(), &mut rng).is_err());
        roots[0][49] ^= 1;
        assert!(verify(&m, &roots, &locals, &proof).is_err());
        parties[1].totals[2] += Fp::ONE;
        assert!(matches!(
            certify_balance(&m, &locals, parties.each_ref(), &mut rng),
            Err(Error::Share)
        ));
    }
    /// The balance circuit's seal rows bind each public port digest to the port opening the
    /// custodians hold: a well-formed digest of a different port fails to prove.
    #[test]
    fn balance_rejects_a_port_digest_its_opening_does_not_seal_to() {
        let mut rng = XofRng::from_seed([23; 32]);
        let mut m = market();
        m.demand[1][1] = 1;
        m.epsilon = 10;
        let mut locals = vec![];
        let mut parties: [DispatchCustodian; 3] = array::from_fn(|_| Default::default());
        for (slot, q) in [[1, 0, 1], [0, 1, 0]].into_iter().enumerate() {
            let g = Plant { bus: slot as u8, ..plant() };
            let (p, root) = Provider::enroll(m.epoch, slot, g, &mut rng).unwrap();
            let (local, packets) = p.certify(&m, root, Some(q), &mut rng).unwrap();
            for (c, packet) in parties.iter_mut().zip(packets) {
                c.ingest(packet);
            }
            locals.push(local);
        }
        certify_balance(&m, &locals, parties.each_ref(), &mut rng).expect("honest balance proves");
        let mut port: [u64; PORT] = array::from_fn(|k| parties.iter().fold(0, |a, p| a ^ p.ports[0][k]));
        port[3] ^= 1;
        locals[0].port = digest(&tagged(PORT_TAG, m.epoch, 0, &port));
        assert_eq!(
            certify_balance(&m, &locals, parties.each_ref(), &mut rng).err(),
            Some(Error::Certificate)
        );
    }
    /// A prover whose statement and public claims name one market while its witness fills the
    /// public wires of another.
    struct BalanceLiar<'a> {
        stated: Balance<'a>,
        witnessed: Balance<'a>,
    }

    impl PinnedWitness for BalanceLiar<'_> {
        const NAME: &'static str = <Balance<'_> as PinnedWitness>::NAME;
        fn shape(&self) -> usize {
            self.stated.shape()
        }
        fn statement(&self) -> Digest {
            self.stated.statement()
        }
        fn width(&self) -> usize {
            self.stated.width()
        }
        fn param_values(&self) -> Option<Vec<Fp>> {
            self.stated.param_values()
        }
        fn base<C: Circuit>(&self, c: &mut C, x: &[C::W]) -> Result<Vec<C::W>, Error> {
            self.witnessed.base(c, x)
        }
    }

    /// The demand is a parameter fixed in the proved tape: a witness that balances against one
    /// demand does not satisfy the tape instantiated for another demand with the same gap cap
    /// (proving fails on the demand rows).
    #[test]
    fn balance_demand_is_fixed_in_the_proved_tape() {
        let mut rng = XofRng::from_seed([29; 32]);
        let mut m = market();
        m.demand[1][1] = 1;
        m.epsilon = 10;
        let mut locals = vec![];
        let mut parties: [DispatchCustodian; 3] = array::from_fn(|_| Default::default());
        for (slot, q) in [[1, 0, 1], [0, 1, 0]].into_iter().enumerate() {
            let g = Plant { bus: slot as u8, ..plant() };
            let (p, root) = Provider::enroll(m.epoch, slot, g, &mut rng).unwrap();
            let (local, packets) = p.certify(&m, root, Some(q), &mut rng).unwrap();
            for (c, packet) in parties.iter_mut().zip(packets) {
                c.ingest(packet);
            }
            locals.push(local);
        }
        let x: Vec<u64> = (0..locals.len())
            .flat_map(|s| (0..PORT).map(move |k| (s, k)))
            .map(|(s, k)| parties.iter().fold(0, |a, p| a ^ p.ports[s][k]))
            .collect();
        // Move one unit of bus-1 demand from period 1 to period 2: the price is the same, so the
        // gap cap is unchanged and only the demand rows can fail.
        let mut other = m.clone();
        other.demand[1][1] = 0;
        other.demand[2][1] = 1;
        assert_eq!(Balance { m: &other, locals: &locals }.gap_cap(), Balance { m: &m, locals: &locals }.gap_cap());
        let honest = proof::prove_local(&Pinned(&Balance { m: &m, locals: &locals }), &x, &mut rng).expect("honest");
        proof::verify(&Pinned(&Balance { m: &m, locals: &locals }), &honest).expect("honest balance verifies");
        assert!(proof::verify(&Pinned(&Balance { m: &other, locals: &locals }), &honest).is_err());
        let liar = BalanceLiar { stated: Balance { m: &other, locals: &locals }, witnessed: Balance { m: &m, locals: &locals } };
        assert_eq!(proof::prove_local(&Pinned(&liar), &x, &mut rng).err(), Some(Error::Certificate));
    }

    #[test]
    fn ramp_and_bellman_violations_fail_on_resealed_witnesses() {
        let mut rng = XofRng::from_seed([5; 32]);
        let m = market();
        let mut g = plant();
        g.up = 1;
        g.initial = 1;
        let (provider, root) = Provider::enroll(m.epoch, 0, g, &mut rng).unwrap();
        assert!(matches!(
            provider.certify(&m, root, Some([2, 4, 4]), &mut rng),
            Err(Error::Admission)
        ));
        let (dp, _) = g.solve(&m);
        let evaluate = |q: [u8; 3], inflate: u64| {
            let lower = dp[0][g.initial as usize] + inflate;
            let packed = q
                .iter()
                .enumerate()
                .map(|(t, v)| u64::from(*v) << (6 * t))
                .sum();
            let port = [
                packed,
                q.into_iter().map(|v| g.cost(v)).sum(),
                lower,
                1,
                2,
                3,
                4,
            ];
            let mut x = vec![g.pack()];
            x.extend(provider.local.salt);
            x.extend(port);
            x.extend(q.map(u64::from));
            for row in &dp[..T] {
                x.extend(row);
            }
            x[5 + PORT + T + g.initial as usize] += inflate;
            Local {
                m: &m,
                slot: 0,
                plant: root,
                port: digest(&tagged(PORT_TAG, m.epoch, 0, &port)),
            }
            .residual(&mut Clear, &x)
        };
        assert_eq!(evaluate([2, 3, 3], 0), 0);
        assert_ne!(evaluate([2, 4, 4], 0), 0);
        assert_ne!(evaluate([2, 3, 3], 1), 0);
        g.available = [true, false, true];
        assert!(g.step(1, 2, 0));
        assert!(g.step(2, 0, 4));
        g.available = [true, true, true];
        assert!(!g.step(2, 0, 4));
    }
    /// The loaded local circuit accepts the honest certificate and rejects, with the port
    /// resealed so that only the economics can fail, a ramp violation and an inflated lower bound.
    #[test]
    fn local_circuit_rejects_ramp_and_bellman_violations() {
        let mut rng = XofRng::from_seed([31; 32]);
        let m = market();
        let mut g = plant();
        g.up = 1;
        g.initial = 1;
        let (provider, root) = Provider::enroll(m.epoch, 0, g, &mut rng).unwrap();
        let (dp, _) = g.solve(&m);
        let witness = |q: [u8; 3], inflate: u64| {
            let lower = dp[0][g.initial as usize] + inflate;
            let packed = q.iter().enumerate().map(|(t, v)| u64::from(*v) << (6 * t)).sum();
            let port = [packed, q.into_iter().map(|v| g.cost(v)).sum(), lower, 1, 2, 3, 4];
            let mut x = vec![g.pack()];
            x.extend(provider.local.salt);
            x.extend(port);
            x.extend(q.map(u64::from));
            for row in &dp[..T] {
                x.extend(row);
            }
            x[5 + PORT + T + g.initial as usize] += inflate;
            (x, digest(&tagged(PORT_TAG, m.epoch, 0, &port)))
        };
        let (x, port) = witness([2, 3, 3], 0);
        let rel = Local { m: &m, slot: 0, plant: root, port };
        let proof = proof::prove_local(&Pinned(&rel), &x, &mut rng).expect("honest local certificate");
        proof::verify(&Pinned(&rel), &proof).expect("honest local proof verifies");
        assert!(proof::verify(&Pinned(&Local { slot: 1, ..rel }), &proof).is_err());
        for (q, inflate) in [([2, 4, 4], 0), ([2, 3, 3], 1)] {
            let (x, port) = witness(q, inflate);
            let rel = Local { m: &m, slot: 0, plant: root, port };
            assert_eq!(proof::prove_local(&Pinned(&rel), &x, &mut rng).err(), Some(Error::Certificate), "{q:?} +{inflate}");
        }
    }
    /// The loaded local circuit rejects a plant `Plant::valid` rejects, sealed to the plant
    /// digest and certified with its own optimal plan and table, so that only validity can fail:
    /// an initial level strictly between `0` and the minimum, and a capacity above `4`.
    #[test]
    fn local_circuit_rejects_an_invalid_plant() {
        let mut rng = XofRng::from_seed([32; 32]);
        let m = market();
        let certificate = |g: Plant| {
            let salt = [5, 6, 7, 8];
            let root = digest(&tagged(PLANT_TAG, m.epoch, 0, &[g.pack(), salt[0], salt[1], salt[2], salt[3]]));
            let (dp, q) = g.solve(&m);
            let lower = dp[0][g.initial as usize];
            let packed = q.iter().enumerate().map(|(t, v)| u64::from(*v) << (6 * t)).sum();
            let port = [packed, q.into_iter().map(|v| g.cost(v)).sum(), lower, 1, 2, 3, 4];
            let mut x = vec![g.pack()];
            x.extend(salt);
            x.extend(port);
            x.extend(q.map(u64::from));
            for row in &dp[..T] {
                x.extend(row);
            }
            (root, digest(&tagged(PORT_TAG, m.epoch, 0, &port)), x)
        };
        let (plant_root, port, x) = certificate(plant());
        let rel = Local { m: &m, slot: 0, plant: plant_root, port };
        proof::prove_local(&Pinned(&rel), &x, &mut rng).expect("the same construction on a valid plant proves");
        let mut low = plant();
        low.minimum = 2;
        low.initial = 1;
        let mut wide = plant();
        wide.capacity = 5;
        for (name, g) in [("initial below minimum", low), ("capacity 5", wide)] {
            assert!(!g.valid());
            let (plant_root, port, x) = certificate(g);
            let rel = Local { m: &m, slot: 0, plant: plant_root, port };
            assert_eq!(proof::prove_local(&Pinned(&rel), &x, &mut rng).err(), Some(Error::Certificate), "{name}");
        }
    }
    fn kat_nums(s: &str) -> Vec<i128> {
        if s.is_empty() { Vec::new() } else { s.split(',').map(|x| x.parse().unwrap()).collect() }
    }
    fn kat_fp(s: &str) -> Vec<Fp> {
        kat_nums(s).into_iter().map(|x| Fp::from_canonical(x as u64).unwrap()).collect()
    }
    fn enc_lin(l: &crate::proof::Lin) -> dsig_piop::dcbor::Cbor {
        use dsig_piop::dcbor::Cbor as C;
        let terms = l.terms.iter().map(|&(i, c)| C::Array(vec![C::Uint(u64::from(i)), C::Uint(c.value())])).collect();
        C::Map(vec![(C::Text(b"c0".to_vec()), C::Uint(l.c0.value())), (C::Text(b"terms".to_vec()), C::Array(terms))])
    }
    /// `Dsig.DarkCoord.encodeR1csTape`, for comparing a Rust-built tape with a Lean pin.
    fn tape_pin(t: &crate::proof::Tape, num_ticks: usize, num_orders: usize) -> [u8; 32] {
        use dsig_piop::dcbor::Cbor as C;
        let txt = |s: &str| C::Text(s.as_bytes().to_vec());
        let nats = |xs: Vec<u64>| C::Array(xs.into_iter().map(C::Uint).collect());
        let muls = t.muls.iter().map(|m| C::Map(vec![(txt("a"), enc_lin(&m.a)), (txt("b"), enc_lin(&m.b)),
            (txt("dst"), C::Uint(u64::from(m.dst))), (txt("depth"), C::Uint(u64::from(m.depth)))])).collect();
        let rows = t.rows.iter().map(|r| C::Map(vec![(txt("a"), enc_lin(&r.a)), (txt("b"), enc_lin(&r.b)),
            (txt("c"), enc_lin(&r.c))])).collect();
        let root = C::Map(vec![
            (txt("muls"), C::Array(muls)),
            (txt("rows"), C::Array(rows)),
            (txt("version"), C::Uint(1)),
            (txt("base_ids"), nats(t.base_ids.iter().map(|&i| u64::from(i)).collect())),
            (txt("num_ticks"), C::Uint(num_ticks as u64)),
            (txt("num_wires"), C::Uint(t.num_wires as u64)),
            (txt("num_orders"), C::Uint(num_orders as u64)),
            (txt("wire_depth"), nats(t.wire_depth.iter().map(|&d| u64::from(d)).collect())),
        ]);
        let mut bytes = Vec::new();
        dsig_piop::dcbor::encode(&root, &mut bytes);
        let mut pin = [0u8; 32];
        dsig_field::keccak::turboshake256(&bytes, 0x21, &mut pin);
        pin
    }
    /// The Rust parameter values and the loader's instantiation are the Lean ones
    /// (`LocalStmt.params`, `BalanceStmt.params`, `R1csSubst.instTape`) on the emitted samples, and
    /// `poseidon2::header_state` is `headerStateNat`.
    #[test]
    fn parameters_and_instantiation_match_lean() {
        let kat = include_str!("../tests/kat/dark_circuits.kat.txt");
        let mut seen = 0;
        for l in kat.lines().filter_map(|l| l.strip_prefix("hstate ")) {
            let f: Vec<&str> = l.split(' ').collect();
            let h = kat_nums(f[0]).into_iter().map(|x| x as u64).collect::<Vec<_>>();
            let state = poseidon2::header_state([h[0], h[1], h[2], h[3]], f[1].parse().unwrap());
            assert_eq!(state.to_vec(), kat_fp(f[2]), "{l}");
            seen += 1;
        }
        assert_eq!(seen, 3);
        let inst = |stem: &str| -> [u8; 32] {
            let hex = kat.lines().find_map(|l| l.strip_prefix(&format!("inst {stem} "))).unwrap();
            crate::tape_loader::parse_pin_hex(hex).unwrap()
        };
        let local = kat.lines().find_map(|l| l.strip_prefix("params dispatch_local ")).unwrap();
        let f: Vec<&str> = local.split(' ').collect();
        let e = kat_nums(f[0]);
        let p = kat_nums(f[2]);
        let prices: [[i16; B]; T] = array::from_fn(|t| array::from_fn(|b| p[2 * t + b] as i16));
        let plant: [Fp; 6] = kat_fp(f[3]).try_into().unwrap();
        let port: [Fp; 6] = kat_fp(f[4]).try_into().unwrap();
        let vals = local_params([e[0] as u64, e[1] as u64], f[1].parse().unwrap(), &prices, plant, port);
        assert_eq!(vals, kat_fp(f[5]));
        let c = crate::tape_loader::pinned_circuit("dark-dispatch/local/v1", 1).unwrap();
        let mut t = crate::proof::Tape::new();
        c.instantiate(&vals, &mut t);
        assert_eq!(tape_pin(&t, c.shape[0], c.shape[1]), inst("dispatch_local"));
        let balance = kat.lines().find_map(|l| l.strip_prefix("params dispatch_balance_2 ")).unwrap();
        let f: Vec<&str> = balance.split(' ').collect();
        let e = kat_nums(f[0]);
        let d = kat_nums(f[1]);
        let demand: [[u32; B]; T] = array::from_fn(|t| array::from_fn(|b| d[2 * t + b] as u32));
        let digests: Vec<[Fp; 6]> = kat_fp(f[3]).chunks(6).map(|c| c.try_into().unwrap()).collect();
        let vals = balance_params([e[0] as u64, e[1] as u64], &demand, f[2].parse().unwrap(), &digests);
        assert_eq!(vals, kat_fp(f[4]));
        let c = crate::tape_loader::pinned_circuit("dark-dispatch/balance/v1", 2).unwrap();
        let mut t = crate::proof::Tape::new();
        c.instantiate(&vals, &mut t);
        assert_eq!(tape_pin(&t, c.shape[0], c.shape[1]), inst("dispatch_balance_2"));
        // The encoder reproduces the pinned template itself (it is the Lean encoder).
        let (_, _, _, bytes, _) = crate::tape_loader::CIRCUITS[0];
        let root = dsig_piop::dcbor::decode(bytes).unwrap();
        let dsig_piop::dcbor::Cbor::Map(kv) = root else { panic!() };
        let mut tape_bytes = Vec::new();
        dsig_piop::dcbor::encode(&kv[1].1, &mut tape_bytes);
        let mut want = [0u8; 32];
        dsig_field::keccak::turboshake256(&tape_bytes, 0x21, &mut want);
        assert_eq!(tape_pin(&c.tape, c.shape[0], c.shape[1]), want);
        // A parameter vector of the wrong length instantiates nothing that verifies.
        let mut t = crate::proof::Tape::new();
        c.instantiate(&vals[1..], &mut t);
        assert!(t.invalid);
    }
    #[test]
    fn private_dp_matches_independent_trajectory_enumeration() {
        let mut m = market();
        m.prices = [[10, -1], [-12, 4], [9, 7]];
        for mask in 0..8 {
            for initial in 0..=4 {
                let mut g = plant();
                g.initial = initial;
                g.available = array::from_fn(|i| (mask >> i) & 1 == 1);
                let (dp, chosen) = g.solve(&m);
                let mut best = u64::MAX;
                for a in 0..=4 {
                    for b in 0..=4 {
                        for c in 0..=4 {
                            let schedule = [a, b, c];
                            if [initial, a, b]
                                .into_iter()
                                .zip(schedule)
                                .enumerate()
                                .all(|(t, (p, q))| g.step(t, p, q))
                            {
                                best = best.min(
                                    schedule
                                        .into_iter()
                                        .enumerate()
                                        .map(|(t, q)| g.reduced(&m, t, q))
                                        .sum(),
                                );
                            }
                        }
                    }
                }
                assert_eq!(dp[0][initial as usize], best);
                assert_eq!(
                    chosen
                        .into_iter()
                        .enumerate()
                        .map(|(t, q)| g.reduced(&m, t, q))
                        .sum::<u64>(),
                    best
                );
            }
        }
    }
}
