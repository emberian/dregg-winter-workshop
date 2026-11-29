//! Three periods, two isolated buses, integer 0..=4 output. Each provider
//! computes a five-state backward Bellman table privately. Bellman inequalities
//! certify lower bounds even when the submitted primal plan has a positive gap.
use crate::circuit::{Bits, Circuit, Clear, Replicated, Shares, share_word};
use crate::committee::{Channels, Physical, Role};
use crate::dark_fba::Epoch;
use crate::gadgets::{ClearSink, MpcSink, Sink, TapeSink, Val};
use crate::poseidon2;
use crate::proof::{self, Lin, Relation, Tape};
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
fn bit_eq3<S: Sink>(s: &mut S, bits: &[Val<S::W>], k: usize) -> Val<S::W> {
    let b0 = if k & 1 == 1 { bits[0].clone() } else { s.not_bit(&bits[0]) };
    let b1 = if (k >> 1) & 1 == 1 { bits[1].clone() } else { s.not_bit(&bits[1]) };
    let b2 = if (k >> 2) & 1 == 1 { bits[2].clone() } else { s.not_bit(&bits[2]) };
    let p01 = s.and_bit(&b0, &b1);
    s.and_bit(&p01, &b2)
}

fn lookup_val<S: Sink>(s: &mut S, idx_bits: &[Val<S::W>], table: &[Val<S::W>; 5]) -> Val<S::W> {
    let mut out = table[0].clone();
    for (k, v) in table.iter().enumerate().skip(1) {
        let at = bit_eq3(s, idx_bits, k);
        out = s.select_val(&at, v, &out);
    }
    out
}

impl Local<'_> {
    fn synthesize<S: Sink>(&self, s: &mut S, x: &[S::W]) {
        let zero = s.zero();
        let a_w = x[0];
        let port = &x[5..5 + PORT];
        let qs_w = &x[5 + PORT..5 + PORT + T];
        let dp_w = &x[5 + PORT + T..];

        let (_, bus) = s.unpack_bits(a_w, 0, 1);
        let fields_bits =
            array::from_fn::<_, 6, _>(|i| s.unpack_bits(a_w, 1 + 3 * i as u32, 3));
        let [min, cap, up, down, initial, width] = array::from_fn(|i| fields_bits[i].1.clone());
        let init_bits = &fields_bits[4].0;
        let avail: [Val<S::W>; 3] = array::from_fn(|t| s.unpack_bits(a_w, 19 + t as u32, 1).1);
        let (_, m0) = s.unpack_bits(a_w, 22, 8);
        let (m1_bits, m1) = s.unpack_bits(a_w, 30, 8);
        let a_lo = s.push_base_u64(a_w.mask(0xFFFF_FFFF));
        let a_hi = s.push_base_u64(a_w.shr(32));
        let mut exp_alo = bus.lin.clone();
        for (i, (_, fv)) in fields_bits.iter().enumerate() {
            exp_alo.add_assign(&fv.lin.scale(Fp::new(1u64 << (1 + 3 * i))));
        }
        for (t, av) in avail.iter().enumerate() {
            exp_alo.add_assign(&av.lin.scale(Fp::new(1u64 << (19 + t))));
        }
        exp_alo.add_assign(&m0.lin.scale(Fp::new(1u64 << 22)));
        exp_alo.add_assign(&m1_bits[0].lin.scale(Fp::new(1u64 << 30)));
        exp_alo.add_assign(&m1_bits[1].lin.scale(Fp::new(1u64 << 31)));
        let mut exp_ahi = Lin::zero();
        for b in 2..8 {
            exp_ahi.add_assign(&m1_bits[b].lin.scale(Fp::new(1u64 << (b - 2))));
        }
        s.lin_eq(&a_lo, &exp_alo);
        s.lin_eq(&a_hi, &exp_ahi);

        let mut plant_elems = vec![a_lo, a_hi];
        for &sw in &x[1..5] {
            plant_elems.extend(s.salt_u32_pair(sw));
        }
        s.seal_body([PLANT_TAG, self.m.epoch[0], self.m.epoch[1], self.slot as u64], 5, &plant_elems, &self.plant);

        let p0_lo = s.push_base_u64(port[0].mask(0xFFFF_FFFF));
        let p0_hi = s.push_base_u64(port[0].shr(32));
        let p1_lo = s.push_base_u64(port[1].mask(0xFFFF_FFFF));
        let p1_hi = s.push_base_u64(port[1].shr(32));
        let p2_lo = s.push_base_u64(port[2].mask(0xFFFF_FFFF));
        let p2_hi = s.push_base_u64(port[2].shr(32));
        for ph in [&p0_hi, &p1_hi, &p2_hi] {
            s.lin_eq(ph, &Lin::zero());
        }
        let mut port_elems = vec![p0_lo.clone(), Lin::zero(), p1_lo.clone(), Lin::zero(), p2_lo.clone(), Lin::zero()];
        for &sw in &port[3..PORT] {
            port_elems.extend(s.salt_u32_pair(sw));
        }
        s.seal_body([PORT_TAG, self.m.epoch[0], self.m.epoch[1], self.slot as u64], PORT, &port_elems, &self.port);

        let four = s.public(4);
        for v in [&cap, &up, &down] {
            let over = s.lt_bounded(&four, v, 4);
            s.lin_eq(&over.lin, &Lin::zero());
        }
        for v in [&min, &initial, &width] {
            let over = s.lt_bounded(&cap, v, 4);
            s.lin_eq(&over.lin, &Lin::zero());
        }
        let init_on = s.lt_bounded(&zero, &initial, 4);
        let small = s.lt_bounded(&initial, &min, 4);
        let invalid = s.and_bit(&init_on, &small);
        s.lin_eq(&invalid.lin, &Lin::zero());

        let mut costs: [Val<S::W>; 5] = array::from_fn(|_| s.zero());
        for q in 1..=Q {
            let qm1 = s.public((q - 1) as u64);
            let cheap = s.lt_bounded(&qm1, &width, 4);
            let next = s.select_val(&cheap, &m0, &m1);
            costs[q] = s.add_exact(&costs[q - 1], &next);
        }

        let mut dp_vals = Vec::with_capacity(dp_w.len());
        for &dw in dp_w {
            let (_, dv) = s.unpack_bits(dw, 0, 23);
            let dlo = s.push_base_u64(dw.mask(0xFFFF_FFFF));
            let dhi = s.push_base_u64(dw.shr(32));
            s.lin_eq(&dlo, &dv.lin);
            s.lin_eq(&dhi, &Lin::zero());
            dp_vals.push(dv);
        }

        let mut prev = initial.clone();
        let mut injections = s.zero();
        let mut cost = s.zero();
        for t in 0..T {
            let (q_bits, q) = s.unpack_bits(qs_w[t], 0, 3);
            let qlo = s.push_base_u64(qs_w[t].mask(0xFFFF_FFFF));
            let qhi = s.push_base_u64(qs_w[t].shr(32));
            s.lin_eq(&qlo, &q.lin);
            s.lin_eq(&qhi, &Lin::zero());
            let av = avail[t].clone();
            let not_av = s.not_bit(&av);
            let both = if t == 0 { av.clone() } else { s.and_bit(&av, &avail[t - 1]) };
            let in_step_v = |s: &mut S, prev_v: &Val<S::W>, cur_v: &Val<S::W>| -> Val<S::W> {
                let lo = s.lt_bounded(cur_v, &min, 4);
                let hi = s.lt_bounded(&cap, cur_v, 4);
                let range = s.or_bit(&lo, &hi);
                let forbidden = s.or_bit(&range, &not_av);
                let on = s.lt_bounded(&zero, cur_v, 4);
                let level = s.and_bit(&on, &forbidden);
                let max_next = s.add_exact(prev_v, &up);
                let max_prev = s.add_exact(cur_v, &down);
                let fast_up = s.lt_bounded(&max_next, cur_v, 4);
                let fast_down = s.lt_bounded(&max_prev, prev_v, 4);
                let fast = s.or_bit(&fast_up, &fast_down);
                let ramp = s.and_bit(&both, &fast);
                s.or_bit(&level, &ramp)
            };
            let step_bad = in_step_v(s, &prev, &q);
            s.lin_eq(&step_bad.lin, &Lin::zero());
            prev = q.clone();

            let q_shl3 = Val { lin: q.lin.scale(Fp::new(8)), word: q.word.shl(3) };
            let inj = s.select_val(&bus, &q_shl3, &q);
            let inj_shift = Val { lin: inj.lin.scale(Fp::new(1u64 << (6 * t))), word: inj.word.shl((6 * t) as u32) };
            injections = s.add_exact(&injections, &inj_shift);
            let charge = lookup_val(s, &q_bits, &costs);
            cost = s.add_exact(&cost, &charge);

            for next in 0..=Q {
                let pt = self.m.prices[t].map(|p| s.public((SHIFT as i64 - next as i64 * i64::from(p)) as u64));
                let shifted = s.select_val(&bus, &pt[1], &pt[0]);
                let step_cost = s.add_exact(&costs[next], &shifted);
                let rhs = if t + 1 < T { s.add_exact(&step_cost, &dp_vals[(t + 1) * 5 + next]) } else { step_cost };
                let next_pub = s.public(next as u64);
                for prior in 0..=Q {
                    let prior_pub = s.public(prior as u64);
                    let illegal = in_step_v(s, &prior_pub, &next_pub);
                    let legal = s.not_bit(&illegal);
                    let over = s.lt_bounded(&rhs, &dp_vals[t * 5 + prior], 25);
                    s.eq_zero(over.lin, legal.lin);
                }
            }
        }
        let init_arr: [Val<S::W>; 5] = array::from_fn(|k| dp_vals[k].clone());
        let lower = lookup_val(s, init_bits, &init_arr);
        s.lin_eq(&p0_lo, &injections.lin);
        s.lin_eq(&p1_lo, &cost.lin);
        s.lin_eq(&p2_lo, &lower.lin);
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

impl Relation for Local<'_> {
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
    fn build_tape(&self, t: &mut Tape) {
        let dummy = vec![0u64; self.width()];
        self.synthesize(&mut TapeSink::new(t), &dummy);
    }
    fn fill_clear(&self, input: &[u64]) -> Result<Vec<Fp>, Error> {
        let mut s = ClearSink::new();
        self.synthesize(&mut s, input);
        Ok(s.base)
    }
    fn fill_mpc(&self, c: &mut impl Physical, input: &[Shares<u64>]) -> Result<Vec<Shares<Fp>>, Error> {
        let mut s = MpcSink::new(c);
        self.synthesize(&mut s, input);
        Ok(s.finish_fp())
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
        let proof = proof::prove_local(&rel, &witness, rng)?;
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
    /// The public wire values, in the order of the circuit's `public` list: the `u32` limbs of
    /// the epoch, the demand per `(period, bus)`, the gap cap as a field element, and the six
    /// limbs of each expected port digest. `None` if a digest is malformed.
    fn public_values(&self) -> Option<Vec<Fp>> {
        let gap = self.gap_cap();
        let gap_fp = if gap >= 0 { Fp::new(gap as u64) } else { -Fp::new(gap.unsigned_abs()) };
        let mut v = Vec::with_capacity(11 + 6 * self.locals.len());
        for e in self.m.epoch {
            v.extend([Fp::new(e & 0xFFFF_FFFF), Fp::new(e >> 32)]);
        }
        v.extend(self.m.demand.iter().flatten().map(|d| Fp::new(u64::from(*d))));
        v.push(gap_fp);
        for loc in self.locals {
            v.extend(poseidon2::unpack_digest(&loc.port)?);
        }
        Some(v)
    }

    /// Base witness in the circuit's allocation order (`balanceR`): the public values, then per
    /// port the six 3-bit injection cells, the 14 high injection bits, the 16 cost bits, the 23
    /// lower-bound bits and the eight salt limbs, then the 52 bits of
    /// `gap - (sum cost - sum lower)`.
    fn base<C: Circuit>(&self, c: &mut C, x: &[C::W]) -> Result<Vec<C::W>, Error> {
        let publics = self.public_values().ok_or(Error::Certificate)?;
        let bits = |out: &mut Vec<C::W>, w: C::W, lo: u32, count: u32| {
            out.extend((0..count).map(|j| w.shr(lo + j).mask(1)));
        };
        let mut out: Vec<C::W> = publics.iter().map(|v| C::W::public(v.value())).collect();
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
            &Local {
                m,
                slot: i,
                plant: *root,
                port: local.port,
            },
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
            proof: proof::read_checked(&rel, r, true)?.ok_or(Error::Encoding)?,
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
