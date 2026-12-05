// Dealerless epoch correlations for the three custody workers.
//
// Worker `i` holds the GGM keys of pairs `S_i = {i, i+1}` and `S_{i-1} = {i-1, i}`
// (`dark_pcg_custody::silent_pcg::CustodianPcg`) and nothing else. For epoch `b`, every random
// vector is the replicated sum `x = x_{S_0} + x_{S_1} + x_{S_2}` of three sparse Ring-LPN
// expansions (`PublicParams::expand` under the pair's batch-`b` GGM seed). Worker `i` takes
// `x_{S_i}` as its additive share and computes the product terms it owns, `(i,i)`, `(i-1,i)`
// and `(i,i-1)`, re-randomised by pairwise zero shares `F(S_i) - F(S_{i-1})`.
//
// Bits shared in both `Z_{2^43}` and `F_p61` are `beta = (c_0 ^ c_1) ^ c_2` for component bits
// `c_j` of pair `S_j`: worker 1 holds `c_0, c_1`, workers 2 and 0 hold `c_2`. The single cross
// term `-2 (c_0 ^ c_1) c_2` costs worker 1 one word per bit and ring to worker 2, masked by `m`
// from `S_0`, which worker 2 does not hold; worker 0 cancels the mask with `2 m c_2`. Masks and
// zero shares are TurboSHAKE256 streams keyed by the pair's batch seed, as in `silent_pcg`.
use crate::custody::{negacyclic_sparse, ny_for, Q, C127_DEG, MASK43};
use crate::epoch::Ext;
use crate::custody::OK;
use crate::{add, ensure, invalid, isolation, recv, send, sub, Entropy, LOW, P};
use dark_pcg_custody::ggm::Seed;
use dark_pcg_custody::silent_pcg::{CustodianPcg, PublicParams, BATCH_DEPTH, PARTIES, RING_N};
use dark_pcg_custody::turboshake::TurboShake256;
use std::io;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::Path;
use std::time::Duration;

const DS_EPOCH_ZERO: u8 = 0x31;
const BITS_PER_SLOT: u32 = 54;
const MASK54: u64 = (1 << 54) - 1;
/// Bits per masking pad (`r < 2^26`, carry mask `b`) and per lift pad (`r_l < 2^15`, `b_l`).
pub const PAD_BITS: usize = 27;
pub const LIFT_BITS: usize = 16;

mod purpose {
    pub const BITS: u64 = 1;
    pub const MASK_43: u64 = 2;
    pub const RK: u64 = 4;
    pub const BEAVER_LOW: u64 = 5;
    pub const BEAVER_P: u64 = 6;
    pub const ZERO_PAD: u64 = 7;
    pub const ZERO_MASK: u64 = 8;
    pub const ZERO_BEAVER: u64 = 9;
}

pub struct BeaverPubK {
    pub a_u: Vec<Q>,
    pub b_sk: Vec<Q>,
    pub c_usk: Vec<Q>,
}

pub struct BeaverShK {
    pub a_s: Vec<Q>,
    pub b_k: Vec<Q>,
    pub c_sk: Vec<Q>,
    pub a_u: Vec<Q>,
    pub c_uk: Vec<Q>,
    pub b_sk: Vec<Q>,
    pub c_usk: Vec<Q>,
}

pub enum StepBeaver {
    PubK(Vec<BeaverPubK>),
    ShK(Vec<BeaverShK>),
}

/// One worker's share of an epoch's offline material, in the layouts `BEGIN` consumes:
/// `corr_p`/`corr_y` `[pad_27, r_p61, b_p61]` and `lift` `[pad16, rl_43, bl_43, rk_27, drk_43]`
/// per scalar, zero-sum sumcheck masks per round, one Beaver set per step.
pub struct EpochCorrelations {
    pub corr_p: Vec<u64>,
    pub corr_y: Vec<u64>,
    pub lift: Vec<u64>,
    pub masks: Vec<[Ext; 3]>,
    pub beaver: StepBeaver,
}

/// Replicated component stream: `[x_{S_id}, x_{S_{id-1}}]` slot by slot.
struct Rep<'a> {
    pp: &'a PublicParams,
    seeds: &'a [Seed; 2],
    purpose: u64,
    chunk: u64,
    buf: [Vec<u64>; 2],
    pos: usize,
}

impl<'a> Rep<'a> {
    fn new(pp: &'a PublicParams, seeds: &'a [Seed; 2], purpose: u64) -> Self {
        Self { pp, seeds, purpose, chunk: 0, buf: [vec![], vec![]], pos: RING_N }
    }
    fn next(&mut self) -> [u64; 2] {
        if self.pos == RING_N {
            let label = (self.purpose << 32) | self.chunk;
            let (pp, seeds) = (self.pp, self.seeds);
            self.buf = std::thread::scope(|s| {
                let own = s.spawn(move || pp.expand(&seeds[0], label));
                let prev = pp.expand(&seeds[1], label);
                [own.join().expect("expansion thread"), prev]
            });
            self.chunk += 1;
            self.pos = 0;
        }
        let v = [self.buf[0][self.pos], self.buf[1][self.pos]];
        self.pos += 1;
        v
    }
}

/// Component bits, 54 per slot (`x mod 2^54` of a uniform `F_p61` element is uniform up to `1/p`).
struct Bits<'a> {
    rep: Rep<'a>,
    cur: [u64; 2],
    left: u32,
}

impl Bits<'_> {
    fn next(&mut self) -> [bool; 2] {
        if self.left == 0 {
            self.cur = self.rep.next().map(|x| x & MASK54);
            self.left = BITS_PER_SLOT;
        }
        let b = [self.cur[0] & 1 == 1, self.cur[1] & 1 == 1];
        self.cur = self.cur.map(|x| x >> 1);
        self.left -= 1;
        b
    }
}

/// Buffered TurboSHAKE256 word stream keyed by one batch seed.
struct Xof {
    h: TurboShake256,
    buf: Vec<u64>,
    pos: usize,
}

const XOF_WORDS: usize = 1 << 10;

impl Xof {
    fn new(seed: &Seed, purpose: u64) -> Self {
        let mut h = TurboShake256::new(DS_EPOCH_ZERO);
        h.absorb(seed).absorb_u64(purpose);
        Self { h, buf: vec![0; XOF_WORDS], pos: XOF_WORDS }
    }
    fn word(&mut self) -> u64 {
        if self.pos == XOF_WORDS {
            let mut bytes = vec![0u8; 8 * XOF_WORDS];
            self.h.squeeze(&mut bytes);
            for (w, c) in self.buf.iter_mut().zip(bytes.as_chunks::<8>().0) {
                *w = u64::from_le_bytes(*c);
            }
            self.pos = 0;
        }
        self.pos += 1;
        self.buf[self.pos - 1]
    }
    fn fp(&mut self) -> u64 {
        loop {
            let v = self.word() & ((1 << 61) - 1);
            if v < P {
                return v;
            }
        }
    }
}

/// Pairwise zero shares: `F(S_id) - F(S_{id-1})` sums to zero over the three workers.
struct Zero {
    s: [Xof; 2],
}

impl Zero {
    fn new(seeds: &[Seed; 2], purpose: u64) -> Self {
        Self { s: [Xof::new(&seeds[0], purpose), Xof::new(&seeds[1], purpose)] }
    }
    fn fp(&mut self) -> u64 {
        let a = self.s[0].fp();
        sub(a, self.s[1].fp())
    }
    fn ring(&mut self, mask: u64) -> u64 {
        let a = self.s[0].word();
        a.wrapping_sub(self.s[1].word()) & mask
    }
    fn q(&mut self) -> Q {
        let lo = self.ring(LOW);
        Q(lo, self.fp())
    }
    fn ext(&mut self) -> Ext {
        Ext(std::array::from_fn(|_| self.fp()))
    }
}

/// Replicated random `Q` vector: `[own components, prev components]`.
fn rand_q(low: &mut Rep, hi: &mut Rep, n: usize) -> [Vec<Q>; 2] {
    let mut out = [Vec::with_capacity(n), Vec::with_capacity(n)];
    for _ in 0..n {
        let (l, h) = (low.next(), hi.next());
        out[0].push(Q(l[0] & LOW, h[0]));
        out[1].push(Q(l[1] & LOW, h[1]));
    }
    out
}

/// Owned share of `a ⊗ b`: `(a_own + a_prev) b_own + a_own b_prev`.
fn outer(a: &[Vec<Q>; 2], b: &[Vec<Q>; 2], z: &mut Zero) -> Vec<Q> {
    let mut out = Vec::with_capacity(a[0].len() * b[0].len());
    for (&a0, &a1) in a[0].iter().zip(&a[1]) {
        let s = a0.plus(a1);
        for (&b0, &b1) in b[0].iter().zip(&b[1]) {
            out.push(s.times(b0).plus(a0.times(b1)).plus(z.q()));
        }
    }
    out
}

/// Owned share of the blockwise negacyclic product `a_s[l] * b_k` in `Z_q[Y]/(Y^ny + 1)`.
fn nega(a: &[Vec<Q>; 2], b: &[Vec<Q>; 2], ny: usize, z: &mut Zero) -> Vec<Q> {
    let mut out = Vec::with_capacity(a[0].len());
    for l in 0..C127_DEG {
        let r = l * ny..(l + 1) * ny;
        let sum: Vec<Q> = a[0][r.clone()].iter().zip(&a[1][r.clone()]).map(|(&x, &y)| x.plus(y)).collect();
        let t1 = negacyclic_sparse(&sum, &b[0]);
        let t2 = negacyclic_sparse(&a[0][r], &b[1]);
        out.extend(t1.iter().zip(&t2).map(|(&x, &y)| x.plus(y).plus(z.q())));
    }
    out
}

/// Streams of one Beaver set `s` are disjoint from every other set's.
fn tagged(kind: u64, s: usize) -> u64 {
    (kind << 24) | s as u64
}

fn beaver_set(pp: &PublicParams, seeds: &[Seed; 2], d: usize, mode: u64, s: usize) -> BeaverSet {
    let ny = ny_for(d);
    let nsec = C127_DEG * ny;
    let mut low = Rep::new(pp, seeds, tagged(purpose::BEAVER_LOW, s));
    let mut hi = Rep::new(pp, seeds, tagged(purpose::BEAVER_P, s));
    let mut zb = Zero::new(seeds, tagged(purpose::ZERO_BEAVER, s));
    if mode == 0 {
        let a_u = rand_q(&mut low, &mut hi, d);
        let b_sk = rand_q(&mut low, &mut hi, nsec);
        let c_usk = outer(&a_u, &b_sk, &mut zb);
        let [a_u, _] = a_u;
        let [b_sk, _] = b_sk;
        BeaverSet::PubK(BeaverPubK { a_u, b_sk, c_usk })
    } else {
        let a_s = rand_q(&mut low, &mut hi, nsec);
        let b_k = rand_q(&mut low, &mut hi, d);
        let a_u = rand_q(&mut low, &mut hi, d);
        let b_sk = rand_q(&mut low, &mut hi, nsec);
        let c_sk = nega(&a_s, &b_k, ny, &mut zb);
        let c_uk = outer(&a_u, &b_k, &mut zb);
        let c_usk = outer(&a_u, &b_sk, &mut zb);
        let [a_s, _] = a_s;
        let [b_k, _] = b_k;
        let [a_u, _] = a_u;
        let [b_sk, _] = b_sk;
        BeaverSet::ShK(BeaverShK { a_s, b_k, c_sk, a_u, c_uk, b_sk, c_usk })
    }
}

enum BeaverSet {
    PubK(BeaverPubK),
    ShK(BeaverShK),
}

/// What one expansion of a batch must produce: `pads` masking pads, `lifts` lift pads,
/// `rounds` zero-sum sumcheck masks and `count` Beaver sets of width `d` in `mode`.
#[derive(Clone, Copy)]
pub struct Spec {
    pub pads: usize,
    pub lifts: usize,
    pub rounds: usize,
    pub beaver: Option<(usize, usize, u64)>,
}

impl Spec {
    pub fn epoch(d: usize, t: usize, mode: u64) -> Self {
        Self {
            pads: 2 * t * d,
            lifts: t * d,
            rounds: t.next_power_of_two().trailing_zeros() as usize,
            beaver: Some((d, t, mode)),
        }
    }
}

/// One worker's share of a batch's material: pads `[pad_27, r_p61, b_p61]` and lift pads
/// `[pad16, rl_43, bl_43, rk_27, drk_43]` per scalar.
pub struct Material {
    pub pads: Vec<u64>,
    pub lift: Vec<u64>,
    pub masks: Vec<[Ext; 3]>,
    pub beaver: Option<StepBeaver>,
}

impl EpochCorrelations {
    /// Splits epoch material: the first half of the pads guard `p_t`, the second `y_t`.
    pub fn from_material(mut m: Material) -> Self {
        let half = m.pads.len() / 2;
        let corr_y = m.pads.split_off(half);
        Self {
            corr_p: m.pads,
            corr_y,
            lift: m.lift,
            masks: m.masks,
            beaver: m.beaver.expect("epoch material carries Beaver sets"),
        }
    }
}

/// State between the local expansion and worker 1's single message to worker 2.
pub struct Prepared {
    seeds: [Seed; 2],
    spec: Spec,
    share43: Vec<u64>,
    sharep: Vec<u64>,
    c2: Vec<bool>,
    rk: Vec<u64>,
    masks: Vec<[Ext; 3]>,
    beaver: Option<StepBeaver>,
}

pub struct Silent {
    pub id: usize,
    pcg: CustodianPcg,
    pp: PublicParams,
}

impl Silent {
    pub fn new(id: usize, seed_own: &Seed, seed_prev: &Seed, public: &Seed) -> Self {
        assert!(id < PARTIES);
        Self { id, pcg: CustodianPcg::new(id, seed_own, seed_prev), pp: PublicParams::new(*public) }
    }

    pub fn key_bytes(&self) -> usize {
        self.pcg.seed_bytes()
    }

    pub fn puncture(&mut self, b: u64) {
        self.pcg.puncture(b);
    }

    fn batch_seeds(&self, b: u64) -> io::Result<[Seed; 2]> {
        ensure(b < 1 << BATCH_DEPTH, "batch outside the GGM domain")?;
        let s = |k: usize| self.pcg.keys[k].batch_seed(b).map_err(|e| invalid(&format!("{e:?}")));
        Ok([s(0)?, s(1)?])
    }

    /// Local expansion of batch `b`; returns worker 1's message to worker 2 (`None` elsewhere).
    pub fn prepare(&self, b: u64, spec: &Spec, threads: usize) -> io::Result<(Prepared, Option<Vec<u64>>)> {
        if let Some((d, count, mode)) = spec.beaver {
            ensure(d > 0 && count > 0 && (mode == 0 || mode == 1), "invalid Beaver shape")?;
        }
        let seeds = self.batch_seeds(b)?;
        let pp = &self.pp;
        let n_pad = spec.pads * PAD_BITS;
        let n = n_pad + spec.lifts * LIFT_BITS;

        let mut bits = Bits { rep: Rep::new(pp, &seeds, purpose::BITS), cur: [0; 2], left: 0 };
        // masks come from `S_0`: worker 0 holds it as `own`, worker 1 as `prev`
        let mut mask = match self.id {
            0 => Some(Xof::new(&seeds[0], purpose::MASK_43)),
            1 => Some(Xof::new(&seeds[1], purpose::MASK_43)),
            _ => None,
        };
        let mut share43 = vec![0u64; n];
        let mut sharep = vec![0u64; n_pad];
        let mut c2 = vec![false; if self.id == 2 { n } else { 0 }];
        let mut out = Vec::with_capacity(if self.id == 1 { n + n_pad } else { 0 });
        let mut out_p = Vec::with_capacity(if self.id == 1 { n_pad } else { 0 });
        for k in 0..n {
            let [b_own, b_prev] = bits.next();
            match self.id {
                1 => {
                    let x = mask.as_mut().unwrap();
                    let tb = u64::from(b_own ^ b_prev);
                    share43[k] = tb;
                    out.push((tb + (x.word() & MASK43)) & MASK43);
                    if k < n_pad {
                        sharep[k] = tb;
                        out_p.push(add(tb, x.fp()));
                    }
                }
                0 => {
                    let x = mask.as_mut().unwrap();
                    let (m43, mp) = (x.word() & MASK43, if k < n_pad { x.fp() } else { 0 });
                    if b_prev {
                        share43[k] = m43.wrapping_mul(2) & MASK43;
                        if k < n_pad {
                            sharep[k] = add(mp, mp);
                        }
                    }
                }
                _ => c2[k] = b_own,
            }
        }
        out.extend(out_p);

        let mut rk_rep = Rep::new(pp, &seeds, purpose::RK);
        let rk = (0..spec.lifts).map(|_| rk_rep.next()[0] & LOW).collect();

        let mut zm = Zero::new(&seeds, purpose::ZERO_MASK);
        let masks = (0..spec.rounds).map(|_| std::array::from_fn(|_| zm.ext())).collect();

        let beaver = spec.beaver.map(|(d, count, mode)| {
            let workers = threads.clamp(1, count);
            let per = count.div_ceil(workers);
            let seeds = &seeds;
            let sets: Vec<BeaverSet> = std::thread::scope(|sc| {
                let hs: Vec<_> = (0..workers)
                    .map(|w| {
                        sc.spawn(move || {
                            (w * per..((w + 1) * per).min(count))
                                .map(|s| beaver_set(pp, seeds, d, mode, s))
                                .collect::<Vec<_>>()
                        })
                    })
                    .collect();
                hs.into_iter().flat_map(|h| h.join().expect("Beaver thread")).collect()
            });
            if mode == 0 {
                StepBeaver::PubK(sets.into_iter().map(|x| match x { BeaverSet::PubK(v) => v, _ => unreachable!() }).collect())
            } else {
                StepBeaver::ShK(sets.into_iter().map(|x| match x { BeaverSet::ShK(v) => v, _ => unreachable!() }).collect())
            }
        });
        let msg = (self.id == 1).then_some(out);
        Ok((Prepared { seeds, spec: *spec, share43, sharep, c2, rk, masks, beaver }, msg))
    }

    /// Completes the bit shares (worker 2 consumes worker 1's message) and assembles the pads.
    pub fn finish(&self, prep: Prepared, incoming: Option<&[u64]>) -> io::Result<Material> {
        let Prepared { seeds, spec, mut share43, mut sharep, c2, rk, masks, beaver } = prep;
        let n_pad = spec.pads * PAD_BITS;
        let n = n_pad + spec.lifts * LIFT_BITS;
        if self.id == 2 {
            let u = incoming.ok_or_else(|| invalid("missing bit-injection message"))?;
            ensure(
                u.len() == n + n_pad && u[..n].iter().all(|&x| x <= MASK43) && u[n..].iter().all(|&x| x < P),
                "invalid bit-injection message",
            )?;
            for k in 0..n {
                if c2[k] {
                    share43[k] = 1u64.wrapping_sub(u[k].wrapping_mul(2)) & MASK43;
                    if k < n_pad {
                        sharep[k] = sub(1, add(u[n + k], u[n + k]));
                    }
                }
            }
        } else {
            ensure(incoming.is_none(), "unexpected bit-injection message")?;
        }

        let mut z = Zero::new(&seeds, purpose::ZERO_PAD);
        let mut pads = Vec::with_capacity(3 * spec.pads);
        for s in 0..spec.pads {
            let bits = s * PAD_BITS;
            let mut low = 0u64;
            let mut r = 0u64;
            for k in 0..PAD_BITS {
                low = low.wrapping_add(share43[bits + k] << k);
                if k < PAD_BITS - 1 {
                    r = add(r, crate::mul(sharep[bits + k], 1 << k));
                }
            }
            let low = low.wrapping_add(z.ring(LOW)) & LOW;
            let r = add(r, z.fp());
            let b = add(sharep[bits + PAD_BITS - 1], z.fp());
            pads.extend([low, r, b]);
        }
        let mut lift = Vec::with_capacity(5 * spec.lifts);
        for (s, &rk_s) in rk.iter().enumerate() {
            let bits = n_pad + s * LIFT_BITS;
            let mut rl = 0u64;
            for k in 0..LIFT_BITS - 1 {
                rl = rl.wrapping_add(share43[bits + k] << k);
            }
            let bl = share43[bits + LIFT_BITS - 1];
            let pad16 = rl.wrapping_add(bl << 15).wrapping_add(z.ring(0xffff)) & 0xffff;
            let rl = rl.wrapping_add(z.ring(MASK43)) & MASK43;
            let bl = bl.wrapping_add(z.ring(MASK43)) & MASK43;
            let rk_s = rk_s.wrapping_add(z.ring(LOW)) & LOW;
            let drk = (rk_s << 16).wrapping_add(z.ring(MASK43)) & MASK43;
            lift.extend([pad16, rl, bl, rk_s, drk]);
        }
        Ok(Material { pads, lift, masks, beaver })
    }
}

fn seed_words(s: &Seed) -> Vec<u64> {
    s.as_chunks::<8>().0.iter().map(|c| u64::from_le_bytes(*c)).collect()
}

fn words_seed(w: &[u64]) -> io::Result<Seed> {
    ensure(w.len() == 4, "seed length")?;
    let mut s = [0u8; 32];
    for (dst, x) in s.as_chunks_mut::<8>().0.iter_mut().zip(w) {
        *dst = x.to_le_bytes();
    }
    Ok(s)
}

/// A worker's PCG keys plus its two peer links (`prev = id - 1`, `next = id + 1`).
pub struct Mesh {
    pub silent: Silent,
    prev: UnixStream,
    next: UnixStream,
    pub sent: u64,
}

impl Mesh {
    /// `p = [pid(prev), pid(next)]`. Binds `dir/pcg`, acknowledges, waits for the controller's
    /// go, links to both peers (identity by `SO_PEERCRED`), then exchanges pairwise seeds:
    /// worker `i` samples `S_i` and sends it to `i+1` only. Worker 0 samples the public
    /// Ring-LPN seed.
    pub fn setup(id: usize, dir: &Path, ctrl: &mut UnixStream, p: &[u64]) -> io::Result<Self> {
        ensure(p.len() == 2, "pcg setup")?;
        let addr = dir.join("pcg");
        if addr.exists() {
            std::fs::remove_file(&addr)?;
        }
        let listener = UnixListener::bind(&addr)?;
        send(ctrl, &[OK])?;
        ensure(recv(ctrl)? == [OK], "pcg mesh start")?;
        let root = dir.parent().ok_or_else(|| invalid("private directory"))?;
        let mut next = UnixStream::connect(root.join(((id + 1) % 3).to_string()).join("pcg"))?;
        let (mut prev, _) = listener.accept()?;
        drop(listener);
        std::fs::remove_file(&addr)?;
        ensure(
            isolation::peer(&prev)? as u64 == p[0] && isolation::peer(&next)? as u64 == p[1],
            "pcg peer identity",
        )?;
        for s in [&prev, &next] {
            s.set_read_timeout(Some(Duration::from_secs(120)))?;
            s.set_write_timeout(Some(Duration::from_secs(120)))?;
        }
        let mut rng = Entropy::open()?;
        let mut own = [0u8; 32];
        for c in own.as_chunks_mut::<8>().0 {
            *c = rng.word().to_le_bytes();
        }
        let mut sent = send(&mut next, &seed_words(&own))? as u64;
        let mut from_prev = words_seed(&recv(&mut prev)?)?;
        let public = match id {
            0 => {
                let w: Vec<u64> = (0..4).map(|_| rng.word()).collect();
                sent += send(&mut next, &w)? as u64;
                sent += send(&mut prev, &w)? as u64;
                words_seed(&w)?
            }
            1 => words_seed(&recv(&mut prev)?)?,
            _ => words_seed(&recv(&mut next)?)?,
        };
        let silent = Silent::new(id, &own, &from_prev, &public);
        own.fill(0);
        from_prev.fill(0);
        Ok(Self { silent, prev, next, sent })
    }

    /// Expands batch `b` and punctures it from both held GGM keys, so no batch (and no
    /// Beaver set) can be expanded twice.
    pub fn expand(&mut self, b: u64, spec: &Spec, threads: usize) -> io::Result<Material> {
        let (prep, out) = self.silent.prepare(b, spec, threads)?;
        if let Some(out) = out {
            self.sent += send(&mut self.next, &out)? as u64;
        }
        let incoming = if self.silent.id == 2 { Some(recv(&mut self.prev)?) } else { None };
        let m = self.silent.finish(prep, incoming.as_deref())?;
        self.silent.puncture(b);
        Ok(m)
    }

    pub fn epoch(&mut self, b: u64, d: usize, t: usize, mode: u64, threads: usize) -> io::Result<EpochCorrelations> {
        Ok(EpochCorrelations::from_material(self.expand(b, &Spec::epoch(d, t, mode), threads)?))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::custody::{extract, lift_finish_vec, lift_round1_vec, lift_round2_vec, masked};
    use crate::{HALF, INV_DELTA, QUARTER};

    fn seed(tag: u8) -> Seed {
        std::array::from_fn(|i| tag.wrapping_mul(31).wrapping_add(i as u8))
    }

    /// Worker `i` gets `S_i` and `S_{i-1}` only.
    fn parties(s: [Seed; 3]) -> [Silent; 3] {
        let public = seed(0xA0);
        std::array::from_fn(|i| Silent::new(i, &s[i], &s[(i + 2) % 3], &public))
    }

    fn run_spec(ps: &[Silent; 3], b: u64, spec: &Spec) -> [Material; 3] {
        let mut prep: Vec<_> = ps.iter().map(|p| p.prepare(b, spec, 2).unwrap()).collect();
        assert!(prep[0].1.is_none() && prep[2].1.is_none());
        let msg = prep[1].1.take().unwrap();
        let mut it = prep.into_iter();
        let (p0, p1, p2) = (it.next().unwrap().0, it.next().unwrap().0, it.next().unwrap().0);
        [ps[0].finish(p0, None).unwrap(), ps[1].finish(p1, None).unwrap(), ps[2].finish(p2, Some(&msg)).unwrap()]
    }

    fn run(ps: &[Silent; 3], b: u64, d: usize, t: usize, mode: u64) -> [EpochCorrelations; 3] {
        run_spec(ps, b, &Spec::epoch(d, t, mode)).map(EpochCorrelations::from_material)
    }

    fn sum_q(v: [&[Q]; 3]) -> Vec<Q> {
        (0..v[0].len()).map(|k| v[0][k].plus(v[1][k]).plus(v[2][k])).collect()
    }

    /// Opened pads: `(pad mod 2^27, r, b)`; must satisfy `pad = r + 2^26 b`, `r < 2^26`, `b in {0,1}`.
    fn open_pads(c: [&[u64]; 3]) -> Vec<(u64, u64, u64)> {
        (0..c[0].len() / 3)
            .map(|s| {
                let w = |j: usize| [c[0][3 * s + j], c[1][3 * s + j], c[2][3 * s + j]];
                let low = w(0).iter().fold(0u64, |a, &x| a.wrapping_add(x)) & LOW;
                let f = |v: [u64; 3]| add(add(v[0], v[1]), v[2]);
                (low, f(w(1)), f(w(2)))
            })
            .collect()
    }

    fn pads_consistent(c: [&[u64]; 3]) -> bool {
        open_pads(c).iter().all(|&(low, r, b)| r < HALF && b <= 1 && low == r + HALF * b)
    }

    #[test]
    fn silent_pads_are_consistent_across_rings() {
        let ps = parties([seed(1), seed(2), seed(3)]);
        let (d, t) = (16, 4);
        let c = run(&ps, 7, d, t, 0);
        assert!(pads_consistent([&c[0].corr_p, &c[1].corr_p, &c[2].corr_p]));
        assert!(pads_consistent([&c[0].corr_y, &c[1].corr_y, &c[2].corr_y]));
        let pads = open_pads([&c[0].corr_p, &c[1].corr_p, &c[2].corr_p]);
        let ones = pads.iter().filter(|p| p.2 == 1).count();
        assert!(ones > 0 && ones < pads.len(), "carry bit is constant");
        assert!(pads.iter().map(|p| p.1).collect::<std::collections::BTreeSet<_>>().len() > pads.len() - 2);

        let mut bad = c[2].corr_p.clone();
        bad[1] = add(bad[1], 1);
        assert!(!pads_consistent([&c[0].corr_p, &c[1].corr_p, &bad]));
        let mut bad = c[2].corr_p.clone();
        bad[0] = (bad[0] + 1) & LOW;
        assert!(!pads_consistent([&c[0].corr_p, &c[1].corr_p, &bad]));
    }

    #[test]
    fn silent_pads_drive_masked_extraction() {
        let ps = parties([seed(4), seed(5), seed(6)]);
        let (d, t) = (16, 2);
        let c = run(&ps, 3, d, t, 0);
        let mut rng = Entropy::open().unwrap();
        let n = t * d;
        let m: Vec<i64> = (0..n).map(|i| (i as i64 * 977) % 20011 - 10005).collect();
        let e: Vec<i64> = (0..n).map(|i| (i as i64 * 7919) % (QUARTER as i64) - (QUARTER as i64) / 2).collect();
        let mut x: [Vec<Q>; 3] = Default::default();
        for k in 0..n {
            let a = Q::rand(&mut rng);
            let b = Q::rand(&mut rng);
            let v = Q::small(crate::DELTA as i64 * m[k] + e[k]);
            x[0].push(a.plus(Q::small(QUARTER as i64)));
            x[1].push(b);
            x[2].push(v.minus(a).minus(b));
        }
        let parts: Vec<Vec<u64>> = (0..3).map(|i| masked(&x[i], &c[i].corr_p)).collect();
        let z: Vec<u64> = (0..n).map(|k| (parts[0][k] + parts[1][k] + parts[2][k]) & LOW).collect();
        let ext: Vec<Vec<u64>> = (0..3).map(|i| extract(i, &x[i], &c[i].corr_p, &z, INV_DELTA)).collect();
        for k in 0..n {
            let got = add(add(ext[0][k], ext[1][k]), ext[2][k]);
            assert_eq!(got, m[k].rem_euclid(P as i64) as u64, "extraction at {k}");
        }
        // the same openings under the other epoch pads must not decode
        let wrong: Vec<Vec<u64>> = (0..3).map(|i| extract(i, &x[i], &c[i].corr_y, &z, INV_DELTA)).collect();
        let bad = (0..n)
            .filter(|&k| add(add(wrong[0][k], wrong[1][k]), wrong[2][k]) != m[k].rem_euclid(P as i64) as u64)
            .count();
        assert!(bad > n / 2);
    }

    #[test]
    fn silent_lift_pads_lift_shares() {
        let ps = parties([seed(7), seed(8), seed(9)]);
        let (d, t) = (16, 1);
        let c = run(&ps, 1, d, t, 0);
        let mut rng = Entropy::open().unwrap();
        let want: Vec<i64> = (0..d).map(|i| i as i64 * 3 - 20).collect();
        let parts: Vec<[u64; 3]> = want.iter().map(|&u| rng.shares(u.rem_euclid(P as i64) as u64)).collect();
        let u_sh: Vec<Vec<u64>> = (0..3).map(|i| parts.iter().map(|p| p[i]).collect()).collect();
        let r1: Vec<_> = (0..3).map(|i| lift_round1_vec(i, &u_sh[i], &c[i].lift)).collect();
        let z_l: Vec<u64> = (0..d).map(|k| (r1[0].2[k] + r1[1].2[k] + r1[2].2[k]) & 0xffff).collect();
        let dm: Vec<Vec<u64>> = (0..3).map(|i| lift_round2_vec(i, &r1[i].1, &c[i].lift, &z_l)).collect();
        let kpr: Vec<u64> = (0..d)
            .map(|k| {
                let m = dm[0][k].wrapping_add(dm[1][k]).wrapping_add(dm[2][k]) & MASK43;
                assert_eq!(m & 0xffff, 0, "lift remainder at {k}");
                (m >> 16) & LOW
            })
            .collect();
        let uq: Vec<Vec<Q>> = (0..3).map(|i| lift_finish_vec(i, &r1[i].0, &c[i].lift, &kpr)).collect();
        for k in 0..d {
            let s = uq[0][k].plus(uq[1][k]).plus(uq[2][k]);
            assert_eq!(s, Q::small(want[k]), "lifted share at {k}");
        }
    }

    #[test]
    fn silent_beaver_products_and_masks() {
        let ps = parties([seed(10), seed(11), seed(12)]);
        let d = 4;
        let (ny, nsec) = (ny_for(d), crate::custody::nsec_for(d));
        let c = run(&ps, 2, d, 2, 1);
        for r in 0..c[0].masks.len() {
            for j in 0..3 {
                assert_eq!(c[0].masks[r][j].plus(c[1].masks[r][j]).plus(c[2].masks[r][j]), Ext::default());
            }
        }
        let StepBeaver::ShK(ref b0) = c[0].beaver else { panic!() };
        let StepBeaver::ShK(ref b1) = c[1].beaver else { panic!() };
        let StepBeaver::ShK(ref b2) = c[2].beaver else { panic!() };
        for (x, (y, z)) in b0.iter().zip(b1.iter().zip(b2)) {
            let a_u = sum_q([&x.a_u, &y.a_u, &z.a_u]);
            let b_k = sum_q([&x.b_k, &y.b_k, &z.b_k]);
            let a_s = sum_q([&x.a_s, &y.a_s, &z.a_s]);
            let b_sk = sum_q([&x.b_sk, &y.b_sk, &z.b_sk]);
            let c_uk = sum_q([&x.c_uk, &y.c_uk, &z.c_uk]);
            let c_usk = sum_q([&x.c_usk, &y.c_usk, &z.c_usk]);
            let c_sk = sum_q([&x.c_sk, &y.c_sk, &z.c_sk]);
            assert_eq!(a_s.len(), nsec);
            for i in 0..d {
                for j in 0..d {
                    assert_eq!(c_uk[i * d + j], a_u[i].times(b_k[j]));
                }
                for m in (0..nsec).step_by(97) {
                    assert_eq!(c_usk[i * nsec + m], a_u[i].times(b_sk[m]));
                }
            }
            for l in 0..C127_DEG {
                let want = negacyclic_sparse(&a_s[l * ny..(l + 1) * ny], &b_k);
                assert_eq!(&c_sk[l * ny..(l + 1) * ny], &want[..]);
            }
            assert_ne!(x.a_u, y.a_u);
        }
    }

    #[test]
    fn silent_correlations_need_every_pair_seed() {
        let base = [seed(20), seed(21), seed(22)];
        let mut alt = base;
        alt[2] = seed(23);
        let (a, b) = (parties(base), parties(alt));
        let (ca, cb) = (run(&a, 5, 16, 1, 0), run(&b, 5, 16, 1, 0));
        // worker 1 holds S_1 and S_0 only: its shares do not depend on S_2
        assert_eq!(ca[1].corr_p, cb[1].corr_p);
        assert_eq!(ca[1].lift, cb[1].lift);
        // but the opened correlations do
        let oa = open_pads([&ca[0].corr_p, &ca[1].corr_p, &ca[2].corr_p]);
        let ob = open_pads([&cb[0].corr_p, &cb[1].corr_p, &cb[2].corr_p]);
        assert_ne!(oa, ob);
    }

    #[test]
    fn silent_epoch_batch_is_punctured() {
        let mut ps = parties([seed(30), seed(31), seed(32)]);
        assert!(ps[0].prepare(9, &Spec::epoch(4, 1, 0), 1).is_ok());
        ps[0].puncture(9);
        assert!(ps[0].prepare(9, &Spec::epoch(4, 1, 0), 1).is_err());
        assert!(ps[0].prepare(10, &Spec::epoch(4, 1, 0), 1).is_ok());
    }

    fn pubk_sets(m: &[Material; 3]) -> Vec<[&BeaverPubK; 3]> {
        fn get(x: &Material) -> Vec<&BeaverPubK> {
            match x.beaver.as_ref().unwrap() {
                StepBeaver::PubK(v) => v.iter().collect(),
                _ => panic!("pubk expected"),
            }
        }
        let (a, b, c) = (get(&m[0]), get(&m[1]), get(&m[2]));
        (0..a.len()).map(|i| [a[i], b[i], c[i]]).collect()
    }

    #[test]
    fn silent_step_beaver_sets_are_fresh_and_single_use() {
        let mut ps = parties([seed(40), seed(41), seed(42)]);
        let (d, h) = (4, 3);
        let nsec = crate::custody::nsec_for(d);
        let spec = Spec { pads: 2 * h * d, lifts: h * d, rounds: 0, beaver: Some((d, h, 0)) };
        let step1 = run_spec(&ps, 1, &spec);
        for p in ps.iter_mut() {
            p.puncture(1);
        }
        let step2 = run_spec(&ps, 2, &spec);
        let open_a = |x: [&BeaverPubK; 3]| sum_q([&x[0].a_u, &x[1].a_u, &x[2].a_u]);
        let (s1, s2) = (pubk_sets(&step1), pubk_sets(&step2));
        for head in 0..h {
            let (a, b) = (s1[head], s2[head]);
            let a_u = open_a(a);
            let b_sk = sum_q([&a[0].b_sk, &a[1].b_sk, &a[2].b_sk]);
            let c = sum_q([&a[0].c_usk, &a[1].c_usk, &a[2].c_usk]);
            for i in 0..d {
                for m in (0..nsec).step_by(131) {
                    assert_eq!(c[i * nsec + m], a_u[i].times(b_sk[m]));
                }
            }
            assert_ne!(a_u, open_a(b), "head {head} reuses its Beaver mask across steps");
            if head > 0 {
                assert_ne!(a_u, open_a(s1[head - 1]), "heads share a Beaver mask");
            }
        }
        // step 1's batch is gone on every worker: its sets cannot be expanded a second time
        assert!(ps.iter().all(|p| p.prepare(1, &spec, 1).is_err()));
        assert!(pads_consistent([&step2[0].pads, &step2[1].pads, &step2[2].pads]));
    }
}
