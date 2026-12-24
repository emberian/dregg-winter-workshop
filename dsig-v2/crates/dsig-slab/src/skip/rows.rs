//! The row rounds of the skip zerocheck, two rounds to a pass (after Flock, arXiv 2607.27491,
//! `p3-flock`'s `zerocheck/multilinear`).
//!
//! The sum-check is [`super::prove`]'s: `sum_m weight_m sum_x chi_m(x_{v_m..}) eq(tau, x) (A_m B_m +
//! C_m)(lambda, x)`, a region's row variables bound lowest first, degree three, each round sent as
//! its values at the nodes `0..=3` with the `eq` factor of the bound variable split off (Gruen,
//! ePrint 2024/108): a region's round is `t0 = sum_y eq(tau_{t+1..}, y) q(0, y)` and `tinf` (the
//! leading coefficient of `q` along the round's variable), `t1` following from the running claim.
//! The transcript is the one round at a time sum-check's; only the prover's passes differ:
//!
//! * `C` is never read: an honest table has `C = A & B` on every bit, so the passes fold the
//!   bits `a & b`. (A table whose `C` side differs is caught where the finals meet the committed
//!   words: the caller's `C~` is the committed one, not this fold.)
//! * A pass sends two rounds. Over a quad of positions `4j + u + 2w` (`u` the first round's
//!   variable, `w` the second's) eight eq-weighed sums give the first round and the second as a
//!   quadratic in the first round's challenge `r`: `q(r, w, j) = (1 + r) S0 + r S1 + r (1 + r) S2`
//!   for `S0 = q(0, w, j)`, `S1 = q(1, w, j)`, `S2` the product of the differences.
//! * Rounds 0 and 1 read the packed words; rounds 2 and 3 read them again through byte tables of
//!   `eq((r_0, r_1), .) L_j(lambda)` (four rows to a position) and store the `A`, `B`, `C` tables
//!   at a quarter of the rows; every later pass folds the two pending challenges into the stored
//!   tables while it sums the next two rounds.
//!
//! Inside a `dsig_slab::gpu` scope a region of at least [`crate::gpu::SKIP_GPU_MIN_ROWS`] rows
//! runs its rounds one at a time on the device instead ([`Src::Gpu`]): its tables `A`, `B`, `C`
//! expanded there from the rows already on the device for the products on the coset, each round's
//! `[t0, tinf]` the sums of the folded tables (the same values a pass gives), until the tables
//! are [`crate::gpu::ZEROCHECK_CPU_TAIL_ROWS`] long and come to the host.

use dsig_binfield::{BinExt, ChallengeField};
use dsig_binfield::ext::{fold_slice, weighted_pair_products_01inf};
use dsig_binfield::poly::eq_table;
use dsig_field::Field as _;
use dsig_field::arena::Buf;
use dsig_field::par;
use dsig_field::sumcheck::encode_round_evals;

use super::fold::{BLOCK, WordFold};
use super::{BITS, WORDS};
use crate::hidden::Tx;
/// Quads of a call of [`quad_sums`].
pub(crate) const QUADS: usize = BLOCK / 4;
/// `log2` of the low factor of a pass's `eq` weight; a task covers one high index.
const EQ_LO: usize = 10;
/// `log2` of the low factor of a GPU round's `eq` weight (at most 4,096 entries).
#[cfg(feature = "vulkan")]
const GPU_EQ_LO: usize = 12;

/// A GPU region's queued round: the device's sums of the next round, and whether it stays there.
#[cfg(feature = "vulkan")]
type GpuRound = crate::gpu::dsig_vulkan::service::Pending<Result<Option<[BinExt; 2]>, crate::gpu::dsig_vulkan::Error>>;

/// One region: `2^vars` rows of [`WORDS`] packed words, on the host or on the GPU (where the
/// products on the coset read them), its scalar `weight` and `claim = sum_x eq(tau[..v], x) (A B +
/// C)(lambda, x)` (without `weight` and the zero-suffix factor).
pub(crate) struct RowsRegion {
    pub weight: BinExt,
    pub claim: BinExt,
    pub vars: usize,
    pub rows: super::Rows,
}

/// The eight sums of two rounds over the quads of `vals` (at most [`QUADS`]; positions `4i + u + 2w`),
/// quad `i` weighed by `w[i]`: `[S(0,0), S(0,1), D(0), D(1), S(1,0), E0, E1, E01]` with `S(u, w) = sum (A B +
/// C)` at `(u, w)`, `D(w)` the products of the differences along `u` at `w`, `E0`, `E1` those along
/// `w` at `u = 0, 1` and `E01` the product of the sums of all four. A quad whose `C` is zero and whose `A` or
/// `B` is adds nothing and is left out.
pub(crate) fn quad_sums<E: ChallengeField>(w: &[E], vals: [&[E]; 3]) -> [E; 8] {
    let [a, b, c] = vals;
    let mut x = [[E::ZERO; 2 * QUADS]; 2];
    let mut y = [[E::ZERO; 2 * QUADS]; 3];
    let mut z = [[E::ZERO; 2 * QUADS]; 2];
    let mut c0 = [E::ZERO; QUADS];
    let mut c1 = [E::ZERO; QUADS];
    let mut live = [E::ZERO; QUADS];
    let mut nq = 0;
    let zero = |v: &[E]| v.iter().all(|&x| x == E::ZERO);
    for (q, &weight) in w.iter().enumerate() {
        let at = 4 * q..4 * q + 4;
        let (a, b, c) = (&a[at.clone()], &b[at.clone()], &c[at]);
        if zero(c) && (zero(a) || zero(b)) {
            continue;
        }
        for u in 0..2 {
            let (p, q, o) = (u, 2 + u, 2 * nq + u);
            x[0][o] = a[p];
            x[1][o] = b[p];
            y[0][o] = a[q];
            y[1][o] = b[q];
            y[2][o] = c[q];
            z[0][o] = a[p] ^ a[q];
            z[1][o] = b[p] ^ b[q];
        }
        c0[nq] = c[0];
        c1[nq] = c[1];
        live[nq] = weight;
        nq += 1;
    }
    if nq == 0 {
        return [E::ZERO; 8];
    }
    let (n2, w) = (2 * nq, &live[..nq]);
    let [x00, x10, d0] = E::weighted_pair_products_01inf(w, &x[0][..n2], &x[1][..n2]);
    let [k0, k1] = E::dot2_shared_lhs(w, &c0[..nq], &c1[..nq]);
    let [s01, d1] = E::weighted_zerocheck_t0_tinf(w, &y[0][..n2], &y[1][..n2], &y[2][..n2]);
    let [e0, e1, e01] = E::weighted_pair_products_01inf(w, &z[0][..n2], &z[1][..n2]);
    [x00 ^ k0, s01, d0, d1, x10 ^ k1, e0, e1, e01]
}

/// Two rounds from the eight sums of [`quad_sums`]: the first's `[t0, tinf]`, `tn` the coordinate of `tau` of the
/// second's variable, and the second's as `[S0, S1, S2]` of its `t0`, then of its `tinf` ([`second_round`]).
pub(crate) fn two_rounds<E: ChallengeField>(s: [E; 8], tn: E) -> ([E; 2], [E; 6]) {
    let one_tn = E::ONE ^ tn;
    ([(one_tn * s[0]) ^ (tn * s[1]), (one_tn * s[2]) ^ (tn * s[3])], [s[0], s[4], s[2], s[5], s[6], s[7]])
}

/// The second round's `[t0, tinf]` once the first's variable is bound to `r`.
pub(crate) fn second_round<E: ChallengeField>(s: [E; 6], r: E) -> [E; 2] {
    let (one_r, rr) = (E::ONE ^ r, r * (E::ONE ^ r));
    [(one_r * s[0]) ^ (r * s[1]) ^ (rr * s[2]), (one_r * s[3]) ^ (r * s[4]) ^ (rr * s[5])]
}

/// One pass over `n_pos` positions whose values `values(pos0, n, out)` gives: the eight sums of
/// [`quad_sums`] weighed by `eq(tau_rest, quad)`, and the values themselves when `store`.
fn pass(
    n_pos: usize,
    tau_rest: &[BinExt],
    read_bytes: usize,
    store: bool,
    values: &(dyn Fn(usize, usize, &mut [[BinExt; BLOCK]; 3]) + Sync),
) -> ([BinExt; 8], Option<[Vec<BinExt>; 3]>) {
    assert_eq!(n_pos, 4 << tau_rest.len(), "a quad per index of the rest of tau");
    let lo_vars = tau_rest.len().min(EQ_LO);
    let (lo, hi) = (eq_table(&tau_rest[..lo_vars]), eq_table(&tau_rest[lo_vars..]));
    let lo_q = lo.len();
    let mut outs: Option<[Vec<BinExt>; 3]> = store.then(|| core::array::from_fn(|_| Vec::with_capacity(n_pos)));
    let dst: Option<[par::DisjointOut<'_, BinExt>; 3]> = outs.as_mut().map(|o| o.each_mut().map(|v| par::DisjointOut::new(v, n_pos)));
    dsig_field::traffic::stream(read_bytes, if store { 3 * n_pos * dsig_binfield::BIN_EXT_BYTES } else { 0 });
    let sums = par::fold_range(
        hi.len(),
        1,
        || [BinExt::ZERO; 8],
        |acc, h| {
            let mut vals = [[BinExt::ZERO; BLOCK]; 3];
            let mut s = [BinExt::ZERO; 8];
            let mut q = 0;
            while q < lo_q {
                let nq = (lo_q - q).min(QUADS);
                let pos0 = 4 * (h * lo_q + q);
                values(pos0, 4 * nq, &mut vals);
                if let Some(d) = &dst {
                    for (d, v) in d.iter().zip(&vals) {
                        // SAFETY: task `h` alone writes positions `4 h lo_q .. 4 (h + 1) lo_q`.
                        unsafe { d.put(pos0, &v[..4 * nq]) };
                    }
                }
                // A block of padding rows (an operand side zero throughout, so `C` too) adds nothing.
                let zero = |v: &[BinExt]| v.iter().all(|&x| x == BinExt::ZERO);
                if !zero(&vals[0][..4 * nq]) && !zero(&vals[1][..4 * nq]) {
                    let part = quad_sums(&lo[q..q + nq], [&vals[0][..4 * nq], &vals[1][..4 * nq], &vals[2][..4 * nq]]);
                    for (x, y) in s.iter_mut().zip(part) {
                        *x ^= y;
                    }
                }
                q += nq;
            }
            core::array::from_fn(|i| acc[i] ^ (hi[h] * s[i]))
        },
        |x, y| core::array::from_fn(|i| x[i] ^ y[i]),
    );
    drop(dst);
    if let Some(o) = outs.as_mut() {
        for v in o.iter_mut() {
            // SAFETY: the tasks' blocks tile `0 .. n_pos` and every one was written.
            unsafe { v.set_len(n_pos) };
        }
    }
    (sums, outs)
}

/// `t` folded at `rs` (lowest variable first).
fn fold_at(t: &[BinExt], rs: &[BinExt]) -> Vec<BinExt> {
    let mut cur = t.to_vec();
    for &r in rs {
        let mut next = vec![BinExt::ZERO; cur.len() / 2];
        fold_slice(&cur, r, &mut next);
        cur = next;
    }
    cur
}

enum Src {
    /// Rounds 0 to 3 from the packed words.
    Words { a: Buf<u64>, b: Buf<u64> },
    /// `A`, `B`, `C` at the challenges bound so far less `pending`.
    Tables([Vec<BinExt>; 3]),
    /// `A`, `B`, `C` at the challenges bound so far, on the GPU, with the current round's
    /// `[t0, tinf]`, or the bind of the last challenge still on the device (`queued`).
    #[cfg(feature = "vulkan")]
    Gpu { z: crate::gpu::ServiceZerocheck, sums: [BinExt; 2], queued: Option<(GpuRound, bool)>, start: crate::slab::Span },
}

struct Region {
    bitw: [BinExt; BITS],
    tau: Vec<BinExt>,
    /// `prod_{s < round} eq(tau_s, r_s)`.
    k: BinExt,
    /// `sum_x eq(tau[round..], x) q(r, x)` without `k`.
    u_claim: BinExt,
    round: usize,
    /// The current round's `[t0, t1, tinf]` and its message at the nodes `0..=3`.
    cur: [BinExt; 3],
    msg: [BinExt; 4],
    src: Src,
    chis: Vec<BinExt>,
    pending: Vec<BinExt>,
    /// The second round of a pass: `[S0, S1, S2]` of its `t0`, then of its `tinf`.
    second: Option<[BinExt; 6]>,
}

impl Region {
    fn new(bitw: &[BinExt; BITS], tau: &[BinExt], claim: BinExt, rows: super::Rows) -> Self {
        let v = tau.len();
        let (a, b) = match rows {
            super::Rows::Host { a, b } => (a, b),
            #[cfg(feature = "vulkan")]
            super::Rows::Gpu(gpu) => {
                let mut region = Self::with_src(bitw, tau, claim, Src::Tables(Default::default()));
                region.start_gpu(gpu);
                return region;
            }
        };
        // The word passes recover `t1` of rounds 0 to 3 from the claim: their `tau` coordinates
        // (pinned constants, never zero) must not be zero.
        let src = if v >= 4 && tau[..4].iter().all(|&t| t != BinExt::ZERO) {
            Src::Words { a, b }
        } else {
            let fold = WordFold::new(bitw, &[BinExt::ONE]);
            let n = 1usize << v;
            let mut t: [Vec<BinExt>; 3] = core::array::from_fn(|_| Vec::with_capacity(n));
            let mut vals = [[BinExt::ZERO; BLOCK]; 3];
            for pos0 in (0..n).step_by(BLOCK) {
                let m = (n - pos0).min(BLOCK);
                fold.fold(&a, &b, pos0, m, &mut vals);
                for (t, v) in t.iter_mut().zip(&vals) {
                    t.extend_from_slice(&v[..m]);
                }
            }
            Src::Tables(t)
        };
        Self::with_src(bitw, tau, claim, src)
    }

    fn with_src(bitw: &[BinExt; BITS], tau: &[BinExt], claim: BinExt, src: Src) -> Self {
        let v = tau.len();
        Self {
            bitw: *bitw,
            tau: tau.to_vec(),
            k: BinExt::ONE,
            u_claim: claim,
            round: 0,
            cur: [BinExt::ZERO; 3],
            msg: [BinExt::ZERO; 4],
            src,
            chis: Vec::with_capacity(v),
            pending: Vec::with_capacity(2),
            second: None,
        }
    }

    fn vars(&self) -> usize {
        self.tau.len()
    }

    /// Whether the region's tables are on the GPU.
    fn on_gpu(&self) -> bool {
        #[cfg(feature = "vulkan")]
        if matches!(self.src, Src::Gpu { .. }) {
            return true;
        }
        false
    }

    /// The factors `lo`, `hi` of `eq(tau[round + 1..], .)`, the weights of round `round`'s pairs:
    /// halves of the variables (the device forms each pair's weight as one product either way, and
    /// the host builds `2 2^(n/2)` entries instead of up to `2^12`).
    #[cfg(feature = "vulkan")]
    fn gpu_factors(&self, round: usize) -> (Vec<BinExt>, Vec<BinExt>) {
        let rest = &self.tau[round + 1..];
        let lo = rest.len().div_ceil(2).min(GPU_EQ_LO);
        (eq_table(&rest[..lo]), eq_table(&rest[lo..]))
    }

    /// A region on the GPU at round 0: its tables at the bit weights, and round 0's sums queued
    /// (collected by the first [`Region::prepare`]). Round `t` stays there while `tau[t]` is not
    /// zero (its `t1` then follows from the claim) and the tables are longer than
    /// [`crate::gpu::ZEROCHECK_CPU_TAIL_ROWS`].
    #[cfg(feature = "vulkan")]
    fn start_gpu(&mut self, gpu: crate::gpu::ServiceSkip) {
        fn gpu_err<T>(e: crate::gpu::dsig_vulkan::Error) -> T {
            panic!("Vulkan skip row rounds failed inside try_with_gpu scope: {e}")
        }
        let start = crate::slab::Span::now();
        let mut z = gpu.into_zerocheck(&self.bitw).unwrap_or_else(gpu_err);
        if self.tau[0] == BinExt::ZERO || z.len() <= crate::gpu::ZEROCHECK_CPU_TAIL_ROWS {
            self.src = Src::Tables(Self::download(&z));
            return;
        }
        let (lo, hi) = self.gpu_factors(0);
        let first = z.sums(lo, hi);
        self.src = Src::Gpu { z, sums: [BinExt::ZERO; 2], queued: Some((first, true)), start };
    }

    #[cfg(feature = "vulkan")]
    fn download(z: &crate::gpu::ServiceZerocheck) -> [Vec<BinExt>; 3] {
        Self::download_ms(z).0
    }

    /// The tables on the host and the device's kernel milliseconds for them so far.
    #[cfg(feature = "vulkan")]
    fn download_ms(z: &crate::gpu::ServiceZerocheck) -> ([Vec<BinExt>; 3], f64) {
        let (tables, ms) = z.download().unwrap_or_else(|e| panic!("Vulkan skip row tables download failed inside try_with_gpu scope: {e}"));
        crate::gpu::record_zerocheck_kernel_ms(ms);
        (tables, ms)
    }

    /// Queue a GPU region's bind of its round (already counted in `self.round`) at `r`: the
    /// device folds the tables and sums the next round, or the tables come to the host; the
    /// result is collected by [`Region::collect_gpu`], so the caller queues every region's bind
    /// before it waits for any.
    #[cfg(feature = "vulkan")]
    fn bind_gpu(&mut self, r: BinExt) {
        let t = self.round;
        let Src::Gpu { z, .. } = &self.src else { unreachable!("a GPU region") };
        let stay = t < self.tau.len() && self.tau[t] != BinExt::ZERO && z.len() / 2 > crate::gpu::ZEROCHECK_CPU_TAIL_ROWS;
        let factors = stay.then(|| self.gpu_factors(t));
        let Src::Gpu { z, queued, .. } = &mut self.src else { unreachable!("a GPU region") };
        *queued = Some((z.bind(r, factors), stay));
    }

    /// The queued bind's sums, or the tables on the host when the region leaves the device.
    #[cfg(feature = "vulkan")]
    fn collect_gpu(&mut self) {
        let Src::Gpu { z, sums, queued, start } = &mut self.src else { return };
        let Some((round, stay)) = queued.take() else { return };
        let next = round.wait().unwrap_or_else(|e| panic!("Vulkan skip row round failed inside try_with_gpu scope: {e}"));
        match next {
            Some(next) if stay => *sums = next,
            _ => {
                let (tables, ms) = Self::download_ms(z);
                let rows = 1usize << self.tau.len();
                crate::slab::trace(
                    "rows: GPU region",
                    *start,
                    format_args!("2^{} rows, {} rounds on the device, kernels {ms:.3} ms", rows.trailing_zeros(), self.round),
                );
                self.src = Src::Tables(tables);
            }
        }
    }

    /// The tables with every pending challenge folded in.
    fn settle(&mut self) {
        if let Src::Tables(t) = &mut self.src {
            for side in t.iter_mut() {
                *side = fold_at(side, &self.pending);
            }
        }
        self.pending.clear();
    }

    /// `[A, B, C]` at the region's point, once every round is bound.
    fn finals(&mut self) -> [BinExt; 3] {
        assert_eq!(self.round, self.vars());
        #[cfg(feature = "vulkan")]
        self.collect_gpu();
        self.settle();
        let Src::Tables(t) = &self.src else { unreachable!("a region ends on its tables") };
        [t[0][0], t[1][0], t[2][0]]
    }

    /// The first round of a pass from its eight sums; the second waits for the challenge.
    fn first_of(&mut self, s: [BinExt; 8]) -> (BinExt, Option<BinExt>, BinExt) {
        let ([t0, tinf], second) = two_rounds(s, self.tau[self.round + 1]);
        self.second = Some(second);
        (t0, None, tinf)
    }

    /// The current round's message.
    fn prepare(&mut self) {
        let t = self.round;
        let v = self.vars();
        #[cfg(feature = "vulkan")]
        self.collect_gpu();
        #[cfg(feature = "vulkan")]
        let on_gpu = match &self.src {
            Src::Gpu { sums, .. } => Some(*sums),
            _ => None,
        };
        #[cfg(not(feature = "vulkan"))]
        let on_gpu: Option<[BinExt; 2]> = None;
        let (t0, t1, tinf) = if let Some([t0, tinf]) = on_gpu {
            (t0, None, tinf)
        } else if let Some(s) = self.second.take() {
            let [t0, tinf] = second_round(s, *self.chis.last().expect("the first round of the pass is bound"));
            (t0, None, tinf)
        } else {
            match core::mem::replace(&mut self.src, Src::Tables(Default::default())) {
                Src::Words { a, b } => {
                    debug_assert!(t == 0 || t == 2);
                    let fold = WordFold::new(&self.bitw, &eq_table(&self.chis));
                    let n_pos = (a.len() / WORDS) >> t;
                    let words = 2 * a.len() * core::mem::size_of::<u64>();
                    let (s, outs) = pass(n_pos, &self.tau[t + 2..], words, t == 2, &|pos0, n, out| fold.fold(&a, &b, pos0, n, out));
                    self.src = match outs {
                        Some(tables) => Src::Tables(tables),
                        None => Src::Words { a, b },
                    };
                    self.first_of(s)
                }
                #[cfg(feature = "vulkan")]
                Src::Gpu { .. } => unreachable!("a GPU region's round comes from its sums"),
                Src::Tables(tables) => {
                    let paired = v - t >= 2 && self.tau[t] != BinExt::ZERO && self.tau[t + 1] != BinExt::ZERO;
                    if paired {
                        let k = self.pending.len();
                        let n_pos = tables[0].len() >> k;
                        let pending = &self.pending;
                        let fold_block = |pos0: usize, n: usize, out: &mut [[BinExt; BLOCK]; 3]| {
                            let mut tmp = [BinExt::ZERO; 2 * BLOCK];
                            for (side, o) in tables.iter().zip(out.iter_mut()) {
                                let src = &side[pos0 << k..(pos0 + n) << k];
                                if src.iter().all(|&x| x == BinExt::ZERO) {
                                    o[..n].fill(BinExt::ZERO);
                                    continue;
                                }
                                match *pending.as_slice() {
                                    [] => o[..n].copy_from_slice(src),
                                    [r] => fold_slice(src, r, &mut o[..n]),
                                    [r0, r1] => {
                                        fold_slice(src, r0, &mut tmp[..2 * n]);
                                        fold_slice(&tmp[..2 * n], r1, &mut o[..n]);
                                    }
                                    _ => unreachable!("at most two pending challenges"),
                                }
                            }
                        };
                        let bytes = 3 * tables[0].len() * dsig_binfield::BIN_EXT_BYTES;
                        let (s, outs) = pass(n_pos, &self.tau[t + 2..], bytes, true, &fold_block);
                        self.src = Src::Tables(outs.expect("a table pass stores"));
                        self.pending.clear();
                        self.first_of(s)
                    } else {
                        self.src = Src::Tables(tables);
                        self.settle();
                        let Src::Tables([a, b, c]) = &self.src else { unreachable!() };
                        let e = eq_table(&self.tau[t + 1..]);
                        let [s0, s1, sinf] = weighted_pair_products_01inf(&e, a, b);
                        let (mut c0, mut c1) = (BinExt::ZERO, BinExt::ZERO);
                        for (y, &ey) in e.iter().enumerate() {
                            c0 ^= ey * c[2 * y];
                            c1 ^= ey * c[2 * y + 1];
                        }
                        (s0 ^ c0, Some(s1 ^ c1), sinf)
                    }
                }
            }
        };
        let tau = self.tau[t];
        let t1 = t1.unwrap_or_else(|| (self.u_claim ^ ((BinExt::ONE ^ tau) * t0)) * tau.inverse());
        self.cur = [t0, t1, tinf];
        let (x2, x3) = (BinExt::domain_node(2), BinExt::domain_node(3));
        let one_tau = BinExt::ONE ^ tau;
        let dq = t0 ^ t1;
        let q2 = t0 ^ dq.mul_node(2) ^ tinf.mul_node(6);
        let q3 = q2 ^ dq;
        let k = self.k;
        self.msg = [k * one_tau * t0, k * tau * t1, k * (one_tau ^ x2) * q2, k * (one_tau ^ x3) * q3];
    }

    /// Bind the current round's variable to `r`.
    fn bind(&mut self, r: BinExt) {
        let [t0, t1, tinf] = self.cur;
        self.u_claim = t0 ^ (r * ((t0 ^ t1) ^ ((BinExt::ONE ^ r) * tinf)));
        self.k *= BinExt::ONE ^ self.tau[self.round] ^ r;
        self.chis.push(r);
        if matches!(self.src, Src::Tables(_)) {
            self.pending.push(r);
        }
        self.round += 1;
        #[cfg(feature = "vulkan")]
        if matches!(self.src, Src::Gpu { .. }) {
            self.bind_gpu(r);
        }
    }
}

/// The row rounds of a zerocheck whose bit variables were bound by a univariate skip: the
/// sum-check of
///
/// ```text
/// sum_m weight_m sum_{x in {0,1}^V} chi_m(x_{v_m..}) eq(tau, x) (A_m B_m + C_m)(x_{<v_m}),
/// A_m(x) = sum_j bitw[j] a_m[x]_j (bit j of row x),   C_m = A_m & B_m bit by bit,   chi_m(y) = prod_q (1 + y_q)
/// ```
///
/// over the `V = tau.len()` row variables, largest region first (`v_0 = V`); a region with fewer
/// variables is zero beyond its own rows. Degree three; `V` messages as sent, the point, and each
/// region's `(A_m, B_m, C_m)` at its prefix of the point. The receiver's last check is that the
/// reduced claim is `eq(tau, r) sum_m weight_m prod_{q >= v_m} (1 + r_q) (A_m B_m + C_m)`.
pub(crate) fn prove_rows(
    tau: &[BinExt],
    bitw: &[BinExt; BITS],
    regions: Vec<RowsRegion>,
    label: &[u8],
    tx: &mut Tx<'_>,
) -> (Vec<Vec<BinExt>>, Vec<BinExt>, Vec<[BinExt; 3]>) {
    let vars = tau.len();
    let x2 = BinExt::domain_node(2);
    let x3 = BinExt::domain_node(3);
    // `suf[q] = prod_{j >= q} (1 + tau_j)`: what a region's missing variables contribute while
    // it is active; once finished it contributes `eq(tau_j, r_j) (1 + r_j)` per later variable.
    let mut suf = vec![BinExt::ONE; vars + 1];
    for q in (0..vars).rev() {
        suf[q] = suf[q + 1] * (BinExt::ONE ^ tau[q]);
    }
    let mut phase = crate::slab::PhaseTimer::start();
    let mut finals = vec![[BinExt::ZERO; 3]; regions.len()];
    let mut finished = BinExt::ZERO;
    let mut active: Vec<(usize, BinExt, BinExt, Region)> = Vec::with_capacity(regions.len());
    for (m, reg) in regions.into_iter().enumerate() {
        let v = reg.vars;
        assert!(v <= vars, "a region of at most 2^V rows");
        let mut region = Region::new(bitw, &tau[..v], reg.claim, reg.rows);
        if v == 0 {
            let fin = region.finals();
            finals[m] = fin;
            finished ^= reg.weight * ((fin[0] * fin[1]) ^ fin[2]);
        } else {
            active.push((m, reg.weight, reg.weight * suf[v], region));
        }
    }
    // The host's regions first, while the device works on its regions' first sums; then those.
    // (The sums over the regions do not depend on their order.)
    for gpu in [false, true] {
        for (_, _, _, region) in active.iter_mut().filter(|(_, _, _, r)| r.on_gpu() == gpu) {
            region.prepare();
        }
    }
    phase.lap("rows: rounds 0-1 from the words");
    let mut rounds = Vec::with_capacity(vars);
    let mut challenges = Vec::with_capacity(vars);
    for round_idx in 0..vars {
        let mut sums = [BinExt::ZERO; 4];
        let one_plus_tau = BinExt::ONE ^ tau[round_idx];
        let scale = finished * suf[round_idx + 1];
        sums[0] ^= scale * one_plus_tau;
        sums[2] ^= scale * (one_plus_tau ^ x2) * (BinExt::ONE ^ x2);
        sums[3] ^= scale * (one_plus_tau ^ x3) * (BinExt::ONE ^ x3);
        for (_, _, scale, region) in &active {
            for (sum, value) in sums.iter_mut().zip(region.msg) {
                *sum ^= *scale * value;
            }
        }
        let msg = encode_round_evals(&sums);
        rounds.push(tx.send(label, &msg));
        let r = tx.draw_challenge();
        challenges.push(r);
        finished *= (one_plus_tau ^ r) * (BinExt::ONE ^ r);
        // Every region binds first (a GPU region's bind is queued on the device), then the host's
        // regions are finished or prepared while the device works, then the device's.
        for (_, _, _, region) in active.iter_mut() {
            region.bind(r);
        }
        for gpu in [false, true] {
            active.retain_mut(|(m, weight, _, region)| {
                if region.on_gpu() != gpu {
                    true
                } else if region.round == region.vars() {
                    let fin = region.finals();
                    finals[*m] = fin;
                    finished ^= *weight * region.k * ((fin[0] * fin[1]) ^ fin[2]);
                    false
                } else {
                    region.prepare();
                    true
                }
            });
        }
        if round_idx == 1 {
            phase.lap("rows: rounds 2-3 from the words, tables stored");
        }
    }
    phase.lap("rows: table passes");
    (rounds, challenges, finals)
}
