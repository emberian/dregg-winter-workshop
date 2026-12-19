//! Prototype, for measurement only: ember's CRT multiply (machine design, section 10.1) priced
//! against [`IntMulCo`] on the same core. Not a protocol of the crate: the test times the
//! prover's work of each half at its fields and checks nothing but the kernels' algebra.
//!
//! Decided 2026-12-19 (persvati bench core, one thread, `2^16` rows, us a row inside this one
//! harness): `(V, E) = (192, 192)` 19.8, the mod `2^64 - 1` half `(64, 192)` 13.5, the torus half
//! in the tower `(128, 384)` 35.8, `(64, 128)` 13.0, `(128, 128)` 17.8. The CRT variant costs 2.5
//! times the single check at `GF(2^192)` in the tower and 1.56 times with a `GF(2^128)` challenge
//! field: not built. Kept as the record of that measurement.
//!
//! A `64 x 64 -> 128` product is determined by `a b mod (2^64 - 1)` and `a b mod (2^64 + 1)` plus
//! the parity of the low bit (Lean `Dsig.Spine.IntMulCrt.crt_roots_exact`). Each congruence is
//! one run of [`IntMulCo`]'s reduction in its own group: `GF(2^64)^*` for the first, the norm-one
//! torus of `GF(2^128)^*` for the second. Per row each half has [`IntMulCo`]'s three trees (the
//! variable-base tree's 64 leaves `sel(b_i, A^(2^i))` from 63 squarings of the hidden base, the
//! linear tree's 128 leaves and the base tree's 64), the batched tree reduction from the root,
//! and the Frobenius step over the 64 variable-base columns.
//!
//! What a half costs is set by two fields: `V`, where its tree values live (`GF(2^64)` or
//! `GF(2^128)`), and `E`, the challenge field its sum-checks run over, which must contain `V`.
//! In our tower `GF(2^64) ⊂ GF(2^192)` but `GF(2^128)` is in neither `GF(2^192)` nor `GF(2^320)`:
//! the torus half's bound tables then live in `GF(2^128) ⊗ GF(2^192) = GF(2^384)`, and the
//! alternative is a challenge field `GF(2^128)` itself, outside the tower. The prototype runs one
//! generic forest (256 leaves a row, materialized, binary product gates) and one Frobenius-shaped
//! sum-check at each `(V, E)`, and the full [`IntMulCo`] prover at `GF(2^192)` and `GF(2^320)` in
//! the same binary, so the halves are priced by the measured ratio to the prototype's run at the
//! field [`IntMulCo`] uses.
//!
//! `GF(2^128) = GF(2^64)[u] / (u^2 + u + beta)` and `GF(2^384) = GF(2^192)[u] / (u^2 + u + beta)`,
//! `beta = X^k` the first power of `GF(2^64)`'s generator of trace one, so `GF(2^64)` and
//! `GF(2^192)` are coordinate subfields and a product by `beta` is a shift and a reduction.

use super::*;
use dsig_binfield::clmul::clmul_u64;
use dsig_binfield::gf64::reduce128;
use std::hint::black_box;
use std::time::Instant;

// ------------------------------------------------------------------------------------------------
// The fields
// ------------------------------------------------------------------------------------------------

trait Ring: Copy + Default + PartialEq + Send + Sync + core::fmt::Debug {
    fn one() -> Self;
    fn add(self, o: Self) -> Self;
    fn mul(self, o: Self) -> Self;
    fn rand(rng: &mut XofRng) -> Self;
}

/// `E` over its subfield `V`.
trait Over<V: Ring>: Ring {
    fn emb(v: V) -> Self;
    fn mulv(self, v: V) -> Self;
}

impl Over<GF2_64> for GF2_64 {
    #[inline(always)]
    fn emb(v: GF2_64) -> Self {
        v
    }
    #[inline(always)]
    fn mulv(self, v: GF2_64) -> Self {
        self * v
    }
}

impl Ring for GF2_64 {
    fn one() -> Self {
        GF2_64(1)
    }
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        self ^ o
    }
    #[inline(always)]
    fn mul(self, o: Self) -> Self {
        self * o
    }
    fn rand(rng: &mut XofRng) -> Self {
        GF2_64(rng.next_u64())
    }
}

macro_rules! ext_ring {
    ($t:ty) => {
        impl Ring for $t {
            fn one() -> Self {
                <$t as dsig_field::Field>::ONE
            }
            #[inline(always)]
            fn add(self, o: Self) -> Self {
                self ^ o
            }
            #[inline(always)]
            fn mul(self, o: Self) -> Self {
                self * o
            }
            fn rand(rng: &mut XofRng) -> Self {
                let w: Vec<GF2_64> = (0..<$t as ChallengeField>::WORDS).map(|_| GF2_64(rng.next_u64())).collect();
                <$t as ChallengeField>::from_words(&w)
            }
        }
        impl Over<GF2_64> for $t {
            #[inline(always)]
            fn emb(v: GF2_64) -> Self {
                <$t as ChallengeField>::from_gf64(v)
            }
            #[inline(always)]
            fn mulv(self, v: GF2_64) -> Self {
                self.mul_gf64(v)
            }
        }
        impl Over<$t> for $t {
            #[inline(always)]
            fn emb(v: $t) -> Self {
                v
            }
            #[inline(always)]
            fn mulv(self, v: $t) -> Self {
                self * v
            }
        }
    };
}

ext_ring!(BinExt192);
ext_ring!(BinExt);

/// `k` with `Tr(X^k) = 1`, the least (`crt_fields_are_fields` checks it): `u^2 + u + X^k` is
/// irreducible over `GF(2^64)` and over `GF(2^192)`.
const BETA_SHIFT: u32 = 61;

#[inline(always)]
fn mul_beta64(x: GF2_64) -> GF2_64 {
    GF2_64(reduce128(u128::from(x.0) << BETA_SHIFT))
}

/// `GF(2^128) = GF(2^64)[u] / (u^2 + u + beta)`, `[c0, c1]` for `c0 + c1 u`.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
struct F128([GF2_64; 2]);

impl Ring for F128 {
    fn one() -> Self {
        F128([GF2_64(1), GF2_64(0)])
    }
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        F128([self.0[0] ^ o.0[0], self.0[1] ^ o.0[1]])
    }
    #[inline(always)]
    fn mul(self, o: Self) -> Self {
        let [a0, a1] = self.0;
        let [b0, b1] = o.0;
        let p0 = clmul_u64(a0.0, b0.0);
        let p1 = reduce128(clmul_u64(a1.0, b1.0));
        let p2 = clmul_u64(a0.0 ^ a1.0, b0.0 ^ b1.0);
        let c0 = reduce128(p0 ^ (u128::from(p1) << BETA_SHIFT));
        F128([GF2_64(c0), GF2_64(reduce128(p2 ^ p0))])
    }
    fn rand(rng: &mut XofRng) -> Self {
        F128([GF2_64(rng.next_u64()), GF2_64(rng.next_u64())])
    }
}

impl Over<GF2_64> for F128 {
    #[inline(always)]
    fn emb(v: GF2_64) -> Self {
        F128([v, GF2_64(0)])
    }
    #[inline(always)]
    fn mulv(self, v: GF2_64) -> Self {
        F128([self.0[0] * v, self.0[1] * v])
    }
}

impl Over<F128> for F128 {
    #[inline(always)]
    fn emb(v: F128) -> Self {
        v
    }
    #[inline(always)]
    fn mulv(self, v: F128) -> Self {
        self.mul(v)
    }
}

/// `GF(2^128) = GF(2)[x] / (x^128 + x^7 + x^2 + x + 1)` in the polynomial basis, the field a
/// `GF(2^128)` challenge field would use (Binary Jolt's and Binius64's width): three carryless
/// products and a reduction by shifts.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
struct F128P(u128);

/// `h x^128 mod (x^128 + x^7 + x^2 + x + 1)` for a 128-bit `h`.
#[inline(always)]
fn fold128(h: u128) -> u128 {
    let o = (h >> 127) ^ (h >> 126) ^ (h >> 121);
    h ^ (h << 1) ^ (h << 2) ^ (h << 7) ^ o ^ (o << 1) ^ (o << 2) ^ (o << 7)
}

impl Ring for F128P {
    fn one() -> Self {
        F128P(1)
    }
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        F128P(self.0 ^ o.0)
    }
    #[inline(always)]
    fn mul(self, o: Self) -> Self {
        let (a0, a1, b0, b1) = (self.0 as u64, (self.0 >> 64) as u64, o.0 as u64, (o.0 >> 64) as u64);
        let lo = clmul_u64(a0, b0);
        let hi = clmul_u64(a1, b1);
        let mid = clmul_u64(a0 ^ a1, b0 ^ b1) ^ lo ^ hi;
        let low = lo ^ (mid << 64);
        let high = hi ^ (mid >> 64);
        F128P(low ^ fold128(high))
    }
    fn rand(rng: &mut XofRng) -> Self {
        F128P(u128::from(rng.next_u64()) | (u128::from(rng.next_u64()) << 64))
    }
}

impl Over<F128P> for F128P {
    #[inline(always)]
    fn emb(v: F128P) -> Self {
        v
    }
    #[inline(always)]
    fn mulv(self, v: F128P) -> Self {
        self.mul(v)
    }
}

/// `GF(2^384) = GF(2^192)[u] / (u^2 + u + beta)`: `GF(2^128) ⊗ GF(2^192)`, where the torus
/// half's tables live once a challenge from `GF(2^192)` binds them.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
struct F384([BinExt192; 2]);

#[inline(always)]
fn mul_beta192(x: BinExt192) -> BinExt192 {
    let mut w = [GF2_64(0); 3];
    for (o, c) in w.iter_mut().zip(x.words()) {
        *o = mul_beta64(*c);
    }
    BinExt192::from_words(&w)
}

impl Ring for F384 {
    fn one() -> Self {
        F384([<BinExt192 as dsig_field::Field>::ONE, BinExt192::default()])
    }
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        F384([self.0[0] ^ o.0[0], self.0[1] ^ o.0[1]])
    }
    #[inline(always)]
    fn mul(self, o: Self) -> Self {
        let [a0, a1] = self.0;
        let [b0, b1] = o.0;
        let p0 = a0 * b0;
        let p1 = a1 * b1;
        let p2 = (a0 ^ a1) * (b0 ^ b1);
        F384([p0 ^ mul_beta192(p1), p2 ^ p0])
    }
    fn rand(rng: &mut XofRng) -> Self {
        F384([BinExt192::rand(rng), BinExt192::rand(rng)])
    }
}

impl Over<F128> for F384 {
    #[inline(always)]
    fn emb(v: F128) -> Self {
        F384([BinExt192::from_gf64(v.0[0]), BinExt192::from_gf64(v.0[1])])
    }
    #[inline(always)]
    fn mulv(self, v: F128) -> Self {
        let [e0, e1] = self.0;
        let [v0, v1] = v.0;
        let q0 = e0.mul_gf64(v0);
        let q1 = e1.mul_gf64(v1);
        let q2 = (e0 ^ e1).mul_gf64(v0 ^ v1);
        F384([q0 ^ mul_beta192(q1), q2 ^ q0])
    }
}

// ------------------------------------------------------------------------------------------------
// One half's prover work at (V, E)
// ------------------------------------------------------------------------------------------------

/// Leaves a row: 64 variable-base, 128 linear, 64 base.
const LEAF_VARS: usize = 8;
const HIDDEN: usize = 64;

#[derive(Default, Clone, Copy)]
struct HalfTimes {
    leaves: f64,
    build: f64,
    gkr: f64,
    frobenius: f64,
}

impl HalfTimes {
    fn total(&self) -> f64 {
        self.leaves + self.build + self.gkr + self.frobenius
    }
}

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn eq_table<E: Ring>(p: &[E]) -> Vec<E> {
    let mut t = vec![E::one()];
    for &r in p {
        let mut next = Vec::with_capacity(2 * t.len());
        for &v in &t {
            let hi = v.mul(r);
            next.push(v.add(hi));
            next.push(hi);
        }
        t = next;
    }
    t
}

/// Low bit first: `next[y] = t[2y] + t[2y + 1]` drops the lowest variable of an `eq` table.
fn eq_drop_low<E: Ring>(t: &[E]) -> Vec<E> {
    t.chunks_exact(2).map(|c| c[0].add(c[1])).collect()
}

/// `eq(p, ·)` with its variables reordered high-first, so that dropping the lowest table index
/// drops the point's lowest coordinate: entry `y` weights `y` read low bit = `p[0]`.
fn eq_table_low_first<E: Ring>(p: &[E]) -> Vec<E> {
    let rev: Vec<E> = p.iter().rev().copied().collect();
    eq_table(&rev)
}

/// One degree-3 product sum-check `sum_y eq(p, y) L(y) R(y)`, the lowest variable first: the
/// first round reads `V` tables, the rest fold into `E`. Returns the point.
fn product_sumcheck<V: Ring, E: Over<V>>(l: &[V], r: &[V], p: &[E], rng: &mut XofRng) -> Vec<E> {
    let vars = p.len();
    debug_assert_eq!(l.len(), 1 << vars);
    let mut w = eq_table_low_first(&p[1..]);
    let mut point = Vec::with_capacity(vars);
    // Round 0 over V.
    let (mut q0, mut qi) = (E::default(), E::default());
    for y in 0..l.len() / 2 {
        let (l0, l1, r0, r1) = (l[2 * y], l[2 * y + 1], r[2 * y], r[2 * y + 1]);
        q0 = q0.add(w[y].mulv(l0.mul(r0)));
        qi = qi.add(w[y].mulv(l0.add(l1).mul(r0.add(r1))));
    }
    black_box((q0, qi));
    let c = E::rand(rng);
    point.push(c);
    let mut lf: Vec<E> = (0..l.len() / 2).map(|y| E::emb(l[2 * y]).add(c.mulv(l[2 * y].add(l[2 * y + 1])))).collect();
    let mut rf: Vec<E> = (0..r.len() / 2).map(|y| E::emb(r[2 * y]).add(c.mulv(r[2 * y].add(r[2 * y + 1])))).collect();
    for _ in 1..vars {
        w = eq_drop_low(&w);
        let (mut q0, mut qi) = (E::default(), E::default());
        for y in 0..lf.len() / 2 {
            let (l0, l1, r0, r1) = (lf[2 * y], lf[2 * y + 1], rf[2 * y], rf[2 * y + 1]);
            q0 = q0.add(w[y].mul(l0.mul(r0)));
            qi = qi.add(w[y].mul(l0.add(l1).mul(r0.add(r1))));
        }
        black_box((q0, qi));
        let c = E::rand(rng);
        point.push(c);
        let half = lf.len() / 2;
        for y in 0..half {
            lf[y] = lf[2 * y].add(c.mul(lf[2 * y].add(lf[2 * y + 1])));
            rf[y] = rf[2 * y].add(c.mul(rf[2 * y].add(rf[2 * y + 1])));
        }
        lf.truncate(half);
        rf.truncate(half);
    }
    black_box((lf[0], rf[0]));
    point
}

/// One half on `2^n` rows: leaves, the forest's levels, the batched reduction from the root to
/// the leaves, and the Frobenius-shaped sum-check over the 64 hidden columns.
fn half<V: Ring, E: Over<V>>(n: usize, seed: u8) -> HalfTimes {
    let rows = 1usize << n;
    let leaves_per_row = 1usize << LEAF_VARS;
    let mut rng = XofRng::from_seed([seed; 32]);
    let bases: Vec<V> = (0..leaves_per_row - HIDDEN).map(|_| V::rand(&mut rng)).collect();
    let bits: Vec<u64> = (0..rows * leaves_per_row / 64).map(|_| rng.next_u64()).collect();
    let hidden: Vec<V> = (0..rows).map(|_| V::rand(&mut rng)).collect();
    let bit = |x: usize, c: usize| (bits[x * (leaves_per_row / 64) + c / 64] >> (c % 64)) & 1 == 1;
    let mut t = HalfTimes::default();

    // Leaves, column-major: leaf c of row x at c rows + x.
    let t0 = Instant::now();
    let mut leaves = vec![V::one(); leaves_per_row * rows];
    for (x, &h) in hidden.iter().enumerate() {
        let mut b = h;
        for i in 0..HIDDEN {
            if bit(x, i) {
                leaves[i * rows + x] = b;
            }
            b = b.mul(b);
        }
    }
    for c in HIDDEN..leaves_per_row {
        let base = bases[c - HIDDEN];
        for x in 0..rows {
            if bit(x, c) {
                leaves[c * rows + x] = base;
            }
        }
    }
    t.leaves = ms(t0);

    // Levels: level l has 2^l nodes a row, node j of row x at j rows + x.
    let t0 = Instant::now();
    let mut levels: Vec<Vec<V>> = vec![Vec::new(); LEAF_VARS + 1];
    levels[LEAF_VARS] = leaves;
    for l in (0..LEAF_VARS).rev() {
        let child = &levels[l + 1];
        let mut parent = vec![V::default(); rows << l];
        for j in 0..1usize << l {
            let (c0, c1) = (&child[2 * j * rows..(2 * j + 1) * rows], &child[(2 * j + 1) * rows..(2 * j + 2) * rows]);
            for (o, (a, b)) in parent[j * rows..(j + 1) * rows].iter_mut().zip(c0.iter().zip(c1)) {
                *o = a.mul(*b);
            }
        }
        levels[l] = parent;
    }
    t.build = ms(t0);

    // From the root: the layer below level l is split into its even and odd nodes, L(x, j) and
    // R(x, j) at j rows + x, and the next point is (r_x, t, r_j).
    let t0 = Instant::now();
    let mut p: Vec<E> = (0..n).map(|_| E::rand(&mut rng)).collect();
    for l in 0..LEAF_VARS {
        let child = &levels[l + 1];
        let mut lt = vec![V::default(); rows << l];
        let mut rt = vec![V::default(); rows << l];
        for j in 0..1usize << l {
            lt[j * rows..(j + 1) * rows].copy_from_slice(&child[2 * j * rows..(2 * j + 1) * rows]);
            rt[j * rows..(j + 1) * rows].copy_from_slice(&child[(2 * j + 1) * rows..(2 * j + 2) * rows]);
        }
        let r = product_sumcheck::<V, E>(&lt, &rt, &p, &mut rng);
        let mut next = r[..n].to_vec();
        next.push(E::rand(&mut rng));
        next.extend_from_slice(&r[n..]);
        p = next;
    }
    t.gkr = ms(t0);

    // Frobenius-shaped step: per hidden column a squared row point's eq table, the columns'
    // weights and selected weights summed per row, then a degree-3 sum-check over the rows of
    // W(x) (1 + B(x) (A(x) + 1)) with A the hidden base.
    let t0 = Instant::now();
    let mut wsum = vec![E::default(); rows];
    let mut bsum = vec![E::default(); rows];
    let row_point: Vec<E> = p[..n].to_vec();
    let mut sq = row_point.clone();
    for c in 0..HIDDEN {
        let eq = eq_table_low_first(&sq);
        for x in 0..rows {
            wsum[x] = wsum[x].add(eq[x]);
            if bit(x, c) {
                bsum[x] = bsum[x].add(eq[x]);
            }
        }
        for s in sq.iter_mut() {
            *s = s.mul(*s);
        }
    }
    // sum_x wsum(x) + bsum(x) (A(x) + 1): degree 2 in each variable, the first round over V's A.
    let a: Vec<V> = hidden.iter().map(|h| h.add(V::one())).collect();
    let pt = product_sumcheck_ev::<V, E>(&bsum, &a, &mut rng, n);
    black_box((pt, wsum.iter().fold(E::default(), |acc, v| acc.add(*v))));
    t.frobenius = ms(t0);
    black_box(&levels);
    t
}

/// `sum_y B(y) A(y)` with `B` over `E` and `A` over `V` (the Frobenius step's quadratic part).
fn product_sumcheck_ev<V: Ring, E: Over<V>>(b: &[E], a: &[V], rng: &mut XofRng, vars: usize) -> Vec<E> {
    let mut point = Vec::with_capacity(vars);
    let (mut q0, mut qi) = (E::default(), E::default());
    for y in 0..a.len() / 2 {
        q0 = q0.add(b[2 * y].mulv(a[2 * y]));
        qi = qi.add(b[2 * y].add(b[2 * y + 1]).mulv(a[2 * y].add(a[2 * y + 1])));
    }
    black_box((q0, qi));
    let c = E::rand(rng);
    point.push(c);
    let mut bf: Vec<E> = (0..b.len() / 2).map(|y| b[2 * y].add(c.mul(b[2 * y].add(b[2 * y + 1])))).collect();
    let mut af: Vec<E> = (0..a.len() / 2).map(|y| E::emb(a[2 * y]).add(c.mulv(a[2 * y].add(a[2 * y + 1])))).collect();
    for _ in 1..vars {
        let (mut q0, mut qi) = (E::default(), E::default());
        for y in 0..af.len() / 2 {
            q0 = q0.add(bf[2 * y].mul(af[2 * y]));
            qi = qi.add(bf[2 * y].add(bf[2 * y + 1]).mul(af[2 * y].add(af[2 * y + 1])));
        }
        black_box((q0, qi));
        let c = E::rand(rng);
        point.push(c);
        let half = af.len() / 2;
        for y in 0..half {
            af[y] = af[2 * y].add(c.mul(af[2 * y].add(af[2 * y + 1])));
            bf[y] = bf[2 * y].add(c.mul(bf[2 * y].add(bf[2 * y + 1])));
        }
        af.truncate(half);
        bf.truncate(half);
    }
    point
}

/// Nanoseconds a product, `count` products over 1024 independent chains.
fn mul_ns<V: Ring, E: Over<V>>(count: usize) -> (f64, f64) {
    let mut rng = XofRng::from_seed([9; 32]);
    let xs: Vec<E> = (0..1024).map(|_| E::rand(&mut rng)).collect();
    let vs: Vec<V> = (0..1024).map(|_| V::rand(&mut rng)).collect();
    let mut acc = xs.clone();
    let t0 = Instant::now();
    for _ in 0..count / 1024 {
        for (a, x) in acc.iter_mut().zip(&xs) {
            *a = a.mul(*x);
        }
    }
    let ee = t0.elapsed().as_secs_f64() * 1e9 / count as f64;
    black_box(&acc);
    let t0 = Instant::now();
    for _ in 0..count / 1024 {
        for (a, v) in acc.iter_mut().zip(&vs) {
            *a = a.mulv(*v);
        }
    }
    let ev = t0.elapsed().as_secs_f64() * 1e9 / count as f64;
    black_box(&acc);
    (ee, ev)
}

/// [`IntMulCo`]'s prover on `2^n` listed WORD rows, transparent, median of `runs`.
fn intmul_prove_ms<E: MulField>(n: usize, runs: usize) -> f64 {
    let shape = MulShape::WORD;
    let rows = 1usize << n;
    let rw = shape.row_words();
    let word_vars = (rows * rw).next_power_of_two().trailing_zeros() as usize;
    let layout = Layout::new(&[("w", 6 + word_vars), ("mask", shape.mask_segment_vars_in::<E>())]).unwrap();
    let co = IntMulCo::<E>::new(&layout, "w", "mask", shape, (0..(rows * rw) as u32).collect()).unwrap();
    let mut rng = XofRng::from_seed([0x5e; 32]);
    let mut words = vec![0u64; layout.words()];
    let base = layout.word_range(co.seg).start;
    for x in 0..rows {
        let (a, b) = (rng.next_u64(), rng.next_u64());
        let c = u128::from(a) * u128::from(b);
        words[base + x * rw..base + (x + 1) * rw].copy_from_slice(&[a, b, c as u64, (c >> 64) as u64]);
    }
    co.fill_mask(&layout, &mut words, &mut rng);
    let bits = Bits { layout: &layout, words: &words };
    let mut times = Vec::new();
    for i in 0..=runs {
        let mut t = BinTranscript::new(b"crt-proto");
        let t0 = Instant::now();
        let out = CoProver::<E>::prove(&co, &bits, &mut XofRng::from_seed([7; 32]), &mut t).unwrap();
        let dt = ms(t0);
        black_box(out);
        if i > 0 {
            times.push(dt);
        }
    }
    times.sort_by(f64::total_cmp);
    times[times.len() / 2]
}

#[test]
fn crt_fields_are_fields() {
    let mut rng = XofRng::from_seed([1; 32]);
    fn check<E: Ring>(rng: &mut XofRng) {
        for _ in 0..64 {
            let (a, b, c) = (E::rand(rng), E::rand(rng), E::rand(rng));
            assert_eq!(a.mul(b), b.mul(a));
            assert_eq!(a.mul(b).mul(c), a.mul(b.mul(c)));
            assert_eq!(a.mul(b.add(c)), a.mul(b).add(a.mul(c)));
            assert_eq!(a.mul(E::one()), a);
        }
    }
    check::<F128>(&mut rng);
    check::<F128P>(&mut rng);
    assert_eq!(GF2_64(1u64 << BETA_SHIFT).trace(), 1);
    assert!((1..BETA_SHIFT).all(|k| GF2_64(1u64 << k).trace() == 0));
    let z = F128P::rand(&mut rng);
    let mut zz = z;
    for i in 1..=128 {
        zz = zz.mul(zz);
        if i == 64 {
            assert_ne!(zz, z);
        }
    }
    assert_eq!(zz, z, "x^128 + x^7 + x^2 + x + 1 is irreducible");
    check::<F384>(&mut rng);
    // The subfield products agree with the embedding.
    for _ in 0..64 {
        let (e, v) = (F128::rand(&mut rng), GF2_64::rand(&mut rng));
        assert_eq!(e.mulv(v), e.mul(F128::emb(v)));
        let (e, v) = (F384::rand(&mut rng), F128::rand(&mut rng));
        assert_eq!(e.mulv(v), e.mul(F384::emb(v)));
        let (x, y) = (F128::rand(&mut rng), F128::rand(&mut rng));
        assert_eq!(F384::emb(x.mul(y)), F384::emb(x).mul(F384::emb(y)));
    }
    // GF(2^128)^* has order 2^128 - 1: x^(2^128) = x, x^(2^64) != x for a random x.
    let x = F128::rand(&mut rng);
    let mut y = x;
    for i in 1..=128 {
        y = y.mul(y);
        if i == 64 {
            assert_ne!(y, x, "u^2 + u + beta is irreducible");
        }
    }
    assert_eq!(y, x);
    // The torus: h = x^(2^64 - 1) = prod_(i < 64) x^(2^i) has h^(2^64 + 1) = x^(2^128 - 1) = 1.
    let mut h = F128::one();
    let mut sq = x;
    for _ in 0..64 {
        h = h.mul(sq);
        sq = sq.mul(sq);
    }
    let mut h64 = h;
    for _ in 0..64 {
        h64 = h64.mul(h64);
    }
    assert_eq!(h64.mul(h), F128::one(), "h^(2^64 + 1) = 1 on the torus");
    assert_ne!(h, F128::one());
}

#[test]
#[ignore = "measurement: run on the bench core with DSIG_THREADS=1"]
fn crt_prototype_prices() {
    let n: usize = std::env::var("CRT_PROTO_N").ok().and_then(|s| s.parse().ok()).unwrap_or(16);
    let rows = (1usize << n) as f64;
    let per = |ms: f64| ms * 1e3 / rows;
    let mut lines = Vec::new();
    let mut run = |label: &str, f: &dyn Fn() -> HalfTimes| {
        let _ = f();
        let mut best: Option<HalfTimes> = None;
        for _ in 0..3 {
            let t = f();
            if best.is_none_or(|b| t.total() < b.total()) {
                best = Some(t);
            }
        }
        let t = best.unwrap();
        let line = format!(
            "crt prototype 2^{n} rows {label}: us/row leaves {:.3} build {:.3} gkr {:.3} frobenius {:.3} total {:.3}",
            per(t.leaves),
            per(t.build),
            per(t.gkr),
            per(t.frobenius),
            per(t.total())
        );
        println!("{line}");
        lines.push((label.to_string(), per(t.total())));
    };
    run("V=GF(2^320) E=GF(2^320) (IntMulCo's group at 320)", &|| half::<BinExt, BinExt>(n, 3));
    run("V=GF(2^192) E=GF(2^192) (IntMulCo's group at 192)", &|| half::<BinExt192, BinExt192>(n, 3));
    run("V=GF(2^64) E=GF(2^192) (mod 2^64-1 half, in the tower)", &|| half::<GF2_64, BinExt192>(n, 3));
    run("V=GF(2^128) E=GF(2^384) (torus half, in the tower)", &|| half::<F128, F384>(n, 3));
    run("V=GF(2^64) E=GF(2^128) (mod 2^64-1 half, 128-bit challenges)", &|| half::<GF2_64, F128>(n, 3));
    run("V=GF(2^128) E=GF(2^128) (torus half, or Binius64's whole GF(2^128)^* check)", &|| half::<F128P, F128P>(n, 3));
    run("V=GF(2^128) E=GF(2^128) in the tower basis", &|| half::<F128, F128>(n, 3));
    for (label, (ee, ev)) in [
        ("GF(2^320) x GF(2^320) | x GF(2^64)", mul_ns::<GF2_64, BinExt>(1 << 24)),
        ("GF(2^192) x GF(2^192) | x GF(2^64)", mul_ns::<GF2_64, BinExt192>(1 << 24)),
        ("GF(2^128) tower x GF(2^128) | x GF(2^64)", mul_ns::<GF2_64, F128>(1 << 24)),
        ("GF(2^128) polynomial basis x GF(2^128) | same", mul_ns::<F128P, F128P>(1 << 24)),
        ("GF(2^384) x GF(2^384) | x GF(2^128)", mul_ns::<F128, F384>(1 << 24)),
        ("GF(2^64) x GF(2^64)", mul_ns::<GF2_64, GF2_64>(1 << 24)),
    ] {
        println!("crt prototype products (1024 independent chains, ns a product): {label}: {ee:.2} ns | {ev:.2} ns");
    }
    let co320 = intmul_prove_ms::<BinExt>(n, 3);
    let co192 = intmul_prove_ms::<BinExt192>(n, 3);
    println!(
        "crt prototype 2^{n} rows: IntMulCo prover (WORD rows, transparent) GF(2^320) {:.3} us/row, GF(2^192) {:.3} us/row | threads {}",
        per(co320),
        per(co192),
        par::threads()
    );
    let get = |s: &str| lines.iter().find(|(l, _)| l.starts_with(s)).unwrap().1;
    let p192 = get("V=GF(2^192) E=GF(2^192)");
    let scale = per(co192) / p192;
    println!(
        "crt prototype projection at IntMulCo's kernel quality (x {scale:.3} = IntMulCo 192 / prototype 192): in the tower {:.2} us/row (mod 2^64-1 half {:.2} + torus half {:.2}); with a GF(2^128) challenge field {:.2} us/row ({:.2} + {:.2}); Binius64's single GF(2^128)^* check {:.2} us/row",
        scale * (get("V=GF(2^64) E=GF(2^192)") + get("V=GF(2^128) E=GF(2^384)")),
        scale * get("V=GF(2^64) E=GF(2^192)"),
        scale * get("V=GF(2^128) E=GF(2^384)"),
        scale * (get("V=GF(2^64) E=GF(2^128)") + get("V=GF(2^128) E=GF(2^128)")),
        scale * get("V=GF(2^64) E=GF(2^128)"),
        scale * get("V=GF(2^128) E=GF(2^128)"),
        scale * get("V=GF(2^128) E=GF(2^128)"),
    );
}
