//! The soundness accounting and the size estimates of the two BaseFold openings.
//!
//! **The transparent opening [`crate::pcs`]** folds with the affine combiner
//! `f + (alpha + beta x) g` of `[CWYZ26]` (Chiesa, Weissenberg, Yogev, Zheng, "Affine Combiners for
//! Reed-Solomon Proximity Gaps", arXiv 2611.15128) and is analysed inside the Johnson radius, in
//! exact integer arithmetic ([`Proximity`], [`rbr`], [`meets`]). A shape has `w` word variables,
//! rate `2^-R`, `F` final variables and so `k = w - F` folds; fold `j - 1` lands on level `j`, the
//! Reed-Solomon code of degree `d_j = 2^(w-j)` on `n_j = 2^(w-j+R)` points. For a query agreement
//! `theta = c / 2^AGREEMENT_BITS`:
//!
//! * level `j = 1..k` is held to `A_j = ceil(theta n_j) - L_j` agreements, `L_j = 2^(k-j+1) - 2` the
//!   coordinates the one-coordinate agreement loss of the later folds costs once pulled back through
//!   the fiber maps; `[CWYZ26]` Theorem 4.10 at `(n_j, d_j, A_j)` with `eta = A_j/n_j - sqrt(rho)`,
//!   `B_j = ceil((sqrt rho + eta/2) n_j) - 1`, and one interpolation pair `(m, D)` for every level,
//!   bounds the fold's MCA error by `(4.13)`;
//! * level `0`: the extracted witness has degree at most `2^w` and at least
//!   `A_L = ceil(theta n_0) - (2^(k+1) - 2)` agreements, so the list of such polynomials has at most
//!   `l = floor(n_0 (A_L - 2^w) / (A_L^2 - n_0 2^w))` members (`[CWYZ26]` Lemma 3.2);
//! * round by round, `max(l (K - 1)/q, (b - 1) l / q, 2 l / q, theta^t 2^-g + sum_j eps_j)` for `K`
//!   claims, `t` queries and `g` grinding bits credited, `q = 2^b` the challenge field (`b = 320` or
//!   `192`, [`FoldShape::log_field`]).
//!
//! The envelopes turn that into the targets: classical ROM `t eps + 4 t^2 / 2^384` at `t = 2^64`,
//! and `[CDHZ25]` QROM `slack (320 (t + k + 1)(t + k) eps + 6380 t^3 / 2^384)` with
//! `slack = 1016071/10^6 >= 2^0.023`, `k` the challenge rounds. `Dsig.ConcreteSecurity.BinPcsPlan`
//! states the same arithmetic over exact fractions and proves every table row.
//!
//! **The hiding openings** ([`crate::pcs::uniform::UniformPlan`] for the slab, and [`crate::zk_pcs`]
//! for lifted `BinExt` tables) are accounted in exact arithmetic alongside [`HidingTarget`] and
//! [`BinZkProfile`]. The `f64` forms ([`rbr_bits`], [`qrom_bits`], [`classical_bits`]) report bits.

use core::cmp::Ordering;

use crate::ext::BIN_FIELD_BITS;

// ---------------------------------------------------------------------------------------------
// Envelopes (`f64`), shared
// ---------------------------------------------------------------------------------------------

/// `log2(320)` rounded up.
const QROM_RBR_CONST: f64 = 8.322;
/// `log2(6380)` rounded up.
const QROM_MERKLE_CONST: f64 = 12.640;
/// The `2^0.023` slack of the `[CDHZ25]` envelope, in bits.
const QROM_SLACK: f64 = 0.023;
/// `log2` of the classical adversary's query budget.
pub const CLASSICAL_LOG_QUERY_BUDGET: f64 = 64.0;

/// `-log2(2^-a + 2^-b)`.
pub fn sum_bits(a: f64, b: f64) -> f64 {
    let (lo, hi) = if a < b { (a, b) } else { (b, a) };
    if hi == f64::INFINITY {
        return lo;
    }
    lo - (1.0 + (lo - hi).exp2()).log2()
}

/// `[CDHZ25]` QROM bits at `2^log_t` queries for round-by-round bits `rbr`, `k` challenge
/// rounds and `digest_bits`-bit Merkle digests.
pub fn qrom_bits(rbr: f64, k: usize, log_t: f64, digest_bits: f64) -> f64 {
    let pair = 2.0 * log_t + (2.0 * k as f64 + 1.0) * (-log_t).exp2() * std::f64::consts::LOG2_E;
    let rbr_term = rbr - QROM_RBR_CONST - pair;
    let merkle_term = digest_bits - QROM_MERKLE_CONST - 3.0 * log_t;
    sum_bits(rbr_term, merkle_term) - QROM_SLACK
}

/// Classical ROM bits at `2^64` queries (`t eps + 4 t^2 / 2^digest_bits`).
pub fn classical_bits(rbr: f64, digest_bits: f64) -> f64 {
    sum_bits(rbr - CLASSICAL_LOG_QUERY_BUDGET, digest_bits - 2.0 - 2.0 * CLASSICAL_LOG_QUERY_BUDGET)
}

// ---------------------------------------------------------------------------------------------
// Unique decoding (`f64`): the hiding openings
// ---------------------------------------------------------------------------------------------

/// The hiding openings' proximity radius: the unique-decoding radius `(1 - rho)/2`, where
/// `[BCIKS20]` Theorem 1.4 bounds mutual correlated agreement on scalar lines by `n / |E|` over
/// every field, characteristic 2 and additive domains included.
pub fn proximity_radius(log_inv_rate: usize) -> f64 {
    (1.0 - 0.5f64.powi(log_inv_rate as i32)) * 0.5
}

/// Bits one query buys at [`proximity_radius`]: `-log2((1 + rho)/2)`.
pub fn per_query_bits(log_inv_rate: usize) -> f64 {
    -(1.0 - proximity_radius(log_inv_rate)).log2()
}

/// Bits of the correlated-agreement term `2^d0 / |E|` on an initial domain of `2^d0` points.
pub fn mca_bits(d0: usize) -> f64 {
    BIN_FIELD_BITS - d0 as f64
}

/// Round-by-round bits of `queries` queries with `pow_credit` grinding bits on a `2^d0` domain,
/// at the unique-decoding radius.
pub fn rbr_bits(queries: usize, log_inv_rate: usize, pow_credit: f64, d0: usize) -> f64 {
    sum_bits(queries as f64 * per_query_bits(log_inv_rate) + pow_credit, mca_bits(d0))
}

/// The least query count `q` with `meets(q)`, if the most useful count
/// `ceil((mca_bits + 64) / per_query_bits)` (past which the correlated-agreement term dominates)
/// meets it; `meets` is monotone in `q`.
pub fn least_queries(log_inv_rate: usize, d0: usize, meets: impl Fn(usize) -> bool) -> Option<usize> {
    let q_max = ((mca_bits(d0) + 64.0) / per_query_bits(log_inv_rate)).ceil() as usize;
    if !meets(q_max) {
        return None;
    }
    (1..=q_max).find(|&q| meets(q))
}

/// The unique-decoding query count of a scalar-fold BaseFold with no grinding on `word_vars` word
/// variables at rate `2^-log_inv_rate` for the QROM target (`[CDHZ25]` at `2^64` queries,
/// `challenge_rounds` rounds, 384-bit digests): what [`crate::zk_pcs`] opens with.
pub fn unique_decoding_qrom_queries(word_vars: usize, log_inv_rate: usize, challenge_rounds: usize) -> Option<usize> {
    let d0 = word_vars + log_inv_rate;
    least_queries(log_inv_rate, d0, |q| qrom_bits(rbr_bits(q, log_inv_rate, 0.0, d0), challenge_rounds, CLASSICAL_LOG_QUERY_BUDGET, 384.0) >= 128.0)
}

// ---------------------------------------------------------------------------------------------
// Exact arithmetic
// ---------------------------------------------------------------------------------------------

/// A natural number, little-endian 64-bit limbs without leading zeros.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Big(Vec<u64>);

impl Big {
    pub fn zero() -> Self {
        Big(Vec::new())
    }

    pub fn from_u128(x: u128) -> Self {
        Big(vec![x as u64, (x >> 64) as u64]).norm()
    }

    /// `2^k`.
    pub fn pow2(k: u64) -> Self {
        let mut v = vec![0u64; (k / 64) as usize + 1];
        v[(k / 64) as usize] = 1 << (k % 64);
        Big(v)
    }

    fn norm(mut self) -> Self {
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
        self
    }

    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    /// The number of bits, `0` for zero.
    pub fn bits(&self) -> u64 {
        match self.0.last() {
            None => 0,
            Some(&top) => 64 * (self.0.len() as u64 - 1) + (64 - top.leading_zeros() as u64),
        }
    }

    pub fn add(&self, o: &Big) -> Big {
        let n = self.0.len().max(o.0.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u128;
        for i in 0..n {
            let s = *self.0.get(i).unwrap_or(&0) as u128 + *o.0.get(i).unwrap_or(&0) as u128 + carry;
            out.push(s as u64);
            carry = s >> 64;
        }
        out.push(carry as u64);
        Big(out).norm()
    }

    /// `self - o`, for `self >= o`.
    pub fn sub(&self, o: &Big) -> Big {
        assert!(*self >= *o, "Big::sub underflow");
        let mut out = Vec::with_capacity(self.0.len());
        let mut borrow = 0i128;
        for i in 0..self.0.len() {
            let mut s = self.0[i] as i128 - *o.0.get(i).unwrap_or(&0) as i128 - borrow;
            borrow = 0;
            if s < 0 {
                s += 1i128 << 64;
                borrow = 1;
            }
            out.push(s as u64);
        }
        Big(out).norm()
    }

    pub fn mul(&self, o: &Big) -> Big {
        if self.is_zero() || o.is_zero() {
            return Big::zero();
        }
        let mut out = vec![0u64; self.0.len() + o.0.len()];
        for (i, &a) in self.0.iter().enumerate() {
            let mut carry = 0u128;
            for (j, &b) in o.0.iter().enumerate() {
                let t = a as u128 * b as u128 + out[i + j] as u128 + carry;
                out[i + j] = t as u64;
                carry = t >> 64;
            }
            out[i + o.0.len()] = carry as u64;
        }
        Big(out).norm()
    }

    pub fn mul_u128(&self, x: u128) -> Big {
        self.mul(&Big::from_u128(x))
    }

    pub fn shl(&self, k: u64) -> Big {
        if self.is_zero() {
            return Big::zero();
        }
        let (limbs, bits) = ((k / 64) as usize, (k % 64) as u32);
        let mut out = vec![0u64; limbs];
        let mut carry = 0u64;
        for &x in &self.0 {
            out.push(if bits == 0 { x } else { (x << bits) | carry });
            carry = if bits == 0 { 0 } else { x >> (64 - bits) };
        }
        out.push(carry);
        Big(out).norm()
    }

    fn shr1(&self) -> Big {
        let mut out = self.0.clone();
        for i in 0..out.len() {
            out[i] = (out[i] >> 1) | if i + 1 < out.len() { out[i + 1] << 63 } else { 0 };
        }
        Big(out).norm()
    }

    pub fn pow(&self, mut e: u64) -> Big {
        let (mut base, mut acc) = (self.clone(), Big::from_u128(1));
        while e > 0 {
            if e & 1 == 1 {
                acc = acc.mul(&base);
            }
            e >>= 1;
            if e > 0 {
                base = base.mul(&base);
            }
        }
        acc
    }

    /// `floor(self / d)` and the remainder, `d > 0` (binary long division).
    pub fn divrem(&self, d: &Big) -> (Big, Big) {
        assert!(!d.is_zero(), "Big::divrem by zero");
        if self < d {
            return (Big::zero(), self.clone());
        }
        let shift = self.bits() - d.bits();
        let mut rem = self.clone();
        let mut q = Big::zero();
        let mut dd = d.shl(shift);
        for i in (0..=shift).rev() {
            if rem >= dd {
                rem = rem.sub(&dd);
                q = q.add(&Big::pow2(i));
            }
            dd = dd.shr1();
        }
        (q, rem)
    }

    pub fn div_floor(&self, d: &Big) -> Big {
        self.divrem(d).0
    }

    pub fn div_ceil(&self, d: &Big) -> Big {
        let (q, r) = self.divrem(d);
        if r.is_zero() { q } else { q.add(&Big::from_u128(1)) }
    }

    /// `log2(self)` to `f64` precision, `-inf` for zero.
    pub fn log2(&self) -> f64 {
        let b = self.bits();
        if b == 0 {
            return f64::NEG_INFINITY;
        }
        // The top 64 bits as a float, then the shift.
        let shift = b.saturating_sub(64);
        // The window crosses at most one limb boundary. Avoid long division by 2^shift.
        let i = (shift / 64) as usize;
        let offset = shift % 64;
        let mut top = self.0[i] >> offset;
        if offset != 0 {
            top |= self.0[i + 1] << (64 - offset);
        }
        (top as f64).log2() + shift as f64
    }

    /// The value, if it fits in a `u128`.
    pub fn to_u128(&self) -> Option<u128> {
        match self.0.len() {
            0 => Some(0),
            1 => Some(self.0[0] as u128),
            2 => Some(self.0[0] as u128 | (self.0[1] as u128) << 64),
            _ => None,
        }
    }
}

impl PartialOrd for Big {
    fn partial_cmp(&self, o: &Big) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

impl Ord for Big {
    fn cmp(&self, o: &Big) -> Ordering {
        self.0.len().cmp(&o.0.len()).then_with(|| self.0.iter().rev().cmp(o.0.iter().rev()))
    }
}

/// A non-negative fraction `num / den`, `den > 0`.
#[derive(Clone, Debug)]
pub struct Rat {
    pub num: Big,
    pub den: Big,
}

impl Rat {
    pub fn new(num: Big, den: Big) -> Self {
        assert!(!den.is_zero(), "Rat with zero denominator");
        Rat { num, den }
    }

    pub fn int(x: u128) -> Self {
        Rat::new(Big::from_u128(x), Big::from_u128(1))
    }

    /// `2^-k`.
    pub fn two_neg(k: u64) -> Self {
        Rat::new(Big::from_u128(1), Big::pow2(k))
    }

    pub fn add(&self, o: &Rat) -> Rat {
        Rat::new(self.num.mul(&o.den).add(&o.num.mul(&self.den)), self.den.mul(&o.den))
    }

    pub fn mul(&self, o: &Rat) -> Rat {
        Rat::new(self.num.mul(&o.num), self.den.mul(&o.den))
    }

    pub fn le(&self, o: &Rat) -> bool {
        self.num.mul(&o.den) <= o.num.mul(&self.den)
    }

    pub fn max(self, o: Rat) -> Rat {
        if self.le(&o) { o } else { self }
    }

    /// `-log2(self)` in `f64`: the bits of security the fraction stands for.
    pub fn bits(&self) -> f64 {
        self.den.log2() - self.num.log2()
    }
}

// ---------------------------------------------------------------------------------------------
// The transparent opening: Johnson radius, affine fold `[CWYZ26]`
// ---------------------------------------------------------------------------------------------

/// `log2 |E|`, `E = GF(2^320)` the challenge field.
pub const LOG_FIELD: u64 = 320;
/// The query agreement is `theta = agreement / 2^AGREEMENT_BITS`.
pub const AGREEMENT_BITS: u32 = 20;
/// The largest interpolation multiplicity `m` the search tries.
const MAX_MULTIPLICITY: u128 = 1 << 20;

/// `ceil(sqrt(x))`.
pub fn ceil_sqrt(x: u128) -> u128 {
    if x == 0 {
        return 0;
    }
    let mut s = (x as f64).sqrt() as u128;
    while s.checked_mul(s).is_none_or(|v| v > x) {
        s -= 1;
    }
    while (s + 1).checked_mul(s + 1).is_some_and(|v| v <= x) {
        s += 1;
    }
    if s * s == x { s } else { s + 1 }
}

/// `(sum_{j<=J} 1, sum j, sum j^2)`.
fn power_sums(j: u128) -> (Big, Big, Big) {
    let j1 = Big::from_u128(j + 1);
    let jj = Big::from_u128(j).mul(&j1);
    let s1 = jj.div_floor(&Big::from_u128(2));
    let s2 = jj.mul_u128(2 * j + 1).div_floor(&Big::from_u128(6));
    (j1, s1, s2)
}

/// `M = min(D, floor((m A - D - 1) / d))`, when it is at least `1` (`[CWYZ26]` (4.1)).
pub fn interpolation_m(d: u128, a: u128, m: u128, big_d: u128) -> Option<u128> {
    let c = m.checked_mul(a)?.checked_sub(big_d)?.checked_sub(1)?;
    let big_m = big_d.min(c / d);
    (big_m >= 1).then_some(big_m)
}

/// The interpolation inequality `[CWYZ26]` (4.5), exactly:
/// `sum_{j=0}^{M} (mA - D - dj)(D - j + 1) > n sum_{s=0}^{min(m-1, M)} (m - s)(D - s + 1)`,
/// in the closed form `c e S0 + d S2 + n (m + e) T1 > (c + d e) S1 + n (m e T0 + T2)` with
/// `c = mA - D`, `e = D + 1`, `S` the power sums to `M` and `T` those to `min(m - 1, M)`. Every
/// summand on the left is positive (`j <= M <= floor((mA - D - 1)/d)`). `M` when it holds.
pub fn interpolation_holds(n: u128, d: u128, a: u128, m: u128, big_d: u128) -> Option<u128> {
    let big_m = interpolation_m(d, a, m, big_d)?;
    let c = Big::from_u128(m * a - big_d);
    let e = Big::from_u128(big_d + 1);
    let (dd, nn, mm) = (Big::from_u128(d), Big::from_u128(n), Big::from_u128(m));
    let (s0, s1, s2) = power_sums(big_m);
    let (t0, t1, t2) = power_sums((m - 1).min(big_m));
    let lhs = c.mul(&e).mul(&s0).add(&dd.mul(&s2)).add(&nn.mul(&mm.add(&e)).mul(&t1));
    let rhs = c.add(&dd.mul(&e)).mul(&s1).add(&nn.mul(&mm.mul(&e).mul(&t0).add(&t2)));
    (lhs > rhs).then_some(big_m)
}

/// The ratio of the two sides of (4.5) in `f64`, to steer the search (never to decide it).
fn interpolation_ratio(n: f64, d: f64, a: f64, m: f64, big_d: f64) -> f64 {
    let big_m = big_d.min(((m * a - big_d - 1.0) / d).floor());
    if big_m < 1.0 {
        return 0.0;
    }
    let (c, e) = (m * a - big_d, big_d + 1.0);
    let sums = |j: f64| (j + 1.0, j * (j + 1.0) / 2.0, j * (j + 1.0) * (2.0 * j + 1.0) / 6.0);
    let (s0, s1, s2) = sums(big_m);
    let (t0, t1, t2) = sums((m - 1.0).min(big_m));
    (c * e * s0 + d * s2 - (c + d * e) * s1) / (n * (m * e * t0 + t2 - (m + e) * t1))
}

/// For multiplicity `m`, the smallest `D` satisfying (4.5): a ternary search on the float ratio
/// finds its peak, then a bisection on the exact test the smallest feasible `D` below it.
fn smallest_big_d(n: u128, d: u128, a: u128, m: u128) -> Option<u128> {
    let lo = ((m * a).checked_sub(1)? / d).max(1);
    let hi = m * a / 2;
    if lo >= hi {
        return None;
    }
    let ratio = |big_d: u128| interpolation_ratio(n as f64, d as f64, a as f64, m as f64, big_d as f64);
    let (mut x, mut y) = (lo, hi);
    while y - x > 3 {
        let (x1, y1) = (x + (y - x) / 3, y - (y - x) / 3);
        if ratio(x1) < ratio(y1) { x = x1 + 1 } else { y = y1 }
    }
    let peak = (x..=y).find(|&big_d| interpolation_holds(n, d, a, m, big_d).is_some())?;
    let (mut x, mut y) = (lo, peak);
    while x < y {
        let mid = x + (y - x) / 2;
        if interpolation_holds(n, d, a, m, mid).is_some() { y = mid } else { x = mid + 1 }
    }
    Some(x)
}

/// The interpolation pair `(m, D)` with the smallest feasible `m` and its smallest `D` at
/// `(n, d, A)`.
pub fn interpolation(n: u128, d: u128, a: u128) -> Option<(u128, u128)> {
    let gap = a.checked_mul(a)?.checked_sub(n.checked_mul(d)?).filter(|&g| g > 0)?;
    let mut lo = (n * d / gap).max(1);
    let mut hi = lo;
    while smallest_big_d(n, d, a, hi).is_none() {
        lo = hi + 1;
        hi *= 2;
        if hi > MAX_MULTIPLICITY {
            return None;
        }
    }
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if smallest_big_d(n, d, a, mid).is_some() { hi = mid } else { lo = mid + 1 }
    }
    Some((hi, smallest_big_d(n, d, a, hi)?))
}

/// `[CWYZ26]` Lemma 3.2: at most `floor(n (a - b) / (a^2 - n b))` subsets of `[n]` of size at
/// least `a` with pairwise intersections at most `b`, when `a > b` and `a^2 > n b`.
pub fn johnson_list(n: u128, agree: u128, inter: u128) -> Option<Big> {
    if agree <= inter {
        return None;
    }
    let (nn, aa) = (Big::from_u128(n), Big::from_u128(agree));
    let a2 = aa.mul(&aa);
    let nb = nn.mul_u128(inter);
    if a2 <= nb {
        return None;
    }
    Some(nn.mul_u128(agree - inter).div_floor(&a2.sub(&nb)))
}

/// One level's `[CWYZ26]` Theorem 4.10 at `RS[n, d]`, threshold `a`, interpolation pair `(m, D)`:
/// `None` unless every hypothesis holds (`a <= n`, `d + 1 < B < a`, `B^2 > n (d + 1)`, `M >= 1`
/// and (4.5)); otherwise the integer `N` with `eps <= N / q^2`:
/// `N = l_B max(q, C(n, 2)) + D^2 + ceil(4 d^2 M^2 D^3 n^2 / (a - B)^2)`,
/// `l_B = floor(n (B - d - 1) / (B^2 - n (d + 1)))`, `B = ceil((a + ceil(sqrt(d n))) / 2) - 1`, at
/// `q = 2^log_field` (Lean `BinPcsAffine.levelBoundAt`). The maximum is `q` from 128 bits on, as
/// `n <= 2^64`; a narrower field with fewer elements than the domain has pairs pays `l_B C(n, 2)`.
pub fn level_bound(n: u128, d: u128, a: u128, m: u128, big_d: u128, log_field: u64) -> Option<Big> {
    if a > n || n > 1 << 64 {
        return None;
    }
    let root = ceil_sqrt(d.checked_mul(n)?);
    let b = (a + root).div_ceil(2).checked_sub(1)?;
    if !(d + 1 < b && b < a) {
        return None;
    }
    let l_b = johnson_list(n, b, d + 1)?;
    let big_m = interpolation_holds(n, d, a, m, big_d)?;
    let (dd, mm, bd, nn) = (Big::from_u128(d), Big::from_u128(big_m), Big::from_u128(big_d), Big::from_u128(n));
    let gap = Big::from_u128(a - b);
    let interp = Big::from_u128(4).mul(&dd).mul(&dd).mul(&mm).mul(&mm).mul(&bd.pow(3)).mul(&nn).mul(&nn);
    // `2 < a <= n <= 2^64` here, so the product fits.
    let pairs = Big::from_u128(n * (n - 1) / 2);
    let q_or_pairs = Big::pow2(log_field).max(pairs);
    Some(l_b.mul(&q_or_pairs).add(&bd.mul(&bd)).add(&interp.div_ceil(&gap.mul(&gap))))
}

/// The shape the proximity analysis depends on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FoldShape {
    pub word_vars: usize,
    pub log_inv_rate: usize,
    pub final_vars: usize,
    /// `log2 |E|` of the challenge field the opening runs in (`BinTarget::field_bits`).
    pub log_field: u64,
}

impl FoldShape {
    pub fn folds(&self) -> usize {
        self.word_vars - self.final_vars
    }

    /// `(n_j, d_j, A_j)` of level `j = 1..=k` at agreement `c`.
    fn level(&self, j: usize, c: u128) -> Option<(u128, u128, u128)> {
        let (w, r, k) = (self.word_vars, self.log_inv_rate, self.folds());
        let n = 1u128 << (w - j + r);
        let d = 1u128 << (w - j);
        let loss = (1u128 << (k - j + 1)) - 2;
        let a = (c * n).div_ceil(1 << AGREEMENT_BITS).checked_sub(loss)?;
        Some((n, d, a))
    }

    /// Level 0's agreement and list bound at agreement `c`.
    fn list(&self, c: u128) -> Option<Big> {
        let (w, r, k) = (self.word_vars, self.log_inv_rate, self.folds());
        let n = 1u128 << (w + r);
        let a = Big::from_u128(c).shl((w + r) as u64).div_ceil(&Big::pow2(AGREEMENT_BITS as u64));
        let a = a.to_u128()?.checked_sub((1u128 << (k + 1)) - 2)?;
        johnson_list(n, a, 1u128 << w)
    }
}

/// The proximity analysis of a shape at query agreement `theta = agreement / 2^AGREEMENT_BITS`
/// with interpolation pair `(m, D)` at every level.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proximity {
    pub agreement: u32,
    pub m: u32,
    pub big_d: u32,
    /// `l`: the most list members a committed word can have at level 0's agreement.
    pub list: Big,
    /// `sum_j eps_j <= mca / q^2`.
    pub mca: Big,
    /// `log2 q`, the shape's field.
    pub log_field: u64,
}

type ProximityKey = (FoldShape, u32, u32, u32);

/// The analyses computed so far: they are pure functions of their arguments, and every opening
/// and verification of a shape asks for the same one.
fn proximity_cache() -> &'static std::sync::Mutex<std::collections::HashMap<ProximityKey, Option<Proximity>>> {
    static CACHE: std::sync::OnceLock<std::sync::Mutex<std::collections::HashMap<ProximityKey, Option<Proximity>>>> = std::sync::OnceLock::new();
    CACHE.get_or_init(Default::default)
}

/// The analysis at `(agreement, m, D)`, if every level's hypotheses hold and the list is bounded.
pub fn proximity(shape: FoldShape, agreement: u32, m: u32, big_d: u32) -> Option<Proximity> {
    let key = (shape, agreement, m, big_d);
    if let Some(hit) = proximity_cache().lock().expect("cache").get(&key) {
        return hit.clone();
    }
    let out = proximity_uncached(shape, agreement, m, big_d);
    proximity_cache().lock().expect("cache").insert(key, out.clone());
    out
}

fn proximity_uncached(shape: FoldShape, agreement: u32, m: u32, big_d: u32) -> Option<Proximity> {
    let c = agreement as u128;
    if c > 1 << AGREEMENT_BITS || shape.final_vars == 0 || shape.final_vars >= shape.word_vars {
        return None;
    }
    let list = shape.list(c)?;
    let mut mca = Big::zero();
    for j in 1..=shape.folds() {
        let (n, d, a) = shape.level(j, c)?;
        mca = mca.add(&level_bound(n, d, a, m as u128, big_d as u128, shape.log_field)?);
    }
    Some(Proximity { agreement, m, big_d, list, mca, log_field: shape.log_field })
}

/// The analysis at `agreement`, with the least feasible `(m, D)` at the smallest level.
fn proximity_at(shape: FoldShape, agreement: u32) -> Option<Proximity> {
    let (n, d, a) = shape.level(shape.folds(), agreement as u128)?;
    let (m, big_d) = interpolation(n, d, a)?;
    proximity(shape, agreement, u32::try_from(m).ok()?, u32::try_from(big_d).ok()?)
}

/// The least agreement (bisection over `floor(sqrt(rho) 2^AGREEMENT_BITS) .. 2^AGREEMENT_BITS`)
/// at which the analysis holds, with its interpolation pair.
pub fn least_proximity(shape: FoldShape) -> Option<Proximity> {
    type Least = std::collections::HashMap<FoldShape, Option<Proximity>>;
    static CACHE: std::sync::OnceLock<std::sync::Mutex<Least>> = std::sync::OnceLock::new();
    let cache = CACHE.get_or_init(Default::default);
    if let Some(hit) = cache.lock().expect("cache").get(&shape) {
        return hit.clone();
    }
    let out = least_proximity_uncached(shape);
    cache.lock().expect("cache").insert(shape, out.clone());
    out
}

fn least_proximity_uncached(shape: FoldShape) -> Option<Proximity> {
    let top = 1u32 << AGREEMENT_BITS;
    let mut lo = (ceil_sqrt(1u128 << (2 * AGREEMENT_BITS as usize - shape.log_inv_rate)) - 1) as u32;
    let mut hi = top;
    proximity_at(shape, hi)?;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if proximity_at(shape, mid).is_some() { hi = mid } else { lo = mid + 1 }
    }
    proximity_at(shape, hi)
}

/// The round-by-round error: `max(l (K - 1)/q, (b - 1) l/q, 2 l/q, theta^t 2^-credit + mca/q^2)`, `q = 2^b`.
pub fn rbr(p: &Proximity, queries: usize, credit: u32, claims: usize) -> Rat {
    let q = Big::pow2(p.log_field);
    let per_q = |x: Big| Rat::new(x, q.clone());
    let batch = per_q(p.list.mul_u128(claims.saturating_sub(1) as u128));
    let alpha = per_q(p.list.mul_u128((p.log_field - 1) as u128));
    let sumcheck = per_q(p.list.mul_u128(2));
    let query = Rat::new(
        Big::from_u128(p.agreement as u128).pow(queries as u64),
        Big::pow2(AGREEMENT_BITS as u64 * queries as u64 + credit as u64),
    );
    let mca = Rat::new(p.mca.clone(), Big::pow2(2 * p.log_field));
    batch.max(alpha).max(sumcheck.max(query.add(&mca)))
}

/// The interactive soundness error of one opening of `claims` claims:
/// `l (K - 1 + (b - 1) + 2 w)/q + mca/q^2 + theta^t 2^-credit`, `q = 2^b`.
pub fn soundness_error(p: &Proximity, word_vars: usize, queries: usize, credit: u32, claims: usize) -> Rat {
    let terms = p.list.mul_u128((claims.saturating_sub(1) + (p.log_field - 1) as usize + 2 * word_vars) as u128);
    let field = Rat::new(terms, Big::pow2(p.log_field));
    let mca = Rat::new(p.mca.clone(), Big::pow2(2 * p.log_field));
    let query = Rat::new(
        Big::from_u128(p.agreement as u128).pow(queries as u64),
        Big::pow2(AGREEMENT_BITS as u64 * queries as u64 + credit as u64),
    );
    field.add(&mca).add(&query)
}

/// Classical ROM at `t = 2^64` queries, 384-bit digests: `t eps + 4 t^2 / 2^384`.
pub fn classical_envelope(eps: &Rat) -> Rat {
    classical_envelope_at(384, eps)
}

/// Classical ROM at `t = 2^64` queries, `digest_bits`-bit digests: `t eps + 4 t^2 / 2^digest_bits`.
pub fn classical_envelope_at(digest_bits: u64, eps: &Rat) -> Rat {
    Rat::int(1 << 64).mul(eps).add(&Rat::new(Big::from_u128(4).shl(128), Big::pow2(digest_bits)))
}

/// `[CDHZ25]` QROM at `t = 2^64` queries, `k` rounds, 384-bit digests:
/// `(1016071/10^6) (320 (t + k + 1)(t + k) eps + 6380 t^3 / 2^384)`.
pub fn qrom_envelope(k: usize, eps: &Rat) -> Rat {
    qrom_envelope_at(64, k, 384, eps)
}

/// `[CDHZ25]` QROM at `t = 2^log_t` queries, `k` rounds, `digest_bits`-bit digests:
/// `(1016071/10^6) (320 (t + k + 1)(t + k) eps + 6380 t^3 / 2^digest_bits)`.
pub fn qrom_envelope_at(log_t: u64, k: usize, digest_bits: u64, eps: &Rat) -> Rat {
    let t = Big::pow2(log_t);
    let tk = t.add(&Big::from_u128(k as u128));
    let pair = Big::from_u128(320).mul(&tk.add(&Big::from_u128(1))).mul(&tk);
    let merkle = Rat::new(Big::from_u128(6380).mul(&t.pow(3)), Big::pow2(digest_bits));
    let slack = Rat::new(Big::from_u128(1_016_071), Big::from_u128(1_000_000));
    slack.mul(&Rat::new(pair, Big::from_u128(1)).mul(eps).add(&merkle))
}

/// Whether a round-by-round error meets a target: classical (`qrom_rounds = None`) at most
/// `2^-192` round by round and `2^-128` in the envelope; QROM at most `2^-264` and `2^-128`.
pub fn meets(eps: &Rat, qrom_rounds: Option<usize>) -> bool {
    match qrom_rounds {
        None => eps.le(&Rat::two_neg(192)) && classical_envelope(eps).le(&Rat::two_neg(128)),
        Some(k) => meets_qrom_bits(eps, k, 128),
    }
}

/// The round-by-round margin over a QROM target that [`meets_qrom_bits`] requires; Lean
/// `FixedPointSemVmSpec.qromRbrMarginBits` (the fixed-point verifier's budget check).
pub const QROM_RBR_MARGIN_BITS: u64 = 136;

/// Whether a round-by-round error meets a `[CDHZ25]` QROM target of `target_qrom_bits` at
/// `t = 2^64` quantum queries and 384-bit digests (`rbr <= 2^-(target_qrom_bits + 136)` and
/// `qrom_envelope(k, eps) <= 2^-target_qrom_bits`; at `148` bits this provides `+20`-bit headroom
/// for `<= 2^20`-node `DagPcd` causal cones).
pub fn meets_qrom_bits(eps: &Rat, qrom_rounds: usize, target_qrom_bits: u64) -> bool {
    eps.le(&Rat::two_neg(target_qrom_bits + QROM_RBR_MARGIN_BITS))
        && qrom_envelope(qrom_rounds, eps).le(&Rat::two_neg(target_qrom_bits))
}

/// Whether a round-by-round error meets `Common128`: at most `2^-128` round by round, with no
/// adversary query budget and no envelope (Lean `Row.levelOk` at `Target.common128`).
pub fn meets_common(eps: &Rat) -> bool {
    eps.le(&Rat::two_neg(128))
}

/// Whether a round-by-round error meets `Everyday80` at `k` challenge rounds: at most `2^-168`
/// round by round, the `[CDHZ25]` QROM envelope at `2^40` queries and 256-bit digests at most
/// `2^-80`, and the classical envelope at `2^64` queries and 256-bit digests at most `2^-104`
/// (Lean `Row.levelOk` at `Target.everyday80`: `everyday80Envelope = max(qrom, 2^24 classical)`).
pub fn meets_everyday80(eps: &Rat, k: usize) -> bool {
    eps.le(&Rat::two_neg(168))
        && qrom_envelope_at(40, k, 256, eps).le(&Rat::two_neg(80))
        && classical_envelope_at(256, eps).le(&Rat::two_neg(104))
}

/// The least query count meeting `Everyday80` ([`meets_everyday80`]), searched up to 4096.
pub fn least_everyday80_queries(p: &Proximity, credit: u32, claims: usize, k: usize) -> Option<usize> {
    least_queries_by(|t| meets_everyday80(&rbr(p, t, credit, claims), k))
}

/// The least query count `t` with `ok(t)`, searched up to 4096; `ok` is monotone in `t`.
fn least_queries_by(ok: impl Fn(usize) -> bool) -> Option<usize> {
    const MAX_QUERIES: usize = 4096;
    if !ok(MAX_QUERIES) {
        return None;
    }
    let (mut lo, mut hi) = (1usize, MAX_QUERIES);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if ok(mid) { hi = mid } else { lo = mid + 1 }
    }
    Some(hi)
}

/// The least query count meeting the target, searched up to 4096.
pub fn least_affine_queries(p: &Proximity, credit: u32, claims: usize, qrom_rounds: Option<usize>) -> Option<usize> {
    least_queries_by(|t| meets(&rbr(p, t, credit, claims), qrom_rounds))
}

/// The least query count meeting `Common128` ([`meets_common`]), searched up to 4096.
pub fn least_common_queries(p: &Proximity, credit: u32, claims: usize) -> Option<usize> {
    least_queries_by(|t| meets_common(&rbr(p, t, credit, claims)))
}

/// The least query count meeting `target_qrom_bits` under `[CDHZ25]` at `t = 2^64` queries and
/// 384-bit digests (`meets_qrom_bits`), searched up to 4096.
pub fn least_affine_queries_for_qrom_bits(
    p: &Proximity,
    credit: u32,
    claims: usize,
    qrom_rounds: usize,
    target_qrom_bits: u64,
) -> Option<usize> {
    least_queries_by(|t| meets_qrom_bits(&rbr(p, t, credit, claims), qrom_rounds, target_qrom_bits))
}

// ---------------------------------------------------------------------------------------------
// The hiding openings: unique decoding, exact
// ---------------------------------------------------------------------------------------------

/// A hiding profile's target: `[CDHZ25]` QROM soundness of `qrom_bits` bits at `2^log_qrom_queries`
/// adversary queries and classical ROM soundness of `classical_bits` bits at `2^64`, with
/// `digest_bits`-bit Merkle digests; `pow_bits` is the profile's pre-query grinding.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct HidingTarget {
    pub qrom_bits: u64,
    pub log_qrom_queries: u64,
    pub classical_bits: u64,
    pub digest_bits: u64,
    pub pow_bits: u32,
    /// `log2 |E|` of the challenge field.
    pub field_bits: u64,
}

/// `Everyday80`: 80 QROM bits at `2^40` queries, 104 classical bits, 256-bit digests, 20 grinding bits.
pub const EVERYDAY80: HidingTarget = HidingTarget { qrom_bits: 80, log_qrom_queries: 40, classical_bits: 104, digest_bits: 256, pow_bits: 20, field_bits: 320 };
/// `Standard128`: 128 QROM bits at `2^64` queries, 200 classical bits, 384-bit digests, 20 grinding bits.
pub const STANDARD128: HidingTarget = HidingTarget { qrom_bits: 128, log_qrom_queries: 64, classical_bits: 200, digest_bits: 384, pow_bits: 20, field_bits: 320 };
/// `Qrom148`: 148 QROM bits at `2^64` queries (`+20`-bit union-bound headroom for `<= 2^20`-node
/// `DagPcd` causal cones), 220 classical bits, 384-bit digests, 20 grinding bits.
pub const QROM148: HidingTarget = HidingTarget { qrom_bits: 148, log_qrom_queries: 64, classical_bits: 220, digest_bits: 384, pow_bits: 20, field_bits: 320 };

/// Security profile selector for hiding binary-slab proofs, by the target of its uniform coset
/// `BinPcs` opening ([`BinZkProfile::bin_target`]): [`crate::pcs::BinTarget::Everyday80`]
/// (`Everyday80`: its own rows at the destination its protocol names, 32-byte digests),
/// [`crate::pcs::BinTarget::Qrom128`] (`Standard128`), [`crate::pcs::BinTarget::Qrom148`]
/// (`Qrom148`, `+20`-bit recursive causal-cone headroom), or [`crate::pcs::BinTarget::Common128`]
/// (`Common128`: its own rows at the destination, 32-byte digests).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum BinZkProfile {
    /// The default tier: `2^-80` against `2^40` quantum queries and `2^-104` against `2^64`
    /// classical ones (`BinTarget::Everyday80` under uniform coset `BinPcs`, 32-byte digests).
    #[default]
    Everyday80,
    /// Full post-quantum QROM-128 security target (`BinTarget::Qrom128` under uniform coset `BinPcs`).
    Standard128,
    /// Headroom-hardened post-quantum QROM-148 security target (`BinTarget::Qrom148` under uniform
    /// coset `BinPcs`: `+20`-bit union-bound headroom for `<= 2^20`-node `DagPcd` trees achieving
    /// zero-loss 128-bit whole-tree QROM security).
    Qrom148,
    /// The level deployed hash-based proof systems report (`BinTarget::Common128` under uniform
    /// coset `BinPcs`): every round's error at most `2^-128` at the Johnson radius, grinding
    /// credited in full, no adversary query budget, 32-byte digests; the hiding rows of the
    /// destination (Lean `commonHidingChainRows`, `commonHidingOffchainRows`).
    Common128,
}

impl BinZkProfile {
    /// The target the profile's uniform opening (`ZKU1`) enforces: `Everyday80` and `Common128`
    /// their own tiers, `Standard128` 128-bit QROM (`Qrom128`), `Qrom148` 148-bit QROM.
    #[inline]
    pub const fn bin_target(self) -> crate::pcs::BinTarget {
        match self {
            Self::Everyday80 => crate::pcs::BinTarget::Everyday80,
            Self::Standard128 => crate::pcs::BinTarget::Qrom128,
            Self::Qrom148 => crate::pcs::BinTarget::Qrom148,
            Self::Common128 => crate::pcs::BinTarget::Common128,
        }
    }

    /// The profile whose uniform opening enforces `target` ([`Self::bin_target`]); `None` at
    /// `Classical128`, which no hiding profile runs.
    #[inline]
    pub const fn for_target(target: crate::pcs::BinTarget) -> Option<Self> {
        match target {
            crate::pcs::BinTarget::Everyday80 => Some(Self::Everyday80),
            crate::pcs::BinTarget::Qrom128 => Some(Self::Standard128),
            crate::pcs::BinTarget::Qrom148 => Some(Self::Qrom148),
            crate::pcs::BinTarget::Common128 => Some(Self::Common128),
            _ => None,
        }
    }

    /// The profile's descriptor in the unique-decoding hiding accounting ([`hiding_meets`]);
    /// `Common128` charges no query budget and has none.
    #[inline]
    pub const fn target(self) -> Option<HidingTarget> {
        match self {
            Self::Everyday80 => Some(EVERYDAY80),
            Self::Standard128 => Some(STANDARD128),
            Self::Qrom148 => Some(QROM148),
            Self::Common128 => None,
        }
    }

    /// The Merkle digest width of the profile's opening, in bytes (its target's).
    #[inline]
    pub const fn digest_bytes(self) -> usize {
        self.bin_target().digest_width().bytes()
    }

    #[inline]
    pub const fn id(self) -> u8 {
        match self {
            Self::Everyday80 => 0,
            Self::Standard128 => 1,
            Self::Qrom148 => 2,
            Self::Common128 => 3,
        }
    }

    #[inline]
    pub const fn from_id(id: u8) -> Option<Self> {
        match id {
            0 => Some(Self::Everyday80),
            1 => Some(Self::Standard128),
            2 => Some(Self::Qrom148),
            3 => Some(Self::Common128),
            _ => None,
        }
    }
}

/// The round-by-round error of `queries` queries at the unique-decoding radius of rate
/// `2^-log_inv_rate` with `credit` grinding bits credited, and the proximity term `2^mca_log / |E|`:
/// `((2^R + 1) / 2^(R+1))^t 2^-credit + 2^mca_log / 2^log_field`.
pub fn hiding_rbr(queries: usize, log_inv_rate: usize, credit: u32, mca_log: u64, log_field: u64) -> Rat {
    let r = log_inv_rate as u64;
    let query = Rat::new(
        Big::pow2(r).add(&Big::from_u128(1)).pow(queries as u64),
        Big::pow2((r + 1) * queries as u64 + credit as u64),
    );
    query.add(&Rat::new(Big::pow2(mca_log), Big::pow2(log_field)))
}

/// Whether `queries` queries with `pow_bits` grinding bits meet `target`: the QROM envelope at
/// `2^log_qrom_queries` and `rounds` challenge rounds with `floor(pow_bits / 2)` grinding bits
/// credited is at most `2^-qrom_bits`, and the classical envelope with all `pow_bits` credited at
/// most `2^-classical_bits`.
pub fn hiding_meets(target: &HidingTarget, log_inv_rate: usize, pow_bits: u32, mca_log: u64, rounds: usize, queries: usize) -> bool {
    let quantum = hiding_rbr(queries, log_inv_rate, pow_bits / 2, mca_log, target.field_bits);
    let classical = hiding_rbr(queries, log_inv_rate, pow_bits, mca_log, target.field_bits);
    qrom_envelope_at(target.log_qrom_queries, rounds, target.digest_bits, &quantum).le(&Rat::two_neg(target.qrom_bits))
        && classical_envelope_at(target.digest_bits, &classical).le(&Rat::two_neg(target.classical_bits))
}

/// The least query count meeting `target` ([`hiding_meets`] is monotone in the count), searched up
/// to 4096; `None` when the proximity term alone misses it.
pub fn least_hiding_queries(target: &HidingTarget, log_inv_rate: usize, pow_bits: u32, mca_log: u64, rounds: usize) -> Option<usize> {
    type Key = (HidingTarget, usize, u32, u64, usize);
    static CACHE: std::sync::OnceLock<std::sync::Mutex<std::collections::HashMap<Key, Option<usize>>>> = std::sync::OnceLock::new();
    let key = (*target, log_inv_rate, pow_bits, mca_log, rounds);
    let cache = CACHE.get_or_init(Default::default);
    if let Some(&hit) = cache.lock().expect("cache").get(&key) {
        return hit;
    }
    let out = least_hiding_queries_uncached(target, log_inv_rate, pow_bits, mca_log, rounds);
    cache.lock().expect("cache").insert(key, out);
    out
}

fn least_hiding_queries_uncached(target: &HidingTarget, log_inv_rate: usize, pow_bits: u32, mca_log: u64, rounds: usize) -> Option<usize> {
    const MAX_QUERIES: usize = 4096;
    let ok = |t: usize| hiding_meets(target, log_inv_rate, pow_bits, mca_log, rounds, t);
    if !ok(MAX_QUERIES) {
        return None;
    }
    let (mut lo, mut hi) = (1usize, MAX_QUERIES);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if ok(mid) { hi = mid } else { lo = mid + 1 }
    }
    Some(hi)
}

// ---------------------------------------------------------------------------------------------
// Expected opening sizes, shared
// ---------------------------------------------------------------------------------------------

/// The expected number of distinct leaves among `q` uniform samples of `leaves` leaves.
pub fn expected_distinct(leaves: usize, q: f64) -> f64 {
    (leaves as f64) * (1.0 - (1.0 - 1.0 / (leaves as f64)).powf(q))
}

/// The expected Merkle siblings of an Octopus multi-opening of a `leaves`-leaf tree at `q`
/// uniform samples: at the level of subtrees of `s` leaves, a subtree whose own leaves are all
/// missed while its sibling subtree's are not sends one sibling.
pub fn expected_siblings(leaves: usize, q: f64) -> f64 {
    let n = leaves as f64;
    let height = leaves.trailing_zeros() as usize;
    let mut sibs = 0.0f64;
    for k in 0..height {
        let s = (1usize << k) as f64;
        let p_none_one = (1.0 - s / n).powf(q);
        let p_none_both = (1.0 - (2.0 * s) / n).max(0.0).powf(q);
        sibs += (n / s) * (p_none_one - p_none_both);
    }
    sibs
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn big_arithmetic_matches_u128() {
        let mut x = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = || {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x
        };
        for _ in 0..500 {
            let (a, b) = (next() as u128 * (next() >> 3) as u128, (next() >> 1) as u128 + 1);
            let (ba, bb) = (Big::from_u128(a), Big::from_u128(b));
            assert_eq!(ba.add(&bb).to_u128(), a.checked_add(b));
            if a >= b {
                assert_eq!(ba.sub(&bb).to_u128(), Some(a - b));
            }
            assert_eq!(ba.divrem(&bb), (Big::from_u128(a / b), Big::from_u128(a % b)));
            assert_eq!(ba.div_ceil(&bb).to_u128(), Some(a.div_ceil(b)));
            assert_eq!(Big::from_u128(b >> 70).mul(&Big::from_u128(a >> 64)).to_u128(), Some((b >> 70) * (a >> 64)));
            assert_eq!(ba.cmp(&bb), a.cmp(&b));
            assert_eq!(Big::from_u128(b >> 4).shl(3).to_u128(), Some((b >> 4) << 3));
        }
        assert_eq!(Big::pow2(130).bits(), 131);
        assert_eq!(Big::from_u128(3).pow(81).div_floor(&Big::from_u128(3).pow(80)).to_u128(), Some(3));
        assert!((Big::pow2(500).mul_u128(3).log2() - (500.0 + 3f64.log2())).abs() < 1e-9);
        for x in [0u128, 1, 2, 3, 4, 15, 16, 17, 1 << 100, (1 << 101) + 7, u128::MAX] {
            let s = ceil_sqrt(x);
            assert!(s.checked_mul(s).is_none_or(|v| v >= x) && (s == 0 || (s - 1) * (s - 1) < x), "{x}");
        }
    }

    /// `[CWYZ26]` Remark 5.3's instance: `n = 2^20`, `d = 2^18`, `A = 576717`, `m = 3`, `D = 49`
    /// satisfy the interpolation inequality with `M = 6`; the paper's `B = 567980` has `l_B = 6`.
    #[test]
    fn remark_5_3_instance() {
        let (n, d, a) = (1u128 << 20, 1u128 << 18, 576_717u128);
        assert_eq!(interpolation_holds(n, d, a, 3, 49), Some(6));
        assert_eq!(johnson_list(n, 567_980, d + 1).and_then(|l| l.to_u128()), Some(6));
        assert_eq!(johnson_list(n, a - 1, d).and_then(|l| l.to_u128()), Some(5));
        // Our `B` (the largest `eta` for this `A`) is `ceil((A + 2^19)/2) - 1 = 550502`.
        let bound = level_bound(n, d, a, 3, 49, LOG_FIELD).unwrap();
        let l_b = johnson_list(n, 550_502, d + 1).unwrap();
        assert!(bound >= l_b.mul(&Big::pow2(LOG_FIELD)));
        // The list term is `l_B max(q, C(n, 2))` (Lean `levelBoundAt_wide`, `levelBoundAt_narrow`):
        // affine in `q` from 128 bits on, and `l_B C(n, 2)` at any field below the domain's pairs.
        let at = |log_field| level_bound(n, d, a, 3, 49, log_field).unwrap();
        assert_eq!(at(192).sub(&at(128)), l_b.mul(&Big::pow2(192).sub(&Big::pow2(128))));
        assert_eq!(at(LOG_FIELD).sub(&at(192)), l_b.mul(&Big::pow2(LOG_FIELD).sub(&Big::pow2(192))));
        let pairs = Big::from_u128(n * (n - 1) / 2);
        assert_eq!(at(32), at(0));
        assert_eq!(at(40).sub(&at(32)), l_b.mul(&Big::pow2(40).sub(&pairs)));
        // The closed form against the sums it replaces.
        for (m, big_d) in [(3u128, 49u128), (2, 30), (5, 100), (1, 7)] {
            let reference = interpolation_m(d, a, m, big_d).and_then(|big_m| {
                let unknowns: u128 = (0..=big_m).map(|j| (m * a - big_d - d * j) * (big_d - j + 1)).sum();
                let equations: u128 = n * (0..=(m - 1).min(big_m)).map(|s| (m - s) * (big_d - s + 1)).sum::<u128>();
                (unknowns > equations).then_some(big_m)
            });
            assert_eq!(interpolation_holds(n, d, a, m, big_d), reference, "m {m} D {big_d}");
        }
    }

    /// The hiding rule against an independent reading of it: at rate `1/8`, 20 grinding bits and a
    /// `2^25` proximity term, `Standard128` needs 307 queries (306 give 127.66 QROM bits, 297 give
    /// 120.19: the count ZK-Ligero shipped crediting all 20 grinding bits against a quantum
    /// adversary) and `Everyday80` 191 (80.20 bits; 190 miss).
    #[test]
    fn hiding_counts_at_rate_one_eighth() {
        assert_eq!(least_hiding_queries(&STANDARD128, 3, 20, 25, 64), Some(307));
        assert_eq!(least_hiding_queries(&EVERYDAY80, 3, 20, 25, 64), Some(191));
        assert!(!hiding_meets(&STANDARD128, 3, 20, 25, 64, 297));
        assert!(!hiding_meets(&STANDARD128, 3, 20, 25, 64, 306));
        assert!(!hiding_meets(&EVERYDAY80, 3, 20, 25, 64, 190));
        // The `f64` report agrees to within its rounding.
        let bits = qrom_bits(rbr_bits(297, 3, 10.0, 25), 64, 64.0, 384.0);
        assert!((bits - 120.19).abs() < 0.01, "{bits}");
        // A proximity term above the target leaves no count.
        assert_eq!(least_hiding_queries(&STANDARD128, 3, 20, 60, 64), None);
    }

    /// Every shipped transparent/uniform `BinPcs` row and every feasible `zk_pcs` shape meets its
    /// security target at 384-bit digests and is tight (one query fewer misses).
    #[test]
    fn binary_rows_are_tight_at_384_bits() {
        use crate::pcs::{BinPcsParams, BinTarget, MAX_CLAIMS};
        use crate::pcs_plan::rows::BIN_PLANS;
        use crate::zk_pcs::ZkPcsParams;

        assert_eq!(STANDARD128.digest_bits, 384);

        let check_transparent_row = |row: &crate::pcs_plan::BinPlan, queries: usize| -> bool {
            let p = crate::pcs::BinPcsParams::from_row(row).unwrap();
            let qrom = (row.target == BinTarget::Qrom128).then_some(p.challenge_rounds());
            let credit = if row.target == BinTarget::Qrom128 { row.pow_bits / 2 } else { row.pow_bits };
            let prox = p.proximity();
            meets(&rbr(&prox, queries, credit, MAX_CLAIMS), qrom)
        };

        assert_eq!(BIN_PLANS.len(), 104);
        for row in BIN_PLANS {
            assert!(check_transparent_row(row, row.queries), "transparent row misses at 384: {row:?}");
            assert!(!check_transparent_row(row, row.queries - 1), "transparent row not tight at 384: {row:?}");
        }

        let mut checked_zk_pcs = 0usize;
        for vars in 7..=52 {
            let Ok(p) = ZkPcsParams::qrom_128(vars) else { continue };
            checked_zk_pcs += 1;
            let word_vars = p.vars + 1;
            let d0 = word_vars + p.log_inv_rate;
            let k = BinPcsParams::challenge_rounds_of(word_vars, p.fold_schedule.len(), 0);
            assert!(qrom_bits(rbr_bits(p.queries, p.log_inv_rate, 0.0, d0), k, CLASSICAL_LOG_QUERY_BUDGET, 384.0) >= 128.0);
            assert!(qrom_bits(rbr_bits(p.queries - 1, p.log_inv_rate, 0.0, d0), k, CLASSICAL_LOG_QUERY_BUDGET, 384.0) < 128.0);
        }
        assert!(checked_zk_pcs >= 40);
    }

    /// The least agreement is least for its search: one step lower, no interpolation pair at the
    /// smallest level passes every level.
    #[test]
    fn least_proximity_is_least_and_inside_johnson() {
        for (w, r, f) in [(14usize, 2usize, 9usize), (18, 3, 10), (20, 3, 10), (24, 4, 11), (16, 1, 8)] {
            let shape = FoldShape { word_vars: w, log_inv_rate: r, final_vars: f, log_field: LOG_FIELD };
            let p = least_proximity(shape).unwrap();
            assert!(proximity_at(shape, p.agreement - 1).is_none(), "{shape:?}");
            let theta = p.agreement as f64 / (1u64 << AGREEMENT_BITS) as f64;
            let sqrt_rho = 0.5f64.powf(r as f64 / 2.0);
            assert!(theta > sqrt_rho && theta < sqrt_rho + 0.02, "{shape:?}: theta {theta}");
            assert!(p.mca.log2() - 2.0 * (LOG_FIELD as f64) < -300.0);
        }
    }

    /// The wire codes of targets and hiding profiles invert: `from_transcript_tag` takes every
    /// deployable target's tag back to it and no other byte to anything; `for_target` takes every
    /// profile's target back to the profile, and `Classical128` to none.
    #[test]
    fn target_tags_and_profile_ids_round_trip() {
        use crate::pcs::BinTarget;
        let targets = [BinTarget::Classical128, BinTarget::Qrom128, BinTarget::Qrom148, BinTarget::Common128, BinTarget::Everyday80];
        for t in targets {
            assert_eq!(BinTarget::from_transcript_tag(t.transcript_tag()), Some(t));
        }
        assert_eq!((0u8..=255).filter_map(BinTarget::from_transcript_tag).count(), targets.len());
        for p in [BinZkProfile::Everyday80, BinZkProfile::Standard128, BinZkProfile::Qrom148, BinZkProfile::Common128] {
            assert_eq!(BinZkProfile::for_target(p.bin_target()), Some(p));
            assert_eq!(BinZkProfile::from_id(p.id()), Some(p));
            assert_eq!(p.digest_bytes(), p.bin_target().digest_width().bytes());
        }
        assert_eq!(BinZkProfile::for_target(BinTarget::Classical128), None);
        assert_eq!(BinZkProfile::from_id(4), None);
    }

    /// `+20`-bit QROM headroom (`BinTarget::Qrom148`): every tested size (`bit_vars = 18..=26`)
    /// achieves `>= 148.0` `[CDHZ25]` QROM bits at `t = 2^64`, is tight (one query fewer misses
    /// 148 bits), preserves `canonical()`, and satisfies `UniformPlan::for_slab_128` at `>= 20`.
    #[test]
    fn qrom148_headroom_meets_148_bits_and_is_tight() {
        use crate::pcs::uniform::UniformPlan;
        use crate::pcs::{BinPcsParams, BinTarget, MAX_CLAIMS};

        assert_eq!(BinTarget::Classical128.transcript_tag(), 0);
        assert_eq!(BinTarget::Qrom128.transcript_tag(), 1);
        assert_eq!(BinTarget::Qrom148.transcript_tag(), 3);
        assert!(BinTarget::Qrom148.is_deployable());
        assert_eq!(BinZkProfile::Qrom148.id(), 2);
        assert_eq!(BinZkProfile::from_id(2), Some(BinZkProfile::Qrom148));

        for bv in [18usize, 19, 20, 21, 22, 24, 26] {
            let p128 = BinPcsParams::qrom_128(bv).unwrap();
            let p148 = BinPcsParams::for_qrom_headroom(bv, 128, 20).unwrap();
            assert_eq!(p148.target, BinTarget::Qrom148);
            assert!(p148.qrom_bits >= 148.0, "bv={bv}: qrom_bits={}", p148.qrom_bits);
            assert!(p148.rbr_bits >= 284.0, "bv={bv}: rbr_bits={}", p148.rbr_bits);
            assert!(p148.queries > p128.queries, "bv={bv}: expected strictly more queries");
            assert_eq!(p148.canonical().unwrap(), p148, "bv={bv}: canonical mismatch");
            let prox = p148.proximity();
            let k = p148.challenge_rounds();
            let credit = p148.pow_bits / 2;
            assert!(meets_qrom_bits(&rbr(&prox, p148.queries, credit, MAX_CLAIMS), k, 148));
            assert!(!meets_qrom_bits(&rbr(&prox, p148.queries - 1, credit, MAX_CLAIMS), k, 148));
            if bv >= 20 {
                let uplan = UniformPlan::for_slab_128(bv, BinTarget::Qrom148).unwrap();
                assert!(uplan.params.qrom_bits >= 148.0);
                assert_eq!(uplan.uniform_rows, 16);
            }
        }
        // Row 20 matches Lean `DagPcdQromUnionBound.qrom148Row20` (`queries = 190`).
        let p20 = BinPcsParams::qrom_148(20).unwrap();
        assert_eq!(p20.queries, 190);
        // Zero-headroom budget resolves cleanly to Qrom128 (`>= 128.0`).
        let p20_0 = BinPcsParams::for_qrom_headroom(20, 128, 0).unwrap();
        assert_eq!(p20_0.target, BinTarget::Qrom128);
        assert!(p20_0.qrom_bits >= 128.0);
    }
}
