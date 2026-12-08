//! Rings of the authenticated wires: [`Fp61`] (one plane, the wires of [`Au`]) and [`Zm`] `= F_p61 x F_m61`, the
//! two-plane ring of the wrap-free truncation over `M = p61 * m61` ([`super::rnsgates`]).
//!
//! An element of [`Zm`] is the pair of its residues; every protocol message of a two-plane primitive carries the two
//! planes of each element next to each other (16 bytes per element), so a two-plane primitive takes exactly the rounds
//! of its one-plane original ([`super::ringmpc`]). Because `Z_{p61} x Z_{m61}` has single-plane zero divisors
//! `(0, delta_q)` and `(delta_p, 0)`, scalar per-plane keys `(Delta_p, Delta_q)` only give `~2^-61` active soundness
//! against single-limb deviations; [`ZmExt2`] upgrades MAC authentication to `Ext2(p61) x Ext2(m61)`
//! (`>= 121.97`-bit active security against all nonzero deviations while keeping base-ring wire payloads at `16 B/elem`).
//!
//! Linear maps act plane by plane, each with its own field arithmetic ([`Plane`]): [`Aw::lin`] takes the map once
//! instantiated for `p61` and once for `m61` and applies each to its plane. At [`Fp61`] only the first is used, so a
//! generic primitive or linear helper at `R = Fp61` computes exactly what today's `Fp61` code computes.

use super::rnsgates::{Au2, Au2Ext, TruncSeg};
use super::*;
use dark_nonlin::rns_trunc::{m61_add, m61_from_i128, m61_mul, m61_reduce128, m61_sub, M61};

/// Quadratic extension-field arithmetic for `Ext2(p61) x Ext2(m61)` SPDZ MACs (`>= 121.97`-bit active security):
/// - `Ext2(p61) = F_p61[u] / (u^2 - 3)` (`P61 = 2^61 - 2^54 + 1`, `3^((P61-1)/2) == P61 - 1`, `|Ext2(p61)| = p61^2 > 2^121.97`),
/// - `Ext2(m61) = F_m61[i] / (i^2 + 1)` (`M61 = 2^61 - 1 == 3 mod 4`, `(-1)^((M61-1)/2) == M61 - 1`, `|Ext2(m61)| = m61^2 ~ 2^122`).
///
/// Every wire value remains a 16-byte base-ring element `(v_p, v_q) in F_p61 x F_m61`, while its MAC share
/// `M(x) = Delta * x` lives in `Ext2(p61) x Ext2(m61)` stored as `(m0, m1) = ((m_p0, m_q0), (m_p1, m_q1))`.
/// Any single-limb zero-divisor corruption `(0, delta_m)` or `(delta_p, 0)` must forge BOTH extension coordinates
/// simultaneously, giving forgery probability `<= max(p61^-2, m61^-2) < 2^-121.97`.
pub mod ext2 {
    use super::*;
    use dark_nonlin::field61::fp61_pow;

    /// Quadratic non-residue mod `p61 = 2^61 - 2^54 + 1` (`p61 == 2 mod 3`, `p61 == 1 mod 4` => `(3|p61) = -1`).
    pub const P61_NONRES: u64 = 3;

    /// Element `a0 + a1 * u` in `GF(p61)[u] / (u^2 - 3)`.
    pub type Ext2P = (u64, u64);
    /// Element `b0 + b1 * i` in `GF(m61)[i] / (i^2 + 1)`.
    pub type Ext2Q = (u64, u64);
    /// Product-ring `Ext2(p61) x Ext2(m61)` MAC tag stored as `(real_zm, imag_zm) = ((m_p0, m_q0), (m_p1, m_q1))`.
    pub type ZmExt2Mac = ((u64, u64), (u64, u64));

    /// Typed quadratic extension element `a0 + a1 * u` in `GF(p61)[u] / (u^2 - 3)`.
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
    pub struct Ext2P61(pub u64, pub u64);

    impl Ext2P61 {
        pub const ZERO: Self = Self(0, 0);
        #[inline(always)]
        pub fn add(self, o: Self) -> Self { let r = p61_add((self.0, self.1), (o.0, o.1)); Self(r.0, r.1) }
        #[inline(always)]
        pub fn sub(self, o: Self) -> Self { let r = p61_sub((self.0, self.1), (o.0, o.1)); Self(r.0, r.1) }
        #[inline(always)]
        pub fn neg(self) -> Self { let r = p61_neg((self.0, self.1)); Self(r.0, r.1) }
        #[inline(always)]
        pub fn scale(self, s: u64) -> Self { let r = p61_scale(s, (self.0, self.1)); Self(r.0, r.1) }
        #[inline(always)]
        pub fn mul(self, o: Self) -> Self { let r = p61_mul((self.0, self.1), (o.0, o.1)); Self(r.0, r.1) }
        pub fn inv(self) -> Option<Self> { p61_inv((self.0, self.1)).map(|r| Self(r.0, r.1)) }
    }

    /// Typed quadratic extension element `b0 + b1 * i` in `GF(m61)[i] / (i^2 + 1)`.
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
    pub struct Ext2M61(pub u64, pub u64);

    impl Ext2M61 {
        pub const ZERO: Self = Self(0, 0);
        #[inline(always)]
        pub fn add(self, o: Self) -> Self { let r = m61_e2_add((self.0, self.1), (o.0, o.1)); Self(r.0, r.1) }
        #[inline(always)]
        pub fn sub(self, o: Self) -> Self { let r = m61_e2_sub((self.0, self.1), (o.0, o.1)); Self(r.0, r.1) }
        #[inline(always)]
        pub fn neg(self) -> Self { let r = m61_e2_neg((self.0, self.1)); Self(r.0, r.1) }
        #[inline(always)]
        pub fn scale(self, s: u64) -> Self { let r = m61_e2_scale(s, (self.0, self.1)); Self(r.0, r.1) }
        #[inline(always)]
        pub fn mul(self, o: Self) -> Self { let r = m61_e2_mul((self.0, self.1), (o.0, o.1)); Self(r.0, r.1) }
        pub fn inv(self) -> Option<Self> { m61_e2_inv((self.0, self.1)).map(|r| Self(r.0, r.1)) }
    }

    #[inline]
    pub fn m61_pow(mut base: u64, mut exp: u64) -> u64 {
        let mut acc = 1u64;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = m61_mul(acc, base);
            }
            base = m61_mul(base, base);
            exp >>= 1;
        }
        acc
    }

    #[inline]
    pub fn p61_add(a: Ext2P, b: Ext2P) -> Ext2P {
        (fp61_add(a.0, b.0), fp61_add(a.1, b.1))
    }
    #[inline]
    pub fn p61_sub(a: Ext2P, b: Ext2P) -> Ext2P {
        (fp61_sub(a.0, b.0), fp61_sub(a.1, b.1))
    }
    #[inline]
    pub fn p61_neg(a: Ext2P) -> Ext2P {
        (fp61_sub(0, a.0), fp61_sub(0, a.1))
    }
    #[inline]
    pub fn p61_mul(a: Ext2P, b: Ext2P) -> Ext2P {
        // (a0 + a1 u)(b0 + b1 u) = (a0 b0 + 3 a1 b1) + (a0 b1 + a1 b0) u
        let r0 = fp61_add(fp61_mul(a.0, b.0), fp61_mul(P61_NONRES, fp61_mul(a.1, b.1)));
        let r1 = fp61_add(fp61_mul(a.0, b.1), fp61_mul(a.1, b.0));
        (r0, r1)
    }
    #[inline]
    pub fn p61_scale(s: u64, a: Ext2P) -> Ext2P {
        (fp61_mul(s, a.0), fp61_mul(s, a.1))
    }
    pub fn p61_inv(a: Ext2P) -> Option<Ext2P> {
        // norm = a0^2 - 3 a1^2; nonzero iff (a0, a1) != (0, 0) since 3 is non-residue mod p61.
        let norm = fp61_sub(fp61_mul(a.0, a.0), fp61_mul(P61_NONRES, fp61_mul(a.1, a.1)));
        if norm == 0 {
            return None;
        }
        let inv = fp61_pow(norm, P61 - 2);
        Some((fp61_mul(a.0, inv), fp61_mul(fp61_sub(0, a.1), inv)))
    }
    #[inline]
    pub fn p61_rand(s: &mut Stream) -> Ext2P {
        (s.fp(), s.fp())
    }

    #[inline]
    pub fn m61_e2_add(a: Ext2Q, b: Ext2Q) -> Ext2Q {
        (m61_add(a.0, b.0), m61_add(a.1, b.1))
    }
    #[inline]
    pub fn m61_e2_sub(a: Ext2Q, b: Ext2Q) -> Ext2Q {
        (m61_sub(a.0, b.0), m61_sub(a.1, b.1))
    }
    #[inline]
    pub fn m61_e2_neg(a: Ext2Q) -> Ext2Q {
        (m61_sub(0, a.0), m61_sub(0, a.1))
    }
    #[inline]
    pub fn m61_e2_mul(a: Ext2Q, b: Ext2Q) -> Ext2Q {
        // (a0 + a1 i)(b0 + b1 i) = (a0 b0 - a1 b1) + (a0 b1 + a1 b0) i
        let r0 = m61_sub(m61_mul(a.0, b.0), m61_mul(a.1, b.1));
        let r1 = m61_add(m61_mul(a.0, b.1), m61_mul(a.1, b.0));
        (r0, r1)
    }
    #[inline]
    pub fn m61_e2_scale(s: u64, a: Ext2Q) -> Ext2Q {
        (m61_mul(s, a.0), m61_mul(s, a.1))
    }
    pub fn m61_e2_inv(a: Ext2Q) -> Option<Ext2Q> {
        // norm = a0^2 + a1^2; nonzero iff (a0, a1) != (0, 0) since -1 is non-residue mod m61.
        let norm = m61_add(m61_mul(a.0, a.0), m61_mul(a.1, a.1));
        if norm == 0 {
            return None;
        }
        let inv = m61_pow(norm, M61 - 2);
        Some((m61_mul(a.0, inv), m61_mul(m61_sub(0, a.1), inv)))
    }
    #[inline]
    pub fn m61_e2_rand(s: &mut Stream) -> Ext2Q {
        (m61_reduce128(s.u128()), m61_reduce128(s.u128()))
    }

    #[inline]
    pub fn zm_ext2_zero() -> ZmExt2Mac {
        ((0, 0), (0, 0))
    }
    #[inline]
    pub fn zm_ext2_add(a: ZmExt2Mac, b: ZmExt2Mac) -> ZmExt2Mac {
        (Zm::add(a.0, b.0), Zm::add(a.1, b.1))
    }
    #[inline]
    pub fn zm_ext2_sub(a: ZmExt2Mac, b: ZmExt2Mac) -> ZmExt2Mac {
        (Zm::sub(a.0, b.0), Zm::sub(a.1, b.1))
    }
    #[inline]
    pub fn zm_ext2_neg(a: ZmExt2Mac) -> ZmExt2Mac {
        (Zm::neg(a.0), Zm::neg(a.1))
    }
    /// Base-ring scalar `x = (x_p, x_q) in Zm` acting on `Ext2(p61) x Ext2(m61)` MAC `m = (m0, m1)`.
    #[inline]
    pub fn zm_ext2_scale(x: (u64, u64), m: ZmExt2Mac) -> ZmExt2Mac {
        (Zm::mul(x, m.0), Zm::mul(x, m.1))
    }
    /// Full product in `Ext2(p61) x Ext2(m61)` (used for `Ext2` batching weights in `batch_mac_check_ext2`).
    #[inline]
    pub fn zm_ext2_mul(a: ZmExt2Mac, b: ZmExt2Mac) -> ZmExt2Mac {
        let rp = p61_mul((a.0 .0, a.1 .0), (b.0 .0, b.1 .0));
        let rq = m61_e2_mul((a.0 .1, a.1 .1), (b.0 .1, b.1 .1));
        ((rp.0, rq.0), (rp.1, rq.1))
    }
    #[inline]
    pub fn zm_ext2_rand(s: &mut Stream) -> ZmExt2Mac {
        let m0 = Zm::rand(s);
        let m1 = Zm::rand(s);
        (m0, m1)
    }
    pub fn zm_ext2_enc(v: &[ZmExt2Mac]) -> Vec<u8> {
        let mut out = Vec::with_capacity(32 * v.len());
        for &((p0, q0), (p1, q1)) in v {
            out.extend_from_slice(&p0.to_le_bytes());
            out.extend_from_slice(&q0.to_le_bytes());
            out.extend_from_slice(&p1.to_le_bytes());
            out.extend_from_slice(&q1.to_le_bytes());
        }
        out
    }
    pub fn zm_ext2_dec(b: &[u8]) -> Result<Vec<ZmExt2Mac>, WireError> {
        if b.len() % 32 != 0 { return Err(WireError::InvalidLength); }
        b.chunks_exact(32)
            .map(|c| {
                let p0 = u64::from_le_bytes(c[0..8].try_into().unwrap());
                let q0 = u64::from_le_bytes(c[8..16].try_into().unwrap());
                let p1 = u64::from_le_bytes(c[16..24].try_into().unwrap());
                let q1 = u64::from_le_bytes(c[24..32].try_into().unwrap());
                if p0 >= P61 || q0 >= M61 || p1 >= P61 || q1 >= M61 {
                    return Err(WireError::UnreducedElement);
                }
                Ok(((p0, q0), (p1, q1)))
            })
            .collect()
    }
    pub fn zm_ext2_words(v: &[ZmExt2Mac], out: &mut Vec<u64>) {
        out.reserve(4 * v.len());
        for &((p0, q0), (p1, q1)) in v {
            out.push(p0);
            out.push(q0);
            out.push(p1);
            out.push(q1);
        }
    }
}

pub use ext2::ZmExt2Mac;

/// Ring arithmetic and the uniform sampler both holders of a stream draw identically.
pub trait Arith: Sized + 'static {
    type E: Copy + Default + PartialEq + std::fmt::Debug + Send + Sync;
    /// Deferred-reduction accumulator of up to 32 products ([`Arith::acc`], [`Arith::fold`]).
    type Acc: Copy + Default;
    const NAME: &'static str;
    fn add(a: Self::E, b: Self::E) -> Self::E;
    fn sub(a: Self::E, b: Self::E) -> Self::E;
    fn mul(a: Self::E, b: Self::E) -> Self::E;
    /// The residue(s) of an integer.
    fn from_i128(v: i128) -> Self::E;
    /// Uniform element (each plane bias `< 2^-67`). At [`Fp61`] this is `Stream::fp`.
    fn rand(s: &mut Stream) -> Self::E;
    fn acc(acc: Self::Acc, a: Self::E, b: Self::E) -> Self::Acc;
    fn fold(acc: Self::Acc) -> Self::E;
    fn zero() -> Self::E {
        Self::E::default()
    }
    fn neg(a: Self::E) -> Self::E {
        Self::sub(Self::zero(), a)
    }
    fn rands(s: &mut Stream, n: usize) -> Vec<Self::E> {
        (0..n).map(|_| Self::rand(s)).collect()
    }
    fn vadd(a: &[Self::E], b: &[Self::E]) -> Vec<Self::E> {
        a.iter().zip(b).map(|(&x, &y)| Self::add(x, y)).collect()
    }
    fn vsub(a: &[Self::E], b: &[Self::E]) -> Vec<Self::E> {
        a.iter().zip(b).map(|(&x, &y)| Self::sub(x, y)).collect()
    }
    fn vneg(a: &[Self::E]) -> Vec<Self::E> {
        a.iter().map(|&x| Self::neg(x)).collect()
    }
    /// Cache-tiled, register-blocked `x1 * a + x2 * b` (`m x k` times `k x n`, or `n x k` if `ytrans`).
    fn gemm2_fast(
        x1: &[Self::E],
        a: &[Self::E],
        x2: &[Self::E],
        b: &[Self::E],
        m: usize,
        k: usize,
        n: usize,
        ytrans: bool,
    ) -> Vec<Self::E> {
        let rows = crate::par::par_map(m, |i| {
            let mut acc = vec![Self::Acc::default(); n];
            let mut out = vec![Self::zero(); n];
            for t in 0..k {
                let (xv, x2v) = (x1[i * k + t], x2[i * k + t]);
                for j in 0..n {
                    let (av, bv) = if ytrans { (a[j * k + t], b[j * k + t]) } else { (a[t * n + j], b[t * n + j]) };
                    acc[j] = Self::acc(Self::acc(acc[j], xv, av), x2v, bv);
                }
                if t % 16 == 15 || t == k - 1 {
                    for j in 0..n {
                        out[j] = Self::add(out[j], Self::fold(acc[j]));
                        acc[j] = Self::Acc::default();
                    }
                }
            }
            out
        });
        rows.concat()
    }
    /// `s^T * m` (`1 x t` times `t x k`) with lazy accumulation.
    fn vec_mat_fast(s: &[Self::E], m: &[Self::E], t: usize, k: usize) -> Vec<Self::E> {
        let mut acc = vec![Self::Acc::default(); k];
        let mut out = vec![Self::zero(); k];
        for i in 0..t {
            for c in 0..k {
                acc[c] = Self::acc(acc[c], s[i], m[i * k + c]);
            }
            if i % 32 == 31 || i == t - 1 {
                for c in 0..k {
                    out[c] = Self::add(out[c], Self::fold(acc[c]));
                    acc[c] = Self::Acc::default();
                }
            }
        }
        out
    }
    /// Inner product `sum_i a[i] * b[i]` with lazy accumulation.
    fn dot_fast(a: &[Self::E], b: &[Self::E]) -> Self::E {
        let mut res = Self::zero();
        for c0 in (0..a.len()).step_by(32) {
            let acc = (c0..(c0 + 32).min(a.len())).fold(Self::Acc::default(), |acc, c| Self::acc(acc, a[c], b[c]));
            res = Self::add(res, Self::fold(acc));
        }
        res
    }
}

/// One plane: a prime field of 61-bit words.
pub trait Plane: Arith<E = u64, Acc = u128> {}

/// `F_p61`, `p61 = 2^61 - 2^54 + 1`.
pub struct Fp61;
/// `F_m61`, `m61 = 2^61 - 1` (plane `q` of [`Zm`]).
pub struct Fm61;
/// `Z_M = F_p61 x F_m61`, `M = p61 m61`.
pub struct Zm;

impl Arith for Fp61 {
    type E = u64;
    type Acc = u128;
    const NAME: &'static str = "fp61";
    #[inline]
    fn add(a: u64, b: u64) -> u64 {
        fp61_add(a, b)
    }
    #[inline]
    fn sub(a: u64, b: u64) -> u64 {
        fp61_sub(a, b)
    }
    #[inline]
    fn mul(a: u64, b: u64) -> u64 {
        fp61_mul(a, b)
    }
    fn from_i128(v: i128) -> u64 {
        fp_from_i128(v)
    }
    #[inline]
    fn rand(s: &mut Stream) -> u64 {
        s.fp()
    }
    #[inline]
    fn acc(acc: u128, a: u64, b: u64) -> u128 {
        acc.wrapping_add((a as u128).wrapping_mul(b as u128))
    }
    #[inline]
    fn fold(acc: u128) -> u64 {
        fp61_reduce128(acc)
    }
    fn gemm2_fast(x1: &[u64], a: &[u64], x2: &[u64], b: &[u64], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<u64> {
        super::gemm_m61::gemm2_fp61(x1, a, x2, b, m, k, n, ytrans)
    }
    fn vec_mat_fast(s: &[u64], m: &[u64], t: usize, k: usize) -> Vec<u64> {
        super::gemm_m61::vec_mat_fp61(s, m, t, k)
    }
    fn dot_fast(a: &[u64], b: &[u64]) -> u64 {
        super::gemm_m61::dot_fp61(a, b)
    }
}

impl Plane for Fp61 {
}

impl Arith for Fm61 {
    type E = u64;
    type Acc = u128;
    const NAME: &'static str = "m61";
    #[inline]
    fn add(a: u64, b: u64) -> u64 {
        m61_add(a, b)
    }
    #[inline]
    fn sub(a: u64, b: u64) -> u64 {
        m61_sub(a, b)
    }
    #[inline]
    fn mul(a: u64, b: u64) -> u64 {
        m61_mul(a, b)
    }
    fn from_i128(v: i128) -> u64 {
        m61_from_i128(v)
    }
    #[inline]
    fn rand(s: &mut Stream) -> u64 {
        m61_reduce128(s.u128())
    }
    #[inline]
    fn acc(acc: u128, a: u64, b: u64) -> u128 {
        acc.wrapping_add((a as u128).wrapping_mul(b as u128))
    }
    #[inline]
    fn fold(acc: u128) -> u64 {
        m61_reduce128(acc)
    }
    fn gemm2_fast(x1: &[u64], a: &[u64], x2: &[u64], b: &[u64], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<u64> {
        super::gemm_m61::gemm2_m61(x1, a, x2, b, m, k, n, ytrans)
    }
    fn vec_mat_fast(s: &[u64], m: &[u64], t: usize, k: usize) -> Vec<u64> {
        super::gemm_m61::vec_mat_m61(s, m, t, k)
    }
    fn dot_fast(a: &[u64], b: &[u64]) -> u64 {
        super::gemm_m61::dot_m61(a, b)
    }
}

impl Plane for Fm61 {
}

impl Arith for Zm {
    type E = (u64, u64);
    type Acc = (u128, u128);
    const NAME: &'static str = "zm";
    #[inline]
    fn add(a: (u64, u64), b: (u64, u64)) -> (u64, u64) {
        (fp61_add(a.0, b.0), m61_add(a.1, b.1))
    }
    #[inline]
    fn sub(a: (u64, u64), b: (u64, u64)) -> (u64, u64) {
        (fp61_sub(a.0, b.0), m61_sub(a.1, b.1))
    }
    #[inline]
    fn mul(a: (u64, u64), b: (u64, u64)) -> (u64, u64) {
        (fp61_mul(a.0, b.0), m61_mul(a.1, b.1))
    }
    fn from_i128(v: i128) -> (u64, u64) {
        (fp_from_i128(v), m61_from_i128(v))
    }
    /// Plane `p` then plane `q` from the same stream.
    #[inline]
    fn rand(s: &mut Stream) -> (u64, u64) {
        let p = s.fp();
        (p, m61_reduce128(s.u128()))
    }
    #[inline]
    fn acc(acc: (u128, u128), a: (u64, u64), b: (u64, u64)) -> (u128, u128) {
        (
            acc.0.wrapping_add((a.0 as u128).wrapping_mul(b.0 as u128)),
            acc.1.wrapping_add((a.1 as u128).wrapping_mul(b.1 as u128)),
        )
    }
    #[inline]
    fn fold(acc: (u128, u128)) -> (u64, u64) {
        (fp61_reduce128(acc.0), m61_reduce128(acc.1))
    }
    fn gemm2_fast(
        x1: &[(u64, u64)],
        a: &[(u64, u64)],
        x2: &[(u64, u64)],
        b: &[(u64, u64)],
        m: usize,
        k: usize,
        n: usize,
        ytrans: bool,
    ) -> Vec<(u64, u64)> {
        super::gemm_m61::gemm2_zm(x1, a, x2, b, m, k, n, ytrans)
    }
    fn vec_mat_fast(s: &[(u64, u64)], m: &[(u64, u64)], t: usize, k: usize) -> Vec<(u64, u64)> {
        let (sp, sq): (Vec<u64>, Vec<u64>) = s.iter().copied().unzip();
        let (mp, mq): (Vec<u64>, Vec<u64>) = m.iter().copied().unzip();
        let rp = super::gemm_m61::vec_mat_fp61(&sp, &mp, t, k);
        let rq = super::gemm_m61::vec_mat_m61(&sq, &mq, t, k);
        rp.into_iter().zip(rq).collect()
    }
    fn dot_fast(a: &[(u64, u64)], b: &[(u64, u64)]) -> (u64, u64) {
        let (ap, aq): (Vec<u64>, Vec<u64>) = a.iter().copied().unzip();
        let (bp, bq): (Vec<u64>, Vec<u64>) = b.iter().copied().unzip();
        (super::gemm_m61::dot_fp61(&ap, &bp), super::gemm_m61::dot_m61(&aq, &bq))
    }
}

/// The protocol-facing side of a ring: wire encoding, the MAC key, plane-wise linear maps, and the two operations whose
/// construction differs between the rings (the verified truncation and the opening of its output).
pub trait Ring: Arith {
    /// Bytes per element on the wire.
    const BYTES: usize;
    fn enc(v: &[Self::E]) -> Vec<u8>;
    /// Decode a received message. [`Zm`] aborts on a word that is not a reduced element of its plane (an honest sender
    /// only sends reduced words); [`Fp61`] decodes as today's `dec_u64`.
    fn dec(b: &[u8]) -> Result<Vec<Self::E>, WireError>;
    /// Append the words of `v` to a MAC-check stream.
    fn words(v: &[Self::E], out: &mut Vec<u64>);
    /// `Delta_i` (both planes' key parts at [`Zm`]); `p` must hold it (`i != p.id`).
    fn key_part(p: &Party, i: usize) -> Self::E;
    /// A linear map given per plane: `fp` on plane `p` (the whole element at [`Fp61`]), `fq` on plane `q`.
    fn lin(x: &[Self::E], fp: impl Fn(&[u64]) -> Vec<u64>, fq: impl Fn(&[u64]) -> Vec<u64>) -> Vec<Self::E>;
    /// Verified truncation `round(x / 2^s) + e` of `|x| < 2^vb` with first dealer `dealer`: [`Party::trunc_v`] at
    /// [`Fp61`] (`e in {-1, 0, 1}`, output pair-held by the dealer's evaluators, range check of the output), and
    /// [`Party::trunc_rns`] at [`Zm`] (`e in (-2, 2)`, output three-way, no range check).
    fn trunc(p: &mut Party, x: &Aw<Self>, vb: u32, s: u32, dealer: Option<usize>) -> Aw<Self>;
    /// [`Ring::trunc`] of consecutive segments with their own `(vb, s)` under one dealer: one opening round at [`Zm`]
    /// ([`Party::trunc_rns_segs`]); at [`Fp61`] the bit-dealt `trunc_v` has no segmented form, so each segment is its
    /// own call (one round per segment) and every output is pair-held by the dealer's evaluators.
    fn trunc_segs(p: &mut Party, x: &Aw<Self>, segs: &[TruncSeg], dealer: Option<usize>) -> Aw<Self>;
    /// MAC-checked opening between `d`'s evaluators of a value derived from a [`Ring::trunc`] output: at [`Fp61`] it is
    /// pair-held and [`Party::open_pair`] opens it; at [`Zm`] it is three-way and [`Party::open_any_r`] folds `d`'s
    /// shares in through padded hand-overs, in the same single round. `d` gets an empty vector.
    fn open_trunc(p: &mut Party, d: usize, w: &Aw<Self>, tclass: &str) -> Vec<Self::E>;
    /// A [`Ring::trunc`] output made pair-held by `d`'s evaluators, as the pair-held matrix work needs: already so at
    /// [`Fp61`] (returned unchanged, no message); at [`Zm`], `d` hands its shares over ([`Party::to_pair_r`]).
    fn pair_held(p: &mut Party, x: &Aw<Self>, d: usize) -> Aw<Self>;
    /// Single-unpack authenticated ternary GEMM: unpacks each row of `codes` ONCE across all value and MAC planes.
    fn ternary_gemm(codes: &linear::Codes, q: &[i128], n: usize, k: usize, x: &Aw<Self>, t: usize) -> Aw<Self>;
    /// Multithreaded cache-blocked matrix product `X (m x k) * Y` (`Y` is `k x n`, or `n x k` if `ytrans`).
    fn matmul_fast(x: &[Self::E], y: &[Self::E], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<Self::E>;
    /// Expand `len` replicated CNF PCG components `(own, prev)` from the symmetric pair-seeded stream PRG.
    fn pcg_take(pcg: &mut super::pcgcorr::Pcg, len: usize) -> (Vec<Self::E>, Vec<Self::E>);
}

impl Ring for Fp61 {
    const BYTES: usize = 8;
    fn enc(v: &[u64]) -> Vec<u8> {
        enc_u64(v)
    }
    fn dec(b: &[u8]) -> Result<Vec<u64>, WireError> {
        dec_u64(b)
    }
    fn words(v: &[u64], out: &mut Vec<u64>) {
        out.extend_from_slice(v);
    }
    fn key_part(p: &Party, i: usize) -> u64 {
        assert_ne!(i, p.id, "custodian {} does not hold Delta_{i}", p.id);
        p.dk[i]
    }
    fn lin(x: &[u64], fp: impl Fn(&[u64]) -> Vec<u64>, _fq: impl Fn(&[u64]) -> Vec<u64>) -> Vec<u64> {
        fp(x)
    }
    fn trunc(p: &mut Party, x: &Aw<Self>, vb: u32, s: u32, dealer: Option<usize>) -> Aw<Self> {
        p.trunc_v(&x.to_au(), vb, s, true, dealer).into()
    }
    fn trunc_segs(p: &mut Party, x: &Aw<Self>, segs: &[TruncSeg], dealer: Option<usize>) -> Aw<Self> {
        assert_eq!(segs.iter().map(|g| g.len).sum::<usize>(), x.len(), "trunc_segs: segments do not cover the input");
        let mut out = Aw::with_capacity(x.len());
        let mut at = 0;
        for g in segs {
            out.extend(&Self::trunc(p, &x.range(at..at + g.len), g.vb, g.s, dealer));
            at += g.len;
        }
        out
    }
    fn open_trunc(p: &mut Party, d: usize, w: &Aw<Self>, tclass: &str) -> Vec<u64> {
        p.open_pair(d, &w.to_au(), tclass)
    }
    fn pair_held(_p: &mut Party, x: &Aw<Self>, _d: usize) -> Aw<Self> {
        x.clone()
    }
    fn ternary_gemm(codes: &linear::Codes, q: &[i128], n: usize, k: usize, x: &Aw<Self>, t: usize) -> Aw<Self> {
        linear::gemm_fp61_aw(codes, q, n, k, x, t)
    }
    fn matmul_fast(x: &[u64], y: &[u64], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<u64> {
        linear::matmul_plane::<Fp61>(x, y, m, k, n, ytrans)
    }
    fn pcg_take(pcg: &mut super::pcgcorr::Pcg, len: usize) -> (Vec<u64>, Vec<u64>) {
        pcg.take_fp61(len)
    }
}

impl Ring for Zm {
    const BYTES: usize = 16;
    fn enc(v: &[(u64, u64)]) -> Vec<u8> {
        let mut out = Vec::with_capacity(16 * v.len());
        for &(p, q) in v {
            out.extend_from_slice(&p.to_le_bytes());
            out.extend_from_slice(&q.to_le_bytes());
        }
        out
    }
    fn dec(b: &[u8]) -> Result<Vec<(u64, u64)>, WireError> {
        if b.len() % 16 != 0 { return Err(WireError::InvalidLength); }
        b.chunks_exact(16)
            .map(|c| {
                let (p, q) = (u64::from_le_bytes(c[..8].try_into().unwrap()), u64::from_le_bytes(c[8..].try_into().unwrap()));
                if p >= P61 || q >= M61 {
                    return Err(WireError::UnreducedElement);
                }
                Ok((p, q))
            })
            .collect()
    }
    fn words(v: &[(u64, u64)], out: &mut Vec<u64>) {
        out.reserve(2 * v.len());
        for &(p, q) in v {
            out.push(p);
            out.push(q);
        }
    }
    fn key_part(p: &Party, i: usize) -> (u64, u64) {
        assert_ne!(i, p.id, "custodian {} does not hold Delta_{i}", p.id);
        (p.dk[i], p.dk_q[i])
    }
    fn lin(x: &[(u64, u64)], fp: impl Fn(&[u64]) -> Vec<u64>, fq: impl Fn(&[u64]) -> Vec<u64>) -> Vec<(u64, u64)> {
        let (p, q): (Vec<u64>, Vec<u64>) = x.iter().copied().unzip();
        let (yp, yq) = (fp(&p), fq(&q));
        assert_eq!(yp.len(), yq.len(), "a plane-wise linear map gave planes of different lengths");
        yp.into_iter().zip(yq).collect()
    }
    fn trunc(p: &mut Party, x: &Aw<Self>, vb: u32, s: u32, dealer: Option<usize>) -> Aw<Self> {
        (&p.trunc_rns(&x.to_au2(), vb, s, dealer)).into()
    }
    fn trunc_segs(p: &mut Party, x: &Aw<Self>, segs: &[TruncSeg], dealer: Option<usize>) -> Aw<Self> {
        (&p.trunc_rns_segs(&x.to_au2(), segs, dealer)).into()
    }
    fn open_trunc(p: &mut Party, d: usize, w: &Aw<Self>, tclass: &str) -> Vec<(u64, u64)> {
        let (z, mz) = p.open_any_r::<Zm>(d, w, tclass);
        if p.id != d {
            p.record_r::<Zm>(d, &z, &mz);
        }
        z
    }
    fn pair_held(p: &mut Party, x: &Aw<Self>, d: usize) -> Aw<Self> {
        p.to_pair_r::<Zm>(x, d)
    }
    fn ternary_gemm(codes: &linear::Codes, q: &[i128], n: usize, k: usize, x: &Aw<Self>, t: usize) -> Aw<Self> {
        linear::gemm_zm_aw(codes, q, n, k, x, t)
    }
    fn matmul_fast(x: &[(u64, u64)], y: &[(u64, u64)], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<(u64, u64)> {
        let (xp, xq): (Vec<u64>, Vec<u64>) = x.iter().copied().unzip();
        let (yp, yq): (Vec<u64>, Vec<u64>) = y.iter().copied().unzip();
        let rp = linear::matmul_plane::<Fp61>(&xp, &yp, m, k, n, ytrans);
        let rq = linear::matmul_plane::<Fm61>(&xq, &yq, m, k, n, ytrans);
        rp.into_iter().zip(rq).collect()
    }
    fn pcg_take(pcg: &mut super::pcgcorr::Pcg, len: usize) -> (Vec<(u64, u64)>, Vec<(u64, u64)>) {
        pcg.take_zm(len)
    }
}

/// Authenticated additive share over ring `R`: value shares `v` and MAC shares `m`, `sum_p m_p = Delta sum_p v_p`.
pub struct Aw<R: AuthRing> {
    pub v: Vec<R::E>,
    pub m: Vec<R::Mac>,
}

impl<R: AuthRing> Clone for Aw<R> {
    fn clone(&self) -> Self {
        Self { v: self.v.clone(), m: self.m.clone() }
    }
}

impl<R: AuthRing> Default for Aw<R> {
    fn default() -> Self {
        Self { v: Vec::new(), m: Vec::new() }
    }
}

impl<R: AuthRing> std::fmt::Debug for Aw<R> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Aw").field("ring", &R::NAME).field("v", &self.v).field("m", &self.m).finish()
    }
}

impl<R: AuthRing> Aw<R> {
    pub fn zeros(n: usize) -> Self {
        Self { v: vec![R::zero(); n], m: vec![R::mac_zero(); n] }
    }
    /// An empty wire with room for `n` elements.
    pub fn with_capacity(n: usize) -> Self {
        Self { v: Vec::with_capacity(n), m: Vec::with_capacity(n) }
    }
    /// The concatenation of `parts`, allocated once.
    pub fn concat<'a>(parts: impl IntoIterator<Item = &'a Self> + Clone) -> Self
    where
        R: 'a,
    {
        let mut out = Self::with_capacity(parts.clone().into_iter().map(Self::len).sum());
        for x in parts {
            out.extend(x);
        }
        out
    }
    /// Append elements `r` of `o`.
    pub fn extend_range(&mut self, o: &Self, r: std::ops::Range<usize>) {
        self.v.extend_from_slice(&o.v[r.clone()]);
        self.m.extend_from_slice(&o.m[r]);
    }
    pub fn len(&self) -> usize {
        self.v.len()
    }
    pub fn range(&self, r: std::ops::Range<usize>) -> Self {
        Self { v: self.v[r.clone()].to_vec(), m: self.m[r].to_vec() }
    }
    pub fn gather(&self, idx: &[usize]) -> Self {
        Self { v: idx.iter().map(|&i| self.v[i]).collect(), m: idx.iter().map(|&i| self.m[i]).collect() }
    }
    pub fn add(&self, o: &Self) -> Self {
        Self { v: R::vadd(&self.v, &o.v), m: R::mac_vadd(&self.m, &o.m) }
    }
    pub fn sub(&self, o: &Self) -> Self {
        Self { v: R::vsub(&self.v, &o.v), m: R::mac_vsub(&self.m, &o.m) }
    }
    pub fn scale(&self, c: R::E) -> Self {
        Self { v: self.v.iter().map(|&v| R::mul(v, c)).collect(), m: self.m.iter().map(|&m| R::mac_scale(c, m)).collect() }
    }
    pub fn neg(&self) -> Self {
        Self { v: R::vneg(&self.v), m: self.m.iter().copied().map(R::mac_neg).collect() }
    }
    pub fn extend(&mut self, o: &Self) {
        self.v.extend_from_slice(&o.v);
        self.m.extend_from_slice(&o.m);
    }
    pub fn is_zero(&self) -> bool {
        self.v.iter().all(|&x| x == R::zero()) && self.m.iter().all(|&m| m == R::mac_zero())
    }
}

impl<R: AuthRing> Aw<R> {
    /// The same plane-wise linear map on value and MAC shares ([`Ring::lin`]).
    pub fn lin(&self, fp: impl Fn(&[u64]) -> Vec<u64>, fq: impl Fn(&[u64]) -> Vec<u64>) -> Self {
        R::wire_lin(self, fp, fq)
    }
}

impl From<Au> for Aw<Fp61> {
    fn from(a: Au) -> Self {
        Self { v: a.v, m: a.m }
    }
}

impl From<Aw<Fp61>> for Au {
    fn from(a: Aw<Fp61>) -> Self {
        Au { v: a.v, m: a.m }
    }
}

impl Aw<Fp61> {
    pub fn to_au(&self) -> Au {
        Au { v: self.v.clone(), m: self.m.clone() }
    }
}

impl From<&Au2> for Aw<Zm> {
    fn from(a: &Au2) -> Self {
        assert_eq!(a.p.len(), a.q.len(), "two-plane wire with planes of different lengths");
        Self { v: a.p.v.iter().copied().zip(a.q.v.iter().copied()).collect(), m: a.p.m.iter().copied().zip(a.q.m.iter().copied()).collect() }
    }
}

impl Aw<Zm> {
    pub fn to_au2(&self) -> Au2 {
        let (pv, qv): (Vec<u64>, Vec<u64>) = self.v.iter().copied().unzip();
        let (pm, qm): (Vec<u64>, Vec<u64>) = self.m.iter().copied().unzip();
        Au2 { p: Au { v: pv, m: pm }, q: Au { v: qv, m: qm } }
    }
}

/// `Z_M = F_p61 x F_m61` with `Ext2(p61) x Ext2(m61)` SPDZ MAC authentication (`>= 121.97`-bit active security
/// against single-plane zero-divisor deviations `(0, delta_m)` and `(delta_p, 0)`). Base-ring wire payloads remain
/// `16 B/elem` (identical to [`Zm`]).
pub struct ZmExt2;

impl Arith for ZmExt2 {
    type E = (u64, u64);
    type Acc = (u128, u128);
    const NAME: &'static str = "zm_ext2";
    #[inline]
    fn add(a: (u64, u64), b: (u64, u64)) -> (u64, u64) {
        Zm::add(a, b)
    }
    #[inline]
    fn sub(a: (u64, u64), b: (u64, u64)) -> (u64, u64) {
        Zm::sub(a, b)
    }
    #[inline]
    fn mul(a: (u64, u64), b: (u64, u64)) -> (u64, u64) {
        Zm::mul(a, b)
    }
    fn from_i128(v: i128) -> (u64, u64) {
        Zm::from_i128(v)
    }
    #[inline]
    fn rand(s: &mut Stream) -> (u64, u64) {
        Zm::rand(s)
    }
    #[inline]
    fn acc(acc: (u128, u128), a: (u64, u64), b: (u64, u64)) -> (u128, u128) {
        Zm::acc(acc, a, b)
    }
    #[inline]
    fn fold(acc: (u128, u128)) -> (u64, u64) {
        Zm::fold(acc)
    }
    fn gemm2_fast(
        x1: &[(u64, u64)],
        a: &[(u64, u64)],
        x2: &[(u64, u64)],
        b: &[(u64, u64)],
        m: usize,
        k: usize,
        n: usize,
        ytrans: bool,
    ) -> Vec<(u64, u64)> {
        Zm::gemm2_fast(x1, a, x2, b, m, k, n, ytrans)
    }
    fn vec_mat_fast(s: &[(u64, u64)], m: &[(u64, u64)], t: usize, k: usize) -> Vec<(u64, u64)> {
        Zm::vec_mat_fast(s, m, t, k)
    }
    fn dot_fast(a: &[(u64, u64)], b: &[(u64, u64)]) -> (u64, u64) {
        Zm::dot_fast(a, b)
    }
}

/// Authenticated additive share over `Zm = F_p61 x F_m61` with `Ext2(p61) x Ext2(m61)` MACs:
/// `v` holds 16-byte base-ring shares `(v_p, v_q)`, and `m` holds `Ext2` MAC shares `((m_p0, m_q0), (m_p1, m_q1))`.
pub type AwExt2 = Aw<ZmExt2>;

impl Aw<ZmExt2> {
    pub fn to_au2_ext(&self) -> Au2Ext {
        let n = self.v.len();
        let (mut pv, mut qv, mut pm0, mut qm0, mut pm1, mut qm1) =
            (Vec::with_capacity(n), Vec::with_capacity(n), Vec::with_capacity(n), Vec::with_capacity(n), Vec::with_capacity(n), Vec::with_capacity(n));
        for (&(vp, vq), &((mp0, mq0), (mp1, mq1))) in self.v.iter().zip(&self.m) {
            pv.push(vp);
            qv.push(vq);
            pm0.push(mp0);
            qm0.push(mq0);
            pm1.push(mp1);
            qm1.push(mq1);
        }
        Au2Ext { p: Au { v: pv, m: pm0 }, q: Au { v: qv, m: qm0 }, p_m1: pm1, q_m1: qm1 }
    }
}

impl From<&Au2Ext> for AwExt2 {
    fn from(a: &Au2Ext) -> Self {
        let n = a.len();
        let mut v = Vec::with_capacity(n);
        let mut m = Vec::with_capacity(n);
        for i in 0..n {
            v.push((a.p.v[i], a.q.v[i]));
            m.push(((a.p.m[i], a.q.m[i]), (a.p_m1[i], a.q_m1[i])));
        }
        Self { v, m }
    }
}

/// Authenticated ring interface unifying single-field `Fp61`, legacy `Zm`, and `Ext2(p61) x Ext2(m61)` [`ZmExt2`]:
/// wire values live in `Self::E` (`BYTES`), while MAC shares live in `Self::Mac` (`MAC_BYTES`) with base-ring scalar
/// action [`AuthRing::mac_scale`]. Every protocol primitive in [`super::ringmpc`] is written once against `AuthRing`.
pub trait AuthRing: Arith {
    const BYTES: usize;
    const MAC_BYTES: usize;
    const IS_TWO_PLANE: bool;
    type Mac: Copy + Default + PartialEq + std::fmt::Debug + Send + Sync + 'static;

    fn wire_new(v: Vec<Self::E>, m: Vec<Self::Mac>) -> Aw<Self>;
    fn wire_zeros(n: usize) -> Aw<Self>;
    fn wire_len(w: &Aw<Self>) -> usize;
    fn wire_v(w: &Aw<Self>) -> &[Self::E];
    fn wire_m(w: &Aw<Self>) -> &[Self::Mac];
    fn wire_v_mut(w: &mut Aw<Self>) -> &mut Vec<Self::E>;
    fn wire_m_mut(w: &mut Aw<Self>) -> &mut Vec<Self::Mac>;
    fn wire_range(w: &Aw<Self>, r: std::ops::Range<usize>) -> Aw<Self>;
    fn wire_gather(w: &Aw<Self>, idx: &[usize]) -> Aw<Self>;
    fn wire_add(a: &Aw<Self>, b: &Aw<Self>) -> Aw<Self>;
    fn wire_sub(a: &Aw<Self>, b: &Aw<Self>) -> Aw<Self>;
    fn wire_neg(a: &Aw<Self>) -> Aw<Self>;
    fn wire_extend(a: &mut Aw<Self>, b: &Aw<Self>);
    fn wire_is_zero(a: &Aw<Self>) -> bool;
    fn wire_lin(a: &Aw<Self>, fp: impl Fn(&[u64]) -> Vec<u64>, fq: impl Fn(&[u64]) -> Vec<u64>) -> Aw<Self>;

    fn enc(v: &[Self::E]) -> Vec<u8>;
    fn dec(b: &[u8]) -> Result<Vec<Self::E>, WireError>;
    fn words(v: &[Self::E], out: &mut Vec<u64>);

    fn mac_zero() -> Self::Mac {
        Self::Mac::default()
    }
    fn mac_add(a: Self::Mac, b: Self::Mac) -> Self::Mac;
    fn mac_sub(a: Self::Mac, b: Self::Mac) -> Self::Mac;
    fn mac_neg(a: Self::Mac) -> Self::Mac;
    fn mac_scale(scalar: Self::E, mac: Self::Mac) -> Self::Mac;
    fn mac_vadd(a: &[Self::Mac], b: &[Self::Mac]) -> Vec<Self::Mac> {
        a.iter().zip(b).map(|(&x, &y)| Self::mac_add(x, y)).collect()
    }
    fn mac_vsub(a: &[Self::Mac], b: &[Self::Mac]) -> Vec<Self::Mac> {
        a.iter().zip(b).map(|(&x, &y)| Self::mac_sub(x, y)).collect()
    }
    fn mac_enc(v: &[Self::Mac]) -> Vec<u8>;
    fn mac_dec(b: &[u8]) -> Result<Vec<Self::Mac>, WireError>;
    fn mac_rands(s: &mut Stream, n: usize) -> Vec<Self::Mac>;
    fn mac_words(v: &[Self::Mac], out: &mut Vec<u64>);
    fn key_mac(p: &Party, i: usize) -> Self::Mac;

    fn trunc_w(p: &mut Party, x: &Aw<Self>, vb: u32, s: u32, dealer: Option<usize>) -> Aw<Self>;
    /// [`Ring::trunc_segs`]: consecutive segments with their own `(vb, s)`, one opening round on the two-plane rings.
    fn trunc_segs_w(p: &mut Party, x: &Aw<Self>, segs: &[TruncSeg], dealer: Option<usize>) -> Aw<Self>;
    fn open_trunc_w(p: &mut Party, d: usize, w: &Aw<Self>, tclass: &str) -> Vec<Self::E>;
    fn pair_held_w(p: &mut Party, x: &Aw<Self>, d: usize) -> Aw<Self>;
    fn ternary_gemm_w(codes: &linear::Codes, q: &[i128], n: usize, k: usize, x: &Aw<Self>, t: usize) -> Aw<Self>;
    fn matmul_fast_w(x: &[Self::E], y: &[Self::E], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<Self::E>;
    fn mac_matmul_right(x: &[Self::E], my: &[Self::Mac], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<Self::Mac>;
    fn mac_matmul_left(mx: &[Self::Mac], y: &[Self::E], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<Self::Mac>;
    /// Split MAC shares into 1 (scalar MAC) or 2 (`Ext2` MAC) base-ring coordinate vectors without byte encoding.
    fn mac_split_coords(m: &[Self::Mac]) -> (Vec<Self::E>, Option<Vec<Self::E>>);
    /// Recombine 1 or 2 base-ring coordinate vectors into MAC shares without byte decoding.
    fn mac_join_coords(c0: Vec<Self::E>, c1: Option<Vec<Self::E>>) -> Vec<Self::Mac>;
    fn pcg_take_w(pcg: &mut super::pcgcorr::Pcg, len: usize) -> (Vec<Self::E>, Vec<Self::E>);
}

impl<R: Ring> AuthRing for R {
    const BYTES: usize = <R as Ring>::BYTES;
    const MAC_BYTES: usize = <R as Ring>::BYTES;
    const IS_TWO_PLANE: bool = <R as Ring>::BYTES == 16;
    type Mac = R::E;

    fn wire_new(v: Vec<Self::E>, m: Vec<Self::Mac>) -> Aw<R> {
        Aw { v, m }
    }
    fn wire_zeros(n: usize) -> Aw<R> {
        Aw::zeros(n)
    }
    fn wire_len(w: &Aw<R>) -> usize {
        w.len()
    }
    fn wire_v(w: &Aw<R>) -> &[Self::E] {
        &w.v
    }
    fn wire_m(w: &Aw<R>) -> &[Self::Mac] {
        &w.m
    }
    fn wire_v_mut(w: &mut Aw<R>) -> &mut Vec<Self::E> {
        &mut w.v
    }
    fn wire_m_mut(w: &mut Aw<R>) -> &mut Vec<Self::Mac> {
        &mut w.m
    }
    fn wire_range(w: &Aw<R>, r: std::ops::Range<usize>) -> Aw<R> {
        w.range(r)
    }
    fn wire_gather(w: &Aw<R>, idx: &[usize]) -> Aw<R> {
        w.gather(idx)
    }
    fn wire_add(a: &Aw<R>, b: &Aw<R>) -> Aw<R> {
        a.add(b)
    }
    fn wire_sub(a: &Aw<R>, b: &Aw<R>) -> Aw<R> {
        a.sub(b)
    }
    fn wire_neg(a: &Aw<R>) -> Aw<R> {
        a.neg()
    }
    fn wire_extend(a: &mut Aw<R>, b: &Aw<R>) {
        a.extend(b);
    }
    fn wire_is_zero(a: &Aw<R>) -> bool {
        a.is_zero()
    }
    fn wire_lin(a: &Aw<R>, fp: impl Fn(&[u64]) -> Vec<u64>, fq: impl Fn(&[u64]) -> Vec<u64>) -> Aw<R> {
        Aw { v: R::lin(&a.v, &fp, &fq), m: R::lin(&a.m, &fp, &fq) }
    }
    fn enc(v: &[Self::E]) -> Vec<u8> {
        <R as Ring>::enc(v)
    }
    fn dec(b: &[u8]) -> Result<Vec<Self::E>, WireError> {
        <R as Ring>::dec(b)
    }
    fn words(v: &[Self::E], out: &mut Vec<u64>) {
        <R as Ring>::words(v, out)
    }
    #[inline]
    fn mac_add(a: Self::Mac, b: Self::Mac) -> Self::Mac {
        R::add(a, b)
    }
    #[inline]
    fn mac_sub(a: Self::Mac, b: Self::Mac) -> Self::Mac {
        R::sub(a, b)
    }
    #[inline]
    fn mac_neg(a: Self::Mac) -> Self::Mac {
        R::neg(a)
    }
    #[inline]
    fn mac_scale(scalar: Self::E, mac: Self::Mac) -> Self::Mac {
        R::mul(scalar, mac)
    }
    fn mac_enc(v: &[Self::Mac]) -> Vec<u8> {
        <R as Ring>::enc(v)
    }
    fn mac_dec(b: &[u8]) -> Result<Vec<Self::Mac>, WireError> {
        <R as Ring>::dec(b)
    }
    fn mac_rands(s: &mut Stream, n: usize) -> Vec<Self::Mac> {
        R::rands(s, n)
    }
    fn mac_words(v: &[Self::Mac], out: &mut Vec<u64>) {
        <R as Ring>::words(v, out)
    }
    fn key_mac(p: &Party, i: usize) -> Self::Mac {
        <R as Ring>::key_part(p, i)
    }
    fn trunc_w(p: &mut Party, x: &Aw<R>, vb: u32, s: u32, dealer: Option<usize>) -> Aw<R> {
        <R as Ring>::trunc(p, x, vb, s, dealer)
    }
    fn trunc_segs_w(p: &mut Party, x: &Aw<R>, segs: &[TruncSeg], dealer: Option<usize>) -> Aw<R> {
        <R as Ring>::trunc_segs(p, x, segs, dealer)
    }
    fn open_trunc_w(p: &mut Party, d: usize, w: &Aw<R>, tclass: &str) -> Vec<Self::E> {
        <R as Ring>::open_trunc(p, d, w, tclass)
    }
    fn pair_held_w(p: &mut Party, x: &Aw<R>, d: usize) -> Aw<R> {
        <R as Ring>::pair_held(p, x, d)
    }
    fn ternary_gemm_w(codes: &linear::Codes, q: &[i128], n: usize, k: usize, x: &Aw<R>, t: usize) -> Aw<R> {
        <R as Ring>::ternary_gemm(codes, q, n, k, x, t)
    }
    fn matmul_fast_w(x: &[Self::E], y: &[Self::E], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<Self::E> {
        <R as Ring>::matmul_fast(x, y, m, k, n, ytrans)
    }
    fn mac_matmul_right(x: &[Self::E], my: &[Self::Mac], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<Self::Mac> {
        <R as Ring>::matmul_fast(x, my, m, k, n, ytrans)
    }
    fn mac_matmul_left(mx: &[Self::Mac], y: &[Self::E], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<Self::Mac> {
        <R as Ring>::matmul_fast(mx, y, m, k, n, ytrans)
    }
    fn mac_split_coords(m: &[Self::Mac]) -> (Vec<Self::E>, Option<Vec<Self::E>>) {
        (m.to_vec(), None)
    }
    fn mac_join_coords(c0: Vec<Self::E>, _c1: Option<Vec<Self::E>>) -> Vec<Self::Mac> {
        c0
    }
    fn pcg_take_w(pcg: &mut super::pcgcorr::Pcg, len: usize) -> (Vec<Self::E>, Vec<Self::E>) {
        <R as Ring>::pcg_take(pcg, len)
    }
}

impl AuthRing for ZmExt2 {
    const BYTES: usize = 16;
    const MAC_BYTES: usize = 32;
    const IS_TWO_PLANE: bool = true;
    type Mac = ZmExt2Mac;

    fn wire_new(v: Vec<(u64, u64)>, m: Vec<ZmExt2Mac>) -> AwExt2 {
        AwExt2 { v, m }
    }
    fn wire_zeros(n: usize) -> AwExt2 {
        AwExt2::zeros(n)
    }
    fn wire_len(w: &AwExt2) -> usize {
        w.len()
    }
    fn wire_v(w: &AwExt2) -> &[(u64, u64)] {
        &w.v
    }
    fn wire_m(w: &AwExt2) -> &[ZmExt2Mac] {
        &w.m
    }
    fn wire_v_mut(w: &mut AwExt2) -> &mut Vec<(u64, u64)> {
        &mut w.v
    }
    fn wire_m_mut(w: &mut AwExt2) -> &mut Vec<ZmExt2Mac> {
        &mut w.m
    }
    fn wire_range(w: &AwExt2, r: std::ops::Range<usize>) -> AwExt2 {
        w.range(r)
    }
    fn wire_gather(w: &AwExt2, idx: &[usize]) -> AwExt2 {
        w.gather(idx)
    }
    fn wire_add(a: &AwExt2, b: &AwExt2) -> AwExt2 {
        a.add(b)
    }
    fn wire_sub(a: &AwExt2, b: &AwExt2) -> AwExt2 {
        a.sub(b)
    }
    fn wire_neg(a: &AwExt2) -> AwExt2 {
        a.neg()
    }
    fn wire_extend(a: &mut AwExt2, b: &AwExt2) {
        a.extend(b);
    }
    fn wire_is_zero(a: &AwExt2) -> bool {
        a.is_zero()
    }
    fn wire_lin(a: &AwExt2, fp: impl Fn(&[u64]) -> Vec<u64>, fq: impl Fn(&[u64]) -> Vec<u64>) -> AwExt2 {
        let n = a.v.len();
        let (mut vp, mut vq) = (Vec::with_capacity(n), Vec::with_capacity(n));
        for &(p, q) in &a.v {
            vp.push(p);
            vq.push(q);
        }
        let (vp, vq) = (fp(&vp), fq(&vq));
        let v: Vec<(u64, u64)> = vp.into_iter().zip(vq).collect();

        let (mut m0p, mut m0q, mut m1p, mut m1q) = (
            Vec::with_capacity(n),
            Vec::with_capacity(n),
            Vec::with_capacity(n),
            Vec::with_capacity(n),
        );
        for &((p0, q0), (p1, q1)) in &a.m {
            m0p.push(p0);
            m0q.push(q0);
            m1p.push(p1);
            m1q.push(q1);
        }
        let (r0p, r0q, r1p, r1q) = (fp(&m0p), fq(&m0q), fp(&m1p), fq(&m1q));
        let out_n = r0p.len();
        let mut m = Vec::with_capacity(out_n);
        for i in 0..out_n {
            m.push(((r0p[i], r0q[i]), (r1p[i], r1q[i])));
        }
        Aw { v, m }
    }
    fn enc(v: &[(u64, u64)]) -> Vec<u8> {
        <Zm as Ring>::enc(v)
    }
    fn dec(b: &[u8]) -> Result<Vec<(u64, u64)>, WireError> {
        <Zm as Ring>::dec(b)
    }
    fn words(v: &[(u64, u64)], out: &mut Vec<u64>) {
        <Zm as Ring>::words(v, out)
    }
    #[inline]
    fn mac_add(a: ZmExt2Mac, b: ZmExt2Mac) -> ZmExt2Mac {
        ext2::zm_ext2_add(a, b)
    }
    #[inline]
    fn mac_sub(a: ZmExt2Mac, b: ZmExt2Mac) -> ZmExt2Mac {
        ext2::zm_ext2_sub(a, b)
    }
    #[inline]
    fn mac_neg(a: ZmExt2Mac) -> ZmExt2Mac {
        ext2::zm_ext2_neg(a)
    }
    #[inline]
    fn mac_scale(scalar: (u64, u64), mac: ZmExt2Mac) -> ZmExt2Mac {
        ext2::zm_ext2_scale(scalar, mac)
    }
    fn mac_enc(v: &[ZmExt2Mac]) -> Vec<u8> {
        ext2::zm_ext2_enc(v)
    }
    fn mac_dec(b: &[u8]) -> Result<Vec<ZmExt2Mac>, WireError> {
        ext2::zm_ext2_dec(b)
    }
    fn mac_rands(s: &mut Stream, n: usize) -> Vec<ZmExt2Mac> {
        (0..n).map(|_| ext2::zm_ext2_rand(s)).collect()
    }
    fn mac_words(v: &[ZmExt2Mac], out: &mut Vec<u64>) {
        ext2::zm_ext2_words(v, out)
    }
    fn key_mac(p: &Party, i: usize) -> ZmExt2Mac {
        assert_ne!(i, p.id, "custodian {} does not hold Delta_{i}", p.id);
        ((p.dk[i], p.dk_q[i]), (p.dk1[i], p.dk1_q[i]))
    }
    fn trunc_w(p: &mut Party, x: &AwExt2, vb: u32, s: u32, dealer: Option<usize>) -> AwExt2 {
        (&p.trunc_rns_ext2(&x.to_au2_ext(), vb, s, dealer)).into()
    }
    fn trunc_segs_w(p: &mut Party, x: &AwExt2, segs: &[TruncSeg], dealer: Option<usize>) -> AwExt2 {
        (&p.trunc_rns_ext2_segs(&x.to_au2_ext(), segs, dealer)).into()
    }
    fn open_trunc_w(p: &mut Party, d: usize, w: &AwExt2, tclass: &str) -> Vec<(u64, u64)> {
        let (z, mz) = p.open_any_a::<ZmExt2>(d, w, tclass);
        if p.id != d {
            p.record_a::<ZmExt2>(d, &z, &mz);
        }
        z
    }
    fn pair_held_w(p: &mut Party, x: &AwExt2, d: usize) -> AwExt2 {
        p.to_pair_a::<ZmExt2>(x, d)
    }
    fn ternary_gemm_w(codes: &linear::Codes, q: &[i128], n: usize, k: usize, x: &AwExt2, t: usize) -> AwExt2 {
        linear::gemm_zm_ext2_aw(codes, q, n, k, x, t)
    }
    fn matmul_fast_w(x: &[(u64, u64)], y: &[(u64, u64)], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<(u64, u64)> {
        <Zm as Ring>::matmul_fast(x, y, m, k, n, ytrans)
    }
    fn mac_matmul_right(x: &[(u64, u64)], my: &[ZmExt2Mac], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<ZmExt2Mac> {
        let (mut xp, mut xq) = (Vec::with_capacity(x.len()), Vec::with_capacity(x.len()));
        for &(p, q) in x {
            xp.push(p);
            xq.push(q);
        }
        let (mut y0p, mut y0q, mut y1p, mut y1q) = (
            Vec::with_capacity(my.len()),
            Vec::with_capacity(my.len()),
            Vec::with_capacity(my.len()),
            Vec::with_capacity(my.len()),
        );
        for &((p0, q0), (p1, q1)) in my {
            y0p.push(p0);
            y0q.push(q0);
            y1p.push(p1);
            y1q.push(q1);
        }
        let r0p = linear::matmul_plane::<Fp61>(&xp, &y0p, m, k, n, ytrans);
        let r0q = linear::matmul_plane::<Fm61>(&xq, &y0q, m, k, n, ytrans);
        let r1p = linear::matmul_plane::<Fp61>(&xp, &y1p, m, k, n, ytrans);
        let r1q = linear::matmul_plane::<Fm61>(&xq, &y1q, m, k, n, ytrans);
        let out_n = r0p.len();
        let mut out = Vec::with_capacity(out_n);
        for i in 0..out_n {
            out.push(((r0p[i], r0q[i]), (r1p[i], r1q[i])));
        }
        out
    }
    fn mac_matmul_left(mx: &[ZmExt2Mac], y: &[(u64, u64)], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<ZmExt2Mac> {
        let (mut x0p, mut x0q, mut x1p, mut x1q) = (
            Vec::with_capacity(mx.len()),
            Vec::with_capacity(mx.len()),
            Vec::with_capacity(mx.len()),
            Vec::with_capacity(mx.len()),
        );
        for &((p0, q0), (p1, q1)) in mx {
            x0p.push(p0);
            x0q.push(q0);
            x1p.push(p1);
            x1q.push(q1);
        }
        let (mut yp, mut yq) = (Vec::with_capacity(y.len()), Vec::with_capacity(y.len()));
        for &(p, q) in y {
            yp.push(p);
            yq.push(q);
        }
        let r0p = linear::matmul_plane::<Fp61>(&x0p, &yp, m, k, n, ytrans);
        let r0q = linear::matmul_plane::<Fm61>(&x0q, &yq, m, k, n, ytrans);
        let r1p = linear::matmul_plane::<Fp61>(&x1p, &yp, m, k, n, ytrans);
        let r1q = linear::matmul_plane::<Fm61>(&x1q, &yq, m, k, n, ytrans);
        let out_n = r0p.len();
        let mut out = Vec::with_capacity(out_n);
        for i in 0..out_n {
            out.push(((r0p[i], r0q[i]), (r1p[i], r1q[i])));
        }
        out
    }
    fn mac_split_coords(m: &[ZmExt2Mac]) -> (Vec<(u64, u64)>, Option<Vec<(u64, u64)>>) {
        let mut c0 = Vec::with_capacity(m.len());
        let mut c1 = Vec::with_capacity(m.len());
        for &(a, b) in m {
            c0.push(a);
            c1.push(b);
        }
        (c0, Some(c1))
    }
    fn mac_join_coords(c0: Vec<(u64, u64)>, c1: Option<Vec<(u64, u64)>>) -> Vec<ZmExt2Mac> {
        let c1 = c1.expect("ZmExt2 MAC requires both extension coordinates");
        debug_assert_eq!(c0.len(), c1.len());
        c0.into_iter().zip(c1).collect()
    }
    fn pcg_take_w(pcg: &mut super::pcgcorr::Pcg, len: usize) -> (Vec<(u64, u64)>, Vec<(u64, u64)>) {
        <Zm as Ring>::pcg_take(pcg, len)
    }
}

/// Plane-generic linear helpers of the Mode A block (`layer.rs`), each the same arithmetic as its `Fp61` original at
/// `F = Fp61`.
pub mod linear {
    use super::*;
    /// Quantization scale group size (`g128`).
    pub const GROUP: usize = 128;

    /// [`dark_pouw::bonsai_ternary_pouw::signed_fwht_fp61`] over the plane `F`: `x <- H_block (signs * x)` per block.
    /// Uses fused radix-4 butterflies to halve cache traffic (exact bit-for-bit match to radix-2).
    pub fn signed_fwht<F: Plane>(x: &mut [u64], signs: &[i8], block: usize) {
        assert!(block.is_power_of_two() && x.len() % block == 0 && signs.len() == x.len());
        for (v, &s) in x.iter_mut().zip(signs) {
            if s < 0 {
                *v = F::neg(*v);
            }
        }
        for blk in x.chunks_exact_mut(block) {
            let mut h = 1usize;
            while h * 4 <= block {
                let h2 = 2 * h;
                let h3 = 3 * h;
                let step = 4 * h;
                let mut base = 0;
                while base < block {
                    for i in base..base + h {
                        let x0 = blk[i];
                        let x1 = blk[i + h];
                        let x2 = blk[i + h2];
                        let x3 = blk[i + h3];
                        let a0 = F::add(x0, x1);
                        let a1 = F::sub(x0, x1);
                        let a2 = F::add(x2, x3);
                        let a3 = F::sub(x2, x3);
                        blk[i] = F::add(a0, a2);
                        blk[i + h] = F::add(a1, a3);
                        blk[i + h2] = F::sub(a0, a2);
                        blk[i + h3] = F::sub(a1, a3);
                    }
                    base += step;
                }
                h = step;
            }
            if h < block {
                let mut base = 0;
                while base < block {
                    for i in base..base + h {
                        let (a, b) = (blk[i], blk[i + h]);
                        blk[i] = F::add(a, b);
                        blk[i + h] = F::sub(a, b);
                    }
                    base += 2 * h;
                }
            }
        }
    }

    /// `layer::rotate` over the plane `F`.
    pub fn rotate<F: Plane>(x: &[u64], t: usize, signs: &[i8], block: usize) -> Vec<u64> {
        let k = signs.len();
        let mut y = x.to_vec();
        for r in 0..t {
            signed_fwht::<F>(&mut y[r * k..(r + 1) * k], signs, block);
        }
        y
    }

    /// Ternary codes of an `n x k` projection, row-major: one byte per code, or packed two bits per code (the MLX
    /// layout, 16 codes per word, field `c + 1`), a quarter of the memory, for the full model's 64 layers held by every
    /// custodian process.
    pub enum Codes {
        I8(Vec<i8>),
        Packed(Vec<u32>),
    }

    impl Codes {
        /// Pack `{-1, 0, 1}` codes (`k` per row, a multiple of 16).
        pub fn pack(c: &[i8]) -> Self {
            assert_eq!(c.len() % 16, 0);
            Codes::Packed(
                c.chunks_exact(16)
                    .map(|ch| {
                        ch.iter().enumerate().fold(0u32, |w, (l, &v)| {
                            assert!((-1..=1).contains(&v), "code {v} is not ternary");
                            w | (((v + 1) as u32) << (2 * l))
                        })
                    })
                    .collect(),
            )
        }
        /// Number of codes (`k` codes per row).
        pub fn len(&self, k: usize) -> usize {
            match self {
                Codes::I8(c) => c.len(),
                Codes::Packed(w) => {
                    let _ = k;
                    16 * w.len()
                }
            }
        }
        /// Row `j`'s `k` codes into `out` (as `i8`, or widened, e.g. to the `i32` lanes of the ternary GEMM).
        #[inline]
        pub fn row<T: From<i8>>(&self, j: usize, k: usize, out: &mut [T]) {
            match self {
                Codes::I8(c) => {
                    for (o, &v) in out.iter_mut().zip(&c[j * k..(j + 1) * k]) {
                        *o = T::from(v);
                    }
                }
                Codes::Packed(w) => unpack_packed_row(w, j, k, out),
            }
        }
    }

    /// `IntProj::gemm` over the plane `F`: `codes` (`n x k`, ternary), integer group scales `q` (`n x k / GROUP`).
    /// Dispatches through the 4x15-bit signed-limb SIMD (`AVX-512 BW` / `AVX2` / `AArch64 ASIMD`) kernel (`S = 1`).
    pub fn gemm<F: Plane>(codes: &Codes, q: &[i128], n: usize, k: usize, x: &[u64], t: usize) -> Vec<u64> {
        assert_eq!(x.len(), t * k);
        assert_eq!(codes.len(k), n * k);
        let xs: Vec<[u64; 1]> = x.iter().map(|&v| [v]).collect();
        let y = if F::NAME == "m61" {
            gemm_streams::<1, 0b1>(q, n, k, &xs, t, CodeSource::from_codes(codes))
        } else {
            gemm_streams::<1, 0b0>(q, n, k, &xs, t, CodeSource::from_codes(codes))
        };
        y.into_iter().map(|o| o[0]).collect()
    }

    /// Single-plane `Fp61` ternary GEMM taking pre-reduced `u64` group scales (`n * (k / GROUP)`).
    pub fn gemm_fp61_u64_scales(codes: &Codes, qp: &[u64], n: usize, k: usize, x: &[u64], t: usize) -> Vec<u64> {
        assert_eq!(x.len(), t * k);
        assert_eq!(codes.len(k), n * k);
        let xs: Vec<[u64; 1]> = x.iter().map(|&v| [v]).collect();
        let y = gemm_streams_with_scales::<1, 0b0>(qp, &[], n, k, &xs, t, CodeSource::from_codes(codes));
        y.into_iter().map(|o| o[0]).collect()
    }

    /// Zero-clone `Fp61` ternary GEMM over borrowed `i8` codes and pre-reduced `u64` group scales.
    pub fn gemm_fp61_i8_u64_scales(codes: &[i8], qp: &[u64], n: usize, k: usize, x: &[u64], t: usize) -> Vec<u64> {
        assert_eq!(x.len(), t * k);
        assert_eq!(codes.len(), n * k);
        let xs: Vec<[u64; 1]> = x.iter().map(|&v| [v]).collect();
        let y = gemm_streams_with_scales::<1, 0b0>(qp, &[], n, k, &xs, t, CodeSource::I8(codes));
        y.into_iter().map(|o| o[0]).collect()
    }

    /// Single-plane `Fm61` (`M61 = 2^61 - 1`) ternary GEMM taking pre-reduced `u64` group scales (`n * (k / GROUP)`).
    pub fn gemm_m61_u64_scales(codes: &Codes, qq: &[u64], n: usize, k: usize, x: &[u64], t: usize) -> Vec<u64> {
        assert_eq!(x.len(), t * k);
        assert_eq!(codes.len(k), n * k);
        let xs: Vec<[u64; 1]> = x.iter().map(|&v| [v]).collect();
        let y = gemm_streams_with_scales::<1, 0b1>(&[], qq, n, k, &xs, t, CodeSource::from_codes(codes));
        y.into_iter().map(|o| o[0]).collect()
    }

    /// `layer::dense` over the plane `F`: integer weights `w` (`rows x cols`), exact `i128` accumulation.
    pub fn dense<F: Plane>(x: &[u64], t: usize, w: &[i64], rows: usize, cols: usize) -> Vec<u64> {
        let mut y = vec![0u64; t * rows];
        for r in 0..t {
            for o in 0..rows {
                let mut acc: i128 = 0;
                for c in 0..cols {
                    acc = acc.wrapping_add((w[o * cols + c] as i128).wrapping_mul(x[r * cols + c] as i128));
                }
                y[r * rows + o] = F::from_i128(acc);
            }
        }
        y
    }

    /// `layer::scale_cols` over the plane `F`: `x_i w_(i mod |w|)` for integer `w`.
    pub fn scale_cols<F: Plane>(x: &[u64], w: &[i128]) -> Vec<u64> {
        let wf: Vec<u64> = w.iter().map(|&v| F::from_i128(v)).collect();
        let n = wf.len();
        x.iter().enumerate().map(|(i, &v)| F::mul(v, wf[i % n])).collect()
    }

    /// `layer::row_sums` over the plane `F`.
    pub fn row_sums<F: Plane>(x: &[u64], group: usize) -> Vec<u64> {
        x.chunks_exact(group).map(|c| c.iter().fold(0, |s, &v| F::add(s, v))).collect()
    }

    /// Single-unpack 2-stream ternary GEMM over `Fp61` (`x.v`, `x.m`), [`gemm_streams`].
    pub fn gemm_fp61_aw(codes: &Codes, q: &[i128], n: usize, k: usize, x: &Aw<Fp61>, t: usize) -> Aw<Fp61> {
        assert_eq!(codes.len(k), n * k);
        assert_eq!(x.len(), t * k);
        let xs: Vec<[u64; 2]> = x.v.iter().zip(&x.m).map(|(&v, &m)| [v, m]).collect();
        let y = gemm_streams::<2, 0b00>(q, n, k, &xs, t, CodeSource::from_codes(codes));
        Aw { v: y.iter().map(|o| o[0]).collect(), m: y.iter().map(|o| o[1]).collect() }
    }

    /// Unpack row `j` (`k` codes, `k % 16 == 0`) from a borrowed slice of MLX-packed 2-bit ternary words (`c + 1`),
    /// sixteen codes per word.
    #[inline(always)]
    pub fn unpack_packed_row<T: From<i8>>(words: &[u32], j: usize, k: usize, out: &mut [T]) {
        assert_eq!(out.len(), k);
        for (o16, &word) in out.chunks_exact_mut(16).zip(&words[j * k / 16..(j + 1) * k / 16]) {
            for (l, o) in o16.iter_mut().enumerate() {
                *o = T::from(((word >> (2 * l)) & 3) as i8 - 1);
            }
        }
    }

    /// Single-unpack 4-stream ternary GEMM over `Zm` from borrowed packed words (zero clone of weight storage).
    pub fn gemm_zm_packed(words: &[u32], q: &[i128], n: usize, k: usize, x: &Aw<Zm>, t: usize) -> Aw<Zm> {
        assert_eq!(16 * words.len(), n * k);
        gemm_zm_with(q, n, k, x, t, CodeSource::Packed(words))
    }

    /// Single-unpack 4-stream ternary GEMM over `Zm` (`v.p, v.q, m.p, m.q`), [`gemm_streams`].
    pub fn gemm_zm_aw(codes: &Codes, q: &[i128], n: usize, k: usize, x: &Aw<Zm>, t: usize) -> Aw<Zm> {
        assert_eq!(codes.len(k), n * k);
        gemm_zm_with(q, n, k, x, t, CodeSource::from_codes(codes))
    }

    fn gemm_zm_with(q: &[i128], n: usize, k: usize, x: &Aw<Zm>, t: usize, codes: CodeSource<'_>) -> Aw<Zm> {
        assert_eq!(x.len(), t * k);
        let xs: Vec<[u64; 4]> = x.v.iter().zip(&x.m).map(|(&(vp, vq), &(mp, mq))| [vp, vq, mp, mq]).collect();
        let y = gemm_streams::<4, 0b1010>(q, n, k, &xs, t, codes);
        Aw { v: y.iter().map(|o| (o[0], o[1])).collect(), m: y.iter().map(|o| (o[2], o[3])).collect() }
    }

    /// Single-unpack 6-stream ternary GEMM over `ZmExt2` from borrowed packed words (zero clone of weight storage).
    pub fn gemm_zm_ext2_packed(words: &[u32], q: &[i128], n: usize, k: usize, x: &AwExt2, t: usize) -> AwExt2 {
        assert_eq!(16 * words.len(), n * k);
        gemm_zm_ext2_with(q, n, k, x, t, CodeSource::Packed(words))
    }

    /// Single-unpack 6-stream ternary GEMM over `ZmExt2` (`v.p, v.q, m0.p, m0.q, m1.p, m1.q`), [`gemm_streams`].
    pub fn gemm_zm_ext2_aw(codes: &Codes, q: &[i128], n: usize, k: usize, x: &AwExt2, t: usize) -> AwExt2 {
        assert_eq!(codes.len(k), n * k);
        gemm_zm_ext2_with(q, n, k, x, t, CodeSource::from_codes(codes))
    }

    fn gemm_zm_ext2_with(q: &[i128], n: usize, k: usize, x: &AwExt2, t: usize, codes: CodeSource<'_>) -> AwExt2 {
        assert_eq!(x.len(), t * k);
        let xs: Vec<[u64; 6]> = x.v.iter().zip(&x.m).map(|(&(vp, vq), &((mp0, mq0), (mp1, mq1)))| [vp, vq, mp0, mq0, mp1, mq1]).collect();
        let y = gemm_streams::<6, 0b101010>(q, n, k, &xs, t, codes);
        AwExt2 { v: y.iter().map(|o| (o[0], o[1])).collect(), m: y.iter().map(|o| ((o[2], o[3]), (o[4], o[5]))).collect() }
    }

    /// Borrowed view over row-major ternary codes (`I8` or MLX-packed 2-bit `u32`).
    #[derive(Clone, Copy)]
    enum CodeSource<'a> {
        I8(&'a [i8]),
        Packed(&'a [u32]),
    }

    impl<'a> CodeSource<'a> {
        #[inline]
        fn from_codes(c: &'a Codes) -> Self {
            match c {
                Codes::I8(v) => CodeSource::I8(v),
                Codes::Packed(w) => CodeSource::Packed(w),
            }
        }

        /// Unpack group `gi` of row `j` (`GROUP = 128` codes) into a stack `[i16; GROUP]`.
        #[inline(always)]
        fn unpack_group_i16(&self, j: usize, g: usize, gi: usize, out: &mut [i16; GROUP]) {
            match *self {
                CodeSource::I8(v) => {
                    let base = (j * g + gi) * GROUP;
                    let src = &v[base..base + GROUP];
                    for c in 0..GROUP {
                        out[c] = src[c] as i16;
                    }
                }
                CodeSource::Packed(words) => {
                    let base = (j * g + gi) * (GROUP / 16);
                    for w_idx in 0..(GROUP / 16) {
                        let word = words[base + w_idx];
                        let o = &mut out[w_idx * 16..(w_idx + 1) * 16];
                        for l in 0..16 {
                            o[l] = (((word >> (2 * l)) & 3) as i16).wrapping_sub(1);
                        }
                    }
                }
            }
        }
    }

    /// Single-unpack ternary GEMM over `S` streams of 61-bit words (value and MAC planes of a wire), with compile-time
    /// plane bitmask `M61_MASK` (bit `s` set iff stream `s` lives in `F_m61`, else `F_p61`).
    ///
    /// Each canonical 61-bit entry is centered modulo its prime into `[-2^60 + 1, 2^60 - 1]` and split into four signed
    /// 15-bit `i16` limbs (`l0, l1, l2 in [0, 32767]`, `l3 in [-32768, 32767]`) satisfying
    /// `l0 + (l1 << 15) + (l2 << 30) + (l3 << 45) == v_centered` identically over `Z`. On AVX2 CPUs each group's 128
    /// ternary codes are unpacked directly into 8 `ymm` `i16` registers ONCE and kept live across every token tile and
    /// stream via `vpmaddwd` (`|sum_{c<128} code * limb| <= 2^22`, exact in `i32`), followed by branchless 67-bit
    /// prime reductions (`O(1)` shift/add, zero divisions, zero sign branches) and group-outer L1/L2-resident `limbs`.
    fn gemm_streams<const S: usize, const M61_MASK: u8>(
        q: &[i128],
        n: usize,
        k: usize,
        x: &[[u64; S]],
        t: usize,
        codes: CodeSource<'_>,
    ) -> Vec<[u64; S]> {
        let has_p61 = S > 0 && (M61_MASK as u32 & ((1u32 << S) - 1)) != ((1u32 << S) - 1);
        let qp: Vec<u64> = if has_p61 { q.iter().map(|&v| Fp61::from_i128(v)).collect() } else { Vec::new() };
        let qq: Vec<u64> = if M61_MASK != 0 { q.iter().map(|&v| Fm61::from_i128(v)).collect() } else { Vec::new() };
        gemm_streams_with_scales::<S, M61_MASK>(&qp, &qq, n, k, x, t, codes)
    }

    fn gemm_streams_with_scales<const S: usize, const M61_MASK: u8>(
        qp: &[u64],
        qq: &[u64],
        n: usize,
        k: usize,
        x: &[[u64; S]],
        t: usize,
        codes: CodeSource<'_>,
    ) -> Vec<[u64; S]> {
        assert_eq!(k % GROUP, 0);
        assert_eq!(x.len(), t * k);
        let g = k / GROUP;
        let has_p61 = S > 0 && (M61_MASK as u32 & ((1u32 << S) - 1)) != ((1u32 << S) - 1);
        if has_p61 {
            assert_eq!(qp.len(), n * g);
        }
        if M61_MASK != 0 {
            assert_eq!(qq.len(), n * g);
        }
        if n == 0 || t == 0 {
            return Vec::new();
        }
        if k == 0 {
            return vec![[0u64; S]; t * n];
        }

        // Group-outer limb layout: for fixed `gi`, all `t * S * 4 * GROUP` `i16` limbs form one contiguous slab
        // (`6 KB` for `t=1, S=6`, `49 KB` for `t=8, S=6`), staying resident in L1/L2 across all `NB` rows in a block.
        let mut limbs = vec![0i16; g * t * S * 4 * GROUP];
        const HALF61: u64 = 1u64 << 60;
        for gi in 0..g {
            let go = gi * GROUP;
            for r in 0..t {
                let xr = &x[r * k + go..r * k + go + GROUP];
                for s in 0..S {
                    let at = limb_at::<S>(t, gi, r, s);
                    let dst = &mut limbs[at..at + 4 * GROUP];
                    let is_m61 = ((M61_MASK >> s) & 1) != 0;
                    let p_mod = if is_m61 { M61 } else { P61 };
                    for cc in 0..GROUP {
                        let mut v = xr[cc][s];
                        if v >= p_mod {
                            v = if is_m61 { Fm61::fold(v as u128) } else { Fp61::fold(v as u128) };
                        }
                        let vc: i64 = if v >= HALF61 {
                            (v as i64).wrapping_sub(p_mod as i64)
                        } else {
                            v as i64
                        };
                        dst[cc] = (vc & 0x7FFF) as i16;
                        dst[GROUP + cc] = ((vc >> 15) & 0x7FFF) as i16;
                        dst[2 * GROUP + cc] = ((vc >> 30) & 0x7FFF) as i16;
                        dst[3 * GROUP + cc] = (vc >> 45) as i16;
                    }
                }
            }
        }
        const NB: usize = 32;
        let ctx = StreamGemm::<S, M61_MASK> { t, g, limbs: &limbs, qp, qq, codes };
        let blocks = par_map(n.div_ceil(NB), |cb| ctx.rows(cb * NB..((cb + 1) * NB).min(n)));
        let mut y = vec![[0u64; S]; t * n];
        for (cb, blk) in blocks.into_iter().enumerate() {
            let (n0, n1) = (cb * NB, ((cb + 1) * NB).min(n));
            for r in 0..t {
                y[r * n + n0..r * n + n1].copy_from_slice(&blk[r * (n1 - n0)..(r + 1) * (n1 - n0)]);
            }
        }
        y
    }

    /// Start of limb 0 of stream `s` of token `r` in group `gi` (limbs 1..3 follow, `GROUP` `i16` entries each).
    #[inline(always)]
    fn limb_at<const S: usize>(t: usize, gi: usize, r: usize, s: usize) -> usize {
        ((gi * t + r) * S + s) * 4 * GROUP
    }

    /// Branchless exact reduction of a signed group sum `p` (`|p| <= 128 * 2^60 = 2^67`) modulo `M61 = 2^61 - 1`.
    /// Adding `128 * M61` makes `u in [2^67 - 128, 3*2^67 - 128] < 2^69`, so a single Mersenne fold + cmov is exact.
    #[inline(always)]
    fn reduce_group_m61(p: i128) -> u64 {
        const BIAS_M61: i128 = 128 * (M61 as i128);
        let u = p.wrapping_add(BIAS_M61) as u128;
        let lo = (u as u64) & M61;
        let hi = (u >> 61) as u64;
        let s = lo.wrapping_add(hi);
        if s >= M61 { s.wrapping_sub(M61) } else { s }
    }

    /// Branchless exact reduction of a signed group sum `p` (`|p| <= 128 * 2^60 = 2^67`) modulo `P61 = 2^61 - 2^54 + 1`.
    /// Adding `128 * P61` guarantees `hi = (u >> 61) in [63, 191]`; two `2^61 = 2^54 - 1 (mod P61)` folds land strictly
    /// in `[0, 2 * P61)` with zero underflow and zero overflow, leaving a single cmov subtract.
    #[inline(always)]
    fn reduce_group_p61(p: i128) -> u64 {
        const BIAS_P61: i128 = 128 * (P61 as i128);
        let u = p.wrapping_add(BIAS_P61) as u128;
        let lo = (u as u64) & M61;
        let hi = (u >> 61) as u64;
        let t = lo.wrapping_add(hi << 54).wrapping_sub(hi);
        let t_hi = t >> 61;
        let r = (t & M61).wrapping_add(t_hi << 54).wrapping_sub(t_hi);
        if r >= P61 { r.wrapping_sub(P61) } else { r }
    }

    /// Scalar/portable 4-limb `i16` dot product for one group (`GROUP = 128`).
    #[inline(always)]
    fn dot4_scalar(cs: &[i16; GROUP], limbs: &[i16]) -> [i32; 4] {
        let (l0, rest) = limbs.split_at(GROUP);
        let (l1, rest) = rest.split_at(GROUP);
        let (l2, l3) = rest.split_at(GROUP);
        let (mut s0, mut s1, mut s2, mut s3) = (0i32, 0i32, 0i32, 0i32);
        for c in 0..GROUP {
            let w = cs[c] as i32;
            s0 = s0.wrapping_add(w.wrapping_mul(l0[c] as i32));
            s1 = s1.wrapping_add(w.wrapping_mul(l1[c] as i32));
            s2 = s2.wrapping_add(w.wrapping_mul(l2[c] as i32));
            s3 = s3.wrapping_add(w.wrapping_mul(l3[c] as i32));
        }
        [s0, s1, s2, s3]
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn unpack_packed_group_avx2(words: *const u32) -> [std::arch::x86_64::__m256i; 8] {
        use std::arch::x86_64::*;
        let shuf = _mm256_setr_epi8(
            0, -1, 0, -1, 0, -1, 0, -1, 1, -1, 1, -1, 1, -1, 1, -1,
            2, -1, 2, -1, 2, -1, 2, -1, 3, -1, 3, -1, 3, -1, 3, -1,
        );
        let mul_shift = _mm256_setr_epi16(
            16384, 4096, 1024, 256, 16384, 4096, 1024, 256,
            16384, 4096, 1024, 256, 16384, 4096, 1024, 256,
        );
        let ones = _mm256_set1_epi16(1);
        let unpack1 = |w: u32| -> __m256i {
            let b = _mm256_shuffle_epi8(_mm256_set1_epi32(w as i32), shuf);
            let shifted = _mm256_mullo_epi16(b, mul_shift);
            _mm256_sub_epi16(_mm256_srli_epi16(shifted, 14), ones)
        };
        [
            unpack1(*words.add(0)),
            unpack1(*words.add(1)),
            unpack1(*words.add(2)),
            unpack1(*words.add(3)),
            unpack1(*words.add(4)),
            unpack1(*words.add(5)),
            unpack1(*words.add(6)),
            unpack1(*words.add(7)),
        ]
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn unpack_i8_group_avx2(ptr: *const i8) -> [std::arch::x86_64::__m256i; 8] {
        use std::arch::x86_64::*;
        [
            _mm256_cvtepi8_epi16(_mm_loadu_si128(ptr.add(0) as *const __m128i)),
            _mm256_cvtepi8_epi16(_mm_loadu_si128(ptr.add(16) as *const __m128i)),
            _mm256_cvtepi8_epi16(_mm_loadu_si128(ptr.add(32) as *const __m128i)),
            _mm256_cvtepi8_epi16(_mm_loadu_si128(ptr.add(48) as *const __m128i)),
            _mm256_cvtepi8_epi16(_mm_loadu_si128(ptr.add(64) as *const __m128i)),
            _mm256_cvtepi8_epi16(_mm_loadu_si128(ptr.add(80) as *const __m128i)),
            _mm256_cvtepi8_epi16(_mm_loadu_si128(ptr.add(96) as *const __m128i)),
            _mm256_cvtepi8_epi16(_mm_loadu_si128(ptr.add(112) as *const __m128i)),
        ]
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn dot4_avx2(c: &[std::arch::x86_64::__m256i; 8], ptr: *const i16) -> [i32; 4] {
        use std::arch::x86_64::*;
        let p0 = ptr;
        let p1 = ptr.add(GROUP);
        let p2 = ptr.add(2 * GROUP);
        let p3 = ptr.add(3 * GROUP);

        let mut a0 = _mm256_madd_epi16(c[0], _mm256_loadu_si256(p0 as *const __m256i));
        let mut a1 = _mm256_madd_epi16(c[0], _mm256_loadu_si256(p1 as *const __m256i));
        let mut a2 = _mm256_madd_epi16(c[0], _mm256_loadu_si256(p2 as *const __m256i));
        let mut a3 = _mm256_madd_epi16(c[0], _mm256_loadu_si256(p3 as *const __m256i));

        macro_rules! madd_step {
            ($u:expr) => {{
                let off = $u * 16;
                let cu = c[$u];
                a0 = _mm256_add_epi32(a0, _mm256_madd_epi16(cu, _mm256_loadu_si256(p0.add(off) as *const __m256i)));
                a1 = _mm256_add_epi32(a1, _mm256_madd_epi16(cu, _mm256_loadu_si256(p1.add(off) as *const __m256i)));
                a2 = _mm256_add_epi32(a2, _mm256_madd_epi16(cu, _mm256_loadu_si256(p2.add(off) as *const __m256i)));
                a3 = _mm256_add_epi32(a3, _mm256_madd_epi16(cu, _mm256_loadu_si256(p3.add(off) as *const __m256i)));
            }};
        }
        madd_step!(1);
        madd_step!(2);
        madd_step!(3);
        madd_step!(4);
        madd_step!(5);
        madd_step!(6);
        madd_step!(7);

        let t01 = _mm256_hadd_epi32(a0, a1);
        let t23 = _mm256_hadd_epi32(a2, a3);
        let u0123 = _mm256_hadd_epi32(t01, t23);
        let sum4 = _mm_add_epi32(_mm256_castsi256_si128(u0123), _mm256_extracti128_si256(u0123, 1));
        let mut out = [0i32; 4];
        _mm_storeu_si128(out.as_mut_ptr() as *mut __m128i, sum4);
        out
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "avx512f,avx512bw")]
    #[inline]
    unsafe fn unpack_packed_group_avx512(words: *const u32) -> [std::arch::x86_64::__m512i; 4] {
        use std::arch::x86_64::*;
        const SHUF_BYTES: [i8; 64] = [
            0, -1, 0, -1, 0, -1, 0, -1, 1, -1, 1, -1, 1, -1, 1, -1,
            2, -1, 2, -1, 2, -1, 2, -1, 3, -1, 3, -1, 3, -1, 3, -1,
            0, -1, 0, -1, 0, -1, 0, -1, 1, -1, 1, -1, 1, -1, 1, -1,
            2, -1, 2, -1, 2, -1, 2, -1, 3, -1, 3, -1, 3, -1, 3, -1,
        ];
        const MUL_SHIFT: [i16; 32] = [
            16384, 4096, 1024, 256, 16384, 4096, 1024, 256,
            16384, 4096, 1024, 256, 16384, 4096, 1024, 256,
            16384, 4096, 1024, 256, 16384, 4096, 1024, 256,
            16384, 4096, 1024, 256, 16384, 4096, 1024, 256,
        ];
        let shuf = _mm512_loadu_si512(SHUF_BYTES.as_ptr().cast());
        let mul_shift = _mm512_loadu_si512(MUL_SHIFT.as_ptr().cast());
        let ones = _mm512_set1_epi16(1);
        macro_rules! unpack2 {
            ($w0:expr, $w1:expr) => {{
                let lo = _mm256_set1_epi32($w0 as i32);
                let hi = _mm256_set1_epi32($w1 as i32);
                let pair = _mm512_inserti64x4::<1>(_mm512_castsi256_si512(lo), hi);
                let b = _mm512_shuffle_epi8(pair, shuf);
                let shifted = _mm512_mullo_epi16(b, mul_shift);
                _mm512_sub_epi16(_mm512_srli_epi16::<14>(shifted), ones)
            }};
        }
        [
            unpack2!(*words.add(0), *words.add(1)),
            unpack2!(*words.add(2), *words.add(3)),
            unpack2!(*words.add(4), *words.add(5)),
            unpack2!(*words.add(6), *words.add(7)),
        ]
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "avx512f,avx512bw")]
    #[inline]
    unsafe fn unpack_i8_group_avx512(ptr: *const i8) -> [std::arch::x86_64::__m512i; 4] {
        use std::arch::x86_64::*;
        [
            _mm512_cvtepi8_epi16(_mm256_loadu_si256(ptr.add(0) as *const __m256i)),
            _mm512_cvtepi8_epi16(_mm256_loadu_si256(ptr.add(32) as *const __m256i)),
            _mm512_cvtepi8_epi16(_mm256_loadu_si256(ptr.add(64) as *const __m256i)),
            _mm512_cvtepi8_epi16(_mm256_loadu_si256(ptr.add(96) as *const __m256i)),
        ]
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "avx512f,avx512bw")]
    #[inline]
    unsafe fn dot4_avx512(c: &[std::arch::x86_64::__m512i; 4], ptr: *const i16) -> [i32; 4] {
        use std::arch::x86_64::*;
        let p0 = ptr;
        let p1 = ptr.add(GROUP);
        let p2 = ptr.add(2 * GROUP);
        let p3 = ptr.add(3 * GROUP);

        let mut a0 = _mm512_madd_epi16(c[0], _mm512_loadu_si512(p0.cast()));
        let mut a1 = _mm512_madd_epi16(c[0], _mm512_loadu_si512(p1.cast()));
        let mut a2 = _mm512_madd_epi16(c[0], _mm512_loadu_si512(p2.cast()));
        let mut a3 = _mm512_madd_epi16(c[0], _mm512_loadu_si512(p3.cast()));

        for u in 1..4 {
            let off = u * 32;
            let cu = c[u];
            a0 = _mm512_add_epi32(a0, _mm512_madd_epi16(cu, _mm512_loadu_si512(p0.add(off).cast())));
            a1 = _mm512_add_epi32(a1, _mm512_madd_epi16(cu, _mm512_loadu_si512(p1.add(off).cast())));
            a2 = _mm512_add_epi32(a2, _mm512_madd_epi16(cu, _mm512_loadu_si512(p2.add(off).cast())));
            a3 = _mm512_add_epi32(a3, _mm512_madd_epi16(cu, _mm512_loadu_si512(p3.add(off).cast())));
        }
        [
            _mm512_reduce_add_epi32(a0),
            _mm512_reduce_add_epi32(a1),
            _mm512_reduce_add_epi32(a2),
            _mm512_reduce_add_epi32(a3),
        ]
    }

    #[cfg(target_arch = "aarch64")]
    #[inline]
    unsafe fn unpack_packed_group_aarch64(words: *const u32) -> [core::arch::aarch64::int16x8_t; 16] {
        use core::arch::aarch64::*;
        const SHUF_LO: [u8; 16] = [0, 255, 0, 255, 0, 255, 0, 255, 1, 255, 1, 255, 1, 255, 1, 255];
        const SHUF_HI: [u8; 16] = [2, 255, 2, 255, 2, 255, 2, 255, 3, 255, 3, 255, 3, 255, 3, 255];
        const MUL_SHIFT: [u16; 8] = [16384, 4096, 1024, 256, 16384, 4096, 1024, 256];
        let shuf_lo = vld1q_u8(SHUF_LO.as_ptr());
        let shuf_hi = vld1q_u8(SHUF_HI.as_ptr());
        let mul_shift = vld1q_u16(MUL_SHIFT.as_ptr());
        let ones = vdupq_n_s16(1);
        let mut out = [vdupq_n_s16(0); 16];
        for w_idx in 0..8 {
            let wb = vreinterpretq_u8_u32(vdupq_n_u32(*words.add(w_idx)));
            let lo_u16 = vreinterpretq_u16_u8(vqtbl1q_u8(wb, shuf_lo));
            let hi_u16 = vreinterpretq_u16_u8(vqtbl1q_u8(wb, shuf_hi));
            out[2 * w_idx] = vsubq_s16(vreinterpretq_s16_u16(vshrq_n_u16::<14>(vmulq_u16(lo_u16, mul_shift))), ones);
            out[2 * w_idx + 1] = vsubq_s16(vreinterpretq_s16_u16(vshrq_n_u16::<14>(vmulq_u16(hi_u16, mul_shift))), ones);
        }
        out
    }

    #[cfg(target_arch = "aarch64")]
    #[inline]
    unsafe fn unpack_i8_group_aarch64(ptr: *const i8) -> [core::arch::aarch64::int16x8_t; 16] {
        use core::arch::aarch64::*;
        let mut out = [vdupq_n_s16(0); 16];
        for u in 0..16 {
            out[u] = vmovl_s8(vld1_s8(ptr.add(u * 8)));
        }
        out
    }

    #[cfg(target_arch = "aarch64")]
    #[inline]
    unsafe fn dot4_aarch64(c: &[core::arch::aarch64::int16x8_t; 16], ptr: *const i16) -> [i32; 4] {
        use core::arch::aarch64::*;
        let p0 = ptr;
        let p1 = ptr.add(GROUP);
        let p2 = ptr.add(2 * GROUP);
        let p3 = ptr.add(3 * GROUP);

        let mut a0 = vdupq_n_s32(0);
        let mut a1 = vdupq_n_s32(0);
        let mut a2 = vdupq_n_s32(0);
        let mut a3 = vdupq_n_s32(0);
        for u in 0..16 {
            let off = u * 8;
            let cu = c[u];
            let cu_lo = vget_low_s16(cu);
            let v0 = vld1q_s16(p0.add(off));
            let v1 = vld1q_s16(p1.add(off));
            let v2 = vld1q_s16(p2.add(off));
            let v3 = vld1q_s16(p3.add(off));
            a0 = vmlal_s16(a0, cu_lo, vget_low_s16(v0));
            a0 = vmlal_high_s16(a0, cu, v0);
            a1 = vmlal_s16(a1, cu_lo, vget_low_s16(v1));
            a1 = vmlal_high_s16(a1, cu, v1);
            a2 = vmlal_s16(a2, cu_lo, vget_low_s16(v2));
            a2 = vmlal_high_s16(a2, cu, v2);
            a3 = vmlal_s16(a3, cu_lo, vget_low_s16(v3));
            a3 = vmlal_high_s16(a3, cu, v3);
        }
        [vaddvq_s32(a0), vaddvq_s32(a1), vaddvq_s32(a2), vaddvq_s32(a3)]
    }

    /// The read-only inputs of [`gemm_streams`]' row blocks.
    struct StreamGemm<'a, const S: usize, const M61_MASK: u8> {
        t: usize,
        g: usize,
        limbs: &'a [i16],
        qp: &'a [u64],
        qq: &'a [u64],
        codes: CodeSource<'a>,
    }

    impl<const S: usize, const M61_MASK: u8> StreamGemm<'_, S, M61_MASK> {
        /// Rows `rows` for every token (`t x |rows|`, token-major), dispatching to AVX-512 BW / AVX2 / AArch64 ASIMD.
        fn rows(&self, rows: std::ops::Range<usize>) -> Vec<[u64; S]> {
            #[cfg(target_arch = "x86_64")]
            {
                if std::arch::is_x86_feature_detected!("avx512f")
                    && std::arch::is_x86_feature_detected!("avx512bw")
                {
                    // SAFETY: AVX-512F + AVX-512BW verified present on the running CPU.
                    return unsafe { self.rows_avx512(rows) };
                }
                if std::arch::is_x86_feature_detected!("avx2") {
                    // SAFETY: AVX2 is verified present on the running CPU.
                    return unsafe { self.rows_avx2(rows) };
                }
            }
            #[cfg(target_arch = "aarch64")]
            {
                // SAFETY: AArch64 base ISA guarantees Advanced SIMD.
                return unsafe { self.rows_aarch64(rows) };
            }
            #[allow(unreachable_code)]
            self.rows_scalar(rows)
        }

        #[cfg(target_arch = "x86_64")]
        #[target_feature(enable = "avx512f,avx512bw")]
        unsafe fn rows_avx512(&self, rows: std::ops::Range<usize>) -> Vec<[u64; S]> {
            const T_TILE: usize = 8;
            let (t, g) = (self.t, self.g);
            let nb = rows.len();
            let r_start = rows.start;
            let mut out = vec![[0u64; S]; t * nb];
            let limbs_ptr = self.limbs.as_ptr();
            let mut acc = vec![[0u128; S]; T_TILE.min(t) * nb];

            let mut r0 = 0usize;
            while r0 < t {
                let r1 = (r0 + T_TILE).min(t);
                let rt = r1 - r0;
                for a in &mut acc[..rt * nb] {
                    *a = [0u128; S];
                }
                for gi in 0..g {
                    for jj in 0..nb {
                        let j = r_start + jj;
                        let c_regs = match self.codes {
                            CodeSource::Packed(words) => unpack_packed_group_avx512(words.as_ptr().add((j * g + gi) * (GROUP / 16))),
                            CodeSource::I8(v) => unpack_i8_group_avx512(v.as_ptr().add((j * g + gi) * GROUP)),
                        };
                        let qpj = if !self.qp.is_empty() { *self.qp.get_unchecked(j * g + gi) as u128 } else { 0 };
                        let qqj = if M61_MASK != 0 { *self.qq.get_unchecked(j * g + gi) as u128 } else { 0 };
                        for r in r0..r1 {
                            let acc_row = acc.get_unchecked_mut((r - r0) * nb + jj);
                            let base_ptr = limbs_ptr.add(limb_at::<S>(t, gi, r, 0));
                            for s in 0..S {
                                let [s0, s1, s2, s3] = dot4_avx512(&c_regs, base_ptr.add(s * 4 * GROUP));
                                let p = (s0 as i128)
                                    .wrapping_add((s1 as i128) << 15)
                                    .wrapping_add((s2 as i128) << 30)
                                    .wrapping_add((s3 as i128) << 45);
                                if ((M61_MASK >> s) & 1) != 0 {
                                    let pf = reduce_group_m61(p) as u128;
                                    acc_row[s] = acc_row[s].wrapping_add(pf.wrapping_mul(qqj));
                                } else {
                                    let pf = reduce_group_p61(p) as u128;
                                    acc_row[s] = acc_row[s].wrapping_add(pf.wrapping_mul(qpj));
                                }
                            }
                        }
                    }
                    if gi % 64 == 63 || gi + 1 == g {
                        for dr in 0..rt {
                            let r = r0 + dr;
                            for jj in 0..nb {
                                let a = &mut acc[dr * nb + jj];
                                let res = &mut out[r * nb + jj];
                                for s in 0..S {
                                    res[s] = if ((M61_MASK >> s) & 1) != 0 {
                                        Fm61::add(res[s], Fm61::fold(a[s]))
                                    } else {
                                        Fp61::add(res[s], Fp61::fold(a[s]))
                                    };
                                    a[s] = 0;
                                }
                            }
                        }
                    }
                }
                r0 = r1;
            }
            out
        }

        #[cfg(target_arch = "aarch64")]
        unsafe fn rows_aarch64(&self, rows: std::ops::Range<usize>) -> Vec<[u64; S]> {
            const T_TILE: usize = 8;
            let (t, g) = (self.t, self.g);
            let nb = rows.len();
            let r_start = rows.start;
            let mut out = vec![[0u64; S]; t * nb];
            let limbs_ptr = self.limbs.as_ptr();
            let mut acc = vec![[0u128; S]; T_TILE.min(t) * nb];

            let mut r0 = 0usize;
            while r0 < t {
                let r1 = (r0 + T_TILE).min(t);
                let rt = r1 - r0;
                for a in &mut acc[..rt * nb] {
                    *a = [0u128; S];
                }
                for gi in 0..g {
                    for jj in 0..nb {
                        let j = r_start + jj;
                        let c_regs = match self.codes {
                            CodeSource::Packed(words) => unpack_packed_group_aarch64(words.as_ptr().add((j * g + gi) * (GROUP / 16))),
                            CodeSource::I8(v) => unpack_i8_group_aarch64(v.as_ptr().add((j * g + gi) * GROUP)),
                        };
                        let qpj = if !self.qp.is_empty() { *self.qp.get_unchecked(j * g + gi) as u128 } else { 0 };
                        let qqj = if M61_MASK != 0 { *self.qq.get_unchecked(j * g + gi) as u128 } else { 0 };
                        for r in r0..r1 {
                            let acc_row = acc.get_unchecked_mut((r - r0) * nb + jj);
                            let base_ptr = limbs_ptr.add(limb_at::<S>(t, gi, r, 0));
                            for s in 0..S {
                                let [s0, s1, s2, s3] = dot4_aarch64(&c_regs, base_ptr.add(s * 4 * GROUP));
                                let p = (s0 as i128)
                                    .wrapping_add((s1 as i128) << 15)
                                    .wrapping_add((s2 as i128) << 30)
                                    .wrapping_add((s3 as i128) << 45);
                                if ((M61_MASK >> s) & 1) != 0 {
                                    let pf = reduce_group_m61(p) as u128;
                                    acc_row[s] = acc_row[s].wrapping_add(pf.wrapping_mul(qqj));
                                } else {
                                    let pf = reduce_group_p61(p) as u128;
                                    acc_row[s] = acc_row[s].wrapping_add(pf.wrapping_mul(qpj));
                                }
                            }
                        }
                    }
                    if gi % 64 == 63 || gi + 1 == g {
                        for dr in 0..rt {
                            let r = r0 + dr;
                            for jj in 0..nb {
                                let a = &mut acc[dr * nb + jj];
                                let res = &mut out[r * nb + jj];
                                for s in 0..S {
                                    res[s] = if ((M61_MASK >> s) & 1) != 0 {
                                        Fm61::add(res[s], Fm61::fold(a[s]))
                                    } else {
                                        Fp61::add(res[s], Fp61::fold(a[s]))
                                    };
                                    a[s] = 0;
                                }
                            }
                        }
                    }
                }
                r0 = r1;
            }
            out
        }

        #[cfg(target_arch = "x86_64")]
        #[target_feature(enable = "avx2")]
        unsafe fn rows_avx2(&self, rows: std::ops::Range<usize>) -> Vec<[u64; S]> {
            const T_TILE: usize = 8;
            let (t, g) = (self.t, self.g);
            let nb = rows.len();
            let r_start = rows.start;
            let mut out = vec![[0u64; S]; t * nb];
            let limbs_ptr = self.limbs.as_ptr();
            let mut acc = vec![[0u128; S]; T_TILE.min(t) * nb];

            let mut r0 = 0usize;
            while r0 < t {
                let r1 = (r0 + T_TILE).min(t);
                let rt = r1 - r0;
                for a in &mut acc[..rt * nb] {
                    *a = [0u128; S];
                }
                for gi in 0..g {
                    for jj in 0..nb {
                        let j = r_start + jj;
                        let c_regs = match self.codes {
                            CodeSource::Packed(words) => unpack_packed_group_avx2(words.as_ptr().add((j * g + gi) * (GROUP / 16))),
                            CodeSource::I8(v) => unpack_i8_group_avx2(v.as_ptr().add((j * g + gi) * GROUP)),
                        };
                        let qpj = if !self.qp.is_empty() { *self.qp.get_unchecked(j * g + gi) as u128 } else { 0 };
                        let qqj = if M61_MASK != 0 { *self.qq.get_unchecked(j * g + gi) as u128 } else { 0 };
                        for r in r0..r1 {
                            let acc_row = acc.get_unchecked_mut((r - r0) * nb + jj);
                            let base_ptr = limbs_ptr.add(limb_at::<S>(t, gi, r, 0));
                            for s in 0..S {
                                let [s0, s1, s2, s3] = dot4_avx2(&c_regs, base_ptr.add(s * 4 * GROUP));
                                let p = (s0 as i128)
                                    .wrapping_add((s1 as i128) << 15)
                                    .wrapping_add((s2 as i128) << 30)
                                    .wrapping_add((s3 as i128) << 45);
                                if ((M61_MASK >> s) & 1) != 0 {
                                    let pf = reduce_group_m61(p) as u128;
                                    acc_row[s] = acc_row[s].wrapping_add(pf.wrapping_mul(qqj));
                                } else {
                                    let pf = reduce_group_p61(p) as u128;
                                    acc_row[s] = acc_row[s].wrapping_add(pf.wrapping_mul(qpj));
                                }
                            }
                        }
                    }
                    if gi % 64 == 63 || gi + 1 == g {
                        for dr in 0..rt {
                            let r = r0 + dr;
                            for jj in 0..nb {
                                let a = &mut acc[dr * nb + jj];
                                let res = &mut out[r * nb + jj];
                                for s in 0..S {
                                    res[s] = if ((M61_MASK >> s) & 1) != 0 {
                                        Fm61::add(res[s], Fm61::fold(a[s]))
                                    } else {
                                        Fp61::add(res[s], Fp61::fold(a[s]))
                                    };
                                    a[s] = 0;
                                }
                            }
                        }
                    }
                }
                r0 = r1;
            }
            out
        }

        fn rows_scalar(&self, rows: std::ops::Range<usize>) -> Vec<[u64; S]> {
            const T_TILE: usize = 8;
            let (t, g) = (self.t, self.g);
            let nb = rows.len();
            let r_start = rows.start;
            let mut out = vec![[0u64; S]; t * nb];
            let mut acc = vec![[0u128; S]; T_TILE.min(t) * nb];
            let mut cs = [0i16; GROUP];

            let mut r0 = 0usize;
            while r0 < t {
                let r1 = (r0 + T_TILE).min(t);
                let rt = r1 - r0;
                for a in &mut acc[..rt * nb] {
                    *a = [0u128; S];
                }
                for gi in 0..g {
                    for jj in 0..nb {
                        let j = r_start + jj;
                        self.codes.unpack_group_i16(j, g, gi, &mut cs);
                        let qpj = if !self.qp.is_empty() { self.qp[j * g + gi] as u128 } else { 0 };
                        let qqj = if M61_MASK != 0 { self.qq[j * g + gi] as u128 } else { 0 };
                        for r in r0..r1 {
                            let acc_row = &mut acc[(r - r0) * nb + jj];
                            for s in 0..S {
                                let at = limb_at::<S>(t, gi, r, s);
                                let [s0, s1, s2, s3] = dot4_scalar(&cs, &self.limbs[at..at + 4 * GROUP]);
                                let p = (s0 as i128)
                                    .wrapping_add((s1 as i128) << 15)
                                    .wrapping_add((s2 as i128) << 30)
                                    .wrapping_add((s3 as i128) << 45);
                                if ((M61_MASK >> s) & 1) != 0 {
                                    let pf = reduce_group_m61(p) as u128;
                                    acc_row[s] = acc_row[s].wrapping_add(pf.wrapping_mul(qqj));
                                } else {
                                    let pf = reduce_group_p61(p) as u128;
                                    acc_row[s] = acc_row[s].wrapping_add(pf.wrapping_mul(qpj));
                                }
                            }
                        }
                    }
                    if gi % 64 == 63 || gi + 1 == g {
                        for dr in 0..rt {
                            let r = r0 + dr;
                            for jj in 0..nb {
                                let a = &mut acc[dr * nb + jj];
                                let res = &mut out[r * nb + jj];
                                for s in 0..S {
                                    res[s] = if ((M61_MASK >> s) & 1) != 0 {
                                        Fm61::add(res[s], Fm61::fold(a[s]))
                                    } else {
                                        Fp61::add(res[s], Fp61::fold(a[s]))
                                    };
                                    a[s] = 0;
                                }
                            }
                        }
                    }
                }
                r0 = r1;
            }
            out
        }
    }

    /// Multithreaded cache-tiled, register-blocked matrix multiplication over prime plane `F`:
    /// `X (m x k) * Y` (`k x n`, or `n x k` when `ytrans` is set). Dispatches to `AVX-512 IFMA` /
    /// `AVX-512F` / `AVX2` / `AArch64 ASIMD` split-limb kernels on `Fm61` (`M61 = 2^61 - 1`) and
    /// 4x4 cache-tiled `K_TILE = 64` lazy-`u128` kernels on `Fp61`.
    pub fn matmul_plane<F: Plane>(x: &[u64], y: &[u64], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<u64> {
        if F::NAME == "m61" {
            super::super::gemm_m61::matmul_m61(x, y, m, k, n, ytrans)
        } else {
            super::super::gemm_m61::matmul_fp61(x, y, m, k, n, ytrans)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ternary_gemm_single_unpack_matches_four_plane_gemms() {
        let mut st = Stream::new(&[0x42; 32], "ring/tgemm-test", 0);
        let (n, k, t) = (37usize, 256usize, 3usize);
        let g = k / linear::GROUP;
        let raw_codes: Vec<i8> = (0..n * k).map(|_| (st.below(3) as i8) - 1).collect();
        let q: Vec<i128> = (0..n * g).map(|_| st.below(1 << 20) as i128 - (1 << 19)).collect();
        let x = Aw::<Zm> { v: Zm::rands(&mut st, t * k), m: Zm::rands(&mut st, t * k) };
        for codes in [linear::Codes::I8(raw_codes.clone()), linear::Codes::pack(&raw_codes)] {
            let fast = Zm::ternary_gemm(&codes, &q, n, k, &x, t);
            let slow = x.lin(|v| linear::gemm::<Fp61>(&codes, &q, n, k, v, t), |v| linear::gemm::<Fm61>(&codes, &q, n, k, v, t));
            assert_eq!(fast.v, slow.v);
            assert_eq!(fast.m, slow.m);
        }
        let xf = Aw::<Fp61> { v: Fp61::rands(&mut st, t * k), m: Fp61::rands(&mut st, t * k) };
        let packed = linear::Codes::pack(&raw_codes);
        let fast_f = Fp61::ternary_gemm(&packed, &q, n, k, &xf, t);
        let slow_f = xf.lin(|v| linear::gemm::<Fp61>(&packed, &q, n, k, v, t), |_| unreachable!());
        assert_eq!(fast_f.v, slow_f.v);
        assert_eq!(fast_f.m, slow_f.m);
    }

    /// 6-stream `ZmExt2` ternary GEMM at a 27B projection width (`k = 5120`): matches the plane-wise reference on a
    /// slice of rows, and prints the best-of-7 single-thread and pool throughput at decode (`t = 1`) and prefill (`t = 8`).
    #[test]
    fn ternary_gemm_ext2_matches_reference_and_reports_throughput() {
        let mut st = Stream::new(&[0x51; 32], "ring/tgemm-ext2-throughput", 0);
        let (n, k) = (1024usize, 5120usize);
        let g = k / linear::GROUP;
        let raw: Vec<i8> = (0..n * k).map(|_| (st.below(3) as i8) - 1).collect();
        let q: Vec<i128> = (0..n * g).map(|_| st.below(1 << 20) as i128 - (1 << 19)).collect();
        let codes = linear::Codes::pack(&raw);
        let words = match &codes {
            linear::Codes::Packed(w) => w.clone(),
            linear::Codes::I8(_) => unreachable!(),
        };
        for t in [1usize, 8] {
            let x = AwExt2 { v: Zm::rands(&mut st, t * k), m: (0..t * k).map(|_| ext2::zm_ext2_rand(&mut st)).collect() };
            let rows = 8;
            let head = linear::Codes::Packed(words[..rows * k / 16].to_vec());
            let slow = x.lin(|v| linear::gemm::<Fp61>(&head, &q[..rows * g], rows, k, v, t), |v| linear::gemm::<Fm61>(&head, &q[..rows * g], rows, k, v, t));
            let fast = linear::gemm_zm_ext2_packed(&words, &q, n, k, &x, t);
            for r in 0..t {
                assert_eq!(&fast.v[r * n..r * n + rows], &slow.v[r * rows..(r + 1) * rows]);
                assert_eq!(&fast.m[r * n..r * n + rows], &slow.m[r * rows..(r + 1) * rows]);
            }
            for threads in [1usize, 0] {
                crate::par::set_num_threads(threads);
                let ms = (0..7)
                    .map(|_| {
                        let t0 = std::time::Instant::now();
                        std::hint::black_box(linear::gemm_zm_ext2_packed(&words, &q, n, k, &x, t));
                        t0.elapsed().as_secs_f64() * 1e3
                    })
                    .fold(f64::INFINITY, f64::min);
                let macs = (18 * n * k * t) as f64;
                eprintln!("ternary_gemm_ext2 {n}x{k} t={t} threads={}: {ms:.2} ms ({:.2} G limb-MAC/s)", crate::par::num_threads(), macs / ms / 1e6);
            }
        }
    }

    #[test]
    fn matmul_fast_matches_naive_on_fp61_and_zm() {
        let mut st = Stream::new(&[0x99; 32], "ring/matmul-test", 0);
        let naive = |x: &[(u64, u64)], y: &[(u64, u64)], m: usize, k: usize, n: usize, ytrans: bool| -> Vec<(u64, u64)> {
            let mut out = vec![Zm::zero(); m * n];
            for i in 0..m {
                for j in 0..n {
                    let mut res = Zm::zero();
                    let mut acc = (0u128, 0u128);
                    for t in 0..k {
                        let yv = if ytrans { y[j * k + t] } else { y[t * n + j] };
                        acc = Zm::acc(acc, x[i * k + t], yv);
                        if t % 32 == 31 {
                            res = Zm::add(res, Zm::fold(acc));
                            acc = (0, 0);
                        }
                    }
                    out[i * n + j] = Zm::add(res, Zm::fold(acc));
                }
            }
            out
        };
        for &(m, k, n, ytrans) in &[(1, 1024, 32, false), (1, 1024, 32, true), (7, 130, 41, false), (7, 130, 41, true), (35, 97, 69, false), (35, 97, 69, true)] {
            let x = Zm::rands(&mut st, m * k);
            let y = Zm::rands(&mut st, if ytrans { n * k } else { k * n });
            let got = Zm::matmul_fast(&x, &y, m, k, n, ytrans);
            let exp = naive(&x, &y, m, k, n, ytrans);
            assert_eq!(got, exp, "shape ({m}, {k}, {n}, ytrans={ytrans})");
        }
    }

    #[test]
    fn ext2_field_axioms_wire_width_and_ternary_gemm() {
        use dark_nonlin::field61::fp61_pow;
        // Euler criteria: 3 is a quadratic non-residue mod p61, and -1 is a quadratic non-residue mod m61.
        assert_eq!(fp61_pow(ext2::P61_NONRES, (P61 - 1) / 2), P61 - 1, "3 must be QNR mod p61");
        assert_eq!(ext2::m61_pow(M61 - 1, (M61 - 1) / 2), M61 - 1, "-1 must be QNR mod m61");
        // Security level: |Ext2(p61)| = p61^2 > 2^121.97 and |Ext2(m61)| = m61^2 > 2^121.99.
        assert!((P61 as f64).log2() * 2.0 > 121.97);
        assert!((M61 as f64).log2() * 2.0 > 121.99);
        // Base-ring wire payload width stays 16 B/elem (identical to Zm), while MAC tags are 32 B/elem.
        assert_eq!(<ZmExt2 as AuthRing>::BYTES, 16);
        assert_eq!(<ZmExt2 as AuthRing>::BYTES, <Zm as Ring>::BYTES);
        assert_eq!(<ZmExt2 as AuthRing>::MAC_BYTES, 32);

        let mut st = Stream::new(&[0x77; 32], "ring/ext2-field-test", 0);
        assert_eq!(ext2::p61_inv((0, 0)), None);
        assert_eq!(ext2::m61_e2_inv((0, 0)), None);
        for _ in 0..64 {
            let a = ext2::p61_rand(&mut st);
            if a != (0, 0) {
                let inv = ext2::p61_inv(a).expect("nonzero Ext2(p61) element must be invertible");
                assert_eq!(ext2::p61_mul(a, inv), (1, 0));
            }
            let b = ext2::m61_e2_rand(&mut st);
            if b != (0, 0) {
                let inv = ext2::m61_e2_inv(b).expect("nonzero Ext2(m61) element must be invertible");
                assert_eq!(ext2::m61_e2_mul(b, inv), (1, 0));
            }
            // Associativity and distributivity on product ring Ext2(p61) x Ext2(m61)
            let x = ext2::zm_ext2_rand(&mut st);
            let y = ext2::zm_ext2_rand(&mut st);
            let z = ext2::zm_ext2_rand(&mut st);
            assert_eq!(
                ext2::zm_ext2_mul(x, ext2::zm_ext2_add(y, z)),
                ext2::zm_ext2_add(ext2::zm_ext2_mul(x, y), ext2::zm_ext2_mul(x, z))
            );
            assert_eq!(ext2::zm_ext2_mul(ext2::zm_ext2_mul(x, y), z), ext2::zm_ext2_mul(x, ext2::zm_ext2_mul(y, z)));
        }

        // Single-unpack 6-stream ternary GEMM over ZmExt2 matches plane-wise AwExt2::lin.
        let (n, k, t) = (37usize, 256usize, 3usize);
        let g = k / linear::GROUP;
        let raw_codes: Vec<i8> = (0..n * k).map(|_| (st.below(3) as i8) - 1).collect();
        let q: Vec<i128> = (0..n * g).map(|_| st.below(1 << 20) as i128 - (1 << 19)).collect();
        let x = AwExt2 {
            v: Zm::rands(&mut st, t * k),
            m: (0..t * k).map(|_| ext2::zm_ext2_rand(&mut st)).collect(),
        };
        for codes in [linear::Codes::I8(raw_codes.clone()), linear::Codes::pack(&raw_codes)] {
            let fast = ZmExt2::ternary_gemm_w(&codes, &q, n, k, &x, t);
            let slow = x.lin(|v| linear::gemm::<Fp61>(&codes, &q, n, k, v, t), |v| linear::gemm::<Fm61>(&codes, &q, n, k, v, t));
            assert_eq!(fast.v, slow.v);
            assert_eq!(fast.m, slow.m);
        }
    }
}

#[test]
fn rejects_noncanonical_values_and_mac_coordinates() {
    let word = 13u64.wrapping_neg().to_le_bytes();
    assert_eq!(<Fp61 as Ring>::dec(&word), Err(WireError::UnreducedElement));
    for i in 0..4 {
        let mut frame = [0; 32];
        frame[8*i..8*i+8].copy_from_slice(&word);
        assert_eq!(ext2::zm_ext2_dec(&frame), Err(WireError::UnreducedElement));
        assert_eq!(<Zm as Ring>::dec(&frame), Err(WireError::UnreducedElement));
    }
    assert_eq!(<Zm as Ring>::dec(&[0; 15]), Err(WireError::InvalidLength));
}
