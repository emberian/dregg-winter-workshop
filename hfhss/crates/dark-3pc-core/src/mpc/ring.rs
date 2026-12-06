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
        acc + a as u128 * b as u128
    }
    #[inline]
    fn fold(acc: u128) -> u64 {
        fp61_reduce128(acc)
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
        acc + a as u128 * b as u128
    }
    #[inline]
    fn fold(acc: u128) -> u64 {
        m61_reduce128(acc)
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
        (acc.0 + a.0 as u128 * b.0 as u128, acc.1 + a.1 as u128 * b.1 as u128)
    }
    #[inline]
    fn fold(acc: (u128, u128)) -> (u64, u64) {
        (fp61_reduce128(acc.0), m61_reduce128(acc.1))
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
        let v = Zm::lin(&a.v, &fp, &fq);
        let (m0, m1): (Vec<_>, Vec<_>) = a.m.iter().copied().unzip();
        let m = Zm::lin(&m0, &fp, &fq).into_iter().zip(Zm::lin(&m1, &fp, &fq)).collect();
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
        let (my0, my1): (Vec<(u64, u64)>, Vec<(u64, u64)>) = my.iter().copied().unzip();
        let r0 = <Zm as Ring>::matmul_fast(x, &my0, m, k, n, ytrans);
        let r1 = <Zm as Ring>::matmul_fast(x, &my1, m, k, n, ytrans);
        r0.into_iter().zip(r1).collect()
    }
    fn mac_matmul_left(mx: &[ZmExt2Mac], y: &[(u64, u64)], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<ZmExt2Mac> {
        let (mx0, mx1): (Vec<(u64, u64)>, Vec<(u64, u64)>) = mx.iter().copied().unzip();
        let r0 = <Zm as Ring>::matmul_fast(&mx0, y, m, k, n, ytrans);
        let r1 = <Zm as Ring>::matmul_fast(&mx1, y, m, k, n, ytrans);
        r0.into_iter().zip(r1).collect()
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
    pub fn signed_fwht<F: Plane>(x: &mut [u64], signs: &[i8], block: usize) {
        assert!(block.is_power_of_two() && x.len() % block == 0 && signs.len() == x.len());
        for (v, &s) in x.iter_mut().zip(signs) {
            if s < 0 {
                *v = F::neg(*v);
            }
        }
        for blk in x.chunks_exact_mut(block) {
            let mut h = 1;
            while h < block {
                for base in (0..block).step_by(2 * h) {
                    for i in base..base + h {
                        let (a, b) = (blk[i], blk[i + h]);
                        blk[i] = F::add(a, b);
                        blk[i + h] = F::sub(a, b);
                    }
                }
                h *= 2;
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
        /// Row `j`'s `k` codes into `out`.
        #[inline]
        pub fn row(&self, j: usize, k: usize, out: &mut [i8]) {
            match self {
                Codes::I8(c) => out.copy_from_slice(&c[j * k..(j + 1) * k]),
                Codes::Packed(w) => {
                    for (i, &word) in w[j * k / 16..(j + 1) * k / 16].iter().enumerate() {
                        for l in 0..16 {
                            out[16 * i + l] = ((word >> (2 * l)) & 3) as i8 - 1;
                        }
                    }
                }
            }
        }
    }

    /// `IntProj::gemm` over the plane `F`: `codes` (`n x k`, ternary), integer group scales `q` (`n x k / GROUP`). Each
    /// 61-bit share entry is split into 8 unsigned byte planes; per `(row, group)` the eight `u8 x s8` dot products
    /// accumulate exactly in `i32`, recombine into an `i128`, reduce once into `F` and take the group scale.
    pub fn gemm<F: Plane>(codes: &Codes, q: &[i128], n: usize, k: usize, x: &[u64], t: usize) -> Vec<u64> {
        let g = k / GROUP;
        assert_eq!(x.len(), t * k);
        assert_eq!(codes.len(k), n * k);
        let qf: Vec<u64> = q.iter().map(|&v| F::from_i128(v)).collect();
        let mut planes = vec![0u8; t * 8 * k];
        for r in 0..t {
            for c in 0..k {
                let v = x[r * k + c];
                for l in 0..8 {
                    planes[(r * 8 + l) * k + c] = (v >> (8 * l)) as u8;
                }
            }
        }
        const NB: usize = 32;
        let blocks = par_map(n.div_ceil(NB), |cb| {
            let (n0, n1) = (cb * NB, ((cb + 1) * NB).min(n));
            let mut out = vec![0u64; t * (n1 - n0)];
            let mut row = vec![0i8; k];
            for j in n0..n1 {
                codes.row(j, k, &mut row);
                let cr = &row[..];
                let qr = &qf[j * g..(j + 1) * g];
                for r in 0..t {
                    let mut acc = 0u64;
                    for gi in 0..g {
                        let cs = &cr[gi * GROUP..(gi + 1) * GROUP];
                        let mut p: i128 = 0;
                        for l in 0..8 {
                            let pl = &planes[(r * 8 + l) * k + gi * GROUP..(r * 8 + l) * k + (gi + 1) * GROUP];
                            let mut s = 0i32;
                            for c in 0..GROUP {
                                s += cs[c] as i32 * pl[c] as i32;
                            }
                            p += (s as i128) << (8 * l);
                        }
                        acc = F::add(acc, F::mul(F::from_i128(p), qr[gi]));
                    }
                    out[r * (n1 - n0) + (j - n0)] = acc;
                }
            }
            out
        });
        let mut y = vec![0u64; t * n];
        for (cb, blk) in blocks.into_iter().enumerate() {
            let (n0, n1) = (cb * NB, ((cb + 1) * NB).min(n));
            for r in 0..t {
                y[r * n + n0..r * n + n1].copy_from_slice(&blk[r * (n1 - n0)..(r + 1) * (n1 - n0)]);
            }
        }
        y
    }

    /// `layer::dense` over the plane `F`: integer weights `w` (`rows x cols`), exact `i128` accumulation.
    pub fn dense<F: Plane>(x: &[u64], t: usize, w: &[i64], rows: usize, cols: usize) -> Vec<u64> {
        let mut y = vec![0u64; t * rows];
        for r in 0..t {
            for o in 0..rows {
                let mut acc: i128 = 0;
                for c in 0..cols {
                    acc += w[o * cols + c] as i128 * x[r * cols + c] as i128;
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

    /// Single-unpack 2-stream ternary GEMM over `Fp61`: unpacks each row of `codes` ONCE across `(x.v, x.m)` and
    /// accumulates using three 21-bit `i32` limbs per 61-bit element (`|sum_{c<128} code * limb| <= 2^28 < i32::MAX`).
    pub fn gemm_fp61_aw(codes: &Codes, q: &[i128], n: usize, k: usize, x: &Aw<Fp61>, t: usize) -> Aw<Fp61> {
        let g = k / GROUP;
        assert_eq!(x.len(), t * k);
        assert_eq!(codes.len(k), n * k);
        let qp: Vec<u64> = q.iter().map(|&v| Fp61::from_i128(v)).collect();
        let mut limbs = vec![0i32; t * 6 * k];
        const M21: u64 = (1u64 << 21) - 1;
        for r in 0..t {
            let base = r * 6 * k;
            for c in 0..k {
                for (s, &v) in [x.v[r * k + c], x.m[r * k + c]].iter().enumerate() {
                    let sb = base + s * 3 * k;
                    limbs[sb + c] = (v & M21) as i32;
                    limbs[sb + k + c] = ((v >> 21) & M21) as i32;
                    limbs[sb + 2 * k + c] = (v >> 42) as i32;
                }
            }
        }
        const NB: usize = 32;
        let blocks = par_map(n.div_ceil(NB), |cb| {
            let (n0, n1) = (cb * NB, ((cb + 1) * NB).min(n));
            let nb = n1 - n0;
            let mut out_v = vec![0u64; t * nb];
            let mut out_m = vec![0u64; t * nb];
            let mut row_i8 = vec![0i8; k];
            let mut row = vec![0i32; k];
            for j in n0..n1 {
                codes.row(j, k, &mut row_i8);
                for c in 0..k {
                    row[c] = row_i8[c] as i32;
                }
                let qpr = &qp[j * g..(j + 1) * g];
                for r in 0..t {
                    let base = r * 6 * k;
                    let (mut av, mut am) = (0u64, 0u64);
                    for gi in 0..g {
                        let go = gi * GROUP;
                        let cs = &row[go..go + GROUP];
                        let mut p = [0i128; 2];
                        for s in 0..2 {
                            let sb = base + s * 3 * k + go;
                            let l0 = &limbs[sb..sb + GROUP];
                            let l1 = &limbs[sb + k..sb + k + GROUP];
                            let l2 = &limbs[sb + 2 * k..sb + 2 * k + GROUP];
                            let (mut s0, mut s1, mut s2) = (0i32, 0i32, 0i32);
                            for c in 0..GROUP {
                                let w = cs[c];
                                s0 += w * l0[c];
                                s1 += w * l1[c];
                                s2 += w * l2[c];
                            }
                            p[s] = (s0 as i128) + ((s1 as i128) << 21) + ((s2 as i128) << 42);
                        }
                        let gp = qpr[gi];
                        av = Fp61::add(av, Fp61::mul(Fp61::from_i128(p[0]), gp));
                        am = Fp61::add(am, Fp61::mul(Fp61::from_i128(p[1]), gp));
                    }
                    let idx = r * nb + (j - n0);
                    out_v[idx] = av;
                    out_m[idx] = am;
                }
            }
            (out_v, out_m)
        });
        let mut yv = vec![0u64; t * n];
        let mut ym = vec![0u64; t * n];
        for (cb, (bv, bm)) in blocks.into_iter().enumerate() {
            let (n0, n1) = (cb * NB, ((cb + 1) * NB).min(n));
            let nb = n1 - n0;
            for r in 0..t {
                yv[r * n + n0..r * n + n1].copy_from_slice(&bv[r * nb..(r + 1) * nb]);
                ym[r * n + n0..r * n + n1].copy_from_slice(&bm[r * nb..(r + 1) * nb]);
            }
        }
        Aw { v: yv, m: ym }
    }

    /// Unpack row `j` (`k` codes, `k % 16 == 0`) from a borrowed slice of MLX-packed 2-bit ternary words (`c + 1`).
    #[inline]
    pub fn unpack_packed_row(words: &[u32], j: usize, k: usize, out: &mut [i8]) {
        for (i, &word) in words[j * k / 16..(j + 1) * k / 16].iter().enumerate() {
            for l in 0..16 {
                out[16 * i + l] = ((word >> (2 * l)) & 3) as i8 - 1;
            }
        }
    }

    /// Single-unpack 4-stream ternary GEMM over `Zm` from borrowed packed words (zero clone of weight storage).
    pub fn gemm_zm_packed(words: &[u32], q: &[i128], n: usize, k: usize, x: &Aw<Zm>, t: usize) -> Aw<Zm> {
        assert_eq!(16 * words.len(), n * k);
        gemm_zm_with(q, n, k, x, t, |j, row| unpack_packed_row(words, j, k, row))
    }

    /// Single-unpack 4-stream ternary GEMM over `Zm`: unpacks each 2-bit `Codes` row ONCE and accumulates
    /// `(v.p, v.q, m.p, m.q)` in one `par_map` pass using three 21-bit `i32` limbs per 61-bit element
    /// (`|sum_{c<128} code * limb| <= 2^28 < i32::MAX`, auto-vectorizing cleanly on AVX2 and ARM64 SIMD).
    pub fn gemm_zm_aw(codes: &Codes, q: &[i128], n: usize, k: usize, x: &Aw<Zm>, t: usize) -> Aw<Zm> {
        assert_eq!(codes.len(k), n * k);
        gemm_zm_with(q, n, k, x, t, |j, row| codes.row(j, k, row))
    }

    fn gemm_zm_with(q: &[i128], n: usize, k: usize, x: &Aw<Zm>, t: usize, row_fn: impl Fn(usize, &mut [i8]) + Sync) -> Aw<Zm> {
        let g = k / GROUP;
        assert_eq!(x.len(), t * k);
        let qp: Vec<u64> = q.iter().map(|&v| Fp61::from_i128(v)).collect();
        let qq: Vec<u64> = q.iter().map(|&v| Fm61::from_i128(v)).collect();
        let mut limbs = vec![0i32; t * 12 * k];
        const M21: u64 = (1u64 << 21) - 1;
        for r in 0..t {
            let base = r * 12 * k;
            for c in 0..k {
                let (vp, vq) = x.v[r * k + c];
                let (mp, mq) = x.m[r * k + c];
                for (s, &v) in [vp, vq, mp, mq].iter().enumerate() {
                    let sb = base + s * 3 * k;
                    limbs[sb + c] = (v & M21) as i32;
                    limbs[sb + k + c] = ((v >> 21) & M21) as i32;
                    limbs[sb + 2 * k + c] = (v >> 42) as i32;
                }
            }
        }
        const NB: usize = 32;
        let blocks = par_map(n.div_ceil(NB), |cb| {
            let (n0, n1) = (cb * NB, ((cb + 1) * NB).min(n));
            let nb = n1 - n0;
            let mut out_v = vec![(0u64, 0u64); t * nb];
            let mut out_m = vec![(0u64, 0u64); t * nb];
            let mut row_i8 = vec![0i8; k];
            let mut row = vec![0i32; k];
            for j in n0..n1 {
                row_fn(j, &mut row_i8);
                for c in 0..k {
                    row[c] = row_i8[c] as i32;
                }
                let qpr = &qp[j * g..(j + 1) * g];
                let qqr = &qq[j * g..(j + 1) * g];
                for r in 0..t {
                    let base = r * 12 * k;
                    let (mut avp, mut avq, mut amp, mut amq) = (0u64, 0u64, 0u64, 0u64);
                    for gi in 0..g {
                        let go = gi * GROUP;
                        let cs = &row[go..go + GROUP];
                        let mut p = [0i128; 4];
                        for s in 0..4 {
                            let sb = base + s * 3 * k + go;
                            let l0 = &limbs[sb..sb + GROUP];
                            let l1 = &limbs[sb + k..sb + k + GROUP];
                            let l2 = &limbs[sb + 2 * k..sb + 2 * k + GROUP];
                            let (mut s0, mut s1, mut s2) = (0i32, 0i32, 0i32);
                            for c in 0..GROUP {
                                let w = cs[c];
                                s0 += w * l0[c];
                                s1 += w * l1[c];
                                s2 += w * l2[c];
                            }
                            p[s] = (s0 as i128) + ((s1 as i128) << 21) + ((s2 as i128) << 42);
                        }
                        let (gp, gq) = (qpr[gi], qqr[gi]);
                        avp = Fp61::add(avp, Fp61::mul(Fp61::from_i128(p[0]), gp));
                        avq = Fm61::add(avq, Fm61::mul(Fm61::from_i128(p[1]), gq));
                        amp = Fp61::add(amp, Fp61::mul(Fp61::from_i128(p[2]), gp));
                        amq = Fm61::add(amq, Fm61::mul(Fm61::from_i128(p[3]), gq));
                    }
                    let idx = r * nb + (j - n0);
                    out_v[idx] = (avp, avq);
                    out_m[idx] = (amp, amq);
                }
            }
            (out_v, out_m)
        });
        let mut yv = vec![(0u64, 0u64); t * n];
        let mut ym = vec![(0u64, 0u64); t * n];
        for (cb, (bv, bm)) in blocks.into_iter().enumerate() {
            let (n0, n1) = (cb * NB, ((cb + 1) * NB).min(n));
            let nb = n1 - n0;
            for r in 0..t {
                yv[r * n + n0..r * n + n1].copy_from_slice(&bv[r * nb..(r + 1) * nb]);
                ym[r * n + n0..r * n + n1].copy_from_slice(&bm[r * nb..(r + 1) * nb]);
            }
        }
        Aw { v: yv, m: ym }
    }

    /// Single-unpack 6-stream ternary GEMM over `ZmExt2` from borrowed packed words (zero clone of weight storage).
    pub fn gemm_zm_ext2_packed(words: &[u32], q: &[i128], n: usize, k: usize, x: &AwExt2, t: usize) -> AwExt2 {
        assert_eq!(16 * words.len(), n * k);
        gemm_zm_ext2_with(q, n, k, x, t, |j, row| unpack_packed_row(words, j, k, row))
    }

    /// Single-unpack 6-stream ternary GEMM over `ZmExt2`: unpacks each 2-bit `Codes` row ONCE and accumulates
    /// `(v.p, v.q, m0.p, m0.q, m1.p, m1.q)` in one `par_map` pass using three 21-bit `i32` limbs per 61-bit element.
    pub fn gemm_zm_ext2_aw(codes: &Codes, q: &[i128], n: usize, k: usize, x: &AwExt2, t: usize) -> AwExt2 {
        assert_eq!(codes.len(k), n * k);
        gemm_zm_ext2_with(q, n, k, x, t, |j, row| codes.row(j, k, row))
    }

    fn gemm_zm_ext2_with(q: &[i128], n: usize, k: usize, x: &AwExt2, t: usize, row_fn: impl Fn(usize, &mut [i8]) + Sync) -> AwExt2 {
        let g = k / GROUP;
        assert_eq!(x.len(), t * k);
        let qp: Vec<u64> = q.iter().map(|&v| Fp61::from_i128(v)).collect();
        let qq: Vec<u64> = q.iter().map(|&v| Fm61::from_i128(v)).collect();
        let mut limbs = vec![0i32; t * 18 * k];
        const M21: u64 = (1u64 << 21) - 1;
        for r in 0..t {
            let base = r * 18 * k;
            for c in 0..k {
                let (vp, vq) = x.v[r * k + c];
                let ((mp0, mq0), (mp1, mq1)) = x.m[r * k + c];
                for (s, &v) in [vp, vq, mp0, mq0, mp1, mq1].iter().enumerate() {
                    let sb = base + s * 3 * k;
                    limbs[sb + c] = (v & M21) as i32;
                    limbs[sb + k + c] = ((v >> 21) & M21) as i32;
                    limbs[sb + 2 * k + c] = (v >> 42) as i32;
                }
            }
        }
        const NB: usize = 32;
        let blocks = par_map(n.div_ceil(NB), |cb| {
            let (n0, n1) = (cb * NB, ((cb + 1) * NB).min(n));
            let nb = n1 - n0;
            let mut out_v = vec![(0u64, 0u64); t * nb];
            let mut out_m = vec![ext2::zm_ext2_zero(); t * nb];
            let mut row_i8 = vec![0i8; k];
            let mut row = vec![0i32; k];
            for j in n0..n1 {
                row_fn(j, &mut row_i8);
                for c in 0..k {
                    row[c] = row_i8[c] as i32;
                }
                let qpr = &qp[j * g..(j + 1) * g];
                let qqr = &qq[j * g..(j + 1) * g];
                for r in 0..t {
                    let base = r * 18 * k;
                    let (mut avp, mut avq, mut amp0, mut amq0, mut amp1, mut amq1) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
                    for gi in 0..g {
                        let go = gi * GROUP;
                        let cs = &row[go..go + GROUP];
                        let mut p = [0i128; 6];
                        for s in 0..6 {
                            let sb = base + s * 3 * k + go;
                            let l0 = &limbs[sb..sb + GROUP];
                            let l1 = &limbs[sb + k..sb + k + GROUP];
                            let l2 = &limbs[sb + 2 * k..sb + 2 * k + GROUP];
                            let (mut s0, mut s1, mut s2) = (0i32, 0i32, 0i32);
                            for c in 0..GROUP {
                                let w = cs[c];
                                s0 += w * l0[c];
                                s1 += w * l1[c];
                                s2 += w * l2[c];
                            }
                            p[s] = (s0 as i128) + ((s1 as i128) << 21) + ((s2 as i128) << 42);
                        }
                        let (gp, gq) = (qpr[gi], qqr[gi]);
                        avp = Fp61::add(avp, Fp61::mul(Fp61::from_i128(p[0]), gp));
                        avq = Fm61::add(avq, Fm61::mul(Fm61::from_i128(p[1]), gq));
                        amp0 = Fp61::add(amp0, Fp61::mul(Fp61::from_i128(p[2]), gp));
                        amq0 = Fm61::add(amq0, Fm61::mul(Fm61::from_i128(p[3]), gq));
                        amp1 = Fp61::add(amp1, Fp61::mul(Fp61::from_i128(p[4]), gp));
                        amq1 = Fm61::add(amq1, Fm61::mul(Fm61::from_i128(p[5]), gq));
                    }
                    let idx = r * nb + (j - n0);
                    out_v[idx] = (avp, avq);
                    out_m[idx] = ((amp0, amq0), (amp1, amq1));
                }
            }
            (out_v, out_m)
        });
        let mut yv = vec![(0u64, 0u64); t * n];
        let mut ym = vec![ext2::zm_ext2_zero(); t * n];
        for (cb, (bv, bm)) in blocks.into_iter().enumerate() {
            let (n0, n1) = (cb * NB, ((cb + 1) * NB).min(n));
            let nb = n1 - n0;
            for r in 0..t {
                yv[r * n + n0..r * n + n1].copy_from_slice(&bv[r * nb..(r + 1) * nb]);
                ym[r * n + n0..r * n + n1].copy_from_slice(&bm[r * nb..(r + 1) * nb]);
            }
        }
        AwExt2 { v: yv, m: ym }
    }

    /// Multithreaded cache-blocked matrix multiplication over prime plane `F`: `X (m x k) * Y` (`k x n`, or `n x k`
    /// when `ytrans` is set). Uses `k`-partitioning on small-output GEMVs (such as `T = 1` LoRA), 4-row unrolled IKJ
    /// tiles for row-major `Y`, and 4x4 register-blocked tiles for transposed `Y`.
    pub fn matmul_plane<F: Plane>(x: &[u64], y: &[u64], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<u64> {
        assert_eq!(x.len(), m * k);
        assert_eq!(y.len(), if ytrans { n * k } else { k * n });
        if m == 0 || n == 0 || k == 0 {
            return vec![0u64; m * n];
        }
        let nth = crate::par::num_threads().max(1);
        if m * n <= 256 && k >= 512 && nth > 1 {
            let chunks = nth.min(k / 256).max(1);
            let step = k.div_ceil(chunks);
            let parts = par_map(chunks, |ci| {
                let (k0, k1) = (ci * step, ((ci + 1) * step).min(k));
                let mut out = vec![0u64; m * n];
                if k0 >= k1 {
                    return out;
                }
                if !ytrans {
                    let mut acc = vec![0u128; n];
                    for i in 0..m {
                        let or = &mut out[i * n..(i + 1) * n];
                        let mut t0 = k0;
                        while t0 < k1 {
                            let t1 = (t0 + 32).min(k1);
                            acc.fill(0);
                            for t in t0..t1 {
                                let xv = x[i * k + t] as u128;
                                let yr = &y[t * n..(t + 1) * n];
                                for j in 0..n {
                                    acc[j] += xv * yr[j] as u128;
                                }
                            }
                            for j in 0..n {
                                or[j] = F::add(or[j], F::fold(acc[j]));
                            }
                            t0 = t1;
                        }
                    }
                } else {
                    for i in 0..m {
                        let xr = &x[i * k..(i + 1) * k];
                        for j in 0..n {
                            let yr = &y[j * k..(j + 1) * k];
                            let mut res = 0u64;
                            let mut t0 = k0;
                            while t0 < k1 {
                                let t1 = (t0 + 32).min(k1);
                                let mut acc = 0u128;
                                for t in t0..t1 {
                                    acc += xr[t] as u128 * yr[t] as u128;
                                }
                                res = F::add(res, F::fold(acc));
                                t0 = t1;
                            }
                            out[i * n + j] = res;
                        }
                    }
                }
                out
            });
            let mut out = vec![0u64; m * n];
            for p in parts {
                for (a, b) in out.iter_mut().zip(p) {
                    *a = F::add(*a, b);
                }
            }
            return out;
        }
        let mb = if m >= 64 { 16 } else if m >= 16 { 8 } else { m };
        let nb = if n >= 64 { 32 } else if n >= 16 { 16 } else { n };
        let mt = m.div_ceil(mb);
        let nt = n.div_ceil(nb);
        let tiles = mt * nt;
        let eval_tile = |tid: usize| -> Vec<u64> {
            let (mi, ni) = (tid / nt, tid % nt);
            let (i0, i1) = (mi * mb, ((mi + 1) * mb).min(m));
            let (j0, j1) = (ni * nb, ((ni + 1) * nb).min(n));
            let (lm, ln) = (i1 - i0, j1 - j0);
            let mut out = vec![0u64; lm * ln];
            if !ytrans {
                let mut ii = 0;
                while ii + 4 <= lm {
                    let (mut a0, mut a1, mut a2, mut a3) = ([0u128; 32], [0u128; 32], [0u128; 32], [0u128; 32]);
                    let (r0, r1, r2, r3) = ((i0 + ii) * k, (i0 + ii + 1) * k, (i0 + ii + 2) * k, (i0 + ii + 3) * k);
                    let mut t0 = 0;
                    while t0 < k {
                        let t1 = (t0 + 32).min(k);
                        for jj in 0..ln {
                            a0[jj] = 0;
                            a1[jj] = 0;
                            a2[jj] = 0;
                            a3[jj] = 0;
                        }
                        for t in t0..t1 {
                            let (x0, x1, x2, x3) = (x[r0 + t] as u128, x[r1 + t] as u128, x[r2 + t] as u128, x[r3 + t] as u128);
                            let yr = &y[t * n + j0..t * n + j1];
                            for jj in 0..ln {
                                let yv = yr[jj] as u128;
                                a0[jj] += x0 * yv;
                                a1[jj] += x1 * yv;
                                a2[jj] += x2 * yv;
                                a3[jj] += x3 * yv;
                            }
                        }
                        for jj in 0..ln {
                            out[ii * ln + jj] = F::add(out[ii * ln + jj], F::fold(a0[jj]));
                            out[(ii + 1) * ln + jj] = F::add(out[(ii + 1) * ln + jj], F::fold(a1[jj]));
                            out[(ii + 2) * ln + jj] = F::add(out[(ii + 2) * ln + jj], F::fold(a2[jj]));
                            out[(ii + 3) * ln + jj] = F::add(out[(ii + 3) * ln + jj], F::fold(a3[jj]));
                        }
                        t0 = t1;
                    }
                    ii += 4;
                }
                while ii < lm {
                    let mut a0 = [0u128; 32];
                    let r0 = (i0 + ii) * k;
                    let mut t0 = 0;
                    while t0 < k {
                        let t1 = (t0 + 32).min(k);
                        for jj in 0..ln {
                            a0[jj] = 0;
                        }
                        for t in t0..t1 {
                            let x0 = x[r0 + t] as u128;
                            let yr = &y[t * n + j0..t * n + j1];
                            for jj in 0..ln {
                                a0[jj] += x0 * yr[jj] as u128;
                            }
                        }
                        for jj in 0..ln {
                            out[ii * ln + jj] = F::add(out[ii * ln + jj], F::fold(a0[jj]));
                        }
                        t0 = t1;
                    }
                    ii += 1;
                }
            } else {
                let mut ii = 0;
                while ii < lm {
                    let im = (lm - ii).min(4);
                    let mut jj = 0;
                    while jj < ln {
                        let jn = (ln - jj).min(4);
                        let mut res = [[0u64; 4]; 4];
                        let mut t0 = 0;
                        while t0 < k {
                            let t1 = (t0 + 32).min(k);
                            let mut acc = [[0u128; 4]; 4];
                            for t in t0..t1 {
                                let mut xv = [0u128; 4];
                                let mut yv = [0u128; 4];
                                for a in 0..im {
                                    xv[a] = x[(i0 + ii + a) * k + t] as u128;
                                }
                                for b in 0..jn {
                                    yv[b] = y[(j0 + jj + b) * k + t] as u128;
                                }
                                for a in 0..im {
                                    for b in 0..jn {
                                        acc[a][b] += xv[a] * yv[b];
                                    }
                                }
                            }
                            for a in 0..im {
                                for b in 0..jn {
                                    res[a][b] = F::add(res[a][b], F::fold(acc[a][b]));
                                }
                            }
                            t0 = t1;
                        }
                        for a in 0..im {
                            for b in 0..jn {
                                out[(ii + a) * ln + (jj + b)] = res[a][b];
                            }
                        }
                        jj += jn;
                    }
                    ii += im;
                }
            }
            out
        };
        let blocks: Vec<Vec<u64>> = if tiles > 1 && m * k * n >= 16_384 && nth > 1 {
            par_map(tiles, eval_tile)
        } else {
            (0..tiles).map(eval_tile).collect()
        };
        let mut out = vec![0u64; m * n];
        for (tid, blk) in blocks.into_iter().enumerate() {
            let (mi, ni) = (tid / nt, tid % nt);
            let (i0, i1) = (mi * mb, ((mi + 1) * mb).min(m));
            let (j0, j1) = (ni * nb, ((ni + 1) * nb).min(n));
            let ln = j1 - j0;
            for ii in 0..(i1 - i0) {
                out[(i0 + ii) * n + j0..(i0 + ii) * n + j1].copy_from_slice(&blk[ii * ln..(ii + 1) * ln]);
            }
        }
        out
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
