//! The BLS12-381 base field `Fp` and its quadratic extension `Fp2 = Fp[u]/(u^2 + 1)`.
//!
//! Elements are kept fully reduced in Montgomery form with `R = 2^392`, as fourteen
//! little-endian 28-bit limbs. SBF has no 128-bit multiply (a `u128` product is a
//! forty-instruction library call); with 28-bit limbs every partial product is one
//! native 64-bit multiplication, and a whole column of up to 28 products plus its
//! carry stays below `2^61`, so the Montgomery product (finely integrated product
//! scanning) accumulates without carries inside a column.
//!
//! An `Fp` normally holds `v R mod p`. A few call sites hold the plain integer `v`
//! instead (the `_plain` functions): Montgomery multiplication of a plain value by a
//! Montgomery one gives the plain product, which saves a conversion at each encoding
//! boundary.
//!
//! The curve constants given here as six 64-bit limbs are the Montgomery forms for
//! `R = 2^384` from the zkcrypto `bls12_381` crate 0.9.2 (`fp.rs`, `g2.rs`,
//! `hash_to_curve/map_g2.rs`), MIT OR Apache-2.0; [`Fp::mont`] converts them to this
//! representation at compile time.

/// p, as six little-endian 64-bit limbs.
const MODULUS_64: [u64; 6] = [
    0xb9fe_ffff_ffff_aaab,
    0x1eab_fffe_b153_ffff,
    0x6730_d2a0_f6b0_f624,
    0x6477_4b84_f385_12bf,
    0x4b1b_a7b6_434b_acd7,
    0x1a01_11ea_397f_e69a,
];

const N: usize = 14;
const W: u32 = 28;
const MASK: u64 = (1 << W) - 1;

/// A 384-bit little-endian integer as fourteen 28-bit limbs.
const fn split(v: &[u64; 6]) -> [u32; N] {
    let mut out = [0u32; N];
    let mut i = 0;
    while i < N {
        let bit = W as usize * i;
        let (word, off) = (bit / 64, bit % 64);
        let mut x = v[word] >> off;
        if off + W as usize > 64 && word + 1 < 6 {
            x |= v[word + 1] << (64 - off);
        }
        out[i] = (x & MASK) as u32;
        i += 1;
    }
    out
}

/// Fourteen 28-bit limbs (a value below 2^384) as six 64-bit limbs.
const fn join(v: &[u32; N]) -> [u64; 6] {
    let mut out = [0u64; 6];
    let mut i = 0;
    while i < N {
        let bit = W as usize * i;
        let (word, off) = (bit / 64, bit % 64);
        out[word] |= (v[i] as u64) << off;
        if off + W as usize > 64 && word + 1 < 6 {
            out[word + 1] |= (v[i] as u64) >> (64 - off);
        }
        i += 1;
    }
    out
}

const P: [u32; N] = split(&MODULUS_64);

/// -p^{-1} mod 2^28.
const PINV: u64 = 0x0ffc_fffd;

/// 2^784 mod p = R^2: Montgomery multiplication by it puts a raw value in Montgomery form.
const R2: [u32; N] = split(&[
    0x626d_1c34_5103_70ed,
    0xd65a_ec45_c53e_243d,
    0x4f36_a009_3317_d3b1,
    0x8c10_ea72_5d74_088b,
    0xd507_320a_7586_5d11,
    0x0c8d_4cc8_a759_fd5c,
]);

/// 2^1168 mod p = 2^384 R^2: multiplication by it gives the Montgomery form of `v 2^384`.
const R2_SHIFT_384: [u32; N] = split(&[
    0x9941_d94c_c4d1_dd0e,
    0xff56_8cb5_51c1_09f3,
    0x1cc8_ea98_0df0_c2b7,
    0xdbf7_6e0c_7686_2c67,
    0xcef5_27bf_47ae_37e1,
    0x0834_704d_56b3_b194,
]);

/// 2^400 mod p: multiplication by it turns a Montgomery form for 2^384 into one for 2^392.
const FROM_R384: [u32; N] = split(&[
    0x5635_0003_480e_6299,
    0x8670_deb2_699e_b128,
    0x0983_e84e_f669_7c98,
    0xe3e8_a053_a4e6_fe97,
    0x385c_20d3_23ec_f271,
    0x156d_a47f_1286_6eb6,
]);

/// The raw integer one.
const RAW_ONE: [u32; N] = {
    let mut one = [0u32; N];
    one[0] = 1;
    one
};

/// `a >= b`.
const fn geq(a: &[u32; N], b: &[u32; N]) -> bool {
    let mut i = N;
    while i > 0 {
        i -= 1;
        if a[i] != b[i] {
            return a[i] > b[i];
        }
    }
    true
}

/// `a - b` for `a >= b`.
const fn sub_p(a: &mut [u32; N], b: &[u32; N]) {
    let mut borrow = 0u32;
    let mut i = 0;
    while i < N {
        // a_i + 2^28 - b_i - borrow lies in [1, 2^29).
        let d = a[i].wrapping_add(1 << W).wrapping_sub(b[i]).wrapping_sub(borrow);
        a[i] = d & MASK as u32;
        borrow = 1 - (d >> W);
        i += 1;
    }
}

/// Column `K < N` of the Montgomery product: adds `a_j b_{K-j}` and `m_j p_{K-j}`, picks
/// `m_K` so the column vanishes mod 2^28, and returns the carry.
#[inline(always)]
const fn low_column<const K: usize>(a: &[u32; N], b: &[u32; N], m: &mut [u64; N], t: u64) -> u64 {
    let mut t = t;
    let mut j = 0;
    while j < K {
        t = t
            .wrapping_add((a[j] as u64).wrapping_mul(b[K - j] as u64))
            .wrapping_add(m[j].wrapping_mul(P[K - j] as u64));
        j += 1;
    }
    t = t.wrapping_add((a[K] as u64).wrapping_mul(b[0] as u64));
    let mk = ((t & MASK).wrapping_mul(PINV)) & MASK;
    m[K] = mk;
    t.wrapping_add(mk.wrapping_mul(P[0] as u64)) >> W
}

/// Column `K >= N`: writes limb `K - N` of the result and returns the carry.
#[inline(always)]
const fn high_column<const K: usize>(
    a: &[u32; N],
    b: &[u32; N],
    m: &[u64; N],
    u: &mut [u32; N],
    t: u64,
) -> u64 {
    let mut t = t;
    let mut j = K + 1 - N;
    while j < N {
        t = t
            .wrapping_add((a[j] as u64).wrapping_mul(b[K - j] as u64))
            .wrapping_add(m[j].wrapping_mul(P[K - j] as u64));
        j += 1;
    }
    u[K - N] = (t & MASK) as u32;
    t >> W
}

/// Montgomery multiplication `a b / 2^392 mod p` for `a b < p 2^392`, fully reduced.
///
/// Finely integrated product scanning: column `k` gathers `a_j b_{k-j}` and
/// `m_j p_{k-j}`, at most 28 products below 2^56 plus a carry below 2^37, so the
/// 64-bit accumulator never wraps; the wrapping operations only skip overflow checks.
/// Every column is its own instantiation so that its inner loop has a constant trip
/// count and unrolls.
const fn mont_mul(a: &[u32; N], b: &[u32; N]) -> [u32; N] {
    let mut m = [0u64; N];
    let mut u = [0u32; N];
    let mut t: u64 = 0;
    macro_rules! low {
        ($($k:literal)*) => { $( t = low_column::<$k>(a, b, &mut m, t); )* };
    }
    macro_rules! high {
        ($($k:literal)*) => { $( t = high_column::<$k>(a, b, &m, &mut u, t); )* };
    }
    low!(0 1 2 3 4 5 6 7 8 9 10 11 12 13);
    high!(14 15 16 17 18 19 20 21 22 23 24 25 26 27);
    // The result is below 2p < 2^392, so nothing is left in t.
    let _ = t;
    if geq(&u, &P) {
        sub_p(&mut u, &P);
    }
    u
}

/// An element of Fp in Montgomery form, fully reduced.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Fp([u32; N]);

impl Fp {
    pub(crate) const ZERO: Fp = Fp([0; N]);
    pub(crate) const ONE: Fp = Fp(mont_mul(&RAW_ONE, &R2));

    /// An element from zkcrypto Montgomery limbs (`v 2^384 mod p`).
    pub(crate) const fn mont(v: [u64; 6]) -> Fp {
        Fp(mont_mul(&split(&v), &FROM_R384))
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.0 == [0; N]
    }

    fn be_words(b: &[u8]) -> [u64; 6] {
        let mut w = [0u64; 6];
        for (i, word) in w.iter_mut().enumerate() {
            let at = 48 - 8 * (i + 1);
            let mut x = [0u8; 8];
            x.copy_from_slice(&b[at..at + 8]);
            *word = u64::from_be_bytes(x);
        }
        w
    }

    /// The canonical big-endian encoding `b` as an element, or `None` when `b >= p`.
    pub(crate) fn from_be(b: &[u8]) -> Option<Fp> {
        let raw = split(&Self::be_words(b));
        if geq(&raw, &P) {
            return None;
        }
        Some(Fp(mont_mul(&raw, &R2)))
    }

    /// The canonical big-endian encoding `b` as a plain integer, or `None` when `b >= p`.
    pub(crate) fn from_be_plain(b: &[u8]) -> Option<Fp> {
        let raw = split(&Self::be_words(b));
        (!geq(&raw, &P)).then_some(Fp(raw))
    }

    /// The reduction mod p of a 64-byte big-endian integer (RFC 9380 hash_to_field, L = 64).
    pub(crate) fn from_okm(b: &[u8; 64]) -> Fp {
        // b = hi 2^384 + lo with hi < 2^128 and lo < 2^384. Montgomery multiplication of
        // any integer below 2^392 by a reduced constant is exact (the product stays
        // below p R), so lo R2 / R and hi (2^384 R^2) / R are lo and hi 2^384 in
        // Montgomery form.
        let mut hi = [0u8; 48];
        hi[32..].copy_from_slice(&b[..16]);
        let lo = mont_mul(&split(&Self::be_words(&b[16..])), &R2);
        let hi = mont_mul(&split(&Self::be_words(&hi)), &R2_SHIFT_384);
        Fp(lo).add(&Fp(hi))
    }

    fn canonical(&self) -> [u32; N] {
        mont_mul(&self.0, &RAW_ONE)
    }

    /// The big-endian encoding of a plain integer.
    pub(crate) fn to_be_plain(&self, out: &mut [u8]) {
        let w = join(&self.0);
        for (i, word) in w.iter().enumerate() {
            let at = 48 - 8 * (i + 1);
            out[at..at + 8].copy_from_slice(&word.to_be_bytes());
        }
    }

    /// RFC 9380 sgn0 of the canonical value: its parity.
    pub(crate) fn sgn0(&self) -> bool {
        self.canonical()[0] & 1 == 1
    }

    pub(crate) fn add(&self, rhs: &Fp) -> Fp {
        let mut r = [0u32; N];
        let mut carry = 0u32;
        for (i, limb) in r.iter_mut().enumerate() {
            let s = self.0[i].wrapping_add(rhs.0[i]).wrapping_add(carry);
            *limb = s & MASK as u32;
            carry = s >> W;
        }
        // Both inputs are below p < 2^381, so the sum fits the fourteen limbs.
        if geq(&r, &P) {
            sub_p(&mut r, &P);
        }
        Fp(r)
    }

    /// `self + rhs` left in `[0, 2p)`: only an operand of [`Fp::mul`], whose product
    /// `(2p)^2 < p 2^392` keeps the Montgomery reduction exact.
    fn add_unreduced(&self, rhs: &Fp) -> Fp {
        let mut r = [0u32; N];
        let mut carry = 0u32;
        for (i, limb) in r.iter_mut().enumerate() {
            let s = self.0[i].wrapping_add(rhs.0[i]).wrapping_add(carry);
            *limb = s & MASK as u32;
            carry = s >> W;
        }
        Fp(r)
    }

    pub(crate) fn sub(&self, rhs: &Fp) -> Fp {
        let mut r = self.0;
        if geq(&r, &rhs.0) {
            sub_p(&mut r, &rhs.0);
            Fp(r)
        } else {
            // p - (rhs - self)
            let mut d = rhs.0;
            sub_p(&mut d, &self.0);
            let mut q = P;
            sub_p(&mut q, &d);
            Fp(q)
        }
    }

    pub(crate) fn neg(&self) -> Fp {
        Fp::ZERO.sub(self)
    }

    pub(crate) fn double(&self) -> Fp {
        self.add(self)
    }

    pub(crate) fn mul(&self, rhs: &Fp) -> Fp {
        Fp(mont_mul(&self.0, &rhs.0))
    }
}

/// Encoding from Montgomery form and exponentiation, for off-chain hint generation.
#[cfg(not(target_os = "solana"))]
impl Fp {
    /// The canonical big-endian encoding.
    pub(crate) fn to_be(&self, out: &mut [u8]) {
        Fp(self.canonical()).to_be_plain(out)
    }

    pub(crate) fn square(&self) -> Fp {
        self.mul(self)
    }

    /// `self^e` for a little-endian 64-bit-limb exponent.
    pub(crate) fn pow(&self, e: &[u64; 6]) -> Fp {
        let mut r = Fp::ONE;
        for limb in e.iter().rev() {
            for i in (0..64).rev() {
                r = r.square();
                if (limb >> i) & 1 == 1 {
                    r = r.mul(self);
                }
            }
        }
        r
    }

    /// p shifted right by `k` bits, minus `sub`.
    fn p_shr(k: u32, sub: u64) -> [u64; 6] {
        let mut e = MODULUS_64;
        let (lo, borrow) = e[0].overflowing_sub(sub);
        e[0] = lo;
        debug_assert!(!borrow);
        for _ in 0..k {
            for i in 0..6 {
                let next = if i < 5 { e[i + 1] << 63 } else { 0 };
                e[i] = (e[i] >> 1) | next;
            }
        }
        e
    }

    pub(crate) fn invert(&self) -> Option<Fp> {
        if self.is_zero() {
            return None;
        }
        Some(self.pow(&Self::p_shr(0, 2)))
    }

    /// `(p - 3) / 4`, which is `p >> 2` since p = 3 mod 4.
    pub(crate) fn exp_p_minus_3_over_4() -> [u64; 6] {
        Self::p_shr(2, 0)
    }

    /// `(p - 1) / 2`, which is `p >> 1`.
    pub(crate) fn exp_p_minus_1_over_2() -> [u64; 6] {
        Self::p_shr(1, 0)
    }
}

/// `c0 + c1 * u` with `u^2 = -1`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Fp2 {
    pub(crate) c0: Fp,
    pub(crate) c1: Fp,
}

impl Fp2 {
    pub(crate) const ZERO: Fp2 = Fp2 { c0: Fp::ZERO, c1: Fp::ZERO };
    pub(crate) const ONE: Fp2 = Fp2 { c0: Fp::ONE, c1: Fp::ZERO };
    /// One as a plain integer.
    pub(crate) const PLAIN_ONE: Fp2 = Fp2 { c0: Fp(RAW_ONE), c1: Fp::ZERO };

    pub(crate) const fn mont(c0: [u64; 6], c1: [u64; 6]) -> Fp2 {
        Fp2 { c0: Fp::mont(c0), c1: Fp::mont(c1) }
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.c0.is_zero() && self.c1.is_zero()
    }

    /// The 96-byte big-endian encoding `c1 || c0` used by Zcash, the IETF drafts and
    /// SIMD-0388, or `None` when either half is not canonical.
    pub(crate) fn from_be(b: &[u8]) -> Option<Fp2> {
        Some(Fp2 { c1: Fp::from_be(&b[..48])?, c0: Fp::from_be(&b[48..96])? })
    }

    /// [`Fp2::from_be`] without the conversion to Montgomery form.
    pub(crate) fn from_be_plain(b: &[u8]) -> Option<Fp2> {
        Some(Fp2 { c1: Fp::from_be_plain(&b[..48])?, c0: Fp::from_be_plain(&b[48..96])? })
    }

    /// The 96-byte big-endian encoding `c1 || c0` of a plain value.
    pub(crate) fn to_be_plain(&self, out: &mut [u8]) {
        self.c1.to_be_plain(&mut out[..48]);
        self.c0.to_be_plain(&mut out[48..96]);
    }

    /// RFC 9380 sgn0 for m = 2.
    pub(crate) fn sgn0(&self) -> bool {
        let sign_0 = self.c0.sgn0();
        let zero_0 = self.c0.is_zero();
        sign_0 || (zero_0 && self.c1.sgn0())
    }

    pub(crate) fn add(&self, rhs: &Fp2) -> Fp2 {
        Fp2 { c0: self.c0.add(&rhs.c0), c1: self.c1.add(&rhs.c1) }
    }

    pub(crate) fn sub(&self, rhs: &Fp2) -> Fp2 {
        Fp2 { c0: self.c0.sub(&rhs.c0), c1: self.c1.sub(&rhs.c1) }
    }

    pub(crate) fn double(&self) -> Fp2 {
        self.add(self)
    }

    pub(crate) fn neg(&self) -> Fp2 {
        Fp2 { c0: self.c0.neg(), c1: self.c1.neg() }
    }

    /// The p-power Frobenius map, which is conjugation.
    pub(crate) fn conjugate(&self) -> Fp2 {
        Fp2 { c0: self.c0, c1: self.c1.neg() }
    }

    pub(crate) fn mul(&self, rhs: &Fp2) -> Fp2 {
        // Karatsuba: three base-field multiplications.
        let v0 = self.c0.mul(&rhs.c0);
        let v1 = self.c1.mul(&rhs.c1);
        let s = self.c0.add_unreduced(&self.c1).mul(&rhs.c0.add_unreduced(&rhs.c1));
        Fp2 { c0: v0.sub(&v1), c1: s.sub(&v0).sub(&v1) }
    }

    pub(crate) fn mul_fp(&self, rhs: &Fp) -> Fp2 {
        Fp2 { c0: self.c0.mul(rhs), c1: self.c1.mul(rhs) }
    }

    pub(crate) fn square(&self) -> Fp2 {
        // (c0 + c1 u)^2 = (c0 + c1)(c0 - c1) + 2 c0 c1 u.
        let a = self.c0.add_unreduced(&self.c1);
        let b = self.c0.sub(&self.c1);
        let c = self.c0.mul(&self.c1);
        Fp2 { c0: a.mul(&b), c1: c.double() }
    }
}

/// RFC 9380 sgn0 of an `Fp2` from its canonical 96-byte encoding `c1 || c0`.
pub(crate) fn sgn0_be(b: &[u8]) -> bool {
    let c0_odd = b[95] & 1 == 1;
    let c0_zero = b[48..96].iter().all(|&x| x == 0);
    c0_odd || (c0_zero && b[47] & 1 == 1)
}

#[cfg(not(target_os = "solana"))]
impl Fp2 {
    /// The canonical 96-byte big-endian encoding `c1 || c0`.
    pub(crate) fn to_be(&self, out: &mut [u8]) {
        self.c1.to_be(&mut out[..48]);
        self.c0.to_be(&mut out[48..96]);
    }

    pub(crate) fn pow(&self, e: &[u64; 6]) -> Fp2 {
        let mut r = Fp2::ONE;
        for limb in e.iter().rev() {
            for i in (0..64).rev() {
                r = r.square();
                if (limb >> i) & 1 == 1 {
                    r = r.mul(self);
                }
            }
        }
        r
    }

    pub(crate) fn invert(&self) -> Option<Fp2> {
        // 1 / (c0 + c1 u) = (c0 - c1 u) / (c0^2 + c1^2).
        let n = self.c0.square().add(&self.c1.square()).invert()?;
        Some(Fp2 { c0: self.c0.mul(&n), c1: self.c1.neg().mul(&n) })
    }

    /// A square root, or `None` for a non-square (Adj and Rodriguez-Henriquez,
    /// "Square root computation over even extension fields", Algorithm 9, p = 3 mod 4).
    /// The result is checked by squaring.
    pub(crate) fn sqrt(&self) -> Option<Fp2> {
        if self.is_zero() {
            return Some(Fp2::ZERO);
        }
        let a1 = self.pow(&Fp::exp_p_minus_3_over_4());
        let alpha = a1.square().mul(self);
        let x0 = a1.mul(self);
        let minus_one = Fp2::ONE.neg();
        let x = if alpha == minus_one {
            // i * x0
            Fp2 { c0: x0.c1.neg(), c1: x0.c0 }
        } else {
            let b = alpha.add(&Fp2::ONE).pow(&Fp::exp_p_minus_1_over_2());
            b.mul(&x0)
        };
        (x.square() == *self).then_some(x)
    }
}
