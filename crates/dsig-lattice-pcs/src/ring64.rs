//! `R_{p61} = Z_{p61}[X] / (X^64 + 1)` arithmetic, 64-point negacyclic NTT, centered integer
//! lifting in `(-p61/2, p61/2]`, `l_1` / `l_2` / `l_inf` / operator norms, and 61-bit wire packing.

use std::sync::OnceLock;

use dsig_field::fp::{Fp, P};

pub const RING_DIM: usize = 64;
/// Exact bitpacked wire byte width of one `Ring64` element (`64 * 61 = 3904` bits = `488` bytes).
pub const RING_WIRE_BYTES: usize = 488;
const HALF_P: u64 = (P - 1) / 2;

/// Coefficient-basis element `sum_{i=0..63} c[i] * X^i` of `R_{p61} = Z_{p61}[X]/(X^64 + 1)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ring64Coeff(pub [Fp; RING_DIM]);

/// NTT-basis element `(f(psi^(2j+1)))_{j=0..63}` of `R_{p61}`, where `psi^64 = -1 (mod p61)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ring64Ntt(pub [Fp; RING_DIM]);

struct NttTables {
    psi_pow: [Fp; RING_DIM],
    inv_psi_scaled: [Fp; RING_DIM],
    omega_stages: [[Fp; RING_DIM / 2]; 6],
    cos_table: [[f64; RING_DIM]; RING_DIM],
    sin_table: [[f64; RING_DIM]; RING_DIM],
}

fn tables() -> &'static NttTables {
    static TAB: OnceLock<NttTables> = OnceLock::new();
    TAB.get_or_init(|| {
        let psi = Fp::two_adic_generator(7); // primitive 128-th root: psi^64 = -1
        let psi_inv = psi.inverse();
        let inv_n = Fp::new(RING_DIM as u64).inverse();
        let mut psi_pow = [Fp::ZERO; RING_DIM];
        let mut inv_psi_scaled = [Fp::ZERO; RING_DIM];
        let (mut cur, mut cur_inv) = (Fp::ONE, inv_n);
        for i in 0..RING_DIM {
            psi_pow[i] = cur;
            inv_psi_scaled[i] = cur_inv;
            cur *= psi;
            cur_inv *= psi_inv;
        }
        let mut omega_stages = [[Fp::ONE; RING_DIM / 2]; 6];
        for s in 0..6 {
            let len = 2usize << s;
            let w_len = Fp::two_adic_generator(s + 1);
            let mut w = Fp::ONE;
            for j in 0..(len / 2) {
                omega_stages[s][j] = w;
                w *= w_len;
            }
        }
        let mut cos_table = [[0.0f64; RING_DIM]; RING_DIM];
        let mut sin_table = [[0.0f64; RING_DIM]; RING_DIM];
        for j in 0..RING_DIM {
            let theta = core::f64::consts::PI * ((2 * j + 1) as f64) / (RING_DIM as f64);
            for k in 0..RING_DIM {
                let angle = theta * (k as f64);
                cos_table[j][k] = angle.cos();
                sin_table[j][k] = angle.sin();
            }
        }
        NttTables { psi_pow, inv_psi_scaled, omega_stages, cos_table, sin_table }
    })
}

#[inline(always)]
pub const fn centered_fp(x: Fp) -> i64 {
    let v = x.value();
    if v <= HALF_P { v as i64 } else { -((P - v) as i64) }
}

/// Residue of any `i64` (`|x| <= 2^63`, so one shift-subtract reduction and no division).
#[inline(always)]
pub const fn fp_from_signed(x: i64) -> Fp {
    let m = Fp::new(x.unsigned_abs());
    if x >= 0 { m } else { Fp::ZERO.sub_c(m) }
}

/// Residue of `x` with `|x| < p` (balanced digits, folded short vectors): no reduction at all.
#[inline(always)]
pub fn fp_from_small(x: i64) -> Fp {
    let m = x.unsigned_abs();
    debug_assert!(m < P);
    Fp::from_canonical(if x >= 0 { m } else { P - m }).expect("|x| < p")
}

/// One balanced base-`2^bits` digit: `(d, (cur - d) >> bits)` with `d in (-2^(bits-1), 2^(bits-1)]`
/// and `d == cur (mod 2^bits)` (`cur & (2^bits - 1)` is `rem_euclid` in two's complement).
#[inline(always)]
pub const fn digit_pow2(cur: i64, bits: u32) -> (i64, i64) {
    let base = 1i64 << bits;
    let mut rem = cur & (base - 1);
    if rem > (base >> 1) {
        rem -= base;
    }
    (rem, (cur - rem) >> bits)
}

fn cyclic_ntt64(a: &mut [Fp; RING_DIM], stages: &[[Fp; RING_DIM / 2]; 6]) {
    let shift = usize::BITS - 6;
    for i in 0..RING_DIM {
        let j = i.reverse_bits() >> shift;
        if i < j {
            a.swap(i, j);
        }
    }
    for (s, tw) in stages.iter().enumerate() {
        let len = 2usize << s;
        let half = len / 2;
        for base in (0..RING_DIM).step_by(len) {
            for j in 0..half {
                let u = a[base + j];
                let v = a[base + j + half] * tw[j];
                a[base + j] = u + v;
                a[base + j + half] = u - v;
            }
        }
    }
}

impl Ring64Coeff {
    pub const ZERO: Self = Self([Fp::ZERO; RING_DIM]);

    pub fn from_signed(coeffs: [i64; RING_DIM]) -> Self {
        Self(coeffs.map(fp_from_signed))
    }

    pub fn from_constant_signed(c: i64) -> Self {
        let mut out = [Fp::ZERO; RING_DIM];
        out[0] = fp_from_signed(c);
        Self(out)
    }

    pub fn centered_coeffs(&self) -> [i64; RING_DIM] {
        self.0.map(centered_fp)
    }

    pub fn to_ntt(&self) -> Ring64Ntt {
        let tab = tables();
        let mut buf = [Fp::ZERO; RING_DIM];
        for i in 0..RING_DIM {
            buf[i] = self.0[i] * tab.psi_pow[i];
        }
        cyclic_ntt64(&mut buf, &tab.omega_stages);
        Ring64Ntt(buf)
    }

    pub fn norm_inf(&self) -> u64 {
        self.0.iter().map(|&c| centered_fp(c).unsigned_abs()).max().unwrap_or(0)
    }

    pub fn norm_l1(&self) -> u128 {
        self.0.iter().map(|&c| centered_fp(c).unsigned_abs() as u128).sum()
    }

    pub fn norm_l2_sq(&self) -> u128 {
        self.0.iter().map(|&c| {
            let v = centered_fp(c).unsigned_abs() as u128;
            v * v
        }).sum()
    }

    /// Complex Archimedean operator norm `max_{j < 32} |c(exp(i*pi*(2j+1)/64))|` (conjugate-symmetric,
    /// iterating only over nonzero coefficients `k` -> `5x` faster!).
    pub fn operator_norm_upper(&self) -> f64 {
        let tab = tables();
        let cf = self.centered_coeffs();
        let mut nz = [(0usize, 0.0f64); RING_DIM];
        let mut nnz = 0usize;
        for (k, &v) in cf.iter().enumerate() {
            if v != 0 {
                nz[nnz] = (k, v as f64);
                nnz += 1;
            }
        }
        let mut max_sq = 0.0f64;
        for j in 0..(RING_DIM / 2) {
            let (mut re, mut im) = (0.0f64, 0.0f64);
            for &(k, v) in &nz[..nnz] {
                re += v * tab.cos_table[j][k];
                im += v * tab.sin_table[j][k];
            }
            max_sq = max_sq.max(re * re + im * im);
        }
        max_sq.sqrt()
    }
}

impl Ring64Ntt {
    pub const ZERO: Self = Self([Fp::ZERO; RING_DIM]);
    pub const ONE: Self = Self([Fp::ONE; RING_DIM]);

    pub fn to_coeff(&self) -> Ring64Coeff {
        let tab = tables();
        let mut buf = self.0;
        cyclic_ntt64(&mut buf, &tab.omega_stages);
        buf[1..].reverse();
        for i in 0..RING_DIM {
            buf[i] *= tab.inv_psi_scaled[i];
        }
        Ring64Coeff(buf)
    }

    #[inline]
    pub fn add(&self, rhs: &Self) -> Self {
        let mut out = [Fp::ZERO; RING_DIM];
        for i in 0..RING_DIM {
            out[i] = self.0[i] + rhs.0[i];
        }
        Self(out)
    }

    /// In-place `self += rhs` (64 branch-free modular adds, no copy of the ring).
    #[inline]
    pub fn add_assign(&mut self, rhs: &Self) {
        for (a, &b) in self.0.iter_mut().zip(&rhs.0) {
            *a += b;
        }
    }

    #[inline]
    pub fn sub(&self, rhs: &Self) -> Self {
        let mut out = [Fp::ZERO; RING_DIM];
        for i in 0..RING_DIM {
            out[i] = self.0[i] - rhs.0[i];
        }
        Self(out)
    }

    #[inline]
    pub fn mul(&self, rhs: &Self) -> Self {
        let mut out = [Fp::ZERO; RING_DIM];
        for i in 0..RING_DIM {
            out[i] = self.0[i] * rhs.0[i];
        }
        Self(out)
    }

    #[inline]
    pub fn scale_fp(&self, s: Fp) -> Self {
        Self(self.0.map(|x| x * s))
    }

    /// Automorphism `sigma_{-1}(X) = -X^63`: sends slot `psi^(2j+1)` to `psi^(128 - (2j+1)) = psi^(2(63-j)+1)`.
    #[inline]
    pub fn conjugate(&self) -> Self {
        let mut out = [Fp::ZERO; RING_DIM];
        for j in 0..RING_DIM {
            out[j] = self.0[RING_DIM - 1 - j];
        }
        Self(out)
    }

    /// True iff all 64 NTT slots are nonzero in `F_{p61}` (i.e. `self` is a unit in `R_{p61}^*`).
    pub fn is_unit(&self) -> bool {
        self.0.iter().all(|&x| x != Fp::ZERO)
    }

    pub fn inverse(&self) -> Option<Self> {
        if !self.is_unit() {
            return None;
        }
        Some(Self(self.0.map(Fp::inverse)))
    }

    /// Pack 64 canonical `Fp61` slot residues (`< 2^61`) into `488` bytes (`3904` bits).
    pub fn to_wire_bytes(&self) -> [u8; RING_WIRE_BYTES] {
        let mut out = [0u8; RING_WIRE_BYTES];
        let mut bit_pos = 0usize;
        for &fp in &self.0 {
            let v = fp.value();
            for b in 0..61 {
                if (v >> b) & 1 == 1 {
                    out[bit_pos >> 3] |= 1u8 << (bit_pos & 7);
                }
                bit_pos += 1;
            }
        }
        out
    }

    /// Strict canonical decoding: rejects any 61-bit slot `>= p61`.
    pub fn from_wire_bytes(bytes: &[u8; RING_WIRE_BYTES]) -> Option<Self> {
        let mut slots = [Fp::ZERO; RING_DIM];
        let mut bit_pos = 0usize;
        for slot in &mut slots {
            let mut v = 0u64;
            for b in 0..61 {
                let bit = ((bytes[bit_pos >> 3] >> (bit_pos & 7)) & 1) as u64;
                v |= bit << b;
                bit_pos += 1;
            }
            *slot = Fp::from_canonical(v)?;
        }
        Some(Self(slots))
    }
}

/// Lazy-reduced NTT inner product `sum_k a[k] * b[k]` (`64` products per `reduce128`).
pub fn dot_ring_ntt(a: &[Ring64Ntt], b: &[Ring64Ntt]) -> Ring64Ntt {
    assert_eq!(a.len(), b.len());
    let mut total = Ring64Ntt::ZERO;
    for (ca, cb) in a.chunks(64).zip(b.chunks(64)) {
        let mut acc = [0u128; RING_DIM];
        for (x, y) in ca.iter().zip(cb) {
            for s in 0..RING_DIM {
                acc[s] += x.0[s].value() as u128 * y.0[s].value() as u128;
            }
        }
        for s in 0..RING_DIM {
            total.0[s] += Fp::from_u128(acc[s]);
        }
    }
    total
}

/// Balanced signed decomposition of a `Ring64Coeff` element into `limbs` base-`2^bits` short polynomials
/// with `||limb||_inf <= 2^(bits - 1)` and `sum_l 2^(bits*l) * limb[l] == self (mod p61)`.
pub fn decompose_balanced(elem: &Ring64Coeff, bits: u32, limbs: usize) -> Vec<Ring64Coeff> {
    let mut out = vec![Ring64Coeff::ZERO; limbs];
    decompose_balanced_into(elem, bits, &mut out);
    out
}

/// [`decompose_balanced`] into `out` (`out.len()` limbs, every one overwritten).
pub fn decompose_balanced_into(elem: &Ring64Coeff, bits: u32, out: &mut [Ring64Coeff]) {
    debug_assert!((1..32).contains(&bits));
    for (k, &c) in elem.0.iter().enumerate() {
        let mut cur = centered_fp(c);
        for limb in out.iter_mut() {
            let (d, next) = digit_pow2(cur, bits);
            limb.0[k] = fp_from_small(d);
            cur = next;
        }
        debug_assert_eq!(cur, 0, "value {c:?} exceeds {} limbs of 2^{bits}", out.len());
    }
}
