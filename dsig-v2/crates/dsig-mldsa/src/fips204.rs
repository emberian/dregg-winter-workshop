// SPDX-License-Identifier: AGPL-3.0-or-later
//! FIPS 204 `ML-DSA-44`, `ML-DSA-65` and `ML-DSA-87`: ring arithmetic, sampling, rounding, encodings,
//! seeded key generation, deterministic signing and verification.

use alloc::vec;
use alloc::vec::Vec;

use crate::ct::{ct_eq_bytes, ct_eq_u64, ct_lt_u64, ct_select_u64};
use crate::keccak::{
    KeccakState4x, KeccakState8x, Shake128, Shake256, keccak_f1600_x4, keccak_f1600_x8,
};
use crate::ntt;
use crate::wipe::{SecretBuffer, SecretBytes, volatile_fill};

/// FIPS 204 prime modulus $q = 8\_380\_417 = 2^{23} - 2^{13} + 1$.
pub const MLDSA_Q: u32 = 8_380_417;
/// Cyclotomic ring degree $N = 256$.
pub const MLDSA_N: usize = 256;
/// Public key dropped low-order bit count $d = 13$.
pub const MLDSA_D: u32 = 13;
/// Primitive 512th root of unity $\zeta = 1753 \bmod q$.
pub const MLDSA_ZETA: u32 = 1753;
/// $256^{-1} \bmod 8\_380\_417 = 8\_347\_681$.
pub const MLDSA_INV_256: u32 = 8_347_681;

#[inline]
pub const fn fq_add(a: u32, b: u32) -> u32 {
    let s = a + b;
    let ge = !ct_lt_u64(s as u64, MLDSA_Q as u64);
    ct_select_u64(ge, s.wrapping_sub(MLDSA_Q) as u64, s as u64) as u32
}

#[inline]
pub const fn fq_sub(a: u32, b: u32) -> u32 {
    let lt = ct_lt_u64(a as u64, b as u64);
    let d = a.wrapping_sub(b);
    ct_select_u64(lt, d.wrapping_add(MLDSA_Q) as u64, d as u64) as u32
}

/// Branchless, division-free Barrett modular multiplication mod $q = 8\_380\_417$:
/// For all $a, b < q$ ($a b < 2^{46}$), with
/// $M_{64} = \lfloor 2^{64} / 8\_380\_417 \rfloor = 2\_201\_154\_512\_929$,
/// $q_{\text{est}} = \lfloor (a b \cdot M_{64}) / 2^{64} \rfloor \in \{\lfloor ab/q \rfloor - 1, \lfloor ab/q \rfloor\}$,
/// so one branchless conditional subtraction of $q$ reduces `ab - q_est * q` into `[0, q)` with
/// zero hardware `div`/`rem` instructions.
#[inline]
pub const fn fq_mul(a: u32, b: u32) -> u32 {
    const BARRETT_M64: u128 = (1u128 << 64) / (MLDSA_Q as u128);
    let prod = (a as u64) * (b as u64);
    let q_est = (((prod as u128) * BARRETT_M64) >> 64) as u64;
    let rem = prod - q_est * (MLDSA_Q as u64);
    let ge = !ct_lt_u64(rem, MLDSA_Q as u64);
    ct_select_u64(ge, rem.wrapping_sub(MLDSA_Q as u64), rem) as u32
}

/// Branchless, division-free reduction of any `u64` modulo $q$, for unreduced
/// accumulators of secret products.
///
/// With $M_{64} = \lfloor 2^{64} / q \rfloor$ and $x < 2^{64}$, the estimate
/// $\lfloor x M_{64} / 2^{64} \rfloor$ is $\lfloor x/q \rfloor$ or one less (the
/// error is below $x / 2^{64} + 1 < 2$), so `x - q_est * q` lies in `[0, 2q)` and
/// one conditional subtraction finishes. The hardware `div` that `%` compiles
/// to has operand-dependent latency on most cores; this has none.
#[inline]
pub const fn fq_reduce_u64(x: u64) -> u32 {
    const BARRETT_M64: u128 = (1u128 << 64) / (MLDSA_Q as u128);
    let q_est = (((x as u128) * BARRETT_M64) >> 64) as u64;
    let rem = x - q_est * (MLDSA_Q as u64);
    let ge = !ct_lt_u64(rem, MLDSA_Q as u64);
    ct_select_u64(ge, rem.wrapping_sub(MLDSA_Q as u64), rem) as u32
}

const fn bitrev8(mut x: u8) -> u8 {
    let mut out = 0u8;
    let mut i = 0;
    while i < 8 {
        out = (out << 1) | (x & 1);
        x >>= 1;
        i += 1;
    }
    out
}

const fn fq_pow(mut base: u32, mut exp: u32) -> u32 {
    let mut acc = 1u32;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = fq_mul(acc, base);
        }
        base = fq_mul(base, base);
        exp >>= 1;
    }
    acc
}

const fn build_fips204_zetas() -> [u32; MLDSA_N] {
    let mut arr = [0u32; MLDSA_N];
    let mut i = 0usize;
    while i < MLDSA_N {
        let rev = bitrev8(i as u8) as u32;
        arr[i] = fq_pow(MLDSA_ZETA, rev);
        i += 1;
    }
    arr
}

/// FIPS 204 Appendix B bit-reversed NTT twiddle table (`ZETAS[i] = 1753^{BitRev_8(i)} mod q`).
pub(crate) const FIPS204_ZETAS: [u32; MLDSA_N] = build_fips204_zetas();

/// All three NIST FIPS 204 parameter sets (`ML-DSA-44`, `ML-DSA-65`, `ML-DSA-87`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MlDsaLevel {
    MlDsa44,
    MlDsa65,
    MlDsa87,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MlDsaParams {
    pub level: MlDsaLevel,
    pub k: usize,
    pub ell: usize,
    pub eta: u32,
    pub tau: usize,
    pub beta: u32,
    pub gamma1: u32,
    pub gamma2: u32,
    pub omega: usize,
    pub c_tilde_bytes: usize,
    pub z_poly_bytes: usize,
    pub w1_poly_bytes: usize,
    pub pk_bytes: usize,
    pub sig_bytes: usize,
}

impl MlDsaLevel {
    pub const fn params(self) -> MlDsaParams {
        match self {
            Self::MlDsa44 => MlDsaParams {
                level: self,
                k: 4,
                ell: 4,
                eta: 2,
                tau: 39,
                beta: 78,
                gamma1: 1 << 17,
                gamma2: (MLDSA_Q - 1) / 88,
                omega: 80,
                c_tilde_bytes: 32,
                z_poly_bytes: 576,  // 256 * 18 / 8
                w1_poly_bytes: 192, // 256 * 6 / 8
                pk_bytes: 32 + 4 * 320,
                sig_bytes: 32 + 4 * 576 + 80 + 4, // 2420 B
            },
            Self::MlDsa65 => MlDsaParams {
                level: self,
                k: 6,
                ell: 5,
                eta: 4,
                tau: 49,
                beta: 196,
                gamma1: 1 << 19,
                gamma2: (MLDSA_Q - 1) / 32,
                omega: 55,
                c_tilde_bytes: 48,
                z_poly_bytes: 640,  // 256 * 20 / 8
                w1_poly_bytes: 128, // 256 * 4 / 8
                pk_bytes: 32 + 6 * 320,
                sig_bytes: 48 + 5 * 640 + 55 + 6, // 3309 B
            },
            Self::MlDsa87 => MlDsaParams {
                level: self,
                k: 8,
                ell: 7,
                eta: 2,
                tau: 60,
                beta: 120,
                gamma1: 1 << 19,
                gamma2: (MLDSA_Q - 1) / 32,
                omega: 75,
                c_tilde_bytes: 64,
                z_poly_bytes: 640,
                w1_poly_bytes: 128,
                pk_bytes: 32 + 8 * 320,
                sig_bytes: 64 + 7 * 640 + 75 + 8, // 4627 B
            },
        }
    }
}

/// One nibble of `CoeffFromHalfByte` (FIPS 204 Algorithm 15) at `eta = 2`: `2 - (nibble mod 5)`
/// mod `q`, or `None` when the nibble is rejected.
const fn sample_eta2_nibble(nibble: u8) -> Option<u32> {
    if nibble >= 15 {
        return None;
    }
    let rem = (nibble % 5) as u32;
    Some(if rem <= 2 { 2 - rem } else { MLDSA_Q + 2 - rem })
}

/// Polynomial in $\mathcal{R}_q$ (standard coefficient order or NTT evaluation order).
/// Equality reads every coefficient whatever the values are: secret polynomials
/// (`s1`, `s2`, key shares) have this type.
#[derive(Clone)]
pub struct Poly256 {
    pub coeffs: [u32; MLDSA_N],
}

impl PartialEq for Poly256 {
    fn eq(&self, other: &Self) -> bool {
        let diff = self
            .coeffs
            .iter()
            .zip(&other.coeffs)
            .fold(0u32, |acc, (a, b)| acc | (a ^ b));
        ct_eq_u64(diff as u64, 0)
    }
}

impl Eq for Poly256 {}

impl Drop for Poly256 {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl Default for Poly256 {
    fn default() -> Self {
        Self::zero()
    }
}

impl core::fmt::Debug for Poly256 {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "Poly256([256 mod {}])", MLDSA_Q)
    }
}

impl Poly256 {
    pub const fn zero() -> Self {
        Self {
            coeffs: [0u32; MLDSA_N],
        }
    }

    pub fn zeroize(&mut self) {
        volatile_fill(&mut self.coeffs, 0);
    }

    pub fn add(&self, rhs: &Self) -> Self {
        let mut out = [0u32; MLDSA_N];
        for (out, (&left, &right)) in out.iter_mut().zip(self.coeffs.iter().zip(&rhs.coeffs)) {
            *out = fq_add(left, right);
        }
        Self { coeffs: out }
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        let mut out = [0u32; MLDSA_N];
        for (out, (&left, &right)) in out.iter_mut().zip(self.coeffs.iter().zip(&rhs.coeffs)) {
            *out = fq_sub(left, right);
        }
        Self { coeffs: out }
    }

    pub fn scale(&self, scalar: u32) -> Self {
        let mut out = [0u32; MLDSA_N];
        for (out, &value) in out.iter_mut().zip(&self.coeffs) {
            *out = fq_mul(value, scalar);
        }
        Self { coeffs: out }
    }

    /// Pointwise multiplication in the NTT domain (`Algorithm 45`, signed Montgomery).
    pub fn pointwise_mul(&self, rhs: &Self) -> Self {
        let mut out = [0u32; MLDSA_N];
        ntt::pointwise_mul(&mut out, &self.coeffs, &rhs.coeffs);
        Self { coeffs: out }
    }

    /// FIPS 204 Algorithm 41 forward `NTT` (Cooley-Tukey in place, no secret branches).
    pub fn ntt(&mut self) {
        ntt::ntt(&mut self.coeffs);
    }

    /// FIPS 204 Algorithm 42 inverse `NTT^{-1}` (Gentleman-Sande in place, no secret branches).
    pub fn inv_ntt(&mut self) {
        ntt::inv_ntt(&mut self.coeffs);
    }

    /// `Algorithm 41` as FIPS 204 writes it, which the tests compare [`Self::ntt`] with.
    #[cfg(test)]
    fn ntt_scalar_ref(&mut self) {
        let mut m = 0usize;
        let mut len = 128usize;
        while len >= 1 {
            let mut start = 0usize;
            while start < MLDSA_N {
                m += 1;
                let z = FIPS204_ZETAS[m];
                for j in start..(start + len) {
                    let t = fq_mul(z, self.coeffs[j + len]);
                    self.coeffs[j + len] = fq_sub(self.coeffs[j], t);
                    self.coeffs[j] = fq_add(self.coeffs[j], t);
                }
                start += 2 * len;
            }
            len >>= 1;
        }
    }

    /// `Algorithm 42` as FIPS 204 writes it, which the tests compare [`Self::inv_ntt`] with.
    #[cfg(test)]
    fn inv_ntt_scalar_ref(&mut self) {
        let mut m = 256usize;
        let mut len = 1usize;
        while len < MLDSA_N {
            let mut start = 0usize;
            while start < MLDSA_N {
                m -= 1;
                let z_neg = fq_sub(0, FIPS204_ZETAS[m]);
                for j in start..(start + len) {
                    let t = self.coeffs[j];
                    self.coeffs[j] = fq_add(t, self.coeffs[j + len]);
                    self.coeffs[j + len] = fq_mul(z_neg, fq_sub(t, self.coeffs[j + len]));
                }
                start += 2 * len;
            }
            len <<= 1;
        }
        for slot in &mut self.coeffs {
            *slot = fq_mul(*slot, MLDSA_INV_256);
        }
    }

    /// Constant-time centered infinity norm $\|f\|_\infty = \max_j |f_j \bmod^\pm q|$.
    pub fn inf_norm(&self) -> u32 {
        let half_q = (MLDSA_Q / 2) as u64;
        let mut max_v = 0u64;
        for &c in &self.coeffs {
            let c64 = c as u64;
            let gt = ct_lt_u64(half_q, c64);
            let abs_v = ct_select_u64(gt, (MLDSA_Q as u64) - c64, c64);
            let bigger = ct_lt_u64(max_v, abs_v);
            max_v = ct_select_u64(bigger, abs_v, max_v);
        }
        max_v as u32
    }

    /// Unbiased 23-bit FIPS 204 `RejNTTPoly` sampling from `SHAKE128` (`Algorithm 30`).
    pub fn rej_ntt_shake128(rho: &[u8; 32], col_j: u8, row_i: u8) -> Self {
        let mut sp = Shake128::new();
        sp.absorb(rho);
        sp.absorb(&[col_j, row_i]);
        sp.finalize(0x1F);

        let mut coeffs = [0u32; MLDSA_N];
        let mut idx = 0usize;
        let mut buf = [0u8; 168];
        while idx < MLDSA_N {
            sp.squeeze(&mut buf);
            let mut pos = 0usize;
            while pos + 3 <= buf.len() && idx < MLDSA_N {
                let cand =
                    u32::from_le_bytes([buf[pos], buf[pos + 1], buf[pos + 2], 0]) & 0x7F_FFFF;
                pos += 3;
                if cand < MLDSA_Q {
                    coeffs[idx] = cand;
                    idx += 1;
                }
            }
        }
        Self { coeffs }
    }
}

#[inline]
fn pack_u64_words_32(bytes: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|w| {
        u64::from_le_bytes([
            bytes[8 * w],
            bytes[8 * w + 1],
            bytes[8 * w + 2],
            bytes[8 * w + 3],
            bytes[8 * w + 4],
            bytes[8 * w + 5],
            bytes[8 * w + 6],
            bytes[8 * w + 7],
        ])
    })
}

#[inline]
fn pack_u64_words_64(bytes: &[u8; 64]) -> [u64; 8] {
    core::array::from_fn(|w| {
        u64::from_le_bytes([
            bytes[8 * w],
            bytes[8 * w + 1],
            bytes[8 * w + 2],
            bytes[8 * w + 3],
            bytes[8 * w + 4],
            bytes[8 * w + 5],
            bytes[8 * w + 6],
            bytes[8 * w + 7],
        ])
    })
}

#[inline]
fn rej_ntt_ingest_block(buf: &[u8; 168], coeffs: &mut [u32; MLDSA_N], filled: &mut usize) {
    let mut pos = 0usize;
    while pos + 3 <= 168 && *filled < MLDSA_N {
        let cand = u32::from_le_bytes([buf[pos], buf[pos + 1], buf[pos + 2], 0]) & 0x7F_FFFF;
        pos += 3;
        if cand < MLDSA_Q {
            coeffs[*filled] = cand;
            *filled += 1;
        }
    }
}

/// FIPS 204 `ExpandA(rho)` (`Algorithm 32`): returns `k x ell` matrix $\hat{\mathbf{A}}$ in NTT domain,
/// evaluating up to 8 independent `SHAKE128` (`rate = 168 B`) rejection streams in lockstep.
#[allow(clippy::needless_range_loop)]
pub fn expand_a_ntt(params: &MlDsaParams, rho: &[u8; 32]) -> Vec<Vec<Poly256>> {
    let total = params.k.saturating_mul(params.ell);
    if total == 0 || total > 64 {
        let mut mat = Vec::with_capacity(params.k);
        for i in 0..params.k {
            let mut row = Vec::with_capacity(params.ell);
            for j in 0..params.ell {
                row.push(Poly256::rej_ntt_shake128(rho, j as u8, i as u8));
            }
            mat.push(row);
        }
        return mat;
    }

    let mut coords = [(0u8, 0u8); 64];
    let mut idx = 0usize;
    for i in 0..params.k {
        for j in 0..params.ell {
            coords[idx] = (i as u8, j as u8);
            idx += 1;
        }
    }

    let rho_w = pack_u64_words_32(rho);
    let mut flat = Vec::with_capacity(total);

    for base in (0..total).step_by(8) {
        let count = (total - base).min(8);
        if count > 4 {
            let mut state = KeccakState8x::default();
            for w in 0..4 {
                state.0[w] = [rho_w[w]; 8];
            }
            for lane in 0..count {
                let (row_i, col_j) = coords[base + lane];
                state.0[4][lane] = (col_j as u64) | ((row_i as u64) << 8) | (0x1Fu64 << 16);
                state.0[20][lane] = 1u64 << 63;
            }
            let mut polys: [Poly256; 8] = core::array::from_fn(|_| Poly256::zero());
            let mut filled = [0usize; 8];
            for slot in filled.iter_mut().skip(count) {
                *slot = MLDSA_N;
            }
            let mut buf = [0u8; 168];
            while filled.iter().any(|&f| f < MLDSA_N) {
                keccak_f1600_x8(&mut state);
                for lane in 0..count {
                    if filled[lane] < MLDSA_N {
                        for w in 0..21 {
                            buf[8 * w..8 * w + 8].copy_from_slice(&state.0[w][lane].to_le_bytes());
                        }
                        rej_ntt_ingest_block(&buf, &mut polys[lane].coeffs, &mut filled[lane]);
                    }
                }
            }
            volatile_fill(&mut state.0, [0; 8]);
            flat.extend(polys.into_iter().take(count));
        } else {
            let mut state = KeccakState4x::default();
            for w in 0..4 {
                state.0[w] = [rho_w[w]; 4];
            }
            for lane in 0..count {
                let (row_i, col_j) = coords[base + lane];
                state.0[4][lane] = (col_j as u64) | ((row_i as u64) << 8) | (0x1Fu64 << 16);
                state.0[20][lane] = 1u64 << 63;
            }
            let mut polys: [Poly256; 4] = core::array::from_fn(|_| Poly256::zero());
            let mut filled = [0usize; 4];
            for slot in filled.iter_mut().skip(count) {
                *slot = MLDSA_N;
            }
            let mut buf = [0u8; 168];
            while filled.iter().any(|&f| f < MLDSA_N) {
                keccak_f1600_x4(&mut state);
                for lane in 0..count {
                    if filled[lane] < MLDSA_N {
                        for w in 0..21 {
                            buf[8 * w..8 * w + 8].copy_from_slice(&state.0[w][lane].to_le_bytes());
                        }
                        rej_ntt_ingest_block(&buf, &mut polys[lane].coeffs, &mut filled[lane]);
                    }
                }
            }
            volatile_fill(&mut state.0, [0; 4]);
            flat.extend(polys.into_iter().take(count));
        }
    }

    let mut it = flat.into_iter();
    let mut mat = Vec::with_capacity(params.k);
    for _ in 0..params.k {
        let mut row = Vec::with_capacity(params.ell);
        row.extend((&mut it).take(params.ell));
        mat.push(row);
    }
    mat
}

/// Multiply NTT matrix $\hat{\mathbf{A}} \in \mathcal{R}_q^{k \times \ell}$ by NTT vector $\hat{\mathbf{v}} \in \mathcal{R}_q^\ell$.
pub fn mat_vec_mul_ntt(mat_ntt: &[Vec<Poly256>], vec_ntt: &[Poly256]) -> Vec<Poly256> {
    let mut out = Vec::with_capacity(mat_ntt.len());
    for row in mat_ntt {
        let mut acc = Poly256::zero();
        for (a_ij, v_j) in row.iter().zip(vec_ntt.iter()) {
            acc = acc.add(&a_ij.pointwise_mul(v_j));
        }
        out.push(acc);
    }
    out
}

/// FIPS 204 `Power2Round(r)` (`Algorithm 35`, $d = 13$): returns `(r1, r0_mod_q)` in constant time.
#[inline]
pub fn power2round(r: u32) -> (u32, u32) {
    let low = r & 0x1FFF;
    let gt_half = ct_lt_u64(4096, low as u64);
    // Centered `r0 in (-4096, 4096]` represented mod `q`:
    let r0_mod_q = ct_select_u64(
        gt_half,
        (MLDSA_Q as u64) - (8192 - (low as u64)),
        low as u64,
    ) as u32;
    let diff = ct_select_u64(gt_half, (r + 8192 - low) as u64, (r - low) as u64) as u32;
    let r1 = diff >> 13;
    (r1, r0_mod_q)
}

/// Division-free, branchless FIPS 204 `Decompose(r)` (`Algorithm 36`):
/// returns `(r1, r0_signed)` with `r0_signed in [-gamma2, gamma2]`.
#[inline]
pub fn decompose_ct(r: u32, gamma2: u32) -> (u32, i32) {
    const ALPHA_88: u128 = 2 * ((MLDSA_Q - 1) / 88) as u128;
    const ALPHA_32: u128 = 2 * ((MLDSA_Q - 1) / 32) as u128;
    const M48_88: u128 = (1u128 << 48) / ALPHA_88 + 1;
    const M48_32: u128 = (1u128 << 48) / ALPHA_32 + 1;
    let alpha = 2 * gamma2;
    let m48: u128 = if gamma2 == (MLDSA_Q - 1) / 88 {
        M48_88
    } else {
        M48_32
    };
    let q_quot = (((r as u128) * m48) >> 48) as u32;
    let rem = r - q_quot * alpha; // `r % alpha`, in `[0, alpha)`

    let gt_g2 = ct_lt_u64(gamma2 as u64, rem as u64);
    let r0_base = ct_select_u64(gt_g2, (rem as i64 - alpha as i64) as u64, rem as u64) as i32;
    let r_minus_r0 = (r as i32) - r0_base;

    // Corner wrap at `r - r0 == q - 1`: set `r1 = 0, r0 = r0_base - 1`
    let is_top = ct_eq_u64(r_minus_r0 as u64, (MLDSA_Q - 1) as u64);
    let base_r1 = ct_select_u64(gt_g2, (q_quot + 1) as u64, q_quot as u64);
    let r1 = ct_select_u64(is_top, 0, base_r1) as u32;
    let r0 = ct_select_u64(is_top, (r0_base - 1) as u64, r0_base as u64) as i32;
    (r1, r0)
}

#[inline]
pub fn high_bits_ct(r: u32, gamma2: u32) -> u32 {
    decompose_ct(r, gamma2).0
}

#[inline]
pub fn low_bits_abs_ct(r: u32, gamma2: u32) -> u32 {
    let (_, r0) = decompose_ct(r, gamma2);
    // |r0| from the sign mask, with no comparison on the secret `r0`
    // (`|r0| <= gamma2`, so the negation cannot overflow).
    let sign = r0 >> 31;
    ((r0 ^ sign) - sign) as u32
}

/// FIPS 204 `MakeHint(z, r)` (`Algorithm 39`). The high bits compared are secret while an attempt may
/// still be rejected.
#[inline]
pub fn make_hint_ct(z_mod_q: u32, r_mod_q: u32, gamma2: u32) -> u8 {
    let r1 = high_bits_ct(r_mod_q, gamma2);
    let v1 = high_bits_ct(fq_add(r_mod_q, z_mod_q), gamma2);
    !ct_eq_u64(r1 as u64, v1 as u64) as u8
}

/// FIPS 204 `UseHint(h, r)` (`Algorithm 40`).
#[inline]
pub fn use_hint(hint: u8, r_mod_q: u32, gamma2: u32) -> u32 {
    let m = if gamma2 == (MLDSA_Q - 1) / 88 {
        44u32
    } else {
        16u32
    };
    let (r1, r0) = decompose_ct(r_mod_q, gamma2);
    if hint == 0 {
        return r1;
    }
    if r0 > 0 {
        if r1 + 1 == m { 0 } else { r1 + 1 }
    } else if r1 == 0 {
        m - 1
    } else {
        r1 - 1
    }
}

/// FIPS 204 `SampleInBall(c_tilde)` (`Algorithm 29`). Its running time and memory accesses depend on
/// `c_tilde`. The verifier's `c_tilde` is public. The signer also calls it on attempts it then rejects,
/// where they show a hash of `mu || w1`; `w1` cannot be guessed from a challenge, and the rejection
/// bounds are chosen so that a rejection does not depend on `c s1`.
pub fn sample_in_ball(c_tilde: &[u8], tau: usize) -> Poly256 {
    let mut sp = Shake256::new();
    sp.absorb(c_tilde);
    sp.finalize(0x1F);

    let mut sign_bytes = [0u8; 8];
    sp.squeeze(&mut sign_bytes);
    let mut signs = u64::from_le_bytes(sign_bytes);

    let mut coeffs = [0u32; MLDSA_N];
    let mut one_byte = [0u8; 1];
    for i in (MLDSA_N - tau)..MLDSA_N {
        let j = loop {
            sp.squeeze(&mut one_byte);
            let b = one_byte[0] as usize;
            if b <= i {
                break b;
            }
        };
        coeffs[i] = coeffs[j];
        coeffs[j] = if (signs & 1) == 1 { MLDSA_Q - 1 } else { 1 };
        signs >>= 1;
    }
    Poly256 { coeffs }
}

fn pack_t1_poly(t1: &Poly256, out: &mut [u8]) {
    debug_assert_eq!(out.len(), 320);
    for i in 0..64 {
        let c0 = t1.coeffs[4 * i];
        let c1 = t1.coeffs[4 * i + 1];
        let c2 = t1.coeffs[4 * i + 2];
        let c3 = t1.coeffs[4 * i + 3];
        out[5 * i] = (c0 & 0xFF) as u8;
        out[5 * i + 1] = (((c0 >> 8) & 0x03) | ((c1 & 0x3F) << 2)) as u8;
        out[5 * i + 2] = (((c1 >> 6) & 0x0F) | ((c2 & 0x0F) << 4)) as u8;
        out[5 * i + 3] = (((c2 >> 4) & 0x3F) | ((c3 & 0x03) << 6)) as u8;
        out[5 * i + 4] = ((c3 >> 2) & 0xFF) as u8;
    }
}

fn unpack_t1_poly(bytes: &[u8]) -> Poly256 {
    debug_assert_eq!(bytes.len(), 320);
    let mut coeffs = [0u32; MLDSA_N];
    for i in 0..64 {
        let b0 = bytes[5 * i] as u32;
        let b1 = bytes[5 * i + 1] as u32;
        let b2 = bytes[5 * i + 2] as u32;
        let b3 = bytes[5 * i + 3] as u32;
        let b4 = bytes[5 * i + 4] as u32;
        coeffs[4 * i] = (b0 | (b1 << 8)) & 0x3FF;
        coeffs[4 * i + 1] = ((b1 >> 2) | (b2 << 6)) & 0x3FF;
        coeffs[4 * i + 2] = ((b2 >> 4) | (b3 << 4)) & 0x3FF;
        coeffs[4 * i + 3] = ((b3 >> 6) | (b4 << 2)) & 0x3FF;
    }
    Poly256 { coeffs }
}

/// FIPS 204 `pkEncode(rho, t1)` (`Algorithm 22`).
pub fn pk_encode(params: &MlDsaParams, rho: &[u8; 32], t1: &[Poly256]) -> Vec<u8> {
    assert_eq!(t1.len(), params.k);
    let mut out = vec![0u8; params.pk_bytes];
    out[0..32].copy_from_slice(rho);
    for (i, p) in t1.iter().enumerate() {
        pack_t1_poly(p, &mut out[32 + i * 320..32 + (i + 1) * 320]);
    }
    out
}

/// FIPS 204 `pkDecode(pk)` (`Algorithm 23`).
pub fn pk_decode(params: &MlDsaParams, pk_bytes: &[u8]) -> Option<([u8; 32], Vec<Poly256>)> {
    if *params != params.level.params() || pk_bytes.len() != params.pk_bytes {
        return None;
    }
    let mut rho = [0u8; 32];
    rho.copy_from_slice(&pk_bytes[0..32]);
    let mut t1 = Vec::with_capacity(params.k);
    for i in 0..params.k {
        t1.push(unpack_t1_poly(&pk_bytes[32 + i * 320..32 + (i + 1) * 320]));
    }
    Some((rho, t1))
}

/// FIPS 204 `w1Encode(w1)` (`Algorithm 28`).
pub fn w1_encode(params: &MlDsaParams, w1: &[Poly256]) -> Vec<u8> {
    let mut out = vec![0u8; params.k * params.w1_poly_bytes];
    for (p_idx, poly) in w1.iter().enumerate() {
        let dst = &mut out[p_idx * params.w1_poly_bytes..(p_idx + 1) * params.w1_poly_bytes];
        if params.w1_poly_bytes == 192 {
            // 6 bits per coeff (`4` coeffs -> `3` bytes)
            for i in 0..64 {
                let c0 = poly.coeffs[4 * i] & 0x3F;
                let c1 = poly.coeffs[4 * i + 1] & 0x3F;
                let c2 = poly.coeffs[4 * i + 2] & 0x3F;
                let c3 = poly.coeffs[4 * i + 3] & 0x3F;
                dst[3 * i] = (c0 | (c1 << 6)) as u8;
                dst[3 * i + 1] = ((c1 >> 2) | (c2 << 4)) as u8;
                dst[3 * i + 2] = ((c2 >> 4) | (c3 << 2)) as u8;
            }
        } else {
            // 4 bits per coeff (`2` coeffs -> `1` byte)
            for (i, slot) in dst.iter_mut().enumerate().take(128) {
                let c0 = poly.coeffs[2 * i] & 0x0F;
                let c1 = poly.coeffs[2 * i + 1] & 0x0F;
                *slot = (c0 | (c1 << 4)) as u8;
            }
        }
    }
    out
}

fn pack_z_poly(params: &MlDsaParams, z: &Poly256, dst: &mut [u8]) {
    let g1 = params.gamma1 as i32;
    let map_coeff = |c: u32| -> u32 {
        let signed = if c > MLDSA_Q / 2 {
            (c as i32) - (MLDSA_Q as i32)
        } else {
            c as i32
        };
        (g1 - signed) as u32
    };
    if params.z_poly_bytes == 576 {
        // 18 bits per coeff (`4` coeffs -> `9` bytes)
        for i in 0..64 {
            let v0 = map_coeff(z.coeffs[4 * i]) & 0x3_FFFF;
            let v1 = map_coeff(z.coeffs[4 * i + 1]) & 0x3_FFFF;
            let v2 = map_coeff(z.coeffs[4 * i + 2]) & 0x3_FFFF;
            let v3 = map_coeff(z.coeffs[4 * i + 3]) & 0x3_FFFF;
            let acc: u128 =
                (v0 as u128) | ((v1 as u128) << 18) | ((v2 as u128) << 36) | ((v3 as u128) << 54);
            let le = acc.to_le_bytes();
            dst[9 * i..9 * i + 9].copy_from_slice(&le[0..9]);
        }
    } else {
        // 20 bits per coeff (`4` coeffs -> `10` bytes)
        for i in 0..64 {
            let v0 = map_coeff(z.coeffs[4 * i]) & 0xF_FFFF;
            let v1 = map_coeff(z.coeffs[4 * i + 1]) & 0xF_FFFF;
            let v2 = map_coeff(z.coeffs[4 * i + 2]) & 0xF_FFFF;
            let v3 = map_coeff(z.coeffs[4 * i + 3]) & 0xF_FFFF;
            let acc: u128 =
                (v0 as u128) | ((v1 as u128) << 20) | ((v2 as u128) << 40) | ((v3 as u128) << 60);
            let le = acc.to_le_bytes();
            dst[10 * i..10 * i + 10].copy_from_slice(&le[0..10]);
        }
    }
}

fn unpack_z_poly(params: &MlDsaParams, src: &[u8]) -> Poly256 {
    let g1 = params.gamma1 as i32;
    let unmap = |u: u32| -> u32 {
        let signed = g1 - (u as i32);
        ct_select_u64(signed < 0, (signed + MLDSA_Q as i32) as u64, signed as u64) as u32
    };
    let mut coeffs = [0u32; MLDSA_N];
    if params.z_poly_bytes == 576 {
        for i in 0..64 {
            let mut le = [0u8; 16];
            le[0..9].copy_from_slice(&src[9 * i..9 * i + 9]);
            let acc = u128::from_le_bytes(le);
            coeffs[4 * i] = unmap((acc & 0x3_FFFF) as u32);
            coeffs[4 * i + 1] = unmap(((acc >> 18) & 0x3_FFFF) as u32);
            coeffs[4 * i + 2] = unmap(((acc >> 36) & 0x3_FFFF) as u32);
            coeffs[4 * i + 3] = unmap(((acc >> 54) & 0x3_FFFF) as u32);
        }
    } else {
        for i in 0..64 {
            let mut le = [0u8; 16];
            le[0..10].copy_from_slice(&src[10 * i..10 * i + 10]);
            let acc = u128::from_le_bytes(le);
            coeffs[4 * i] = unmap((acc & 0xF_FFFF) as u32);
            coeffs[4 * i + 1] = unmap(((acc >> 20) & 0xF_FFFF) as u32);
            coeffs[4 * i + 2] = unmap(((acc >> 40) & 0xF_FFFF) as u32);
            coeffs[4 * i + 3] = unmap(((acc >> 60) & 0xF_FFFF) as u32);
        }
    }
    Poly256 { coeffs }
}

/// FIPS 204 `sigEncode(c_tilde, z, hints)` (`Algorithm 26`): `2420`, `3309` or `4627` bytes.
///
/// Panics unless the hints have at most `omega` ones, which is all the encoding has room for.
pub fn sig_encode(
    params: &MlDsaParams,
    c_tilde: &[u8],
    z: &[Poly256],
    hints: &[[u8; MLDSA_N]],
) -> Vec<u8> {
    assert_eq!(c_tilde.len(), params.c_tilde_bytes);
    assert_eq!(z.len(), params.ell);
    assert_eq!(hints.len(), params.k);

    let mut out = vec![0u8; params.sig_bytes];
    out[0..params.c_tilde_bytes].copy_from_slice(c_tilde);
    let mut off = params.c_tilde_bytes;
    for poly in z {
        pack_z_poly(params, poly, &mut out[off..off + params.z_poly_bytes]);
        off += params.z_poly_bytes;
    }

    // `HintBitPack` (`Algorithm 20`).
    let ones = hints.iter().flatten().filter(|&&bit| bit != 0).count();
    assert!(ones <= params.omega, "more than omega hints");
    let hint_buf = &mut out[off..];
    let mut cursor = 0usize;
    for (row_idx, h_row) in hints.iter().enumerate() {
        for (j, &bit) in h_row.iter().enumerate() {
            if bit != 0 {
                hint_buf[cursor] = j as u8;
                cursor += 1;
            }
        }
        hint_buf[params.omega + row_idx] = cursor as u8;
    }
    out
}

/// `(c_tilde, z, hints)` of a decoded signature.
pub type DecodedSignature = (Vec<u8>, Vec<Poly256>, Vec<[u8; MLDSA_N]>);

/// FIPS 204 `sigDecode(sig)` (`Algorithm 27`, with every rejection of `HintBitUnpack`, `Algorithm 21`).
pub fn sig_decode(params: &MlDsaParams, sig: &[u8]) -> Option<DecodedSignature> {
    if *params != params.level.params() || sig.len() != params.sig_bytes {
        return None;
    }
    let c_tilde = sig[0..params.c_tilde_bytes].to_vec();
    let mut off = params.c_tilde_bytes;
    let mut z = Vec::with_capacity(params.ell);
    for _ in 0..params.ell {
        z.push(unpack_z_poly(params, &sig[off..off + params.z_poly_bytes]));
        off += params.z_poly_bytes;
    }

    // `HintBitUnpack` (`Algorithm 21`) rejects unsorted indices, a count above `omega` and nonzero padding.
    let y = &sig[off..];
    let mut hints = vec![[0u8; MLDSA_N]; params.k];
    let mut k_idx = 0usize;
    for (i, h_row) in hints.iter_mut().enumerate() {
        let end = y[params.omega + i] as usize;
        if end < k_idx || end > params.omega {
            return None;
        }
        let mut first = k_idx;
        while first < end {
            if first > k_idx && y[first] <= y[first - 1] {
                return None;
            }
            h_row[y[first] as usize] = 1;
            first += 1;
        }
        k_idx = end;
    }
    for &pad_byte in &y[k_idx..params.omega] {
        if pad_byte != 0 {
            return None;
        }
    }
    Some((c_tilde, z, hints))
}

/// Compute FIPS 204 message representative $\mu = \text{SHAKE256}(\text{tr} \| [0, |\text{ctx}|] \| \text{ctx} \| M, 64)$
/// where $\text{tr} = \text{SHAKE256}(\text{pk}, 64)$.
pub fn compute_fips204_mu(pk_bytes: &[u8], msg: &[u8], ctx: &[u8]) -> Option<[u8; 64]> {
    mu_from_tr(&public_key_hash(pk_bytes), msg, ctx)
}

/// $\text{tr} = \text{SHAKE256}(\text{pk}, 64)$.
fn public_key_hash(pk_bytes: &[u8]) -> [u8; 64] {
    let mut tr = [0u8; 64];
    let mut sp_tr = Shake256::new();
    sp_tr.absorb(pk_bytes);
    sp_tr.finalize(0x1F);
    sp_tr.squeeze(&mut tr);
    tr
}

/// [`compute_fips204_mu`] from the key's hash.
fn mu_from_tr(tr: &[u8; 64], msg: &[u8], ctx: &[u8]) -> Option<[u8; 64]> {
    if ctx.len() > 255 {
        return None;
    }
    let mut sp_mu = Shake256::new();
    sp_mu.absorb(tr);
    sp_mu.absorb(&[0x00, ctx.len() as u8]);
    sp_mu.absorb(ctx);
    sp_mu.absorb(msg);
    sp_mu.finalize(0x1F);
    let mut mu = [0u8; 64];
    sp_mu.squeeze(&mut mu);
    Some(mu)
}

/// The decoded signature, if it is well formed and `||z||_inf < gamma1 - beta`.
fn decode_bounded_signature(params: &MlDsaParams, sig_bytes: &[u8]) -> Option<DecodedSignature> {
    let sig = sig_decode(params, sig_bytes)?;
    let z_bound = params.gamma1 - params.beta;
    sig.1.iter().all(|z| z.inf_norm() < z_bound).then_some(sig)
}

/// A public key with everything verification derives from the key alone: the matrix `A_hat`,
/// `NTT(t1 * 2^d)` and the key's hash `tr`. Verifying many signatures under one key through it
/// expands the key once.
#[derive(Clone, PartialEq, Eq)]
pub struct MlDsaVerifyingKey {
    level: MlDsaLevel,
    params: MlDsaParams,
    tr: [u8; 64],
    a_hat: Vec<Vec<Poly256>>,
    t1_scaled_hat: Vec<Poly256>,
}

impl core::fmt::Debug for MlDsaVerifyingKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("MlDsaVerifyingKey")
            .field("level", &self.level)
            .field("tr", &self.tr)
            .finish_non_exhaustive()
    }
}

impl MlDsaVerifyingKey {
    /// Decode and expand a public key; `None` when its length is not `level`'s.
    pub fn from_bytes(level: MlDsaLevel, pk_bytes: &[u8]) -> Option<Self> {
        let params = level.params();
        let (rho, mut t1_scaled_hat) = pk_decode(&params, pk_bytes)?;
        for poly in &mut t1_scaled_hat {
            for c in &mut poly.coeffs {
                *c = (*c << MLDSA_D) % MLDSA_Q;
            }
            poly.ntt();
        }
        Some(Self {
            level,
            params,
            tr: public_key_hash(pk_bytes),
            a_hat: expand_a_ntt(&params, &rho),
            t1_scaled_hat,
        })
    }

    pub fn level(&self) -> MlDsaLevel {
        self.level
    }

    /// FIPS 204 `ML-DSA.Verify` (`Algorithm 3` over `Algorithm 8`): pure ML-DSA with context
    /// string `ctx`. Malformed signatures and contexts above 255 bytes are refused.
    pub fn verify(&self, msg: &[u8], ctx: &[u8], sig_bytes: &[u8]) -> bool {
        decode_bounded_signature(&self.params, sig_bytes)
            .is_some_and(|sig| self.verify_decoded(msg, ctx, sig))
    }

    fn verify_decoded(&self, msg: &[u8], ctx: &[u8], (c_tilde, z, hints): DecodedSignature) -> bool {
        let params = &self.params;
        let Some(mu) = mu_from_tr(&self.tr, msg, ctx) else {
            return false;
        };
        let mut c_hat = sample_in_ball(&c_tilde, params.tau);
        c_hat.ntt();

        let mut z_hat = z;
        for p in &mut z_hat {
            p.ntt();
        }
        let az_hat = mat_vec_mul_ntt(&self.a_hat, &z_hat);

        // `w'_approx = NTT^{-1}(A_hat * z_hat - c_hat * NTT(t1 * 2^d))`, `w'_1 = UseHint(h, w'_approx)`.
        let mut w1_prime = Vec::with_capacity(params.k);
        for ((hint_row, az_row), t1_row) in hints.iter().zip(&az_hat).zip(&self.t1_scaled_hat) {
            let mut w_approx = az_row.sub(&c_hat.pointwise_mul(t1_row));
            w_approx.inv_ntt();

            let mut w1_row = Poly256::zero();
            for ((out, &hint), &value) in w1_row.coeffs.iter_mut().zip(hint_row).zip(&w_approx.coeffs) {
                *out = use_hint(hint, value, params.gamma2);
            }
            w1_prime.push(w1_row);
        }

        // Recompute `c_tilde' = SHAKE256(mu || w1Encode(w'_1), c_tilde_bytes)` and compare.
        let mut sp_c = Shake256::new();
        sp_c.absorb(&mu);
        sp_c.absorb(&w1_encode(params, &w1_prime));
        sp_c.finalize(0x1F);
        let mut c_prime = vec![0u8; params.c_tilde_bytes];
        sp_c.squeeze(&mut c_prime);

        ct_eq_bytes(&c_tilde, &c_prime)
    }
}

/// [`MlDsaVerifyingKey::verify`] for one signature under a key given as bytes. Malformed keys are
/// refused, and a malformed signature is refused before the key is expanded.
pub fn ml_dsa_verify(
    level: MlDsaLevel,
    pk_bytes: &[u8],
    msg: &[u8],
    ctx: &[u8],
    sig_bytes: &[u8],
) -> bool {
    if ctx.len() > 255 {
        return false;
    }
    decode_bounded_signature(&level.params(), sig_bytes).is_some_and(|sig| {
        MlDsaVerifyingKey::from_bytes(level, pk_bytes).is_some_and(|key| key.verify_decoded(msg, ctx, sig))
    })
}

/// Expanded private signing material. Secret polynomials stay in the NTT domain.
pub struct MlDsaSigningKey {
    level: MlDsaLevel,
    rho: [u8; 32],
    key: SecretBytes<32>,
    public_key: Vec<u8>,
    s1: SecretPolys,
    s2: SecretPolys,
    t0: SecretPolys,
}

impl core::fmt::Debug for MlDsaSigningKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("MlDsaSigningKey")
            .field("level", &self.level)
            .field("secret", &"<REDACTED>")
            .finish()
    }
}

/// Secret polynomials. Each [`Poly256`] wipes itself on drop.
struct SecretPolys(Vec<Poly256>);

#[cfg(test)]
fn expand_secret_poly(seed: &[u8; 64], nonce: u16, eta: u32) -> Poly256 {
    let mut xof = Shake256::new();
    xof.absorb(seed);
    xof.absorb(&nonce.to_le_bytes());
    xof.finalize(0x1f);
    let mut poly = Poly256::zero();
    let mut filled = 0;
    let mut byte = SecretBytes::new([0; 1]);
    while filled < MLDSA_N {
        xof.squeeze(&mut byte.0);
        for nibble in [byte.0[0] & 15, byte.0[0] >> 4] {
            if eta == 2 {
                if let Some(sampled) = sample_eta2_nibble(nibble)
                    && filled < MLDSA_N
                {
                    poly.coeffs[filled] = sampled;
                    filled += 1;
                }
            } else if nibble < 9 && filled < MLDSA_N {
                poly.coeffs[filled] = fq_sub(eta, nibble as u32);
                filled += 1;
            }
        }
    }
    poly
}

/// SHAKE256 blocks squeezed for every secret polynomial before any acceptance
/// count is looked at. `RejBoundedPoly` accepts a nibble with probability
/// `15/16` (`eta = 2`) or `9/16` (`eta = 4`); the chance that the 544 or 816
/// nibbles of this prefix hold fewer than 256 accepted ones is below `2^-600`
/// and `2^-149` (the Chernoff bound `exp(-N * KL(256/N || p))`).
const fn rej_eta_fixed_blocks(eta: u32) -> usize {
    if eta == 2 { 2 } else { 3 }
}
const REJ_ETA_MAX_FIXED_BLOCKS: usize = 3;
const REJ_ETA_PREFIX_BYTES: usize = 136 * REJ_ETA_MAX_FIXED_BLOCKS;
const REJ_ETA_MAX_FIXED_NIBBLES: usize = 2 * REJ_ETA_PREFIX_BYTES;

/// The `RejBoundedPoly` coefficient of one nibble and whether it is accepted
/// (`1`) or rejected (`0`), with no branch or table lookup on the nibble.
/// `eta` is public. The value of a rejected nibble is meaningless.
#[inline]
fn rej_eta_nibble_ct(nibble: u32, eta: u32) -> (u32, u32) {
    if eta == 2 {
        // `floor(n / 5)` for `n < 16` as a multiply and shift.
        let rem = nibble - 5 * ((nibble * 205) >> 10);
        (fq_sub(2, rem), ct_lt_u64(nibble as u64, 15) as u32)
    } else {
        (fq_sub(eta, nibble), ct_lt_u64(nibble as u64, 9) as u32)
    }
}

/// Fills `coeffs` with the first accepted coefficients of a fixed stream prefix
/// and returns how many it placed (`MLDSA_N` unless the prefix ran short).
///
/// Which nibbles are rejected is secret: it is a function of `s1`/`s2`. Every
/// nibble of the prefix is mapped, and the accepted ones are then moved to the
/// front, in order, by a fixed sequence of conditional moves (each element
/// travels left by the number of rejected nibbles before it, one binary digit
/// of that distance per pass). The memory accesses and the work done depend on
/// the prefix length only. Moving in ascending order within a pass never lands
/// on an accepted element that stays: two accepted elements keep their order
/// and their remaining distances are multiples of the pass's step, the later
/// one never having less left to travel.
///
/// The returned count is compared with `MLDSA_N` by the caller; that reveals
/// only the event that the prefix ran short.
fn rej_eta_fill_from_prefix_ct(prefix: &[u8], eta: u32, coeffs: &mut [u32; MLDSA_N]) -> usize {
    let n = 2 * prefix.len();
    assert!((MLDSA_N..=REJ_ETA_MAX_FIXED_NIBBLES).contains(&n));
    let mut values = SecretBuffer([0u32; REJ_ETA_MAX_FIXED_NIBBLES]);
    let mut keep = SecretBuffer([0u32; REJ_ETA_MAX_FIXED_NIBBLES]);
    let mut dist = SecretBuffer([0u32; REJ_ETA_MAX_FIXED_NIBBLES]);
    let mut accepted = 0u32;
    for (i, &byte) in prefix.iter().enumerate() {
        for (half, nibble) in [byte & 15, byte >> 4].into_iter().enumerate() {
            let idx = 2 * i + half;
            let (value, accept) = rej_eta_nibble_ct(nibble as u32, eta);
            values[idx] = value;
            keep[idx] = accept;
            dist[idx] = idx as u32 - accepted;
            accepted += accept;
        }
    }
    let mut digit = 0u32;
    while (1usize << digit) < n {
        let step = 1usize << digit;
        for i in step..n {
            let j = i - step;
            let moves = ct_eq_u64((keep[i] & (dist[i] >> digit) & 1) as u64, 1);
            values[j] = ct_select_u64(moves, values[i] as u64, values[j] as u64) as u32;
            dist[j] = ct_select_u64(moves, dist[i] as u64, dist[j] as u64) as u32;
            keep[j] = ct_select_u64(moves, 1, keep[j] as u64) as u32;
            keep[i] = ct_select_u64(moves, 0, keep[i] as u64) as u32;
        }
        digit += 1;
    }
    for (slot, (&value, &kept)) in coeffs.iter_mut().zip(values.iter().zip(keep.iter())) {
        *slot = value & kept.wrapping_neg();
    }
    (accepted as usize).min(MLDSA_N)
}

/// Sequential rejection sampling of one more stream block. It branches on the
/// nibbles, so it is used only for the blocks after the fixed prefix, which
/// are reached with the negligible probability given at
/// [`rej_eta_fixed_blocks`] (FIPS 204 leaves the stream length unbounded, so
/// an exact sampler needs some continuation).
#[inline]
fn rej_eta_ingest_block(
    buf: &[u8; 136],
    eta: u32,
    coeffs: &mut [u32; MLDSA_N],
    filled: &mut usize,
) {
    for &b in buf {
        if *filled >= MLDSA_N {
            break;
        }
        for nibble in [b & 15, b >> 4] {
            if eta == 2 {
                if let Some(sampled) = sample_eta2_nibble(nibble)
                    && *filled < MLDSA_N
                {
                    coeffs[*filled] = sampled;
                    *filled += 1;
                }
            } else if nibble < 9 && *filled < MLDSA_N {
                coeffs[*filled] = fq_sub(eta, nibble as u32);
                *filled += 1;
            }
        }
    }
}

/// Samples up to `L` secret polynomials, one per nonce, from `L` parallel
/// `SHAKE256` streams held in `state`.
fn expand_secret_lanes<S, const L: usize>(
    seed_w: &[u64; 8],
    nonces: core::ops::Range<usize>,
    eta: u32,
    state: &mut S,
    words: fn(&mut S) -> &mut [[u64; L]; 25],
    permute: fn(&mut S),
    out: &mut Vec<Poly256>,
) {
    for (word, &seed) in words(state).iter_mut().zip(seed_w) {
        *word = [seed; L];
    }
    let count = nonces.len();
    for (lane, nonce) in nonces.enumerate() {
        words(state)[8][lane] = (nonce as u16 as u64) | (0x1Fu64 << 16);
        words(state)[16][lane] = 1u64 << 63;
    }
    let blocks = rej_eta_fixed_blocks(eta);
    let mut prefix = SecretBuffer([[0u8; REJ_ETA_PREFIX_BYTES]; L]);
    for block in 0..blocks {
        permute(state);
        for (lane, lane_prefix) in prefix.iter_mut().enumerate().take(count) {
            let rate = lane_prefix[136 * block..136 * (block + 1)]
                .as_chunks_mut::<8>()
                .0;
            for (chunk, word) in rate.iter_mut().zip(words(state).iter()) {
                *chunk = word[lane].to_le_bytes();
            }
        }
    }
    let mut polys: [Poly256; L] = core::array::from_fn(|_| Poly256::zero());
    let mut filled = [MLDSA_N; L];
    for ((poly, fill), lane_prefix) in polys
        .iter_mut()
        .zip(&mut filled)
        .zip(prefix.iter())
        .take(count)
    {
        *fill = rej_eta_fill_from_prefix_ct(&lane_prefix[..136 * blocks], eta, &mut poly.coeffs);
    }
    drop(prefix);
    let mut buf = SecretBytes::new([0u8; 136]);
    while filled.iter().any(|&f| f < MLDSA_N) {
        permute(state);
        for (lane, (poly, fill)) in polys.iter_mut().zip(&mut filled).enumerate() {
            if *fill < MLDSA_N {
                for (chunk, word) in buf
                    .0
                    .as_chunks_mut::<8>()
                    .0
                    .iter_mut()
                    .zip(words(state).iter())
                {
                    *chunk = word[lane].to_le_bytes();
                }
                rej_eta_ingest_block(&buf.0, eta, &mut poly.coeffs, fill);
            }
        }
    }
    volatile_fill(words(state), [0u64; L]);
    for poly in polys.iter_mut().take(count) {
        out.push(poly.clone());
    }
}

/// FIPS 204 `ExpandS` (`Algorithm 33`) batch sampler across `total_polys` (`ell + k`) `SHAKE256` streams.
fn expand_secret_polys_batch(seed: &[u8; 64], total_polys: usize, eta: u32) -> Vec<Poly256> {
    let seed_w = SecretBuffer(pack_u64_words_64(seed));
    let mut out = Vec::with_capacity(total_polys);

    for base in (0..total_polys).step_by(8) {
        let count = (total_polys - base).min(8);
        if count > 4 {
            expand_secret_lanes(
                &seed_w,
                base..base + count,
                eta,
                &mut KeccakState8x::default(),
                |state| &mut state.0,
                keccak_f1600_x8,
                &mut out,
            );
        } else {
            expand_secret_lanes(
                &seed_w,
                base..base + count,
                eta,
                &mut KeccakState4x::default(),
                |state| &mut state.0,
                keccak_f1600_x4,
                &mut out,
            );
        }
    }

    out
}

/// Deterministic seeded FIPS 204 key generation. The caller supplies an unpredictable seed.
pub fn ml_dsa_keygen_from_seed(level: MlDsaLevel, seed: &[u8; 32]) -> (Vec<u8>, MlDsaSigningKey) {
    let params = level.params();
    let mut expanded = SecretBytes::new([0; 128]);
    let mut xof = Shake256::new();
    xof.absorb(seed);
    xof.absorb(&[params.k as u8, params.ell as u8]);
    xof.finalize(0x1f);
    xof.squeeze(&mut expanded.0);
    let mut rho = [0; 32];
    rho.copy_from_slice(&expanded.0[..32]);
    let mut private_seed = SecretBytes::new([0; 64]);
    private_seed.0.copy_from_slice(&expanded.0[32..96]);
    let mut key = SecretBytes::new([0; 32]);
    key.0.copy_from_slice(&expanded.0[96..]);
    let mut all_secret =
        expand_secret_polys_batch(&private_seed.0, params.ell + params.k, params.eta);
    let mut s2 = SecretPolys(all_secret.split_off(params.ell));
    let mut s1 = SecretPolys(all_secret);
    for poly in s1.0.iter_mut().chain(&mut s2.0) {
        poly.ntt();
    }
    let matrix = expand_a_ntt(&params, &rho);
    let mut t = SecretPolys(mat_vec_mul_ntt(&matrix, &s1.0));
    let mut t1 = Vec::with_capacity(params.k);
    let mut t0 = SecretPolys(Vec::with_capacity(params.k));
    for (row, error) in t.0.iter_mut().zip(&s2.0) {
        *row = row.add(error);
        row.inv_ntt();
        let mut high = Poly256::zero();
        let mut low = Poly256::zero();
        for ((hi, lo), &value) in high.coeffs.iter_mut().zip(&mut low.coeffs).zip(&row.coeffs) {
            (*hi, *lo) = power2round(value);
        }
        low.ntt();
        t0.0.push(low);
        t1.push(high);
    }
    let public_key = pk_encode(&params, &rho, &t1);
    (
        public_key.clone(),
        MlDsaSigningKey {
            level,
            rho,
            key,
            public_key,
            s1,
            s2,
            t0,
        },
    )
}

#[cfg(test)]
fn expand_signing_mask(params: &MlDsaParams, seed: &[u8; 64], nonce: u16) -> Poly256 {
    let mut xof = Shake256::new();
    xof.absorb(seed);
    xof.absorb(&nonce.to_le_bytes());
    xof.finalize(0x1f);
    let mut bytes = SecretBytes::new([0; 640]);
    xof.squeeze(&mut bytes.0[..params.z_poly_bytes]);
    unpack_z_poly(params, &bytes.0[..params.z_poly_bytes])
}

/// FIPS 204 `ExpandMask` (`Algorithm 34`) batch expander across `params.ell` `SHAKE256` streams
/// (`5` blocks = `680 >= 640 >= 576` bytes squeezed in lockstep per batch).
#[allow(clippy::needless_range_loop)]
fn expand_signing_masks_batch(
    params: &MlDsaParams,
    seed: &[u8; 64],
    start_nonce: u16,
) -> Vec<Poly256> {
    debug_assert!(params.z_poly_bytes <= 680);
    let seed_w = SecretBuffer(pack_u64_words_64(seed));
    let total = params.ell;
    let mut out = Vec::with_capacity(total);

    for base in (0..total).step_by(8) {
        let count = (total - base).min(8);
        if count > 4 {
            let mut state = KeccakState8x::default();
            for w in 0..8 {
                state.0[w] = [seed_w[w]; 8];
            }
            for lane in 0..count {
                let nonce = start_nonce + ((base + lane) as u16);
                state.0[8][lane] = (nonce as u64) | (0x1Fu64 << 16);
                state.0[16][lane] = 1u64 << 63;
            }
            let mut bufs: [SecretBytes<680>; 8] =
                core::array::from_fn(|_| SecretBytes::new([0u8; 680]));
            for blk in 0..5 {
                keccak_f1600_x8(&mut state);
                let blk_off = blk * 136;
                for lane in 0..count {
                    for w in 0..17 {
                        let off = blk_off + 8 * w;
                        bufs[lane].0[off..off + 8].copy_from_slice(&state.0[w][lane].to_le_bytes());
                    }
                }
            }
            volatile_fill(&mut state.0, [0; 8]);
            for buf in bufs.iter().take(count) {
                out.push(unpack_z_poly(params, &buf.0[..params.z_poly_bytes]));
            }
        } else {
            let mut state = KeccakState4x::default();
            for w in 0..8 {
                state.0[w] = [seed_w[w]; 4];
            }
            for lane in 0..count {
                let nonce = start_nonce + ((base + lane) as u16);
                state.0[8][lane] = (nonce as u64) | (0x1Fu64 << 16);
                state.0[16][lane] = 1u64 << 63;
            }
            let mut bufs: [SecretBytes<680>; 4] =
                core::array::from_fn(|_| SecretBytes::new([0u8; 680]));
            for blk in 0..5 {
                keccak_f1600_x4(&mut state);
                let blk_off = blk * 136;
                for lane in 0..count {
                    for w in 0..17 {
                        let off = blk_off + 8 * w;
                        bufs[lane].0[off..off + 8].copy_from_slice(&state.0[w][lane].to_le_bytes());
                    }
                }
            }
            volatile_fill(&mut state.0, [0; 4]);
            for buf in bufs.iter().take(count) {
                out.push(unpack_z_poly(params, &buf.0[..params.z_poly_bytes]));
            }
        }
    }

    out
}

/// Deterministic FIPS 204 signing, using the all-zero optional randomness string.
/// Returns `None` for an oversized context or exhausted 16-bit mask counter.
pub fn ml_dsa_sign_deterministic(sk: &MlDsaSigningKey, msg: &[u8], ctx: &[u8]) -> Option<Vec<u8>> {
    let params = sk.level.params();
    let mu = compute_fips204_mu(&sk.public_key, msg, ctx)?;
    let mut mask_seed = SecretBytes::new([0; 64]);
    let mut xof = Shake256::new();
    xof.absorb(&sk.key.0);
    xof.absorb(&[0; 32]);
    xof.absorb(&mu);
    xof.finalize(0x1f);
    xof.squeeze(&mut mask_seed.0);
    let matrix = expand_a_ntt(&params, &sk.rho);
    let mut nonce = 0u16;
    loop {
        let next = nonce.checked_add(params.ell as u16)?;
        let y = SecretPolys(expand_signing_masks_batch(&params, &mask_seed.0, nonce));
        nonce = next;
        let mut y_hat = SecretPolys(y.0.clone());
        for poly in &mut y_hat.0 {
            poly.ntt();
        }
        let mut w = SecretPolys(mat_vec_mul_ntt(&matrix, &y_hat.0));
        for poly in &mut w.0 {
            poly.inv_ntt();
        }
        let w1: Vec<Poly256> =
            w.0.iter()
                .map(|p| Poly256 {
                    coeffs: p.coeffs.map(|c| high_bits_ct(c, params.gamma2)),
                })
                .collect();
        let mut challenge = SecretBuffer(vec![0; params.c_tilde_bytes]);
        let mut h = Shake256::new();
        h.absorb(&mu);
        h.absorb(&SecretBuffer(w1_encode(&params, &w1)));
        h.finalize(0x1f);
        h.squeeze(&mut challenge);
        let mut c = sample_in_ball(&challenge, params.tau);
        c.ntt();
        let mut z = SecretPolys(Vec::with_capacity(params.ell));
        let mut reject = false;
        for (mask, secret) in y.0.iter().zip(&sk.s1.0) {
            let mut response = c.pointwise_mul(secret);
            response.inv_ntt();
            response = response.add(mask);
            let z_norm = response.inf_norm();
            let z_ok = z_norm < params.gamma1 - params.beta;
            reject |= !z_ok;
            z.0.push(response);
        }
        let mut hints = SecretBuffer(vec![[0; MLDSA_N]; params.k]);
        let mut ones = 0usize;
        for (((row, secret), low), hint_row) in
            w.0.iter().zip(&sk.s2.0).zip(&sk.t0.0).zip(hints.iter_mut())
        {
            let mut cs2 = c.pointwise_mul(secret);
            cs2.inv_ntt();
            let mut ct0 = c.pointwise_mul(low);
            ct0.inv_ntt();
            reject |= ct0.inf_norm() >= params.gamma2;
            for (((&wi, &ei), &ti), hint) in row
                .coeffs
                .iter()
                .zip(&cs2.coeffs)
                .zip(&ct0.coeffs)
                .zip(hint_row)
            {
                let base = fq_sub(wi, ei);
                let r0_abs = low_bits_abs_ct(base, params.gamma2);
                let r0_ok = r0_abs < params.gamma2 - params.beta;
                reject |= !r0_ok;
                *hint = make_hint_ct(fq_sub(0, ti), fq_add(base, ti), params.gamma2);
                ones += *hint as usize;
            }
            cs2.zeroize();
            ct0.zeroize();
        }
        if !reject && ones <= params.omega {
            return Some(sig_encode(&params, &challenge, &z.0, &hints));
        }
    }
}

#[cfg(test)]
mod signing_tests {
    use super::*;
    #[test]
    fn deterministic_signing_all_levels() {
        for level in [
            MlDsaLevel::MlDsa44,
            MlDsaLevel::MlDsa65,
            MlDsaLevel::MlDsa87,
        ] {
            let (pk, sk) = ml_dsa_keygen_from_seed(level, &[0x61; 32]);
            let sig = ml_dsa_sign_deterministic(&sk, b"message", b"context").unwrap();
            assert!(ml_dsa_verify(level, &pk, b"message", b"context", &sig));
            assert!(!ml_dsa_verify(level, &pk, b"changed", b"context", &sig));
            assert!(!ml_dsa_verify(level, &pk, b"message", b"other", &sig));
            assert_eq!(
                Some(sig),
                ml_dsa_sign_deterministic(&sk, b"message", b"context")
            );
            assert!(ml_dsa_sign_deterministic(&sk, b"message", &[0; 256]).is_none());
        }
    }

    #[test]
    fn one_verifying_key_checks_many_messages() {
        for level in [
            MlDsaLevel::MlDsa44,
            MlDsaLevel::MlDsa65,
            MlDsaLevel::MlDsa87,
        ] {
            let (pk, sk) = ml_dsa_keygen_from_seed(level, &[0x35; 32]);
            let key = MlDsaVerifyingKey::from_bytes(level, &pk).unwrap();
            let sigs: Vec<Vec<u8>> = (0u8..4)
                .map(|m| ml_dsa_sign_deterministic(&sk, &[m; 40], b"ctx").unwrap())
                .collect();
            for (m, sig) in (0u8..4).zip(&sigs) {
                assert!(key.verify(&[m; 40], b"ctx", sig));
                assert!(!key.verify(&[m; 40], b"other", sig));
                assert!(!key.verify(&[m; 40], &[0; 256], sig));
                assert!(!key.verify(&[m + 1; 40], b"ctx", sig));
                assert!(!key.verify(&[m; 40], b"ctx", &sig[1..]));
                // One flipped bit in the challenge, in a response and in the hints.
                for at in [0, level.params().c_tilde_bytes + 9, sig.len() - 1] {
                    let mut bad = sig.clone();
                    bad[at] ^= 1;
                    assert!(!key.verify(&[m; 40], b"ctx", &bad), "{level:?} byte {at}");
                    assert!(!ml_dsa_verify(level, &pk, &[m; 40], b"ctx", &bad));
                }
            }
            let (other_pk, _) = ml_dsa_keygen_from_seed(level, &[0x36; 32]);
            let other = MlDsaVerifyingKey::from_bytes(level, &other_pk).unwrap();
            assert!(!other.verify(&[0; 40], b"ctx", &sigs[0]));
            assert!(MlDsaVerifyingKey::from_bytes(level, &pk[1..]).is_none());
        }
    }

    fn encode_with_hints(ones: usize) -> bool {
        let params = MlDsaLevel::MlDsa65.params();
        let mut hints = vec![[0u8; MLDSA_N]; params.k];
        hints[0][..ones].fill(1);
        let z = vec![Poly256::zero(); params.ell];
        let sig = sig_encode(&params, &[7; 48], &z, &hints);
        sig_decode(&params, &sig).is_some_and(|(_, _, decoded)| decoded == hints)
    }

    #[test]
    fn omega_hints_round_trip() {
        assert!(encode_with_hints(MlDsaLevel::MlDsa65.params().omega));
    }

    #[test]
    #[should_panic(expected = "more than omega hints")]
    fn more_than_omega_hints_are_not_encoded() {
        encode_with_hints(MlDsaLevel::MlDsa65.params().omega + 1);
    }
}

#[cfg(test)]
mod nist_key_vectors {
    use super::*;
    #[test]
    fn seeded_public_keys_match_nist_acvp() {
        {
            let (pk, _) = ml_dsa_keygen_from_seed(
                MlDsaLevel::MlDsa44,
                &[
                    113, 148, 177, 60, 149, 35, 16, 16, 175, 210, 201, 9, 153, 43, 210, 0, 59, 166,
                    244, 55, 195, 136, 107, 219, 227, 246, 184, 103, 161, 75, 161, 97,
                ],
            );
            let mut xof = Shake256::new();
            xof.absorb(&pk);
            xof.finalize(0x1f);
            let mut digest = [0; 32];
            xof.squeeze(&mut digest);
            assert_eq!(
                digest,
                [
                    13, 179, 34, 53, 148, 161, 252, 232, 219, 72, 200, 241, 121, 54, 17, 161, 127,
                    204, 0, 6, 255, 234, 38, 207, 112, 148, 216, 50, 80, 55, 40, 143
                ]
            );
        }
        {
            let (pk, _) = ml_dsa_keygen_from_seed(
                MlDsaLevel::MlDsa65,
                &[
                    169, 145, 253, 66, 176, 113, 212, 156, 72, 174, 62, 117, 198, 71, 69, 158, 13,
                    170, 209, 225, 186, 53, 106, 4, 128, 25, 18, 211, 41, 75, 207, 248,
                ],
            );
            let mut xof = Shake256::new();
            xof.absorb(&pk);
            xof.finalize(0x1f);
            let mut digest = [0; 32];
            xof.squeeze(&mut digest);
            assert_eq!(
                digest,
                [
                    236, 57, 176, 12, 144, 49, 225, 78, 151, 45, 35, 176, 102, 64, 52, 45, 26, 120,
                    250, 93, 240, 239, 18, 170, 50, 54, 165, 10, 198, 231, 189, 143
                ]
            );
        }
        {
            let (pk, _) = ml_dsa_keygen_from_seed(
                MlDsaLevel::MlDsa87,
                &[
                    161, 111, 91, 7, 150, 112, 62, 45, 26, 1, 64, 163, 92, 191, 54, 239, 171, 231,
                    14, 117, 43, 165, 155, 106, 154, 14, 156, 75, 5, 48, 47, 115,
                ],
            );
            let mut xof = Shake256::new();
            xof.absorb(&pk);
            xof.finalize(0x1f);
            let mut digest = [0; 32];
            xof.squeeze(&mut digest);
            assert_eq!(
                digest,
                [
                    38, 116, 168, 255, 113, 81, 180, 147, 251, 69, 45, 170, 146, 10, 95, 235, 92,
                    229, 232, 215, 6, 119, 115, 92, 5, 67, 174, 194, 187, 22, 28, 7
                ]
            );
        }
    }
}

// NIST ACVP seed-format, deterministic, external pure-message vectors.
#[cfg(test)]
mod nist_signature_vectors {
    use super::*;
    #[test]
    fn signatures_match_nist_acvp() {
        {
            let (_, sk) = ml_dsa_keygen_from_seed(
                MlDsaLevel::MlDsa44,
                &[
                    152, 160, 174, 46, 10, 243, 60, 250, 7, 47, 174, 128, 172, 188, 228, 176, 253,
                    125, 39, 199, 131, 192, 140, 66, 191, 145, 120, 72, 12, 109, 75, 175,
                ],
            );
            let signature = ml_dsa_sign_deterministic(
                &sk,
                &[180],
                &[
                    186, 50, 45, 115, 142, 160, 192, 225, 244, 249, 141, 18, 73, 173, 109, 68, 164,
                    19, 82, 169, 231, 111, 239, 50, 146, 250, 177, 151, 7, 11, 116, 29, 191, 209,
                    235, 7, 235, 148, 87, 8, 168, 94, 131, 3, 205, 136, 225, 213, 196, 208, 219,
                    131, 57, 103, 247, 165, 58, 25, 8,
                ],
            )
            .unwrap();
            let mut xof = Shake256::new();
            xof.absorb(&signature);
            xof.finalize(0x1f);
            let mut digest = [0; 32];
            xof.squeeze(&mut digest);
            assert_eq!(
                digest,
                [
                    217, 11, 108, 209, 48, 20, 215, 31, 234, 88, 23, 51, 172, 22, 14, 55, 215, 203,
                    207, 190, 238, 48, 52, 33, 220, 213, 187, 220, 190, 78, 51, 254
                ]
            );
        }
        {
            let (_, sk) = ml_dsa_keygen_from_seed(
                MlDsaLevel::MlDsa65,
                &[
                    242, 122, 234, 254, 137, 17, 144, 237, 193, 221, 109, 189, 154, 130, 58, 2,
                    150, 28, 90, 8, 62, 238, 114, 200, 185, 32, 167, 183, 20, 91, 148, 91,
                ],
            );
            let signature = ml_dsa_sign_deterministic(
                &sk,
                &[155],
                &[
                    70, 126, 37, 117, 60, 101, 236, 70, 192, 84, 236, 3, 183, 145, 106, 33, 219, 3,
                    139, 211, 34, 175, 231, 242, 237, 185, 27, 73, 39, 190, 229, 188, 59, 235, 90,
                    52, 218, 182, 70, 226, 66, 3, 153, 80, 122, 133, 165, 51, 82, 76, 182, 154,
                    225, 31, 221, 161, 179, 255, 43, 130, 72, 47, 73, 90, 165, 103, 137, 93, 196,
                    188, 109, 145, 157, 109, 243, 0, 80, 154, 242, 24, 60, 100, 121, 113, 24, 139,
                    35, 196, 72, 31, 241, 71, 71, 227, 80, 54, 3, 234, 235, 108, 158, 225, 152,
                    204, 189, 206, 37, 5, 228, 38, 192, 164, 71, 114, 101, 153, 102, 77, 68, 144,
                    211, 39, 63, 93, 136, 43, 96, 194, 115, 215, 38, 17, 62, 58, 139, 161, 253,
                    223, 190, 93, 27, 247, 235, 136, 124, 122, 114, 167, 165, 195, 14, 42, 252, 42,
                    166, 41, 131, 149, 172, 124, 44, 65, 252, 207, 174, 61, 30, 186, 26, 11, 93,
                    116, 119, 64, 187, 122, 80, 194, 242, 53, 167, 140, 3, 112, 167, 213, 79, 93,
                    245, 165, 173, 90, 84, 54, 158, 214, 113, 60, 74, 111, 175, 26, 51, 169, 52,
                    182, 255, 75, 135, 155, 207, 49, 240, 0, 178, 202, 24, 110, 12, 249, 173, 205,
                    213, 77, 181, 145, 42, 118, 140, 66, 22, 32, 243, 227, 53, 89, 86, 27, 222,
                    180, 206, 252, 43, 202, 243, 98,
                ],
            )
            .unwrap();
            let mut xof = Shake256::new();
            xof.absorb(&signature);
            xof.finalize(0x1f);
            let mut digest = [0; 32];
            xof.squeeze(&mut digest);
            assert_eq!(
                digest,
                [
                    121, 156, 73, 178, 43, 102, 14, 153, 44, 252, 131, 109, 236, 132, 211, 68, 43,
                    115, 240, 117, 143, 209, 62, 247, 3, 250, 178, 194, 97, 50, 190, 136
                ]
            );
        }
        {
            let (_, sk) = ml_dsa_keygen_from_seed(
                MlDsaLevel::MlDsa87,
                &[
                    241, 66, 33, 72, 75, 202, 212, 149, 195, 236, 70, 126, 132, 61, 130, 242, 222,
                    95, 60, 109, 83, 185, 71, 171, 84, 220, 96, 41, 68, 8, 139, 238,
                ],
            );
            let signature = ml_dsa_sign_deterministic(
                &sk,
                &[236],
                &[
                    0, 166, 235, 255, 124, 159, 230, 108, 169, 95, 95, 192, 105, 177, 30, 68, 217,
                    39, 173, 205, 103,
                ],
            )
            .unwrap();
            let mut xof = Shake256::new();
            xof.absorb(&signature);
            xof.finalize(0x1f);
            let mut digest = [0; 32];
            xof.squeeze(&mut digest);
            assert_eq!(
                digest,
                [
                    149, 97, 117, 195, 215, 19, 134, 146, 199, 236, 47, 34, 27, 78, 176, 188, 225,
                    38, 48, 56, 195, 136, 165, 126, 133, 61, 8, 222, 22, 112, 86, 56
                ]
            );
        }
    }

    #[test]
    fn montgomery_ntt_matches_scalar_zetas_over_1000_random_polynomials() {
        let mut xof = Shake256::new();
        xof.absorb(b"dsig-mldsa-seiler-1000-random-polys-fips204-ntt-kat");
        xof.finalize(0x1f);

        for trial in 0..1000usize {
            let mut raw = [0u8; 1024];
            xof.squeeze(&mut raw);
            let mut a = Poly256::zero();
            for i in 0..MLDSA_N {
                a.coeffs[i] = u32::from_le_bytes([
                    raw[4 * i],
                    raw[4 * i + 1],
                    raw[4 * i + 2],
                    raw[4 * i + 3],
                ]) % MLDSA_Q;
            }
            if trial == 0 {
                a.coeffs = [0u32; MLDSA_N];
            } else if trial == 1 {
                a.coeffs = [MLDSA_Q - 1; MLDSA_N];
            } else if trial == 2 {
                for (idx, slot) in a.coeffs.iter_mut().enumerate() {
                    *slot = if idx % 2 == 0 { 0 } else { MLDSA_Q - 1 };
                }
            }

            let mut ref_ntt = a.clone();
            ref_ntt.ntt_scalar_ref();

            let mut disp_ntt = a.clone();
            disp_ntt.ntt();
            assert_eq!(disp_ntt.coeffs, ref_ntt.coeffs, "ntt mismatch at {trial}");

            disp_ntt.inv_ntt();
            assert_eq!(disp_ntt.coeffs, a.coeffs, "roundtrip mismatch at {trial}");

            // Also verify pointwise_mul + inv_ntt against scalar reference on arbitrary NTT inputs
            let mut raw_b = [0u8; 1024];
            xof.squeeze(&mut raw_b);
            let mut b_ntt = Poly256::zero();
            for i in 0..MLDSA_N {
                b_ntt.coeffs[i] = u32::from_le_bytes([
                    raw_b[4 * i],
                    raw_b[4 * i + 1],
                    raw_b[4 * i + 2],
                    raw_b[4 * i + 3],
                ]) % MLDSA_Q;
            }
            let mut ref_pw = Poly256::zero();
            for i in 0..MLDSA_N {
                ref_pw.coeffs[i] = fq_mul(ref_ntt.coeffs[i], b_ntt.coeffs[i]);
            }
            let got_pw = ref_ntt.pointwise_mul(&b_ntt);
            assert_eq!(got_pw.coeffs, ref_pw.coeffs, "pointwise_mul at {trial}");

            let mut ref_inv = ref_pw.clone();
            ref_inv.inv_ntt_scalar_ref();
            let mut got_inv = got_pw;
            got_inv.inv_ntt();
            assert_eq!(got_inv.coeffs, ref_inv.coeffs, "inv_ntt at {trial}");
        }
    }

    #[test]
    fn batch_expand_a_s_mask_match_scalar_across_all_levels() {
        for level in [
            MlDsaLevel::MlDsa44,
            MlDsaLevel::MlDsa65,
            MlDsaLevel::MlDsa87,
        ] {
            let params = level.params();
            let mut rho = [0u8; 32];
            for (i, b) in rho.iter_mut().enumerate() {
                *b = (0x4Bu8).wrapping_add((i as u8).wrapping_mul(17));
            }
            let got_a = expand_a_ntt(&params, &rho);
            assert_eq!(got_a.len(), params.k);
            for (i, row) in got_a.iter().enumerate() {
                assert_eq!(row.len(), params.ell);
                for (j, poly) in row.iter().enumerate() {
                    let exp = Poly256::rej_ntt_shake128(&rho, j as u8, i as u8);
                    assert_eq!(
                        poly.coeffs, exp.coeffs,
                        "ExpandA mismatch at {level:?} ({i},{j})"
                    );
                }
            }

            let mut seed64 = [0u8; 64];
            for (i, b) in seed64.iter_mut().enumerate() {
                *b = (0x9Du8).wrapping_add((i as u8).wrapping_mul(29));
            }
            let got_s = expand_secret_polys_batch(&seed64, params.ell + params.k, params.eta);
            assert_eq!(got_s.len(), params.ell + params.k);
            for (idx, poly) in got_s.iter().enumerate() {
                let exp = expand_secret_poly(&seed64, idx as u16, params.eta);
                assert_eq!(
                    poly.coeffs, exp.coeffs,
                    "ExpandS mismatch at {level:?} idx={idx}"
                );
            }

            let start_nonce = 21u16;
            let got_y = expand_signing_masks_batch(&params, &seed64, start_nonce);
            assert_eq!(got_y.len(), params.ell);
            for (idx, poly) in got_y.iter().enumerate() {
                let exp = expand_signing_mask(&params, &seed64, start_nonce + (idx as u16));
                assert_eq!(
                    poly.coeffs, exp.coeffs,
                    "ExpandMask mismatch at {level:?} idx={idx}"
                );
            }
        }
    }
}

#[cfg(test)]
mod malformed_parameter_tests {
    use super::*;
    #[test]
    fn decoders_reject_invalid_shapes_and_truncation() {
        for level in [
            MlDsaLevel::MlDsa44,
            MlDsaLevel::MlDsa65,
            MlDsaLevel::MlDsa87,
        ] {
            let p = level.params();
            for len in [0, 1, 31, p.pk_bytes - 1, p.pk_bytes + 1] {
                assert!(pk_decode(&p, &alloc::vec![0; len]).is_none());
            }
            for len in [0, 1, p.c_tilde_bytes - 1, p.sig_bytes - 1, p.sig_bytes + 1] {
                assert!(sig_decode(&p, &alloc::vec![0; len]).is_none());
            }
            let mut malformed = [p; 8];
            malformed[0].pk_bytes = 0;
            malformed[1].sig_bytes = 0;
            malformed[2].k = usize::MAX;
            malformed[3].ell = usize::MAX;
            malformed[4].c_tilde_bytes = usize::MAX;
            malformed[5].z_poly_bytes = 0;
            malformed[6].omega = usize::MAX;
            malformed[7].gamma1 = 0;
            for bad in malformed {
                for bytes in [&[][..], &alloc::vec![0; p.pk_bytes][..]] {
                    assert!(pk_decode(&bad, bytes).is_none());
                }
                for bytes in [&[][..], &alloc::vec![0; p.sig_bytes][..]] {
                    assert!(sig_decode(&bad, bytes).is_none());
                }
            }
        }
    }
}

#[cfg(test)]
mod constant_time_sampling_tests {
    use super::*;

    fn stream(seed: u64, len: usize) -> Vec<u8> {
        let mut xof = Shake256::new();
        xof.absorb(&seed.to_le_bytes());
        xof.finalize(0x1f);
        let mut bytes = vec![0u8; len];
        xof.squeeze(&mut bytes);
        bytes
    }

    /// Sequential `RejBoundedPoly` over a byte stream: the reference.
    fn reference(bytes: &[u8], eta: u32) -> ([u32; MLDSA_N], usize) {
        let mut coeffs = [0u32; MLDSA_N];
        let mut filled = 0;
        for block in bytes.as_chunks::<136>().0 {
            rej_eta_ingest_block(block, eta, &mut coeffs, &mut filled);
        }
        (coeffs, filled)
    }

    #[test]
    fn the_branchless_nibble_map_is_the_fips204_map() {
        for nibble in 0u8..16 {
            let (value, accept) = rej_eta_nibble_ct(nibble as u32, 2);
            match sample_eta2_nibble(nibble) {
                Some(expected) => assert_eq!((value, accept), (expected, 1)),
                None => assert_eq!(accept, 0),
            }
            let (value, accept) = rej_eta_nibble_ct(nibble as u32, 4);
            assert_eq!(accept, (nibble < 9) as u32);
            if nibble < 9 {
                assert_eq!(value, fq_sub(4, nibble as u32));
            }
        }
    }

    #[test]
    fn oblivious_compaction_matches_sequential_rejection_sampling() {
        for eta in [2u32, 4] {
            let len = 136 * rej_eta_fixed_blocks(eta);
            for seed in 0..200u64 {
                let bytes = stream(seed ^ ((eta as u64) << 32), len);
                let (expected, expected_filled) = reference(&bytes, eta);
                assert_eq!(expected_filled, MLDSA_N);
                let mut coeffs = [0xdead_beefu32; MLDSA_N];
                let filled = rej_eta_fill_from_prefix_ct(&bytes, eta, &mut coeffs);
                assert_eq!(filled, MLDSA_N);
                assert_eq!(coeffs, expected, "eta={eta} seed={seed}");
            }
        }
    }

    /// Streams built to reject far more than a real one: runs of rejected
    /// nibbles at the start, at the end, alternating, and a prefix that runs
    /// short, which the sequential continuation then completes.
    #[test]
    fn compaction_handles_dense_rejection_and_a_short_prefix() {
        for eta in [2u32, 4] {
            let blocks = rej_eta_fixed_blocks(eta);
            let len = 136 * blocks;
            let good = stream(77 + eta as u64, len + 4 * 136);
            let patterns: [&dyn Fn(usize) -> bool; 5] = [
                &|i| i < len / 3,
                &|i| i >= len / 2,
                &|i| i % 2 == 0,
                &|i| i % 3 != 0,
                &|_| true,
            ];
            for (which, reject) in patterns.iter().enumerate() {
                let mut bytes = good.clone();
                for (i, byte) in bytes[..len].iter_mut().enumerate() {
                    if reject(i) {
                        *byte = 0xff;
                    } else if which == 2 {
                        // One rejected and one accepted nibble in the same byte.
                        *byte |= 0xf0;
                    }
                }
                let (expected, expected_filled) = reference(&bytes, eta);
                assert_eq!(expected_filled, MLDSA_N);
                let mut coeffs = [0xdead_beefu32; MLDSA_N];
                let mut filled = rej_eta_fill_from_prefix_ct(&bytes[..len], eta, &mut coeffs);
                let (prefix_only, prefix_filled) = reference(&bytes[..len], eta);
                assert_eq!(filled, prefix_filled, "eta={eta} pattern={which}");
                assert_eq!(coeffs[..filled], prefix_only[..filled]);
                assert!(coeffs[filled..].iter().all(|&c| c == 0));
                for block in bytes[len..].as_chunks::<136>().0 {
                    rej_eta_ingest_block(block, eta, &mut coeffs, &mut filled);
                }
                assert_eq!(filled, MLDSA_N);
                assert_eq!(coeffs, expected, "eta={eta} pattern={which}");
            }
        }
    }

    #[test]
    fn barrett_reduction_of_u64_matches_the_remainder() {
        let q = MLDSA_Q as u64;
        let mut samples = vec![
            0,
            1,
            q - 1,
            q,
            q + 1,
            2 * q - 1,
            2 * q,
            u64::MAX,
            u64::MAX - 1,
        ];
        for k in [1u64 << 23, 1 << 32, 1 << 46, 1 << 62, 1 << 63] {
            samples.extend([k - 1, k, k + 1, (k / q) * q, (k / q) * q - 1]);
        }
        let bytes = stream(5, 8 * 4096);
        samples.extend(
            bytes
                .as_chunks::<8>()
                .0
                .iter()
                .map(|c| u64::from_le_bytes(*c)),
        );
        for x in samples {
            assert_eq!(fq_reduce_u64(x) as u64, x % q, "x={x}");
        }
    }

    #[test]
    fn low_bits_magnitude_matches_the_signed_decomposition() {
        for gamma2 in [(MLDSA_Q - 1) / 88, (MLDSA_Q - 1) / 32] {
            for r in (0..MLDSA_Q).step_by(97).chain(MLDSA_Q - 300..MLDSA_Q) {
                let (_, r0) = decompose_ct(r, gamma2);
                assert_eq!(low_bits_abs_ct(r, gamma2), r0.unsigned_abs());
            }
        }
    }

    #[test]
    fn polynomial_equality_reads_all_coefficients() {
        let zero = Poly256::zero();
        assert!(zero == Poly256::zero());
        for index in [0, 1, 127, MLDSA_N - 1] {
            for value in [1u32, 1 << 22, u32::MAX] {
                let mut other = Poly256::zero();
                other.coeffs[index] = value;
                assert!(zero != other);
                assert!(other == other.clone());
            }
        }
    }
}
