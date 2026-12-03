// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Single authoritative `#![no_std]` + `alloc` Zero-Custodian constant-term RLWE core
//! (`Q_RLWE`, `NegacyclicNtt`, `ZcParams`, `ZcLayerParams`, `precompute_pad`, `encrypt_with_pad`,
//! dual white-box `Settled` + `MaskSettled`, and `ePrint 2026/3039` verify-before-decrypt
//! rejection) shared by `dark-pouw::zero_custodian_pouw` and the `wasm32` browser verifiers.

use alloc::collections::BTreeSet;
use alloc::vec;
use alloc::vec::Vec;
use core::sync::atomic::{AtomicU64, Ordering};

use crate::fp61::{BQ5, H5, Q5};
use crate::keccak::{ds, Digest, FieldStream, TurboShake256};
use crate::pouw::settlement::{
    settle_q5_lift_detailed, signed_operand_digest_seq, weight_digest_i8_seq,
};

/// `Q_RLWE = 1 + 8192 * RLWE_COFACTOR * Q5`.
pub const RLWE_COFACTOR: u64 = 333;
/// Prime RLWE modulus (`~2^60.87`), `= 1 mod 8192` and `= 1 mod Q5`.
pub const Q_RLWE: u64 = 1 + 8192 * RLWE_COFACTOR * Q5;
/// Plaintext scale: `DELTA_RLWE * Q5 = Q_RLWE - 1`.
pub const DELTA_RLWE: u64 = (Q_RLWE - 1) / Q5;
/// Largest supported ring degree (`Q_RLWE = 1 mod 2 * ZC_RING_N_MAX`).
pub const ZC_RING_N_MAX: usize = 4096;
/// Signed base-`2^8` digits of a centered `Q5` residue.
pub const ZC_GADGET_T: usize = 5;
/// `|digit| <= 128`.
pub const ZC_DIGIT_ABS_MAX: u64 = 128;
/// RLWE errors are uniform on `[-2^ZC_RLWE_ERR_BITS, 2^ZC_RLWE_ERR_BITS]`.
pub const ZC_RLWE_ERR_BITS: u32 = 13;
/// Columns of public `A` one secret row `S[m, .]` may be used against.
pub const ZC_SESSION_COLUMN_CAP: u64 = 1 << 24;
/// Per-call failure budget (`log2`) of each noise tail.
pub const ZC_FAIL_LOG2_MAX: f64 = -64.0;
/// Independent `Z_q` probes of public mask settlement (`q^-3 < 2^-182`).
pub const MASK_PROBES: usize = 3;

const fn neg_inv_mod_2_64(q: u64) -> u64 {
    let mut inv = q;
    let mut i = 0;
    while i < 6 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(q.wrapping_mul(inv)));
        i += 1;
    }
    inv.wrapping_neg()
}

const fn pow2_mod(e: u32, q: u64) -> u64 {
    let mut r = 1u128;
    let mut i = 0;
    while i < e {
        r = (r << 1) % q as u128;
        i += 1;
    }
    r as u64
}

pub const QINV_NEG: u64 = neg_inv_mod_2_64(Q_RLWE);
/// `2^128 mod Q_RLWE`.
pub const R2: u64 = pow2_mod(128, Q_RLWE);

#[inline(always)]
pub const fn redc(t: u128) -> u64 {
    let m = (t as u64).wrapping_mul(QINV_NEG);
    let u = ((t + m as u128 * Q_RLWE as u128) >> 64) as u64;
    if u >= Q_RLWE { u - Q_RLWE } else { u }
}

#[inline(always)]
pub const fn mont_mul(a: u64, b: u64) -> u64 {
    redc(a as u128 * b as u128)
}

#[inline(always)]
pub const fn add_q(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= Q_RLWE { s - Q_RLWE } else { s }
}

#[inline(always)]
pub const fn sub_q(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + Q_RLWE - b }
}

#[inline(always)]
pub const fn mul_q(a: u64, b: u64) -> u64 {
    (a as u128 * b as u128 % Q_RLWE as u128) as u64
}

pub const fn pow_q(mut b: u64, mut e: u64) -> u64 {
    let mut r = 1u64;
    while e > 0 {
        if e & 1 == 1 {
            r = mul_q(r, b);
        }
        b = mul_q(b, b);
        e >>= 1;
    }
    r
}

#[inline(always)]
pub const fn res_q(v: i64) -> u64 {
    if v >= 0 {
        v as u64
    } else {
        Q_RLWE - v.unsigned_abs()
    }
}

#[inline(always)]
pub const fn center_q5(v: u64) -> i64 {
    v as i64 - (Q5 as i64) * ((v > H5) as i64)
}

/// The five signed base-`2^8` digits of `|v| <= H5`: `v = sum_k digit[k] * 2^(8k)`, each in `[-128, 127]`.
pub fn signed_digits(v: i64) -> [i8; ZC_GADGET_T] {
    debug_assert!(v.unsigned_abs() <= H5);
    let mut rem = v;
    let mut out = [0i8; ZC_GADGET_T];
    for d in &mut out {
        *d = rem as i8;
        rem = (rem - *d as i64) >> 8;
    }
    debug_assert_eq!(rem, 0);
    out
}

/// `#![no_std]` IEEE-754 `sqrt(x)` for positive finite `f64` (accurate to `< 1 ulp`).
#[inline]
pub fn sqrt_f64(x: f64) -> f64 {
    if x <= 0.0 {
        return 0.0;
    }
    let mut y = f64::from_bits((x.to_bits() >> 1) + (0x3ff0_0000_0000_0000u64 >> 1));
    for _ in 0..8 {
        y = 0.5 * (y + x / y);
    }
    y
}

/// `#![no_std]` IEEE-754 `log2(x)` for positive finite `f64` (accurate to `< 1e-14`).
#[inline]
pub fn log2_f64(x: f64) -> f64 {
    const LN2: f64 = core::f64::consts::LN_2;
    let bits = x.to_bits();
    let exp = ((bits >> 52) & 0x7ff) as i32 - 1023;
    let m = f64::from_bits((bits & 0x000f_ffff_ffff_ffff) | 0x3ff0_0000_0000_0000);
    // Reduce `m in [1, 2)` to `[1/sqrt(2), sqrt(2))` so `|y| < 0.172` and series converges rapidly.
    let (m, adj) = if m > core::f64::consts::SQRT_2 {
        (m * 0.5, 1.0)
    } else {
        (m, 0.0)
    };
    let y = (m - 1.0) / (m + 1.0);
    let y2 = y * y;
    let mut term = y;
    let mut sum = y;
    let mut k = 3.0;
    while k <= 21.0 {
        term *= y2;
        sum += term / k;
        k += 2.0;
    }
    let ln_m = 2.0 * sum;
    (exp as f64) + adj + ln_m / LN2
}

/// Negacyclic NTT over `Z_{Q_RLWE}[X] / (X^n + 1)`.
#[derive(Clone, Debug)]
pub struct NegacyclicNtt {
    n: usize,
    psi_rev: Vec<u64>,
    psi_inv_rev: Vec<u64>,
    n_inv_mont: u64,
}

impl NegacyclicNtt {
    pub fn new(n: usize) -> Self {
        assert!(
            n.is_power_of_two() && (2..=ZC_RING_N_MAX).contains(&n),
            "ring degree {n} not a power of two in 2..={ZC_RING_N_MAX}"
        );
        let exp = (Q_RLWE - 1) / (2 * n as u64);
        let psi = (2u64..)
            .map(|g| pow_q(g, exp))
            .find(|&p| pow_q(p, n as u64) == Q_RLWE - 1)
            .expect("a 2n-th root exists");
        let psi_inv = pow_q(psi, Q_RLWE - 2);
        let bits = n.trailing_zeros();
        let table = |root: u64| -> Vec<u64> {
            let mut pows = vec![1u64; n];
            for i in 1..n {
                pows[i] = mul_q(pows[i - 1], root);
            }
            (0..n)
                .map(|i| mont_mul(pows[i.reverse_bits() >> (usize::BITS - bits)], R2))
                .collect()
        };
        Self {
            n,
            psi_rev: table(psi),
            psi_inv_rev: table(psi_inv),
            n_inv_mont: mont_mul(pow_q(n as u64, Q_RLWE - 2), R2),
        }
    }

    pub fn degree(&self) -> usize {
        self.n
    }

    pub fn forward(&self, a: &mut [u64]) {
        assert_eq!(a.len(), self.n);
        let (mut t, mut m) = (self.n, 1);
        while m < self.n {
            t >>= 1;
            for i in 0..m {
                let w = self.psi_rev[m + i];
                let (lo, hi) = a[2 * i * t..2 * i * t + 2 * t].split_at_mut(t);
                for (x, y) in lo.iter_mut().zip(hi) {
                    let v = mont_mul(*y, w);
                    (*x, *y) = (add_q(*x, v), sub_q(*x, v));
                }
            }
            m <<= 1;
        }
    }

    pub fn inverse(&self, a: &mut [u64]) {
        assert_eq!(a.len(), self.n);
        let (mut t, mut m) = (1, self.n);
        while m > 1 {
            let h = m >> 1;
            for i in 0..h {
                let w = self.psi_inv_rev[h + i];
                let (lo, hi) = a[2 * i * t..2 * i * t + 2 * t].split_at_mut(t);
                for (x, y) in lo.iter_mut().zip(hi) {
                    let (u, v) = (*x, *y);
                    *x = add_q(u, v);
                    *y = mont_mul(sub_q(u, v), w);
                }
            }
            t <<= 1;
            m = h;
        }
        for x in a.iter_mut() {
            *x = mont_mul(*x, self.n_inv_mont);
        }
    }
}

/// `acc[i] += sum_r b[r * n + i] * h[r * n + i]` over `Z_{Q_RLWE}` (one side in Montgomery form).
pub fn dot_slots(acc: &mut [u64], b: &[u64], h: &[u64], n: usize) {
    debug_assert_eq!(b.len(), h.len());
    let mut wide = vec![0u128; n];
    for (bc, hc) in b.chunks(4 * n).zip(h.chunks(4 * n)) {
        wide.fill(0);
        for (br, hr) in bc.chunks_exact(n).zip(hc.chunks_exact(n)) {
            for ((w, &x), &y) in wide.iter_mut().zip(br).zip(hr) {
                *w += x as u128 * y as u128;
            }
        }
        for (a, &w) in acc.iter_mut().zip(&wide) {
            *a = add_q(*a, redc(w));
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZcParams {
    pub d: usize,
    pub ring_n: usize,
    production: bool,
}

impl ZcParams {
    pub const fn standard128() -> Self {
        Self {
            d: 2560,
            ring_n: 4096,
            production: true,
        }
    }

    pub const fn everyday80() -> Self {
        Self {
            d: 1536,
            ring_n: 2048,
            production: true,
        }
    }

    pub fn insecure_test(d: usize, ring_n: usize) -> Self {
        assert!(d >= 1 && ring_n.is_power_of_two() && (2..=ZC_RING_N_MAX).contains(&ring_n));
        Self {
            d,
            ring_n,
            production: false,
        }
    }

    pub const fn from_raw(d: usize, ring_n: usize, production: bool) -> Self {
        Self {
            d,
            ring_n,
            production,
        }
    }

    pub const fn is_production(&self) -> bool {
        self.production
    }

    pub const fn ct_per_row(&self) -> usize {
        self.d * ZC_GADGET_T
    }

    pub const fn blocks(&self, n_cols: usize) -> usize {
        n_cols.div_ceil(self.ring_n)
    }

    pub const fn upload_bytes_per_row(&self) -> usize {
        (self.ct_per_row() * self.ring_n * 61).div_ceil(8)
    }

    pub const fn mask_bytes_per_row(&self, n_cols: usize) -> usize {
        (self.blocks(n_cols) * self.ring_n * 61).div_ceil(8)
    }

    pub fn mask_error_bound(&self, entries: usize) -> u64 {
        let l2 = (self.ct_per_row() * self.ring_n) as f64
            * (ZC_DIGIT_ABS_MAX * ZC_DIGIT_ABS_MAX) as f64;
        let bits = 1.0 - ZC_FAIL_LOG2_MAX + log2_f64(entries.max(1) as f64);
        let tau = (1u64 << ZC_RLWE_ERR_BITS) as f64
            * sqrt_f64(2.0 * l2 * core::f64::consts::LN_2 * bits);
        let tau_ceil = {
            let t = tau as u64;
            if (t as f64) < tau { t + 1 } else { t }
        };
        let rho = tau_ceil + self.d as u64 + 2;
        rho.div_ceil(DELTA_RLWE) + 1
    }

    pub fn absorb(&self, h: &mut TurboShake256) {
        h.absorb_u64(self.d as u64)
            .absorb_u64(self.ring_n as u64)
            .absorb_u64(ZC_GADGET_T as u64)
            .absorb_u64(Q_RLWE)
            .absorb_u64(Q5)
            .absorb_u32(ZC_RLWE_ERR_BITS)
            .absorb(&[self.production as u8]);
    }
}

pub fn lwe_noise_tail_log2(l2sq: u64, wmax: u32, tau: f64) -> f64 {
    let v = 0.5 * l2sq as f64;
    1.0 - tau * tau / (2.0 * (v + wmax as f64 * tau / 3.0)) / core::f64::consts::LN_2
}

pub fn expand_lwe_a_seq(seed: &Digest, layer: u64, d: usize, k: usize) -> Vec<u64> {
    let mut a = vec![0u64; d * k];
    for row in 0..d {
        let mut h = TurboShake256::new(ds::KEYGEN);
        h.absorb(seed)
            .absorb(b"dark-pouw/zc/lwe-a/v1")
            .absorb_u64(layer)
            .absorb_u64(d as u64)
            .absorb_u64(k as u64)
            .absorb_u64(row as u64);
        let mut st = h.reader();
        for v in &mut a[row * k..(row + 1) * k] {
            *v = st.next_below(Q5);
        }
    }
    a
}

pub fn expand_rlwe_a(seed: &Digest, params: &ZcParams, m: usize, r: usize, out: &mut [u64]) {
    debug_assert_eq!(out.len(), params.ring_n);
    let mut h = TurboShake256::new(ds::KEYGEN);
    h.absorb(seed).absorb(b"dark-pouw/zc/rlwe-a/v1");
    params.absorb(&mut h);
    h.absorb_u64(m as u64).absorb_u64(r as u64);
    let mut st = h.reader();
    for v in out {
        *v = st.next_below(Q_RLWE);
    }
}

pub fn setup_context(
    seed: &Digest,
    layer: u64,
    params: &ZcParams,
    k: usize,
    n_cols: usize,
) -> Digest {
    let mut h = TurboShake256::new(ds::FREIVALDS);
    h.absorb(b"dark-pouw/zc/setup/v1")
        .absorb(seed)
        .absorb_u64(layer);
    params.absorb(&mut h);
    h.absorb_u64(k as u64).absorb_u64(n_cols as u64);
    h.digest32()
}

pub fn ct_leaf_digest(m: usize, r: usize, poly: &[u64]) -> Digest {
    let mut h = TurboShake256::new(ds::FREIVALDS);
    h.absorb(b"dark-pouw/zc/ct-leaf/v1")
        .absorb_u64(m as u64)
        .absorb_u64(r as u64);
    let mut buf = [0u8; 4096];
    for chunk in poly.chunks(512) {
        for (i, &v) in chunk.iter().enumerate() {
            buf[8 * i..8 * i + 8].copy_from_slice(&v.to_le_bytes());
        }
        h.absorb(&buf[..8 * chunk.len()]);
    }
    h.digest32()
}

pub fn ct_row_digest(m: usize, leaves: &[Digest]) -> Digest {
    let mut h = TurboShake256::new(ds::FREIVALDS);
    h.absorb(b"dark-pouw/zc/ct-row/v1")
        .absorb_u64(m as u64)
        .absorb_u64(leaves.len() as u64);
    for l in leaves {
        h.absorb(l);
    }
    h.digest32()
}

pub fn upload_row_digest_seq(params: &ZcParams, m: usize, row: &[u64]) -> Digest {
    assert_eq!(row.len(), params.ct_per_row() * params.ring_n);
    let leaves: Vec<Digest> = (0..params.ct_per_row())
        .map(|r| ct_leaf_digest(m, r, &row[r * params.ring_n..(r + 1) * params.ring_n]))
        .collect();
    ct_row_digest(m, &leaves)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZcLayerParams {
    pub params: ZcParams,
    pub seed: Digest,
    pub layer: u64,
    pub k: usize,
    pub n_cols: usize,
    pub delta_bits: u32,
    pub msg_abs_max: i64,
    pub col_l1_max: u64,
    pub col_l2sq_max: u64,
    pub max_rows: usize,
    pub w_digest: Digest,
    pub hint_digest: Digest,
}

impl ZcLayerParams {
    pub fn derive_from_weight(
        params: ZcParams,
        seed: Digest,
        layer: u64,
        k: usize,
        n_cols: usize,
        w: &[i8],
        w_digest: Digest,
        hint_digest: Digest,
        max_rows: usize,
    ) -> Option<Self> {
        if w.len() != k.checked_mul(n_cols)?
            || weight_digest_i8_seq(w, k, n_cols) != w_digest
            || max_rows == 0
        {
            return None;
        }
        let (mut l1, mut l2) = (vec![0u64; n_cols], vec![0u64; n_cols]);
        let mut wmax = 0u32;
        for row in w.chunks_exact(n_cols) {
            for ((a1, a2), &v) in l1.iter_mut().zip(&mut l2).zip(row) {
                let a = v.unsigned_abs() as u64;
                *a1 += a;
                *a2 += a * a;
                wmax = wmax.max(a as u32);
            }
        }
        let col_l1_max = l1.into_iter().max()?;
        let col_l2sq_max = l2.into_iter().max()?;
        let entries = max_rows.checked_mul(n_cols)?;
        let eps = params.mask_error_bound(entries);
        for delta_bits in 4..=36u32 {
            let delta = 1u64 << delta_bits;
            let tail = lwe_noise_tail_log2(col_l2sq_max, wmax, (delta / 4 - 1) as f64)
                + log2_f64(entries as f64);
            if tail <= ZC_FAIL_LOG2_MAX && eps <= delta / 4 {
                let msg_abs_max = ((H5 - delta / 2) / delta) as i64 - 1;
                return (msg_abs_max >= 1).then_some(Self {
                    params,
                    seed,
                    layer,
                    k,
                    n_cols,
                    delta_bits,
                    msg_abs_max,
                    col_l1_max,
                    col_l2sq_max,
                    max_rows,
                    w_digest,
                    hint_digest,
                });
            }
        }
        None
    }

    pub const fn delta(&self) -> u64 {
        1u64 << self.delta_bits
    }

    pub const fn x_abs_max(&self) -> i64 {
        if self.col_l1_max == 0 {
            i8::MAX as i64
        } else {
            let v = self.msg_abs_max / self.col_l1_max as i64;
            if v > i8::MAX as i64 { i8::MAX as i64 } else { v }
        }
    }

    pub fn digest(&self) -> Digest {
        let mut h = TurboShake256::new(ds::FREIVALDS);
        h.absorb(b"dark-pouw/zc/layer/v1")
            .absorb(&self.seed)
            .absorb_u64(self.layer);
        self.params.absorb(&mut h);
        h.absorb_u64(self.k as u64)
            .absorb_u64(self.n_cols as u64)
            .absorb_u32(self.delta_bits)
            .absorb_u64(self.msg_abs_max as u64)
            .absorb_u64(self.col_l1_max)
            .absorb_u64(self.col_l2sq_max)
            .absorb_u64(self.max_rows as u64)
            .absorb(&self.w_digest)
            .absorb(&self.hint_digest);
        h.digest32()
    }

    pub fn check_window(&self, x: &[i8]) -> Result<(), ZcError> {
        let window = self.msg_abs_max as u128;
        for row in x.chunks_exact(self.k) {
            let sup = row.iter().map(|&v| v.unsigned_abs() as u128).max().unwrap_or(0);
            let l2sq: u128 = row.iter().map(|&v| (v as i64 * v as i64) as u128).sum();
            if sup * self.col_l1_max as u128 > window
                && l2sq * self.col_l2sq_max as u128 > window * window
            {
                return Err(ZcError::MessageRange);
            }
        }
        Ok(())
    }

    pub fn query_context(&self, rows: usize) -> Digest {
        let mut h = TurboShake256::new(ds::FREIVALDS);
        h.absorb(b"dark-pouw/zc/query/v1")
            .absorb(&self.digest())
            .absorb_u64(rows as u64);
        h.digest32()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZcError {
    Params,
    Shape,
    MessageRange,
    LayerReused,
    SampleCap,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZcReject {
    Params,
    Product,
    Mask,
    Binding,
    SketchRetired,
}

#[derive(Clone, Debug)]
pub struct ZcQuery {
    pub layer: u64,
    pub rows: usize,
    pub k: usize,
    pub b: Vec<u64>,
}

impl ZcQuery {
    pub fn wire_bytes(&self) -> usize {
        8 + 5 * self.b.len()
    }

    pub fn centered(&self) -> Vec<i64> {
        self.b.iter().map(|&v| center_q5(v)).collect()
    }
}

#[derive(Clone, Debug)]
pub struct ZcResponse {
    pub y5: Vec<i64>,
    pub z: Vec<i32>,
    pub b_star: Vec<u64>,
}

impl ZcResponse {
    pub fn wire_bytes(&self) -> usize {
        5 * self.y5.len() + 3 * self.z.len() + (self.b_star.len() * 61).div_ceil(8)
    }
}

pub struct ZcPad {
    pub layer_digest: Digest,
    pub layer: u64,
    pub rows: usize,
    pub k: usize,
    pub b_mask: Vec<u64>,
}

impl Drop for ZcPad {
    fn drop(&mut self) {
        for v in self.b_mask.iter_mut() {
            unsafe { core::ptr::write_volatile(v, 0) };
        }
        core::sync::atomic::compiler_fence(Ordering::SeqCst);
    }
}

pub struct ZcPending {
    pub layer_digest: Digest,
    pub rows: usize,
    pub b_c: Vec<i64>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaskStatement {
    pub params: ZcParams,
    pub seed: Digest,
    pub hint_digest: Digest,
    pub rows: usize,
    pub b_hat_digests: Vec<Digest>,
    pub context: Digest,
}

pub struct MaskSettled {
    a_prime: Vec<u64>,
    b_star: Vec<u64>,
    statement: MaskStatement,
}

impl MaskSettled {
    pub fn statement(&self) -> &MaskStatement {
        &self.statement
    }
}

/// `#![no_std]` single-threaded exact integer GEMM `a (rows x k) * w (k x n)`.
pub fn exact_int_gemm_seq(a: &[i64], w: &[i8], rows: usize, k: usize, n: usize) -> Vec<i128> {
    assert_eq!(a.len(), rows * k);
    assert_eq!(w.len(), k * n);
    let mut out = vec![0i128; rows * n];
    for m in 0..rows {
        let a_row = &a[m * k..(m + 1) * k];
        let o_row = &mut out[m * n..(m + 1) * n];
        for kk in 0..k {
            let av = a_row[kk] as i128;
            if av == 0 {
                continue;
            }
            let w_row = &w[kk * n..(kk + 1) * n];
            for (o, &wv) in o_row.iter_mut().zip(w_row) {
                *o += av * wv as i128;
            }
        }
    }
    out
}

pub fn q5_product_seq(left_c: &[i64], rows: usize, w: &[i8], k: usize, n: usize) -> (Vec<i64>, Vec<i32>) {
    let prod = exact_int_gemm_seq(left_c, w, rows, k, n);
    let mut y = Vec::with_capacity(prod.len());
    let mut z = Vec::with_capacity(prod.len());
    for p in prod {
        let yc = center_q5(BQ5.reduce_i128(p));
        let zv = ((p - yc as i128) / Q5 as i128) as i32;
        y.push(yc);
        z.push(zv);
    }
    (y, z)
}

/// Single-threaded `#![no_std]` transformed public hint `H = A * W mod Q5` in Montgomery NTT form.
#[derive(Clone)]
pub struct ZcHintNttCore {
    pub params: ZcParams,
    pub seed: Digest,
    pub layer: u64,
    pub k: usize,
    pub n_cols: usize,
    pub data: Vec<u64>,
    pub digest: Digest,
    pub w_digest: Digest,
    pub ntt: NegacyclicNtt,
}

impl ZcHintNttCore {
    pub fn setup(
        params: &ZcParams,
        seed: &Digest,
        layer: u64,
        w: &[i8],
        k: usize,
        n_cols: usize,
    ) -> Option<Self> {
        let a_c: Vec<i64> = expand_lwe_a_seq(seed, layer, params.d, k)
            .into_iter()
            .map(center_q5)
            .collect();
        let (h_c, z) = q5_product_seq(&a_c, params.d, w, k, n_cols);
        let ctx = setup_context(seed, layer, params, k, n_cols);
        let rep = settle_q5_lift_detailed(&a_c, w, &h_c, &z, params.d, k, n_cols, &ctx).ok()?;
        if !rep.ok {
            return None;
        }
        let n = params.ring_n;
        let ntt = NegacyclicNtt::new(n);
        let blocks = params.blocks(n_cols);
        let row_len = params.ct_per_row() * n;
        let mut data = vec![0u64; blocks * row_len];
        for j in 0..blocks {
            let cols = (n_cols - j * n).min(n);
            for dd in 0..params.d {
                let base = j * row_len + dd * ZC_GADGET_T * n;
                for u in 0..cols {
                    let digs = signed_digits(h_c[dd * n_cols + j * n + u]);
                    for kk in 0..ZC_GADGET_T {
                        data[base + kk * n + u] = res_q(digs[kk] as i64);
                    }
                }
                for kk in 0..ZC_GADGET_T {
                    let poly = &mut data[base + kk * n..base + (kk + 1) * n];
                    ntt.forward(poly);
                    for x in poly {
                        *x = mont_mul(*x, R2);
                    }
                }
            }
        }
        let mut h = TurboShake256::new(ds::FREIVALDS);
        h.absorb(b"dark-pouw/zc/hint/v1")
            .absorb(seed)
            .absorb_u64(layer);
        params.absorb(&mut h);
        h.absorb_u64(k as u64)
            .absorb_u64(n_cols as u64)
            .absorb(&rep.w_digest)
            .absorb(&signed_operand_digest_seq(&h_c, params.d, n_cols, H5));
        Some(Self {
            params: *params,
            seed: *seed,
            layer,
            k,
            n_cols,
            data,
            digest: h.digest32(),
            w_digest: rep.w_digest,
            ntt,
        })
    }

    pub fn block(&self, j: usize) -> &[u64] {
        let row_len = self.params.ct_per_row() * self.params.ring_n;
        &self.data[j * row_len..(j + 1) * row_len]
    }

    pub fn eval_row(&self, ct_row: &[u64]) -> Vec<u64> {
        let n = self.params.ring_n;
        assert_eq!(ct_row.len(), self.params.ct_per_row() * n);
        let blocks = self.params.blocks(self.n_cols);
        let mut out = vec![0u64; blocks * n];
        for j in 0..blocks {
            dot_slots(&mut out[j * n..(j + 1) * n], ct_row, self.block(j), n);
        }
        out
    }

    pub fn public_mask_row(&self, m: usize) -> Vec<u64> {
        let p = &self.params;
        let mut a_row = vec![0u64; p.ct_per_row() * p.ring_n];
        for r in 0..p.ct_per_row() {
            expand_rlwe_a(&self.seed, p, m, r, &mut a_row[r * p.ring_n..(r + 1) * p.ring_n]);
        }
        self.eval_row(&a_row)
    }

    pub fn respond(&self, w: &[i8], query: &ZcQuery, upload: &[u64]) -> Option<ZcResponse> {
        let row_len = self.params.ct_per_row() * self.params.ring_n;
        if query.layer != self.layer
            || query.k != self.k
            || query.b.len() != query.rows * query.k
            || query.b.iter().any(|&v| v >= Q5)
            || upload.len() != query.rows * row_len
            || upload.iter().any(|&v| v >= Q_RLWE)
        {
            return None;
        }
        let (y5, z) = q5_product_seq(&query.centered(), query.rows, w, self.k, self.n_cols);
        let mut b_star = Vec::with_capacity(query.rows * self.params.blocks(self.n_cols) * self.params.ring_n);
        for row in upload.chunks_exact(row_len) {
            b_star.extend(self.eval_row(row));
        }
        Some(ZcResponse { y5, z, b_star })
    }
}

/// Single-threaded `#![no_std]` public white-box mask settlement (bit-identical to `dark_pouw::zero_custodian_pouw::settle_mask`).
pub fn settle_mask_seq(
    hint: &ZcHintNttCore,
    rows: usize,
    b_hat_digests: &[Digest],
    b_hat: &dyn Fn(usize, usize, &mut [u64]),
    a_prime: &[u64],
    b_star: &[u64],
    context: &Digest,
) -> Option<MaskSettled> {
    let p = hint.params;
    let (n, blocks, ct_per_row) = (p.ring_n, p.blocks(hint.n_cols), p.ct_per_row());
    if rows == 0
        || b_hat_digests.len() != rows
        || a_prime.len() != rows * blocks * n
        || b_star.len() != rows * blocks * n
    {
        return None;
    }
    if a_prime.iter().chain(b_star).any(|&v| v >= Q_RLWE) {
        return None;
    }
    let statement = MaskStatement {
        params: p,
        seed: hint.seed,
        hint_digest: hint.digest,
        rows,
        b_hat_digests: b_hat_digests.to_vec(),
        context: *context,
    };

    let mut h = TurboShake256::new(ds::FREIVALDS);
    h.absorb(b"dark-pouw/zc/mask-settlement/v1")
        .absorb(context)
        .absorb(&hint.seed)
        .absorb(&hint.digest);
    p.absorb(&mut h);
    h.absorb_u64(rows as u64).absorb_u64(blocks as u64);
    for d in b_hat_digests {
        h.absorb(d);
    }
    let mut buf = [0u8; 4096];
    for part in [a_prime, b_star] {
        for chunk in part.chunks(512) {
            for (i, &v) in chunk.iter().enumerate() {
                buf[8 * i..8 * i + 8].copy_from_slice(&v.to_le_bytes());
            }
            h.absorb(&buf[..8 * chunk.len()]);
        }
    }
    let mut rd = h.reader();
    let v: Vec<u64> = (0..MASK_PROBES * blocks)
        .map(|_| mont_mul(rd.next_below(Q_RLWE), R2))
        .collect();

    // `hv[l][r][i] = sum_j H^[j][r][i] * v[l][j]` in Montgomery form.
    let mut hv = vec![0u64; MASK_PROBES * ct_per_row * n];
    for j in 0..blocks {
        let hb = hint.block(j);
        for l in 0..MASK_PROBES {
            let vj = v[l * blocks + j];
            for (dst, &x) in hv[l * ct_per_row * n..(l + 1) * ct_per_row * n]
                .iter_mut()
                .zip(hb)
            {
                *dst = add_q(*dst, mont_mul(x, vj));
            }
        }
    }

    let mut ct = vec![0u64; ct_per_row * n];
    let mut lhs = vec![0u64; n];
    let mut rhs = vec![0u64; n];
    for m in 0..rows {
        for comp in 0..2 {
            let mut leaves = if comp == 1 {
                Vec::with_capacity(ct_per_row)
            } else {
                Vec::new()
            };
            for r in 0..ct_per_row {
                let poly = &mut ct[r * n..(r + 1) * n];
                if comp == 0 {
                    expand_rlwe_a(&hint.seed, &p, m, r, poly);
                } else {
                    b_hat(m, r, poly);
                    if poly.iter().any(|&x| x >= Q_RLWE) {
                        return None;
                    }
                    leaves.push(ct_leaf_digest(m, r, poly));
                }
            }
            if comp == 1 && ct_row_digest(m, &leaves) != b_hat_digests[m] {
                return None;
            }
            let out_slice = if comp == 0 { a_prime } else { b_star };
            for l in 0..MASK_PROBES {
                lhs.fill(0);
                dot_slots(&mut lhs, &ct, &hv[l * ct_per_row * n..(l + 1) * ct_per_row * n], n);
                rhs.fill(0);
                for j in 0..blocks {
                    let vj = v[l * blocks + j];
                    for (a, &x) in rhs
                        .iter_mut()
                        .zip(&out_slice[(m * blocks + j) * n..(m * blocks + j + 1) * n])
                    {
                        *a = add_q(*a, mont_mul(x, vj));
                    }
                }
                if lhs != rhs {
                    return None;
                }
            }
        }
    }
    Some(MaskSettled {
        a_prime: a_prime.to_vec(),
        b_star: b_star.to_vec(),
        statement,
    })
}

/// Derive a deterministic 32-byte seed matching `SeedSource::FixedForBenchmark(base).draw(label)`.
pub fn derive_fixed_seed(base: &[u8], label: &[u8]) -> Digest {
    let mut h = TurboShake256::new(ds::SEED);
    h.absorb_u64(base.len() as u64).absorb(base).absorb(label);
    h.digest32()
}

#[inline]
fn sample_ternary(st: &mut FieldStream) -> i8 {
    st.next_mod(3) as i8 - 1
}

/// `#![no_std]` + `alloc` Zero-Custodian thin client session (for WASM / embedded / browser).
pub struct ZcSessionCore {
    pub params: ZcParams,
    pub seed: Digest,
    pub rows: usize,
    key: Digest,
    s: Vec<i8>,
    sk_hat: Vec<u64>,
    ntt: NegacyclicNtt,
    used_layers: BTreeSet<u64>,
    columns_used: u64,
    upload_digests: Vec<Option<Digest>>,
    sk_decryptions: AtomicU64,
}

impl Drop for ZcSessionCore {
    fn drop(&mut self) {
        for b in self.key.iter_mut() {
            unsafe { core::ptr::write_volatile(b, 0) };
        }
        for b in self.s.iter_mut() {
            unsafe { core::ptr::write_volatile(b, 0) };
        }
        for b in self.sk_hat.iter_mut() {
            unsafe { core::ptr::write_volatile(b, 0) };
        }
        core::sync::atomic::compiler_fence(Ordering::SeqCst);
    }
}

impl ZcSessionCore {
    pub fn new_from_key(params: &ZcParams, seed: &Digest, rows: usize, key: Digest) -> Self {
        assert!(rows >= 1);
        let ntt = NegacyclicNtt::new(params.ring_n);
        let stream = |label: &[u8]| {
            let mut h = TurboShake256::new(ds::KEYGEN);
            h.absorb(&key).absorb(label);
            h.reader()
        };
        let mut st = stream(b"dark-pouw/zc/s/v1");
        let s: Vec<i8> = (0..rows * params.d)
            .map(|_| sample_ternary(&mut st))
            .collect();
        let mut st = stream(b"dark-pouw/zc/rlwe-sk/v1");
        let mut sk_hat: Vec<u64> = (0..params.ring_n)
            .map(|_| res_q(sample_ternary(&mut st) as i64))
            .collect();
        ntt.forward(&mut sk_hat);
        for x in &mut sk_hat {
            *x = mont_mul(*x, R2);
        }
        Self {
            params: *params,
            seed: *seed,
            rows,
            key,
            s,
            sk_hat,
            ntt,
            used_layers: BTreeSet::new(),
            columns_used: 0,
            upload_digests: vec![None; rows],
            sk_decryptions: AtomicU64::new(0),
        }
    }

    pub fn sk_decryptions(&self) -> u64 {
        self.sk_decryptions.load(Ordering::SeqCst)
    }

    pub fn upload_poly(&self, m: usize, r: usize, out: &mut [u64]) {
        let (n, d, k) = (self.params.ring_n, r / ZC_GADGET_T, r % ZC_GADGET_T);
        assert!(m < self.rows && d < self.params.d && out.len() == n);
        let mut h = TurboShake256::new(ds::NOISE);
        h.absorb(&self.key)
            .absorb(b"dark-pouw/zc/rlwe-e/v1")
            .absorb_u64(m as u64)
            .absorb_u64(r as u64);
        let mut st = h.reader();
        let half = 1i64 << ZC_RLWE_ERR_BITS;
        let mut e = vec![0u64; n];
        for x in &mut e {
            let bits = u16::from_le_bytes([st.next_byte(), st.next_byte()]);
            *x = res_q((bits & 0x3FFF) as i64 - half + (bits >> 15) as i64);
        }
        self.ntt.forward(&mut e);
        expand_rlwe_a(&self.seed, &self.params, m, r, out);
        let msg = mul_q(
            mul_q(DELTA_RLWE, 1u64 << (8 * k)),
            res_q(self.s[m * self.params.d + d] as i64),
        );
        for ((b, &err), &sk) in out.iter_mut().zip(&e).zip(&self.sk_hat) {
            *b = add_q(add_q(mont_mul(*b, sk), err), msg);
        }
    }

    pub fn upload_row(&mut self, m: usize) -> Vec<u64> {
        let n = self.params.ring_n;
        let mut row = vec![0u64; self.params.ct_per_row() * n];
        for r in 0..self.params.ct_per_row() {
            self.upload_poly(m, r, &mut row[r * n..(r + 1) * n]);
        }
        self.upload_digests[m] = Some(upload_row_digest_seq(&self.params, m, &row));
        row
    }

    pub fn upload_digests(&self) -> Option<Vec<Digest>> {
        self.upload_digests.iter().copied().collect()
    }

    pub fn precompute_pad(&mut self, lp: &ZcLayerParams) -> Result<ZcPad, ZcError> {
        if lp.params != self.params || lp.seed != self.seed {
            return Err(ZcError::Params);
        }
        let (d, k) = (self.params.d, lp.k);
        if self.rows > lp.max_rows {
            return Err(ZcError::Shape);
        }
        if self.used_layers.contains(&lp.layer) {
            return Err(ZcError::LayerReused);
        }
        let columns = self
            .columns_used
            .checked_add(k as u64)
            .filter(|&c| c <= ZC_SESSION_COLUMN_CAP)
            .ok_or(ZcError::SampleCap)?;
        self.used_layers.insert(lp.layer);
        self.columns_used = columns;

        let a = expand_lwe_a_seq(&self.seed, lp.layer, d, k);
        let mut b_mask = vec![0u64; self.rows * k];
        for m in 0..self.rows {
            let mut acc = vec![0i64; k];
            for (dd, &sv) in self.s[m * d..(m + 1) * d].iter().enumerate() {
                let a_row = &a[dd * k..(dd + 1) * k];
                match sv {
                    1 => acc.iter_mut().zip(a_row).for_each(|(c, &v)| *c -= v as i64),
                    -1 => acc.iter_mut().zip(a_row).for_each(|(c, &v)| *c += v as i64),
                    _ => {}
                }
            }
            let mut h = TurboShake256::new(ds::NOISE);
            h.absorb(&self.key)
                .absorb(b"dark-pouw/zc/lwe-e/v1")
                .absorb_u64(lp.layer)
                .absorb_u64(m as u64);
            let mut st = h.reader();
            for (dst, &c) in b_mask[m * k..(m + 1) * k].iter_mut().zip(&acc) {
                let e = match st.next_mod(4) {
                    0 => 1i64,
                    1 => -1,
                    _ => 0,
                };
                *dst = BQ5.reduce_i64(c + e);
            }
        }
        Ok(ZcPad {
            layer_digest: lp.digest(),
            layer: lp.layer,
            rows: self.rows,
            k,
            b_mask,
        })
    }

    pub fn encrypt_with_pad(
        &self,
        lp: &ZcLayerParams,
        pad: ZcPad,
        x: &[i8],
    ) -> Result<(ZcQuery, ZcPending), ZcError> {
        if pad.layer_digest != lp.digest()
            || pad.layer != lp.layer
            || lp.params != self.params
            || lp.seed != self.seed
        {
            return Err(ZcError::Params);
        }
        let k = lp.k;
        if pad.rows != self.rows || pad.k != k || x.len() != self.rows * k {
            return Err(ZcError::Shape);
        }
        lp.check_window(x)?;
        let delta = lp.delta() as i64;
        let b: Vec<u64> = pad
            .b_mask
            .iter()
            .zip(x)
            .map(|(&mask, &xv)| BQ5.reduce_i64(mask as i64 + delta * xv as i64))
            .collect();
        let query = ZcQuery {
            layer: lp.layer,
            rows: self.rows,
            k,
            b,
        };
        let pending = ZcPending {
            layer_digest: lp.digest(),
            rows: self.rows,
            b_c: query.centered(),
        };
        Ok((query, pending))
    }

    /// Dual white-box verify-before-decrypt (`ePrint 2026/3039`): settles BOTH product AND mask
    /// from public values BEFORE incrementing `sk_decryptions` or reading `sk_hat`.
    pub fn verify_and_decrypt(
        &self,
        pending: &ZcPending,
        lp: &ZcLayerParams,
        w: &[i8],
        hint: &ZcHintNttCore,
        a_prime: &[u64],
        resp: &ZcResponse,
    ) -> Result<Vec<i64>, ZcReject> {
        if hint.digest != lp.hint_digest
            || hint.w_digest != lp.w_digest
            || pending.layer_digest != lp.digest()
            || pending.rows != self.rows
            || lp.params != self.params
            || lp.seed != self.seed
        {
            return Err(ZcReject::Params);
        }
        let digests = self.upload_digests().ok_or(ZcReject::Binding)?;
        let ctx = lp.query_context(self.rows);
        let prod = settle_q5_lift_detailed(
            &pending.b_c,
            w,
            &resp.y5,
            &resp.z,
            self.rows,
            lp.k,
            lp.n_cols,
            &ctx,
        )
        .map_err(|_| ZcReject::Product)?;
        if !prod.ok {
            return Err(ZcReject::Product);
        }
        if prod.w_digest != lp.w_digest
            || prod.a_digest != signed_operand_digest_seq(&pending.b_c, self.rows, lp.k, H5)
        {
            return Err(ZcReject::Binding);
        }
        let mask = settle_mask_seq(
            hint,
            self.rows,
            &digests,
            &|m, r, out| self.upload_poly(m, r, out),
            a_prime,
            &resp.b_star,
            &ctx,
        )
        .ok_or(ZcReject::Mask)?;

        // Both settlements passed! Only NOW touch the secret RLWE key.
        self.sk_decryptions.fetch_add(1, Ordering::SeqCst);
        let (n, n_cols, rows) = (self.params.ring_n, lp.n_cols, self.rows);
        let blocks = self.params.blocks(n_cols);
        let (delta, half_q) = (lp.delta() as i64, Q_RLWE / 2);
        let mut out = vec![0i64; rows * n_cols];
        for m in 0..rows {
            for j in 0..blocks {
                let idx = m * blocks + j;
                let a = &mask.a_prime[idx * n..(idx + 1) * n];
                let b = &mask.b_star[idx * n..(idx + 1) * n];
                let mut phase: Vec<u64> = a
                    .iter()
                    .zip(b)
                    .zip(&self.sk_hat)
                    .map(|((&av, &bv), &sk)| sub_q(bv, mont_mul(av, sk)))
                    .collect();
                self.ntt.inverse(&mut phase);
                let cols = (n_cols - j * n).min(n);
                for (u, &p) in phase[..cols].iter().enumerate() {
                    let (mag, neg) = if p > half_q {
                        (Q_RLWE - p, true)
                    } else {
                        (p, false)
                    };
                    let v = ((mag + DELTA_RLWE / 2) / DELTA_RLWE) % Q5;
                    let sh = if neg && v != 0 { Q5 - v } else { v };
                    let col = j * n + u;
                    let noisy = center_q5(BQ5.reduce_i128(resp.y5[m * n_cols + col] as i128 + sh as i128));
                    out[m * n_cols + col] = (noisy + delta / 2).div_euclid(delta);
                }
            }
        }
        Ok(out)
    }
}
