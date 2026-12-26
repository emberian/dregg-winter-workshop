// SPDX-License-Identifier: AGPL-3.0-or-later
//! Post-quantum threshold voucher schemes for [`crate::settle::ThresholdScheme`]:
//!
//! * **Regime A ([`LatticePoolThreshold`]):** `O(1)` 9,256-byte 1-post-decision-message Module-LWE
//!   threshold signatures over `R_q = Z_q[X]/(X^256 + 1)` (`q = 268,369,921`), with exact 128-bit
//!   integer cyclotomic-trace challenge capping (`D * ||(c * c*)^4||_2^2 <= TAU_SQ^8`), a dealing in
//!   which one party sums the dealers' parts ([`deal_lattice_committee`]), summed BDLOP partial-share verification and standalone blame
//!   extraction ([`ShareBlame`]), pre-sign [`PoolLockCertificate`] quorums, and [`FsBeltWal`]-backed
//!   pool-spend latching inside [`VoucherMember`] so no pool index `pi` ever signs two distinct
//!   [`Lock`] digests even across crashes or forked external RPCs.
//! * **Regime B ([`PuncturableWotsQuorum`]):** Setup-free durable-puncture WOTS+C (`w in {16, 256}`)
//!   quorum signatures under 56-byte per-seat [`EpochRoot`] commitments (`2,606 B` combined signature
//!   at `n = 4, need = 3, w = 256`), with [`FsBeltWal`]-persisted GGM tree puncturing before emission
//!   (`Rule P`), standalone [`DoubleSignEvidence`] verification, and [`PuncturableWotsSeat::close_epoch`]
//!   full-epoch secret erasure.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, OpenOptions};
use std::hint::black_box;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::LazyLock;

use chacha20poly1305::aead::{AeadInPlace, KeyInit};
use chacha20poly1305::{ChaCha20Poly1305, Key, Nonce};
use dregg_belt::{BeltLatchRecord, BeltLatchState, FsBeltWal, LedgerCheckpoint};
use dsig_realcrypto::mldsa65;
use panzk_zkvm::solana_squared::pq_wallet::{DeviceKeys, Proven};
use pqtr_core::merkle::{Path as MerklePath, Tree as MerkleTree};
use pqtr_core::{Hash, keccak, shake256, take};
use zeroize::{Zeroize, Zeroizing};

use crate::Refusal;
use crate::quorum::latch;
use crate::settle::{COMMITTEE_CTX, Checked, Lock, PartialVoucher, ThresholdScheme, VoucherMember};
use crate::turn::Envelope;

#[inline]
fn ct_eq_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut acc = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        acc |= black_box(x ^ y);
    }
    black_box(acc) == 0
}

// ============================================================================
// Part I: Regime A — Module-LWE 1-Post-Decision-Message Threshold Signatures
// ============================================================================

/// Seat index within a committee of up to `2^14` validators.
pub type Seat = u16;

/// Cyclotomic ring degree `d`: `R_q = Z_q[X]/(X^256 + 1)`.
pub const D: usize = 256;
/// Module-LWE row rank `k` (`b = A s + e mod q` has `k` ring elements).
pub const K: usize = 6;
/// Module-LWE secret rank `l` (`s` and `z` have `l` ring elements).
pub const L: usize = 6;
/// BDLOP binding rows `k_0` for per-seat partial-signature commitments.
pub const K0: usize = 4;
/// BDLOP short randomness rank `m_r` for per-seat partial-signature commitments.
///
/// A seat's commitment is `[B_0; B_1] r + (0, x)`: `K0 + L` ring equations in the `MR` unknowns of `r`. With
/// `MR <= K0 + L` the matrix has a left kernel, and each kernel vector `v` gives `<v_1, x>` from public data:
/// a linear equation on every seat's share, and by interpolation on the master key. So `r` has `L` more
/// coordinates than there are equations, and the commitment hides `x` under Module-LWE of rank `L`, the rank
/// the key itself rests on.
pub const MR: usize = K0 + 2 * L;
const _: () = assert!(MR >= K0 + 2 * L);

/// `q = 268,369,921 = 8190 * 2^15 + 1`: prime `< 2^28` supporting complete
/// degree-256 negacyclic NTT (`512 | q - 1`) and multiplicative Shamir FFT
/// domains up to `2^15 = 32,768` seats.
pub const Q: u32 = 268_369_921;
pub const Q_BITS: u32 = 28;

/// Sparse ternary challenge Hamming weight (`||c||_1 = ||c||_2^2 = 32`).
pub const KAPPA: usize = 32;
/// Squared spectral-norm cap `max_zeta |c(zeta)|^2 <= TAU_SQ = 256` (`||c||_spec <= 16`).
pub const TAU_SQ: u128 = 256;
/// Signed infinity-norm cap `2^23 - 1 = 8,388,607` (`< q / 31`), allowing 3-byte
/// signed coefficient packing across all committee sizes up to `n = 2,000`.
pub const B_INF: i32 = (1 << 23) - 1;
/// Variance `(2^32 - 1) / 6` (rounded up) of one dealer's triangular mask coordinate.
pub const VAR_P_DEAL: u64 = 715_827_883;
/// Epoch signature capacity `VAR_P_DEAL / TAU_SQ` before Hint-MLWE residual width drops.
pub const EPOCH_SIGNATURE_CAPACITY: u64 = VAR_P_DEAL / (TAU_SQ as u64);

pub type Poly = [u32; D];
pub const ZERO_POLY: Poly = [0u32; D];

#[inline(always)]
const fn csub(x: u32, m: u32) -> u32 {
    let (diff, borrow) = x.overflowing_sub(m);
    let keep = (borrow as u32).wrapping_neg();
    (x & keep) | (diff & !keep)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Zq32 {
    q: u32,
    two_q: u32,
    bits: u32,
    mu: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
struct Factor32 {
    w: u32,
    shoup: u32,
}

impl Zq32 {
    const fn new(q: u32) -> Self {
        assert!(q > 2 && q < (1 << 30) && q & 1 == 1);
        let bits = 32 - q.leading_zeros();
        Self {
            q,
            two_q: 2 * q,
            bits,
            mu: (1u64 << (2 * bits)) / q as u64,
        }
    }

    const fn factor(self, w: u32) -> Factor32 {
        assert!(w < self.q);
        Factor32 {
            w,
            shoup: (((w as u64) << 32) / self.q as u64) as u32,
        }
    }

    #[inline(always)]
    const fn mul_lazy(self, f: Factor32, y: u32) -> u32 {
        let hi = ((f.shoup as u64 * y as u64) >> 32) as u32;
        f.w.wrapping_mul(y).wrapping_sub(hi.wrapping_mul(self.q))
    }

    #[inline(always)]
    const fn mul_fixed(self, f: Factor32, y: u32) -> u32 {
        csub(self.mul_lazy(f, y), self.q)
    }

    #[inline(always)]
    const fn add(self, a: u32, b: u32) -> u32 {
        csub(a + b, self.q)
    }

    #[inline(always)]
    const fn sub(self, a: u32, b: u32) -> u32 {
        let (diff, borrow) = a.overflowing_sub(b);
        diff.wrapping_add(self.q & (borrow as u32).wrapping_neg())
    }

    #[inline(always)]
    const fn reduce_wide(self, x: u64) -> u32 {
        let s = self.bits;
        let q_hat = ((x >> (s - 2)) * self.mu) >> (s + 2);
        let r = (x - q_hat * self.q as u64) as u32;
        csub(csub(r, self.q), self.q)
    }

    #[inline(always)]
    const fn mul(self, a: u32, b: u32) -> u32 {
        self.reduce_wide(a as u64 * b as u64)
    }

    const fn pow_public(self, mut base: u32, mut exp: u64) -> u32 {
        let mut acc = 1 % self.q;
        while exp != 0 {
            if exp & 1 == 1 {
                acc = self.mul(acc, base);
            }
            base = self.mul(base, base);
            exp >>= 1;
        }
        acc
    }

    const fn inv_public(self, a: u32) -> u32 {
        self.pow_public(a, self.q as u64 - 2)
    }

    #[inline]
    fn mul_lanes(self, a: &mut Poly, b: &Poly) {
        for (x, &y) in a.iter_mut().zip(b.iter()) {
            *x = self.mul(*x, y);
        }
    }

    #[inline]
    fn mul_add_lanes(self, acc: &mut Poly, b: &Poly, c: &Poly) {
        for ((x, &y), &z) in acc.iter_mut().zip(b.iter()).zip(c.iter()) {
            *x = self.add(*x, self.mul(y, z));
        }
    }

    #[inline]
    fn mul_add_lazy(self, acc: &mut Poly, f: Factor32, v: &Poly) {
        for (x, &y) in acc.iter_mut().zip(v.iter()) {
            *x = csub(*x + self.mul_lazy(f, y), self.two_q);
        }
    }

    #[inline]
    fn finish_lazy(self, acc: &mut Poly) {
        for x in acc.iter_mut() {
            *x = csub(*x, self.q);
        }
    }
}

static ZQ: Zq32 = Zq32::new(Q);

fn root_of_unity(order: u64) -> u32 {
    assert!((Q as u64 - 1).is_multiple_of(order));
    (2u32..)
        .map(|g| ZQ.pow_public(g, (Q as u64 - 1) / order))
        .find(|&w| ZQ.pow_public(w, order / 2) == Q - 1)
        .expect("primitive root exists in Z_q")
}

#[derive(Clone, Debug)]
struct Ntt256 {
    zeta: [Factor32; D],
    zeta_inv: [Factor32; D],
    scale: Factor32,
}

impl Ntt256 {
    fn new() -> Self {
        let layers = D.trailing_zeros();
        let root = root_of_unity(2 * D as u64);
        let pows: [u32; D] = std::array::from_fn(|e| ZQ.pow_public(root, e as u64));
        let at = |k: usize| pows[k.reverse_bits() >> (usize::BITS - layers)];
        let zeta = std::array::from_fn(|k| ZQ.factor(at(k)));
        let zeta_inv = std::array::from_fn(|k| ZQ.factor(ZQ.inv_public(at(k))));
        let scale = ZQ.factor(ZQ.inv_public(D as u32));
        Self { zeta, zeta_inv, scale }
    }

    #[inline]
    fn forward(&self, a: &mut Poly) {
        let (mut k, mut len) = (1usize, D / 2);
        while len >= 1 {
            for block in a.chunks_exact_mut(2 * len) {
                let z = self.zeta[k];
                k += 1;
                let (lo, hi) = block.split_at_mut(len);
                for (x, y) in lo.iter_mut().zip(hi.iter_mut()) {
                    let u = csub(*x, ZQ.two_q);
                    let t = ZQ.mul_lazy(z, *y);
                    *x = u + t;
                    *y = u + ZQ.two_q - t;
                }
            }
            len >>= 1;
        }
        for x in a.iter_mut() {
            *x = csub(csub(*x, ZQ.two_q), ZQ.q);
        }
    }

    #[inline]
    fn inverse(&self, a: &mut Poly) {
        let mut len = 1usize;
        while len < D {
            for (k, block) in (D / (2 * len)..).zip(a.chunks_exact_mut(2 * len)) {
                let z = self.zeta_inv[k];
                let (lo, hi) = block.split_at_mut(len);
                for (x, y) in lo.iter_mut().zip(hi.iter_mut()) {
                    let (u, v) = (*x, *y);
                    *x = csub(u + v, ZQ.two_q);
                    *y = ZQ.mul_lazy(z, u + ZQ.two_q - v);
                }
            }
            len <<= 1;
        }
        for x in a.iter_mut() {
            *x = ZQ.mul_fixed(self.scale, *x);
        }
    }
}

static NTT: LazyLock<Ntt256> = LazyLock::new(Ntt256::new);

#[derive(Clone, Debug)]
struct Fft32 {
    n: usize,
    factors: Vec<Factor32>,
}

impl Fft32 {
    fn new(size: usize, omega: u32) -> Self {
        assert!(size.is_power_of_two() && size >= 2);
        let mut factors = vec![Factor32::default(); size];
        let mut len = 1usize;
        while len < size {
            for j in 0..len {
                let w = ZQ.pow_public(omega, (j * (size / (2 * len))) as u64);
                factors[len + j] = ZQ.factor(w);
            }
            len <<= 1;
        }
        Self { n: size, factors }
    }

    fn evaluate(&self, a: &mut [u32]) {
        assert_eq!(a.len(), self.n);
        let shift = usize::BITS - self.n.trailing_zeros();
        for i in 0..self.n {
            let j = i.reverse_bits() >> shift;
            if i < j {
                a.swap(i, j);
            }
        }
        let mut len = 1usize;
        while len < self.n {
            for block in a.chunks_exact_mut(2 * len) {
                let (lo, hi) = block.split_at_mut(len);
                for (j, (x, y)) in lo.iter_mut().zip(hi.iter_mut()).enumerate() {
                    let w = self.factors[len + j];
                    let u = csub(*x, ZQ.two_q);
                    let t = ZQ.mul_lazy(w, *y);
                    *x = u + t;
                    *y = u + ZQ.two_q - t;
                }
            }
            len <<= 1;
        }
        for x in a.iter_mut() {
            *x = csub(csub(*x, ZQ.two_q), ZQ.q);
        }
    }
}

#[inline]
pub fn center(v: u32) -> i32 {
    if v <= Q / 2 { v as i32 } else { v as i32 - Q as i32 }
}

#[inline]
pub fn from_signed(x: i64) -> u32 {
    x.rem_euclid(Q as i64) as u32
}

pub fn poly_add(a: &Poly, b: &Poly) -> Poly {
    std::array::from_fn(|i| ZQ.add(a[i], b[i]))
}

pub fn poly_sub(a: &Poly, b: &Poly) -> Poly {
    std::array::from_fn(|i| ZQ.sub(a[i], b[i]))
}

pub fn vec_add(a: &[Poly], b: &[Poly]) -> Vec<Poly> {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b.iter()).map(|(x, y)| poly_add(x, y)).collect()
}

pub fn vec_sub(a: &[Poly], b: &[Poly]) -> Vec<Poly> {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b.iter()).map(|(x, y)| poly_sub(x, y)).collect()
}

#[inline]
fn ntt_poly(p: &Poly) -> Poly {
    let mut out = *p;
    NTT.forward(&mut out);
    out
}

#[inline]
fn intt_poly(p: &Poly) -> Poly {
    let mut out = *p;
    NTT.inverse(&mut out);
    out
}

fn mat_vec_coeff(mat_hat: &[Vec<Poly>], v_coeff: &[Poly]) -> Vec<Poly> {
    let rows = mat_hat.len();
    let cols = v_coeff.len();
    let v_hat: Vec<Poly> = v_coeff.iter().map(ntt_poly).collect();
    (0..rows)
        .map(|r| {
            assert_eq!(mat_hat[r].len(), cols);
            let mut acc = ZERO_POLY;
            for c in 0..cols {
                ZQ.mul_add_lanes(&mut acc, &mat_hat[r][c], &v_hat[c]);
            }
            intt_poly(&acc)
        })
        .collect()
}

fn scalar_vec_coeff(c_coeff: &Poly, v_coeff: &[Poly]) -> Vec<Poly> {
    let c_hat = ntt_poly(c_coeff);
    v_coeff
        .iter()
        .map(|p| {
            let mut p_hat = ntt_poly(p);
            ZQ.mul_lanes(&mut p_hat, &c_hat);
            intt_poly(&p_hat)
        })
        .collect()
}

/// Public matrices `(A, B_0, B_1)` expanded in the NTT domain from `rho_a`.
#[derive(Clone, Debug)]
pub struct PublicMatrices {
    pub a_hat: Vec<Vec<Poly>>,
    pub b0_hat: Vec<Vec<Poly>>,
    pub b1_hat: Vec<Vec<Poly>>,
}

fn expand_uniform_poly(tag: &[u8], rho: &Hash, row: u8, col: u8) -> Poly {
    let mut buf = [0u8; D * 5];
    shake256(&[tag, rho, &[row, col]], &mut buf);
    let mut out = ZERO_POLY;
    let mut filled = 0usize;
    let mut idx = 0usize;
    let mut ctr = 0u32;
    while filled < D {
        if idx + 4 > buf.len() {
            ctr += 1;
            shake256(&[tag, rho, &[row, col], &ctr.to_le_bytes()], &mut buf);
            idx = 0;
        }
        let raw = u32::from_le_bytes([buf[idx], buf[idx + 1], buf[idx + 2], buf[idx + 3]]) & ((1u32 << Q_BITS) - 1);
        idx += 4;
        if raw < Q {
            out[filled] = raw;
            filled += 1;
        }
    }
    out
}

impl PublicMatrices {
    pub fn expand(rho_a: &Hash) -> Self {
        let a_hat = (0..K).map(|r| (0..L).map(|c| expand_uniform_poly(b"pqtr/sign/v1/mat-a", rho_a, r as u8, c as u8)).collect()).collect();
        let b0_hat = (0..K0).map(|r| (0..MR).map(|c| expand_uniform_poly(b"pqtr/sign/v1/mat-b0", rho_a, r as u8, c as u8)).collect()).collect();
        let b1_hat = (0..L).map(|r| (0..MR).map(|c| expand_uniform_poly(b"pqtr/sign/v1/mat-b1", rho_a, r as u8, c as u8)).collect()).collect();
        Self { a_hat, b0_hat, b1_hat }
    }
}

fn sample_cbd2_vec(tag: &[u8], parts: &[&[u8]], count: usize) -> Vec<Poly> {
    let mut bytes = Zeroizing::new(vec![0u8; count * (D / 2)]);
    let mut all: Vec<&[u8]> = Vec::with_capacity(parts.len() + 1);
    all.push(tag);
    all.extend_from_slice(parts);
    shake256(&all, &mut bytes);
    bytes
        .as_chunks::<{ D / 2 }>()
        .0
        .iter()
        .map(|chunk| {
            let mut p = ZERO_POLY;
            for (i, &b) in chunk.iter().enumerate() {
                let a0 = (b & 1) + ((b >> 1) & 1);
                let b0 = ((b >> 2) & 1) + ((b >> 3) & 1);
                p[2 * i] = from_signed(a0 as i64 - b0 as i64);
                let a1 = ((b >> 4) & 1) + ((b >> 5) & 1);
                let b1 = ((b >> 6) & 1) + ((b >> 7) & 1);
                p[2 * i + 1] = from_signed(a1 as i64 - b1 as i64);
            }
            p
        })
        .collect()
}

fn sample_wide_mask_vec(tag: &[u8], parts: &[&[u8]], count: usize) -> Vec<Poly> {
    let mut bytes = Zeroizing::new(vec![0u8; count * D * 4]);
    let mut all: Vec<&[u8]> = Vec::with_capacity(parts.len() + 1);
    all.push(tag);
    all.extend_from_slice(parts);
    shake256(&all, &mut bytes);
    bytes
        .as_chunks::<{ D * 4 }>()
        .0
        .iter()
        .map(|chunk| {
            std::array::from_fn(|i| {
                let base = i * 4;
                let u0 = u16::from_le_bytes([chunk[base], chunk[base + 1]]) as i64;
                let u1 = u16::from_le_bytes([chunk[base + 2], chunk[base + 3]]) as i64;
                from_signed(u0 - u1)
            })
        })
        .collect()
}

fn sample_uniform_vec(tag: &[u8], parts: &[&[u8]], count: usize) -> Vec<Poly> {
    let mut buf = Zeroizing::new(vec![0u8; count * D * 5]);
    let mut all: Vec<&[u8]> = Vec::with_capacity(parts.len() + 2);
    all.push(tag);
    all.extend_from_slice(parts);
    shake256(&all, &mut buf);
    let mut out = vec![ZERO_POLY; count];
    let mut idx = 0usize;
    let mut extra_ctr = 0u32;
    for poly in &mut out {
        let mut filled = 0usize;
        while filled < D {
            if idx + 4 > buf.len() {
                extra_ctr += 1;
                let ctr_bytes = extra_ctr.to_le_bytes();
                let mut retry = all.clone();
                retry.push(&ctr_bytes);
                shake256(&retry, &mut buf);
                idx = 0;
            }
            let raw = u32::from_le_bytes([buf[idx], buf[idx + 1], buf[idx + 2], buf[idx + 3]]) & ((1u32 << Q_BITS) - 1);
            idx += 4;
            if raw < Q {
                poly[filled] = raw;
                filled += 1;
            }
        }
    }
    out
}

/// Multiplicative `(need, n)` Shamir evaluation domain over `Z_q`: seat `j`
/// evaluates a degree-`(need - 1)` polynomial at `omega^j` and the secret sits at `0`.
#[derive(Clone, Debug)]
pub struct ShamirDomain {
    pub n: usize,
    pub need: usize,
    pub f: usize,
    pub size: usize,
    pub points: Vec<u32>,
    fft: Fft32,
}

impl ShamirDomain {
    pub fn new(n: usize, need: usize) -> Result<Self, Refusal> {
        if !(2..=1 << 14).contains(&n) || need == 0 || need > n {
            return Err(Refusal::Voucher("invalid committee size or threshold"));
        }
        let f = (n - 1) / 3;
        let size = n.next_power_of_two().max(2);
        let omega = root_of_unity(size as u64);
        let points = (0..n).map(|j| ZQ.pow_public(omega, j as u64)).collect();
        Ok(Self {
            n,
            need,
            f,
            size,
            points,
            fft: Fft32::new(size, omega),
        })
    }

    fn share_poly_vec(&self, secret: &[Poly], high_coeffs: &[Vec<Poly>]) -> Vec<Vec<Poly>> {
        let deg_max = self.need - 1;
        assert_eq!(high_coeffs.len(), deg_max);
        let dim = secret.len();
        let mut seats = vec![vec![ZERO_POLY; dim]; self.n];
        let mut buf = vec![0u32; self.size];
        for p_idx in 0..dim {
            for c_idx in 0..D {
                buf.fill(0);
                buf[0] = secret[p_idx][c_idx];
                for deg in 0..deg_max {
                    buf[deg + 1] = high_coeffs[deg][p_idx][c_idx];
                }
                self.fft.evaluate(&mut buf);
                for seat in 0..self.n {
                    seats[seat][p_idx][c_idx] = buf[seat];
                }
            }
        }
        seats
    }

    pub fn lagrange_at_zero(&self, seats: &[Seat]) -> Vec<u32> {
        let xs: Vec<u32> = seats.iter().map(|&s| self.points[s as usize]).collect();
        xs.iter()
            .enumerate()
            .map(|(i, &xi)| {
                let (mut num, mut den) = (1u32, 1u32);
                for (m, &xm) in xs.iter().enumerate() {
                    if m != i {
                        num = ZQ.mul(num, xm);
                        den = ZQ.mul(den, ZQ.sub(xm, xi));
                    }
                }
                ZQ.mul(num, ZQ.inv_public(den))
            })
            .collect()
    }
}

fn pack_q28(polys: &[Poly], out: &mut Vec<u8>) {
    let (mut acc, mut have) = (0u64, 0u32);
    for p in polys {
        for &v in p {
            debug_assert!(v < Q);
            acc |= (v as u64) << have;
            have += Q_BITS;
            while have >= 8 {
                out.push(acc as u8);
                acc >>= 8;
                have -= 8;
            }
        }
    }
    if have > 0 {
        out.push(acc as u8);
    }
}

fn unpack_q28(input: &mut &[u8], poly_count: usize) -> Option<Vec<Poly>> {
    let total_vals = poly_count * D;
    let byte_len = (total_vals * Q_BITS as usize).div_ceil(8);
    let (packed, rest) = input.split_at_checked(byte_len)?;
    let (mut acc, mut have) = (0u64, 0u32);
    let mut it = packed.iter();
    let mut out = vec![ZERO_POLY; poly_count];
    for poly in &mut out {
        for slot in poly.iter_mut() {
            while have < Q_BITS {
                acc |= (*it.next()? as u64) << have;
                have += 8;
            }
            let v = (acc & ((1u64 << Q_BITS) - 1)) as u32;
            if v >= Q {
                return None;
            }
            *slot = v;
            acc >>= Q_BITS;
            have -= Q_BITS;
        }
    }
    if acc != 0 {
        return None;
    }
    *input = rest;
    Some(out)
}

fn pack_short24(polys: &[Poly], out: &mut Vec<u8>) -> Result<(), Refusal> {
    const BIAS: i32 = 1 << 23;
    for p in polys {
        for &v in p {
            let c = center(v);
            if !(-B_INF..=B_INF).contains(&c) {
                return Err(Refusal::Voucher("lattice response exceeds infinity norm cap"));
            }
            let enc = (c + BIAS) as u32;
            out.push(enc as u8);
            out.push((enc >> 8) as u8);
            out.push((enc >> 16) as u8);
        }
    }
    Ok(())
}

fn unpack_short24(input: &mut &[u8], poly_count: usize) -> Option<Vec<Poly>> {
    const BIAS: i32 = 1 << 23;
    let byte_len = poly_count * D * 3;
    let (packed, rest) = input.split_at_checked(byte_len)?;
    let mut out = vec![ZERO_POLY; poly_count];
    for (p_idx, poly) in out.iter_mut().enumerate() {
        for (c_idx, slot) in poly.iter_mut().enumerate() {
            let off = (p_idx * D + c_idx) * 3;
            let raw = (packed[off] as u32) | ((packed[off + 1] as u32) << 8) | ((packed[off + 2] as u32) << 16);
            let signed = raw as i32 - BIAS;
            if !(-B_INF..=B_INF).contains(&signed) {
                return None;
            }
            *slot = from_signed(signed as i64);
        }
    }
    *input = rest;
    Some(out)
}

pub fn norm2_sq(polys: &[Poly]) -> u128 {
    polys
        .iter()
        .flat_map(|p| p.iter())
        .map(|&v| {
            let c = center(v).unsigned_abs() as u128;
            c * c
        })
        .sum()
}

pub fn max_abs(polys: &[Poly]) -> i32 {
    polys.iter().flat_map(|p| p.iter()).map(|&v| center(v).abs()).max().unwrap_or(0)
}

/// Squared Euclidean norm cap for `(z, z')` across `qualified_dealers` dealers.
pub const fn signature_norm_bound_sq(qualified_dealers: usize) -> u64 {
    4 * ((K + L) * D) as u64 * (qualified_dealers as u64) * (VAR_P_DEAL + KAPPA as u64)
}

/// Squared Euclidean norm cap for per-seat BDLOP opening `r_{z,i}` across `qualified_dealers` dealers.
pub const fn bdlop_norm_bound_sq(qualified_dealers: usize) -> u64 {
    4 * (MR * D) as u64 * (qualified_dealers as u64) * (VAR_P_DEAL + KAPPA as u64)
}

fn negacyclic_mul_i64(a: &[i64; D], b: &[i64; D]) -> [i64; D] {
    let mut out = [0i64; D];
    for i in 0..D {
        let ai = a[i];
        if ai == 0 {
            continue;
        }
        for j in 0..D {
            let bj = b[j];
            if bj == 0 {
                continue;
            }
            let idx = i + j;
            if idx < D {
                out[idx] += ai * bj;
            } else {
                out[idx - D] -= ai * bj;
            }
        }
    }
    out
}

fn hermitian_star_i64(a: &[i64; D]) -> [i64; D] {
    let mut out = [0i64; D];
    out[0] = a[0];
    for j in 1..D {
        out[j] = -a[D - j];
    }
    out
}

/// Expand a 32-byte challenge seed `c_tilde` into a sparse ternary vector in `{-1, 0, +1}^256`
/// with exact Hamming weight `KAPPA = 32`.
pub fn expand_challenge_signed(c_tilde: &Hash) -> [i64; D] {
    let mut stream = [0u8; 256];
    shake256(&[b"pqtr/sign/v1/chal-ball", c_tilde], &mut stream);
    let mut c = [0i64; D];
    let mut sign_bits = u64::from_le_bytes(stream[..8].try_into().expect("eight bytes"));
    let mut idx = 8usize;
    let mut extra = 0u32;
    for i in (D - KAPPA)..D {
        let j = loop {
            if idx >= stream.len() {
                extra += 1;
                shake256(&[b"pqtr/sign/v1/chal-ball", c_tilde, &extra.to_le_bytes()], &mut stream);
                idx = 0;
            }
            let cand = stream[idx] as usize;
            idx += 1;
            if cand <= i {
                break cand;
            }
        };
        c[i] = c[j];
        c[j] = if sign_bits & 1 == 0 { 1 } else { -1 };
        sign_bits >>= 1;
    }
    c
}

pub fn signed_to_poly(c: &[i64; D]) -> Poly {
    std::array::from_fn(|i| from_signed(c[i]))
}

/// Exact 128-bit integer cyclotomic-trace check ensuring `max_{zeta^256 = -1} |c(zeta)|^2 <= TAU_SQ`
/// with zero floating-point operations: `D * ||(c * c*)^4||_2^2 <= TAU_SQ^8`.
pub fn challenge_passes_spectral_cap(c: &[i64; D]) -> bool {
    let weight: usize = c.iter().filter(|&&x| x != 0).count();
    if weight != KAPPA || c.iter().any(|&x| x.abs() > 1) {
        return false;
    }
    let g1 = negacyclic_mul_i64(c, &hermitian_star_i64(c));
    let g2 = negacyclic_mul_i64(&g1, &g1);
    let g4 = negacyclic_mul_i64(&g2, &g2);
    let mut l2_sq: u128 = 0;
    for &x in &g4 {
        let ax = x.unsigned_abs() as u128;
        l2_sq = l2_sq.saturating_add(ax.saturating_mul(ax));
    }
    let lhs = (D as u128).saturating_mul(l2_sq);
    lhs <= TAU_SQ.pow(8)
}

fn challenge_seed(vk_digest: &Hash, pool: u32, w_packed: &[u8], msg: &[u8], ctr: u32) -> Hash {
    let msg_len = (msg.len() as u64).to_le_bytes();
    let mut out = [0u8; 32];
    shake256(
        &[
            b"pqtr/sign/v1/chal-seed",
            vk_digest,
            &pool.to_le_bytes(),
            w_packed,
            &msg_len,
            msg,
            &ctr.to_le_bytes(),
        ],
        &mut out,
    );
    out
}

/// Deterministically derive `(ctr, c_tilde, c_poly)` for `(vk_digest, pool, w, msg)` choosing
/// the first counter `ctr >= 0` whose challenge passes [`challenge_passes_spectral_cap`].
pub fn derive_challenge(vk_digest: &Hash, pool: u32, w: &[Poly], msg: &[u8]) -> (u32, Hash, Poly) {
    let mut w_packed = Vec::with_capacity((K * D * Q_BITS as usize).div_ceil(8));
    pack_q28(w, &mut w_packed);
    for ctr in 0u32..=u32::MAX {
        let c_tilde = challenge_seed(vk_digest, pool, &w_packed, msg, ctr);
        let c_signed = expand_challenge_signed(&c_tilde);
        if challenge_passes_spectral_cap(&c_signed) {
            return (ctr, c_tilde, signed_to_poly(&c_signed));
        }
    }
    unreachable!("spectral cap passes with >85% probability per counter")
}

/// Master threshold verification key `vk = (rho_a, norm_bound_sq, b)`: `5,416` bytes (`O(1)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LatticeVerifyKey {
    pub rho_a: Hash,
    pub norm_bound_sq: u64,
    pub b: Vec<Poly>,
}

impl LatticeVerifyKey {
    pub const WIRE_LEN: usize = 32 + 8 + (K * D * Q_BITS as usize).div_ceil(8);

    pub fn encode(&self) -> Vec<u8> {
        assert_eq!(self.b.len(), K);
        let mut out = Vec::with_capacity(Self::WIRE_LEN);
        out.extend_from_slice(&self.rho_a);
        out.extend_from_slice(&self.norm_bound_sq.to_le_bytes());
        pack_q28(&self.b, &mut out);
        debug_assert_eq!(out.len(), Self::WIRE_LEN);
        out
    }

    pub fn decode(mut bytes: &[u8]) -> Result<Self, Refusal> {
        let rho_a: Hash = take(&mut bytes).ok_or(Refusal::Voucher("malformed lattice vk"))?;
        let norm_bound_sq = u64::from_le_bytes(take(&mut bytes).ok_or(Refusal::Voucher("malformed lattice vk"))?);
        let b = unpack_q28(&mut bytes, K).ok_or(Refusal::Voucher("malformed lattice vk"))?;
        if !bytes.is_empty() || norm_bound_sq == 0 {
            return Err(Refusal::Voucher("malformed lattice vk"));
        }
        Ok(Self { rho_a, norm_bound_sq, b })
    }

    pub fn digest(&self) -> Hash {
        keccak(&[b"pqtr/sign/v1/vk-digest", &self.encode()])
    }
}

/// Summed BDLOP commitment `(t_0 = B_0 r, t_1 = B_1 r + x) mod q` anchoring seat `i`'s share.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BdlopCommitment {
    pub t0: Vec<Poly>,
    pub t1: Vec<Poly>,
}

/// Public committee directory produced by the erasure-free `Lemma X` dealing ceremony.
#[derive(Clone, Debug)]
pub struct LatticeCommitteePublic {
    pub n: usize,
    pub need: usize,
    pub f: usize,
    pub qualified_dealers: Vec<Seat>,
    pub vk: LatticeVerifyKey,
    pub vk_digest: Hash,
    pub matrices: PublicMatrices,
    pub domain: ShamirDomain,
    pub seat_commits: Vec<BdlopCommitment>,
    pub bdlop_bound_sq: u64,
}

/// Public header of one pre-dealt signing pool `pool`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PoolPublic {
    pub pool: u32,
    pub w: Vec<Poly>,
    pub seat_commits: Vec<BdlopCommitment>,
}

/// Long-term secret share `(s_i, r_{s,i})` held by `seat`.
#[derive(Clone)]
pub struct SeatKeyShare {
    pub seat: Seat,
    pub s_share: Vec<Poly>,
    pub r_s: Vec<Poly>,
}

impl Drop for SeatKeyShare {
    fn drop(&mut self) {
        for p in &mut self.s_share {
            p.zeroize();
        }
        for p in &mut self.r_s {
            p.zeroize();
        }
    }
}

/// Single-use secret share `(p_{pool,i}, r_{p,pool,i})` held by `seat`.
#[derive(Clone)]
pub struct PoolSeatShare {
    pub pool: u32,
    pub seat: Seat,
    pub p_share: Vec<Poly>,
    pub r_p: Vec<Poly>,
}

impl Drop for PoolSeatShare {
    fn drop(&mut self) {
        for p in &mut self.p_share {
            p.zeroize();
        }
        for p in &mut self.r_p {
            p.zeroize();
        }
    }
}

/// One seat's partial signature `(z_i = p_i + c s_i, r_{z,i} = r_{p,i} + c r_{s,i})`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LatticeShare {
    pub seat: Seat,
    pub pool: u32,
    pub ctr: u32,
    pub c_tilde: Hash,
    pub z_share: Vec<Poly>,
    pub r_z: Vec<Poly>,
}

impl LatticeShare {
    pub const WIRE_LEN: usize = 2 + 4 + 4 + 32 + (L * D * Q_BITS as usize).div_ceil(8) + MR * D * 3;

    pub fn encode(&self) -> Result<Vec<u8>, Refusal> {
        if self.z_share.len() != L || self.r_z.len() != MR {
            return Err(Refusal::Voucher("malformed lattice partial share"));
        }
        let mut out = Vec::with_capacity(Self::WIRE_LEN);
        out.extend_from_slice(&self.seat.to_le_bytes());
        out.extend_from_slice(&self.pool.to_le_bytes());
        out.extend_from_slice(&self.ctr.to_le_bytes());
        out.extend_from_slice(&self.c_tilde);
        pack_q28(&self.z_share, &mut out);
        pack_short24(&self.r_z, &mut out)?;
        debug_assert_eq!(out.len(), Self::WIRE_LEN);
        Ok(out)
    }

    pub fn decode(mut bytes: &[u8]) -> Result<Self, Refusal> {
        let seat = u16::from_le_bytes(take(&mut bytes).ok_or(Refusal::Voucher("malformed lattice partial share"))?);
        let pool = u32::from_le_bytes(take(&mut bytes).ok_or(Refusal::Voucher("malformed lattice partial share"))?);
        let ctr = u32::from_le_bytes(take(&mut bytes).ok_or(Refusal::Voucher("malformed lattice partial share"))?);
        let c_tilde: Hash = take(&mut bytes).ok_or(Refusal::Voucher("malformed lattice partial share"))?;
        let z_share = unpack_q28(&mut bytes, L).ok_or(Refusal::Voucher("malformed lattice partial share"))?;
        let r_z = unpack_short24(&mut bytes, MR).ok_or(Refusal::Voucher("malformed lattice partial share"))?;
        if !bytes.is_empty() {
            return Err(Refusal::Voucher("malformed lattice partial share"));
        }
        Ok(Self { seat, pool, ctr, c_tilde, z_share, r_z })
    }
}

/// Exact reason a seat's [`LatticeShare`] failed BDLOP anchor or challenge verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BlameReason {
    WrongSeat,
    WrongChallenge,
    RandomnessNormExceeded,
    AnchorBindingMismatch,
    AnchorShareMismatch,
}

/// Standalone attributable blame proof convicting a Byzantine seat that emitted an invalid share.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShareBlame {
    pub guilty: Seat,
    pub pool: u32,
    pub reason: BlameReason,
    pub partial: LatticeShare,
}

impl ShareBlame {
    /// Third-party check that `partial` violates `guilty`'s public BDLOP anchor on `(committee, pool_pub, msg)`.
    /// Honest partial signatures never pass this check.
    pub fn verify(&self, committee: &LatticeCommitteePublic, pool_pub: &PoolPublic, msg: &[u8]) -> bool {
        if (self.guilty as usize) >= committee.n || self.pool != pool_pub.pool {
            return false;
        }
        if self.partial.seat != self.guilty {
            return self.reason == BlameReason::WrongSeat;
        }
        if self.partial.pool != self.pool {
            return self.reason == BlameReason::WrongChallenge;
        }
        match verify_lattice_partial(committee, pool_pub, msg, &self.partial) {
            Ok(()) => false,
            Err(reason) => reason == self.reason,
        }
    }
}

/// Compact `O(1)` 9,256-byte post-quantum Module-LWE threshold signature `(pool, ctr, c_tilde, z, z')`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LatticeSignature {
    pub pool: u32,
    pub ctr: u32,
    pub c_tilde: Hash,
    pub z: Vec<Poly>,
    pub z_prime: Vec<Poly>,
}

impl LatticeSignature {
    pub const WIRE_LEN: usize = 4 + 4 + 32 + (K + L) * D * 3;

    pub fn encode(&self) -> Result<Vec<u8>, Refusal> {
        if self.z.len() != L || self.z_prime.len() != K {
            return Err(Refusal::Voucher("malformed lattice signature"));
        }
        let mut out = Vec::with_capacity(Self::WIRE_LEN);
        out.extend_from_slice(&self.pool.to_le_bytes());
        out.extend_from_slice(&self.ctr.to_le_bytes());
        out.extend_from_slice(&self.c_tilde);
        pack_short24(&self.z, &mut out)?;
        pack_short24(&self.z_prime, &mut out)?;
        debug_assert_eq!(out.len(), Self::WIRE_LEN);
        Ok(out)
    }

    pub fn decode(mut bytes: &[u8]) -> Result<Self, Refusal> {
        let pool = u32::from_le_bytes(take(&mut bytes).ok_or(Refusal::Voucher("malformed lattice signature"))?);
        let ctr = u32::from_le_bytes(take(&mut bytes).ok_or(Refusal::Voucher("malformed lattice signature"))?);
        let c_tilde: Hash = take(&mut bytes).ok_or(Refusal::Voucher("malformed lattice signature"))?;
        let z = unpack_short24(&mut bytes, L).ok_or(Refusal::Voucher("malformed lattice signature"))?;
        let z_prime = unpack_short24(&mut bytes, K).ok_or(Refusal::Voucher("malformed lattice signature"))?;
        if !bytes.is_empty() {
            return Err(Refusal::Voucher("malformed lattice signature"));
        }
        Ok(Self { pool, ctr, c_tilde, z, z_prime })
    }
}

/// Deal a degree-`(need - 1)` Shamir-shared Module-LWE master key across `n` seats as the sum of one part for
/// each of `qualified_dealers`.
///
/// Every part is derived here from `ceremony_seed`, so this is a dealer: whoever runs it, or learns the seed,
/// holds the key. It is the arithmetic a ceremony among the dealers has to arrive at, with no party of that
/// ceremony in it.
pub fn deal_lattice_committee(
    n: usize,
    need: usize,
    qualified_dealers: &[Seat],
    rho_a: Hash,
    ceremony_seed: &Hash,
) -> Result<(LatticeCommitteePublic, Vec<SeatKeyShare>), Refusal> {
    let domain = ShamirDomain::new(n, need)?;
    let min_dealers = (2 * domain.f + 1).max(need);
    if qualified_dealers.len() < min_dealers
        || qualified_dealers.windows(2).any(|w| w[0] >= w[1])
        || qualified_dealers.iter().any(|&s| s as usize >= n)
    {
        return Err(Refusal::Voucher("insufficient or unsorted qualified dealers"));
    }
    let deg_max = need - 1;
    let matrices = PublicMatrices::expand(&rho_a);
    let mut s_sum = vec![ZERO_POLY; L];
    let mut e_sum = vec![ZERO_POLY; K];
    let mut high_s = vec![vec![ZERO_POLY; L]; deg_max];
    let mut r_s_seats = vec![vec![ZERO_POLY; MR]; n];

    for &dealer in qualified_dealers {
        let d_bytes = dealer.to_le_bytes();
        let se = sample_cbd2_vec(b"pqtr/sign/v1/dealer-key", &[ceremony_seed, &d_bytes, &[0u8]], L + K);
        s_sum = vec_add(&s_sum, &se[..L]);
        e_sum = vec_add(&e_sum, &se[L..]);

        if deg_max > 0 {
            let coeffs = sample_uniform_vec(b"pqtr/sign/v1/dealer-key", &[ceremony_seed, &d_bytes, &[1u8]], deg_max * L);
            for deg in 0..deg_max {
                high_s[deg] = vec_add(&high_s[deg], &coeffs[deg * L..(deg + 1) * L]);
            }
        }

        let r_all = sample_cbd2_vec(b"pqtr/sign/v1/dealer-key", &[ceremony_seed, &d_bytes, &[2u8]], n * MR);
        for seat in 0..n {
            r_s_seats[seat] = vec_add(&r_s_seats[seat], &r_all[seat * MR..(seat + 1) * MR]);
        }
    }

    let s_shares = domain.share_poly_vec(&s_sum, &high_s);
    let a_s = mat_vec_coeff(&matrices.a_hat, &s_sum);
    let b = vec_add(&a_s, &e_sum);
    for p in &mut s_sum {
        p.zeroize();
    }
    for p in &mut e_sum {
        p.zeroize();
    }
    for row in &mut high_s {
        for p in row {
            p.zeroize();
        }
    }

    let mut seat_commits = Vec::with_capacity(n);
    let mut seat_keys = Vec::with_capacity(n);
    for (seat, (s_share, r_s)) in s_shares.into_iter().zip(r_s_seats).enumerate() {
        let t0 = mat_vec_coeff(&matrices.b0_hat, &r_s);
        let b1_r = mat_vec_coeff(&matrices.b1_hat, &r_s);
        let t1 = vec_add(&b1_r, &s_share);
        seat_commits.push(BdlopCommitment { t0, t1 });
        seat_keys.push(SeatKeyShare {
            seat: seat as Seat,
            s_share,
            r_s,
        });
    }

    let m_d = qualified_dealers.len();
    let vk = LatticeVerifyKey {
        rho_a,
        norm_bound_sq: signature_norm_bound_sq(m_d),
        b,
    };
    let vk_digest = vk.digest();
    Ok((
        LatticeCommitteePublic {
            n,
            need,
            f: domain.f,
            qualified_dealers: qualified_dealers.to_vec(),
            vk,
            vk_digest,
            matrices,
            domain,
            seat_commits,
            bdlop_bound_sq: bdlop_norm_bound_sq(m_d),
        },
        seat_keys,
    ))
}

/// Pre-deal one signing pool `pool` across `committee`, publishing `w = A p + p' mod q`
/// and summed per-seat BDLOP commitments `C_{p,pool,i}`. As with the key, every dealer's part comes from
/// `pool_seed`: whoever holds it and sees one signature of the pool has the key.
pub fn deal_lattice_pool(committee: &LatticeCommitteePublic, pool: u32, pool_seed: &Hash) -> (PoolPublic, Vec<PoolSeatShare>) {
    let n = committee.n;
    let deg_max = committee.need - 1;
    let pool_bytes = pool.to_le_bytes();
    let mut p_sum = vec![ZERO_POLY; L];
    let mut p_prime_sum = vec![ZERO_POLY; K];
    let mut high_p = vec![vec![ZERO_POLY; L]; deg_max];
    let mut r_p_seats = vec![vec![ZERO_POLY; MR]; n];

    for &dealer in &committee.qualified_dealers {
        let d_bytes = dealer.to_le_bytes();
        let pp = sample_wide_mask_vec(b"pqtr/sign/v1/dealer-pool", &[pool_seed, &pool_bytes, &d_bytes, &[0u8]], L + K);
        p_sum = vec_add(&p_sum, &pp[..L]);
        p_prime_sum = vec_add(&p_prime_sum, &pp[L..]);

        if deg_max > 0 {
            let coeffs = sample_uniform_vec(
                b"pqtr/sign/v1/dealer-pool",
                &[pool_seed, &pool_bytes, &d_bytes, &[1u8]],
                deg_max * L,
            );
            for deg in 0..deg_max {
                high_p[deg] = vec_add(&high_p[deg], &coeffs[deg * L..(deg + 1) * L]);
            }
        }

        let r_all = sample_wide_mask_vec(b"pqtr/sign/v1/dealer-pool", &[pool_seed, &pool_bytes, &d_bytes, &[2u8]], n * MR);
        for seat in 0..n {
            r_p_seats[seat] = vec_add(&r_p_seats[seat], &r_all[seat * MR..(seat + 1) * MR]);
        }
    }

    let p_shares = committee.domain.share_poly_vec(&p_sum, &high_p);
    let a_p = mat_vec_coeff(&committee.matrices.a_hat, &p_sum);
    let w = vec_add(&a_p, &p_prime_sum);

    for p in &mut p_sum {
        p.zeroize();
    }
    for p in &mut p_prime_sum {
        p.zeroize();
    }
    for row in &mut high_p {
        for p in row {
            p.zeroize();
        }
    }

    let mut seat_commits = Vec::with_capacity(n);
    let mut seat_shares = Vec::with_capacity(n);
    for (seat, (p_share, r_p)) in p_shares.into_iter().zip(r_p_seats).enumerate() {
        let t0 = mat_vec_coeff(&committee.matrices.b0_hat, &r_p);
        let b1_r = mat_vec_coeff(&committee.matrices.b1_hat, &r_p);
        let t1 = vec_add(&b1_r, &p_share);
        seat_commits.push(BdlopCommitment { t0, t1 });
        seat_shares.push(PoolSeatShare {
            pool,
            seat: seat as Seat,
            p_share,
            r_p,
        });
    }

    (PoolPublic { pool, w, seat_commits }, seat_shares)
}

/// Verify a single seat's [`LatticeShare`] against the public BDLOP commitments of `committee` and `pool_pub`.
pub fn verify_lattice_partial(
    committee: &LatticeCommitteePublic,
    pool_pub: &PoolPublic,
    msg: &[u8],
    partial: &LatticeShare,
) -> Result<(), BlameReason> {
    let idx = partial.seat as usize;
    if idx >= committee.n {
        return Err(BlameReason::WrongSeat);
    }
    if partial.pool != pool_pub.pool || partial.z_share.len() != L || partial.r_z.len() != MR {
        return Err(BlameReason::WrongChallenge);
    }
    let (want_ctr, want_tilde, c_poly) = derive_challenge(&committee.vk_digest, pool_pub.pool, &pool_pub.w, msg);
    if partial.ctr != want_ctr || !ct_eq_bytes(&partial.c_tilde, &want_tilde) {
        return Err(BlameReason::WrongChallenge);
    }
    if max_abs(&partial.r_z) > B_INF || norm2_sq(&partial.r_z) > committee.bdlop_bound_sq as u128 {
        return Err(BlameReason::RandomnessNormExceeded);
    }

    let c_s = &committee.seat_commits[idx];
    let c_p = &pool_pub.seat_commits[idx];

    let lhs_t0 = mat_vec_coeff(&committee.matrices.b0_hat, &partial.r_z);
    let rhs_t0 = vec_add(&c_p.t0, &scalar_vec_coeff(&c_poly, &c_s.t0));
    if lhs_t0 != rhs_t0 {
        return Err(BlameReason::AnchorBindingMismatch);
    }

    let lhs_t1 = vec_add(&mat_vec_coeff(&committee.matrices.b1_hat, &partial.r_z), &partial.z_share);
    let rhs_t1 = vec_add(&c_p.t1, &scalar_vec_coeff(&c_poly, &c_s.t1));
    if lhs_t1 != rhs_t1 {
        return Err(BlameReason::AnchorShareMismatch);
    }
    Ok(())
}

/// Combine partial signatures for `pool_pub` into a 9,256-byte [`LatticeSignature`], returning
/// standalone [`ShareBlame`] evidence for every invalid partial signature submitted.
pub fn combine_lattice_partials(
    committee: &LatticeCommitteePublic,
    pool_pub: &PoolPublic,
    msg: &[u8],
    partials: &[LatticeShare],
) -> (Result<LatticeSignature, Refusal>, Vec<ShareBlame>) {
    let need = committee.need;
    let mut valid: BTreeMap<Seat, &LatticeShare> = BTreeMap::new();
    let mut blames = Vec::new();

    for p in partials {
        if p.pool != pool_pub.pool || (p.seat as usize) >= committee.n {
            continue;
        }
        if valid.contains_key(&p.seat) {
            continue;
        }
        match verify_lattice_partial(committee, pool_pub, msg, p) {
            Ok(()) => {
                valid.insert(p.seat, p);
            }
            Err(reason) => {
                blames.push(ShareBlame {
                    guilty: p.seat,
                    pool: pool_pub.pool,
                    reason,
                    partial: p.clone(),
                });
            }
        }
    }

    if valid.len() < need {
        return (Err(Refusal::Voucher("too few valid lattice shares")), blames);
    }

    let chosen_seats: Vec<Seat> = valid.keys().copied().take(need).collect();
    let first = valid[&chosen_seats[0]];
    let ctr = first.ctr;
    let c_tilde = first.c_tilde;
    let c_poly = signed_to_poly(&expand_challenge_signed(&c_tilde));

    let lambdas = committee.domain.lagrange_at_zero(&chosen_seats);
    let mut z = vec![ZERO_POLY; L];
    for (&seat, &lam) in chosen_seats.iter().zip(lambdas.iter()) {
        let lam_f = ZQ.factor(lam);
        let z_i = &valid[&seat].z_share;
        for l_idx in 0..L {
            ZQ.mul_add_lazy(&mut z[l_idx], lam_f, &z_i[l_idx]);
        }
    }
    for poly in &mut z {
        ZQ.finish_lazy(poly);
    }

    let c_b = scalar_vec_coeff(&c_poly, &committee.vk.b);
    let w_plus_cb = vec_add(&pool_pub.w, &c_b);
    let a_z = mat_vec_coeff(&committee.matrices.a_hat, &z);
    let z_prime = vec_sub(&w_plus_cb, &a_z);

    if max_abs(&z) > B_INF
        || max_abs(&z_prime) > B_INF
        || norm2_sq(&z).saturating_add(norm2_sq(&z_prime)) > committee.vk.norm_bound_sq as u128
    {
        return (Err(Refusal::Voucher("combined lattice signature norm bound exceeded")), blames);
    }

    (
        Ok(LatticeSignature {
            pool: pool_pub.pool,
            ctr,
            c_tilde,
            z,
            z_prime,
        }),
        blames,
    )
}

fn verify_lattice_with_a_hat(
    vk: &LatticeVerifyKey,
    vk_digest: &Hash,
    a_hat: &[Vec<Poly>],
    msg: &[u8],
    sig: &LatticeSignature,
) -> bool {
    if vk.b.len() != K || sig.z.len() != L || sig.z_prime.len() != K {
        return false;
    }
    if max_abs(&sig.z) > B_INF || max_abs(&sig.z_prime) > B_INF {
        return false;
    }
    if norm2_sq(&sig.z).saturating_add(norm2_sq(&sig.z_prime)) > vk.norm_bound_sq as u128 {
        return false;
    }
    let c_signed = expand_challenge_signed(&sig.c_tilde);
    if !challenge_passes_spectral_cap(&c_signed) {
        return false;
    }
    let c_poly = signed_to_poly(&c_signed);
    let a_z = mat_vec_coeff(a_hat, &sig.z);
    let az_plus_zp = vec_add(&a_z, &sig.z_prime);
    let c_b = scalar_vec_coeff(&c_poly, &vk.b);
    let w_rec = vec_sub(&az_plus_zp, &c_b);

    let mut w_packed = Vec::with_capacity((K * D * Q_BITS as usize).div_ceil(8));
    pack_q28(&w_rec, &mut w_packed);
    let want_tilde = challenge_seed(vk_digest, sig.pool, &w_packed, msg, sig.ctr);
    ct_eq_bytes(&sig.c_tilde, &want_tilde)
}

/// Standalone `O(1)` external verification of a 9,256-byte [`LatticeSignature`] from only `vk`, `msg`, and `sig`.
pub fn verify_lattice_signature(vk: &LatticeVerifyKey, msg: &[u8], sig: &LatticeSignature) -> bool {
    let a_hat: Vec<Vec<Poly>> = (0..K)
        .map(|r| (0..L).map(|c| expand_uniform_poly(b"pqtr/sign/v1/mat-a", &vk.rho_a, r as u8, c as u8)).collect())
        .collect();
    verify_lattice_with_a_hat(vk, &vk.digest(), &a_hat, msg, sig)
}

/// Exact algebraic master-key recovery `(s, e)` from two signatures emitted on the SAME pool `pi`
/// when pre-sign pool-spend latching is omitted on a forked RPC: `z_1 - z_2 = (c_1 - c_2) s mod q`.
#[cfg(test)]
fn recover_secret_from_pool_fork(
    vk: &LatticeVerifyKey,
    sig1: &LatticeSignature,
    sig2: &LatticeSignature,
) -> Option<(Vec<Poly>, Vec<Poly>)> {
    if sig1.pool != sig2.pool || sig1.c_tilde == sig2.c_tilde {
        return None;
    }
    let c1_hat = ntt_poly(&signed_to_poly(&expand_challenge_signed(&sig1.c_tilde)));
    let c2_hat = ntt_poly(&signed_to_poly(&expand_challenge_signed(&sig2.c_tilde)));
    let mut inv_diff = ZERO_POLY;
    for i in 0..D {
        let diff = ZQ.sub(c1_hat[i], c2_hat[i]);
        if diff == 0 {
            return None;
        }
        inv_diff[i] = ZQ.inv_public(diff);
    }
    let mut s_rec = Vec::with_capacity(L);
    for l_idx in 0..L {
        let z_diff = poly_sub(&sig1.z[l_idx], &sig2.z[l_idx]);
        let mut s_hat = ntt_poly(&z_diff);
        ZQ.mul_lanes(&mut s_hat, &inv_diff);
        s_rec.push(intt_poly(&s_hat));
    }
    let a_hat: Vec<Vec<Poly>> = (0..K)
        .map(|r| (0..L).map(|c| expand_uniform_poly(b"pqtr/sign/v1/mat-a", &vk.rho_a, r as u8, c as u8)).collect())
        .collect();
    let a_s = mat_vec_coeff(&a_hat, &s_rec);
    let e_rec = vec_sub(&vk.b, &a_s);
    Some((s_rec, e_rec))
}

/// Forge an arbitrary [`LatticeSignature`] using a recovered master secret `(s, e)`.
#[cfg(test)]
fn forge_with_recovered_secret(
    vk: &LatticeVerifyKey,
    s: &[Poly],
    e: &[Poly],
    pool: u32,
    msg: &[u8],
    nonce_seed: &Hash,
) -> Result<LatticeSignature, Refusal> {
    let a_hat: Vec<Vec<Poly>> = (0..K)
        .map(|r| (0..L).map(|c| expand_uniform_poly(b"pqtr/sign/v1/mat-a", &vk.rho_a, r as u8, c as u8)).collect())
        .collect();
    let pp = sample_wide_mask_vec(b"pqtr/sign/v1/dealer-pool", &[nonce_seed, &pool.to_le_bytes()], L + K);
    let p = &pp[..L];
    let p_prime = &pp[L..];
    let w = vec_add(&mat_vec_coeff(&a_hat, p), p_prime);
    let (ctr, c_tilde, c_poly) = derive_challenge(&vk.digest(), pool, &w, msg);
    let z = vec_add(p, &scalar_vec_coeff(&c_poly, s));
    let z_prime = vec_add(p_prime, &scalar_vec_coeff(&c_poly, e));
    if max_abs(&z) > B_INF
        || max_abs(&z_prime) > B_INF
        || norm2_sq(&z).saturating_add(norm2_sq(&z_prime)) > vk.norm_bound_sq as u128
    {
        return Err(Refusal::Voucher("forged signature norm bound exceeded"));
    }
    Ok(LatticeSignature { pool, ctr, c_tilde, z, z_prime })
}

/// Pre-sign durable lock statement `SignedPoolLock(pool, turn, lock_digest)` authenticated under
/// the committee member's ML-DSA-65 roster key (`COMMITTEE_CTX`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedPoolLock {
    pub seat: Seat,
    pub pool: u32,
    pub turn: u64,
    pub lock_digest: crate::Digest,
    pub signature: Vec<u8>,
}

impl SignedPoolLock {
    pub fn statement_digest(vk_digest: &Hash, seat: Seat, pool: u32, turn: u64, lock_digest: &crate::Digest) -> Hash {
        keccak(&[
            b"wallet-authority/lattice-pool-lock/v1",
            vk_digest,
            &seat.to_le_bytes(),
            &pool.to_le_bytes(),
            &turn.to_le_bytes(),
            lock_digest,
        ])
    }

    pub fn verify(&self, vk_digest: &Hash, pk: &[u8]) -> bool {
        let stmt = Self::statement_digest(vk_digest, self.seat, self.pool, self.turn, &self.lock_digest);
        mldsa65::verify(pk, &stmt, COMMITTEE_CTX, &self.signature)
    }
}

/// Quorum certificate of at least `lock_quorum` (`>= n - f`) distinct valid [`SignedPoolLock`]s,
/// guaranteeing that any two lock certificates on pool `pi` intersect in at least one honest member.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PoolLockCertificate {
    pub pool: u32,
    pub turn: u64,
    pub lock_digest: crate::Digest,
    pub locks: Vec<SignedPoolLock>,
}

impl PoolLockCertificate {
    pub fn collect(
        scheme: &LatticePoolThreshold,
        roster_keys: &[Vec<u8>],
        pool: u32,
        turn: u64,
        lock_digest: crate::Digest,
        candidates: &[SignedPoolLock],
    ) -> Result<Self, Refusal> {
        if roster_keys.len() != scheme.committee.n {
            return Err(Refusal::Voucher("roster keys length mismatch"));
        }
        let need = scheme.lock_quorum;
        let mut seen = BTreeSet::new();
        let mut valid = Vec::with_capacity(need);
        for l in candidates {
            let idx = l.seat as usize;
            if idx >= scheme.committee.n
                || l.pool != pool
                || l.turn != turn
                || l.lock_digest != lock_digest
                || seen.contains(&l.seat)
            {
                continue;
            }
            if l.verify(&scheme.committee.vk_digest, &roster_keys[idx]) {
                seen.insert(l.seat);
                valid.push(l.clone());
                if valid.len() == need {
                    break;
                }
            }
        }
        if valid.len() < need {
            return Err(Refusal::Voucher("insufficient pre-sign pool locks"));
        }
        Ok(Self {
            pool,
            turn,
            lock_digest,
            locks: valid,
        })
    }

    pub fn verify(&self, scheme: &LatticePoolThreshold, roster_keys: &[Vec<u8>]) -> bool {
        if roster_keys.len() != scheme.committee.n {
            return false;
        }
        let mut seen = BTreeSet::new();
        for l in &self.locks {
            let idx = l.seat as usize;
            if idx >= scheme.committee.n
                || l.pool != self.pool
                || l.turn != self.turn
                || l.lock_digest != self.lock_digest
                || !seen.insert(l.seat)
                || !l.verify(&scheme.committee.vk_digest, &roster_keys[idx])
            {
                return false;
            }
        }
        seen.len() >= scheme.lock_quorum
    }
}

/// One seat's in-memory threshold lattice secret share and single-use signing pools.
/// Durable pool latching is enforced by [`VoucherMember`]'s `pool_log` ([`FsBeltWal`]) before
/// [`Self::consume_and_sign`] erases the pool share in RAM.
pub struct LatticeSeatSigner {
    key: SeatKeyShare,
    vk_digest: Hash,
    pools: BTreeMap<u32, PoolSeatShare>,
}

impl LatticeSeatSigner {
    pub fn new(
        key: SeatKeyShare,
        vk_digest: Hash,
        initial_pools: impl IntoIterator<Item = PoolSeatShare>,
    ) -> Result<Self, Refusal> {
        let mut pools = BTreeMap::new();
        for p in initial_pools {
            if p.seat != key.seat {
                return Err(Refusal::Voucher("pool share belongs to another seat"));
            }
            if pools.insert(p.pool, p).is_some() {
                return Err(Refusal::Voucher("duplicate pool index"));
            }
        }
        Ok(Self { key, vk_digest, pools })
    }

    pub fn seat(&self) -> Seat {
        self.key.seat
    }

    pub fn has_pool(&self, pool: u32) -> bool {
        self.pools.contains_key(&pool)
    }

    fn consume_and_sign(&mut self, pool_pub: &PoolPublic, msg: &[u8]) -> Result<LatticeShare, Refusal> {
        let share = self.pools.remove(&pool_pub.pool).ok_or(Refusal::Voucher("pool share missing or already spent"))?;
        let (ctr, c_tilde, c_poly) = derive_challenge(&self.vk_digest, pool_pub.pool, &pool_pub.w, msg);
        let c_s = scalar_vec_coeff(&c_poly, &self.key.s_share);
        let z_share = vec_add(&share.p_share, &c_s);
        let c_rs = scalar_vec_coeff(&c_poly, &self.key.r_s);
        let r_z = vec_add(&share.r_p, &c_rs);
        drop(share);
        Ok(LatticeShare {
            seat: self.key.seat,
            pool: pool_pub.pool,
            ctr,
            c_tilde,
            z_share,
            r_z,
        })
    }

    #[cfg(test)]
    fn sign_unprotected_for_fork_test(&self, pool_pub: &PoolPublic, msg: &[u8]) -> Result<LatticeShare, Refusal> {
        let share = self.pools.get(&pool_pub.pool).ok_or(Refusal::Voucher("pool share missing"))?;
        let (ctr, c_tilde, c_poly) = derive_challenge(&self.vk_digest, pool_pub.pool, &pool_pub.w, msg);
        let c_s = scalar_vec_coeff(&c_poly, &self.key.s_share);
        let z_share = vec_add(&share.p_share, &c_s);
        let c_rs = scalar_vec_coeff(&c_poly, &self.key.r_s);
        let r_z = vec_add(&share.r_p, &c_rs);
        Ok(LatticeShare {
            seat: self.key.seat,
            pool: pool_pub.pool,
            ctr,
            c_tilde,
            z_share,
            r_z,
        })
    }
}

/// Regime A [`ThresholdScheme`]: `O(1)` 9,256-byte Module-LWE threshold signatures with summed
/// BDLOP per-share verification and standalone blame attribution.
#[derive(Clone, Debug)]
pub struct LatticePoolThreshold {
    pub committee: LatticeCommitteePublic,
    pub pools: BTreeMap<u32, PoolPublic>,
    pub lock_quorum: usize,
}

impl LatticePoolThreshold {
    pub fn new(committee: LatticeCommitteePublic, pools: impl IntoIterator<Item = PoolPublic>) -> Result<Self, Refusal> {
        if committee.n > u8::MAX as usize {
            return Err(Refusal::Voucher("ThresholdScheme uses u8 member indices; use LatticeCommitteePublic directly for n > 255"));
        }
        if committee.need <= committee.f {
            return Err(Refusal::Voucher("the seats that may be corrupt would hold the key between them"));
        }
        let lock_quorum = (committee.n - committee.f).max(committee.need);
        if 2 * lock_quorum <= committee.n + committee.f {
            return Err(Refusal::Voucher("lock quorum does not guarantee honest quorum intersection"));
        }
        let mut by_id = BTreeMap::new();
        for p in pools {
            if p.w.len() != K || p.seat_commits.len() != committee.n {
                return Err(Refusal::Voucher("malformed pool public commitment"));
            }
            by_id.insert(p.pool, p);
        }
        Ok(Self {
            committee,
            pools: by_id,
            lock_quorum,
        })
    }

    pub fn register_pool(&mut self, pool_pub: PoolPublic) -> Result<(), Refusal> {
        if pool_pub.w.len() != K || pool_pub.seat_commits.len() != self.committee.n {
            return Err(Refusal::Voucher("malformed pool public commitment"));
        }
        self.pools.insert(pool_pub.pool, pool_pub);
        Ok(())
    }

    /// Extract standalone third-party [`ShareBlame`] evidence if `share` fails verification for `member`.
    pub fn blame_bad_share(&self, member: u8, message: &[u8], share: &LatticeShare) -> Option<ShareBlame> {
        if (member as usize) >= self.committee.n {
            return None;
        }
        let pool_pub = self.pools.get(&share.pool)?;
        if share.seat != member as Seat {
            return Some(ShareBlame {
                guilty: member as Seat,
                pool: share.pool,
                reason: BlameReason::WrongSeat,
                partial: share.clone(),
            });
        }
        match verify_lattice_partial(&self.committee, pool_pub, message, share) {
            Ok(()) => None,
            Err(reason) => Some(ShareBlame {
                guilty: member as Seat,
                pool: pool_pub.pool,
                reason,
                partial: share.clone(),
            }),
        }
    }

    /// Combine candidate shares on `pool`, returning both the 9,256-byte [`LatticeSignature`] (if at
    /// least `need` valid shares exist) and standalone [`ShareBlame`] proofs for all corrupt shares.
    pub fn combine_with_blame(
        &self,
        pool: u32,
        message: &[u8],
        shares: &[(u8, LatticeShare)],
    ) -> (Result<LatticeSignature, Refusal>, Vec<ShareBlame>) {
        let Some(pool_pub) = self.pools.get(&pool) else {
            return (Err(Refusal::Voucher("unknown lattice pool")), Vec::new());
        };
        let mut seat_matched = Vec::with_capacity(shares.len());
        let mut blames = Vec::new();
        for (member, sh) in shares {
            if (*member as usize) >= self.committee.n || sh.pool != pool {
                continue;
            }
            if sh.seat != *member as Seat {
                blames.push(ShareBlame {
                    guilty: *member as Seat,
                    pool,
                    reason: BlameReason::WrongSeat,
                    partial: sh.clone(),
                });
                continue;
            }
            seat_matched.push(sh.clone());
        }
        let (res, more_blames) = combine_lattice_partials(&self.committee, pool_pub, message, &seat_matched);
        blames.extend(more_blames);
        (res, blames)
    }
}

impl ThresholdScheme for LatticePoolThreshold {
    type Share = LatticeShare;
    type Signature = LatticeSignature;

    fn members(&self) -> u8 {
        self.committee.n as u8
    }

    fn need(&self) -> u8 {
        self.committee.need as u8
    }

    fn check_share(&self, member: u8, message: &[u8], share: &LatticeShare) -> bool {
        if (member as usize) >= self.committee.n || share.seat != member as Seat {
            return false;
        }
        let Some(pool_pub) = self.pools.get(&share.pool) else {
            return false;
        };
        verify_lattice_partial(&self.committee, pool_pub, message, share).is_ok()
    }

    fn combine(&self, message: &[u8], shares: &[(u8, LatticeShare)]) -> Option<LatticeSignature> {
        let mut by_pool: BTreeMap<u32, Vec<LatticeShare>> = BTreeMap::new();
        let mut seen_seat_per_pool: BTreeSet<(u32, u8)> = BTreeSet::new();
        for (member, sh) in shares {
            if !seen_seat_per_pool.insert((sh.pool, *member)) {
                continue;
            }
            if self.check_share(*member, message, sh) {
                by_pool.entry(sh.pool).or_default().push(sh.clone());
            }
        }
        for (pool, valid) in by_pool {
            if valid.len() >= self.committee.need {
                let pool_pub = self.pools.get(&pool)?;
                let (res, _) = combine_lattice_partials(&self.committee, pool_pub, message, &valid);
                if let Ok(sig) = res
                    && self.verify(message, &sig)
                {
                    return Some(sig);
                }
            }
        }
        None
    }

    fn verify(&self, message: &[u8], signature: &LatticeSignature) -> bool {
        verify_lattice_with_a_hat(
            &self.committee.vk,
            &self.committee.vk_digest,
            &self.committee.matrices.a_hat,
            message,
            signature,
        )
    }
}

// ---- FsBeltWal-backed pool-spend latching inside VoucherMember ----

const POOL_PHASE_LOCKED: [u8; 32] = [0x01; 32];
const POOL_PHASE_SPENT: [u8; 32] = [0x02; 32];

fn pool_latch_digest(vk_digest: &Hash, pool: u32, lock_digest: &crate::Digest) -> [u8; 32] {
    keccak(&[
        b"wallet-authority/lattice-pool-wal/v1",
        vk_digest,
        &pool.to_le_bytes(),
        lock_digest,
    ])
}

fn check_turn_wal_available(log: &FsBeltWal, turn: u64, lock_digest: &crate::Digest) -> Result<(), Refusal> {
    let state = log.load().map_err(|e| Refusal::Latch(format!("{e:?}")))?;
    let msg_digest = keccak(&[b"wallet-authority/latched/v1", lock_digest]);
    if state.has_in_flight && state.record.epoch == turn && state.record.msg_digest == msg_digest {
        return Ok(());
    }
    if turn < state.next_epoch {
        return Err(Refusal::Latch("this turn is bound to another lock".into()));
    }
    Ok(())
}

fn latch_pool_locked(pool_log: &mut FsBeltWal, pool: u32, bind_digest: &[u8; 32]) -> Result<(), Refusal> {
    let failed = |e| Refusal::Latch(format!("{e:?}"));
    let state = pool_log.load().map_err(failed)?;
    let epoch = pool as u64;
    if state.has_in_flight && state.record.epoch == epoch {
        if ct_eq_bytes(&state.record.msg_digest, bind_digest) && state.record.retry_salt == POOL_PHASE_LOCKED {
            return Ok(());
        }
        return Err(Refusal::Latch("lattice pool already spent or bound to another lock".into()));
    }
    if epoch < state.next_epoch {
        return Err(Refusal::Latch("lattice pool below high-water mark".into()));
    }
    let next = BeltLatchState::latched(BeltLatchRecord {
        epoch,
        msg_digest: *bind_digest,
        retry_salt: POOL_PHASE_LOCKED,
    })
    .ok_or(Refusal::Latch("last pool index".into()))?;
    pool_log.sync_persist(&next).map_err(failed)
}

fn latch_pool_spent(pool_log: &mut FsBeltWal, pool: u32, bind_digest: &[u8; 32], require_prior_lock: bool) -> Result<(), Refusal> {
    let failed = |e| Refusal::Latch(format!("{e:?}"));
    let state = pool_log.load().map_err(failed)?;
    let epoch = pool as u64;
    if state.has_in_flight && state.record.epoch == epoch {
        if !ct_eq_bytes(&state.record.msg_digest, bind_digest) {
            return Err(Refusal::Latch("lattice pool locked to a conflicting lock digest".into()));
        }
        if state.record.retry_salt == POOL_PHASE_SPENT {
            return Err(Refusal::Latch("lattice pool already spent".into()));
        }
        if state.record.retry_salt != POOL_PHASE_LOCKED {
            return Err(Refusal::Latch("corrupt lattice pool latch phase".into()));
        }
    } else {
        if require_prior_lock {
            return Err(Refusal::Latch("lattice pool was not pre-locked on this member".into()));
        }
        if epoch < state.next_epoch {
            return Err(Refusal::Latch("lattice pool below high-water mark".into()));
        }
    }
    let next = BeltLatchState::latched(BeltLatchRecord {
        epoch,
        msg_digest: *bind_digest,
        retry_salt: POOL_PHASE_SPENT,
    })
    .ok_or(Refusal::Latch("last pool index".into()))?;
    pool_log.sync_persist(&next).map_err(failed)
}

impl VoucherMember {
    /// Provision a new [`VoucherMember`] with both a turn-number [`FsBeltWal`] and a dedicated
    /// pool-spend [`FsBeltWal`] so no pool index `pi` ever signs two distinct [`Lock`] digests.
    pub fn create_with_pool_log(
        index: u8,
        charter: crate::Charter,
        state: crate::State,
        turn_log_path: impl Into<PathBuf>,
        turn_log_key: [u8; 32],
        pool_log_path: impl Into<PathBuf>,
        pool_log_key: [u8; 32],
    ) -> Result<Self, Refusal> {
        let log = FsBeltWal::provision_genesis(turn_log_path, turn_log_key).map_err(|e| Refusal::Latch(e.to_string()))?;
        let pool_log = FsBeltWal::provision_genesis(pool_log_path, pool_log_key).map_err(|e| Refusal::Latch(e.to_string()))?;
        Ok(Self {
            index,
            charter,
            state,
            log,
            pool_log: Some(pool_log),
        })
    }

    /// Reopen a [`VoucherMember`] after a restart, enforcing external anti-rollback checkpoints
    /// on both the turn log and the pool-spend log.
    #[allow(clippy::too_many_arguments)]
    pub fn open_with_pool_log(
        index: u8,
        charter: crate::Charter,
        state: crate::State,
        turn_log_path: impl Into<PathBuf>,
        turn_log_key: [u8; 32],
        turn_floor: LedgerCheckpoint,
        pool_log_path: impl Into<PathBuf>,
        pool_log_key: [u8; 32],
        pool_floor: LedgerCheckpoint,
    ) -> Result<Self, Refusal> {
        let log = FsBeltWal::open_existing_at_least(turn_log_path, turn_log_key, turn_floor)
            .map_err(|e| Refusal::Latch(e.to_string()))?;
        let pool_log = FsBeltWal::open_existing_at_least(pool_log_path, pool_log_key, pool_floor)
            .map_err(|e| Refusal::Latch(e.to_string()))?;
        Ok(Self {
            index,
            charter,
            state,
            log,
            pool_log: Some(pool_log),
        })
    }

    /// Anti-rollback checkpoint of the pool-spend [`FsBeltWal`], if configured.
    pub fn pool_checkpoint(&self) -> Option<LedgerCheckpoint> {
        self.pool_log.as_ref().map(FsBeltWal::checkpoint)
    }

    /// Phase 1 (pre-sign lock): validate `e` and `lock`, durably latch `(pool, lock.digest())` into
    /// `pool_log` (`FsBeltWal`) BEFORE emitting a [`SignedPoolLock`]. Idempotent on exact retry;
    /// refuses any conflicting [`Lock`] digest on `pool`.
    pub fn lock_lattice_pool(
        &mut self,
        keys: &DeviceKeys,
        e: &Envelope,
        lock: &Lock,
        pool: u32,
        vk_digest: &Hash,
        sign_auth: impl FnOnce(&Hash) -> Vec<u8>,
    ) -> Result<SignedPoolLock, Refusal> {
        let a = self.state.admit(&self.charter, keys, e)?;
        if self.lock_of(&a, e, lock.expires)? != *lock {
            return Err(Refusal::Voucher("not the lock of this turn"));
        }
        self.latch_lattice_pool(lock, pool, vk_digest, sign_auth)
    }

    /// Phase 1 for a turn this member has checked, a ticket's included ([`VoucherMember::check_ticket`]).
    pub fn lock_lattice_pool_checked(
        &mut self,
        checked: &Checked,
        pool: u32,
        vk_digest: &Hash,
        sign_auth: impl FnOnce(&Hash) -> Vec<u8>,
    ) -> Result<SignedPoolLock, Refusal> {
        self.latch_lattice_pool(&checked.lock, pool, vk_digest, sign_auth)
    }

    fn latch_lattice_pool(
        &mut self,
        lock: &Lock,
        pool: u32,
        vk_digest: &Hash,
        sign_auth: impl FnOnce(&Hash) -> Vec<u8>,
    ) -> Result<SignedPoolLock, Refusal> {
        if self.state.clock > lock.expires {
            return Err(Refusal::Voucher("expired"));
        }
        let lock_digest = lock.digest();
        check_turn_wal_available(&self.log, lock.turn, &lock_digest)?;
        let bind = pool_latch_digest(vk_digest, pool, &lock_digest);
        let pool_log = self.pool_log.as_mut().ok_or(Refusal::Latch("no pool log configured on VoucherMember".into()))?;
        latch_pool_locked(pool_log, pool, &bind)?;
        let seat = self.index as Seat;
        let stmt = SignedPoolLock::statement_digest(vk_digest, seat, pool, lock.turn, &lock_digest);
        Ok(SignedPoolLock {
            seat,
            pool,
            turn: lock.turn,
            lock_digest,
            signature: sign_auth(&stmt),
        })
    }

    /// Phase 2 (post-lock share): verify an `(n - f)` [`PoolLockCertificate`] for `(pool, lock.turn, lock.digest())`,
    /// latch `lock.turn` in `self.log`, transition `pool` to `SPENT` in `self.pool_log` (`FsBeltWal`),
    /// and only then consume and zeroize the single-use pool share to emit [`LatticeShare`].
    ///
    /// There is no way to a share without the certificate. Seats that each trust somebody's word that a lock
    /// is decided can be led to sign two locks on one pool between them, and two signatures on a pool give
    /// the key away.
    #[allow(clippy::too_many_arguments)]
    pub fn share_lattice(
        &mut self,
        keys: &DeviceKeys,
        e: &Envelope,
        proven: &Proven,
        lock: &Lock,
        scheme: &LatticePoolThreshold,
        roster_keys: &[Vec<u8>],
        pool: u32,
        cert: &PoolLockCertificate,
        signer: &mut LatticeSeatSigner,
    ) -> Result<PartialVoucher<LatticeShare>, Refusal> {
        let checked = self.check(keys, e, proven, lock.expires)?;
        if checked.lock != *lock {
            return Err(Refusal::Voucher("not the lock of this turn"));
        }
        self.share_lattice_checked(checked, scheme, roster_keys, pool, cert, signer)
    }

    /// Phase 2 for a turn this member has checked, a ticket's included.
    pub fn share_lattice_checked(
        &mut self,
        checked: Checked,
        scheme: &LatticePoolThreshold,
        roster_keys: &[Vec<u8>],
        pool: u32,
        cert: &PoolLockCertificate,
        signer: &mut LatticeSeatSigner,
    ) -> Result<PartialVoucher<LatticeShare>, Refusal> {
        if signer.seat() != self.index as Seat {
            return Err(Refusal::Voucher("lattice signer seat mismatch"));
        }
        if !signer.has_pool(pool) {
            return Err(Refusal::Latch("lattice pool share absent or already spent".into()));
        }
        let pool_pub = scheme.pools.get(&pool).ok_or(Refusal::Voucher("unknown lattice pool"))?;
        let Checked { lock, message, next } = checked;
        let lock_digest = lock.digest();
        if cert.pool != pool || cert.turn != lock.turn || cert.lock_digest != lock_digest || !cert.verify(scheme, roster_keys) {
            return Err(Refusal::Voucher("invalid or insufficient pool lock certificate"));
        }
        if lock.turn != self.state.turns {
            return Err(Refusal::Voucher("checked against another state of the wallet"));
        }

        let pool_log = self.pool_log.as_mut().ok_or(Refusal::Latch("no pool log configured on VoucherMember".into()))?;
        let bind = pool_latch_digest(&scheme.committee.vk_digest, pool, &lock_digest);
        // Persist SPENT to pool_log and turn_log BEFORE consuming p_{pool,i} in RAM.
        latch(&mut self.log, Some(lock.turn), &lock_digest)?;
        latch_pool_spent(pool_log, pool, &bind, false)?;
        let share = signer.consume_and_sign(pool_pub, &message)?;
        self.state = next;
        Ok(PartialVoucher {
            member: self.index,
            lock: lock_digest,
            share,
        })
    }
}

// ============================================================================
// Part II: Regime B — Setup-Free Durable-Puncture WOTS+C Quorum Signatures
// ============================================================================

const WOTS_N: usize = 24;
type WotsVal = [u8; WOTS_N];

/// Winternitz base parameter `w in {16, 256}` for 192-bit WOTS+C fixed-sum one-time leaves.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Winternitz {
    /// `w = 16`: 48 chains of 24 B, fixed digit sum `360`, `1,184 B` signature, `360` verify steps.
    W16,
    /// `w = 256`: 24 chains of 24 B, fixed digit sum `3,060`, `608 B` signature, `3,060` verify steps.
    W256,
}

impl Winternitz {
    pub const fn log_w(self) -> u32 {
        match self {
            Self::W16 => 4,
            Self::W256 => 8,
        }
    }

    pub const fn chains(self) -> usize {
        192 / self.log_w() as usize
    }

    pub const fn top(self) -> u8 {
        ((1u32 << self.log_w()) - 1) as u8
    }

    pub const fn sum(self) -> u32 {
        self.chains() as u32 * self.top() as u32 / 2
    }

    pub const fn signature_len(self) -> usize {
        WOTS_N + 8 + WOTS_N * self.chains()
    }
}

fn wots_step(public: &WotsVal, chain: usize, at: u8, x: &WotsVal) -> WotsVal {
    let mut out = [0u8; WOTS_N];
    shake256(&[b"pqtr/v2/ots-chain", public, &[chain as u8, at], x], &mut out);
    out
}

fn wots_walk(public: &WotsVal, chain: usize, from: u8, to: u8, x: &WotsVal) -> WotsVal {
    (from..to).fold(*x, |v, at| wots_step(public, chain, at, &v))
}

fn wots_digits(w: Winternitz, public: &WotsVal, salt: u64, msg: &Hash) -> [u8; 48] {
    let mut d = [0u8; 24];
    shake256(&[b"pqtr/v2/ots-digest", public, &salt.to_le_bytes(), msg], &mut d);
    let mut digits = [0; 48];
    match w {
        Winternitz::W256 => digits[..24].copy_from_slice(&d),
        Winternitz::W16 => {
            for (pair, byte) in digits.chunks_exact_mut(2).zip(d) {
                pair[0] = byte & 15;
                pair[1] = byte >> 4;
            }
        }
    }
    digits
}

fn wots_sum(d: &[u8]) -> u32 {
    d.iter().map(|&x| u32::from(x)).sum()
}

fn wots_commit(public: &WotsVal, ends: &[WotsVal]) -> Hash {
    keccak(&[b"pqtr/v2/ots-key", public, ends.as_flattened()])
}

/// WOTS+C one-time signing key parameterized over `w in {16, 256}`.
pub struct WotsOneTimeKey {
    seed: Zeroizing<[u8; 32]>,
    public: WotsVal,
    w: Winternitz,
}

impl WotsOneTimeKey {
    pub fn with_parameter(seed: Zeroizing<[u8; 32]>, w: Winternitz) -> Self {
        let mut public = [0u8; WOTS_N];
        match w {
            Winternitz::W256 => shake256(&[b"pqtr/v2/ots-public-seed", &*seed], &mut public),
            Winternitz::W16 => shake256(&[b"pqtr/v2/ots-public-seed", &*seed, &[w.log_w() as u8]], &mut public),
        }
        Self { seed, public, w }
    }

    fn secret(&self, chain: usize) -> Zeroizing<WotsVal> {
        let mut x = Zeroizing::new([0u8; WOTS_N]);
        shake256(&[b"pqtr/v2/ots-secret", &*self.seed, &[chain as u8]], &mut *x);
        x
    }

    pub fn holder(&self) -> Hash {
        let top = self.w.top();
        let ends: Vec<WotsVal> = (0..self.w.chains()).map(|i| wots_walk(&self.public, i, 0, top, &self.secret(i))).collect();
        wots_commit(&self.public, &ends)
    }

    pub fn sign(self, msg: &Hash) -> WotsSignature {
        let target = self.w.sum();
        let (salt, d) = (0..=u64::MAX)
            .find_map(|s| {
                let digits = wots_digits(self.w, &self.public, s, msg);
                (wots_sum(&digits[..self.w.chains()]) == target).then_some((s, digits))
            })
            .expect("fixed-sum salt exists");
        WotsSignature {
            w: self.w,
            public: self.public,
            salt,
            chains: (0..self.w.chains()).map(|i| wots_walk(&self.public, i, 0, d[i], &self.secret(i))).collect(),
        }
    }
}

/// WOTS+C one-time signature (`608 B` at `w = 256`, `1,184 B` at `w = 16`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WotsSignature {
    pub w: Winternitz,
    pub public: WotsVal,
    pub salt: u64,
    pub chains: Vec<WotsVal>,
}

impl WotsSignature {
    pub fn holder_for(&self, msg: &Hash) -> Option<Hash> {
        if self.chains.len() != self.w.chains() {
            return None;
        }
        let d = wots_digits(self.w, &self.public, self.salt, msg);
        if wots_sum(&d[..self.w.chains()]) != self.w.sum() {
            return None;
        }
        let top = self.w.top();
        let ends: Vec<WotsVal> = (0..self.w.chains()).map(|i| wots_walk(&self.public, i, d[i], top, &self.chains[i])).collect();
        Some(wots_commit(&self.public, &ends))
    }

    pub fn verify(&self, holder: &Hash, msg: &Hash) -> bool {
        self.holder_for(msg).is_some_and(|h| ct_eq_bytes(&h, holder))
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.w.signature_len());
        out.extend_from_slice(&self.public);
        out.extend_from_slice(&self.salt.to_le_bytes());
        out.extend_from_slice(self.chains.as_flattened());
        out
    }

    pub fn read_with(b: &mut &[u8], w: Winternitz) -> Option<Self> {
        let public: WotsVal = take(b)?;
        let salt = u64::from_le_bytes(take(b)?);
        let chains = (0..w.chains()).map(|_| take::<WOTS_N>(b)).collect::<Option<Vec<_>>>()?;
        Some(Self { w, public, salt, chains })
    }
}

/// Exact 56-byte per-seat epoch public key:
/// `chain_id (8) || epoch (8) || seat (4) || slots_and_w (4) || merkle_root (32)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EpochRoot {
    pub chain_id: u64,
    pub epoch: u64,
    pub seat: u32,
    pub slots: u32,
    pub w: Winternitz,
    pub root: Hash,
}

const W_MASK: u32 = 0x3 << 30;
const SLOTS_MASK: u32 = (1 << 30) - 1;

fn encode_w_bits(w: Winternitz) -> u32 {
    match w {
        Winternitz::W16 => 0 << 30,
        Winternitz::W256 => 2 << 30,
    }
}

fn decode_w_bits(tag: u32) -> Option<Winternitz> {
    match (tag & W_MASK) >> 30 {
        0 => Some(Winternitz::W16),
        2 => Some(Winternitz::W256),
        _ => None,
    }
}

impl EpochRoot {
    pub const WIRE_LEN: usize = 56;

    /// Total committed Merkle leaves: `slots` signing leaves plus 1 epoch-handover leaf.
    pub const fn leaf_count(&self) -> u32 {
        self.slots + 1
    }

    pub fn encode(&self) -> Result<[u8; Self::WIRE_LEN], Refusal> {
        if self.slots == 0 || self.slots >= SLOTS_MASK {
            return Err(Refusal::Voucher("invalid EpochRoot slot count"));
        }
        let mut out = [0u8; Self::WIRE_LEN];
        out[0..8].copy_from_slice(&self.chain_id.to_le_bytes());
        out[8..16].copy_from_slice(&self.epoch.to_le_bytes());
        out[16..20].copy_from_slice(&self.seat.to_le_bytes());
        let packed = (self.slots & SLOTS_MASK) | encode_w_bits(self.w);
        out[20..24].copy_from_slice(&packed.to_le_bytes());
        out[24..56].copy_from_slice(&self.root);
        Ok(out)
    }

    pub fn decode(mut bytes: &[u8]) -> Result<Self, Refusal> {
        if bytes.len() != Self::WIRE_LEN {
            return Err(Refusal::Voucher("EpochRoot must be 56 bytes"));
        }
        let chain_id = u64::from_le_bytes(take(&mut bytes).ok_or(Refusal::Voucher("malformed EpochRoot"))?);
        let epoch = u64::from_le_bytes(take(&mut bytes).ok_or(Refusal::Voucher("malformed EpochRoot"))?);
        let seat = u32::from_le_bytes(take(&mut bytes).ok_or(Refusal::Voucher("malformed EpochRoot"))?);
        let packed = u32::from_le_bytes(take(&mut bytes).ok_or(Refusal::Voucher("malformed EpochRoot"))?);
        let w = decode_w_bits(packed).ok_or(Refusal::Voucher("unsupported Winternitz tag in EpochRoot"))?;
        let slots = packed & SLOTS_MASK;
        if slots == 0 || slots >= SLOTS_MASK {
            return Err(Refusal::Voucher("invalid EpochRoot slot count"));
        }
        let root: Hash = take(&mut bytes).ok_or(Refusal::Voucher("malformed EpochRoot"))?;
        Ok(Self {
            chain_id,
            epoch,
            seat,
            slots,
            w,
            root,
        })
    }
}

/// Kind of one-time position inside an [`EpochRoot`] schedule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum WotsPositionKind {
    Decided = 0,
    Handover = 3,
}

impl WotsPositionKind {
    fn from_u8(b: u8) -> Option<Self> {
        match b {
            0 => Some(Self::Decided),
            3 => Some(Self::Handover),
            _ => None,
        }
    }
}

/// Domain-separated digest of a decided external payload at `(chain_id, epoch, slot)`.
pub fn wots_outcome_digest(chain_id: u64, epoch: u64, slot: u64, payload: &[u8]) -> Hash {
    let len = (payload.len() as u64).to_le_bytes();
    keccak(&[
        b"pqtr/sign/v1/quorum-outcome",
        &chain_id.to_le_bytes(),
        &epoch.to_le_bytes(),
        &slot.to_le_bytes(),
        &len,
        payload,
    ])
}

fn wots_handover_digest(chain_id: u64, epoch: u64, next_roster_digest: &Hash) -> Hash {
    keccak(&[
        b"pqtr/sign/v1/quorum-handover",
        &chain_id.to_le_bytes(),
        &epoch.to_le_bytes(),
        next_roster_digest,
    ])
}

fn wots_leaf_commit(seat: u32, chain_id: u64, epoch: u64, slot: u64, kind: WotsPositionKind, holder: &Hash) -> Hash {
    keccak(&[
        b"wallet-authority/wots-epoch-leaf/v1",
        &seat.to_le_bytes(),
        &chain_id.to_le_bytes(),
        &epoch.to_le_bytes(),
        &slot.to_le_bytes(),
        &[kind as u8],
        holder,
    ])
}

fn wots_key_from_ggm_leaf(
    leaf_secret: &[u8; 32],
    seat: u32,
    chain_id: u64,
    epoch: u64,
    slot: u64,
    kind: WotsPositionKind,
    w: Winternitz,
) -> WotsOneTimeKey {
    let mut seed = Zeroizing::new([0u8; 32]);
    shake256(
        &[
            b"wallet-authority/wots-leaf-key/v1",
            leaf_secret,
            &seat.to_le_bytes(),
            &chain_id.to_le_bytes(),
            &epoch.to_le_bytes(),
            &slot.to_le_bytes(),
            &[kind as u8],
        ],
        &mut *seed,
    );
    WotsOneTimeKey::with_parameter(seed, w)
}

const HANDOVER_HEIGHT: u64 = u64::MAX;

/// One seat's WOTS+C signature and Merkle opening under its 56-byte [`EpochRoot`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WotsOutcomeShare {
    pub seat: u32,
    pub slot: u64,
    pub kind: WotsPositionKind,
    pub digest: Hash,
    pub signature: WotsSignature,
    pub path: MerklePath,
}

impl WotsOutcomeShare {
    /// Wire encoding matching `Vote` layout (`855 B` at `w = 256, depth = 6`).
    pub fn encode(&self) -> Result<Vec<u8>, Refusal> {
        if self.path.siblings.len() > 32 {
            return Err(Refusal::Voucher("Merkle path too deep"));
        }
        let mut out = Vec::with_capacity(64 + self.signature.w.signature_len() + 32 * self.path.siblings.len());
        out.extend_from_slice(&self.seat.to_le_bytes());
        out.extend_from_slice(&self.slot.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes()); // view = 0
        out.push(self.kind as u8);
        out.push(0u8); // signed body tag
        out.extend_from_slice(&self.digest);
        out.extend_from_slice(&self.signature.encode());
        out.extend_from_slice(&self.path.index.to_le_bytes());
        out.push(self.path.siblings.len() as u8);
        out.extend_from_slice(self.path.siblings.as_flattened());
        Ok(out)
    }

    pub fn decode(mut bytes: &[u8], w: Winternitz) -> Result<Self, Refusal> {
        let bad = || Refusal::Voucher("malformed WOTS outcome share");
        let seat = u32::from_le_bytes(take(&mut bytes).ok_or_else(bad)?);
        let slot = u64::from_le_bytes(take(&mut bytes).ok_or_else(bad)?);
        let view = u32::from_le_bytes(take(&mut bytes).ok_or_else(bad)?);
        if view != 0 {
            return Err(bad());
        }
        let [kind_b] = take(&mut bytes).ok_or_else(bad)?;
        let kind = WotsPositionKind::from_u8(kind_b).ok_or_else(bad)?;
        let [body_tag] = take(&mut bytes).ok_or_else(bad)?;
        if body_tag != 0 {
            return Err(bad());
        }
        let digest: Hash = take(&mut bytes).ok_or_else(bad)?;
        let signature = WotsSignature::read_with(&mut bytes, w).ok_or_else(bad)?;
        let index = u32::from_le_bytes(take(&mut bytes).ok_or_else(bad)?);
        let [depth] = take(&mut bytes).ok_or_else(bad)?;
        if depth > 32 {
            return Err(bad());
        }
        let siblings = (0..depth).map(|_| take::<32>(&mut bytes)).collect::<Option<Vec<_>>>().ok_or_else(bad)?;
        if !bytes.is_empty() {
            return Err(bad());
        }
        Ok(Self {
            seat,
            slot,
            kind,
            digest,
            signature,
            path: MerklePath { index, siblings },
        })
    }

    /// Verify cryptographic binding of `(seat, slot, kind, digest)` against `root` (`56 B`).
    pub fn verify_against_root(&self, root: &EpochRoot) -> bool {
        if self.seat != root.seat || self.signature.w != root.w {
            return false;
        }
        let expected_index = match self.kind {
            WotsPositionKind::Decided if self.slot < root.slots as u64 => self.slot as u32,
            WotsPositionKind::Handover if self.slot == HANDOVER_HEIGHT => root.slots,
            _ => return false,
        };
        if self.path.index != expected_index {
            return false;
        }
        let Some(holder) = self.signature.holder_for(&self.digest) else {
            return false;
        };
        let leaf = wots_leaf_commit(root.seat, root.chain_id, root.epoch, self.slot, self.kind, &holder);
        self.path.verify(&root.root, root.leaf_count(), leaf)
    }

    pub fn verify_payload(&self, root: &EpochRoot, slot: u64, payload: &[u8]) -> bool {
        if self.kind != WotsPositionKind::Decided || self.slot != slot {
            return false;
        }
        let want = wots_outcome_digest(root.chain_id, root.epoch, slot, payload);
        ct_eq_bytes(&self.digest, &want) && self.verify_against_root(root)
    }

    pub fn verify_handover(&self, root: &EpochRoot, next_roster_digest: &Hash) -> bool {
        if self.kind != WotsPositionKind::Handover || self.slot != HANDOVER_HEIGHT {
            return false;
        }
        let want = wots_handover_digest(root.chain_id, root.epoch, next_roster_digest);
        ct_eq_bytes(&self.digest, &want) && self.verify_against_root(root)
    }
}

/// Setup-free WOTS+C quorum signature aggregating `>= need` valid [`WotsOutcomeShare`]s
/// (`2,606 B` wire length at `n = 4, need = 3, w = 256, slots = 32..63`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WotsQuorumSignature {
    pub chain_id: u64,
    pub epoch: u64,
    pub slot: u64,
    pub w: Winternitz,
    pub shares: Vec<WotsOutcomeShare>,
}

impl WotsQuorumSignature {
    pub fn encode(&self) -> Result<Vec<u8>, Refusal> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.chain_id.to_le_bytes());
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.slot.to_le_bytes());
        out.push(self.w.log_w() as u8);
        out.extend_from_slice(&(self.shares.len() as u32).to_le_bytes());
        for sh in &self.shares {
            let enc = sh.encode()?;
            out.extend_from_slice(&(enc.len() as u32).to_le_bytes());
            out.extend_from_slice(&enc);
        }
        Ok(out)
    }

    pub fn decode(mut bytes: &[u8]) -> Result<Self, Refusal> {
        let bad = || Refusal::Voucher("malformed WOTS quorum signature");
        let chain_id = u64::from_le_bytes(take(&mut bytes).ok_or_else(bad)?);
        let epoch = u64::from_le_bytes(take(&mut bytes).ok_or_else(bad)?);
        let slot = u64::from_le_bytes(take(&mut bytes).ok_or_else(bad)?);
        let [lw] = take(&mut bytes).ok_or_else(bad)?;
        let w = match lw {
            4 => Winternitz::W16,
            8 => Winternitz::W256,
            _ => return Err(bad()),
        };
        let count = u32::from_le_bytes(take(&mut bytes).ok_or_else(bad)?) as usize;
        if count > u8::MAX as usize + 1 {
            return Err(bad());
        }
        let mut shares = Vec::with_capacity(count);
        for _ in 0..count {
            let len = u32::from_le_bytes(take(&mut bytes).ok_or_else(bad)?) as usize;
            let (chunk, rest) = bytes.split_at_checked(len).ok_or_else(bad)?;
            bytes = rest;
            shares.push(WotsOutcomeShare::decode(chunk, w)?);
        }
        if !bytes.is_empty() {
            return Err(bad());
        }
        Ok(Self {
            chain_id,
            epoch,
            slot,
            w,
            shares,
        })
    }
}

/// Self-proving double-sign evidence against one seat's 56-byte [`EpochRoot`]:
/// two valid WOTS+C signatures at the exact same `(slot, kind)` on distinct digests.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DoubleSignEvidence(pub WotsOutcomeShare, pub WotsOutcomeShare);

impl DoubleSignEvidence {
    pub fn verify(&self, root: &EpochRoot) -> Result<u32, Refusal> {
        if self.0.slot != self.1.slot || self.0.kind != self.1.kind {
            return Err(Refusal::Voucher("shares are for different positions"));
        }
        if ct_eq_bytes(&self.0.digest, &self.1.digest) {
            return Err(Refusal::Voucher("identical digest is not equivocation"));
        }
        if !self.0.verify_against_root(root) || !self.1.verify_against_root(root) {
            return Err(Refusal::Voucher("equivocation share failed EpochRoot verification"));
        }
        Ok(root.seat)
    }
}

// ---- Puncturable GGM tree + FsBeltWal-bound atomic frontier persistence ----

const GGM_NODE_BYTES: usize = 1 + 4 + 32;

struct GgmNode {
    bits: u8,
    prefix: u32,
    value: Zeroizing<[u8; 32]>,
}

/// Binary GGM tree of depth `depth` (`1..=30`) supporting single-leaf puncturing and
/// full-epoch erasure with in-place zeroization of dropped ancestor secrets.
pub struct PuncturableGgmTree {
    depth: u8,
    nodes: Vec<GgmNode>,
}

fn ggm_bit(index: u32, depth: u8, level: u8) -> u8 {
    ((index >> (depth - 1 - level)) & 1) as u8
}

fn ggm_mask(depth: u8, bits: u8) -> u32 {
    if bits == 0 {
        0
    } else {
        let shift = depth - bits;
        ((1u64 << depth) - (1u64 << shift)) as u32
    }
}

fn ggm_agree(a: u32, b: u32, depth: u8, bits: u8) -> bool {
    let m = ggm_mask(depth, bits);
    (a & m) == (b & m)
}

fn ggm_children(value: &[u8; 32]) -> [Zeroizing<[u8; 32]>; 2] {
    let mut both = Zeroizing::new([0u8; 64]);
    shake256(&[b"wallet-authority/wots-ggm/v1", value], &mut *both);
    [0, 32].map(|at| {
        let mut out = Zeroizing::new([0u8; 32]);
        out.copy_from_slice(&both[at..at + 32]);
        out
    })
}

fn ggm_child(value: &[u8; 32], b: u8) -> Zeroizing<[u8; 32]> {
    let [zero, one] = ggm_children(value);
    if b == 0 { zero } else { one }
}

impl PuncturableGgmTree {
    pub fn from_secret(secret: Zeroizing<[u8; 32]>, leaf_count: u32) -> Result<Self, Refusal> {
        if leaf_count == 0 || leaf_count > (1 << 30) {
            return Err(Refusal::Voucher("invalid GGM leaf count"));
        }
        let depth = (u32::BITS - (leaf_count.max(2) - 1).leading_zeros()) as u8;
        Ok(Self {
            depth,
            nodes: vec![GgmNode {
                bits: 0,
                prefix: 0,
                value: secret,
            }],
        })
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    pub fn covers(&self, index: u32) -> bool {
        (index as u64) < (1u64 << self.depth)
            && self.nodes.iter().any(|n| n.bits <= self.depth && ggm_agree(n.prefix, index, self.depth, n.bits))
    }

    pub fn derive_leaf(&self, index: u32) -> Result<Zeroizing<[u8; 32]>, Refusal> {
        if (index as u64) >= (1u64 << self.depth) {
            return Err(Refusal::Voucher("GGM index out of range"));
        }
        let node = self
            .nodes
            .iter()
            .find(|n| n.bits <= self.depth && ggm_agree(n.prefix, index, self.depth, n.bits))
            .ok_or(Refusal::Latch("GGM slot already punctured".into()))?;
        let mut cur = Zeroizing::new(*node.value);
        for lvl in node.bits..self.depth {
            cur = ggm_child(&cur, ggm_bit(index, self.depth, lvl));
        }
        Ok(cur)
    }

    /// Puncture `index`, keeping only co-path siblings and dropping the ancestor buffer in place
    /// so `Zeroizing` wipes the secret ancestor values before memory is freed.
    pub fn puncture(&mut self, index: u32) {
        if (index as u64) >= (1u64 << self.depth) {
            return;
        }
        let depth = self.depth;
        let ancestor = |n: &GgmNode| n.bits <= depth && ggm_agree(n.prefix, index, depth, n.bits);
        let ancestors = self.nodes.iter().filter(|n| ancestor(n)).count();
        let mut out = Vec::with_capacity(self.nodes.len() + ancestors * (depth as usize));
        for node in &self.nodes {
            if ancestor(node) {
                let mut v = node.value.clone();
                for lvl in node.bits..depth {
                    let b = ggm_bit(index, depth, lvl);
                    let flip_bit = 1u32 << (depth - 1 - lvl);
                    let sibling_prefix = (index & ggm_mask(depth, lvl + 1)) ^ flip_bit;
                    out.push(GgmNode {
                        bits: lvl + 1,
                        prefix: sibling_prefix,
                        value: ggm_child(&v, 1 - b),
                    });
                    v = ggm_child(&v, b);
                }
            } else {
                out.push(GgmNode {
                    bits: node.bits,
                    prefix: node.prefix,
                    value: node.value.clone(),
                });
            }
        }
        self.nodes = out;
    }

    /// Erase the entire remaining epoch frontier in place (`close_epoch` forward security).
    pub fn erase_all(&mut self) {
        self.nodes = Vec::new();
    }

    fn export(&self) -> Zeroizing<Vec<u8>> {
        let mut out = Zeroizing::new(Vec::with_capacity(5 + self.nodes.len() * GGM_NODE_BYTES));
        out.push(self.depth);
        out.extend_from_slice(&(self.nodes.len() as u32).to_le_bytes());
        for n in &self.nodes {
            out.push(n.bits);
            out.extend_from_slice(&n.prefix.to_le_bytes());
            out.extend_from_slice(&*n.value);
        }
        out
    }

    fn import(mut data: &[u8]) -> Result<Self, Refusal> {
        let bad = || Refusal::Latch("corrupt GGM frontier".into());
        let [depth] = take(&mut data).ok_or_else(bad)?;
        if !(1..=30).contains(&depth) {
            return Err(bad());
        }
        let count = u32::from_le_bytes(take(&mut data).ok_or_else(bad)?) as usize;
        if data.len() != count * GGM_NODE_BYTES {
            return Err(bad());
        }
        let mut nodes = Vec::with_capacity(count);
        for chunk in data.chunks_exact(GGM_NODE_BYTES) {
            let bits = chunk[0];
            let prefix = u32::from_le_bytes(chunk[1..5].try_into().expect("four bytes"));
            if bits > depth || (prefix & !ggm_mask(depth, bits)) != 0 {
                return Err(bad());
            }
            let mut value = Zeroizing::new([0u8; 32]);
            value.copy_from_slice(&chunk[5..37]);
            nodes.push(GgmNode { bits, prefix, value });
        }
        Ok(Self { depth, nodes })
    }
}

const CLOSED_EPOCH_SENTINEL: u64 = u64::MAX - 1;

/// One validator's setup-free durable-puncture WOTS+C epoch signer (`Rule P`), backed by
/// [`FsBeltWal`] and an AEAD-sealed GGM frontier whose ciphertext digest is bound in the WAL.
pub struct PuncturableWotsSeat {
    root: EpochRoot,
    leaves: Vec<Hash>,
    tree: MerkleTree,
    ggm: PuncturableGgmTree,
    wal: FsBeltWal,
    frontier_path: PathBuf,
    frontier_key: Zeroizing<[u8; 32]>,
    closed: bool,
}

impl PuncturableWotsSeat {
    fn derive_subkeys(wal_key: &[u8; 32]) -> ([u8; 32], Zeroizing<[u8; 32]>) {
        let mut belt_key = [0u8; 32];
        let mut f_key = Zeroizing::new([0u8; 32]);
        shake256(&[b"wallet-authority/wots-seat-belt/v1", wal_key], &mut belt_key);
        shake256(&[b"wallet-authority/wots-seat-aead/v1", wal_key], &mut *f_key);
        (belt_key, f_key)
    }

    fn frontier_file_for(wal_path: &Path) -> PathBuf {
        let mut os = wal_path.as_os_str().to_os_string();
        os.push(".ggm");
        PathBuf::from(os)
    }

    fn frontier_aad(root: &EpochRoot, generation: u64) -> [u8; 64] {
        let mut aad = [0u8; 64];
        aad[..56].copy_from_slice(&root.encode().expect("validated root"));
        aad[56..64].copy_from_slice(&generation.to_le_bytes());
        aad
    }

    fn next_frontier_file_for(frontier_path: &Path) -> PathBuf {
        let mut os = frontier_path.as_os_str().to_os_string();
        os.push(".next");
        PathBuf::from(os)
    }

    /// A nonce that is a function of the key and of all that is sealed: two different frontiers never share
    /// one, whatever was written and not taken by the log before.
    fn frontier_nonce(frontier_key: &[u8; 32], aad: &[u8], plain: &[u8]) -> [u8; 12] {
        let mut nonce = [0u8; 12];
        shake256(&[b"wallet-authority/wots-ggm-siv/v1", frontier_key, aad, plain], &mut nonce);
        nonce
    }

    /// Seal `ggm` for `generation` and write it to `target`, synced. The file is the nonce and the ciphertext;
    /// what is returned is its digest, which the log binds.
    fn seal_and_write_frontier(
        target: &Path,
        frontier_key: &[u8; 32],
        root: &EpochRoot,
        generation: u64,
        ggm: &PuncturableGgmTree,
    ) -> Result<Hash, Refusal> {
        let plain = ggm.export();
        let aad = Self::frontier_aad(root, generation);
        let nonce = Self::frontier_nonce(frontier_key, &aad, &plain);
        let mut buf = plain.to_vec();
        let cipher = ChaCha20Poly1305::new(Key::from_slice(frontier_key));
        cipher
            .encrypt_in_place(Nonce::from_slice(&nonce), &aad, &mut buf)
            .map_err(|_| Refusal::Latch("frontier encryption failed".into()))?;
        let file = [&nonce[..], &buf[..]].concat();

        let mut tmp_os = target.as_os_str().to_os_string();
        tmp_os.push(".tmp");
        let tmp_path = PathBuf::from(tmp_os);
        {
            let mut f = OpenOptions::new()
                .write(true)
                .create(true)
                .truncate(true)
                .open(&tmp_path)
                .map_err(|e| Refusal::Latch(e.to_string()))?;
            f.write_all(&file).map_err(|e| Refusal::Latch(e.to_string()))?;
            f.sync_all().map_err(|e| Refusal::Latch(e.to_string()))?;
        }
        Self::install_frontier(&tmp_path, target)?;
        Ok(keccak(&[b"wallet-authority/wots-frontier-digest/v1", &file]))
    }

    /// Put `from` in the place of `to`, and sync the directory.
    fn install_frontier(from: &Path, to: &Path) -> Result<(), Refusal> {
        fs::rename(from, to).map_err(|e| Refusal::Latch(e.to_string()))?;
        if let Some(parent) = to.parent()
            && !parent.as_os_str().is_empty()
            && let Ok(dir) = fs::File::open(parent)
        {
            let _ = dir.sync_all();
        }
        Ok(())
    }

    fn read_and_open_frontier(
        frontier_path: &Path,
        frontier_key: &[u8; 32],
        root: &EpochRoot,
        generation: u64,
        expected_digest: &Hash,
    ) -> Result<PuncturableGgmTree, Refusal> {
        let raw = fs::read(frontier_path).map_err(|e| Refusal::Latch(e.to_string()))?;
        let got_digest = keccak(&[b"wallet-authority/wots-frontier-digest/v1", &raw]);
        if !ct_eq_bytes(&got_digest, expected_digest) {
            return Err(Refusal::Latch("GGM frontier file rolled back or tampered".into()));
        }
        let (nonce, sealed) = raw.split_at_checked(12).ok_or(Refusal::Latch("GGM frontier file too short".into()))?;
        let mut buf = Zeroizing::new(sealed.to_vec());
        let cipher = ChaCha20Poly1305::new(Key::from_slice(frontier_key));
        let aad = Self::frontier_aad(root, generation);
        cipher
            .decrypt_in_place(Nonce::from_slice(nonce), &aad, &mut *buf)
            .map_err(|_| Refusal::Latch("GGM frontier authentication failed".into()))?;
        PuncturableGgmTree::import(&buf)
    }

    /// The punctured frontier becomes durable in three steps, and the log's record is the one that counts.
    /// The new frontier is written beside the old one; the log binds its digest and the slot; then it takes
    /// the old one's place. A stop before the log's record leaves the old frontier and an unused slot; a stop
    /// after it is finished by [`Self::open`]. No signature exists before all three are done.
    fn commit_frontier(&mut self, epoch: u64, msg_digest: Hash) -> Result<(), Refusal> {
        let next_gen = self.wal.checkpoint().generation.checked_add(1).ok_or(Refusal::Overflow)?;
        let next_path = Self::next_frontier_file_for(&self.frontier_path);
        let frontier_digest = Self::seal_and_write_frontier(&next_path, &self.frontier_key, &self.root, next_gen, &self.ggm)?;
        let latched = BeltLatchState::latched(BeltLatchRecord {
            epoch,
            msg_digest,
            retry_salt: frontier_digest,
        })
        .ok_or(Refusal::Latch("the last WOTS slot".into()))?;
        self.wal.sync_persist(&latched).map_err(|e| Refusal::Latch(format!("{e:?}")))?;
        Self::install_frontier(&next_path, &self.frontier_path)
    }

    /// Provision a new [`PuncturableWotsSeat`] at `wal_path` from `master_secret`.
    #[allow(clippy::too_many_arguments)]
    pub fn create(
        wal_path: impl Into<PathBuf>,
        wal_key: [u8; 32],
        master_secret: Zeroizing<[u8; 32]>,
        chain_id: u64,
        epoch: u64,
        seat: u32,
        slots: u32,
        w: Winternitz,
    ) -> Result<Self, Refusal> {
        if slots == 0 || slots >= SLOTS_MASK {
            return Err(Refusal::Voucher("invalid WOTS epoch slots"));
        }
        let wal_path = wal_path.into();
        let frontier_path = Self::frontier_file_for(&wal_path);
        if frontier_path.exists() {
            return Err(Refusal::Latch("GGM frontier file already exists".into()));
        }
        let leaf_count = slots + 1;
        let ggm = PuncturableGgmTree::from_secret(master_secret, leaf_count)?;
        let mut leaves = Vec::with_capacity(leaf_count as usize);
        for idx in 0..slots {
            let leaf_sec = ggm.derive_leaf(idx)?;
            let holder = wots_key_from_ggm_leaf(&leaf_sec, seat, chain_id, epoch, idx as u64, WotsPositionKind::Decided, w).holder();
            leaves.push(wots_leaf_commit(seat, chain_id, epoch, idx as u64, WotsPositionKind::Decided, &holder));
        }
        {
            let leaf_sec = ggm.derive_leaf(slots)?;
            let holder = wots_key_from_ggm_leaf(&leaf_sec, seat, chain_id, epoch, HANDOVER_HEIGHT, WotsPositionKind::Handover, w).holder();
            leaves.push(wots_leaf_commit(seat, chain_id, epoch, HANDOVER_HEIGHT, WotsPositionKind::Handover, &holder));
        }
        let tree = MerkleTree::new(leaves.clone()).ok_or(Refusal::Voucher("empty WOTS Merkle tree"))?;
        let root = EpochRoot {
            chain_id,
            epoch,
            seat,
            slots,
            w,
            root: tree.root(),
        };

        let (belt_key, frontier_key) = Self::derive_subkeys(&wal_key);
        let wal = FsBeltWal::provision_genesis(&wal_path, belt_key).map_err(|e| Refusal::Latch(e.to_string()))?;
        let _ = Self::seal_and_write_frontier(&frontier_path, &frontier_key, &root, wal.checkpoint().generation, &ggm)?;
        Ok(Self {
            root,
            leaves,
            tree,
            ggm,
            wal,
            frontier_path,
            frontier_key,
            closed: false,
        })
    }

    /// Reopen an existing [`PuncturableWotsSeat`] from `wal_path` and public `(root, leaves)`,
    /// enforcing `floor` (`LedgerCheckpoint`) and verifying the GGM frontier against `FsBeltWal`.
    pub fn open(
        wal_path: impl Into<PathBuf>,
        wal_key: [u8; 32],
        floor: LedgerCheckpoint,
        root: EpochRoot,
        leaves: Vec<Hash>,
    ) -> Result<Self, Refusal> {
        if leaves.len() != root.leaf_count() as usize {
            return Err(Refusal::Voucher("WOTS leaves count mismatch"));
        }
        let tree = MerkleTree::new(leaves.clone()).ok_or(Refusal::Voucher("empty WOTS Merkle tree"))?;
        if tree.root() != root.root {
            return Err(Refusal::Voucher("WOTS leaves do not match EpochRoot"));
        }
        let wal_path = wal_path.into();
        let frontier_path = Self::frontier_file_for(&wal_path);
        let (belt_key, frontier_key) = Self::derive_subkeys(&wal_key);
        let wal = FsBeltWal::open_existing_at_least(&wal_path, belt_key, floor).map_err(|e| Refusal::Latch(e.to_string()))?;
        let state = wal.load().map_err(|e| Refusal::Latch(format!("{e:?}")))?;
        let generation = wal.checkpoint().generation;

        let next_path = Self::next_frontier_file_for(&frontier_path);
        let ggm = if state.has_in_flight {
            match Self::read_and_open_frontier(&frontier_path, &frontier_key, &root, generation, &state.record.retry_salt) {
                Ok(ggm) => ggm,
                // The log took a frontier that had not yet replaced the old file: finish the replacement.
                Err(_) => {
                    let ggm = Self::read_and_open_frontier(&next_path, &frontier_key, &root, generation, &state.record.retry_salt)?;
                    Self::install_frontier(&next_path, &frontier_path)?;
                    ggm
                }
            }
        } else {
            if generation != 1 || state.next_epoch != 0 {
                return Err(Refusal::Latch("unexpected unlatched WOTS WAL state".into()));
            }
            let raw = fs::read(&frontier_path).map_err(|e| Refusal::Latch(e.to_string()))?;
            let digest = keccak(&[b"wallet-authority/wots-frontier-digest/v1", &raw]);
            Self::read_and_open_frontier(&frontier_path, &frontier_key, &root, 1, &digest)?
        };
        let closed = state.has_in_flight && state.record.epoch == CLOSED_EPOCH_SENTINEL;
        if closed && ggm.node_count() != 0 {
            return Err(Refusal::Latch("closed WOTS epoch still holds GGM nodes".into()));
        }
        for punctured_slot in 0..state.next_epoch.min(root.slots as u64) {
            if ggm.covers(punctured_slot as u32) {
                return Err(Refusal::Latch("GGM frontier covers an already-latched slot".into()));
            }
        }
        Ok(Self {
            root,
            leaves,
            tree,
            ggm,
            wal,
            frontier_path,
            frontier_key,
            closed,
        })
    }

    pub fn epoch_root(&self) -> EpochRoot {
        self.root
    }

    pub fn leaves(&self) -> &[Hash] {
        &self.leaves
    }

    pub fn checkpoint(&self) -> LedgerCheckpoint {
        self.wal.checkpoint()
    }

    pub fn holds_slot(&self, slot: u64) -> bool {
        !self.closed && slot < self.root.slots as u64 && self.ggm.covers(slot as u32)
    }

    pub fn holds_any_secret(&self) -> bool {
        self.ggm.node_count() > 0
    }

    /// Sign `payload` at `slot` under `Rule P`: derive the one leaf key, puncture `slot` in the GGM tree,
    /// and make the punctured frontier durable ([`Self::commit_frontier`]) before the signature exists.
    pub fn sign_slot(&mut self, slot: u64, payload: &[u8]) -> Result<WotsOutcomeShare, Refusal> {
        if self.closed {
            return Err(Refusal::Latch("WOTS epoch is closed".into()));
        }
        if slot >= self.root.slots as u64 {
            return Err(Refusal::Voucher("WOTS slot past epoch capacity"));
        }
        let state = self.wal.load().map_err(|e| Refusal::Latch(format!("{e:?}")))?;
        if slot < state.next_epoch {
            return Err(Refusal::Latch("WOTS slot already used or skipped".into()));
        }

        let idx = slot as u32;
        let leaf_secret = self.ggm.derive_leaf(idx)?;
        let key = wots_key_from_ggm_leaf(
            &leaf_secret,
            self.root.seat,
            self.root.chain_id,
            self.root.epoch,
            slot,
            WotsPositionKind::Decided,
            self.root.w,
        );
        drop(leaf_secret);

        // Puncture every slot from state.next_epoch..=slot so monotonic WAL advancement matches physical erasure.
        for s in state.next_epoch..=slot {
            self.ggm.puncture(s as u32);
        }
        let digest = wots_outcome_digest(self.root.chain_id, self.root.epoch, slot, payload);
        self.commit_frontier(slot, digest)?;

        let signature = key.sign(&digest);
        let path = self.tree.path(idx).ok_or(Refusal::Voucher("missing WOTS Merkle path"))?;
        Ok(WotsOutcomeShare {
            seat: self.root.seat,
            slot,
            kind: WotsPositionKind::Decided,
            digest,
            signature,
            path,
        })
    }

    /// Sign the handover to `next_roster_digest`, erasing and zeroizing the ENTIRE remaining GGM
    /// epoch frontier in RAM and on disk (`FsBeltWal`) BEFORE emitting the handover signature.
    pub fn close_epoch(&mut self, next_roster_digest: &Hash) -> Result<WotsOutcomeShare, Refusal> {
        if self.closed {
            return Err(Refusal::Latch("WOTS epoch already closed".into()));
        }
        let state = self.wal.load().map_err(|e| Refusal::Latch(format!("{e:?}")))?;
        if state.next_epoch > CLOSED_EPOCH_SENTINEL {
            return Err(Refusal::Latch("WOTS epoch already closed".into()));
        }
        let leaf_secret = self.ggm.derive_leaf(self.root.slots)?;
        let key = wots_key_from_ggm_leaf(
            &leaf_secret,
            self.root.seat,
            self.root.chain_id,
            self.root.epoch,
            HANDOVER_HEIGHT,
            WotsPositionKind::Handover,
            self.root.w,
        );
        drop(leaf_secret);

        self.ggm.erase_all();
        self.closed = true;
        let digest = wots_handover_digest(self.root.chain_id, self.root.epoch, next_roster_digest);
        self.commit_frontier(CLOSED_EPOCH_SENTINEL, digest)?;

        let signature = key.sign(&digest);
        let path = self.tree.path(self.root.slots).ok_or(Refusal::Voucher("missing handover Merkle path"))?;
        Ok(WotsOutcomeShare {
            seat: self.root.seat,
            slot: HANDOVER_HEIGHT,
            kind: WotsPositionKind::Handover,
            digest,
            signature,
            path,
        })
    }

    /// Model a Byzantine validator that illegally cloned its unpunctured `master_secret` before signing.
    /// Honest callers never invoke this; [`DoubleSignEvidence`] convicts the resulting equivocation.
    #[cfg(test)]
    fn corrupt_forge_from_secret(
        root: &EpochRoot,
        leaves: &[Hash],
        unpunctured_secret: Zeroizing<[u8; 32]>,
        slot: u64,
        payload: &[u8],
    ) -> Result<WotsOutcomeShare, Refusal> {
        if slot >= root.slots as u64 {
            return Err(Refusal::Voucher("WOTS slot out of range"));
        }
        let tree = MerkleTree::new(leaves.to_vec()).ok_or(Refusal::Voucher("empty WOTS Merkle tree"))?;
        let ggm = PuncturableGgmTree::from_secret(unpunctured_secret, root.leaf_count())?;
        let leaf_secret = ggm.derive_leaf(slot as u32)?;
        let key = wots_key_from_ggm_leaf(
            &leaf_secret,
            root.seat,
            root.chain_id,
            root.epoch,
            slot,
            WotsPositionKind::Decided,
            root.w,
        );
        let digest = wots_outcome_digest(root.chain_id, root.epoch, slot, payload);
        let signature = key.sign(&digest);
        let path = tree.path(slot as u32).ok_or(Refusal::Voucher("missing WOTS Merkle path"))?;
        Ok(WotsOutcomeShare {
            seat: root.seat,
            slot,
            kind: WotsPositionKind::Decided,
            digest,
            signature,
            path,
        })
    }
}

impl VoucherMember {
    /// Check a turn, latch `lock.turn` in the member's turn log, puncture the turn's slot in `wots_seat`,
    /// and emit a Regime B [`PartialVoucher<WotsOutcomeShare>`].
    ///
    /// The seat's slots are the turns from `first_turn` on: slot `lock.turn - first_turn`. The roster of an
    /// epoch names `first_turn` beside the seats' roots, so a later epoch signs later turns with small trees.
    pub fn share_wots(
        &mut self,
        keys: &DeviceKeys,
        e: &Envelope,
        proven: &Proven,
        lock: &Lock,
        wots_seat: &mut PuncturableWotsSeat,
        first_turn: u64,
    ) -> Result<PartialVoucher<WotsOutcomeShare>, Refusal> {
        let checked = self.check(keys, e, proven, lock.expires)?;
        if checked.lock != *lock {
            return Err(Refusal::Voucher("not the lock of this turn"));
        }
        self.share_wots_checked(checked, wots_seat, first_turn)
    }

    /// The same for a turn this member has checked, a ticket's included.
    pub fn share_wots_checked(
        &mut self,
        checked: Checked,
        wots_seat: &mut PuncturableWotsSeat,
        first_turn: u64,
    ) -> Result<PartialVoucher<WotsOutcomeShare>, Refusal> {
        if wots_seat.epoch_root().seat != self.index as u32 {
            return Err(Refusal::Voucher("WOTS seat index mismatch"));
        }
        let Checked { lock, message, next } = checked;
        if lock.turn != self.state.turns {
            return Err(Refusal::Voucher("checked against another state of the wallet"));
        }
        let slot = lock.turn.checked_sub(first_turn).ok_or(Refusal::Voucher("a turn before this epoch's first"))?;
        let lock_digest = lock.digest();
        latch(&mut self.log, Some(lock.turn), &lock_digest)?;
        let share = wots_seat.sign_slot(slot, &message)?;
        self.state = next;
        Ok(PartialVoucher {
            member: self.index,
            lock: lock_digest,
            share,
        })
    }
}

/// Regime B [`ThresholdScheme`]: setup-free durable-puncture WOTS+C quorum signatures under
/// 56-byte per-seat [`EpochRoot`]s (`w in {16, 256}`).
#[derive(Clone, Debug)]
pub struct PuncturableWotsQuorum {
    pub roots: Vec<EpochRoot>,
    pub need: u8,
}

impl PuncturableWotsQuorum {
    pub fn new(roots: Vec<EpochRoot>, need: u8) -> Result<Self, Refusal> {
        if roots.is_empty() || roots.len() > u8::MAX as usize || need == 0 || need as usize > roots.len() {
            return Err(Refusal::Voucher("invalid WOTS quorum roster"));
        }
        let first = &roots[0];
        if roots.iter().enumerate().any(|(i, r)| {
            r.seat as usize != i || r.chain_id != first.chain_id || r.epoch != first.epoch || r.w != first.w || r.slots == 0
        }) {
            return Err(Refusal::Voucher("WOTS EpochRoots must share chain_id, epoch, w and sequential seats"));
        }
        Ok(Self { roots, need })
    }
}

impl ThresholdScheme for PuncturableWotsQuorum {
    type Share = WotsOutcomeShare;
    type Signature = WotsQuorumSignature;

    fn members(&self) -> u8 {
        self.roots.len() as u8
    }

    fn need(&self) -> u8 {
        self.need
    }

    fn check_share(&self, member: u8, message: &[u8], share: &WotsOutcomeShare) -> bool {
        let Some(root) = self.roots.get(member as usize) else {
            return false;
        };
        if share.seat != member as u32 {
            return false;
        }
        share.verify_payload(root, share.slot, message)
    }

    fn combine(&self, message: &[u8], shares: &[(u8, WotsOutcomeShare)]) -> Option<WotsQuorumSignature> {
        if self.roots.is_empty() || self.need == 0 {
            return None;
        }
        let mut by_slot: BTreeMap<u64, Vec<WotsOutcomeShare>> = BTreeMap::new();
        let mut seen: BTreeSet<(u64, u8)> = BTreeSet::new();
        for (member, sh) in shares {
            if !seen.insert((sh.slot, *member)) {
                continue;
            }
            if self.check_share(*member, message, sh) {
                by_slot.entry(sh.slot).or_default().push(sh.clone());
            }
        }
        let first = &self.roots[0];
        for (slot, mut valid) in by_slot {
            if valid.len() >= self.need as usize {
                valid.sort_by_key(|s| s.seat);
                valid.truncate(self.need as usize);
                let sig = WotsQuorumSignature {
                    chain_id: first.chain_id,
                    epoch: first.epoch,
                    slot,
                    w: first.w,
                    shares: valid,
                };
                if self.verify(message, &sig) {
                    return Some(sig);
                }
            }
        }
        None
    }

    fn verify(&self, message: &[u8], signature: &WotsQuorumSignature) -> bool {
        if self.roots.is_empty() || self.need == 0 || signature.shares.len() < self.need as usize {
            return false;
        }
        let first = &self.roots[0];
        if signature.chain_id != first.chain_id || signature.epoch != first.epoch || signature.w != first.w {
            return false;
        }
        if signature.shares.windows(2).any(|w| w[0].seat >= w[1].seat) {
            return false;
        }
        signature.shares.iter().all(|sh| {
            sh.slot == signature.slot
                && (sh.seat as usize) < self.roots.len()
                && sh.verify_payload(&self.roots[sh.seat as usize], signature.slot, message)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    fn test_seed(tag: &[u8], idx: u64) -> Hash {
        keccak(&[b"wallet-authority/pq-threshold-test", tag, &idx.to_le_bytes()])
    }

    /// `[B_0; B_1]` has full row rank in every NTT slot: no combination of a seat's public commitment is a
    /// function of its share alone. With `MR <= K0 + L` there is a left kernel, and this fails.
    #[test]
    fn a_seat_commitment_gives_no_linear_equation_on_its_share() {
        let m = PublicMatrices::expand(&test_seed(b"rank", 0));
        for slot in 0..D {
            let mut rows: Vec<Vec<u32>> =
                m.b0_hat.iter().chain(m.b1_hat.iter()).map(|row| row.iter().map(|p| p[slot]).collect()).collect();
            let mut rank = 0;
            for col in 0..MR {
                let Some(pivot) = (rank..rows.len()).find(|&r| rows[r][col] != 0) else {
                    continue;
                };
                rows.swap(rank, pivot);
                let pivot_row = rows[rank].clone();
                let inv = ZQ.inv_public(pivot_row[col]);
                for (r, row) in rows.iter_mut().enumerate() {
                    if r != rank && row[col] != 0 {
                        let f = ZQ.mul(row[col], inv);
                        for (x, &y) in row.iter_mut().zip(&pivot_row) {
                            *x = ZQ.sub(*x, ZQ.mul(f, y));
                        }
                    }
                }
                rank += 1;
                if rank == rows.len() {
                    break;
                }
            }
            assert_eq!(rank, K0 + L, "NTT slot {slot}");
        }
    }

    #[test]
    fn regime_a_lattice_9256_bytes_fast_verify_and_bdlop_blame() {
        let n = 7usize;
        let need = 5usize; // 2 * need > n
        let dealers: Vec<Seat> = (0..5).collect();
        let (committee, keys) =
            deal_lattice_committee(n, need, &dealers, test_seed(b"rho", 1), &test_seed(b"ceremony", 1)).unwrap();
        let (pool_pub, pool_shares) = deal_lattice_pool(&committee, 0, &test_seed(b"pool", 0));

        assert_eq!(committee.vk.encode().len(), LatticeVerifyKey::WIRE_LEN);
        assert_eq!(LatticeVerifyKey::WIRE_LEN, 5_416);

        let scheme = LatticePoolThreshold::new(committee.clone(), [pool_pub.clone()]).unwrap();
        let mut signers: Vec<LatticeSeatSigner> = keys
            .into_iter()
            .zip(pool_shares)
            .map(|(k, ps)| LatticeSeatSigner::new(k, committee.vk_digest, [ps]).unwrap())
            .collect();

        let msg = b"cross-chain voucher release";
        let mut candidates = Vec::new();
        // Seat 0 tampers z_share, seat 1 tampers c_tilde, seats 2..7 (5 = need honest seats) sign honestly.
        for (i, s) in signers.iter_mut().enumerate() {
            let mut sh = s.consume_and_sign(&pool_pub, msg).unwrap();
            assert_eq!(sh.encode().unwrap().len(), LatticeShare::WIRE_LEN);
            if i == 0 {
                sh.z_share[0][0] = (sh.z_share[0][0] + 1) % Q;
            } else if i == 1 {
                sh.c_tilde[0] ^= 0x80;
            }
            candidates.push((i as u8, sh));
        }

        assert!(!scheme.check_share(0, msg, &candidates[0].1));
        assert!(!scheme.check_share(1, msg, &candidates[1].1));
        assert!(scheme.check_share(2, msg, &candidates[2].1));

        let blame0 = scheme.blame_bad_share(0, msg, &candidates[0].1).unwrap();
        assert_eq!(blame0.reason, BlameReason::AnchorShareMismatch);
        assert!(blame0.verify(&committee, &pool_pub, msg));

        let blame1 = scheme.blame_bad_share(1, msg, &candidates[1].1).unwrap();
        assert_eq!(blame1.reason, BlameReason::WrongChallenge);
        assert!(blame1.verify(&committee, &pool_pub, msg));

        // Honest shares never verify as blame.
        assert!(scheme.blame_bad_share(2, msg, &candidates[2].1).is_none());

        let sig = scheme.combine(msg, &candidates).expect("5 honest shares combine");
        let wire = sig.encode().unwrap();
        assert_eq!(wire.len(), 9_256);
        let decoded = LatticeSignature::decode(&wire).unwrap();

        let t0 = Instant::now();
        for _ in 0..20 {
            assert!(scheme.verify(msg, &decoded));
        }
        let avg = t0.elapsed() / 20;
        assert!(verify_lattice_signature(&committee.vk, msg, &decoded));
        assert!(!scheme.verify(b"other message", &decoded));
        println!("Regime A LatticePoolThreshold verify avg: {avg:?}");
    }

    #[test]
    fn regime_a_fork_recovery_demonstrated_and_blocked_by_pool_latch() {
        let n = 4usize;
        let need = 3usize;
        let dealers: Vec<Seat> = (0..3).collect();
        let (committee, keys) =
            deal_lattice_committee(n, need, &dealers, test_seed(b"rho", 2), &test_seed(b"ceremony", 2)).unwrap();
        let (pool_pub, pool_shares) = deal_lattice_pool(&committee, 7, &test_seed(b"pool", 7));
        let signers: Vec<LatticeSeatSigner> = keys
            .into_iter()
            .zip(pool_shares)
            .map(|(k, ps)| LatticeSeatSigner::new(k, committee.vk_digest, [ps]).unwrap())
            .collect();

        let msg_a = b"fork branch A";
        let msg_b = b"fork branch B";
        let parts_a: Vec<LatticeShare> = (0..3).map(|i| signers[i].sign_unprotected_for_fork_test(&pool_pub, msg_a).unwrap()).collect();
        let parts_b: Vec<LatticeShare> = (1..4).map(|i| signers[i].sign_unprotected_for_fork_test(&pool_pub, msg_b).unwrap()).collect();
        let sig_a = combine_lattice_partials(&committee, &pool_pub, msg_a, &parts_a).0.unwrap();
        let sig_b = combine_lattice_partials(&committee, &pool_pub, msg_b, &parts_b).0.unwrap();

        let (s_rec, e_rec) = recover_secret_from_pool_fork(&committee.vk, &sig_a, &sig_b).unwrap();
        let forged = forge_with_recovered_secret(&committee.vk, &s_rec, &e_rec, 99, b"drain treasury", &test_seed(b"forge", 1)).unwrap();
        assert!(verify_lattice_signature(&committee.vk, b"drain treasury", &forged));

        // Now verify FsBeltWal pool latch refuses a second Lock digest on pool 7 even across restarts.
        let dir = tempfile::tempdir().unwrap();
        let pool_path = dir.path().join("pool.wal");
        let mut wal = FsBeltWal::provision_genesis(&pool_path, [0x42; 32]).unwrap();
        let lock_a = [0xAA; 50];
        let lock_b = [0xBB; 50];
        let bind_a = pool_latch_digest(&committee.vk_digest, 7, &lock_a);
        let bind_b = pool_latch_digest(&committee.vk_digest, 7, &lock_b);
        latch_pool_locked(&mut wal, 7, &bind_a).unwrap();
        // Idempotent retry on exact same lock_a succeeds:
        latch_pool_locked(&mut wal, 7, &bind_a).unwrap();
        // Conflicting lock_b on pool 7 is refused:
        assert!(latch_pool_locked(&mut wal, 7, &bind_b).is_err());
        assert!(latch_pool_spent(&mut wal, 7, &bind_b, true).is_err());
        // Spending lock_a succeeds once and refuses any second spend:
        latch_pool_spent(&mut wal, 7, &bind_a, true).unwrap();
        assert!(latch_pool_spent(&mut wal, 7, &bind_a, false).is_err());
    }

    /// A seat stopped between the log's record and the replacement of its frontier file comes back. One whose
    /// frontier is an older file, with nothing beside it, does not: that file still has the slot's key.
    #[test]
    fn wots_signing_keeps_the_first_salt_and_digit_order() {
        let msg = [0x45; 32];
        for w in [Winternitz::W16, Winternitz::W256] {
            let key = WotsOneTimeKey::with_parameter(Zeroizing::new([0x23; 32]), w);
            let holder = key.holder();
            let (salt, digits) = (0u64..).find_map(|salt| {
                let mut hash = [0u8; 24];
                shake256(&[b"pqtr/v2/ots-digest", &key.public, &salt.to_le_bytes(), &msg], &mut hash);
                let d: Vec<u8> = match w {
                    Winternitz::W16 => hash.iter().flat_map(|b| [b & 15, b >> 4]).collect(),
                    Winternitz::W256 => hash.to_vec(),
                };
                (wots_sum(&d) == w.sum()).then_some((salt, d))
            }).unwrap();
            let expected = WotsSignature {
                w, salt, public: key.public,
                chains: digits.iter().enumerate().map(|(i, &d)| wots_walk(&key.public, i, 0, d, &key.secret(i))).collect(),
            };
            let sig = key.sign(&msg);
            assert_eq!(sig.encode(), expected.encode());
            assert_eq!(sig.holder_for(&msg), Some(holder));
            assert_eq!(WotsSignature::read_with(&mut sig.encode().as_slice(), w), Some(sig));
        }
    }

    #[test]
    fn a_wots_seat_survives_a_stop_at_each_point_of_a_puncture() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("seat.wal");
        let frontier = PuncturableWotsSeat::frontier_file_for(&path);
        let next = PuncturableWotsSeat::next_frontier_file_for(&frontier);
        let secret = Zeroizing::new(test_seed(b"stop", 0));
        let mut seat = PuncturableWotsSeat::create(&path, [7; 32], secret, 1, 9, 0, 8, Winternitz::W256).unwrap();
        let (root, leaves) = (seat.epoch_root(), seat.leaves().to_vec());
        let old = fs::read(&frontier).unwrap();
        seat.sign_slot(0, b"first").unwrap();
        let floor = seat.checkpoint();
        drop(seat);
        let new = fs::read(&frontier).unwrap();
        assert_ne!(old, new);

        // Stopped after the log's record, before the new frontier took the old one's place.
        fs::write(&next, &new).unwrap();
        fs::write(&frontier, &old).unwrap();
        let mut seat = PuncturableWotsSeat::open(&path, [7; 32], floor, root, leaves.clone()).unwrap();
        assert_eq!(fs::read(&frontier).unwrap(), new);
        assert!(!seat.holds_slot(0) && seat.holds_slot(1));

        // Stopped before the log's record: a frontier written beside the old one and never recorded is not used.
        fs::write(&next, b"a frontier written and never recorded").unwrap();
        seat.sign_slot(1, b"second").unwrap();
        let floor = seat.checkpoint();
        drop(seat);
        let newest = fs::read(&frontier).unwrap();
        let seat = PuncturableWotsSeat::open(&path, [7; 32], floor, root, leaves.clone()).unwrap();
        assert!(!seat.holds_slot(1) && seat.holds_slot(2));
        drop(seat);

        // The older frontier in place and nothing beside it.
        fs::write(&frontier, &new).unwrap();
        assert!(PuncturableWotsSeat::open(&path, [7; 32], floor, root, leaves).is_err());
        // Frontiers of one seat do not share a nonce.
        assert_ne!(old[..12], new[..12]);
        assert_ne!(new[..12], newest[..12]);
    }

    #[test]
    fn regime_b_puncturable_wots_quorum_sizes_equivocation_and_close_epoch() {
        let dir = tempfile::tempdir().unwrap();
        for (w, expected_n4_bytes) in [(Winternitz::W256, Some(2_606usize)), (Winternitz::W16, None)] {
            let mut seats = Vec::new();
            let mut roots = Vec::new();
            for s in 0..4u32 {
                let path = dir.path().join(format!("wots_{:?}_{s}.wal", w));
                let secret = Zeroizing::new(test_seed(b"wots-sec", (s as u64) + (w.log_w() as u64) * 10));
                let seat = PuncturableWotsSeat::create(&path, [s as u8 + 1; 32], secret, 1, 9, s, 32, w).unwrap();
                assert_eq!(seat.epoch_root().encode().unwrap().len(), EpochRoot::WIRE_LEN);
                assert_eq!(EpochRoot::WIRE_LEN, 56);
                roots.push(seat.epoch_root());
                seats.push((path, seat));
            }

            let quorum = PuncturableWotsQuorum::new(roots.clone(), 3).unwrap();
            let msg = b"decided withdrawal at slot 0";
            let mut shares = Vec::new();
            for i in 0..3usize {
                assert!(seats[i].1.holds_slot(0));
                let sh = seats[i].1.sign_slot(0, msg).unwrap();
                assert!(!seats[i].1.holds_slot(0), "slot 0 punctured in RAM");
                assert!(seats[i].1.sign_slot(0, b"second message").is_err(), "cannot re-sign punctured slot");
                shares.push((i as u8, sh));
            }

            // Crash & restart seat 0: slot 0 remains punctured on disk and slot 1 still works.
            let floor0 = seats[0].1.checkpoint();
            let leaves0 = seats[0].1.leaves().to_vec();
            let path0 = seats[0].0.clone();
            drop(seats.remove(0));
            let mut reopened0 = PuncturableWotsSeat::open(&path0, [1; 32], floor0, roots[0], leaves0.clone()).unwrap();
            assert!(!reopened0.holds_slot(0));
            assert!(reopened0.sign_slot(0, msg).is_err());
            assert!(reopened0.holds_slot(1));
            let _ = reopened0.sign_slot(1, b"slot 1 payload").unwrap();

            let combined = quorum.combine(msg, &shares).expect("3 of 4 WOTS+C shares combine");
            assert!(quorum.verify(msg, &combined));
            assert!(!quorum.verify(b"tampered", &combined));
            let encoded = combined.encode().unwrap();
            if let Some(want_len) = expected_n4_bytes {
                assert_eq!(encoded.len(), want_len);
            }
            let roundtrip = WotsQuorumSignature::decode(&encoded).unwrap();
            assert!(quorum.verify(msg, &roundtrip));

            // Self-proving DoubleSignEvidence catches a seat that cloned its unpunctured secret,
            // and never slashes duplicate gossip of the same share.
            assert!(DoubleSignEvidence(shares[0].1.clone(), shares[0].1.clone()).verify(&roots[0]).is_err());
            let cloned_secret = Zeroizing::new(test_seed(b"wots-sec", (w.log_w() as u64) * 10));
            let forged_conflict =
                PuncturableWotsSeat::corrupt_forge_from_secret(&roots[0], &leaves0, cloned_secret, 0, b"conflicting fork").unwrap();
            let guilty = DoubleSignEvidence(shares[0].1.clone(), forged_conflict).verify(&roots[0]).unwrap();
            assert_eq!(guilty, 0);

            // close_epoch erases every remaining unused GGM node.
            let next_roster = test_seed(b"next-epoch", 10);
            let handover = reopened0.close_epoch(&next_roster).unwrap();
            assert!(handover.verify_handover(&roots[0], &next_roster));
            assert!(!reopened0.holds_any_secret());
            assert!(!reopened0.holds_slot(5));
            assert!(reopened0.sign_slot(5, b"after close").is_err());
        }
    }
}
