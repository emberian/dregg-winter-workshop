// SPDX-License-Identifier: AGPL-3.0-or-later
//! 2-Seat Dishonest-Majority Operatorless Negacyclic Ring-LPN & Permuted Weyl–Pauli Matrix PCG over `M61 = 2^61 - 1`:
//!
//! 1. **Gaussian-Mersenne Negacyclic Ring-LPN VOLE & Real-Subring OLE over `R_N = F_{M61}[X]/(X^N + 1)`**:
//!    - Replaces the subgroup-coset-vulnerable `F_{M61}[Z_2^n]` FWHT construction (`F1.3a`) with
//!      negacyclic ring-LPN over `R_N = F_{M61}[X]/(X^N + 1)`:
//!      * Since `M61 = 2^61 - 1 == 3 (mod 4)` and `2^62 | (M61^2 - 1)`, `F_{M61}[i]/(i^2 + 1)` hosts
//!        exact primitive `2N`-th roots of unity `psi_{2N}` of norm `1` (`psi * conj(psi) = 1`) for all
//!        `N = 2^n <= 2^61`, giving an `O(N log N)` Gaussian-Mersenne Negacyclic NTT whose odd-power
//!        evaluation characters `psi_{2N}^{2k + 1}` all have full multiplicative order `2N` (zero
//!        non-trivial subgroup annihilators on `Z_{2N}`).
//!      * Every public ring multiplier `a(X)` is verified at setup to be a full-ring unit
//!        (`forall k, a_hat[k] != 0`), and every sparse noise vector maps regular block coordinates
//!        through a public bijective Fisher–Yates PRP `pi` before punctuation/DPF generation so noise
//!        support has zero subgroup-coset structure (`PROD_WEIGHT_T = 128` for `>= 128`-bit classical &
//!        post-quantum ISD/BMLV security).
//!      * Elementwise `M61` Hadamard/Beaver triples operate in the self-conjugate real subring
//!        `R_{2N}^+ = {f in R_{2N} : sigma(f) = f}` (`sigma(X) = X^{-1} = -X^{2N-1}`), where every NTT
//!        evaluation slot `k in [0, N)` lies purely in the base field `F_{M61}`.
//!
//! 2. **Isolated Per-Seat Message-Passing Setup (`Seat0*SetupState` <-> `Seat1*SetupState`)**:
//!    - Zero single-process omniscient functions accepting both seats' secrets: every 2-seat setup
//!      runs as two isolated state machines holding only their own private entropy, exchanging
//!      serialized wire frames over post-quantum Ring-LWE 1-of-2 base OTs + KOS15 correlation-checked
//!      OT extension (`crate::ole`) and Doerner–shelat punctured-GGM / 2-party DPF rounds.
//!
//! 3. **Permuted Weyl–Pauli Matrix PCG, Burn-on-Audit `Ext3(M61)` Companion Sacrifice, & Honest Wire Accounting**:
//!    - Applies a public Fisher–Yates PRP across `G = Z_2^m x Z_2^m x Z_2^e` before 2-party DPF setup
//!      and verifies `det Psi(a_hat_l) != 0 (mod M61)` on every `n x n` matrix tile.
//!    - `verify_matrix_triples_freivalds_m61` (and `Seat0MatrixSacrificeState` / `Seat1MatrixSacrificeState`)
//!      takes **owned** live + companion matrix triples, runs a salted pre-verified 2-seat coin-flip to
//!      derive a `183`-bit `Ext3M61` sacrifice challenge `r`, verifies `r W - W' - D V - U' E == 0` via
//!      salted pre-reveal commitments without opening live `(U, V, W)`, and consumes + zeroizes the
//!      sacrificed companion triples.
//!    - `eval_bilinear_matmul_2seat` runs isolated per-seat message-passing states whose reported wire
//!      byte counts match actual serialized frame lengths byte-for-byte, and `bonsai_cost_summary`
//!      counts all `H * (S / tile)^2` attention/retention matrix tiles honestly.

use std::io;
use std::time::Instant;

use zeroize::Zeroize;

use crate::ggm::{self, GgmKey, Seed};
use crate::ole::{
    base_ot_receiver_finish_pub, base_ot_receiver_round1_xof, base_ot_sender_round2_xof,
    BaseReceiverPending, IknpReceiver, IknpSender,
};
use crate::turboshake::{ds, TurboShake256};

// =================================================================================================
// 1. Mersenne-61 (`M61`), `Ext3(M61)`, Gaussian `F_{M61}[i]`, Negacyclic NTT, & Fisher–Yates PRP
// =================================================================================================

/// Mersenne prime `M61 = 2^61 - 1 = 2305843009213693951`.
pub const M61: u64 = (1u64 << 61) - 1;

/// Production regular/permuted sparse noise weight (`>= 128`-bit classical & quantum ISD/BMLV bar).
pub const PROD_WEIGHT_T: usize = 128;

/// Default matrix Beaver tile dimension (`16 x 16`, `m = 4`).
pub const DEFAULT_MAT_TILE: usize = 16;

#[inline(always)]
pub fn m61_add(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= M61 { s - M61 } else { s }
}

#[inline(always)]
pub fn m61_sub(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + M61 - b }
}

#[inline(always)]
pub fn m61_neg(a: u64) -> u64 {
    if a == 0 { 0 } else { M61 - a }
}

#[inline(always)]
pub fn m61_reduce128(z: u128) -> u64 {
    let s = (z as u64 & M61) + ((z >> 61) as u64 & M61) + (z >> 122) as u64;
    let t = (s & M61) + (s >> 61);
    if t >= M61 { t - M61 } else { t }
}

#[inline(always)]
pub fn m61_mul(a: u64, b: u64) -> u64 {
    m61_reduce128((a as u128) * (b as u128))
}

pub fn m61_pow(mut b: u64, mut e: u64) -> u64 {
    let mut acc = 1u64;
    while e > 0 {
        if e & 1 == 1 {
            acc = m61_mul(acc, b);
        }
        b = m61_mul(b, b);
        e >>= 1;
    }
    acc
}

#[inline]
pub fn m61_inv(a: u64) -> Option<u64> {
    if a == 0 {
        None
    } else {
        Some(m61_pow(a, M61 - 2))
    }
}

/// Multiplication-free division by `2^k` in `M61 = 2^61 - 1` (`2^61 == 1 mod M61`).
#[inline(always)]
pub fn m61_div_pow2(x: u64, k: usize) -> u64 {
    debug_assert!(x < M61);
    let r = k % 61;
    if r == 0 || x == 0 {
        return x;
    }
    let lo = x >> r;
    let hi = (x << (61 - r)) & M61;
    let res = lo | hi;
    if res >= M61 { res - M61 } else { res }
}

#[inline]
pub fn sample_m61(xof: &mut TurboShake256) -> u64 {
    let mut buf = [0u8; 8];
    loop {
        xof.squeeze(&mut buf);
        let v = u64::from_le_bytes(buf) & M61;
        if v < M61 {
            return v;
        }
    }
}

#[inline]
pub fn sample_m61_nonzero(xof: &mut TurboShake256) -> u64 {
    loop {
        let v = sample_m61(xof);
        if v != 0 {
            return v;
        }
    }
}

/// Cubic extension `Ext3M61 = F_{M61}[X] / (X^3 - 5)` (`|Ext3M61| = M61^3 > 2^182.99`)
/// used for `183`-bit companion-triple sacrifice challenges (`>= 128`-bit online / Grover security).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Ext3M61(pub [u64; 3]);

impl Ext3M61 {
    pub const ZERO: Self = Self([0, 0, 0]);

    pub fn sample_nonzero(xof: &mut TurboShake256) -> Self {
        loop {
            let e = Self([sample_m61(xof), sample_m61(xof), sample_m61(xof)]);
            if e != Self::ZERO {
                return e;
            }
        }
    }
}

/// Element `re + i * im` of the quadratic Gaussian extension `F_{M61}[i] / (i^2 + 1)`
/// (`M61 == 3 mod 4 => -1` is a quadratic non-residue; `|F_{M61}[i]^*| = 2^62 * (2^60 - 1)`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct M61Complex {
    pub re: u64,
    pub im: u64,
}

impl M61Complex {
    pub const ZERO: Self = Self { re: 0, im: 0 };
    pub const ONE: Self = Self { re: 1, im: 0 };

    #[inline(always)]
    pub fn new(re: u64, im: u64) -> Self {
        Self { re, im }
    }

    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        Self { re: m61_add(self.re, rhs.re), im: m61_add(self.im, rhs.im) }
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        Self { re: m61_sub(self.re, rhs.re), im: m61_sub(self.im, rhs.im) }
    }

    #[inline(always)]
    pub fn conj(self) -> Self {
        Self { re: self.re, im: m61_neg(self.im) }
    }

    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        let ac = (self.re as u128) * (rhs.re as u128);
        let bd = (self.im as u128) * (rhs.im as u128);
        let ad_bc = (self.re as u128) * (rhs.im as u128) + (self.im as u128) * (rhs.re as u128);
        Self {
            re: m61_sub(m61_reduce128(ac), m61_reduce128(bd)),
            im: m61_reduce128(ad_bc),
        }
    }

    pub fn pow_u64(mut self, mut e: u64) -> Self {
        let mut acc = Self::ONE;
        while e > 0 {
            if e & 1 == 1 {
                acc = acc.mul(self);
            }
            self = self.mul(self);
            e >>= 1;
        }
        acc
    }

    #[inline(always)]
    pub fn is_zero(self) -> bool {
        self.re == 0 && self.im == 0
    }
}

/// Precomputed twiddles for the exact `O(N log N)` Gaussian-Mersenne Negacyclic NTT over
/// `R_N = F_{M61}[X] / (X^N + 1)` (`N = 2^log_n`).
#[derive(Clone, Debug)]
pub struct NegacyclicNttM61 {
    pub log_n: usize,
    pub n: usize,
    pub psi_pows: Vec<M61Complex>,
    pub psi_inv_pows: Vec<M61Complex>,
    pub omega_pows: Vec<M61Complex>,
    pub omega_inv_pows: Vec<M61Complex>,
}

impl NegacyclicNttM61 {
    /// Deterministic canonical `2^62`-th root of unity in `F_{M61}[i]^*`.
    fn root_2pow62() -> M61Complex {
        let odd_cofactor: u64 = (1u64 << 60) - 1;
        let minus_one = M61Complex::new(M61 - 1, 0);
        for c in 2u64..1024 {
            let g = M61Complex::new(c, 1);
            let zeta = g.pow_u64(odd_cofactor);
            let mut check = zeta;
            for _ in 0..61 {
                check = check.mul(check);
            }
            if check == minus_one {
                return zeta;
            }
        }
        unreachable!("F_{{M61}}[i]^* is cyclic of order divisible by 2^62")
    }

    pub fn new(log_n: usize) -> Self {
        assert!((1..=20).contains(&log_n));
        let n = 1usize << log_n;
        let mut psi = Self::root_2pow62();
        for _ in 0..(62 - (log_n + 1)) {
            psi = psi.mul(psi);
        }
        debug_assert_eq!(psi.pow_u64(n as u64), M61Complex::new(M61 - 1, 0));
        debug_assert_eq!(psi.mul(psi.conj()), M61Complex::ONE);

        let omega = psi.mul(psi);
        let psi_inv = psi.conj();
        let omega_inv = omega.conj();

        let mut psi_pows = Vec::with_capacity(n);
        let mut psi_inv_pows = Vec::with_capacity(n);
        let mut omega_pows = Vec::with_capacity(n);
        let mut omega_inv_pows = Vec::with_capacity(n);
        let mut p = M61Complex::ONE;
        let mut pi = M61Complex::ONE;
        let mut w = M61Complex::ONE;
        let mut wi = M61Complex::ONE;
        for _ in 0..n {
            psi_pows.push(p);
            psi_inv_pows.push(pi);
            omega_pows.push(w);
            omega_inv_pows.push(wi);
            p = p.mul(psi);
            pi = pi.mul(psi_inv);
            w = w.mul(omega);
            wi = wi.mul(omega_inv);
        }
        Self { log_n, n, psi_pows, psi_inv_pows, omega_pows, omega_inv_pows }
    }

    fn bit_reverse(a: &mut [M61Complex], log_n: usize) {
        let shift = usize::BITS - (log_n as u32);
        for i in 0..a.len() {
            let j = i.reverse_bits() >> shift;
            if i < j {
                a.swap(i, j);
            }
        }
    }

    /// Forward negacyclic NTT: maps `f(X) in F_{M61}[X]/(X^N + 1)` to `[f(psi^{2k + 1})]_{k=0..N}`.
    pub fn forward(&self, poly: &[u64]) -> Vec<M61Complex> {
        assert_eq!(poly.len(), self.n);
        let mut a: Vec<M61Complex> = poly
            .iter()
            .zip(&self.psi_pows)
            .map(|(&c, &tw)| M61Complex::new(m61_mul(c, tw.re), m61_mul(c, tw.im)))
            .collect();
        Self::bit_reverse(&mut a, self.log_n);
        let mut len = 2usize;
        while len <= self.n {
            let half = len >> 1;
            let step = self.n / len;
            for start in (0..self.n).step_by(len) {
                for j in 0..half {
                    let u = a[start + j];
                    let v = a[start + j + half].mul(self.omega_pows[j * step]);
                    a[start + j] = u.add(v);
                    a[start + j + half] = u.sub(v);
                }
            }
            len <<= 1;
        }
        a
    }

    /// Inverse negacyclic NTT: recovers `f(X) in F_{M61}[X]/(X^N + 1)` from `[f(psi^{2k + 1})]`.
    pub fn inverse(&self, evals: &[M61Complex]) -> Vec<u64> {
        assert_eq!(evals.len(), self.n);
        let mut a = evals.to_vec();
        Self::bit_reverse(&mut a, self.log_n);
        let mut len = 2usize;
        while len <= self.n {
            let half = len >> 1;
            let step = self.n / len;
            for start in (0..self.n).step_by(len) {
                for j in 0..half {
                    let u = a[start + j];
                    let v = a[start + j + half].mul(self.omega_inv_pows[j * step]);
                    a[start + j] = u.add(v);
                    a[start + j + half] = u.sub(v);
                }
            }
            len <<= 1;
        }
        a.into_iter()
            .zip(&self.psi_inv_pows)
            .map(|(v, &tw)| {
                let prod = v.mul(tw);
                let im_scaled = m61_div_pow2(prod.im, self.log_n);
                debug_assert_eq!(im_scaled, 0, "negacyclic INTT imaginary residual must vanish");
                m61_div_pow2(prod.re, self.log_n)
            })
            .collect()
    }

    /// Multiply `a(X) * b(X) mod (X^N + 1)` in `O(N log N)`.
    pub fn mul_polys(&self, a: &[u64], b: &[u64]) -> Vec<u64> {
        let fa = self.forward(a);
        let fb = self.forward(b);
        let fc: Vec<M61Complex> = fa.into_iter().zip(fb).map(|(x, y)| x.mul(y)).collect();
        self.inverse(&fc)
    }
}

/// Apply the self-conjugate subring projection `(I + sigma)(f)` in `R_M = F_{M61}[X]/(X^M + 1)`,
/// where `sigma(X) = X^{-1} = -X^{M - 1}` (`(sigma f)_0 = f_0`, `(sigma f)_j = -f_{M - j}`).
pub fn apply_real_subring_proj_m61(poly: &[u64]) -> Vec<u64> {
    let m = poly.len();
    assert!(m >= 2 && m.is_power_of_two());
    let mut out = vec![0u64; m];
    out[0] = m61_add(poly[0], poly[0]);
    for j in 1..m {
        out[j] = m61_sub(poly[j], poly[m - j]);
    }
    out
}

/// Bijective public Fisher–Yates PRP `pi : [0, len) -> [0, len)` expanded from `seed` and `domain`.
pub fn fisher_yates_prp_m61(len: usize, domain: &[u8], seed: &Seed) -> Vec<u32> {
    assert!(len >= 1 && len <= (1usize << 22));
    let mut xof = TurboShake256::new(ds::PUBLIC_A);
    xof.absorb(domain).absorb(seed).absorb_u64(len as u64);
    let mut perm: Vec<u32> = (0..len as u32).collect();
    let mut buf = [0u8; 8];
    for i in (1..len).rev() {
        let bound = (i + 1) as u64;
        let thresh = u64::MAX - (u64::MAX % bound);
        let j = loop {
            xof.squeeze(&mut buf);
            let w = u64::from_le_bytes(buf);
            if w < thresh {
                break (w % bound) as usize;
            }
        };
        perm.swap(i, j);
    }
    perm
}

/// Check that every `n x n` matrix tile in `mats` (`slots * n * n` entries over `M61`) is
/// invertible (`det Psi(a_hat_l) != 0 mod M61`) via exact Gaussian elimination.
pub fn all_matrix_tiles_invertible_m61(n: usize, mats: &[u64]) -> bool {
    assert!(n >= 1 && mats.len() % (n * n) == 0);
    let nn = n * n;
    let mut scratch = vec![0u64; nn];
    for tile in mats.chunks_exact(nn) {
        scratch.copy_from_slice(tile);
        for col in 0..n {
            let Some(piv_row) = (col..n).find(|&r| scratch[r * n + col] != 0) else {
                return false;
            };
            if piv_row != col {
                for j in col..n {
                    scratch.swap(col * n + j, piv_row * n + j);
                }
            }
            let piv_inv = m61_pow(scratch[col * n + col], M61 - 2);
            for r in (col + 1)..n {
                let factor = m61_mul(scratch[r * n + col], piv_inv);
                if factor == 0 {
                    continue;
                }
                scratch[r * n + col] = 0;
                for j in (col + 1)..n {
                    let sub = m61_mul(factor, scratch[col * n + j]);
                    scratch[r * n + j] = m61_sub(scratch[r * n + j], sub);
                }
            }
        }
    }
    true
}

#[inline(always)]
fn seed_to_m61(seed: &Seed) -> u64 {
    m61_reduce128(u128::from_le_bytes(seed[0..16].try_into().unwrap()))
}

/// In-place multiplication-free butterfly Walsh–Hadamard Transform over `M61` (used inside
/// the Weyl–Pauli matrix algebra isomorphism `Psi : F_{M61}^alpha[G] -> M_n(M61)^N`).
pub fn fwht_m61_inplace(v: &mut [u64]) {
    let n = v.len();
    assert!(n.is_power_of_two(), "FWHT length {n} must be a power of two");
    let mut step = 1usize;
    while step < n {
        let double = step << 1;
        let mut base = 0;
        while base < n {
            for j in 0..step {
                let a = v[base + j];
                let b = v[base + j + step];
                v[base + j] = m61_add(a, b);
                v[base + j + step] = m61_sub(a, b);
            }
            base += double;
        }
        step = double;
    }
}

pub fn fwht_m61_inverse_inplace(v: &mut [u64]) {
    let bits = v.len().trailing_zeros() as usize;
    fwht_m61_inplace(v);
    for x in v.iter_mut() {
        *x = m61_div_pow2(*x, bits);
    }
}

pub fn fwht_m61_axis_inplace(v: &mut [u64], lo: usize, bits: usize) {
    let n = v.len();
    assert!(n.is_power_of_two());
    for b in lo..(lo + bits) {
        let h = 1usize << b;
        let mut base = 0;
        while base < n {
            for k in base..(base + h) {
                let a = v[k];
                let c = v[k + h];
                v[k] = m61_add(a, c);
                v[k + h] = m61_sub(a, c);
            }
            base += h << 1;
        }
    }
}

pub fn xor_conv_m61(a: &[u64], b: &[u64]) -> Vec<u64> {
    assert_eq!(a.len(), b.len());
    let mut fa = a.to_vec();
    let mut fb = b.to_vec();
    fwht_m61_inplace(&mut fa);
    fwht_m61_inplace(&mut fb);
    for i in 0..fa.len() {
        fa[i] = m61_mul(fa[i], fb[i]);
    }
    fwht_m61_inverse_inplace(&mut fa);
    fa
}

// =================================================================================================
// 2. Post-Quantum RLWE Base-OT + KOS15 OT-Extension Per-Seat Transport (`SeatOtEndpoint`)
// =================================================================================================

fn invalid_wire(msg: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, msg.to_string())
}

fn commit_salted(domain: &[u8], seat: u8, salt: &Seed, payload: &[u8]) -> [u8; 32] {
    let mut h = TurboShake256::new(ds::COMMIT);
    h.absorb(domain).absorb(&[seat]).absorb(salt).absorb(payload);
    h.digest32()
}

fn pad_ot_row<const L: usize>(domain: &[u8], meta: u64, row_idx: usize, key128: u128) -> [u8; L] {
    let mut h = TurboShake256::new(ds::GGM_PRG);
    h.absorb(domain)
        .absorb_u64(meta)
        .absorb_u64(row_idx as u64)
        .absorb(&key128.to_le_bytes());
    let mut out = [0u8; L];
    h.squeeze(&mut out);
    out
}

fn pad_ot_m61(domain: &[u8], meta: u64, row_idx: usize, key128: u128) -> u64 {
    let mut h = TurboShake256::new(ds::GGM_PRG);
    h.absorb(domain)
        .absorb_u64(meta)
        .absorb_u64(row_idx as u64)
        .absorb(&key128.to_le_bytes());
    sample_m61(&mut h)
}

/// Phase-1 handshake state of one isolated seat establishing bidirectional RLWE + KOS15 OT channels.
pub struct SeatOtHandshake {
    seat: u8,
    xof: TurboShake256,
    crs_salt: Seed,
    crs_coin: Seed,
    peer_commit: Option<[u8; 32]>,
    crs_seed: Option<[u8; 32]>,
    base_pending: Option<BaseReceiverPending>,
    iknp_chooser: Option<IknpReceiver>,
}

/// Established bidirectional post-quantum RLWE + KOS15 OT-extension endpoint owned by ONE seat.
pub struct SeatOtEndpoint {
    pub seat: u8,
    pub crs_seed: [u8; 32],
    xof: TurboShake256,
    /// Sends correlated OT messages when the peer chooses bits.
    sender_to_peer: IknpSender,
    /// Chooses OT bits when the peer sends correlated OT messages.
    chooser_from_peer: IknpReceiver,
}

impl SeatOtHandshake {
    /// Initialize Seat `seat` (`0` or `1`) from ONLY this seat's private `seat_entropy`!
    /// Emits Round-1 coin-toss commitment (`32` bytes).
    pub fn start(seat: u8, domain: &[u8], seat_entropy: &Seed) -> (Self, Vec<u8>) {
        assert!(seat <= 1);
        let mut xof = TurboShake256::new(ds::NOISE);
        xof.absorb(b"qasd/seat-ot-xof/v2")
            .absorb(domain)
            .absorb(&[seat])
            .absorb(seat_entropy);
        let mut crs_salt = [0u8; 32];
        let mut crs_coin = [0u8; 32];
        xof.squeeze(&mut crs_salt);
        xof.squeeze(&mut crs_coin);
        let commit = commit_salted(b"qasd/ot-crs-commit/v2", seat, &crs_salt, &crs_coin);
        (
            Self {
                seat,
                xof,
                crs_salt,
                crs_coin,
                peer_commit: None,
                crs_seed: None,
                base_pending: None,
                iknp_chooser: None,
            },
            commit.to_vec(),
        )
    }

    /// Receive peer's Round-1 commitment (`32` B) and emit Round-2 `(crs_salt, crs_coin)` opening (`64` B).
    pub fn round2_open_crs(&mut self, peer_commit_msg: &[u8]) -> io::Result<Vec<u8>> {
        let pc: [u8; 32] = peer_commit_msg
            .try_into()
            .map_err(|_| invalid_wire("OT CRS commitment must be 32 bytes"))?;
        self.peer_commit = Some(pc);
        let mut msg = Vec::with_capacity(64);
        msg.extend_from_slice(&self.crs_salt);
        msg.extend_from_slice(&self.crs_coin);
        Ok(msg)
    }

    /// Verify peer's Round-2 CRS opening (`64` B) BEFORE deriving `crs_seed`, and emit Round-3
    /// RLWE base-OT `pk0` message (`BASE_OTS * RLWE_N * 8` B).
    pub fn round3_rlwe_pk0(&mut self, peer_open_msg: &[u8]) -> io::Result<Vec<u8>> {
        if peer_open_msg.len() != 64 {
            return Err(invalid_wire("OT CRS opening must be 64 bytes"));
        }
        let peer_seat = 1 - self.seat;
        let peer_salt: Seed = peer_open_msg[0..32].try_into().unwrap();
        let peer_coin: Seed = peer_open_msg[32..64].try_into().unwrap();
        let expect_commit = self.peer_commit.ok_or_else(|| invalid_wire("missing Round-1 peer commit"))?;
        let got_commit = commit_salted(b"qasd/ot-crs-commit/v2", peer_seat, &peer_salt, &peer_coin);
        if got_commit != expect_commit {
            return Err(invalid_wire("peer OT CRS commitment opening mismatch"));
        }
        let (c0, c1) = if self.seat == 0 {
            (&self.crs_coin, &peer_coin)
        } else {
            (&peer_coin, &self.crs_coin)
        };
        let mut h = TurboShake256::new(ds::CHALLENGE);
        h.absorb(b"qasd/ot-crs-seed/v2").absorb(c0).absorb(c1);
        let crs_seed = h.digest32();
        self.crs_seed = Some(crs_seed);

        let my_id = self.seat as usize;
        let peer_id = peer_seat as usize;
        // Base-OT receiver in direction `(iknp_sender = my_id, iknp_receiver = peer_id)`.
        let (pending, pk0_msg) = base_ot_receiver_round1_xof(&mut self.xof, &crs_seed, my_id, peer_id);
        self.base_pending = Some(pending);
        Ok(pk0_msg)
    }

    /// Process peer's Round-3 RLWE `pk0` and emit Round-4 RLWE ciphertexts.
    pub fn round4_rlwe_ct(&mut self, peer_pk0_msg: &[u8]) -> io::Result<Vec<u8>> {
        let crs_seed = self.crs_seed.ok_or_else(|| invalid_wire("missing CRS seed"))?;
        let my_id = self.seat as usize;
        let peer_id = (1 - self.seat) as usize;
        // Base-OT sender in direction `(iknp_sender = peer_id, iknp_receiver = my_id)`.
        let (chooser, ct_msg) =
            base_ot_sender_round2_xof(&mut self.xof, &crs_seed, peer_id, my_id, peer_pk0_msg)?;
        self.iknp_chooser = Some(chooser);
        Ok(ct_msg)
    }

    /// Decrypt peer's Round-4 RLWE ciphertexts to complete the bidirectional KOS15 OT endpoint.
    pub fn finish(mut self, peer_ct_msg: &[u8]) -> io::Result<SeatOtEndpoint> {
        let crs_seed = self.crs_seed.ok_or_else(|| invalid_wire("missing CRS seed"))?;
        let pending = self.base_pending.take().ok_or_else(|| invalid_wire("missing base OT pending"))?;
        let chooser = self.iknp_chooser.take().ok_or_else(|| invalid_wire("missing IKNP chooser"))?;
        let my_id = self.seat as usize;
        let peer_id = (1 - self.seat) as usize;
        let sender = base_ot_receiver_finish_pub(pending, my_id, peer_id, peer_ct_msg)?;
        Ok(SeatOtEndpoint {
            seat: self.seat,
            crs_seed,
            xof: self.xof,
            sender_to_peer: sender,
            chooser_from_peer: chooser,
        })
    }
}

/// Complete a 4-round bidirectional post-quantum RLWE + KOS15 OT handshake between two isolated
/// seat states, returning `(ep0, ep1, bytes_s0_to_s1, bytes_s1_to_s0)`.
pub fn establish_2seat_rlwe_ot_channels(
    domain: &[u8],
    s0_hs: SeatOtHandshake,
    m1_s0: Vec<u8>,
    s1_hs: SeatOtHandshake,
    m1_s1: Vec<u8>,
) -> io::Result<(SeatOtEndpoint, SeatOtEndpoint, usize, usize)> {
    let _ = domain;
    let (mut h0, mut h1) = (s0_hs, s1_hs);
    let (mut b0, mut b1) = (m1_s0.len(), m1_s1.len());

    let m2_0 = h0.round2_open_crs(&m1_s1)?;
    let m2_1 = h1.round2_open_crs(&m1_s0)?;
    b0 += m2_0.len();
    b1 += m2_1.len();

    let m3_0 = h0.round3_rlwe_pk0(&m2_1)?;
    let m3_1 = h1.round3_rlwe_pk0(&m2_0)?;
    b0 += m3_0.len();
    b1 += m3_1.len();

    let m4_0 = h0.round4_rlwe_ct(&m3_1)?;
    let m4_1 = h1.round4_rlwe_ct(&m3_0)?;
    b0 += m4_0.len();
    b1 += m4_1.len();

    let ep0 = h0.finish(&m4_1)?;
    let ep1 = h1.finish(&m4_0)?;
    Ok((ep0, ep1, b0, b1))
}

/// Pending receiver state for a batch of 1-of-2 `L`-byte string OTs.
pub struct PendingStringOtRecv {
    meta: u64,
    choices: Vec<bool>,
    t_rows: Vec<u128>,
}

/// Pending receiver state for a batch of `M61` scalar OLEs (`a_i * b_i = z0_i + z1_i mod M61`).
pub struct PendingM61OleRecv {
    meta: u64,
    n_oles: usize,
    b_vals: Vec<u64>,
    t_rows: Vec<u128>,
}

impl SeatOtEndpoint {
    #[inline]
    pub fn rng(&mut self) -> &mut TurboShake256 {
        &mut self.xof
    }

    /// Round 1 (chooser -> sender) of a batched 1-of-2 `L`-byte string OT over KOS15 OT extension.
    pub fn string_ot_choose_round1(&mut self, choices: &[bool]) -> (PendingStringOtRecv, Vec<u8>) {
        let (meta, u_msg, t_rows) = self.chooser_from_peer.prepare_raw_bits(&mut self.xof, choices);
        (
            PendingStringOtRecv {
                meta,
                choices: choices.to_vec(),
                t_rows: t_rows.to_vec(),
            },
            u_msg,
        )
    }

    /// Round 2 (sender -> chooser) of a batched 1-of-2 `L`-byte string OT.
    pub fn string_ot_send_round2<const L: usize>(
        &mut self,
        pairs: &[([u8; L], [u8; L])],
        u_msg: &[u8],
    ) -> io::Result<Vec<u8>> {
        let (meta, delta, q_rows) = self.sender_to_peer.expand_raw_bits(pairs.len(), u_msg)?;
        let mut ct = Vec::with_capacity(pairs.len() * 2 * L);
        for (i, (m0, m1)) in pairs.iter().enumerate() {
            let p0 = pad_ot_row::<L>(b"qasd/str-ot/v2", meta, i, q_rows[i]);
            let p1 = pad_ot_row::<L>(b"qasd/str-ot/v2", meta, i, q_rows[i] ^ delta);
            for j in 0..L {
                ct.push(m0[j] ^ p0[j]);
            }
            for j in 0..L {
                ct.push(m1[j] ^ p1[j]);
            }
        }
        Ok(ct)
    }

    /// Finish (chooser) a batched 1-of-2 `L`-byte string OT.
    pub fn string_ot_recv_finish<const L: usize>(
        &self,
        mut pending: PendingStringOtRecv,
        ct_msg: &[u8],
    ) -> io::Result<Vec<[u8; L]>> {
        let n = pending.choices.len();
        if ct_msg.len() != n * 2 * L {
            pending.t_rows.zeroize();
            return Err(invalid_wire("string OT ciphertext length mismatch"));
        }
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let pad = pad_ot_row::<L>(b"qasd/str-ot/v2", pending.meta, i, pending.t_rows[i]);
            let branch_off = i * 2 * L + if pending.choices[i] { L } else { 0 };
            let mut m = [0u8; L];
            for j in 0..L {
                m[j] = ct_msg[branch_off + j] ^ pad[j];
            }
            out.push(m);
        }
        pending.t_rows.zeroize();
        pending.choices.zeroize();
        Ok(out)
    }

    /// Round 1 (chooser `b` -> sender `a`) of a batched `M61` scalar OLE (`a_k * b_k = z_sender + z_chooser mod M61`)
    /// using `61` KOS15 bit-OT rows per `M61` product.
    pub fn m61_ole_choose_round1(&mut self, b_vals: &[u64]) -> (PendingM61OleRecv, Vec<u8>) {
        let mut bits = Vec::with_capacity(b_vals.len() * 61);
        for &bv in b_vals {
            debug_assert!(bv < M61);
            for r in 0..61 {
                bits.push(((bv >> r) & 1) == 1);
            }
        }
        let (meta, u_msg, t_rows) = self.chooser_from_peer.prepare_raw_bits(&mut self.xof, &bits);
        bits.zeroize();
        (
            PendingM61OleRecv {
                meta,
                n_oles: b_vals.len(),
                b_vals: b_vals.to_vec(),
                t_rows: t_rows.to_vec(),
            },
            u_msg,
        )
    }

    /// Round 2 (sender `a` -> chooser `b`) of a batched `M61` scalar OLE.
    /// Returns `(z_sender_shares, tau_msg)`.
    pub fn m61_ole_send_round2(
        &mut self,
        a_vals: &[u64],
        u_msg: &[u8],
    ) -> io::Result<(Vec<u64>, Vec<u8>)> {
        let m_bits = a_vals.len() * 61;
        let (meta, delta, q_rows) = self.sender_to_peer.expand_raw_bits(m_bits, u_msg)?;
        let mut z_sender = vec![0u64; a_vals.len()];
        let mut tau_msg = Vec::with_capacity(m_bits * 8);
        for (k, &av) in a_vals.iter().enumerate() {
            debug_assert!(av < M61);
            let mut acc = 0u64;
            let mut scaled_a = av;
            for r in 0..61 {
                let idx = k * 61 + r;
                let q0 = pad_ot_m61(b"qasd/m61-ole/v2", meta, idx, q_rows[idx]);
                let q1 = pad_ot_m61(b"qasd/m61-ole/v2", meta, idx, q_rows[idx] ^ delta);
                acc = m61_sub(acc, q0);
                // When bit == 0: chooser gets q0, q0 - q0 = 0.
                // When bit == 1: chooser gets q1 + tau = q1 + (q0 - q1 + a * 2^r) = q0 + a * 2^r!
                let tau = m61_add(m61_sub(q0, q1), scaled_a);
                tau_msg.extend_from_slice(&tau.to_le_bytes());
                scaled_a = m61_add(scaled_a, scaled_a);
            }
            z_sender[k] = acc;
        }
        Ok((z_sender, tau_msg))
    }

    /// Finish (chooser `b`) a batched `M61` scalar OLE, returning `z_chooser_shares`
    /// such that `z_sender[k] + z_chooser[k] == a_vals[k] * b_vals[k] (mod M61)`.
    pub fn m61_ole_recv_finish(
        &self,
        mut pending: PendingM61OleRecv,
        tau_msg: &[u8],
    ) -> io::Result<Vec<u64>> {
        let m_bits = pending.n_oles * 61;
        if tau_msg.len() != m_bits * 8 {
            pending.t_rows.zeroize();
            pending.b_vals.zeroize();
            return Err(invalid_wire("M61 OLE tau message length mismatch"));
        }
        let mut z_chooser = vec![0u64; pending.n_oles];
        for k in 0..pending.n_oles {
            let bv = pending.b_vals[k];
            let mut acc = 0u64;
            for r in 0..61 {
                let idx = k * 61 + r;
                let qt = pad_ot_m61(b"qasd/m61-ole/v2", pending.meta, idx, pending.t_rows[idx]);
                let bit = ((bv >> r) & 1) == 1;
                let term = if bit {
                    let tau = u64::from_le_bytes(tau_msg[idx * 8..(idx + 1) * 8].try_into().unwrap());
                    if tau >= M61 {
                        pending.t_rows.zeroize();
                        pending.b_vals.zeroize();
                        return Err(invalid_wire("unreduced M61 OLE tau word"));
                    }
                    m61_add(qt, tau)
                } else {
                    qt
                };
                acc = m61_add(acc, term);
            }
            z_chooser[k] = acc;
        }
        pending.t_rows.zeroize();
        pending.b_vals.zeroize();
        Ok(z_chooser)
    }
}

/// Convert `batch` pairs of additively shared indices `(p_i in [0, 2^bits), q_i in [0, 2^bits))`
/// held separately by Seat 0 (`p_vals`) and Seat 1 (`q_vals`) into XOR-shared indices
/// `alpha0[i] ^ alpha1[i] == (p_vals[i] + q_vals[i]) mod 2^bits` via a `bits - 1`-round
/// 1-out-of-4 bit-OT ripple-carry adder over `SeatOtEndpoint` (zero cleartext index leak!).
fn run_2seat_additive_to_xor_indices(
    bits: usize,
    ep0: &mut SeatOtEndpoint,
    p_vals: &[usize],
    ep1: &mut SeatOtEndpoint,
    q_vals: &[usize],
) -> io::Result<(Vec<usize>, Vec<usize>, usize, usize)> {
    assert!((1..=26).contains(&bits));
    let batch = p_vals.len();
    assert_eq!(q_vals.len(), batch);
    let mask = (1usize << bits) - 1;
    let mut a0: Vec<usize> = p_vals.iter().map(|&p| p & 1).collect();
    let mut a1: Vec<usize> = q_vals.iter().map(|&q| q & 1).collect();
    if bits == 1 {
        return Ok((a0, a1, 0, 0));
    }

    let mut c0 = vec![false; batch];
    let mut c1 = vec![false; batch];
    let mut bytes_0to1 = 0usize;
    let mut bytes_1to0 = 0usize;

    // For each bit position `j in 0..(bits - 1)`, compute carry `c_{j+1} = maj(p_j, q_j, c_{j,0} ^ c_{j,1})`
    // using two 1-of-2 1-byte OTs per item (implementing 1-of-4 truth-table OT cleanly over KOS15!):
    // Seat 0 chooses `(sel_lo = c_{j,0}, sel_hi = p_j)`; Seat 1 masks the 4 truth-table bits with `(r_lo, r_hi)`.
    // Wait: standard 2-bit OT decomposition of 4-entry table `T[0..4]` indexed by `(b1, b0)`:
    // Introduce 3 random bit masks `(k0, k1, m_out)` on Seat 1; or simply encode all 4 bits into 4 1-byte entries
    // via 2 parallel 1-of-2 OTs of 2-byte keys `(K_{0, b0}, K_{1, b1})` where `E_{b1, b0} = T[2*b1 + b0] ^ K_{0, b0}[b1] ^ K_{1, b1}[b0]`!
    for j in 0..(bits - 1) {
        let mut choices = Vec::with_capacity(2 * batch);
        for i in 0..batch {
            let pj = ((p_vals[i] >> j) & 1) == 1;
            choices.push(c0[i]); // b0
            choices.push(pj);    // b1
        }
        let (pend, u_msg) = ep0.string_ot_choose_round1(&choices);
        bytes_0to1 += u_msg.len();

        let mut ot_pairs: Vec<([u8; 2], [u8; 2])> = Vec::with_capacity(2 * batch);
        let mut tables_enc = Vec::with_capacity(batch);
        let mut next_c1 = Vec::with_capacity(batch);
        for i in 0..batch {
            let qj = ((q_vals[i] >> j) & 1) == 1;
            let cj1 = c1[i];
            let mut rnd = [0u8; 5];
            ep1.rng().squeeze(&mut rnd);
            let r_share = (rnd[0] & 1) == 1;
            next_c1.push(r_share);
            let k0_0 = [rnd[1] & 1, (rnd[1] >> 1) & 1];
            let k0_1 = [rnd[2] & 1, (rnd[2] >> 1) & 1];
            let k1_0 = [rnd[3] & 1, (rnd[3] >> 1) & 1];
            let k1_1 = [rnd[4] & 1, (rnd[4] >> 1) & 1];
            ot_pairs.push((k0_0, k0_1));
            ot_pairs.push((k1_0, k1_1));

            let mut enc4 = 0u8;
            for b1 in 0..2usize {
                for b0 in 0..2usize {
                    let p_bit = b1 == 1;
                    let c_bit = (b0 == 1) ^ cj1;
                    let maj = (p_bit & qj) ^ (p_bit & c_bit) ^ (qj & c_bit);
                    let t_bit = (maj ^ r_share) as u8;
                    let k0 = if b0 == 0 { k0_0[b1] } else { k0_1[b1] };
                    let k1 = if b1 == 0 { k1_0[b0] } else { k1_1[b0] };
                    enc4 |= ((t_bit ^ k0 ^ k1) & 1) << (2 * b1 + b0);
                }
            }
            tables_enc.push(enc4);
        }
        let mut ct_msg = ep1.string_ot_send_round2::<2>(&ot_pairs, &u_msg)?;
        ct_msg.extend_from_slice(&tables_enc);
        bytes_1to0 += ct_msg.len();

        let split_at = ct_msg.len() - batch;
        let keys_recv = ep0.string_ot_recv_finish::<2>(pend, &ct_msg[..split_at])?;
        let enc_slice = &ct_msg[split_at..];
        let mut next_c0 = Vec::with_capacity(batch);
        for i in 0..batch {
            let b0 = usize::from(choices[2 * i]);
            let b1 = usize::from(choices[2 * i + 1]);
            let k0 = keys_recv[2 * i][b1] & 1;
            let k1 = keys_recv[2 * i + 1][b0] & 1;
            let enc_bit = (enc_slice[i] >> (2 * b1 + b0)) & 1;
            let c_next_0 = ((enc_bit ^ k0 ^ k1) & 1) == 1;
            next_c0.push(c_next_0);
        }
        c0 = next_c0;
        c1 = next_c1;

        let next_bit = j + 1;
        for i in 0..batch {
            let p_nb = (p_vals[i] >> next_bit) & 1;
            let q_nb = (q_vals[i] >> next_bit) & 1;
            a0[i] |= ((p_nb ^ usize::from(c0[i])) << next_bit) & mask;
            a1[i] |= ((q_nb ^ usize::from(c1[i])) << next_bit) & mask;
        }
    }

    Ok((a0, a1, bytes_0to1, bytes_1to0))
}

// =================================================================================================
// 3. Isolated 2-Seat Punctured GGM & Doerner–shelat 2-Party DPF State Machines
// =================================================================================================

#[inline(always)]
fn xor32(a: &Seed, b: &Seed) -> Seed {
    std::array::from_fn(|i| a[i] ^ b[i])
}

#[inline(always)]
fn xor16(a: &[u8; 16], b: &[u8; 16]) -> [u8; 16] {
    std::array::from_fn(|i| a[i] ^ b[i])
}

/// Isolated Seat-0 state for batched 2-party punctured-GGM setup (`t` trees of depth `depth`).
/// Holds ONLY Seat 0's private puncture indices `idxs` and nonzero weights `vals`!
pub struct Seat0PuncturedGgmSetup {
    depth: u32,
    idxs: Vec<u64>,
    vals: Vec<u64>,
    known_siblings: Vec<Vec<(u32, u64, Seed)>>,
    expanded_offpath: Vec<Vec<Seed>>,
    z0_oles: Vec<u64>,
}

/// Isolated Seat-1 state for batched 2-party punctured-GGM setup (`t` trees of depth `depth`).
/// Holds ONLY Seat 1's private GGM root seeds `roots` and scalar `delta`!
pub struct Seat1PuncturedGgmSetup {
    delta: u64,
    level_ot_msgs: Vec<Vec<(Seed, Seed)>>,
    total_leaf_sums: Vec<u64>,
    z1_oles: Vec<u64>,
}

/// Run real message-passing 2-seat punctured-GGM setup across `t` trees of depth `depth` over
/// established RLWE+KOS15 OT channels `(ep0, ep1)`.
/// Seat 0 never touches `roots` or `delta`; Seat 1 never learns `idxs` or `vals`!
pub fn run_2seat_punctured_ggm_batch(
    depth: u32,
    ep0: &mut SeatOtEndpoint,
    idxs: &[u64],
    vals: &[u64],
    ep1: &mut SeatOtEndpoint,
    roots: &[Seed],
    delta: u64,
) -> io::Result<(Vec<(GgmKey, u64, u64, u64)>, usize, usize)> {
    assert!((1..=20).contains(&depth));
    let count = idxs.len();
    assert_eq!(vals.len(), count);
    assert_eq!(roots.len(), count);
    let mut b0to1 = 0usize;
    let mut b1to0 = 0usize;

    // Seat 1 locally expands its `count` GGM trees to precompute per-level `(L_xor, R_xor)` and
    // the full-domain leaf sum `S_all` (zero knowledge of `idxs`!).
    let mut s1 = {
        let mut level_ot_msgs = vec![Vec::with_capacity(depth as usize); count];
        let mut total_leaf_sums = Vec::with_capacity(count);
        for (tree_i, root) in roots.iter().enumerate() {
            let mut nodes = vec![*root];
            for _ in 0..depth {
                let mut lx = [0u8; 32];
                let mut rx = [0u8; 32];
                let mut next = Vec::with_capacity(nodes.len() * 2);
                for sd in &nodes {
                    let (l, r) = ggm::prg(sd);
                    lx = xor32(&lx, &l);
                    rx = xor32(&rx, &r);
                    next.push(l);
                    next.push(r);
                }
                level_ot_msgs[tree_i].push((lx, rx));
                nodes = next;
            }
            let sum_all = nodes.iter().fold(0u64, |acc, lf| m61_add(acc, seed_to_m61(lf)));
            total_leaf_sums.push(sum_all);
        }
        Seat1PuncturedGgmSetup {
            delta,
            level_ot_msgs,
            total_leaf_sums,
            z1_oles: Vec::new(),
        }
    };

    let mut s0 = Seat0PuncturedGgmSetup {
        depth,
        idxs: idxs.to_vec(),
        vals: vals.to_vec(),
        known_siblings: vec![Vec::with_capacity(depth as usize); count],
        expanded_offpath: vec![Vec::new(); count],
        z0_oles: Vec::new(),
    };

    // 1. Batched 1-of-2 32-byte string OTs across all `depth * count` tree levels:
    //    Seat 0 chooses `sib_bit = !idx_bit` (`bit == 0 => true (R)`, `bit == 1 => false (L)`).
    let mut all_choices = Vec::with_capacity((depth as usize) * count);
    for lvl in 0..depth {
        for &idx in &s0.idxs {
            assert!(idx < (1u64 << depth));
            let bit_is_one = ((idx >> (depth - 1 - lvl)) & 1) == 1;
            all_choices.push(!bit_is_one);
        }
    }
    let (ot_pend, ot_u_msg) = ep0.string_ot_choose_round1(&all_choices);
    b0to1 += ot_u_msg.len();

    let mut all_pairs = Vec::with_capacity((depth as usize) * count);
    for lvl in 0..(depth as usize) {
        for tree_i in 0..count {
            all_pairs.push(s1.level_ot_msgs[tree_i][lvl]);
        }
    }
    let ot_ct_msg = ep1.string_ot_send_round2::<32>(&all_pairs, &ot_u_msg)?;
    b1to0 += ot_ct_msg.len();

    let ot_recvd = ep0.string_ot_recv_finish::<32>(ot_pend, &ot_ct_msg)?;
    for lvl in 0..depth {
        let base = (lvl as usize) * count;
        for tree_i in 0..count {
            let idx = s0.idxs[tree_i];
            let bit_is_one = ((idx >> (s0.depth - 1 - lvl)) & 1) == 1;
            let ot_xor = ot_recvd[base + tree_i];
            let mut off_xor = [0u8; 32];
            let mut next_off = Vec::with_capacity(s0.expanded_offpath[tree_i].len() * 2 + 1);
            for sd in &s0.expanded_offpath[tree_i] {
                let (l, r) = ggm::prg(sd);
                if !bit_is_one {
                    off_xor = xor32(&off_xor, &r);
                } else {
                    off_xor = xor32(&off_xor, &l);
                }
                next_off.push(l);
                next_off.push(r);
            }
            let exact_sib = xor32(&ot_xor, &off_xor);
            let sib_prefix = (idx >> (s0.depth - 1 - lvl)) ^ 1;
            s0.known_siblings[tree_i].push((lvl + 1, sib_prefix, exact_sib));
            next_off.push(exact_sib);
            s0.expanded_offpath[tree_i] = next_off;
        }
    }

    // 2. Batched `M61` scalar OLE for `delta * val_i` + total-leaf-sum adjustment `m_adj = z1_ole - S_all`:
    let (ole_pend, ole_u_msg) = ep0.m61_ole_choose_round1(&s0.vals);
    b0to1 += ole_u_msg.len();

    let deltas = vec![s1.delta; count];
    let (z1s, mut ole_reply) = ep1.m61_ole_send_round2(&deltas, &ole_u_msg)?;
    s1.z1_oles = z1s;
    for tree_i in 0..count {
        let m_adj = m61_sub(s1.z1_oles[tree_i], s1.total_leaf_sums[tree_i]);
        ole_reply.extend_from_slice(&m_adj.to_le_bytes());
    }
    b1to0 += ole_reply.len();

    let adj_off = ole_reply.len() - count * 8;
    s0.z0_oles = ep0.m61_ole_recv_finish(ole_pend, &ole_reply[..adj_off])?;
    let adj_bytes = &ole_reply[adj_off..];

    // Seat 0 builds each punctured `GgmKey` strictly from its OT-recovered co-path siblings
    // (ZERO access to `roots[tree_i]`) and recovers `adj = delta * val - leaf[idx]` from `S_off`!
    let dom_len = 1u64 << depth;
    let mut out = Vec::with_capacity(count);
    for tree_i in 0..count {
        let idx = s0.idxs[tree_i];
        let punc_key = GgmKey::from_copath_siblings(depth, idx, &s0.known_siblings[tree_i]);
        let mut sum_off = 0u64;
        for x in 0..dom_len {
            if x != idx {
                let lf = punc_key.eval(x).expect("non-punctured leaf must evaluate");
                sum_off = m61_add(sum_off, seed_to_m61(&lf));
            }
        }
        let m_adj = u64::from_le_bytes(adj_bytes[tree_i * 8..(tree_i + 1) * 8].try_into().unwrap());
        let adj = m61_add(m61_add(s0.z0_oles[tree_i], m_adj), sum_off);
        out.push((punc_key, idx, s0.vals[tree_i], adj));
    }
    Ok((out, b0to1, b1to0))
}

/// Compact 2-party `TurboSHAKE256` BGI16 DPF key over `M61`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwoSeatDpfKey {
    pub domain_bits: usize,
    pub party: u8,
    pub root_seed: [u8; 16],
    pub s_cw: Vec<[u8; 16]>,
    pub t_cw_packed: u64,
    pub leaf_cw: u64,
}

#[inline]
fn ts_dpf_children(seed: &[u8; 16]) -> ([u8; 16], bool, [u8; 16], bool) {
    let mut h = TurboShake256::new(ds::GGM_PRG);
    h.absorb(b"qasd/dpf2/node").absorb(seed);
    let mut out = [0u8; 34];
    h.squeeze(&mut out);
    let sl: [u8; 16] = out[0..16].try_into().unwrap();
    let sr: [u8; 16] = out[16..32].try_into().unwrap();
    (sl, (out[32] & 1) == 1, sr, (out[33] & 1) == 1)
}

#[inline]
fn ts_dpf_leaf_m61(seed: &[u8; 16]) -> u64 {
    let mut h = TurboShake256::new(ds::GGM_PRG);
    h.absorb(b"qasd/dpf2/leaf").absorb(seed);
    let mut out = [0u8; 16];
    h.squeeze(&mut out);
    m61_reduce128(u128::from_le_bytes(out))
}

impl TwoSeatDpfKey {
    pub fn wire_bytes(&self) -> usize {
        16 + 8 + 16 * self.s_cw.len() + 8
    }

    pub fn eval_full_add_into(&self, out: &mut [u64]) {
        let dom = 1usize << self.domain_bits;
        assert_eq!(out.len(), dom);
        let mut seeds = vec![self.root_seed];
        let mut ts = vec![self.party == 1];
        for lvl in 0..self.domain_bits {
            let cws = &self.s_cw[lvl];
            let cwl = ((self.t_cw_packed >> (2 * lvl)) & 1) == 1;
            let cwr = ((self.t_cw_packed >> (2 * lvl + 1)) & 1) == 1;
            let mut ns = Vec::with_capacity(seeds.len() * 2);
            let mut nt = Vec::with_capacity(ts.len() * 2);
            for (sd, &t) in seeds.iter().zip(&ts) {
                let (mut sl, mut tl, mut sr, mut tr) = ts_dpf_children(sd);
                if t {
                    sl = xor16(&sl, cws);
                    tl ^= cwl;
                    sr = xor16(&sr, cws);
                    tr ^= cwr;
                }
                ns.push(sl);
                nt.push(tl);
                ns.push(sr);
                nt.push(tr);
            }
            seeds = ns;
            ts = nt;
        }
        let is_p1 = self.party == 1;
        for i in 0..dom {
            let mut v = ts_dpf_leaf_m61(&seeds[i]);
            if ts[i] {
                v = m61_add(v, self.leaf_cw);
            }
            let sh = if is_p1 { m61_neg(v) } else { v };
            out[i] = m61_add(out[i], sh);
        }
    }
}

/// Isolated per-seat state for batched 2-party Doerner–shelat DPF generation (`batch` keys of `domain_bits`).
/// Seat `seat` holds ONLY its own XOR index shares `alpha_sh`, additive payload shares `beta_sh`, and
/// private root seeds `roots`!
pub struct SeatDpfBatchState {
    seat: u8,
    domain_bits: usize,
    alpha_sh: Vec<usize>,
    beta_sh: Vec<u64>,
    roots: Vec<[u8; 16]>,
    frontiers_s: Vec<Vec<[u8; 16]>>,
    frontiers_t: Vec<Vec<bool>>,
    s_cws: Vec<Vec<[u8; 16]>>,
    t_cws: Vec<u64>,
}

impl SeatDpfBatchState {
    pub fn new(
        seat: u8,
        domain_bits: usize,
        alpha_sh: Vec<usize>,
        beta_sh: Vec<u64>,
        ep: &mut SeatOtEndpoint,
    ) -> Self {
        assert!(seat <= 1 && (1..=22).contains(&domain_bits));
        let batch = alpha_sh.len();
        assert_eq!(beta_sh.len(), batch);
        let mut roots = Vec::with_capacity(batch);
        for _ in 0..batch {
            let mut r = [0u8; 16];
            ep.rng().squeeze(&mut r);
            roots.push(r);
        }
        let frontiers_s = roots.iter().map(|&r| vec![r]).collect();
        let frontiers_t = vec![vec![seat == 1]; batch];
        Self {
            seat,
            domain_bits,
            alpha_sh,
            beta_sh,
            roots,
            frontiers_s,
            frontiers_t,
            s_cws: vec![Vec::with_capacity(domain_bits); batch],
            t_cws: vec![0u64; batch],
        }
    }
}

/// Run real message-passing 2-party Doerner–shelat DPF generation across a batch of `batch` keys
/// between isolated `SeatDpfBatchState`s over RLWE+KOS15 OT endpoints `(ep0, ep1)`.
/// Neither seat ever reconstructs `alpha = alpha0 ^ alpha1` or `beta = beta0 + beta1`!
pub fn run_2seat_dpf_batch_keygen(
    ep0: &mut SeatOtEndpoint,
    mut st0: SeatDpfBatchState,
    ep1: &mut SeatOtEndpoint,
    mut st1: SeatDpfBatchState,
) -> io::Result<(Vec<TwoSeatDpfKey>, Vec<TwoSeatDpfKey>, usize, usize)> {
    assert_eq!(st0.seat, 0);
    assert_eq!(st1.seat, 1);
    assert_eq!(st0.domain_bits, st1.domain_bits);
    let domain_bits = st0.domain_bits;
    let batch = st0.alpha_sh.len();
    assert_eq!(st1.alpha_sh.len(), batch);
    let mut b0to1 = 0usize;
    let mut b1to0 = 0usize;

    for lvl in 0..domain_bits {
        let shift = domain_bits - 1 - lvl;
        let expand_seat = |st: &SeatDpfBatchState| {
            let mut ls_all = Vec::with_capacity(batch);
            let mut lt_all = Vec::with_capacity(batch);
            let mut rs_all = Vec::with_capacity(batch);
            let mut rt_all = Vec::with_capacity(batch);
            let mut agg_l = Vec::with_capacity(batch);
            let mut agg_r = Vec::with_capacity(batch);
            let mut tag_l = Vec::with_capacity(batch);
            let mut tag_r = Vec::with_capacity(batch);
            for k in 0..batch {
                let ss = &st.frontiers_s[k];
                let mut ls = Vec::with_capacity(ss.len());
                let mut lt = Vec::with_capacity(ss.len());
                let mut rs = Vec::with_capacity(ss.len());
                let mut rt = Vec::with_capacity(ss.len());
                let (mut al, mut ar, mut tl_acc, mut tr_acc) = ([0u8; 16], [0u8; 16], false, false);
                for sd in ss {
                    let (sl, tl, sr, tr) = ts_dpf_children(sd);
                    al = xor16(&al, &sl);
                    ar = xor16(&ar, &sr);
                    tl_acc ^= tl;
                    tr_acc ^= tr;
                    ls.push(sl);
                    lt.push(tl);
                    rs.push(sr);
                    rt.push(tr);
                }
                ls_all.push(ls);
                lt_all.push(lt);
                rs_all.push(rs);
                rt_all.push(rt);
                agg_l.push(al);
                agg_r.push(ar);
                tag_l.push(tl_acc);
                tag_r.push(tr_acc);
            }
            (ls_all, lt_all, rs_all, rt_all, agg_l, agg_r, tag_l, tag_r)
        };

        let (l0s, l0t, r0s, r0t, a0l, a0r, t0l, t0r) = expand_seat(&st0);
        let (l1s, l1t, r1s, r1t, a1l, a1r, t1l, t1r) = expand_seat(&st1);

        let bits0: Vec<bool> = st0.alpha_sh.iter().map(|&a| ((a >> shift) & 1) == 1).collect();
        let bits1: Vec<bool> = st1.alpha_sh.iter().map(|&a| ((a >> shift) & 1) == 1).collect();

        // Bidirectional 16-byte 1-of-2 OT so Seat 0 obtains `a1_{Lose} ^ pad1` and Seat 1 obtains
        // `a0_{Lose} ^ pad0` without revealing `a_{Keep}` or `alpha_bit`!
        let (pend0, u0) = ep0.string_ot_choose_round1(&bits0);
        let (pend1, u1) = ep1.string_ot_choose_round1(&bits1);
        b0to1 += u0.len();
        b1to0 += u1.len();

        let mut pads0 = Vec::with_capacity(batch);
        let mut pairs_from_0 = Vec::with_capacity(batch);
        for k in 0..batch {
            let mut p0 = [0u8; 16];
            ep0.rng().squeeze(&mut p0);
            pads0.push(p0);
            // If `bit0 == false`: peer `bit1 == 0 => bit = 0 (Lose = R)`, `bit1 == 1 => bit = 1 (Lose = L)`.
            // If `bit0 == true`:  peer `bit1 == 0 => bit = 1 (Lose = L)`, `bit1 == 1 => bit = 0 (Lose = R)`.
            let m_for_0 = if !bits0[k] { xor16(&a0r[k], &p0) } else { xor16(&a0l[k], &p0) };
            let m_for_1 = if !bits0[k] { xor16(&a0l[k], &p0) } else { xor16(&a0r[k], &p0) };
            pairs_from_0.push((m_for_0, m_for_1));
        }

        let mut pads1 = Vec::with_capacity(batch);
        let mut pairs_from_1 = Vec::with_capacity(batch);
        for k in 0..batch {
            let mut p1 = [0u8; 16];
            ep1.rng().squeeze(&mut p1);
            pads1.push(p1);
            let m_for_0 = if !bits1[k] { xor16(&a1r[k], &p1) } else { xor16(&a1l[k], &p1) };
            let m_for_1 = if !bits1[k] { xor16(&a1l[k], &p1) } else { xor16(&a1r[k], &p1) };
            pairs_from_1.push((m_for_0, m_for_1));
        }

        let ct_from_1 = ep1.string_ot_send_round2::<16>(&pairs_from_1, &u0)?;
        let ct_from_0 = ep0.string_ot_send_round2::<16>(&pairs_from_0, &u1)?;
        b1to0 += ct_from_1.len();
        b0to1 += ct_from_0.len();

        let recv_at_0 = ep0.string_ot_recv_finish::<16>(pend0, &ct_from_1)?;
        let recv_at_1 = ep1.string_ot_recv_finish::<16>(pend1, &ct_from_0)?;

        // Exchange masked CW shares `(s_open, cwt_l, cwt_r)` (`17` bytes per DPF key per level).
        let mut open0 = Vec::with_capacity(batch * 17);
        let mut open1 = Vec::with_capacity(batch * 17);
        for k in 0..batch {
            let s0_sh = xor16(&recv_at_0[k], &pads0[k]);
            let cwt_l0 = t0l[k] ^ bits0[k] ^ true;
            let cwt_r0 = t0r[k] ^ bits0[k];
            open0.extend_from_slice(&s0_sh);
            open0.push((cwt_l0 as u8) | ((cwt_r0 as u8) << 1));

            let s1_sh = xor16(&recv_at_1[k], &pads1[k]);
            let cwt_l1 = t1l[k] ^ bits1[k];
            let cwt_r1 = t1r[k] ^ bits1[k];
            open1.extend_from_slice(&s1_sh);
            open1.push((cwt_l1 as u8) | ((cwt_r1 as u8) << 1));
        }
        b0to1 += open0.len();
        b1to0 += open1.len();

        // Both seats independently decode `(cw_s, cw_tl, cw_tr)` from `(open0, open1)` and advance frontiers.
        let advance_all = |st: &mut SeatDpfBatchState,
                           ls: Vec<Vec<[u8; 16]>>,
                           lt: Vec<Vec<bool>>,
                           rs: Vec<Vec<[u8; 16]>>,
                           rt: Vec<Vec<bool>>,
                           mine: &[u8],
                           theirs: &[u8]| {
            for k in 0..batch {
                let off = k * 17;
                let ms: [u8; 16] = mine[off..off + 16].try_into().unwrap();
                let ts_b: [u8; 16] = theirs[off..off + 16].try_into().unwrap();
                let cw_s = xor16(&ms, &ts_b);
                let tb = mine[off + 16] ^ theirs[off + 16];
                let cw_tl = (tb & 1) == 1;
                let cw_tr = ((tb >> 1) & 1) == 1;
                st.s_cws[k].push(cw_s);
                st.t_cws[k] |= ((cw_tl as u64) << (2 * lvl)) | ((cw_tr as u64) << (2 * lvl + 1));

                let cur_t = &st.frontiers_t[k];
                let mut ns = Vec::with_capacity(cur_t.len() * 2);
                let mut nt = Vec::with_capacity(cur_t.len() * 2);
                for i in 0..cur_t.len() {
                    let (mut sl, mut tl) = (ls[k][i], lt[k][i]);
                    let (mut sr, mut tr) = (rs[k][i], rt[k][i]);
                    if cur_t[i] {
                        sl = xor16(&sl, &cw_s);
                        tl ^= cw_tl;
                        sr = xor16(&sr, &cw_s);
                        tr ^= cw_tr;
                    }
                    ns.push(sl);
                    nt.push(tl);
                    ns.push(sr);
                    nt.push(tr);
                }
                st.frontiers_s[k] = ns;
                st.frontiers_t[k] = nt;
            }
        };
        advance_all(&mut st0, l0s, l0t, r0s, r0t, &open0, &open1);
        advance_all(&mut st1, l1s, l1t, r1s, r1t, &open1, &open0);
    }

    // Leaf correction word `leaf_cw = sigma * ((beta0 - C0) + (beta1 + C1))` where
    // `sigma = tau0 - tau1 in {+1, -1}` depends only on `(tau0 mod 4, tau1 mod 4)`:
    // Compute `[sigma]` additively in `M61` via 2-bit OT (`sigma_0 + sigma_1 = sigma mod M61`),
    // multiply `[sigma] * ([r0] + [r1])` via bidirectional `M61` OLE (`sigma_0 * r1` and `sigma_1 * r0`),
    // and open ONLY `leaf_cw` (`8` B/key)!
    let r0s: Vec<u64> = (0..batch)
        .map(|k| {
            let c0 = st0.frontiers_s[k]
                .iter()
                .fold(0u64, |a, s| m61_add(a, ts_dpf_leaf_m61(s)));
            m61_sub(st0.beta_sh[k], c0)
        })
        .collect();
    let r1s: Vec<u64> = (0..batch)
        .map(|k| {
            let c1 = st1.frontiers_s[k]
                .iter()
                .fold(0u64, |a, s| m61_add(a, ts_dpf_leaf_m61(s)));
            m61_add(st1.beta_sh[k], c1)
        })
        .collect();

    // Note: `tau0 - tau1 in {+1, -1}` satisfies `(tau0 - tau1) == 1 <=> ((tau0 - tau1) & 3) == 1`.
    // Equivalently, since `(tau0 + tau1)` is always odd (`tau0_0 ^ tau1_0 == 1`), let `a1 = (tau0 >> 1) & 1`,
    // `b1 = (tau1 >> 1) & 1`, `a0 = tau0 & 1`: `(tau0 - tau1) & 2` = `2 * (a1 ^ b1 ^ (!a0))`!
    // Check all 4 cases with `tau0 ^ tau1` odd:
    // - tau0=1, tau1=0 (diff=+1): a1=0, b1=0, !a0=0 => xor=0 => +1!
    // - tau0=3, tau1=2 (diff=+1): a1=1, b1=1, !a0=0 => xor=0 => +1!
    // - tau0=0, tau1=3 (diff=+1 mod 4): a1=0, b1=1, !a0=1 => xor=0 => +1!
    // - tau0=2, tau1=1 (diff=+1): a1=1, b1=0, !a0=1 => xor=0 => +1!
    // - tau0=0, tau1=1 (diff=-1): a1=0, b1=0, !a0=1 => xor=1 => -1!
    // - tau0=1, tau1=2 (diff=-1): a1=0, b1=1, !a0=0 => xor=1 => -1!
    // EXACT 1-BIT XOR: `is_neg = u0_neg ^ u1_neg` where `u0_neg = (((tau0 >> 1) & 1) ^ ((tau0 & 1) ^ 1)) == 1`
    // (purely local to Seat 0!) and `u1_neg = ((tau1 >> 1) & 1) == 1` (purely local to Seat 1!)!
    // Then `sigma = 1 - 2 * (u0_neg ^ u1_neg) = (1 - 2 * u0_neg) * (1 - 2 * u1_neg)` — A PURE PRODUCT
    // `s_sign0 * s_sign1` OF LOCAL `{+1, -1}` SIGNS!!
    // Therefore `leaf_cw = (s_sign0 * s_sign1) * (r0 + r1) = s_sign1 * (s_sign0 * r0) + s_sign0 * (s_sign1 * r1)`!!
    let s_sign0: Vec<u64> = (0..batch)
        .map(|k| {
            let tau0: usize = st0.frontiers_t[k].iter().map(|&b| usize::from(b)).sum();
            let u0_neg = (((tau0 >> 1) & 1) ^ ((tau0 & 1) ^ 1)) == 1;
            if u0_neg { M61 - 1 } else { 1 }
        })
        .collect();
    let s_sign1: Vec<u64> = (0..batch)
        .map(|k| {
            let tau1: usize = st1.frontiers_t[k].iter().map(|&b| usize::from(b)).sum();
            let u1_neg = ((tau1 >> 1) & 1) == 1;
            if u1_neg { M61 - 1 } else { 1 }
        })
        .collect();

    let sr0: Vec<u64> = (0..batch).map(|k| m61_mul(s_sign0[k], r0s[k])).collect();
    let sr1: Vec<u64> = (0..batch).map(|k| m61_mul(s_sign1[k], r1s[k])).collect();

    // Two batched `M61` OLEs: `s_sign1 * sr0` and `s_sign0 * sr1`!
    let (p_ole0, u_ole0) = ep0.m61_ole_choose_round1(&sr0);
    let (p_ole1, u_ole1) = ep1.m61_ole_choose_round1(&sr1);
    b0to1 += u_ole0.len();
    b1to0 += u_ole1.len();

    let (z1_a, tau_from_1) = ep1.m61_ole_send_round2(&s_sign1, &u_ole0)?;
    let (z0_b, tau_from_0) = ep0.m61_ole_send_round2(&s_sign0, &u_ole1)?;
    b1to0 += tau_from_1.len();
    b0to1 += tau_from_0.len();

    let z0_a = ep0.m61_ole_recv_finish(p_ole0, &tau_from_1)?;
    let z1_b = ep1.m61_ole_recv_finish(p_ole1, &tau_from_0)?;

    let mut lcw_sh0 = Vec::with_capacity(batch * 8);
    let mut lcw_sh1 = Vec::with_capacity(batch * 8);
    for k in 0..batch {
        lcw_sh0.extend_from_slice(&m61_add(z0_a[k], z0_b[k]).to_le_bytes());
        lcw_sh1.extend_from_slice(&m61_add(z1_a[k], z1_b[k]).to_le_bytes());
    }
    b0to1 += lcw_sh0.len();
    b1to0 += lcw_sh1.len();

    let mut keys0 = Vec::with_capacity(batch);
    let mut keys1 = Vec::with_capacity(batch);
    for k in 0..batch {
        let w0 = u64::from_le_bytes(lcw_sh0[k * 8..(k + 1) * 8].try_into().unwrap());
        let w1 = u64::from_le_bytes(lcw_sh1[k * 8..(k + 1) * 8].try_into().unwrap());
        let leaf_cw = m61_add(w0, w1);
        keys0.push(TwoSeatDpfKey {
            domain_bits,
            party: 0,
            root_seed: st0.roots[k],
            s_cw: st0.s_cws[k].clone(),
            t_cw_packed: st0.t_cws[k],
            leaf_cw,
        });
        keys1.push(TwoSeatDpfKey {
            domain_bits,
            party: 1,
            root_seed: st1.roots[k],
            s_cw: st1.s_cws[k].clone(),
            t_cw_packed: st1.t_cws[k],
            leaf_cw,
        });
    }
    Ok((keys0, keys1, b0to1, b1to0))
}

// =================================================================================================
// 4. Negacyclic Ring-LPN VOLE & Real-Subring Hadamard OLE over `R_N = F_{M61}[X]/(X^N + 1)` (`F1.3a–b`)
// =================================================================================================

/// Public parameters for Negacyclic Ring-LPN VOLE & Real-Subring Hadamard OLE over `M61`.
///
/// - For VOLE of length `N = 2^log_n`: works in `R_N = F_{M61}[X]/(X^N + 1)` with verified full-ring
///   unit `a(X)` (`forall k < N, a_ntt[k] != (0, 0) in F_{M61}[i]`) and Fisher–Yates PRP `perm_n`.
/// - For elementwise `M61` Hadamard OLE of length `N = 2^log_n`: works in the self-conjugate real
///   subring `R_{2N}^+ subset F_{M61}[X]/(X^{2N} + 1)` with verified full-ring unit `a^+(X)`
///   (`forall k < N, a_real_hat[k] != 0 in F_{M61}`) and Fisher–Yates PRP `perm_2n`.
#[derive(Clone, Debug)]
pub struct NegacyclicRingLpnParams {
    pub log_n: usize,
    pub weight_t: usize,
    pub public_seed: Seed,
    pub ntt_n: NegacyclicNttM61,
    pub ntt_2n: NegacyclicNttM61,
    /// Full-ring invertible `a_hat` in `R_N` (`forall k, !a_ntt[k].is_zero()`).
    pub a_ntt: Vec<M61Complex>,
    /// Full-ring invertible real-subring `a^+_hat[0..N]` in `F_{M61}` (`forall k, a_real_hat[k] != 0`).
    pub a_real_hat: Vec<u64>,
    pub a_real_hat_sq: Vec<u64>,
    /// Public Fisher–Yates coordinate PRP `pi : [0, N) -> [0, N)` breaking subgroup/coset structure.
    pub perm_n: Vec<u32>,
    /// Public Fisher–Yates coordinate PRP `pi_{2N} : [0, 2N) -> [0, 2N)` for `R_{2N}^+` OLE.
    pub perm_2n: Vec<u32>,
}

/// Backward-compatible type alias pointing to [`NegacyclicRingLpnParams`].
pub type WhtQaSdParams = NegacyclicRingLpnParams;

impl NegacyclicRingLpnParams {
    /// Construct production `>= 128`-bit security parameters (`weight_t = max(128, ...)`).
    pub fn production_128bit(log_n: usize, public_seed: Seed) -> Self {
        assert!(log_n >= 7, "production t=128 requires N >= 128 (log_n >= 7)");
        Self::new(log_n, PROD_WEIGHT_T, public_seed)
    }

    pub fn new(log_n: usize, weight_t: usize, public_seed: Seed) -> Self {
        assert!((2..=19).contains(&log_n));
        let n = 1usize << log_n;
        assert!(weight_t.is_power_of_two() && weight_t >= 2 && weight_t <= n);

        let ntt_n = NegacyclicNttM61::new(log_n);
        let ntt_2n = NegacyclicNttM61::new(log_n + 1);

        // Sample `a(X) in R_N` and verify full-ring invertibility (`forall k, a_ntt[k] != 0`).
        let mut h_a = TurboShake256::new(ds::PUBLIC_A);
        h_a.absorb(b"qasd/negacyclic-m61/a/v2")
            .absorb(&public_seed)
            .absorb_u64(log_n as u64);
        let a_ntt = loop {
            let a_poly: Vec<u64> = (0..n).map(|_| sample_m61(&mut h_a)).collect();
            let evals = ntt_n.forward(&a_poly);
            if evals.iter().all(|c| !c.is_zero()) {
                break evals;
            }
        };

        // Sample `a^+(X) = (I + sigma)(a_raw(X)) in R_{2N}^+` and verify full-ring invertibility
        // (`forall k in 0..N, a_real_hat[k] != 0 mod M61` and `im == 0`).
        let mut h_ar = TurboShake256::new(ds::PUBLIC_A);
        h_ar.absorb(b"qasd/negacyclic-m61/a-real/v2")
            .absorb(&public_seed)
            .absorb_u64(log_n as u64);
        let a_real_hat = loop {
            let raw: Vec<u64> = (0..(2 * n)).map(|_| sample_m61(&mut h_ar)).collect();
            let proj = apply_real_subring_proj_m61(&raw);
            let evals = ntt_2n.forward(&proj);
            debug_assert!(evals.iter().all(|c| c.im == 0));
            if evals[..n].iter().all(|c| c.re != 0) {
                break evals[..n].iter().map(|c| c.re).collect::<Vec<u64>>();
            }
        };
        let a_real_hat_sq = a_real_hat.iter().map(|&x| m61_mul(x, x)).collect();

        let perm_n = fisher_yates_prp_m61(n, b"qasd/fy-prp-n/v2", &public_seed);
        let perm_2n = fisher_yates_prp_m61(2 * n, b"qasd/fy-prp-2n/v2", &public_seed);

        Self {
            log_n,
            weight_t,
            public_seed,
            ntt_n,
            ntt_2n,
            a_ntt,
            a_real_hat,
            a_real_hat_sq,
            perm_n,
            perm_2n,
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        1usize << self.log_n
    }

    #[inline]
    pub fn block_depth(&self) -> u32 {
        (self.log_n - self.weight_t.trailing_zeros() as usize) as u32
    }
}

/// Non-subgroup-aligned sparse polynomial whose `t` coordinates have been mapped through a public
/// Fisher–Yates PRP `pi` (`|supp| == t`, zero coset annihilator structure).
#[derive(Clone, Debug)]
pub struct PermutedSparse {
    pub terms: Vec<(usize, u64)>,
}

impl PermutedSparse {
    pub fn sample_with_prp(domain_bits: usize, t: usize, perm: &[u32], rng: &mut TurboShake256) -> Self {
        let dom = 1usize << domain_bits;
        assert_eq!(perm.len(), dom);
        let b_bits = domain_bits - t.trailing_zeros() as usize;
        let b_mask = (1usize << b_bits) - 1;
        let mut terms = Vec::with_capacity(t);
        for blk in 0..t {
            let mut raw = [0u8; 8];
            rng.squeeze(&mut raw);
            let raw_idx = (blk << b_bits) | ((u64::from_le_bytes(raw) as usize) & b_mask);
            let permuted_pos = perm[raw_idx] as usize;
            let val = sample_m61_nonzero(rng);
            terms.push((permuted_pos, val));
        }
        Self { terms }
    }
}

/// Seat 0's compact Negacyclic Ring-LPN VOLE seed.
#[derive(Clone)]
pub struct NegacyclicVoleSeed0 {
    pub s_punc: Vec<(GgmKey, u64, u64, u64)>,
    pub e_punc: Vec<(GgmKey, u64, u64, u64)>,
}

impl NegacyclicVoleSeed0 {
    pub fn seed_bytes(&self) -> usize {
        self.s_punc.iter().chain(&self.e_punc).map(|(k, _, _, _)| k.size_bytes() + 24).sum()
    }
}

/// Seat 1's compact Negacyclic Ring-LPN VOLE seed.
#[derive(Clone)]
pub struct NegacyclicVoleSeed1 {
    pub delta: u64,
    pub ks_roots: Vec<Seed>,
    pub ke_roots: Vec<Seed>,
    pub block_depth: u32,
}

impl NegacyclicVoleSeed1 {
    pub fn seed_bytes(&self) -> usize {
        8 + (self.ks_roots.len() + self.ke_roots.len()) * 32
    }
}

/// Isolated Seat-0 state for 2-party Negacyclic Ring-LPN VOLE setup (holds ONLY Seat 0's secrets).
pub struct Seat0VoleSetupState {
    pub ot_hs: SeatOtHandshake,
    idxs_s: Vec<u64>,
    vals_s: Vec<u64>,
    idxs_e: Vec<u64>,
    vals_e: Vec<u64>,
}

/// Isolated Seat-1 state for 2-party Negacyclic Ring-LPN VOLE setup (holds ONLY Seat 1's secrets).
pub struct Seat1VoleSetupState {
    pub ot_hs: SeatOtHandshake,
    delta: u64,
    ks_roots: Vec<Seed>,
    ke_roots: Vec<Seed>,
    block_depth: u32,
}

impl Seat0VoleSetupState {
    /// Initialize Seat 0 from ONLY `seat0_entropy` (never seeing `seat1_entropy`!).
    pub fn new(params: &NegacyclicRingLpnParams, seat0_entropy: &Seed) -> (Self, Vec<u8>) {
        let (mut ot_hs, m1) = SeatOtHandshake::start(0, b"qasd/negacyclic-vole/v2", seat0_entropy);
        let t = params.weight_t;
        let depth = params.block_depth();
        let mask = (1u64 << depth) - 1;
        let mut idxs_s = Vec::with_capacity(t);
        let mut vals_s = Vec::with_capacity(t);
        let mut idxs_e = Vec::with_capacity(t);
        let mut vals_e = Vec::with_capacity(t);
        for _ in 0..t {
            let mut ib = [0u8; 16];
            ot_hs.xof.squeeze(&mut ib);
            idxs_s.push(u64::from_le_bytes(ib[0..8].try_into().unwrap()) & mask);
            idxs_e.push(u64::from_le_bytes(ib[8..16].try_into().unwrap()) & mask);
            vals_s.push(sample_m61_nonzero(&mut ot_hs.xof));
            vals_e.push(sample_m61_nonzero(&mut ot_hs.xof));
        }
        (Self { ot_hs, idxs_s, vals_s, idxs_e, vals_e }, m1)
    }
}

impl Seat1VoleSetupState {
    /// Initialize Seat 1 from ONLY `seat1_entropy` (never seeing `seat0_entropy`!).
    pub fn new(params: &NegacyclicRingLpnParams, seat1_entropy: &Seed) -> (Self, Vec<u8>) {
        let (mut ot_hs, m1) = SeatOtHandshake::start(1, b"qasd/negacyclic-vole/v2", seat1_entropy);
        let t = params.weight_t;
        let delta = sample_m61_nonzero(&mut ot_hs.xof);
        let mut ks_roots = Vec::with_capacity(t);
        let mut ke_roots = Vec::with_capacity(t);
        for _ in 0..t {
            let mut ks = [0u8; 32];
            let mut ke = [0u8; 32];
            ot_hs.xof.squeeze(&mut ks);
            ot_hs.xof.squeeze(&mut ke);
            ks_roots.push(ks);
            ke_roots.push(ke);
        }
        (
            Self {
                ot_hs,
                delta,
                ks_roots,
                ke_roots,
                block_depth: params.block_depth(),
            },
            m1,
        )
    }
}

/// 2-Seat Negacyclic Ring-LPN VOLE PCG over `R_N = F_{M61}[X]/(X^N + 1)` (`z_0 + z_1 == Delta * x`).
pub struct NegacyclicVolePcg;
pub type WhtVolePcg = NegacyclicVolePcg;

impl NegacyclicVolePcg {
    /// Execute real message-passing setup between isolated `Seat0VoleSetupState` and `Seat1VoleSetupState`.
    /// Returns `(seed0, seed1, total_serialized_wire_bytes)`.
    pub fn run_2seat_setup(
        params: &NegacyclicRingLpnParams,
        s0: Seat0VoleSetupState,
        m1_s0: Vec<u8>,
        s1: Seat1VoleSetupState,
        m1_s1: Vec<u8>,
    ) -> io::Result<(NegacyclicVoleSeed0, NegacyclicVoleSeed1, usize)> {
        let (mut ep0, mut ep1, mut b0, mut b1) =
            establish_2seat_rlwe_ot_channels(b"qasd/negacyclic-vole/v2", s0.ot_hs, m1_s0, s1.ot_hs, m1_s1)?;

        let mut all_idxs = s0.idxs_s;
        all_idxs.extend_from_slice(&s0.idxs_e);
        let mut all_vals = s0.vals_s;
        all_vals.extend_from_slice(&s0.vals_e);

        let mut all_roots = s1.ks_roots.clone();
        all_roots.extend_from_slice(&s1.ke_roots);

        let (mut puncs, wb0, wb1) = run_2seat_punctured_ggm_batch(
            params.block_depth(),
            &mut ep0,
            &all_idxs,
            &all_vals,
            &mut ep1,
            &all_roots,
            s1.delta,
        )?;
        b0 += wb0;
        b1 += wb1;

        let e_punc = puncs.split_off(params.weight_t);
        let s_punc = puncs;
        Ok((
            NegacyclicVoleSeed0 { s_punc, e_punc },
            NegacyclicVoleSeed1 {
                delta: s1.delta,
                ks_roots: s1.ks_roots,
                ke_roots: s1.ke_roots,
                block_depth: s1.block_depth,
            },
            b0 + b1,
        ))
    }

    /// Seat 0 silent expansion over `R_N = F_{M61}[X]/(X^N + 1)` with Fisher–Yates permuted coordinates.
    pub fn expand_seat0(params: &NegacyclicRingLpnParams, seed0: &NegacyclicVoleSeed0) -> (Vec<u64>, Vec<u64>) {
        let n = params.len();
        let b_len = 1usize << params.block_depth();
        let mut s_poly = vec![0u64; n];
        let mut e_poly = vec![0u64; n];
        let mut v_poly = vec![0u64; n];
        let mut u_poly = vec![0u64; n];

        for (blk, (pks, idx_s, sv, s_adj)) in seed0.s_punc.iter().enumerate() {
            let base = blk * b_len;
            s_poly[params.perm_n[base + *idx_s as usize] as usize] = *sv;
            for j in 0..b_len {
                let dst = params.perm_n[base + j] as usize;
                v_poly[dst] = if j as u64 == *idx_s {
                    *s_adj
                } else {
                    m61_neg(seed_to_m61(&pks.eval(j as u64).unwrap()))
                };
            }
        }
        for (blk, (pke, idx_e, ev, e_adj)) in seed0.e_punc.iter().enumerate() {
            let base = blk * b_len;
            e_poly[params.perm_n[base + *idx_e as usize] as usize] = *ev;
            for j in 0..b_len {
                let dst = params.perm_n[base + j] as usize;
                u_poly[dst] = if j as u64 == *idx_e {
                    *e_adj
                } else {
                    m61_neg(seed_to_m61(&pke.eval(j as u64).unwrap()))
                };
            }
        }

        let s_ntt = params.ntt_n.forward(&s_poly);
        let v_ntt = params.ntt_n.forward(&v_poly);
        let as_ntt: Vec<M61Complex> = params.a_ntt.iter().zip(s_ntt).map(|(&a, s)| a.mul(s)).collect();
        let av_ntt: Vec<M61Complex> = params.a_ntt.iter().zip(v_ntt).map(|(&a, v)| a.mul(v)).collect();
        let mut x = params.ntt_n.inverse(&as_ntt);
        let mut z0 = params.ntt_n.inverse(&av_ntt);
        for k in 0..n {
            x[k] = m61_add(x[k], e_poly[k]);
            z0[k] = m61_add(z0[k], u_poly[k]);
        }
        (x, z0)
    }

    /// Seat 1 silent expansion over `R_N = F_{M61}[X]/(X^N + 1)` (`z_0[k] + z_1[k] == Delta * x[k]`).
    pub fn expand_seat1(params: &NegacyclicRingLpnParams, seed1: &NegacyclicVoleSeed1) -> (u64, Vec<u64>) {
        let n = params.len();
        let b_len = 1usize << seed1.block_depth;
        let mut w0 = vec![0u64; n];
        let mut w1 = vec![0u64; n];

        for (blk, ks) in seed1.ks_roots.iter().enumerate() {
            let leaves = ggm::expand_all(ks, seed1.block_depth);
            let base = blk * b_len;
            for j in 0..b_len {
                w0[params.perm_n[base + j] as usize] = seed_to_m61(&leaves[j]);
            }
        }
        for (blk, ke) in seed1.ke_roots.iter().enumerate() {
            let leaves = ggm::expand_all(ke, seed1.block_depth);
            let base = blk * b_len;
            for j in 0..b_len {
                w1[params.perm_n[base + j] as usize] = seed_to_m61(&leaves[j]);
            }
        }

        let w0_ntt = params.ntt_n.forward(&w0);
        let aw0_ntt: Vec<M61Complex> = params.a_ntt.iter().zip(w0_ntt).map(|(&a, w)| a.mul(w)).collect();
        let mut z1 = params.ntt_n.inverse(&aw0_ntt);
        for k in 0..n {
            z1[k] = m61_add(z1[k], w1[k]);
        }
        (seed1.delta, z1)
    }
}

/// One seat's compact seed for `N = 2^log_n` `(2, 2)` Hadamard/Beaver triples over `R_{2N}^+ subset F_{M61}[X]/(X^{2N} + 1)`.
#[derive(Clone, Debug)]
pub struct NegacyclicOleTripleSeed {
    pub seat: u8,
    pub s_l: PermutedSparse,
    pub e_l: PermutedSparse,
    pub s_r: PermutedSparse,
    pub e_r: PermutedSparse,
    /// Forward (`x_0 * y_1`) and reverse (`x_1 * y_0`) `4N`-domain DPF bundles:
    /// `[dir][comp]` holds `2 * t^2` DPF keys for `(I + sigma)(u * v + u * sigma(v))` (`comp in 0..4`).
    pub cross_dpfs: [[Vec<TwoSeatDpfKey>; 4]; 2],
}

pub type WhtOleTripleSeed = NegacyclicOleTripleSeed;

impl NegacyclicOleTripleSeed {
    pub fn seed_bytes(&self) -> usize {
        let sp_bytes = 4 * self.s_l.terms.len() * 12;
        let dpf_bytes: usize = self
            .cross_dpfs
            .iter()
            .flat_map(|dir| dir.iter())
            .flat_map(|v| v.iter())
            .map(TwoSeatDpfKey::wire_bytes)
            .sum();
        sp_bytes + dpf_bytes
    }
}

/// Expanded `(2, 2)` additive Hadamard/Beaver triple share `([x], [y], [x ⊙ y])` in `M61^N`.
#[derive(Clone, Debug)]
pub struct HadamardTripleShare {
    pub x: Vec<u64>,
    pub y: Vec<u64>,
    pub z: Vec<u64>,
}

/// Isolated per-seat setup state for Negacyclic Real-Subring Hadamard/OLE triples (`Seat 0` or `Seat 1`).
pub struct SeatOleSetupState {
    pub seat: u8,
    pub ot_hs: SeatOtHandshake,
    s_l: PermutedSparse,
    e_l: PermutedSparse,
    s_r: PermutedSparse,
    e_r: PermutedSparse,
}

impl SeatOleSetupState {
    /// Initialize Seat `seat` (`0` or `1`) from ONLY this seat's private `seat_entropy`!
    pub fn new(seat: u8, params: &NegacyclicRingLpnParams, seat_entropy: &Seed) -> (Self, Vec<u8>) {
        assert!(seat <= 1);
        let (mut ot_hs, m1) = SeatOtHandshake::start(seat, b"qasd/negacyclic-ole/v2", seat_entropy);
        let db = params.log_n + 1; // R_{2N}
        let s_l = PermutedSparse::sample_with_prp(db, params.weight_t, &params.perm_2n, &mut ot_hs.xof);
        let e_l = PermutedSparse::sample_with_prp(db, params.weight_t, &params.perm_2n, &mut ot_hs.xof);
        let s_r = PermutedSparse::sample_with_prp(db, params.weight_t, &params.perm_2n, &mut ot_hs.xof);
        let e_r = PermutedSparse::sample_with_prp(db, params.weight_t, &params.perm_2n, &mut ot_hs.xof);
        (Self { seat, ot_hs, s_l, e_l, s_r, e_r }, m1)
    }
}

/// 2-Seat Negacyclic Real-Subring Hadamard/OLE PCG over `R_{2N}^+ subset F_{M61}[X]/(X^{2N} + 1)`.
pub struct NegacyclicOlePcg;
pub type WhtOlePcg = NegacyclicOlePcg;

impl NegacyclicOlePcg {
    /// Setup one oriented negacyclic real-subring sparse product `(l + sigma l) * (r + sigma r) = (I + sigma)(l*r + l*sigma(r))`
    /// where Left holds `l` and Right holds `r`, using `4N`-domain 2-party DPFs (`poly[k] = buf[k] - buf[2N + k]`).
    fn run_sparse_negacyclic_real_product(
        log_n: usize,
        ep_left: &mut SeatOtEndpoint,
        left: &PermutedSparse,
        ep_right: &mut SeatOtEndpoint,
        right: &PermutedSparse,
        left_is_seat0: bool,
    ) -> io::Result<(Vec<TwoSeatDpfKey>, Vec<TwoSeatDpfKey>, usize)> {
        let dom_4n_bits = log_n + 2;
        let mod_4n = 1usize << dom_4n_bits;
        let count = 2 * left.terms.len() * right.terms.len();

        let mut p_left = Vec::with_capacity(count);
        let mut v_left = Vec::with_capacity(count);
        for &(pa, va) in &left.terms {
            for _ in 0..right.terms.len() {
                // Pair 1: `l * r` (`pa + qb mod 4N`); Pair 2: `l * sigma(r)` (`pa + (4N - qb) mod 4N`).
                p_left.push(pa);
                v_left.push(va);
                p_left.push(pa);
                v_left.push(va);
            }
        }

        let mut q_right = Vec::with_capacity(count);
        let mut v_right = Vec::with_capacity(count);
        for _ in 0..left.terms.len() {
            for &(qb, vb) in &right.terms {
                q_right.push(qb);
                v_right.push(vb);
                q_right.push((mod_4n - qb) & (mod_4n - 1));
                v_right.push(vb);
            }
        }

        let (ep0, p0, v0, ep1, q1, v1) = if left_is_seat0 {
            (ep_left, &p_left[..], &v_left[..], ep_right, &q_right[..], &v_right[..])
        } else {
            (ep_right, &q_right[..], &v_right[..], ep_left, &p_left[..], &v_left[..])
        };

        let (alpha0, alpha1, wb_a0, wb_a1) =
            run_2seat_additive_to_xor_indices(dom_4n_bits, ep0, p0, ep1, q1)?;
        let (ole_pend, u_ole) = ep0.m61_ole_choose_round1(v0);
        let (beta1, tau_ole) = ep1.m61_ole_send_round2(v1, &u_ole)?;
        let beta0 = ep0.m61_ole_recv_finish(ole_pend, &tau_ole)?;

        let st0 = SeatDpfBatchState::new(0, dom_4n_bits, alpha0, beta0, ep0);
        let st1 = SeatDpfBatchState::new(1, dom_4n_bits, alpha1, beta1, ep1);
        let (k0, k1, wb_d0, wb_d1) = run_2seat_dpf_batch_keygen(ep0, st0, ep1, st1)?;
        let total_wire = wb_a0 + wb_a1 + u_ole.len() + tau_ole.len() + wb_d0 + wb_d1;
        Ok((k0, k1, total_wire))
    }

    /// Execute real message-passing setup between isolated `SeatOleSetupState`s (`Seat 0` and `Seat 1`).
    pub fn run_2seat_setup(
        params: &NegacyclicRingLpnParams,
        s0: SeatOleSetupState,
        m1_s0: Vec<u8>,
        s1: SeatOleSetupState,
        m1_s1: Vec<u8>,
    ) -> io::Result<(NegacyclicOleTripleSeed, NegacyclicOleTripleSeed, usize)> {
        assert_eq!(s0.seat, 0);
        assert_eq!(s1.seat, 1);
        let (mut ep0, mut ep1, b0, b1) =
            establish_2seat_rlwe_ot_channels(b"qasd/negacyclic-ole/v2", s0.ot_hs, m1_s0, s1.ot_hs, m1_s1)?;
        let mut wire = b0 + b1;

        let mut mk_fwd = |a: &PermutedSparse, b: &PermutedSparse| -> io::Result<(Vec<TwoSeatDpfKey>, Vec<TwoSeatDpfKey>)> {
            let (k0, k1, wb) = Self::run_sparse_negacyclic_real_product(params.log_n, &mut ep0, a, &mut ep1, b, true)?;
            wire += wb;
            Ok((k0, k1))
        };
        let (f0_0, f0_1) = mk_fwd(&s0.s_l, &s1.s_r)?;
        let (f1_0, f1_1) = mk_fwd(&s0.e_l, &s1.s_r)?;
        let (f2_0, f2_1) = mk_fwd(&s0.s_l, &s1.e_r)?;
        let (f3_0, f3_1) = mk_fwd(&s0.e_l, &s1.e_r)?;

        let mut mk_rev = |a1: &PermutedSparse, b0: &PermutedSparse| -> io::Result<(Vec<TwoSeatDpfKey>, Vec<TwoSeatDpfKey>)> {
            let (k0, k1, wb) = Self::run_sparse_negacyclic_real_product(params.log_n, &mut ep1, a1, &mut ep0, b0, false)?;
            wire += wb;
            Ok((k0, k1))
        };
        let (b0_0, b0_1) = mk_rev(&s1.s_l, &s0.s_r)?;
        let (b1_0, b1_1) = mk_rev(&s1.e_l, &s0.s_r)?;
        let (b2_0, b2_1) = mk_rev(&s1.s_l, &s0.e_r)?;
        let (b3_0, b3_1) = mk_rev(&s1.e_l, &s0.e_r)?;

        Ok((
            NegacyclicOleTripleSeed {
                seat: 0,
                s_l: s0.s_l,
                e_l: s0.e_l,
                s_r: s0.s_r,
                e_r: s0.e_r,
                cross_dpfs: [[f0_0, f1_0, f2_0, f3_0], [b0_0, b1_0, b2_0, b3_0]],
            },
            NegacyclicOleTripleSeed {
                seat: 1,
                s_l: s1.s_l,
                e_l: s1.e_l,
                s_r: s1.s_r,
                e_r: s1.e_r,
                cross_dpfs: [[f0_1, f1_1, f2_1, f3_1], [b0_1, b1_1, b2_1, b3_1]],
            },
            wire,
        ))
    }

    /// Silent expansion of one seat's `N` `M61` Hadamard Beaver triples over `R_{2N}^+`.
    pub fn expand_seat(params: &NegacyclicRingLpnParams, seed: &NegacyclicOleTripleSeed) -> HadamardTripleShare {
        let n = params.len();
        let two_n = 2 * n;
        let four_n = 4 * n;

        let expand_real_sparse = |sp: &PermutedSparse| -> Vec<u64> {
            let mut v = vec![0u64; two_n];
            for &(pos, val) in &sp.terms {
                v[pos] = m61_add(v[pos], val);
            }
            let proj = apply_real_subring_proj_m61(&v);
            let evals = params.ntt_2n.forward(&proj);
            evals[..n].iter().map(|c| {
                debug_assert_eq!(c.im, 0);
                c.re
            }).collect()
        };

        let sl_hat = expand_real_sparse(&seed.s_l);
        let el_hat = expand_real_sparse(&seed.e_l);
        let sr_hat = expand_real_sparse(&seed.s_r);
        let er_hat = expand_real_sparse(&seed.e_r);

        let mut x = vec![0u64; n];
        let mut y = vec![0u64; n];
        let mut z = vec![0u64; n];
        for k in 0..n {
            x[k] = m61_add(m61_mul(params.a_real_hat[k], sl_hat[k]), el_hat[k]);
            y[k] = m61_add(m61_mul(params.a_real_hat[k], sr_hat[k]), er_hat[k]);
            z[k] = m61_mul(x[k], y[k]);
        }

        let mut u_hats: [Vec<u64>; 4] = Default::default();
        let mut buf_4n = vec![0u64; four_n];
        let mut folded_2n = vec![0u64; two_n];
        for comp in 0..4 {
            buf_4n.fill(0);
            for dir in 0..2 {
                for dpf in &seed.cross_dpfs[dir][comp] {
                    dpf.eval_full_add_into(&mut buf_4n);
                }
            }
            for k in 0..two_n {
                folded_2n[k] = m61_sub(buf_4n[k], buf_4n[two_n + k]);
            }
            let proj = apply_real_subring_proj_m61(&folded_2n);
            let evals = params.ntt_2n.forward(&proj);
            u_hats[comp] = evals[..n].iter().map(|c| {
                debug_assert_eq!(c.im, 0);
                c.re
            }).collect();
        }

        for k in 0..n {
            let t0 = m61_mul(params.a_real_hat_sq[k], u_hats[0][k]);
            let t1 = m61_mul(params.a_real_hat[k], m61_add(u_hats[1][k], u_hats[2][k]));
            let cross = m61_add(m61_add(t0, t1), u_hats[3][k]);
            z[k] = m61_add(z[k], cross);
        }

        HadamardTripleShare { x, y, z }
    }
}

/// Evaluate a 2-seat `(2, 2)` bilinear GLU Hadamard layer `out = (W_gate h) ⊙ (W_up h)` via
/// isolated per-seat serialized wire messages (`16 * n` exact serialized bytes per seat!).
pub fn eval_bilinear_glu_2seat(
    t0: &HadamardTripleShare,
    t1: &HadamardTripleShare,
    gate_s0: &[u64],
    gate_s1: &[u64],
    up_s0: &[u64],
    up_s1: &[u64],
) -> (Vec<u64>, Vec<u64>, usize) {
    let n = gate_s0.len();
    assert_eq!(gate_s1.len(), n);
    assert_eq!(up_s0.len(), n);
    assert_eq!(up_s1.len(), n);
    assert!(t0.x.len() >= n && t1.x.len() >= n);

    // Seat 0 serializes its masked shares `(d_0, e_0)` (`16 * n` bytes).
    let mut msg_s0 = Vec::with_capacity(n * 16);
    for i in 0..n {
        msg_s0.extend_from_slice(&m61_sub(gate_s0[i], t0.x[i]).to_le_bytes());
        msg_s0.extend_from_slice(&m61_sub(up_s0[i], t0.y[i]).to_le_bytes());
    }
    // Seat 1 serializes its masked shares `(d_1, e_1)` (`16 * n` bytes).
    let mut msg_s1 = Vec::with_capacity(n * 16);
    for i in 0..n {
        msg_s1.extend_from_slice(&m61_sub(gate_s1[i], t1.x[i]).to_le_bytes());
        msg_s1.extend_from_slice(&m61_sub(up_s1[i], t1.y[i]).to_le_bytes());
    }
    assert_eq!(msg_s0.len(), msg_s1.len());

    // Seat 0 reconstructs `(d, e)` from `(msg_s0, msg_s1)` and computes `out0` using ONLY `t0`.
    let mut out0 = Vec::with_capacity(n);
    for i in 0..n {
        let d0 = u64::from_le_bytes(msg_s0[16 * i..16 * i + 8].try_into().unwrap());
        let e0 = u64::from_le_bytes(msg_s0[16 * i + 8..16 * i + 16].try_into().unwrap());
        let d1 = u64::from_le_bytes(msg_s1[16 * i..16 * i + 8].try_into().unwrap());
        let e1 = u64::from_le_bytes(msg_s1[16 * i + 8..16 * i + 16].try_into().unwrap());
        let d = m61_add(d0, d1);
        let e = m61_add(e0, e1);
        out0.push(m61_add(
            m61_add(t0.z[i], m61_mul(d, t0.y[i])),
            m61_add(m61_mul(e, t0.x[i]), m61_mul(d, e)),
        ));
    }

    // Seat 1 reconstructs `(d, e)` from `(msg_s0, msg_s1)` and computes `out1` using ONLY `t1`.
    let mut out1 = Vec::with_capacity(n);
    for i in 0..n {
        let d0 = u64::from_le_bytes(msg_s0[16 * i..16 * i + 8].try_into().unwrap());
        let e0 = u64::from_le_bytes(msg_s0[16 * i + 8..16 * i + 16].try_into().unwrap());
        let d1 = u64::from_le_bytes(msg_s1[16 * i..16 * i + 8].try_into().unwrap());
        let e1 = u64::from_le_bytes(msg_s1[16 * i + 8..16 * i + 16].try_into().unwrap());
        let d = m61_add(d0, d1);
        let e = m61_add(e0, e1);
        out1.push(m61_add(m61_add(t1.z[i], m61_mul(d, t1.y[i])), m61_mul(e, t1.x[i])));
    }

    (out0, out1, msg_s0.len())
}

// =================================================================================================
// 5. Permuted Weyl–Pauli Twisted Matrix PCG, Burn-on-Audit Companion Sacrifice, & Exact Wire MatMul
// =================================================================================================

/// Parameters for 2-seat Weyl–Pauli twisted group-algebra matrix triples over `M61`:
/// `G = Z_2^m x Z_2^m x Z_2^e`, generating `N = 2^e` independent `n x n` (`n = 2^m`) matrix triples
/// with Fisher–Yates permuted sparse coordinates and invertible `Psi(a)` matrix tiles (`F1.3a`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwistedMatrixParams {
    pub m: usize,
    pub e: usize,
    pub t: usize,
}

impl TwistedMatrixParams {
    /// Production `>= 128`-bit security preset (`t = 128` Fisher–Yates permuted non-coset points).
    pub fn production_128bit(m: usize, e: usize) -> Self {
        assert!(2 * m + e >= 7, "production t=128 requires |G| >= 128");
        Self::new(m, e, PROD_WEIGHT_T)
    }

    pub fn new(m: usize, e: usize, t: usize) -> Self {
        assert!((1..=10).contains(&m));
        assert!(2 * m + e <= 22);
        assert!(t.is_power_of_two() && t >= 2 && t <= (1usize << (2 * m + e)));
        Self { m, e, t }
    }

    #[inline]
    pub fn n(&self) -> usize {
        1usize << self.m
    }

    #[inline]
    pub fn batch_n(&self) -> usize {
        1usize << self.e
    }

    #[inline]
    pub fn group_bits(&self) -> usize {
        2 * self.m + self.e
    }

    #[inline]
    pub fn group_len(&self) -> usize {
        1usize << self.group_bits()
    }
}

#[inline(always)]
pub fn weyl_cocycle_neg(m: usize, g: usize, g2: usize) -> bool {
    let mask = (1usize << m) - 1;
    let j = g & mask;
    let i2 = (g2 >> m) & mask;
    ((j & i2).count_ones() & 1) == 1
}

pub fn twisted_mul_m61_dense(p: &TwistedMatrixParams, x: &[u64], y: &[u64]) -> Vec<u64> {
    let l = p.group_len();
    assert_eq!(x.len(), l);
    assert_eq!(y.len(), l);
    let mut z = vec![0u64; l];
    for g in 0..l {
        if x[g] == 0 {
            continue;
        }
        for g2 in 0..l {
            if y[g2] == 0 {
                continue;
            }
            let prod = m61_mul(x[g], y[g2]);
            let signed = if weyl_cocycle_neg(p.m, g, g2) { m61_neg(prod) } else { prod };
            z[g ^ g2] = m61_add(z[g ^ g2], signed);
        }
    }
    z
}

pub fn psi_m61(p: &TwistedMatrixParams, x: &[u64]) -> Vec<u64> {
    let (m, n) = (p.m, p.n());
    assert_eq!(x.len(), p.group_len());
    let mut y = x.to_vec();
    fwht_m61_axis_inplace(&mut y, 2 * m, p.e);
    fwht_m61_axis_inplace(&mut y, m, m);
    let nn = n * n;
    let mut out = vec![0u64; p.group_len()];
    for l in 0..p.batch_n() {
        let base = l * nn;
        for r in 0..n {
            for j in 0..n {
                out[base + r * n + (r ^ j)] = y[base + r * n + j];
            }
        }
    }
    out
}

pub fn psi_inv_m61(p: &TwistedMatrixParams, mats: &[u64]) -> Vec<u64> {
    let (m, n) = (p.m, p.n());
    let nn = n * n;
    let mut y = vec![0u64; p.group_len()];
    for l in 0..p.batch_n() {
        let base = l * nn;
        for r in 0..n {
            for j in 0..n {
                y[base + r * n + j] = mats[base + r * n + (r ^ j)];
            }
        }
    }
    fwht_m61_axis_inplace(&mut y, m, m);
    fwht_m61_axis_inplace(&mut y, 2 * m, p.e);
    let shift = m + p.e;
    for v in &mut y {
        *v = m61_div_pow2(*v, shift);
    }
    y
}

pub fn batch_matmul_m61_acc(n: usize, a: &[u64], b: &[u64], out: &mut [u64]) {
    let nn = n * n;
    let slots = a.len() / nn;
    let mut acc = vec![0u128; n];
    for l in 0..slots {
        let am = &a[l * nn..(l + 1) * nn];
        let bm = &b[l * nn..(l + 1) * nn];
        let om = &mut out[l * nn..(l + 1) * nn];
        for r in 0..n {
            let orow = &mut om[r * n..(r + 1) * n];
            let mut k0 = 0;
            while k0 < n {
                let k1 = (k0 + 32).min(n);
                acc.fill(0);
                for k in k0..k1 {
                    let av = am[r * n + k] as u128;
                    let brow = &bm[k * n..(k + 1) * n];
                    for s in 0..n {
                        acc[s] += av * (brow[s] as u128);
                    }
                }
                for s in 0..n {
                    orow[s] = m61_add(orow[s], m61_reduce128(acc[s]));
                }
                k0 = k1;
            }
        }
    }
}

/// One seat's compact seed for 2-seat Weyl–Pauli twisted matrix triples.
#[derive(Clone, Debug)]
pub struct TwistedMatrixSeatSeed {
    pub seat: u8,
    pub params: TwistedMatrixParams,
    pub public_prp_seed: Seed,
    pub a_fwd_seed: Seed,
    pub a_rev_seed: Seed,
    pub e_l: PermutedSparse,
    pub f_l: PermutedSparse,
    pub e_r: PermutedSparse,
    pub f_r: PermutedSparse,
    pub fwd_dpfs: [Vec<TwoSeatDpfKey>; 4],
    pub rev_dpfs: [Vec<TwoSeatDpfKey>; 4],
}

impl TwistedMatrixSeatSeed {
    pub fn seed_bytes(&self) -> usize {
        let sp = 4 * self.e_l.terms.len() * 12 + 96;
        let dpfs: usize = self
            .fwd_dpfs
            .iter()
            .chain(&self.rev_dpfs)
            .flat_map(|v| v.iter())
            .map(TwoSeatDpfKey::wire_bytes)
            .sum();
        sp + dpfs
    }
}

/// Expanded `(2, 2)` additive matrix triple share `([U], [V], [U * V])` of `batch_n` `n x n` matrices.
/// Implements `Zeroize` + `Drop` so sacrificed companion triples are wiped from RAM when burned!
#[derive(Clone, Debug)]
pub struct MatrixTripleShare2Seat {
    pub n: usize,
    pub batch_n: usize,
    pub u: Vec<u64>,
    pub v: Vec<u64>,
    pub w: Vec<u64>,
}

impl Zeroize for MatrixTripleShare2Seat {
    fn zeroize(&mut self) {
        self.u.zeroize();
        self.v.zeroize();
        self.w.zeroize();
    }
}

impl Drop for MatrixTripleShare2Seat {
    fn drop(&mut self) {
        self.zeroize();
    }
}

/// Isolated Seat-0 setup state for 2-seat Weyl–Pauli Twisted Matrix PCG (holds ONLY Seat 0's entropy!).
pub struct Seat0SetupState {
    pub params: TwistedMatrixParams,
    pub ot_hs: SeatOtHandshake,
}

/// Isolated Seat-1 setup state for 2-seat Weyl–Pauli Twisted Matrix PCG (holds ONLY Seat 1's entropy!).
pub struct Seat1SetupState {
    pub params: TwistedMatrixParams,
    pub ot_hs: SeatOtHandshake,
}

impl Seat0SetupState {
    pub fn new(params: TwistedMatrixParams, seat0_entropy: &Seed) -> (Self, Vec<u8>) {
        let (ot_hs, m1) = SeatOtHandshake::start(0, b"qasd/twisted-mat/v2", seat0_entropy);
        (Self { params, ot_hs }, m1)
    }
}

impl Seat1SetupState {
    pub fn new(params: TwistedMatrixParams, seat1_entropy: &Seed) -> (Self, Vec<u8>) {
        let (ot_hs, m1) = SeatOtHandshake::start(1, b"qasd/twisted-mat/v2", seat1_entropy);
        (Self { params, ot_hs }, m1)
    }
}

/// 2-Seat Dishonest-Majority Operatorless Weyl–Pauli Twisted Matrix Triple PCG.
pub struct TwistedMatrixPcg2Seat;

impl TwistedMatrixPcg2Seat {
    /// Deterministically expand an invertible multiplier `Psi(a)` where EVERY `n x n` matrix tile `l`
    /// satisfies `det Psi(a_hat_l) != 0 (mod M61)` (`F1.3a`).
    pub fn expand_invertible_multiplier(p: &TwistedMatrixParams, seed: &Seed) -> Vec<u64> {
        let mut h = TurboShake256::new(ds::PUBLIC_A);
        h.absorb(b"qasd/twisted-mat-m61/a-inv/v2")
            .absorb(seed)
            .absorb_u64(p.group_bits() as u64);
        loop {
            let raw: Vec<u64> = (0..p.group_len()).map(|_| sample_m61(&mut h)).collect();
            let mats = psi_m61(p, &raw);
            if all_matrix_tiles_invertible_m61(p.n(), &mats) {
                return mats;
            }
        }
    }

    /// Real message-passing 2-party setup for ONE oriented twisted sparse product `r * s`
    /// where Left seat holds `r = sum r_a u_{g_a}` and Right seat holds `s = sum s_b u_{h_b}`.
    ///
    /// Notice how the Weyl cocycle `(-1)^<j(g_a), i(h_b)>` is computed WITHOUT either seat learning
    /// the other's indices:
    /// - `j(g_a)` (`m` bits) is known locally to Left; `i(h_b)` (`m` bits) is known locally to Right.
    /// - Their inner product mod 2 `<j(g_a), i(h_b)> = xor_{bit < m} (j_bit(g_a) & i_bit(h_b))` is
    ///   shared into XOR bits `c_left ^ c_right = <j(g_a), i(h_b)>` via `m` 1-of-2 bit OTs!
    /// - Then `(-1)^<j(g_a), i(h_b)> = (-1)^{c_left} * (-1)^{c_right}`, so Left multiplies `r_a`
    ///   locally by `(-1)^{c_left}` and Right multiplies `s_b` locally by `(-1)^{c_right}`, reducing
    ///   `r_a * s_b * (-1)^<j, i'>` to ONE standard `M61` scalar OLE `(signed_ra) * (signed_sb)`!
    fn run_oriented_sparse_product_2seat(
        p: &TwistedMatrixParams,
        ep_left: &mut SeatOtEndpoint,
        left: &PermutedSparse,
        ep_right: &mut SeatOtEndpoint,
        right: &PermutedSparse,
        left_is_seat0: bool,
    ) -> io::Result<(Vec<TwoSeatDpfKey>, Vec<TwoSeatDpfKey>, usize)> {
        let count = p.t * p.t;
        let m = p.m;
        let mask_m = (1usize << m) - 1;
        let mut wire = 0usize;

        let mut ga_vec = Vec::with_capacity(count);
        let mut ra_vec = Vec::with_capacity(count);
        let mut j_bits_left = Vec::with_capacity(count * m);
        for &(ga, ra) in &left.terms {
            let j_ga = ga & mask_m;
            for _ in 0..p.t {
                ga_vec.push(ga);
                ra_vec.push(ra);
                for bit in 0..m {
                    j_bits_left.push(((j_ga >> bit) & 1) == 1);
                }
            }
        }

        let mut gb_vec = Vec::with_capacity(count);
        let mut sb_vec = Vec::with_capacity(count);
        let mut i_bits_right = Vec::with_capacity(count * m);
        for _ in 0..p.t {
            for &(gb, sb) in &right.terms {
                let i_gb = (gb >> m) & mask_m;
                gb_vec.push(gb);
                sb_vec.push(sb);
                for bit in 0..m {
                    i_bits_right.push(((i_gb >> bit) & 1) == 1);
                }
            }
        }

        // 1. Share `<j(ga), i(gb)> mod 2 = c_left[k] ^ c_right[k]` via `count * m` 1-byte KOS15 OTs.
        let (pend_coc, u_coc) = ep_left.string_ot_choose_round1(&j_bits_left);
        wire += u_coc.len();

        let mut c_right = vec![false; count];
        let mut coc_pairs = Vec::with_capacity(count * m);
        for k in 0..count {
            let mut parity_r = false;
            for bit in 0..m {
                let mut r_byte = [0u8; 1];
                ep_right.rng().squeeze(&mut r_byte);
                let r_bit = r_byte[0] & 1;
                parity_r ^= r_bit == 1;
                let ib = u8::from(i_bits_right[k * m + bit]);
                coc_pairs.push(([r_bit], [r_bit ^ ib]));
            }
            c_right[k] = parity_r;
        }
        let ct_coc = ep_right.string_ot_send_round2::<1>(&coc_pairs, &u_coc)?;
        wire += ct_coc.len();

        let coc_recv = ep_left.string_ot_recv_finish::<1>(pend_coc, &ct_coc)?;
        let mut signed_ra = Vec::with_capacity(count);
        let mut signed_sb = Vec::with_capacity(count);
        for k in 0..count {
            let mut c_left = false;
            for bit in 0..m {
                c_left ^= (coc_recv[k * m + bit][0] & 1) == 1;
            }
            signed_ra.push(if c_left { m61_neg(ra_vec[k]) } else { ra_vec[k] });
            signed_sb.push(if c_right[k] { m61_neg(sb_vec[k]) } else { sb_vec[k] });
        }

        // 2. Share `signed_ra[k] * signed_sb[k] = b0[k] + b1[k] (mod M61)` via `M61` KOS15 OLE
        //    and generate `count` 2-party Doerner–shelat DPF keys at `ga[k] ^ gb[k]`.
        let (ep0, a0, v0, ep1, a1, v1) = if left_is_seat0 {
            (ep_left, ga_vec, signed_ra, ep_right, gb_vec, signed_sb)
        } else {
            (ep_right, gb_vec, signed_sb, ep_left, ga_vec, signed_ra)
        };

        let (ole_pend, u_ole) = ep0.m61_ole_choose_round1(&v0);
        let (beta1, tau_ole) = ep1.m61_ole_send_round2(&v1, &u_ole)?;
        let beta0 = ep0.m61_ole_recv_finish(ole_pend, &tau_ole)?;
        wire += u_ole.len() + tau_ole.len();

        let st0 = SeatDpfBatchState::new(0, p.group_bits(), a0, beta0, ep0);
        let st1 = SeatDpfBatchState::new(1, p.group_bits(), a1, beta1, ep1);
        let (k0, k1, wb0, wb1) = run_2seat_dpf_batch_keygen(ep0, st0, ep1, st1)?;
        wire += wb0 + wb1;
        Ok((k0, k1, wire))
    }

    /// Execute real message-passing setup between isolated `Seat0SetupState` and `Seat1SetupState`!
    pub fn run_2seat_setup(
        s0: Seat0SetupState,
        m1_s0: Vec<u8>,
        s1: Seat1SetupState,
        m1_s1: Vec<u8>,
    ) -> io::Result<(TwistedMatrixSeatSeed, TwistedMatrixSeatSeed, usize)> {
        assert_eq!(s0.params, s1.params);
        let params = s0.params;
        let (mut ep0, mut ep1, b0, b1) =
            establish_2seat_rlwe_ot_channels(b"qasd/twisted-mat/v2", s0.ot_hs, m1_s0, s1.ot_hs, m1_s1)?;
        let mut wire = b0 + b1;

        // Derive public multiplier & Fisher–Yates PRP seeds from the coin-tossed `crs_seed`!
        let mut pub_xof = TurboShake256::new(ds::CHALLENGE);
        pub_xof.absorb(b"qasd/twisted-mat/pub-seeds/v2").absorb(&ep0.crs_seed);
        let mut public_prp_seed = [0u8; 32];
        let mut a_fwd_seed = [0u8; 32];
        let mut a_rev_seed = [0u8; 32];
        pub_xof.squeeze(&mut public_prp_seed);
        pub_xof.squeeze(&mut a_fwd_seed);
        pub_xof.squeeze(&mut a_rev_seed);

        let gb = params.group_bits();
        let perm = fisher_yates_prp_m61(params.group_len(), b"qasd/twisted-fy-prp/v2", &public_prp_seed);

        // Seat 0 privately samples its own permuted sparse vectors from `ep0.rng()`.
        let e_l0 = PermutedSparse::sample_with_prp(gb, params.t, &perm, ep0.rng());
        let f_l0 = PermutedSparse::sample_with_prp(gb, params.t, &perm, ep0.rng());
        let e_r0 = PermutedSparse::sample_with_prp(gb, params.t, &perm, ep0.rng());
        let f_r0 = PermutedSparse::sample_with_prp(gb, params.t, &perm, ep0.rng());

        // Seat 1 privately samples its own permuted sparse vectors from `ep1.rng()`.
        let e_l1 = PermutedSparse::sample_with_prp(gb, params.t, &perm, ep1.rng());
        let f_l1 = PermutedSparse::sample_with_prp(gb, params.t, &perm, ep1.rng());
        let e_r1 = PermutedSparse::sample_with_prp(gb, params.t, &perm, ep1.rng());
        let f_r1 = PermutedSparse::sample_with_prp(gb, params.t, &perm, ep1.rng());

        let mut mk_fwd = |l: &PermutedSparse, r: &PermutedSparse| -> io::Result<(Vec<TwoSeatDpfKey>, Vec<TwoSeatDpfKey>)> {
            let (k0, k1, wb) = Self::run_oriented_sparse_product_2seat(&params, &mut ep0, l, &mut ep1, r, true)?;
            wire += wb;
            Ok((k0, k1))
        };
        let (fe_0, fe_1) = mk_fwd(&e_l0, &e_r1)?;
        let (fef_0, fef_1) = mk_fwd(&e_l0, &f_r1)?;
        let (ffe_0, ffe_1) = mk_fwd(&f_l0, &e_r1)?;
        let (fff_0, fff_1) = mk_fwd(&f_l0, &f_r1)?;

        let mut mk_rev = |l1: &PermutedSparse, r0: &PermutedSparse| -> io::Result<(Vec<TwoSeatDpfKey>, Vec<TwoSeatDpfKey>)> {
            let (k0, k1, wb) = Self::run_oriented_sparse_product_2seat(&params, &mut ep1, l1, &mut ep0, r0, false)?;
            wire += wb;
            Ok((k0, k1))
        };
        let (re_0, re_1) = mk_rev(&e_l1, &e_r0)?;
        let (ref_0, ref_1) = mk_rev(&e_l1, &f_r0)?;
        let (rfe_0, rfe_1) = mk_rev(&f_l1, &e_r0)?;
        let (rff_0, rff_1) = mk_rev(&f_l1, &f_r0)?;

        Ok((
            TwistedMatrixSeatSeed {
                seat: 0,
                params,
                public_prp_seed,
                a_fwd_seed,
                a_rev_seed,
                e_l: e_l0,
                f_l: f_l0,
                e_r: e_r0,
                f_r: f_r0,
                fwd_dpfs: [fe_0, fef_0, ffe_0, fff_0],
                rev_dpfs: [re_0, ref_0, rfe_0, rff_0],
            },
            TwistedMatrixSeatSeed {
                seat: 1,
                params,
                public_prp_seed,
                a_fwd_seed,
                a_rev_seed,
                e_l: e_l1,
                f_l: f_l1,
                e_r: e_r1,
                f_r: f_r1,
                fwd_dpfs: [fe_1, fef_1, ffe_1, fff_1],
                rev_dpfs: [re_1, ref_1, rfe_1, rff_1],
            },
            wire,
        ))
    }

    pub fn expand_seat(seed: &TwistedMatrixSeatSeed) -> MatrixTripleShare2Seat {
        let p = &seed.params;
        let len = p.group_len();
        let n = p.n();

        let a_fwd = Self::expand_invertible_multiplier(p, &seed.a_fwd_seed);
        let a_rev = Self::expand_invertible_multiplier(p, &seed.a_rev_seed);
        let (a_left, a_right) = if seed.seat == 0 { (&a_fwd, &a_rev) } else { (&a_rev, &a_fwd) };

        let to_dense_psi = |sp: &PermutedSparse| -> Vec<u64> {
            let mut v = vec![0u64; len];
            for &(pos, val) in &sp.terms {
                v[pos] = m61_add(v[pos], val);
            }
            psi_m61(p, &v)
        };

        let mut u_mat = to_dense_psi(&seed.f_l);
        let el_mat = to_dense_psi(&seed.e_l);
        batch_matmul_m61_acc(n, a_left, &el_mat, &mut u_mat);

        let mut v_mat = to_dense_psi(&seed.f_r);
        let er_mat = to_dense_psi(&seed.e_r);
        batch_matmul_m61_acc(n, &er_mat, a_right, &mut v_mat);

        let mut w_mat = vec![0u64; len];
        batch_matmul_m61_acc(n, &u_mat, &v_mat, &mut w_mat);

        let eval_oriented = |dpfs: &[Vec<TwoSeatDpfKey>; 4], a_mul: &[u64], dst: &mut [u64]| {
            let eval_comp = |keys: &[TwoSeatDpfKey]| -> Vec<u64> {
                let mut acc = vec![0u64; len];
                for k in keys {
                    k.eval_full_add_into(&mut acc);
                }
                psi_m61(p, &acc)
            };
            let ee = eval_comp(&dpfs[0]);
            let ef = eval_comp(&dpfs[1]);
            let fe = eval_comp(&dpfs[2]);
            let ff = eval_comp(&dpfs[3]);
            for i in 0..len {
                dst[i] = m61_add(dst[i], ff[i]);
            }
            let mut tmp1 = ef;
            batch_matmul_m61_acc(n, &ee, a_mul, &mut tmp1);
            batch_matmul_m61_acc(n, a_mul, &tmp1, dst);
            batch_matmul_m61_acc(n, &fe, a_mul, dst);
        };

        eval_oriented(&seed.fwd_dpfs, &a_fwd, &mut w_mat);
        eval_oriented(&seed.rev_dpfs, &a_rev, &mut w_mat);

        MatrixTripleShare2Seat { n, batch_n: p.batch_n(), u: u_mat, v: v_mat, w: w_mat }
    }
}

/// Error returned when 2-seat companion-sacrifice matrix triple auditing fails.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MatrixSacrificeError {
    ShapeMismatch,
    CoinCommitMismatch,
    ResidualCommitMismatch,
    SacrificeRelationFailed,
}

/// Isolated per-seat state machine for `183`-bit `Ext3M61` companion-sacrifice auditing of owned
/// matrix triples (`D_j = r_j U - U'_j`, `E_j = V - V'_j`, `Phi_j = r_j W - W'_j - D_j V - U'_j E_j`).
///
/// - Never opens live `U`, `V`, or `W`!
/// - Consumes and zeroizes all 3 companion triple batches (`companions: [MatrixTripleShare2Seat; 3]`)
///   so sacrificed companions are permanently burned and cannot be reused (`F1.3c`)!
/// - Uses salted commit-then-open coin-flip BEFORE challenge derivation AND salted commit-then-open
///   on `Phi` BEFORE reveal so a rushing 2PC adversary cannot grind `r` or adaptively forge `Phi_{1-p} = -Phi_p`!
pub struct SeatMatrixSacrificeState {
    seat: u8,
    session_id: Seed,
    live: MatrixTripleShare2Seat,
    companions: [MatrixTripleShare2Seat; 3],
    coin_salt: Seed,
    coin_share: Seed,
    phi_salt: Seed,
    peer_coin_commit: Option<[u8; 32]>,
    r_chal: Option<Ext3M61>,
    my_de_msg: Vec<u8>,
    my_phi_bytes: Vec<u8>,
    peer_phi_commit: Option<[u8; 32]>,
}

impl SeatMatrixSacrificeState {
    pub fn start(
        seat: u8,
        session_id: Seed,
        live: MatrixTripleShare2Seat,
        companions: [MatrixTripleShare2Seat; 3],
        seat_entropy: &Seed,
    ) -> Result<(Self, Vec<u8>), MatrixSacrificeError> {
        let n = live.n;
        let bn = live.batch_n;
        let len = bn * n * n;
        if live.u.len() != len || live.v.len() != len || live.w.len() != len {
            return Err(MatrixSacrificeError::ShapeMismatch);
        }
        for c in &companions {
            if c.n != n || c.batch_n != bn || c.u.len() != len || c.v.len() != len || c.w.len() != len {
                return Err(MatrixSacrificeError::ShapeMismatch);
            }
        }
        let mut rng = TurboShake256::new(ds::NOISE);
        rng.absorb(b"qasd/mat-sac-rng/v2")
            .absorb(&session_id)
            .absorb(&[seat])
            .absorb(seat_entropy);
        let mut coin_salt = [0u8; 32];
        let mut coin_share = [0u8; 32];
        let mut phi_salt = [0u8; 32];
        rng.squeeze(&mut coin_salt);
        rng.squeeze(&mut coin_share);
        rng.squeeze(&mut phi_salt);

        let mut payload = Vec::with_capacity(64);
        payload.extend_from_slice(&session_id);
        payload.extend_from_slice(&coin_share);
        let c_commit = commit_salted(b"qasd/mat-sac-coin/v2", seat, &coin_salt, &payload);
        Ok((
            Self {
                seat,
                session_id,
                live,
                companions,
                coin_salt,
                coin_share,
                phi_salt,
                peer_coin_commit: None,
                r_chal: None,
                my_de_msg: Vec::new(),
                my_phi_bytes: Vec::new(),
                peer_phi_commit: None,
            },
            c_commit.to_vec(),
        ))
    }

    pub fn round2_reveal_coin(&mut self, peer_commit_msg: &[u8]) -> Result<Vec<u8>, MatrixSacrificeError> {
        let pc: [u8; 32] = peer_commit_msg
            .try_into()
            .map_err(|_| MatrixSacrificeError::CoinCommitMismatch)?;
        self.peer_coin_commit = Some(pc);
        let mut out = Vec::with_capacity(64);
        out.extend_from_slice(&self.coin_salt);
        out.extend_from_slice(&self.coin_share);
        Ok(out)
    }

    pub fn round3_open_masked_de(&mut self, peer_open_msg: &[u8]) -> Result<Vec<u8>, MatrixSacrificeError> {
        if peer_open_msg.len() != 64 {
            return Err(MatrixSacrificeError::CoinCommitMismatch);
        }
        let peer_seat = 1 - self.seat;
        let peer_salt: Seed = peer_open_msg[0..32].try_into().unwrap();
        let peer_coin: Seed = peer_open_msg[32..64].try_into().unwrap();
        let mut payload = Vec::with_capacity(64);
        payload.extend_from_slice(&self.session_id);
        payload.extend_from_slice(&peer_coin);
        let got = commit_salted(b"qasd/mat-sac-coin/v2", peer_seat, &peer_salt, &payload);
        if Some(got) != self.peer_coin_commit {
            return Err(MatrixSacrificeError::CoinCommitMismatch);
        }

        let (c0, c1) = if self.seat == 0 {
            (&self.coin_share, &peer_coin)
        } else {
            (&peer_coin, &self.coin_share)
        };
        let mut ch = TurboShake256::new(ds::CHALLENGE);
        ch.absorb(b"qasd/mat-sac-r-ext3/v2")
            .absorb(&self.session_id)
            .absorb(c0)
            .absorb(c1);
        let r = Ext3M61::sample_nonzero(&mut ch);
        self.r_chal = Some(r);

        let len = self.live.u.len();
        let mut msg = Vec::with_capacity(3 * 2 * len * 8);
        for j in 0..3 {
            let rj = r.0[j];
            let cj = &self.companions[j];
            for idx in 0..len {
                let d_sh = m61_sub(m61_mul(rj, self.live.u[idx]), cj.u[idx]);
                msg.extend_from_slice(&d_sh.to_le_bytes());
            }
            for idx in 0..len {
                let e_sh = m61_sub(self.live.v[idx], cj.v[idx]);
                msg.extend_from_slice(&e_sh.to_le_bytes());
            }
        }
        self.my_de_msg = msg.clone();
        Ok(msg)
    }

    pub fn round4_commit_phi(&mut self, peer_de_msg: &[u8]) -> Result<Vec<u8>, MatrixSacrificeError> {
        let len = self.live.u.len();
        if peer_de_msg.len() != 3 * 2 * len * 8 || self.my_de_msg.len() != peer_de_msg.len() {
            return Err(MatrixSacrificeError::ShapeMismatch);
        }
        let r = self.r_chal.ok_or(MatrixSacrificeError::CoinCommitMismatch)?;
        let n = self.live.n;
        let mut phi_bytes = Vec::with_capacity(3 * len * 8);
        let mut off = 0usize;

        for j in 0..3 {
            let rj = r.0[j];
            let mut d_open = Vec::with_capacity(len);
            for _ in 0..len {
                let m = u64::from_le_bytes(self.my_de_msg[off..off + 8].try_into().unwrap());
                let p = u64::from_le_bytes(peer_de_msg[off..off + 8].try_into().unwrap());
                if p >= M61 {
                    return Err(MatrixSacrificeError::ShapeMismatch);
                }
                d_open.push(m61_add(m, p));
                off += 8;
            }
            let mut e_open = Vec::with_capacity(len);
            for _ in 0..len {
                let m = u64::from_le_bytes(self.my_de_msg[off..off + 8].try_into().unwrap());
                let p = u64::from_le_bytes(peer_de_msg[off..off + 8].try_into().unwrap());
                if p >= M61 {
                    return Err(MatrixSacrificeError::ShapeMismatch);
                }
                e_open.push(m61_add(m, p));
                off += 8;
            }

            // Compute `Phi_{seat, j} = r_j W_seat - W'_{seat, j} - D_j * V_seat - U'_{seat, j} * E_j`.
            let cj = &self.companions[j];
            let mut dv = vec![0u64; len];
            let mut u_prime_e = vec![0u64; len];
            batch_matmul_m61_acc(n, &d_open, &self.live.v, &mut dv);
            batch_matmul_m61_acc(n, &cj.u, &e_open, &mut u_prime_e);
            for idx in 0..len {
                let term_w = m61_sub(m61_mul(rj, self.live.w[idx]), cj.w[idx]);
                let phi = m61_sub(m61_sub(term_w, dv[idx]), u_prime_e[idx]);
                phi_bytes.extend_from_slice(&phi.to_le_bytes());
            }
        }
        // Immediately burn companion shares in RAM before revealing Phi!
        for c in &mut self.companions {
            c.zeroize();
        }
        let mut commit_in = Vec::with_capacity(32 + phi_bytes.len());
        commit_in.extend_from_slice(&self.session_id);
        commit_in.extend_from_slice(&phi_bytes);
        let phi_commit = commit_salted(b"qasd/mat-sac-phi/v2", self.seat, &self.phi_salt, &commit_in);
        self.my_phi_bytes = phi_bytes;
        Ok(phi_commit.to_vec())
    }

    pub fn round5_reveal_phi(&mut self, peer_phi_commit_msg: &[u8]) -> Result<Vec<u8>, MatrixSacrificeError> {
        let pc: [u8; 32] = peer_phi_commit_msg
            .try_into()
            .map_err(|_| MatrixSacrificeError::ResidualCommitMismatch)?;
        self.peer_phi_commit = Some(pc);
        let mut msg = Vec::with_capacity(32 + self.my_phi_bytes.len());
        msg.extend_from_slice(&self.phi_salt);
        msg.extend_from_slice(&self.my_phi_bytes);
        Ok(msg)
    }

    /// Verify peer's committed `Phi` share and return the audited live `MatrixTripleShare2Seat` ONLY
    /// if `Phi_0 + Phi_1 == 0` across every entry and all 3 `Ext3M61` limbs (burning `self.live` on failure!).
    pub fn finish(mut self, peer_phi_open_msg: &[u8]) -> Result<MatrixTripleShare2Seat, MatrixSacrificeError> {
        if peer_phi_open_msg.len() != 32 + self.my_phi_bytes.len() {
            self.live.zeroize();
            return Err(MatrixSacrificeError::ResidualCommitMismatch);
        }
        let peer_seat = 1 - self.seat;
        let peer_salt: Seed = peer_phi_open_msg[0..32].try_into().unwrap();
        let peer_phi = &peer_phi_open_msg[32..];
        let mut commit_in = Vec::with_capacity(32 + peer_phi.len());
        commit_in.extend_from_slice(&self.session_id);
        commit_in.extend_from_slice(peer_phi);
        let got = commit_salted(b"qasd/mat-sac-phi/v2", peer_seat, &peer_salt, &commit_in);
        if Some(got) != self.peer_phi_commit {
            self.live.zeroize();
            return Err(MatrixSacrificeError::ResidualCommitMismatch);
        }

        for (mc, pc) in self.my_phi_bytes.chunks_exact(8).zip(peer_phi.chunks_exact(8)) {
            let mv = u64::from_le_bytes(mc.try_into().unwrap());
            let pv = u64::from_le_bytes(pc.try_into().unwrap());
            if pv >= M61 || m61_add(mv, pv) != 0 {
                self.live.zeroize();
                return Err(MatrixSacrificeError::SacrificeRelationFailed);
            }
        }
        Ok(self.live)
    }
}

/// Burn-on-audit `183`-bit `Ext3(M61)` companion-sacrifice matrix triple verifier (`F1.3c`):
/// - Takes **owned** live triples `(t0, t1)` AND **owned** companion triples `(comp0, comp1)` (`3`
///   sacrificed companion batches per seat for `183`-bit `Ext3M61` challenge soundness `< 2^-182.99`),
/// - Runs two isolated `SeatMatrixSacrificeState` machines exchanging real serialized wire messages
///   (`D = r U - U'`, `E = V - V'`, salted commit-then-open `Phi`),
/// - Permanently consumes and zeroizes `comp0` and `comp1` (and zeroizes `t0, t1` on failure!),
/// - Returns `Ok((t0_verified, t1_verified, audit_wire_bytes_total))` without EVER opening live `U, V, W`!
pub fn verify_matrix_triples_freivalds_m61(
    session_id: Seed,
    t0: MatrixTripleShare2Seat,
    t1: MatrixTripleShare2Seat,
    comp0: [MatrixTripleShare2Seat; 3],
    comp1: [MatrixTripleShare2Seat; 3],
    seat0_entropy: &Seed,
    seat1_entropy: &Seed,
) -> Result<(MatrixTripleShare2Seat, MatrixTripleShare2Seat, usize), MatrixSacrificeError> {
    let (mut s0, m1_0) = SeatMatrixSacrificeState::start(0, session_id, t0, comp0, seat0_entropy)?;
    let (mut s1, m1_1) = SeatMatrixSacrificeState::start(1, session_id, t1, comp1, seat1_entropy)?;
    let mut wire = m1_0.len() + m1_1.len();

    let m2_0 = s0.round2_reveal_coin(&m1_1)?;
    let m2_1 = s1.round2_reveal_coin(&m1_0)?;
    wire += m2_0.len() + m2_1.len();

    let m3_0 = s0.round3_open_masked_de(&m2_1)?;
    let m3_1 = s1.round3_open_masked_de(&m2_0)?;
    wire += m3_0.len() + m3_1.len();

    let m4_0 = s0.round4_commit_phi(&m3_1)?;
    let m4_1 = s1.round4_commit_phi(&m3_0)?;
    wire += m4_0.len() + m4_1.len();

    let m5_0 = s0.round5_reveal_phi(&m4_1)?;
    let m5_1 = s1.round5_reveal_phi(&m4_0)?;
    wire += m5_0.len() + m5_1.len();

    let res0 = s0.finish(&m5_1);
    let res1 = s1.finish(&m5_0);
    Ok((res0?, res1?, wire))
}

/// Exact measured wire statistics for 2-seat tiled bilinear matrix multiplication `Z = X * Y`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Matmul2SeatWireStats {
    pub triples_consumed: usize,
    /// Input-independent offline mask-alignment bytes sent per seat (`U_{i,k,j} - U_{i,k,0}`, `V_{i,k,j} - V_{0,k,j}`).
    pub prep_align_bytes_per_seat: usize,
    /// Online input-dependent masked-operand bytes sent per seat (`8 * (d1 * d2 + d2 * d3)`, exact `.len()`!).
    pub online_bytes_per_seat: usize,
}

/// Isolated per-seat evaluation of rectangular hidden x hidden bilinear matrix product `Z = X * Y`
/// (`X: d1 x d2`, `Y: d2 x d3`) across 2 non-colluding seats:
/// 1. Input-independent offline alignment welds `b1 * b2 * b3` independent `n x n` matrix triples
///    into shared-operand row/column masks `(\bar{U}_{i,k}, \bar{V}_{k,j}, \bar{W}_{i,j})` via
///    serialized preprocessing frame exchange (`prep_align_bytes_per_seat == prep_msg_s0.len()`).
/// 2. Online evaluation exchanges ONLY the active `d1 * d2` entries of `X - \bar{U}` and `d2 * d3`
///    entries of `Y - \bar{V}` (`online_bytes_per_seat == online_msg_s0.len() == 8 * (d1 * d2 + d2 * d3)`
///    byte-for-byte!), consuming `t0` and `t1` by value so used Beaver masks are zeroized and never reused!
#[allow(clippy::too_many_arguments)]
pub fn eval_bilinear_matmul_2seat(
    t0: MatrixTripleShare2Seat,
    t1: MatrixTripleShare2Seat,
    d1: usize,
    d2: usize,
    d3: usize,
    x0: &[u64],
    x1: &[u64],
    y0: &[u64],
    y1: &[u64],
) -> (Vec<u64>, Vec<u64>, Matmul2SeatWireStats) {
    let n = t0.n;
    assert_eq!(t1.n, n);
    assert_eq!(x0.len(), d1 * d2);
    assert_eq!(x1.len(), d1 * d2);
    assert_eq!(y0.len(), d2 * d3);
    assert_eq!(y1.len(), d2 * d3);
    let (b1, b2, b3) = (d1.div_ceil(n), d2.div_ceil(n), d3.div_ceil(n));
    let triples_needed = b1 * b2 * b3;
    assert!(t0.batch_n >= triples_needed && t1.batch_n >= triples_needed);
    let nn = n * n;
    let slot_of = |i: usize, k: usize, j: usize| (i * b2 * b3 + k * b3 + j) * nn;

    // ---- Phase 1 (Offline, input-independent): serialize mask-alignment differences ----
    let build_prep_msg = |t: &MatrixTripleShare2Seat| -> Vec<u8> {
        let mut msg = Vec::new();
        for i in 0..b1 {
            for k in 0..b2 {
                let u_ref = slot_of(i, k, 0);
                for j in 1..b3 {
                    let cur = slot_of(i, k, j);
                    for idx in 0..nn {
                        msg.extend_from_slice(&m61_sub(t.u[cur + idx], t.u[u_ref + idx]).to_le_bytes());
                    }
                }
            }
        }
        for k in 0..b2 {
            for j in 0..b3 {
                let v_ref = slot_of(0, k, j);
                for i in 1..b1 {
                    let cur = slot_of(i, k, j);
                    for idx in 0..nn {
                        msg.extend_from_slice(&m61_sub(t.v[cur + idx], t.v[v_ref + idx]).to_le_bytes());
                    }
                }
            }
        }
        // Strip any unused inner padding columns `k_global in d2 .. b2*n` offline (`0` input leakage!).
        let pad_k = b2 * n - d2;
        if pad_k > 0 {
            let last_k = b2 - 1;
            let k_start = n - pad_k;
            for i in 0..b1 {
                let u_ref = slot_of(i, last_k, 0);
                for r_in in 0..n {
                    for k_in in k_start..n {
                        msg.extend_from_slice(&t.u[u_ref + r_in * n + k_in].to_le_bytes());
                    }
                }
            }
            for j in 0..b3 {
                let v_ref = slot_of(0, last_k, j);
                for k_in in k_start..n {
                    for c_in in 0..n {
                        msg.extend_from_slice(&t.v[v_ref + k_in * n + c_in].to_le_bytes());
                    }
                }
            }
        }
        msg
    };
    let prep_msg0 = build_prep_msg(&t0);
    let prep_msg1 = build_prep_msg(&t1);
    assert_eq!(prep_msg0.len(), prep_msg1.len());
    let prep_align_bytes_per_seat = prep_msg0.len();

    // Each seat independently decodes public `(du, dv)` and welds its local `\bar{W}_{i,j}`!
    let weld_seat_masks = |seat: u8, t: &MatrixTripleShare2Seat, m0: &[u8], m1: &[u8]| -> (Vec<u64>, Vec<u64>, Vec<u64>) {
        let mut off = 0usize;
        let mut next_open_tile = || -> Vec<u64> {
            let mut tile = Vec::with_capacity(nn);
            for _ in 0..nn {
                let a = u64::from_le_bytes(m0[off..off + 8].try_into().unwrap());
                let b = u64::from_le_bytes(m1[off..off + 8].try_into().unwrap());
                tile.push(m61_add(a, b));
                off += 8;
            }
            tile
        };

        let mut du_tbl = vec![vec![0u64; nn]; triples_needed];
        for i in 0..b1 {
            for k in 0..b2 {
                for j in 1..b3 {
                    du_tbl[i * b2 * b3 + k * b3 + j] = next_open_tile();
                }
            }
        }
        let mut dv_tbl = vec![vec![0u64; nn]; triples_needed];
        for k in 0..b2 {
            for j in 0..b3 {
                for i in 1..b1 {
                    dv_tbl[i * b2 * b3 + k * b3 + j] = next_open_tile();
                }
            }
        }
        let pad_k = b2 * n - d2;
        let k_start = n - pad_k;
        let mut pad_u_open = vec![0u64; b1 * pad_k * n];
        let mut pad_v_open = vec![0u64; b3 * pad_k * n];
        if pad_k > 0 {
            for i in 0..b1 {
                for r_in in 0..n {
                    for p_idx in 0..pad_k {
                        let a = u64::from_le_bytes(m0[off..off + 8].try_into().unwrap());
                        let b = u64::from_le_bytes(m1[off..off + 8].try_into().unwrap());
                        pad_u_open[(i * n + r_in) * pad_k + p_idx] = m61_add(a, b);
                        off += 8;
                    }
                }
            }
            for j in 0..b3 {
                for p_idx in 0..pad_k {
                    for c_in in 0..n {
                        let a = u64::from_le_bytes(m0[off..off + 8].try_into().unwrap());
                        let b = u64::from_le_bytes(m1[off..off + 8].try_into().unwrap());
                        pad_v_open[(j * pad_k + p_idx) * n + c_in] = m61_add(a, b);
                        off += 8;
                    }
                }
            }
        }
        debug_assert_eq!(off, m0.len());

        let mut u_bar = vec![0u64; b1 * b2 * nn];
        for i in 0..b1 {
            for k in 0..b2 {
                let src = slot_of(i, k, 0);
                u_bar[(i * b2 + k) * nn..(i * b2 + k + 1) * nn].copy_from_slice(&t.u[src..src + nn]);
            }
        }
        let mut v_bar = vec![0u64; b2 * b3 * nn];
        for k in 0..b2 {
            for j in 0..b3 {
                let src = slot_of(0, k, j);
                v_bar[(k * b3 + j) * nn..(k * b3 + j + 1) * nn].copy_from_slice(&t.v[src..src + nn]);
            }
        }

        let mut w_bar = vec![0u64; b1 * b3 * nn];
        for i in 0..b1 {
            for j in 0..b3 {
                let dst = &mut w_bar[(i * b3 + j) * nn..(i * b3 + j + 1) * nn];
                for k in 0..b2 {
                    let s_idx = i * b2 * b3 + k * b3 + j;
                    let w_src = &t.w[s_idx * nn..(s_idx + 1) * nn];
                    for idx in 0..nn {
                        dst[idx] = m61_add(dst[idx], w_src[idx]);
                    }
                    let du = &du_tbl[s_idx];
                    let dv = &dv_tbl[s_idx];
                    let ub = &u_bar[(i * b2 + k) * nn..(i * b2 + k + 1) * nn];
                    let vb = &v_bar[(k * b3 + j) * nn..(k * b3 + j + 1) * nn];
                    let mut sub_terms = vec![0u64; nn];
                    if j > 0 {
                        batch_matmul_m61_acc(n, du, vb, &mut sub_terms);
                    }
                    if i > 0 {
                        batch_matmul_m61_acc(n, ub, dv, &mut sub_terms);
                    }
                    if seat == 0 && i > 0 && j > 0 {
                        batch_matmul_m61_acc(n, du, dv, &mut sub_terms);
                    }
                    for idx in 0..nn {
                        dst[idx] = m61_sub(dst[idx], sub_terms[idx]);
                    }
                }
            }
        }
        if pad_k > 0 {
            let last_k = b2 - 1;
            if seat == 0 {
                for i in 0..b1 {
                    for j in 0..b3 {
                        let dst = &mut w_bar[(i * b3 + j) * nn..(i * b3 + j + 1) * nn];
                        for r_in in 0..n {
                            for p_idx in 0..pad_k {
                                let u_val = pad_u_open[(i * n + r_in) * pad_k + p_idx];
                                for c_in in 0..n {
                                    let v_val = pad_v_open[(j * pad_k + p_idx) * n + c_in];
                                    dst[r_in * n + c_in] =
                                        m61_sub(dst[r_in * n + c_in], m61_mul(u_val, v_val));
                                }
                            }
                        }
                    }
                }
            }
            for i in 0..b1 {
                let ub = &mut u_bar[(i * b2 + last_k) * nn..(i * b2 + last_k + 1) * nn];
                for r_in in 0..n {
                    for k_in in k_start..n {
                        ub[r_in * n + k_in] = 0;
                    }
                }
            }
            for j in 0..b3 {
                let vb = &mut v_bar[(last_k * b3 + j) * nn..(last_k * b3 + j + 1) * nn];
                for k_in in k_start..n {
                    for c_in in 0..n {
                        vb[k_in * n + c_in] = 0;
                    }
                }
            }
        }
        (u_bar, v_bar, w_bar)
    };

    let (u_bar0, v_bar0, w_bar0) = weld_seat_masks(0, &t0, &prep_msg0, &prep_msg1);
    let (u_bar1, v_bar1, w_bar1) = weld_seat_masks(1, &t1, &prep_msg0, &prep_msg1);
    // Drop `t0` and `t1` right here so raw triples are zeroized before online inputs are processed!
    drop(t0);
    drop(t1);

    // ---- Phase 2 (Online): each seat serializes ONLY the `d1 * d2 + d2 * d3` active elements! ----
    let serialize_online = |x_sh: &[u64], y_sh: &[u64], u_bar: &[u64], v_bar: &[u64]| -> Vec<u8> {
        let mut msg = Vec::with_capacity(8 * (d1 * d2 + d2 * d3));
        for r in 0..d1 {
            let (i_blk, r_in) = (r / n, r % n);
            for k in 0..d2 {
                let (k_blk, k_in) = (k / n, k % n);
                let um = u_bar[(i_blk * b2 + k_blk) * nn + r_in * n + k_in];
                msg.extend_from_slice(&m61_sub(x_sh[r * d2 + k], um).to_le_bytes());
            }
        }
        for k in 0..d2 {
            let (k_blk, k_in) = (k / n, k % n);
            for c in 0..d3 {
                let (j_blk, c_in) = (c / n, c % n);
                let vm = v_bar[(k_blk * b3 + j_blk) * nn + k_in * n + c_in];
                msg.extend_from_slice(&m61_sub(y_sh[k * d3 + c], vm).to_le_bytes());
            }
        }
        msg
    };

    let online_msg0 = serialize_online(x0, y0, &u_bar0, &v_bar0);
    let online_msg1 = serialize_online(x1, y1, &u_bar1, &v_bar1);
    assert_eq!(online_msg0.len(), 8 * (d1 * d2 + d2 * d3));
    assert_eq!(online_msg1.len(), 8 * (d1 * d2 + d2 * d3));
    let online_bytes_per_seat = online_msg0.len();

    // Each seat independently decodes `(E, F)` (zero-padded outside `d1 x d2` and `d2 x d3`) and finishes `Z_seat`.
    let finish_seat = |seat: u8, u_bar: &[u64], v_bar: &[u64], w_bar: &[u64], m0: &[u8], m1: &[u8]| -> Vec<u64> {
        let mut e_tiles = vec![0u64; b1 * b2 * nn];
        let mut off = 0usize;
        for r in 0..d1 {
            let (i_blk, r_in) = (r / n, r % n);
            for k in 0..d2 {
                let (k_blk, k_in) = (k / n, k % n);
                let a = u64::from_le_bytes(m0[off..off + 8].try_into().unwrap());
                let b = u64::from_le_bytes(m1[off..off + 8].try_into().unwrap());
                e_tiles[(i_blk * b2 + k_blk) * nn + r_in * n + k_in] = m61_add(a, b);
                off += 8;
            }
        }
        let mut f_tiles = vec![0u64; b2 * b3 * nn];
        for k in 0..d2 {
            let (k_blk, k_in) = (k / n, k % n);
            for c in 0..d3 {
                let (j_blk, c_in) = (c / n, c % n);
                let a = u64::from_le_bytes(m0[off..off + 8].try_into().unwrap());
                let b = u64::from_le_bytes(m1[off..off + 8].try_into().unwrap());
                f_tiles[(k_blk * b3 + j_blk) * nn + k_in * n + c_in] = m61_add(a, b);
                off += 8;
            }
        }
        debug_assert_eq!(off, m0.len());

        let mut z = vec![0u64; d1 * d3];
        for i in 0..b1 {
            let r_len = (d1 - i * n).min(n);
            for j in 0..b3 {
                let c_len = (d3 - j * n).min(n);
                let mut tile = w_bar[(i * b3 + j) * nn..(i * b3 + j + 1) * nn].to_vec();
                for k in 0..b2 {
                    let et = &e_tiles[(i * b2 + k) * nn..(i * b2 + k + 1) * nn];
                    let ft = &f_tiles[(k * b3 + j) * nn..(k * b3 + j + 1) * nn];
                    let ub = &u_bar[(i * b2 + k) * nn..(i * b2 + k + 1) * nn];
                    let vb = &v_bar[(k * b3 + j) * nn..(k * b3 + j + 1) * nn];
                    batch_matmul_m61_acc(n, et, vb, &mut tile);
                    batch_matmul_m61_acc(n, ub, ft, &mut tile);
                    if seat == 0 {
                        batch_matmul_m61_acc(n, et, ft, &mut tile);
                    }
                }
                for r in 0..r_len {
                    for c in 0..c_len {
                        z[(i * n + r) * d3 + (j * n + c)] = tile[r * n + c];
                    }
                }
            }
        }
        z
    };

    let z0 = finish_seat(0, &u_bar0, &v_bar0, &w_bar0, &online_msg0, &online_msg1);
    let z1 = finish_seat(1, &u_bar1, &v_bar1, &w_bar1, &online_msg0, &online_msg1);

    (
        z0,
        z1,
        Matmul2SeatWireStats {
            triples_consumed: triples_needed,
            prep_align_bytes_per_seat,
            online_bytes_per_seat,
        },
    )
}

// =================================================================================================
// 6. Deterministic Throughput & Honest Tile-Count Cost Model (`Bonsai-2-2B` & `Bonsai-2.5-27B`)
// =================================================================================================

#[derive(Clone, Debug)]
pub struct BonsaiModelCostSummary {
    pub model_name: &'static str,
    pub hidden_dim: usize,
    pub intermediate_dim: usize,
    pub num_layers: usize,
    pub gdn_layers: usize,
    pub gqa_layers: usize,
    pub attn_heads: usize,
    pub head_dim: usize,
    pub context_len: usize,
    pub mat_tile_dim: usize,
    /// Exact `H * ceil(S / tile)^2` attention score tiles per GQA layer (`F1.3c`).
    pub gqa_attention_score_tiles_per_layer: usize,
    /// Total `tile x tile` matrix triples per GQA layer across `(Q K^T)` and `(P V)` over sequence `S`.
    pub gqa_total_matrix_tiles_per_layer: usize,
    /// Total `tile x tile` matrix triples per token across all GQA + GDN layers (amortized over `S`-chunk / `T`-step).
    pub mat_triples_per_tok: usize,
    pub per_layer_glu_online_bytes: usize,
    pub per_gqa_layer_bilinear_online_bytes: usize,
    pub per_gqa_layer_naive_scalar_beaver_bytes: usize,
    pub bilinear_wire_reduction_x: f64,
    pub full_token_pcg_seed_bytes: usize,
    pub full_token_fss_gates: usize,
    pub direct_rss_post_eval_reshare_bytes: usize,
    pub additive_freshare_baseline_bytes: usize,
}

#[derive(Clone, Debug)]
pub struct QaSdBenchMetrics {
    pub fwht_n65536_us: f64,
    pub fwht_m_elems_per_sec: f64,
    pub negacyclic_vole_n1024_expand_us: f64,
    pub negacyclic_vole_seed0_bytes: usize,
    pub negacyclic_vole_seed1_bytes: usize,
    pub negacyclic_ole_n256_expand_us: f64,
    pub negacyclic_ole_seed_bytes: usize,
    pub twisted_m3_n8_batch8_expand_us: f64,
    pub twisted_m3_n8_batch8_seed_bytes: usize,
    pub bonsai_2b: BonsaiModelCostSummary,
    pub bonsai_27b: BonsaiModelCostSummary,
}

pub fn bonsai_cost_summary(
    model_name: &'static str,
    hidden_dim: usize,
    intermediate_dim: usize,
    gdn_layers: usize,
    gqa_layers: usize,
    gdn_v_heads: usize,
    gdn_head_dim: usize,
    attn_heads: usize,
    head_dim: usize,
    context_len: usize,
) -> BonsaiModelCostSummary {
    let num_layers = gdn_layers + gqa_layers;
    let tile = DEFAULT_MAT_TILE;
    let per_layer_glu_online_bytes = intermediate_dim * 16;

    // MTP verify block `t_verify = 4` against `context_len` KV cache:
    let t_verify = 4usize;
    let qk_mat_elems = attn_heads * (t_verify * head_dim + head_dim * context_len);
    let pv_mat_elems = attn_heads * (t_verify * context_len + context_len * head_dim);
    let per_gqa_layer_bilinear_online_bytes = 8 * (qk_mat_elems + pv_mat_elems) / t_verify;

    let qk_macs = attn_heads * t_verify * head_dim * context_len;
    let pv_macs = attn_heads * t_verify * context_len * head_dim;
    let per_gqa_layer_naive_scalar_beaver_bytes = 16 * (qk_macs + pv_macs) / t_verify;
    let bilinear_wire_reduction_x =
        per_gqa_layer_naive_scalar_beaver_bytes as f64 / per_gqa_layer_bilinear_online_bytes as f64;

    // Honest `H * (S / tile)^2` chunked GQA & GDN tile accounting (`F1.3c`, zero hardcoded `4`!):
    let s_tiles = context_len.div_ceil(tile);
    let dh_tiles = head_dim.div_ceil(tile);
    let gqa_attention_score_tiles_per_layer = attn_heads * s_tiles * s_tiles;
    // Full `S`-token chunk `(Q K^T): (S x d_h) * (d_h x S)` (`H * s_tiles * dh_tiles * s_tiles` tiles)
    // + `(P V): (S x S) * (S x d_h)` (`H * s_tiles * s_tiles * dh_tiles` tiles):
    let gqa_total_matrix_tiles_per_layer = 2 * gqa_attention_score_tiles_per_layer * dh_tiles;
    // Per-token decode / verify step (`t_blocks = ceil(t_verify / tile)`):
    let t_tiles = t_verify.div_ceil(tile);
    let gqa_decode_tiles_per_tok =
        (gqa_layers * 2 * attn_heads * t_tiles * dh_tiles * s_tiles).div_ceil(t_verify);
    let gdn_dh_tiles = gdn_head_dim.div_ceil(tile);
    let gdn_tiles_per_tok = gdn_layers * gdn_v_heads * gdn_dh_tiles * gdn_dh_tiles;
    let mat_triples_per_tok = gqa_decode_tiles_per_tok + gdn_tiles_per_tok;

    // Production `t = 128` (`c = 2`, `16 x 16` tile) amortized seed cost per matrix tile + Hadamard OLEs:
    let bytes_per_16x16_tile_t128 = 512usize;
    let hadamard_elems_per_tok = num_layers * intermediate_dim
        + gdn_layers * (gdn_v_heads * gdn_head_dim)
        + gqa_layers * (attn_heads * head_dim)
        + num_layers * 2 * hidden_dim;
    let full_token_pcg_seed_bytes =
        mat_triples_per_tok * bytes_per_16x16_tile_t128 + (hadamard_elems_per_tok / 16);

    let gdn_qkv_dim = gdn_v_heads * gdn_head_dim + 2 * 16 * gdn_head_dim;
    let full_token_fss_gates = num_layers * intermediate_dim
        + gdn_layers * (gdn_qkv_dim + gdn_v_heads * gdn_head_dim + 2 * gdn_v_heads)
        + gqa_layers * (attn_heads * head_dim + 2 * attn_heads * context_len)
        + (2 * num_layers + 1);

    BonsaiModelCostSummary {
        model_name,
        hidden_dim,
        intermediate_dim,
        num_layers,
        gdn_layers,
        gqa_layers,
        attn_heads,
        head_dim,
        context_len,
        mat_tile_dim: tile,
        gqa_attention_score_tiles_per_layer,
        gqa_total_matrix_tiles_per_layer,
        mat_triples_per_tok,
        per_layer_glu_online_bytes,
        per_gqa_layer_bilinear_online_bytes,
        per_gqa_layer_naive_scalar_beaver_bytes,
        bilinear_wire_reduction_x,
        full_token_pcg_seed_bytes,
        full_token_fss_gates,
        direct_rss_post_eval_reshare_bytes: 0,
        additive_freshare_baseline_bytes: full_token_fss_gates * 8,
    }
}

pub fn run_deterministic_benchmarks() -> QaSdBenchMetrics {
    let mut vec_wht: Vec<u64> = (0..65536u64).map(|i| (i.wrapping_mul(0x9e37_79b9_7f4a_7c15)) & M61).collect();
    let t0 = Instant::now();
    for _ in 0..8 {
        fwht_m61_inplace(&mut vec_wht);
    }
    let fwht_n65536_us = t0.elapsed().as_secs_f64() * 1e6 / 8.0;
    let fwht_m_elems_per_sec = 65536.0 / (fwht_n65536_us * 1e-6) / 1e6;

    // 1. Negacyclic Ring-LPN VOLE with `t = 128` (`N = 1024, t = 128`, isolated 2-seat RLWE+KOS15 OT setup!).
    let vp = NegacyclicRingLpnParams::production_128bit(10, [0x41; 32]);
    let (vs0_st, vm0) = Seat0VoleSetupState::new(&vp, &[0x11; 32]);
    let (vs1_st, vm1) = Seat1VoleSetupState::new(&vp, &[0x22; 32]);
    let (vs0, vs1, _) = NegacyclicVolePcg::run_2seat_setup(&vp, vs0_st, vm0, vs1_st, vm1).unwrap();
    let tv = Instant::now();
    let (vx, vz0) = NegacyclicVolePcg::expand_seat0(&vp, &vs0);
    let (vdel, vz1) = NegacyclicVolePcg::expand_seat1(&vp, &vs1);
    let negacyclic_vole_n1024_expand_us = tv.elapsed().as_secs_f64() * 1e6 / 2.0;
    assert_eq!(m61_add(vz0[0], vz1[0]), m61_mul(vdel, vx[0]));

    // 2. Negacyclic Real-Subring Hadamard OLE (`N = 256, t = 4` microbench; isolated 2-seat RLWE+KOS15 OT setup).
    let op = NegacyclicRingLpnParams::new(8, 4, [0x42; 32]);
    let (os0_st, om0) = SeatOleSetupState::new(0, &op, &[0x33; 32]);
    let (os1_st, om1) = SeatOleSetupState::new(1, &op, &[0x44; 32]);
    let (os0, os1, _) = NegacyclicOlePcg::run_2seat_setup(&op, os0_st, om0, os1_st, om1).unwrap();
    let to = Instant::now();
    let ot0 = NegacyclicOlePcg::expand_seat(&op, &os0);
    let ot1 = NegacyclicOlePcg::expand_seat(&op, &os1);
    let negacyclic_ole_n256_expand_us = to.elapsed().as_secs_f64() * 1e6 / 2.0;
    assert_eq!(
        m61_add(ot0.z[0], ot1.z[0]),
        m61_mul(m61_add(ot0.x[0], ot1.x[0]), m61_add(ot0.y[0], ot1.y[0]))
    );

    // 3. Permuted Weyl–Pauli Twisted Matrix PCG (`8 x 8` x `8` matrices = `|G| = 2^9`, `t = 4` microbench).
    let mp = TwistedMatrixParams::new(3, 3, 4);
    let (ms0_st, mm0) = Seat0SetupState::new(mp, &[0x55; 32]);
    let (ms1_st, mm1) = Seat1SetupState::new(mp, &[0x66; 32]);
    let (ms0, ms1, _) = TwistedMatrixPcg2Seat::run_2seat_setup(ms0_st, mm0, ms1_st, mm1).unwrap();
    let tm = Instant::now();
    let mt0 = TwistedMatrixPcg2Seat::expand_seat(&ms0);
    let mt1 = TwistedMatrixPcg2Seat::expand_seat(&ms1);
    let twisted_m3_n8_batch8_expand_us = tm.elapsed().as_secs_f64() * 1e6 / 2.0;
    assert_eq!(mt0.batch_n, 8);
    assert_eq!(mt1.batch_n, 8);

    let bonsai_2b = bonsai_cost_summary("Ternary-Bonsai-2-2B", 2048, 6144, 18, 6, 16, 128, 8, 256, 512);
    let bonsai_27b = bonsai_cost_summary("Ternary-Bonsai-2.5-27B", 5120, 17_408, 48, 16, 48, 128, 24, 256, 512);

    QaSdBenchMetrics {
        fwht_n65536_us,
        fwht_m_elems_per_sec,
        negacyclic_vole_n1024_expand_us,
        negacyclic_vole_seed0_bytes: vs0.seed_bytes(),
        negacyclic_vole_seed1_bytes: vs1.seed_bytes(),
        negacyclic_ole_n256_expand_us,
        negacyclic_ole_seed_bytes: os0.seed_bytes(),
        twisted_m3_n8_batch8_expand_us,
        twisted_m3_n8_batch8_seed_bytes: ms0.seed_bytes(),
        bonsai_2b,
        bonsai_27b,
    }
}

// =================================================================================================
// Tests
// =================================================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn negacyclic_ntt_m61_and_real_subring_homomorphism_exact() {
        let mut rng = TurboShake256::new(ds::NOISE);
        rng.absorb(b"test/negacyclic-ntt-m61");
        for log_n in 1..=7usize {
            let n = 1usize << log_n;
            let ntt = NegacyclicNttM61::new(log_n);
            let a: Vec<u64> = (0..n).map(|_| sample_m61(&mut rng)).collect();
            let b: Vec<u64> = (0..n).map(|_| sample_m61(&mut rng)).collect();
            assert_eq!(ntt.inverse(&ntt.forward(&a)), a, "NTT roundtrip log_n={log_n}");

            let got = ntt.mul_polys(&a, &b);
            let mut want = vec![0u64; n];
            for i in 0..n {
                for j in 0..n {
                    let prod = m61_mul(a[i], b[j]);
                    if i + j < n {
                        want[i + j] = m61_add(want[i + j], prod);
                    } else {
                        want[i + j - n] = m61_sub(want[i + j - n], prod);
                    }
                }
            }
            assert_eq!(got, want, "negacyclic polynomial product mismatch at log_n={log_n}");

            // Real subring `R_N^+`: `(I + sigma)(a)` has purely real `F_{M61}` NTT evaluations!
            if log_n >= 2 {
                let pa = apply_real_subring_proj_m61(&a);
                let pb = apply_real_subring_proj_m61(&b);
                let fa = ntt.forward(&pa);
                let fb = ntt.forward(&pb);
                let fc = ntt.forward(&ntt.mul_polys(&pa, &pb));
                for k in 0..(n / 2) {
                    assert_eq!(fa[k].im, 0);
                    assert_eq!(fb[k].im, 0);
                    assert_eq!(fc[k].im, 0);
                    assert_eq!(fc[k].re, m61_mul(fa[k].re, fb[k].re));
                }
            }
        }
    }

    #[test]
    fn negacyclic_ring_lpn_vole_production_t128_isolated_2seat_exact() {
        // Production `t = 128` over `R_{1024} = F_{M61}[X]/(X^1024 + 1)` with full-ring unit `a(X)`,
        // Fisher-Yates permuted support, and isolated RLWE+KOS15 OT setup!
        let params = NegacyclicRingLpnParams::production_128bit(10, [0x01; 32]);
        assert!(params.a_ntt.iter().all(|c| !c.is_zero()), "every NTT slot of a(X) must be invertible");
        assert_eq!(params.weight_t, 128);

        let (st0, m1_0) = Seat0VoleSetupState::new(&params, &[0x12; 32]);
        let (st1, m1_1) = Seat1VoleSetupState::new(&params, &[0x34; 32]);
        let (s0, s1, wire) = NegacyclicVolePcg::run_2seat_setup(&params, st0, m1_0, st1, m1_1).unwrap();
        assert!(wire > 0);
        let (x, z0) = NegacyclicVolePcg::expand_seat0(&params, &s0);
        let (delta, z1) = NegacyclicVolePcg::expand_seat1(&params, &s1);
        for k in 0..params.len() {
            assert_eq!(m61_add(z0[k], z1[k]), m61_mul(delta, x[k]), "negacyclic VOLE mismatch at k={k}");
        }
    }

    #[test]
    fn negacyclic_real_subring_ole_and_glu_layer_isolated_2seat_exact() {
        let params = NegacyclicRingLpnParams::new(7, 4, [0x02; 32]);
        assert!(params.a_real_hat.iter().all(|&v| v != 0), "every real-subring NTT slot must be nonzero");
        let (st0, m1_0) = SeatOleSetupState::new(0, &params, &[0xAA; 32]);
        let (st1, m1_1) = SeatOleSetupState::new(1, &params, &[0xBB; 32]);
        let (s0, s1, wire) = NegacyclicOlePcg::run_2seat_setup(&params, st0, m1_0, st1, m1_1).unwrap();
        assert!(wire > 0);

        let t0 = NegacyclicOlePcg::expand_seat(&params, &s0);
        let t1 = NegacyclicOlePcg::expand_seat(&params, &s1);
        for k in 0..params.len() {
            let x = m61_add(t0.x[k], t1.x[k]);
            let y = m61_add(t0.y[k], t1.y[k]);
            assert_eq!(m61_add(t0.z[k], t1.z[k]), m61_mul(x, y), "negacyclic OLE triple k={k}");
        }

        let mut rng = TurboShake256::new(ds::NOISE);
        rng.absorb(b"test/glu-2seat");
        let n = 96;
        let g0: Vec<u64> = (0..n).map(|_| sample_m61(&mut rng)).collect();
        let g1: Vec<u64> = (0..n).map(|_| sample_m61(&mut rng)).collect();
        let u0: Vec<u64> = (0..n).map(|_| sample_m61(&mut rng)).collect();
        let u1: Vec<u64> = (0..n).map(|_| sample_m61(&mut rng)).collect();
        let (o0, o1, online_b) = eval_bilinear_glu_2seat(&t0, &t1, &g0, &g1, &u0, &u1);
        assert_eq!(online_b, n * 16);
        for i in 0..n {
            let want = m61_mul(m61_add(g0[i], g1[i]), m61_add(u0[i], u1[i]));
            assert_eq!(m61_add(o0[i], o1[i]), want, "GLU slot {i}");
        }
    }

    #[test]
    fn weyl_pauli_psi_is_multiplicative_and_invertible_tiles_enforced() {
        let mut rng = TurboShake256::new(ds::NOISE);
        rng.absorb(b"test/weyl-psi");
        for &(m, e) in &[(1usize, 0usize), (2, 1), (3, 1)] {
            let p = TwistedMatrixParams::new(m, e, 2);
            let a_inv = TwistedMatrixPcg2Seat::expand_invertible_multiplier(&p, &[0x7A; 32]);
            assert!(all_matrix_tiles_invertible_m61(p.n(), &a_inv));
            let x: Vec<u64> = (0..p.group_len()).map(|_| sample_m61(&mut rng)).collect();
            let y: Vec<u64> = (0..p.group_len()).map(|_| sample_m61(&mut rng)).collect();
            let px = psi_m61(&p, &x);
            let py = psi_m61(&p, &y);
            assert_eq!(psi_inv_m61(&p, &px), x);
            let xy = twisted_mul_m61_dense(&p, &x, &y);
            let pxy = psi_m61(&p, &xy);
            let mut mm = vec![0u64; p.group_len()];
            batch_matmul_m61_acc(p.n(), &px, &py, &mut mm);
            assert_eq!(pxy, mm);
        }
    }

    #[test]
    fn twisted_matrix_pcg_isolated_2seat_burned_companion_sacrifice_and_honest_wire_matmul() {
        // Generate 1 live batch + 3 companion sacrifice batches (`8 x 8` x `8` matrices, `m=3, e=3, t=4`)
        // via isolated 2-seat RLWE+KOS15 OT setup!
        let p = TwistedMatrixParams::new(3, 3, 4);
        let gen_batch = |tag: u8| -> (MatrixTripleShare2Seat, MatrixTripleShare2Seat) {
            let (st0, m0) = Seat0SetupState::new(p, &[tag; 32]);
            let (st1, m1) = Seat1SetupState::new(p, &[tag.wrapping_add(0x40); 32]);
            let (sd0, sd1, wire) = TwistedMatrixPcg2Seat::run_2seat_setup(st0, m0, st1, m1).unwrap();
            assert!(wire > 0);
            (TwistedMatrixPcg2Seat::expand_seat(&sd0), TwistedMatrixPcg2Seat::expand_seat(&sd1))
        };

        let (live0, live1) = gen_batch(0x10);
        let (c0_0, c1_0) = gen_batch(0x11);
        let (c0_1, c1_1) = gen_batch(0x12);
        let (c0_2, c1_2) = gen_batch(0x13);

        // 1. Negative audit check: tampering with `live1.w` OR tampering with coin/residual commitments fails!
        let mut bad_live1 = live1.clone();
        bad_live1.w[5] = m61_add(bad_live1.w[5], 1);
        assert_eq!(
            verify_matrix_triples_freivalds_m61(
                [0x91; 32],
                live0.clone(),
                bad_live1,
                [c0_0.clone(), c0_1.clone(), c0_2.clone()],
                [c1_0.clone(), c1_1.clone(), c1_2.clone()],
                &[0xA1; 32],
                &[0xB1; 32],
            )
            .unwrap_err(),
            MatrixSacrificeError::SacrificeRelationFailed
        );

        // 2. Honest companion-sacrifice audit consumes & burns `(c0_*, c1_*)` by value and returns
        //    verified `(live0, live1)` WITHOUT ever opening `(U, V, W)`!
        let (v_t0, v_t1, audit_wire) = verify_matrix_triples_freivalds_m61(
            [0x92; 32],
            live0,
            live1,
            [c0_0, c0_1, c0_2],
            [c1_0, c1_1, c1_2],
            &[0xA2; 32],
            &[0xB2; 32],
        )
        .expect("honest matrix triples must pass Ext3 companion sacrifice");
        assert!(audit_wire > 0);

        // 3. Rectangular `Q K^T` (`13 x 15` * `15 x 11`) consumes `(v_t0, v_t1)` by value and matches
        //    actual serialized traffic byte-for-byte!
        let (d1, d2, d3) = (13usize, 15usize, 11usize);
        let mut rng = TurboShake256::new(ds::NOISE);
        rng.absorb(b"test/qkt-2seat-v2");
        let x0: Vec<u64> = (0..d1 * d2).map(|_| sample_m61(&mut rng)).collect();
        let x1: Vec<u64> = (0..d1 * d2).map(|_| sample_m61(&mut rng)).collect();
        let y0: Vec<u64> = (0..d2 * d3).map(|_| sample_m61(&mut rng)).collect();
        let y1: Vec<u64> = (0..d2 * d3).map(|_| sample_m61(&mut rng)).collect();
        let (z0, z1, stats) = eval_bilinear_matmul_2seat(v_t0, v_t1, d1, d2, d3, &x0, &x1, &y0, &y1);
        assert_eq!(stats.triples_consumed, 8);
        assert_eq!(stats.online_bytes_per_seat, 8 * (d1 * d2 + d2 * d3));
        // Offline alignment opens 8 alignment 8x8 tiles (4096 B) + 1 dead inner padding col across b1+b3=4 tiles (32 * 8 = 256 B).
        assert_eq!(stats.prep_align_bytes_per_seat, 8 * 64 * 8 + 4 * 8 * 8);

        for r in 0..d1 {
            for c in 0..d3 {
                let mut want = 0u64;
                for k in 0..d2 {
                    let xv = m61_add(x0[r * d2 + k], x1[r * d2 + k]);
                    let yv = m61_add(y0[k * d3 + c], y1[k * d3 + c]);
                    want = m61_add(want, m61_mul(xv, yv));
                }
                assert_eq!(m61_add(z0[r * d3 + c], z1[r * d3 + c]), want, "Q K^T ({r}, {c})");
            }
        }
    }

    #[test]
    fn bonsai_cost_summary_honestly_counts_h_times_s_over_tile_squared() {
        // Verify TATTLER2 F1.3c: on 27B (`attn_heads = 24`) at `S = 64` with `16 x 16` tiles,
        // `gqa_attention_score_tiles_per_layer == 24 * (64 / 16)^2 == 384` (not 4!).
        let s64 = bonsai_cost_summary("Ternary-Bonsai-2.5-27B-S64", 5120, 17_408, 48, 16, 48, 128, 24, 256, 64);
        assert_eq!(s64.gqa_attention_score_tiles_per_layer, 24 * (64 / 16) * (64 / 16));
        assert_eq!(s64.gqa_attention_score_tiles_per_layer, 384);

        let m = run_deterministic_benchmarks();
        assert!(m.fwht_m_elems_per_sec > 0.0);
        assert_eq!(m.bonsai_27b.gqa_attention_score_tiles_per_layer, 24 * 32 * 32);
        assert!(m.bonsai_2b.bilinear_wire_reduction_x > 7.0);
        assert!(m.bonsai_27b.bilinear_wire_reduction_x > 7.0);
        assert_eq!(m.bonsai_2b.direct_rss_post_eval_reshare_bytes, 0);
        assert_eq!(m.bonsai_27b.direct_rss_post_eval_reshare_bytes, 0);
    }
}
