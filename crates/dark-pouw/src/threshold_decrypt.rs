// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Smudging-free UC 3-custodian threshold decryption (`ePrint 2025/1781`) built directly atop
//! `dark_nonlin::rns_trunc` and active-malicious `Ext2(p61) x Ext2(m61)` 3PC (`< 2^-121.97`).
//!
//! # Why Smudging-Free MPC-Rounded Threshold Decryption?
//!
//! Standard threshold LWE/RLWE decryption has each custodian `p` broadcast a raw partial
//! decryption `y_p = delta_{p,0} * Y - A * S_p (mod Q)`. Summing the partials exposes the
//! unrounded phase `phi = Delta * m + e` in the clear, leaking the raw LWE evaluation noise `e`
//! (`ePrint 2024/116`, `ePrint 2026/2546`). Classical threshold FHE mitigates this by flooding
//! each partial decryption with super-polynomial smudging noise `sigma_smudge >= 2^lambda * |e|`,
//! inflating `log2 Q` by `>= 128` bits.
//!
//! Following the MPC-rounded smudging-free paradigm (`ePrint 2025/1781`), the three custodians
//! **never open** `y_p` or the noisy phase `phi = Delta * m + e`. Instead, they keep `[Y - A S]`
//! secret-shared across `M = p61 * m61 (~ 2^121.99)` with active-malicious
//! `Ext2(p61) x Ext2(m61)` MACs (`< 2^-121.97` soundness against arbitrary single-plane or
//! dual-plane deviations) and execute exact rounding `round(phi / Delta)` **inside 3PC** before
//! opening the exact integer plaintext `m`:
//!
//! 1. **Pair-authenticated partial decryption & wrap-free mod-`Q` lift:** The secret key is
//!    replicated across the three custodian pairs (`S = S_01 + S_12 + S_20`, matching `coheld5`
//!    and `rnsgates`). Each pair `{i, j}` locally computes `H_{ij} = (A * S_{ij}) mod Q` and
//!    authenticates it for free into `Ext2(p61) x Ext2(m61)`. Adding an authenticated uniform
//!    mod-`Q` mask `r_Q = r_lo + (H + 1) * b` (`TVD = 0` on `Z_Q`) plus pair-known wrap-free
//!    quotient pads `k_{ij} * Q` lets custodians open `U_hat` with full `Ext2` MAC verification
//!    and recover authenticated two-plane shares of the exact nonnegative integer phase
//!    `x = Delta * (m + m_bias + 1) + e in (0, H)` with zero leakage of `m` or `e`.
//! 2. **Wrap-free `rns_trunc` (`s' = s - 3`) + exact 3-bit carry extraction:** Running
//!    `dark_nonlin::rns_trunc` (`K = 119`) at shift `s' = s - 3` (`2^{s'} = Delta / 8`) on `x`
//!    produces `[t] = [8 * (m + m_bias + 1) + c]` where for **every** `|e| <= Delta / 4` and
//!    **every** pair-mask triple `R in [-3 * 2^{s'-1}, 3 * 2^{s'-1})`, `c in {-3..=3}`
//!    deterministically! Thus `v = t + 4 = 8 * (m + m_bias + 1) + r_low` with
//!    `r_low in {1..=7} subset [0, 8)`. Masking `v` with authenticated `[8 * r_hi + r_3]`
//!    (`r_3 = b_0 + 2 b_1 + 4 b_2`) and computing `[carry] = [1[u < r_3]]` via 2 authenticated
//!    Beaver multiplications in `Ext2(p61) x Ext2(m61)` yields `[m] = q_pub - [r_hi] - [carry] - (m_bias + 1)`.
//! 3. **Pre-open `Ext2(p61) x Ext2(m61)` MAC check:** Commit-then-challenge Fiat–Shamir checks
//!    every intermediate opening (`U_hat`, `xhat`, `vhat`, Beaver `d, e`) **before** opening `[m]`,
//!    and checks the MAC on `[m]` itself at open. Any corrupted custodian partial decryption,
//!    single-plane zero-divisor tamper, or mask tamper aborts fail-closed before any plaintext is
//!    released, and honest decryption outputs `m` identically with **zero noise residual**.

//! # Scope & Deployment Boundary
//!
//! `SmudgingFreeCustodianCluster` is an in-process 3-custodian protocol engine implementing the
//! complete cryptographic rounding and `Ext2(p61) x Ext2(m61)` active MAC verification pipeline
//! with a centralized correlated-randomness preprocessing source (masks & Beaver triples). A
//! full UC-secure multi-host deployment must split the three custodians into separate OS
//! processes/enclaves over the authenticated peer transport (as in `rnsgates.rs`) with
//! distributed preprocessing so no single host holds all pair seeds or the global MAC keys.

use crate::bonsai_ternary_pouw::Q5;
use crate::proof_freivalds::{Settled, SettledRelation};
use crate::subring_ct_pt::Q_PT6;
use crate::xof::{ds, Digest, Ts};
use dark_nonlin::field61::{fp61_add, fp61_mul, fp61_sub, P61};
use dark_nonlin::rns_trunc::{
    crt_centered, m61_add, m61_from_i128, m61_mul, m61_reduce128, m61_sub, output_public,
    p61_from_i128, p61_inv_mod_m61, pair_mask, PairMask, RnsTruncParams, M61, MASK_BITS, MODULUS,
};

/// Quadratic extension `Ext2(p61) = F_{p61}[u] / (u^2 - 3)` (`|Ext2(p61)| = p61^2 > 2^121.97`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Ext2P61(pub u64, pub u64);

impl Ext2P61 {
    pub const ZERO: Self = Self(0, 0);

    #[inline(always)]
    pub fn add(self, o: Self) -> Self {
        Self(fp61_add(self.0, o.0), fp61_add(self.1, o.1))
    }

    #[inline(always)]
    pub fn sub(self, o: Self) -> Self {
        Self(fp61_sub(self.0, o.0), fp61_sub(self.1, o.1))
    }

    #[inline(always)]
    pub fn scale(self, s: u64) -> Self {
        Self(fp61_mul(self.0, s), fp61_mul(self.1, s))
    }

    #[inline(always)]
    pub fn mul(self, o: Self) -> Self {
        let a0b0 = fp61_mul(self.0, o.0);
        let a1b1 = fp61_mul(self.1, o.1);
        let three_a1b1 = fp61_add(fp61_add(a1b1, a1b1), a1b1);
        let c0 = fp61_add(a0b0, three_a1b1);
        let c1 = fp61_add(fp61_mul(self.0, o.1), fp61_mul(self.1, o.0));
        Self(c0, c1)
    }
}

/// Quadratic extension `Ext2(m61) = F_{m61}[i] / (i^2 + 1)` (`|Ext2(m61)| = m61^2 > 2^122.00`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Ext2M61(pub u64, pub u64);

impl Ext2M61 {
    pub const ZERO: Self = Self(0, 0);

    #[inline(always)]
    pub fn add(self, o: Self) -> Self {
        Self(m61_add(self.0, o.0), m61_add(self.1, o.1))
    }

    #[inline(always)]
    pub fn sub(self, o: Self) -> Self {
        Self(m61_sub(self.0, o.0), m61_sub(self.1, o.1))
    }

    #[inline(always)]
    pub fn scale(self, s: u64) -> Self {
        Self(m61_mul(self.0, s), m61_mul(self.1, s))
    }

    #[inline(always)]
    pub fn mul(self, o: Self) -> Self {
        let a0b0 = m61_mul(self.0, o.0);
        let a1b1 = m61_mul(self.1, o.1);
        let c0 = m61_sub(a0b0, a1b1);
        let c1 = m61_add(m61_mul(self.0, o.1), m61_mul(self.1, o.0));
        Self(c0, c1)
    }
}

/// Authenticated 3-custodian two-plane share over `F_{p61} x F_{m61}` with
/// `Ext2(p61) x Ext2(m61)` MACs (`Pr[forge] <= p61^-2 + m61^-2 < 2^-121.97`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Auth2Share {
    pub vp: [u64; 3],
    pub vq: [u64; 3],
    pub mp: [Ext2P61; 3],
    pub mq: [Ext2M61; 3],
}

impl Auth2Share {
    #[inline]
    pub fn add(self, o: Self) -> Self {
        Self {
            vp: [fp61_add(self.vp[0], o.vp[0]), fp61_add(self.vp[1], o.vp[1]), fp61_add(self.vp[2], o.vp[2])],
            vq: [m61_add(self.vq[0], o.vq[0]), m61_add(self.vq[1], o.vq[1]), m61_add(self.vq[2], o.vq[2])],
            mp: [self.mp[0].add(o.mp[0]), self.mp[1].add(o.mp[1]), self.mp[2].add(o.mp[2])],
            mq: [self.mq[0].add(o.mq[0]), self.mq[1].add(o.mq[1]), self.mq[2].add(o.mq[2])],
        }
    }

    #[inline]
    pub fn sub(self, o: Self) -> Self {
        Self {
            vp: [fp61_sub(self.vp[0], o.vp[0]), fp61_sub(self.vp[1], o.vp[1]), fp61_sub(self.vp[2], o.vp[2])],
            vq: [m61_sub(self.vq[0], o.vq[0]), m61_sub(self.vq[1], o.vq[1]), m61_sub(self.vq[2], o.vq[2])],
            mp: [self.mp[0].sub(o.mp[0]), self.mp[1].sub(o.mp[1]), self.mp[2].sub(o.mp[2])],
            mq: [self.mq[0].sub(o.mq[0]), self.mq[1].sub(o.mq[1]), self.mq[2].sub(o.mq[2])],
        }
    }

    #[inline]
    pub fn scale_planes(self, sp: u64, sq: u64) -> Self {
        Self {
            vp: [fp61_mul(self.vp[0], sp), fp61_mul(self.vp[1], sp), fp61_mul(self.vp[2], sp)],
            vq: [m61_mul(self.vq[0], sq), m61_mul(self.vq[1], sq), m61_mul(self.vq[2], sq)],
            mp: [self.mp[0].scale(sp), self.mp[1].scale(sp), self.mp[2].scale(sp)],
            mq: [self.mq[0].scale(sq), self.mq[1].scale(sq), self.mq[2].scale(sq)],
        }
    }

    #[inline]
    pub fn scale_int(self, s: i128) -> Self {
        self.scale_planes(p61_from_i128(s), m61_from_i128(s))
    }
}

/// Errors returned by smudging-free UC threshold decryption.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ThresholdDecryptError {
    InvalidParams(&'static str),
    DimensionMismatch,
    UnreducedShare { party: usize, plane: &'static str },
    MacCheckFailed { stage: &'static str, plane: &'static str },
    SettledStatementMismatch,
}

/// Adversarial fault-injection hooks for active-malicious 3PC negative tests (`None` in honest runs).
#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CustodianTamper {
    /// Corrupt custodian shifts its pair-known partial decryption `H_{ij}` by `delta_q`.
    CorruptPartialDecryption { party: usize, index: usize, delta_q: i64 },
    /// Corrupt custodian injects a single-plane zero-divisor deviation `(delta_p, 0)` on `p61` only.
    PlanePZeroDivisor { party: usize, index: usize, delta_p: u64 },
    /// Corrupt custodian injects a single-plane zero-divisor deviation `(0, delta_m)` on `m61` only.
    PlaneQZeroDivisor { party: usize, index: usize, delta_m: u64 },
    /// Corrupt custodian alters its value share in the `rns_trunc` masked opening `xhat`.
    CorruptRnsTruncOpening { party: usize, index: usize, delta: u64 },
    /// Corrupt custodian alters its value share in the 3-bit carry Beaver opening.
    CorruptCarryBeaverOpening { party: usize, index: usize, delta: u64 },
    /// Corrupt custodian alters its final plaintext share `[m]_p` during the final open.
    CorruptFinalPlaintextShare { party: usize, index: usize, delta: u64 },
}

/// Validated parameters for smudging-free 3PC threshold decryption (`ePrint 2025/1781`).
///
/// For any ciphertext `Y - A S = Delta * m + e (mod Q)` with `Delta = 2^delta_bits`,
/// `m in [-m_bias, m_max]`, and `|e| <= Delta / 4`, the protocol recovers the exact integer `m`
/// with **zero noise residual** and statistical privacy `< 2^(vb + 1 - 119)` per opening.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ThresholdDecryptParams {
    pub q: u64,
    pub h: u64,
    pub delta_bits: u32,
    pub m_bias: u64,
    pub value_bits: u32,
    pub k_q_max: u128,
}

impl ThresholdDecryptParams {
    pub fn new(q: u64, delta_bits: u32, m_bias: u64) -> Result<Self, ThresholdDecryptError> {
        if q < 17 || q % 2 == 0 || q >= (1u64 << 52) {
            return Err(ThresholdDecryptError::InvalidParams("Q must be odd and in [17, 2^52)"));
        }
        if !(4..=40).contains(&delta_bits) {
            return Err(ThresholdDecryptError::InvalidParams("delta_bits must be in 4..=40"));
        }
        let h = (q - 1) / 2;
        let delta = 1u128 << delta_bits;
        let offset = (m_bias as u128 + 1)
            .checked_mul(delta)
            .ok_or(ThresholdDecryptError::InvalidParams("offset overflow"))?;
        if offset + delta / 2 >= h as u128 {
            return Err(ThresholdDecryptError::InvalidParams("message window does not fit in H"));
        }
        let value_bits = (64 - h.leading_zeros()).max(delta_bits + 1);
        let trunc_params = RnsTruncParams::deployed(value_bits, delta_bits - 3);
        trunc_params
            .validate()
            .map_err(|_| ThresholdDecryptError::InvalidParams("rns_trunc parameters not wrap-free"))?;

        // Wrap-free mod-Q quotient padding bound: `3 * k_q_max * Q + 5 * Q <= M / 2`.
        let half_m = MODULUS / 2;
        let q128 = q as u128;
        let avail = half_m.saturating_sub(5 * q128);
        let k_q_max = avail / (3 * q128);
        if k_q_max < (1u128 << 64) {
            return Err(ThresholdDecryptError::InvalidParams("insufficient mod-Q padding headroom"));
        }
        Ok(Self { q, h, delta_bits, m_bias, value_bits, k_q_max })
    }

    /// 5-plane Bonsai `Q5` preset (`Q5 ~ 2^39.49`, `Delta = 2^18`, `rns_trunc` privacy `<= 2^-79`).
    pub fn q5(delta_bits: u32, m_bias: u64) -> Result<Self, ThresholdDecryptError> {
        Self::new(Q5, delta_bits, m_bias)
    }

    /// 6-plane `Q_PT6` preset (`Q_PT6 ~ 2^47.32`, `Delta = 2^20`, `rns_trunc` privacy `<= 2^-71`).
    pub fn pt6() -> Self {
        Self::new(Q_PT6, 20, 41_748_994).expect("Q_PT6 preset is valid")
    }

    pub const fn delta(&self) -> u64 {
        1u64 << self.delta_bits
    }

    /// Maximum supported LWE noise magnitude `|e| <= Delta / 4` guaranteeing exact zero-residual rounding.
    pub const fn max_exact_noise(&self) -> i64 {
        (1u64 << (self.delta_bits - 2)) as i64
    }

    /// Exact nonnegative phase shift `(m_bias + 1) * Delta`, keeping `x in (0, H)` for all `m >= -m_bias`.
    pub const fn offset(&self) -> u64 {
        (self.m_bias + 1) * self.delta()
    }

    pub const fn msg_min(&self) -> i64 {
        -(self.m_bias as i64)
    }

    pub const fn msg_max(&self) -> i64 {
        let delta = self.delta() as u128;
        let max_shifted = (self.h as u128 - delta / 4 - 1) / delta;
        max_shifted as i64 - (self.m_bias as i64 + 1)
    }

    /// `log2` statistical distance per `rns_trunc` opening (`<= -70` for `Q_PT6`, `<= -78` for `Q5`).
    pub fn rns_trunc_privacy_log2(&self) -> i32 {
        RnsTruncParams::deployed(self.value_bits, self.delta_bits - 3).privacy_log2()
    }
}

/// Output of a verified smudging-free UC 3PC threshold decryption run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThresholdDecryptResult {
    /// Exact decrypted integer plaintexts with zero LWE noise residual.
    pub plaintexts: Vec<i64>,
    /// Number of `Ext2(p61) x Ext2(m61)` MAC-verified openings executed before plaintext release.
    pub mac_checked_openings: usize,
    /// `log2` statistical-distance bound per `rns_trunc` opening.
    pub rns_trunc_privacy_log2: i32,
}

/// Deterministic `TurboSHAKE256` XOF stream for pair-seeded randomness and correlated preprocessing.
struct XofStream {
    key: [u8; 32],
    counter: u64,
}

impl XofStream {
    fn new(seed: &[u8; 32], label: &[u8], nonce: &[u8; 32]) -> Self {
        let mut h = Ts::new(ds::NOISE);
        h.absorb(b"hfhss/threshold-decrypt-2025-1781/v1")
            .absorb(label)
            .absorb(seed)
            .absorb(nonce);
        Self { key: h.digest(), counter: 0 }
    }

    fn next_u128(&mut self) -> u128 {
        let mut h = Ts::new(ds::NOISE);
        h.absorb(&self.key).absorb_u64(self.counter);
        self.counter += 1;
        let d = h.digest();
        u128::from_le_bytes(d[..16].try_into().unwrap())
    }

    fn next_u64(&mut self) -> u64 {
        self.next_u128() as u64
    }

    fn next_fp61(&mut self) -> u64 {
        let w = self.next_u128();
        dark_nonlin::field61::fp61_reduce128(w)
    }

    fn next_m61(&mut self) -> u64 {
        m61_reduce128(self.next_u128())
    }

    fn next_ext2_p61(&mut self) -> Ext2P61 {
        Ext2P61(self.next_fp61(), self.next_fp61())
    }

    fn next_ext2_m61(&mut self) -> Ext2M61 {
        Ext2M61(self.next_m61(), self.next_m61())
    }

    fn next_below_u64(&mut self, bound: u64) -> u64 {
        debug_assert!(bound > 0);
        let limit = u128::MAX - (u128::MAX % bound as u128);
        loop {
            let w = self.next_u128();
            if w < limit {
                return (w % bound as u128) as u64;
            }
        }
    }

    fn next_below_u128(&mut self, bound: u128) -> u128 {
        debug_assert!(bound > 0);
        let limit = u128::MAX - (u128::MAX % bound);
        loop {
            let w = self.next_u128();
            if w < limit {
                return w % bound;
            }
        }
    }
}

/// Recorded MAC-checked opening in both planes (`Ext2(p61) x Ext2(m61)`).
#[derive(Clone, Copy)]
struct OpenedCheck {
    opened_p: u64,
    opened_q: u64,
    mp: [Ext2P61; 3],
    mq: [Ext2M61; 3],
}

/// Active-malicious two-plane `Ext2(p61) x Ext2(m61)` 3PC session engine.
struct TwoPlaneExt2Engine {
    /// Pair-derived MAC key parts: `delta_p[i]` is derived from the pair seed of the two custodians
    /// OTHER than `i`, so custodian `i` never knows `delta_p[i]`!
    delta_p: [Ext2P61; 3],
    delta_q: [Ext2M61; 3],
    /// Global MAC keys (`sum delta_p`, `sum delta_q`) used strictly by the correlated-randomness dealer.
    global_dp: Ext2P61,
    global_dq: Ext2M61,
    /// Public-constant / opening verification key shares (`alpha[0] = d[1]+d[2]`, `alpha[1] = d[0]`, `alpha[2] = 0`).
    alpha_p: [Ext2P61; 3],
    alpha_q: [Ext2M61; 3],
    dealer_rng: XofStream,
    checks: Vec<OpenedCheck>,
}

impl TwoPlaneExt2Engine {
    fn new(pair_seeds: [[u8; 32]; 3], session_nonce: &[u8; 32]) -> Self {
        // pair_seeds[0] shared by {1, 2} -> derives delta[0] (unknown to custodian 0)
        // pair_seeds[1] shared by {0, 2} -> derives delta[1] (unknown to custodian 1)
        // pair_seeds[2] shared by {0, 1} -> derives delta[2] (unknown to custodian 2)
        let delta_p: [Ext2P61; 3] = std::array::from_fn(|missing| {
            let mut s = XofStream::new(&pair_seeds[missing], b"mac-key-p61-ext2", session_nonce);
            s.next_ext2_p61()
        });
        let delta_q: [Ext2M61; 3] = std::array::from_fn(|missing| {
            let mut s = XofStream::new(&pair_seeds[missing], b"mac-key-m61-ext2", session_nonce);
            s.next_ext2_m61()
        });
        let global_dp = delta_p[0].add(delta_p[1]).add(delta_p[2]);
        let global_dq = delta_q[0].add(delta_q[1]).add(delta_q[2]);
        let alpha_p = [delta_p[1].add(delta_p[2]), delta_p[0], Ext2P61::ZERO];
        let alpha_q = [delta_q[1].add(delta_q[2]), delta_q[0], Ext2M61::ZERO];

        let mut dh = Ts::new(ds::NOISE);
        dh.absorb(b"hfhss/threshold-decrypt/dealer-prg/v1")
            .absorb(&pair_seeds[0])
            .absorb(&pair_seeds[1])
            .absorb(&pair_seeds[2])
            .absorb(session_nonce);
        let dealer_seed = dh.digest();
        let dealer_rng = XofStream::new(&dealer_seed, b"dealer-corr", session_nonce);

        Self {
            delta_p,
            delta_q,
            global_dp,
            global_dq,
            alpha_p,
            alpha_q,
            dealer_rng,
            checks: Vec::new(),
        }
    }

    /// Authenticate an integer `val` known to BOTH custodians `i < j` with zero communication:
    /// - `i` holds value `val` and MAC `(Delta_j + Delta_k) * val`,
    /// - `j` holds value `0` and MAC `Delta_i * val`,
    /// - `k` holds `(0, 0)`.
    fn pair_auth(&self, i: usize, j: usize, val: i128) -> Auth2Share {
        self.pair_auth_planes(i, j, p61_from_i128(val), m61_from_i128(val))
    }

    fn pair_auth_planes(&self, i: usize, j: usize, vp_val: u64, vq_val: u64) -> Auth2Share {
        let (i, j) = (i.min(j), i.max(j));
        let k = 3 - i - j;
        let mut sh = Auth2Share::default();
        sh.vp[i] = vp_val;
        sh.vq[i] = vq_val;
        let dp_i = self.delta_p[j].add(self.delta_p[k]);
        let dq_i = self.delta_q[j].add(self.delta_q[k]);
        sh.mp[i] = dp_i.scale(vp_val);
        sh.mq[i] = dq_i.scale(vq_val);
        sh.mp[j] = self.delta_p[i].scale(vp_val);
        sh.mq[j] = self.delta_q[i].scale(vq_val);
        sh
    }

    /// Add a public integer `c` to an authenticated share (using pair `{0, 1}`).
    fn add_public(&self, x: Auth2Share, c: i128) -> Auth2Share {
        x.add(self.pair_auth(0, 1, c))
    }

    /// Dealer-authenticated correlated share of an integer `val` (only used for independent masks /
    /// Beaver triples sampled by the preprocessing source, never on user secret inputs).
    fn dealer_auth(&mut self, val: i128) -> Auth2Share {
        self.dealer_auth_planes(p61_from_i128(val), m61_from_i128(val))
    }

    fn dealer_auth_planes(&mut self, vp_val: u64, vq_val: u64) -> Auth2Share {
        let vp0 = self.dealer_rng.next_fp61();
        let vp1 = self.dealer_rng.next_fp61();
        let vp2 = fp61_sub(vp_val, fp61_add(vp0, vp1));
        let vq0 = self.dealer_rng.next_m61();
        let vq1 = self.dealer_rng.next_m61();
        let vq2 = m61_sub(vq_val, m61_add(vq0, vq1));

        let mp0 = self.dealer_rng.next_ext2_p61();
        let mp1 = self.dealer_rng.next_ext2_p61();
        let mp2 = self.global_dp.scale(vp_val).sub(mp0).sub(mp1);

        let mq0 = self.dealer_rng.next_ext2_m61();
        let mq1 = self.dealer_rng.next_ext2_m61();
        let mq2 = self.global_dq.scale(vq_val).sub(mq0).sub(mq1);

        Auth2Share { vp: [vp0, vp1, vp2], vq: [vq0, vq1, vq2], mp: [mp0, mp1, mp2], mq: [mq0, mq1, mq2] }
    }

    /// Sample an authenticated two-plane Beaver triple `([a], [b], [a*b])` where `a, b` are uniform
    /// independently in `F_{p61}` and `F_{m61}`.
    fn sample_beaver_triple(&mut self) -> (Auth2Share, Auth2Share, Auth2Share) {
        let ap = self.dealer_rng.next_fp61();
        let aq = self.dealer_rng.next_m61();
        let bp = self.dealer_rng.next_fp61();
        let bq = self.dealer_rng.next_m61();
        let cp = fp61_mul(ap, bp);
        let cq = m61_mul(aq, bq);
        (
            self.dealer_auth_planes(ap, aq),
            self.dealer_auth_planes(bp, bq),
            self.dealer_auth_planes(cp, cq),
        )
    }

    /// Open `sh` in both planes, checking canonical word reduction and recording its MAC check.
    fn open_and_record(&mut self, sh: Auth2Share) -> Result<(u64, u64), ThresholdDecryptError> {
        for p in 0..3 {
            if sh.vp[p] >= P61 {
                return Err(ThresholdDecryptError::UnreducedShare { party: p, plane: "p61" });
            }
            if sh.vq[p] >= M61 {
                return Err(ThresholdDecryptError::UnreducedShare { party: p, plane: "m61" });
            }
        }
        let op = fp61_add(fp61_add(sh.vp[0], sh.vp[1]), sh.vp[2]);
        let oq = m61_add(m61_add(sh.vq[0], sh.vq[1]), sh.vq[2]);
        self.checks.push(OpenedCheck { opened_p: op, opened_q: oq, mp: sh.mp, mq: sh.mq });
        Ok((op, oq))
    }

    /// Authenticated two-plane Beaver multiplication `[x] * [y]` in `F_{p61} x F_{m61}`.
    fn beaver_mul(
        &mut self,
        x: Auth2Share,
        y: Auth2Share,
        tamper_open: Option<(usize, u64)>,
    ) -> Result<Auth2Share, ThresholdDecryptError> {
        let (a, b, c) = self.sample_beaver_triple();
        let mut d_sh = x.sub(a);
        let e_sh = y.sub(b);
        if let Some((party, delta)) = tamper_open {
            d_sh.vp[party] = fp61_add(d_sh.vp[party], delta % P61);
            d_sh.vq[party] = m61_add(d_sh.vq[party], delta % M61);
        }
        let (dp, dq) = self.open_and_record(d_sh)?;
        let (ep, eq) = self.open_and_record(e_sh)?;
        let db = b.scale_planes(dp, dq);
        let ea = a.scale_planes(ep, eq);
        let de = self.pair_auth_planes(0, 1, fp61_mul(dp, ep), m61_mul(dq, eq));
        Ok(c.add(db).add(ea).add(de))
    }

    /// Commit-then-challenge batched `Ext2(p61) x Ext2(m61)` MAC verification across ALL recorded
    /// openings. Fails closed on any single-plane (`p61` or `m61`) or dual-plane forgery with
    /// soundness `< 2^-121.97`.
    fn verify_all_macs(&self, stage: &'static str) -> Result<(), ThresholdDecryptError> {
        // 1. Each custodian commits to its own Ext2(p61) and Ext2(m61) MAC shares first.
        let mut mac_commits = [[0u8; 32]; 3];
        for p in 0..3 {
            let mut h = Ts::new(ds::NOISE);
            h.absorb(b"hfhss/threshold-decrypt/mac-commit/v1")
                .absorb(stage.as_bytes())
                .absorb(&[p as u8]);
            for chk in &self.checks {
                h.absorb_u64(chk.mp[p].0)
                    .absorb_u64(chk.mp[p].1)
                    .absorb_u64(chk.mq[p].0)
                    .absorb_u64(chk.mq[p].1);
            }
            mac_commits[p] = h.digest();
        }

        // 2. Squeeze Fiat-Shamir Ext2(p61) and Ext2(m61) batch weights AFTER fixing openings & commitments.
        let mut fh = Ts::new(ds::NOISE);
        fh.absorb(b"hfhss/threshold-decrypt/fs-mac-batch/v1")
            .absorb(stage.as_bytes())
            .absorb_u64(self.checks.len() as u64);
        for chk in &self.checks {
            fh.absorb_u64(chk.opened_p).absorb_u64(chk.opened_q);
        }
        for c in &mac_commits {
            fh.absorb(c);
        }
        let chal_seed = fh.digest();
        let mut chal_rng = XofStream::new(&chal_seed, b"mac-chi", &[0u8; 32]);

        let mut sigma_p = [Ext2P61::ZERO; 3];
        let mut sigma_q = [Ext2M61::ZERO; 3];
        for chk in &self.checks {
            let chi_p = chal_rng.next_ext2_p61();
            let chi_q = chal_rng.next_ext2_m61();
            for p in 0..3 {
                let res_p = chk.mp[p].sub(self.alpha_p[p].scale(chk.opened_p));
                let res_q = chk.mq[p].sub(self.alpha_q[p].scale(chk.opened_q));
                sigma_p[p] = sigma_p[p].add(chi_p.mul(res_p));
                sigma_q[p] = sigma_q[p].add(chi_q.mul(res_q));
            }
        }

        let tot_p = sigma_p[0].add(sigma_p[1]).add(sigma_p[2]);
        if tot_p != Ext2P61::ZERO {
            return Err(ThresholdDecryptError::MacCheckFailed { stage, plane: "Ext2(p61)" });
        }
        let tot_q = sigma_q[0].add(sigma_q[1]).add(sigma_q[2]);
        if tot_q != Ext2M61::ZERO {
            return Err(ThresholdDecryptError::MacCheckFailed { stage, plane: "Ext2(m61)" });
        }
        Ok(())
    }
}

/// Replicated 3-custodian cluster executing smudging-free UC threshold decryption (`ePrint 2025/1781`).
///
/// The LWE secret key `S` (dimension `d_lwe x n_out`) is additively split into three pair-known
/// shares `S = S_{01} + S_{12} + S_{20}`, where each pair `{i, j}` holds `S_{ij}` (derived from
/// `pair_seeds[3 - i - j]`). Any single corrupt custodian learns only 2 of the 3 shares, leaving
/// `S` statistically hidden, while every honest pair authenticates its partial decryption
/// `H_{ij} = (A * S_{ij}) mod Q` directly into `Ext2(p61) x Ext2(m61)` with zero communication.
#[derive(Clone, Debug)]
pub struct SmudgingFreeCustodianCluster {
    pub params: ThresholdDecryptParams,
    pub d_lwe: usize,
    pub n_out: usize,
    /// Pair seeds: `pair_seeds[k]` is shared by the two custodians OTHER than `k`.
    pair_seeds: [[u8; 32]; 3],
    /// Pair-known ternary secret-key shares `s_pair[missing][row * n_out + col] in {-1, 0, 1}`.
    s_pair: [Vec<i8>; 3],
}

impl SmudgingFreeCustodianCluster {
    /// Setup a 3-custodian cluster with replicated ternary secret key shares `S = S_01 + S_12 + S_20`.
    pub fn setup(
        params: ThresholdDecryptParams,
        d_lwe: usize,
        n_out: usize,
        pair_seeds: [[u8; 32]; 3],
    ) -> Result<Self, ThresholdDecryptError> {
        if d_lwe == 0 || n_out == 0 {
            return Err(ThresholdDecryptError::DimensionMismatch);
        }
        let len = d_lwe * n_out;
        let s_pair: [Vec<i8>; 3] = std::array::from_fn(|missing| {
            let mut rng = XofStream::new(&pair_seeds[missing], b"lwe-secret-ternary", &[missing as u8; 32]);
            (0..len)
                .map(|_| {
                    let b = rng.next_u64() % 3;
                    (b as i8) - 1
                })
                .collect()
        });
        Ok(Self { params, d_lwe, n_out, pair_seeds, s_pair })
    }

    /// Reconstruct the combined secret key `S = S_01 + S_12 + S_20` (test fixture generation only).
    #[cfg(test)]
    pub(crate) fn combined_secret_key(&self) -> Vec<i64> {
        let len = self.d_lwe * self.n_out;
        (0..len)
            .map(|i| self.s_pair[0][i] as i64 + self.s_pair[1][i] as i64 + self.s_pair[2][i] as i64)
            .collect()
    }

    /// Encrypt an `m_rows x n_out` message matrix `messages` under public `m_rows x d_lwe` mask `a_pub`
    /// and caller-supplied LWE error matrix `noise` (`|noise[idx]| <= Delta / 4`):
    /// `Y = center_Q(A * S + Delta * messages + noise)` (test fixture generation only).
    #[cfg(test)]
    pub(crate) fn encrypt_matrix_lwe(
        &self,
        a_pub: &[i64],
        messages: &[i64],
        noise: &[i64],
        m_rows: usize,
    ) -> Result<Vec<i64>, ThresholdDecryptError> {
        if a_pub.len() != m_rows * self.d_lwe
            || messages.len() != m_rows * self.n_out
            || noise.len() != m_rows * self.n_out
        {
            return Err(ThresholdDecryptError::DimensionMismatch);
        }
        let q = self.params.q as i128;
        let h = self.params.h as i128;
        let delta = self.params.delta() as i128;
        let s_tot = self.combined_secret_key();
        let mut y_pub = Vec::with_capacity(m_rows * self.n_out);
        for row in 0..m_rows {
            for col in 0..self.n_out {
                let mut dot = 0i128;
                for kk in 0..self.d_lwe {
                    dot += (a_pub[row * self.d_lwe + kk] as i128) * (s_tot[kk * self.n_out + col] as i128);
                }
                let idx = row * self.n_out + col;
                let phase = delta * (messages[idx] as i128) + (noise[idx] as i128);
                let mut r = (dot + phase).rem_euclid(q);
                if r > h {
                    r -= q;
                }
                y_pub.push(r as i64);
            }
        }
        Ok(y_pub)
    }

    /// Compute the three pair-known partial decryptions `H_{ij} = center_Q(A * S_{ij})` for pairs
    /// `({1, 2}, {0, 2}, {0, 1})` indexed by the missing custodian `missing in 0..3`.
    fn pair_partials(&self, a_pub: &[i64], m_rows: usize) -> [Vec<i64>; 3] {
        let q = self.params.q as i128;
        let h = self.params.h as i128;
        std::array::from_fn(|missing| {
            let mut out = Vec::with_capacity(m_rows * self.n_out);
            for row in 0..m_rows {
                for col in 0..self.n_out {
                    let mut dot = 0i128;
                    for kk in 0..self.d_lwe {
                        dot += (a_pub[row * self.d_lwe + kk] as i128)
                            * (self.s_pair[missing][kk * self.n_out + col] as i128);
                    }
                    let mut r = dot.rem_euclid(q);
                    if r > h {
                        r -= q;
                    }
                    out.push(r as i64);
                }
            }
            out
        })
    }

    /// Insecure baseline for contrast tests: broadcasts raw partial decryptions `y_p = delta_{p,0} Y - A S_p`,
    /// returning `(rounded_messages, leaked_raw_noise)` to demonstrate why `ePrint 2024/116` / `2026/2546`
    /// recover the secret key when unrounded phases are opened without smudging.
    #[cfg(test)]
    pub(crate) fn insecure_raw_partial_decrypt_leaks_noise(
        &self,
        y_pub: &[i64],
        a_pub: &[i64],
        m_rows: usize,
    ) -> Result<(Vec<i64>, Vec<i64>), ThresholdDecryptError> {
        if a_pub.len() != m_rows * self.d_lwe || y_pub.len() != m_rows * self.n_out {
            return Err(ThresholdDecryptError::DimensionMismatch);
        }
        let q = self.params.q as i128;
        let h = self.params.h as i128;
        let delta = self.params.delta() as i128;
        let partials = self.pair_partials(a_pub, m_rows);
        let mut rounded = Vec::with_capacity(y_pub.len());
        let mut leaked_noise = Vec::with_capacity(y_pub.len());
        for idx in 0..y_pub.len() {
            let raw = (y_pub[idx] as i128)
                - (partials[0][idx] as i128)
                - (partials[1][idx] as i128)
                - (partials[2][idx] as i128);
            let mut phi = raw.rem_euclid(q);
            if phi > h {
                phi -= q;
            }
            // Standard nearest-integer round of the exposed noisy phase:
            let m_hat = (phi + delta / 2).div_euclid(delta);
            let e_leaked = phi - m_hat * delta;
            rounded.push(m_hat as i64);
            leaked_noise.push(e_leaked as i64);
        }
        Ok((rounded, leaked_noise))
    }

    /// Execute smudging-free MPC-rounded 3PC threshold decryption (`ePrint 2025/1781`) over a
    /// verified [`Settled`] `Q5Lift` output `settled.value()`, enforcing exact relation, operand
    /// digests `(expected_a_digest, expected_w_digest)`, context, and dimension binding before
    /// touching custodian key shares.
    pub fn threshold_decrypt_settled_q5(
        &self,
        settled: &Settled<Vec<i64>>,
        expected_a_digest: &Digest,
        expected_w_digest: &Digest,
        expected_context: &Digest,
        a_pub: &[i64],
        session_nonce: &[u8; 32],
    ) -> Result<ThresholdDecryptResult, ThresholdDecryptError> {
        let st = settled.statement();
        if self.params.q != Q5
            || st.relation != SettledRelation::Q5Lift
            || st.n != self.n_out
            || st.m == 0
            || st.a_digest != *expected_a_digest
            || st.w_digest != *expected_w_digest
            || st.context != *expected_context
            || settled.value().len() != st.m * st.n
        {
            return Err(ThresholdDecryptError::SettledStatementMismatch);
        }
        self.threshold_decrypt_3pc_inner(settled.value(), a_pub, st.m, session_nonce)
    }

    fn threshold_decrypt_3pc_inner(
        &self,
        y_pub: &[i64],
        a_pub: &[i64],
        m_rows: usize,
        session_nonce: &[u8; 32],
    ) -> Result<ThresholdDecryptResult, ThresholdDecryptError> {
        #[cfg(test)]
        {
            self.threshold_decrypt_3pc_with_tamper(y_pub, a_pub, m_rows, session_nonce, None)
        }
        #[cfg(not(test))]
        {
            self.threshold_decrypt_3pc_core(y_pub, a_pub, m_rows, session_nonce)
        }
    }

    #[cfg(not(test))]
    fn threshold_decrypt_3pc_core(
        &self,
        y_pub: &[i64],
        a_pub: &[i64],
        m_rows: usize,
        session_nonce: &[u8; 32],
    ) -> Result<ThresholdDecryptResult, ThresholdDecryptError> {
        let len = m_rows * self.n_out;
        if a_pub.len() != m_rows * self.d_lwe || y_pub.len() != len {
            return Err(ThresholdDecryptError::DimensionMismatch);
        }

        let mut eng = TwoPlaneExt2Engine::new(self.pair_seeds, session_nonce);
        let q = self.params.q as i128;
        let h = self.params.h as i128;
        let offset = self.params.offset() as i128;
        let pinv = p61_inv_mod_m61();
        let trunc_shift = self.params.delta_bits - 3;
        let trunc_params = RnsTruncParams::deployed(self.params.value_bits, trunc_shift);
        trunc_params
            .validate()
            .map_err(|_| ThresholdDecryptError::InvalidParams("invalid rns_trunc params"))?;

        let mut pair_kq_rng: [XofStream; 3] = std::array::from_fn(|missing| {
            XofStream::new(&self.pair_seeds[missing], b"modq-quot-pad", session_nonce)
        });
        let mut pair_trunc_rng: [XofStream; 3] = std::array::from_fn(|missing| {
            XofStream::new(&self.pair_seeds[missing], b"rns-trunc-mask", session_nonce)
        });

        let partials = self.pair_partials(a_pub, m_rows);
        let pairs = [(1usize, 2usize), (0usize, 2usize), (0usize, 1usize)];
        let mut final_m_shares: Vec<Auth2Share> = Vec::with_capacity(len);

        for idx in 0..len {
            let mut u_off = eng.pair_auth(0, 1, y_pub[idx] as i128 + offset);
            for (missing, &(pi, pj)) in pairs.iter().enumerate() {
                u_off = u_off.sub(eng.pair_auth(pi, pj, partials[missing][idx] as i128));
            }
            let r_q = eng.dealer_rng.next_below_u64(self.params.q);
            let (b_val, r_lo_val) = if r_q <= self.params.h {
                (0i128, r_q as i128)
            } else {
                (1i128, (r_q - self.params.h - 1) as i128)
            };
            let sh_r_lo = eng.dealer_auth(r_lo_val);
            let sh_b = eng.dealer_auth(b_val);
            let sh_r_q = sh_r_lo.add(sh_b.scale_int(h + 1));

            let mut kq_pad = Auth2Share::default();
            for (missing, &(pi, pj)) in pairs.iter().enumerate() {
                let k_ij = pair_kq_rng[missing].next_below_u128(self.params.k_q_max) as i128;
                kq_pad = kq_pad.add(eng.pair_auth(pi, pj, k_ij * q));
            }
            let (u_hat_p, u_hat_q) = eng.open_and_record(u_off.add(sh_r_q).add(kq_pad))?;
            let z_open = crt_centered(u_hat_p, u_hat_q, pinv).rem_euclid(q);
            let k_coeff = if z_open >= h { -(h + 1) } else { h };
            let sh_x = eng.pair_auth(0, 1, z_open).sub(sh_r_lo).add(sh_b.scale_int(k_coeff));

            let mut r_trunc_sum = Auth2Share::default();
            let mut q_trunc_sum = Auth2Share::default();
            for (missing, &(pi, pj)) in pairs.iter().enumerate() {
                let pm: PairMask = pair_mask(pair_trunc_rng[missing].next_u128(), &trunc_params);
                r_trunc_sum = r_trunc_sum.add(eng.pair_auth(pi, pj, pm.r));
                q_trunc_sum = q_trunc_sum.add(eng.pair_auth(pi, pj, pm.q));
            }
            let (xhat_p, xhat_q) = eng.open_and_record(sh_x.add(r_trunc_sum))?;
            let t_pub = output_public(crt_centered(xhat_p, xhat_q, pinv), trunc_shift);
            let sh_v = eng.add_public(eng.pair_auth(0, 1, t_pub).sub(q_trunc_sum), 4);

            let b0_v = (eng.dealer_rng.next_u64() & 1) as i128;
            let b1_v = (eng.dealer_rng.next_u64() & 1) as i128;
            let b2_v = (eng.dealer_rng.next_u64() & 1) as i128;
            let r_hi_v = (eng.dealer_rng.next_u128() & ((1u128 << (MASK_BITS - 3)) - 1)) as i128;
            let sh_b0 = eng.dealer_auth(b0_v);
            let sh_b1 = eng.dealer_auth(b1_v);
            let sh_b2 = eng.dealer_auth(b2_v);
            let sh_r_hi = eng.dealer_auth(r_hi_v);
            let sh_r_mask = sh_r_hi.scale_int(8).add(sh_b0).add(sh_b1.scale_int(2)).add(sh_b2.scale_int(4));

            let (vhat_p, vhat_q) = eng.open_and_record(sh_v.add(sh_r_mask))?;
            let vhat_int = crt_centered(vhat_p, vhat_q, pinv);
            let q_pub = vhat_int.div_euclid(8);
            let u = vhat_int.rem_euclid(8) as u8;
            let (u0, u1, u2) = (u & 1, (u >> 1) & 1, (u >> 2) & 1);

            let sh_zero = Auth2Share::default();
            let sh_one = eng.pair_auth(0, 1, 1);
            let g0 = if u0 == 0 { sh_b0 } else { sh_zero };
            let g1 = if u1 == 0 { sh_b1 } else { sh_zero };
            let e1 = if u1 == 0 { sh_one.sub(sh_b1) } else { sh_b1 };
            let g2 = if u2 == 0 { sh_b2 } else { sh_zero };
            let e2 = if u2 == 0 { sh_one.sub(sh_b2) } else { sh_b2 };

            let prod1 = eng.beaver_mul(e1, g0, None)?;
            let prod2 = eng.beaver_mul(e2, g1.add(prod1), None)?;
            let sh_carry = g2.add(prod2);

            final_m_shares.push(
                eng.pair_auth(0, 1, q_pub - (self.params.m_bias as i128 + 1))
                    .sub(sh_r_hi)
                    .sub(sh_carry),
            );
        }

        eng.verify_all_macs("pre_open_mpc_round")?;
        let mut plaintexts = Vec::with_capacity(len);
        for sh_m in final_m_shares {
            let (mp_open, mq_open) = eng.open_and_record(sh_m)?;
            plaintexts.push(crt_centered(mp_open, mq_open, pinv) as i64);
        }
        eng.verify_all_macs("final_plaintext_open")?;

        Ok(ThresholdDecryptResult {
            plaintexts,
            mac_checked_openings: eng.checks.len(),
            rns_trunc_privacy_log2: self.params.rns_trunc_privacy_log2(),
        })
    }

    /// Test-only entry point exposing explicit active-malicious fault injection hooks.
    #[cfg(test)]
    pub(crate) fn threshold_decrypt_3pc_with_tamper(
        &self,
        y_pub: &[i64],
        a_pub: &[i64],
        m_rows: usize,
        session_nonce: &[u8; 32],
        tamper: Option<CustodianTamper>,
    ) -> Result<ThresholdDecryptResult, ThresholdDecryptError> {
        let len = m_rows * self.n_out;
        if a_pub.len() != m_rows * self.d_lwe || y_pub.len() != len {
            return Err(ThresholdDecryptError::DimensionMismatch);
        }

        let mut eng = TwoPlaneExt2Engine::new(self.pair_seeds, session_nonce);
        let q = self.params.q as i128;
        let h = self.params.h as i128;
        let offset = self.params.offset() as i128;
        let pinv = p61_inv_mod_m61();
        let trunc_shift = self.params.delta_bits - 3;
        let trunc_params = RnsTruncParams::deployed(self.params.value_bits, trunc_shift);
        trunc_params
            .validate()
            .map_err(|_| ThresholdDecryptError::InvalidParams("invalid rns_trunc params"))?;

        // Pair streams for wrap-free mod-Q quotient pads & rns_trunc pair masks.
        let mut pair_kq_rng: [XofStream; 3] = std::array::from_fn(|missing| {
            XofStream::new(&self.pair_seeds[missing], b"modq-quot-pad", session_nonce)
        });
        let mut pair_trunc_rng: [XofStream; 3] = std::array::from_fn(|missing| {
            XofStream::new(&self.pair_seeds[missing], b"rns-trunc-mask", session_nonce)
        });

        let partials = self.pair_partials(a_pub, m_rows);
        let pairs = [(1usize, 2usize), (0usize, 2usize), (0usize, 1usize)]; // indexed by missing custodian 0, 1, 2

        let mut final_m_shares: Vec<Auth2Share> = Vec::with_capacity(len);

        for idx in 0..len {
            // ------------------------------------------------------------------
            // Stage 1: Pair-authenticated [U_off] = [Y + offset - H_01 - H_12 - H_20]
            //          and wrap-free mod-Q reduction to exact integer [x] in (0, H).
            // ------------------------------------------------------------------
            let mut u_off = eng.pair_auth(0, 1, y_pub[idx] as i128 + offset);
            for (missing, &(pi, pj)) in pairs.iter().enumerate() {
                let mut h_val = eng.pair_auth(pi, pj, partials[missing][idx] as i128);
                if let Some(CustodianTamper::CorruptPartialDecryption { party, index, delta_q }) = tamper {
                    if index == idx && (party == pi || party == pj) {
                        // Corrupt custodian shifts its own contribution to H_{ij}, while its honest
                        // partner still computes the honest MAC term -> leaves Delta_{party} * delta_q!
                        let dp = p61_from_i128(delta_q as i128);
                        let dq = m61_from_i128(delta_q as i128);
                        if party == pi {
                            h_val.vp[pi] = fp61_add(h_val.vp[pi], dp);
                            h_val.vq[pi] = m61_add(h_val.vq[pi], dq);
                            let known_p = eng.delta_p[pj].add(eng.delta_p[missing]);
                            let known_q = eng.delta_q[pj].add(eng.delta_q[missing]);
                            h_val.mp[pi] = h_val.mp[pi].add(known_p.scale(dp));
                            h_val.mq[pi] = h_val.mq[pi].add(known_q.scale(dq));
                        } else {
                            // Party pj only holds a MAC term for pair_auth(pi, pj); shifting it breaks MAC.
                            h_val.mp[pj] = h_val.mp[pj].add(eng.delta_p[pi].scale(dp));
                            h_val.mq[pj] = h_val.mq[pj].add(eng.delta_q[pi].scale(dq));
                        }
                    }
                }
                u_off = u_off.sub(h_val);
            }

            if let Some(CustodianTamper::PlanePZeroDivisor { party, index, delta_p }) = tamper {
                if index == idx {
                    u_off.vp[party] = fp61_add(u_off.vp[party], delta_p % P61);
                }
            }
            if let Some(CustodianTamper::PlaneQZeroDivisor { party, index, delta_m }) = tamper {
                if index == idx {
                    u_off.vq[party] = m61_add(u_off.vq[party], delta_m % M61);
                }
            }

            // Sample EXACT uniform r_Q in [0, Q):
            // r_Q = r_lo + b * (H + 1), with b = 0 => r_lo in [0, H], b = 1 => r_lo in [0, H - 1].
            let r_q = eng.dealer_rng.next_below_u64(self.params.q);
            let (b_val, r_lo_val) = if r_q <= self.params.h {
                (0i128, r_q as i128)
            } else {
                (1i128, (r_q - self.params.h - 1) as i128)
            };
            let sh_r_lo = eng.dealer_auth(r_lo_val);
            let sh_b = eng.dealer_auth(b_val);
            let sh_r_q = sh_r_lo.add(sh_b.scale_int(h + 1));

            // Add 3 pair-known wrap-free quotient pads `k_{ij} * Q` so opening `U_hat` over M hides
            // both the wrap count `k` (`< 2^-64` TVD) and the residue `z` (`0` TVD).
            let mut kq_pad = Auth2Share::default();
            for (missing, &(pi, pj)) in pairs.iter().enumerate() {
                let k_ij = pair_kq_rng[missing].next_below_u128(self.params.k_q_max) as i128;
                kq_pad = kq_pad.add(eng.pair_auth(pi, pj, k_ij * q));
            }
            let u_hat_sh = u_off.add(sh_r_q).add(kq_pad);
            let (u_hat_p, u_hat_q) = eng.open_and_record(u_hat_sh)?;
            let u_hat_int = crt_centered(u_hat_p, u_hat_q, pinv);
            let z_open = u_hat_int.rem_euclid(q);

            // Exact integer phase in (0, H) with zero communication:
            // x = z_open - r_lo + b * (if z_open >= H { -(H + 1) } else { H }).
            let k_coeff = if z_open >= h { -(h + 1) } else { h };
            let sh_x = eng
                .pair_auth(0, 1, z_open)
                .sub(sh_r_lo)
                .add(sh_b.scale_int(k_coeff));

            // ------------------------------------------------------------------
            // Stage 2A: Wrap-free `dark_nonlin::rns_trunc` at shift s' = delta_bits - 3
            //           => [t] = [8 * (m + m_bias + 1) + c], c in {-3..=3} for all |e| <= Delta/4!
            // ------------------------------------------------------------------
            let mut r_trunc_sum = Auth2Share::default();
            let mut q_trunc_sum = Auth2Share::default();
            for (missing, &(pi, pj)) in pairs.iter().enumerate() {
                let pm: PairMask = pair_mask(pair_trunc_rng[missing].next_u128(), &trunc_params);
                r_trunc_sum = r_trunc_sum.add(eng.pair_auth(pi, pj, pm.r));
                q_trunc_sum = q_trunc_sum.add(eng.pair_auth(pi, pj, pm.q));
            }
            let mut xhat_sh = sh_x.add(r_trunc_sum);
            if let Some(CustodianTamper::CorruptRnsTruncOpening { party, index, delta }) = tamper {
                if index == idx {
                    xhat_sh.vp[party] = fp61_add(xhat_sh.vp[party], delta % P61);
                    xhat_sh.vq[party] = m61_add(xhat_sh.vq[party], delta % M61);
                }
            }
            let (xhat_p, xhat_q) = eng.open_and_record(xhat_sh)?;
            let xhat_int = crt_centered(xhat_p, xhat_q, pinv);
            let t_pub = output_public(xhat_int, trunc_shift);
            let sh_t = eng.pair_auth(0, 1, t_pub).sub(q_trunc_sum);

            // ------------------------------------------------------------------
            // Stage 2B: Exact 3-bit carry extraction on [v] = [t] + 4 = [8 * (m + m_bias + 1) + r_low]
            //           where r_low in {1..=7} subset [0, 8).
            // ------------------------------------------------------------------
            let sh_v = eng.add_public(sh_t, 4);

            // Correlated mask: r_mask = 8 * r_hi + (b0 + 2*b1 + 4*b2), with r_hi uniform on [0, 2^(K-3)).
            let b0_v = (eng.dealer_rng.next_u64() & 1) as i128;
            let b1_v = (eng.dealer_rng.next_u64() & 1) as i128;
            let b2_v = (eng.dealer_rng.next_u64() & 1) as i128;
            let r_hi_v = (eng.dealer_rng.next_u128() & ((1u128 << (MASK_BITS - 3)) - 1)) as i128;
            let sh_b0 = eng.dealer_auth(b0_v);
            let sh_b1 = eng.dealer_auth(b1_v);
            let sh_b2 = eng.dealer_auth(b2_v);
            let sh_r_hi = eng.dealer_auth(r_hi_v);
            let sh_r_mask = sh_r_hi
                .scale_int(8)
                .add(sh_b0)
                .add(sh_b1.scale_int(2))
                .add(sh_b2.scale_int(4));

            let vhat_sh = sh_v.add(sh_r_mask);
            let (vhat_p, vhat_q) = eng.open_and_record(vhat_sh)?;
            let vhat_int = crt_centered(vhat_p, vhat_q, pinv);
            let q_pub = vhat_int.div_euclid(8);
            let u = vhat_int.rem_euclid(8) as u8;
            let (u0, u1, u2) = (u & 1, (u >> 1) & 1, (u >> 2) & 1);

            // Exact Boolean 3-bit comparator [1[u < r_3]] = g2 + e2 * (g1 + e1 * g0):
            let sh_zero = Auth2Share::default();
            let sh_one = eng.pair_auth(0, 1, 1);
            let g0 = if u0 == 0 { sh_b0 } else { sh_zero };
            let g1 = if u1 == 0 { sh_b1 } else { sh_zero };
            let e1 = if u1 == 0 { sh_one.sub(sh_b1) } else { sh_b1 };
            let g2 = if u2 == 0 { sh_b2 } else { sh_zero };
            let e2 = if u2 == 0 { sh_one.sub(sh_b2) } else { sh_b2 };

            let beaver_tamper = match tamper {
                Some(CustodianTamper::CorruptCarryBeaverOpening { party, index, delta }) if index == idx => {
                    Some((party, delta))
                }
                _ => None,
            };
            let prod1 = eng.beaver_mul(e1, g0, beaver_tamper)?;
            let prod2 = eng.beaver_mul(e2, g1.add(prod1), None)?;
            let sh_carry = g2.add(prod2);

            let sh_m = eng
                .pair_auth(0, 1, q_pub - (self.params.m_bias as i128 + 1))
                .sub(sh_r_hi)
                .sub(sh_carry);
            final_m_shares.push(sh_m);
        }

        // ----------------------------------------------------------------------
        // Stage 3: Active-malicious pre-open Ext2(p61) x Ext2(m61) MAC check!
        //          MUST succeed BEFORE ANY plaintext share of [m] is opened!
        // ----------------------------------------------------------------------
        eng.verify_all_macs("pre_open_mpc_round")?;

        // Open [m] and verify final output MACs before returning plaintexts.
        let mut plaintexts = Vec::with_capacity(len);
        for (idx, mut sh_m) in final_m_shares.into_iter().enumerate() {
            if let Some(CustodianTamper::CorruptFinalPlaintextShare { party, index, delta }) = tamper {
                if index == idx {
                    sh_m.vp[party] = fp61_add(sh_m.vp[party], delta % P61);
                    sh_m.vq[party] = m61_add(sh_m.vq[party], delta % M61);
                }
            }
            let (mp_open, mq_open) = eng.open_and_record(sh_m)?;
            let m_int = crt_centered(mp_open, mq_open, pinv);
            plaintexts.push(m_int as i64);
        }
        eng.verify_all_macs("final_plaintext_open")?;

        Ok(ThresholdDecryptResult {
            plaintexts,
            mac_checked_openings: eng.checks.len(),
            rns_trunc_privacy_log2: self.params.rns_trunc_privacy_log2(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_pair_seeds() -> [[u8; 32]; 3] {
        [[0x11u8; 32], [0x22u8; 32], [0x33u8; 32]]
    }

    fn splitmix(s: &mut u64) -> u64 {
        *s = s.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = *s;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    #[test]
    fn smudging_free_threshold_decrypt_exact_q5_and_qpt6() {
        for params in [
            ThresholdDecryptParams::q5(18, 500_000).unwrap(),
            ThresholdDecryptParams::pt6(),
        ] {
            let (m_rows, d_lwe, n_out) = (4usize, 16usize, 8usize);
            let cluster =
                SmudgingFreeCustodianCluster::setup(params, d_lwe, n_out, test_pair_seeds()).unwrap();
            let mut rng = 0x51a7_9b3c_d00d_42f1u64;
            let a_pub: Vec<i64> = (0..m_rows * d_lwe)
                .map(|_| {
                    let r = (splitmix(&mut rng) % params.q) as i64;
                    if r > params.h as i64 { r - params.q as i64 } else { r }
                })
                .collect();
            let edge_msgs = [
                params.msg_min(),
                params.msg_min() + 1,
                -1024,
                -1,
                0,
                1,
                1024,
                params.msg_max(),
            ];
            let messages: Vec<i64> = (0..m_rows * n_out)
                .map(|i| {
                    if i < edge_msgs.len() {
                        edge_msgs[i]
                    } else {
                        ((splitmix(&mut rng) % 200_001) as i64) - 100_000
                    }
                })
                .collect();
            let e_max = params.max_exact_noise();
            let noise: Vec<i64> = (0..m_rows * n_out)
                .map(|i| match i % 5 {
                    0 => -e_max,
                    1 => e_max,
                    2 => 0,
                    3 => e_max / 2,
                    _ => -e_max / 3,
                })
                .collect();

            let y_pub = cluster.encrypt_matrix_lwe(&a_pub, &messages, &noise, m_rows).unwrap();
            let nonce = [0xABu8; 32];
            let res = cluster
                .threshold_decrypt_3pc_with_tamper(&y_pub, &a_pub, m_rows, &nonce, None)
                .expect("honest 3PC threshold decrypt succeeds");

            assert_eq!(res.plaintexts, messages, "exact zero-residual recovery for Q={}", params.q);
            assert!(res.rns_trunc_privacy_log2 <= -70);
            assert!(res.mac_checked_openings >= 6 * m_rows * n_out);
        }
    }

    #[test]
    fn zero_noise_residual_in_opened_plaintext() {
        let params = ThresholdDecryptParams::pt6();
        let (m_rows, d_lwe, n_out) = (2usize, 12usize, 6usize);
        let cluster =
            SmudgingFreeCustodianCluster::setup(params, d_lwe, n_out, test_pair_seeds()).unwrap();
        let messages: Vec<i64> = vec![
            params.msg_min(),
            -42_000,
            -1,
            0,
            1,
            42_000,
            123_456,
            -987_654,
            7,
            -7,
            params.msg_max() - 1,
            params.msg_max(),
        ];
        let e_max = params.max_exact_noise();
        let mut rng = 0xCAFE_BABE_1234_5678u64;

        // Across 32 completely distinct LWE noise realizations spanning [-Delta/4, +Delta/4]:
        // 1. Insecure raw partial decryption leaks the exact non-zero LWE noise vector `e`.
        // 2. Smudging-free 3PC threshold decryption opens the EXACT deterministic integer `m`
        //    with ZERO noise residual and ZERO variation across noise realizations!
        for trial in 0u64..32 {
            let a_pub: Vec<i64> = (0..m_rows * d_lwe)
                .map(|_| {
                    let r = (splitmix(&mut rng) % params.q) as i64;
                    if r > params.h as i64 { r - params.q as i64 } else { r }
                })
                .collect();
            let noise: Vec<i64> = (0..messages.len())
                .map(|j| match (trial as usize + j) % 4 {
                    0 => -e_max,
                    1 => e_max,
                    2 => (splitmix(&mut rng) % (2 * e_max as u64 + 1)) as i64 - e_max,
                    _ => e_max - 1,
                })
                .collect();
            let y_pub = cluster.encrypt_matrix_lwe(&a_pub, &messages, &noise, m_rows).unwrap();

            // Contrast: naive raw partial decryption exposes the exact LWE noise e!
            let (raw_m, leaked_e) = cluster
                .insecure_raw_partial_decrypt_leaks_noise(&y_pub, &a_pub, m_rows)
                .unwrap();
            assert_eq!(raw_m, messages);
            assert_eq!(leaked_e, noise);
            assert!(leaked_e.iter().any(|&e| e != 0), "raw partial decryption leaks non-zero noise");

            // Smudging-free UC 3PC: exact integer plaintext with ZERO noise residual!
            let mut nonce = [0u8; 32];
            nonce[..8].copy_from_slice(&trial.to_le_bytes());
            let res = cluster
                .threshold_decrypt_3pc_with_tamper(&y_pub, &a_pub, m_rows, &nonce, None)
                .expect("honest smudging-free decrypt");
            assert_eq!(res.plaintexts, messages, "zero noise residual on trial {trial}");
            let max_residual = res
                .plaintexts
                .iter()
                .zip(&messages)
                .map(|(a, b)| (a - b).abs())
                .max()
                .unwrap();
            assert_eq!(max_residual, 0);
        }
    }

    #[test]
    fn rejects_corrupted_custodian_partial_before_open() {
        let params = ThresholdDecryptParams::q5(18, 500_000).unwrap();
        let (m_rows, d_lwe, n_out) = (2usize, 8usize, 4usize);
        let cluster =
            SmudgingFreeCustodianCluster::setup(params, d_lwe, n_out, test_pair_seeds()).unwrap();
        let a_pub: Vec<i64> = (0..m_rows * d_lwe).map(|i| (i as i64 * 17) - 50).collect();
        let messages: Vec<i64> = vec![-1000, -1, 0, 1, 42, 9999, -54321, 12345];
        let noise: Vec<i64> = vec![10, -25, 1000, -1000, 0, 55, -77, 123];
        let y_pub = cluster.encrypt_matrix_lwe(&a_pub, &messages, &noise, m_rows).unwrap();
        let nonce = [0x44u8; 32];

        // Honest baseline passes.
        assert_eq!(
            cluster
                .threshold_decrypt_3pc_with_tamper(&y_pub, &a_pub, m_rows, &nonce, None)
                .unwrap()
                .plaintexts,
            messages
        );

        // 1. Corrupt custodian partial decryption H_{ij} (both value-holder and MAC-partner, all 3 parties,
        //    including small +1 and reaction-oracle +Delta/2 shifts) -> MUST abort BEFORE plaintext open!
        for party in 0..3 {
            for delta_q in [1i64, -1, (params.delta() / 2) as i64] {
                let err = cluster
                    .threshold_decrypt_3pc_with_tamper(
                        &y_pub,
                        &a_pub,
                        m_rows,
                        &nonce,
                        Some(CustodianTamper::CorruptPartialDecryption { party, index: 3, delta_q }),
                    )
                    .unwrap_err();
                assert_eq!(
                    err,
                    ThresholdDecryptError::MacCheckFailed {
                        stage: "pre_open_mpc_round",
                        plane: "Ext2(p61)",
                    },
                    "corrupt partial by party {party} delta {delta_q} must abort before open"
                );
            }
        }

        // 2. Single-plane zero-divisor tamper on p61 ONLY (plane m61 untouched) -> caught by Ext2(p61)!
        let err_p = cluster
            .threshold_decrypt_3pc_with_tamper(
                &y_pub,
                &a_pub,
                m_rows,
                &nonce,
                Some(CustodianTamper::PlanePZeroDivisor { party: 1, index: 2, delta_p: 7 }),
            )
            .unwrap_err();
        assert_eq!(
            err_p,
            ThresholdDecryptError::MacCheckFailed {
                stage: "pre_open_mpc_round",
                plane: "Ext2(p61)",
            }
        );

        // 3. Single-plane zero-divisor tamper on m61 ONLY (plane p61 untouched) -> caught by Ext2(m61)!
        let err_q = cluster
            .threshold_decrypt_3pc_with_tamper(
                &y_pub,
                &a_pub,
                m_rows,
                &nonce,
                Some(CustodianTamper::PlaneQZeroDivisor { party: 2, index: 5, delta_m: 13 }),
            )
            .unwrap_err();
        assert_eq!(
            err_q,
            ThresholdDecryptError::MacCheckFailed {
                stage: "pre_open_mpc_round",
                plane: "Ext2(m61)",
            }
        );

        // 4. Tampering the `rns_trunc` masked opening `xhat` -> caught before plaintext open!
        let err_trunc = cluster
            .threshold_decrypt_3pc_with_tamper(
                &y_pub,
                &a_pub,
                m_rows,
                &nonce,
                Some(CustodianTamper::CorruptRnsTruncOpening { party: 0, index: 1, delta: 1 }),
            )
            .unwrap_err();
        assert!(matches!(
            err_trunc,
            ThresholdDecryptError::MacCheckFailed { stage: "pre_open_mpc_round", .. }
        ));

        // 5. Tampering the 3-bit carry Beaver opening -> caught before plaintext open!
        let err_beaver = cluster
            .threshold_decrypt_3pc_with_tamper(
                &y_pub,
                &a_pub,
                m_rows,
                &nonce,
                Some(CustodianTamper::CorruptCarryBeaverOpening { party: 2, index: 4, delta: 1 }),
            )
            .unwrap_err();
        assert!(matches!(
            err_beaver,
            ThresholdDecryptError::MacCheckFailed { stage: "pre_open_mpc_round", .. }
        ));

        // 6. Tampering the final opened plaintext share `[m]_p` -> caught at final MAC check!
        let err_final = cluster
            .threshold_decrypt_3pc_with_tamper(
                &y_pub,
                &a_pub,
                m_rows,
                &nonce,
                Some(CustodianTamper::CorruptFinalPlaintextShare { party: 1, index: 0, delta: 1 }),
            )
            .unwrap_err();
        assert!(matches!(
            err_final,
            ThresholdDecryptError::MacCheckFailed { stage: "final_plaintext_open", .. }
        ));
    }

    #[test]
    fn settled_q5_gate_consumes_authenticated_value_and_rejects_digest_mismatch() {
        use crate::bonsai_ternary_pouw::{lift_quotient, settle_q5_lift, IntWeight, H5};

        let params = ThresholdDecryptParams::q5(18, 500_000).unwrap();
        let (t_tok, k, n, d_lwe) = (2usize, 128usize, 4usize, 8usize);
        let cluster = SmudgingFreeCustodianCluster::setup(params, d_lwe, n, test_pair_seeds()).unwrap();
        let a_pub: Vec<i64> = (0..t_tok * d_lwe).map(|i| (i as i64 * 7) - 20).collect();
        let messages: Vec<i64> = vec![-12, 34, 0, 99, -55, 7, 1024, -2048];
        let noise: Vec<i64> = vec![11, -13, 0, 29, -31, 5, 17, -19];
        // Build a valid Q5Lift instance whose settled Y5 equals the encrypted ciphertext Y:
        let y_enc = cluster.encrypt_matrix_lwe(&a_pub, &messages, &noise, t_tok).unwrap();
        // Choose identity-like ternary W (codes_nk[col * k + col] = 1, scale = 1.0, lq = 1):
        let mut codes_nk = vec![0i8; n * k];
        for c in 0..n {
            codes_nk[c * k + c] = 1;
        }
        let scales = vec![1.0f32; n];
        let iw = IntWeight::from_ternary("settled_td_id", &codes_nk, &scales, n, k, 1);
        let mut bc = vec![0i64; t_tok * k];
        for t in 0..t_tok {
            for c in 0..n {
                assert!(y_enc[t * n + c].unsigned_abs() <= H5);
                bc[t * k + c] = y_enc[t * n + c];
            }
        }
        let z_wrap = lift_quotient(&bc, t_tok, &iw, &y_enc);
        let ctx = [0x99u8; 32];
        let settled = settle_q5_lift(&bc, &iw, &y_enc, &z_wrap, t_tok, &ctx).expect("settles");
        let st = *settled.statement();

        // Honest settled decrypt consumes settled.value() and recovers exact messages!
        let nonce = [0x55u8; 32];
        let res = cluster
            .threshold_decrypt_settled_q5(&settled, &st.a_digest, &st.w_digest, &ctx, &a_pub, &nonce)
            .expect("settled threshold decrypt succeeds");
        assert_eq!(res.plaintexts, messages);

        // Wrong a_digest, w_digest, or context MUST fail closed!
        let mut bad_a = st.a_digest;
        bad_a[0] ^= 1;
        assert_eq!(
            cluster
                .threshold_decrypt_settled_q5(&settled, &bad_a, &st.w_digest, &ctx, &a_pub, &nonce)
                .unwrap_err(),
            ThresholdDecryptError::SettledStatementMismatch
        );
        let mut bad_w = st.w_digest;
        bad_w[0] ^= 1;
        assert_eq!(
            cluster
                .threshold_decrypt_settled_q5(&settled, &st.a_digest, &bad_w, &ctx, &a_pub, &nonce)
                .unwrap_err(),
            ThresholdDecryptError::SettledStatementMismatch
        );
        let mut bad_ctx = ctx;
        bad_ctx[0] ^= 1;
        assert_eq!(
            cluster
                .threshold_decrypt_settled_q5(&settled, &st.a_digest, &st.w_digest, &bad_ctx, &a_pub, &nonce)
                .unwrap_err(),
            ThresholdDecryptError::SettledStatementMismatch
        );
    }
}
