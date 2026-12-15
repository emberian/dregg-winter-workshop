// SPDX-License-Identifier: AGPL-3.0-or-later
//! Smudging-free 3-custodian threshold decryption (`ePrint 2025/1781`) built directly atop
//! `dark_nonlin::rns_trunc` and two-plane `Ext2(p61) x Ext2(m61)` MAC checks, shipping:
//!
//! 1. **Real 3-process networked `Ext2` threshold decryption on Bonsai `U_p = S_p W` hints
//!    ([`NetworkedExt2Custodian`], [`BonsaiHintCustodianKey`], [`ThresholdMesh`]):**
//!    Three separate OS processes connected over bounded framed Unix or TCP sockets hold ONLY
//!    their two pairwise seeds and their own offline Bonsai weight hints `U_p = S_p W` (zero
//!    centralized dealer, zero global MAC key holder, zero raw LWE noise opened). Every
//!    multiplication uses rotating-role Beaver triples with 2-probe (`<= 2^-121.97`) sacrifice,
//!    mod-`Q` lifting and `rns_trunc` use pair-seeded wrap-free masks, and commit-then-reveal
//!    `Ext2(p61) x Ext2(m61)` batch MAC verification of everything opened so far precedes every
//!    further opening and aborts all three custodians in lockstep.
//! 2. **In-process reference ([`SmudgingFreeCustodianCluster`]):** single-process reference
//!    engine kept for fast unit cross-checks.
//!
//! # Why Smudging-Free MPC-Rounded Threshold Decryption?
//!
//! Standard threshold LWE/RLWE decryption has each custodian `p` broadcast a raw partial
//! decryption `y_p = delta_{p,0} * Y - A * U_p (mod Q)`. Summing the partials exposes the
//! unrounded phase `phi = Delta * m + e` in the clear, leaking the raw LWE evaluation noise `e`
//! (`ePrint 2024/116`, `ePrint 2026/2546`). Classical threshold FHE mitigates this by flooding
//! each partial decryption with super-polynomial smudging noise `sigma_smudge >= 2^lambda * |e|`,
//! inflating `log2 Q` by `>= 128` bits.
//!
//! Following the MPC-rounded smudging-free paradigm (`ePrint 2025/1781`), the three custodians
//! **never open** `y_p` or the noisy phase `phi = Delta * m + e`. Instead, they keep `[Y - A U]`
//! secret-shared across `M = p61 * m61 (~ 2^121.99)` with separate `Ext2(p61)` and `Ext2(m61)`
//! MACs and execute exact rounding `round(phi / Delta)` **inside 3PC** before opening the exact
//! integer plaintext `m = X * W`:
//!
//! 1. **Pair-authenticated Bonsai hint partials & dealer-free mod-`Q` lift:** The secret key is
//!    co-held across the three custodian pairs (`S = S_01 + S_12 + S_20`, matching `coheld5`)
//!    with precomputed offline Bonsai weight hints `U_{ij} = S_{ij} * W` (`U_p = S_p * W`).
//!    Each pair `{i, j}` locally computes `H_{ij} = center_Q(A * U_{ij})` in `O(T * d_LWE * N)`
//!    and authenticates it for free into `Ext2(p61) x Ext2(m61)`. Adding pair-seeded uniform
//!    mod-`Q` masks `r_{ij}` (`TVD = 0` on `Z_Q`) plus wrap-free quotient pads `k_{ij} * Q`
//!    opens `U_hat` to pair `{0, 1}`, yielding `[Z] = [x + q_wrap * Q]` with `q_wrap in {0, 1, 2}`
//!    separated by `0.5 * Q` guard bands; one dealer-free `rns_trunc` + 3-bit carry extraction
//!    recovers exact `[x] = [Z] - Q * [q_wrap] in (0, H)` with zero centralized dealer.
//! 2. **Wrap-free `rns_trunc` (`s' = s - 3`) + dealer-free 3-bit carry extraction:** Running
//!    `dark_nonlin::rns_trunc` (`K = 119`) at shift `s' = s - 3` (`2^{s'} = Delta / 8`) on `x`
//!    produces `[t] = [8 * (m + m_bias + 1) + c]` where for **every** `|e| <= Delta / 4` and
//!    **every** pair-mask triple `R in [-3 * 2^{s'-1}, 3 * 2^{s'-1})`, `c in {-3..=3}`
//!    deterministically! Thus `v = t + 4 = 8 * (m + m_bias + 1) + r_low` with
//!    `r_low in {1..=7} subset [0, 8)`. Masking `v` with dealer-free `[8 * r_hi + r_3]`
//!    (pair-summed `r_hi` and XOR of 3 pair-seeded bits for each bit of `r_3`) and computing
//!    `[carry] = [1[u < r_3]]` via rotating-role sacrificed Beaver multiplications in
//!    `Ext2(p61) x Ext2(m61)` yields `[m] = q_pub - [r_hi] - [carry] - (m_bias + 1)`.
//! 3. **`Ext2(p61) x Ext2(m61)` MAC check before every opening:** Commit-then-reveal interactive
//!    coin-flip batch checks verify all earlier openings (`U_hat`, `xhat`, `vhat`, Beaver `rho, tau,
//!    sigma, d, e`) across all custodian pairs before the next value is opened, so no opening ever
//!    depends on a share or an opened value that a custodian altered. `[m]` itself is verified
//!    before plaintexts are delivered to the client.

use crate::bonsai_ternary_pouw::{IntWeight, H5, Q5};
use crate::proof_freivalds::{signed_operand_digest, weight_digest_i8, Settled, SettledRelation};
use crate::subring_ct_pt::Q_PT6;
use crate::xof::{ds, Digest, Ts};
use dark_nonlin::field61::{fp61_add, fp61_mul, fp61_sub, P61};
use dark_nonlin::rns_trunc::{
    crt_centered, m61_add, m61_from_i128, m61_mul, m61_sub, output_public,
    p61_from_i128, p61_inv_mod_m61, pair_mask, PairMask, RnsTruncParams, M61, MASK_BITS, MODULUS,
};
use std::io::{Read, Write};
use std::net::TcpStream;
#[cfg(unix)]
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use rand_core::{OsRng, RngCore};
use std::time::{Duration, Instant};

pub use dark_3pc_core::mpc::ring::ext2::{Ext2M61, Ext2P61};

/// Authenticated 3-custodian two-plane share over `F_{p61} x F_{m61}` with
/// `Ext2(p61) x Ext2(m61)` MACs (test-only single-process reference model).
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Auth2Share {
    pub vp: [u64; 3],
    pub vq: [u64; 3],
    pub mp: [Ext2P61; 3],
    pub mq: [Ext2M61; 3],
}

#[cfg(test)]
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

/// Errors returned by the threshold decryption protocol.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ThresholdDecryptError {
    InvalidParams(&'static str),
    DimensionMismatch,
    UnreducedShare { party: usize, plane: &'static str },
    MacCheckFailed { stage: &'static str, plane: &'static str },
    SacrificeCheckFailed { stage: &'static str, plane: &'static str },
    EquivocationDetected { stage: &'static str },
    PeerAborted { stage: &'static str },
    SettledStatementMismatch,
    EntropyUnavailable,
    SessionUnavailable,
    /// The durable ledger of the local pair seeds cannot cover the requested rows.
    RowBudgetExhausted,
    Transport(String),
}

impl ThresholdDecryptError {
    const WIRE_STAGES: [&'static str; 14] = [
        "peer", "pre_open_mpc_round", "final_plaintext_open", "beaver_sacrifice",
        "pair_seed_setup", "session_entropy", "client_collect", "shared_round",
        "pre_open_mod_q_mask", "pre_open_trunc", "pre_open_beaver", "wrap_div8", "round_div8",
        "input_share",
    ];

    /// Protocol stage an error names, if it names one.
    fn stage(&self) -> Option<&'static str> {
        match self {
            Self::MacCheckFailed { stage, .. } | Self::SacrificeCheckFailed { stage, .. }
            | Self::EquivocationDetected { stage } | Self::PeerAborted { stage } => Some(stage),
            _ => None,
        }
    }

    fn wire_code(&self) -> [u8; 3] {
        use ThresholdDecryptError::*;
        let (tag, stage, plane) = match self {
            InvalidParams(_) => (1, "", ""), DimensionMismatch => (2, "", ""),
            UnreducedShare { party, plane } => return [3, *party as u8, match *plane { "p61" => 0, "m61" => 1, "Ext2(p61)" => 2, "Ext2(m61)" => 3, _ => 255 }],
            MacCheckFailed { stage, plane } => (4, *stage, *plane),
            SacrificeCheckFailed { stage, plane } => (5, *stage, *plane),
            EquivocationDetected { stage } => (6, *stage, ""),
            PeerAborted { stage } => (7, *stage, ""),
            SettledStatementMismatch => (8, "", ""), EntropyUnavailable => (9, "", ""),
            Transport(_) => (10, "", ""), SessionUnavailable => (11, "", ""), RowBudgetExhausted => (12, "", ""),
        };
        let location = Self::WIRE_STAGES.iter().position(|s| *s == stage).unwrap_or(0);
        [tag, location as u8, u8::from(plane == "Ext2(m61)")]
    }

    pub(crate) fn from_wire(bytes: &[u8]) -> Result<Self, Self> {
        let &[tag, location, limb] = bytes else { return Err(Self::Transport("invalid error frame".into())); };
        if tag == 3 && location < 3 {
            let planes = ["p61", "m61", "Ext2(p61)", "Ext2(m61)"];
            let plane = planes.get(limb as usize).ok_or_else(|| Self::Transport("invalid share plane".into()))?;
            return Ok(Self::UnreducedShare { party: location as usize, plane });
        }
        if limb > 1 { return Err(Self::Transport("invalid plane code".into())); }
        let plane = if limb == 1 { "Ext2(m61)" } else { "Ext2(p61)" };
        let stage = *Self::WIRE_STAGES.get(location as usize)
            .ok_or_else(|| Self::Transport("invalid stage code".into()))?;
        Ok(match tag {
            1 => Self::InvalidParams("peer parameters"), 2 => Self::DimensionMismatch,
            4 => Self::MacCheckFailed { stage, plane }, 5 => Self::SacrificeCheckFailed { stage, plane },
            6 => Self::EquivocationDetected { stage }, 7 => Self::PeerAborted { stage },
            8 => Self::SettledStatementMismatch, 9 => Self::EntropyUnavailable,
            10 => Self::Transport("peer transport failure".into()), 11 => Self::SessionUnavailable,
            12 => Self::RowBudgetExhausted,
            _ => return Err(Self::Transport("unknown error code".into())),
        })
    }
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
    q: u64,
    h: u64,
    delta_bits: u32,
    m_bias: u64,
    value_bits: u32,
    k_q_max: u128,
}

impl ThresholdDecryptParams {
    pub fn new(q: u64, delta_bits: u32, m_bias: u64) -> Result<Self, ThresholdDecryptError> {
        if q < 17 || q % 2 == 0 || q > (1u64 << 61) / 50 {
            return Err(ThresholdDecryptError::InvalidParams("Q must be odd and in [17, floor(2^61/50)]"));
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

    /// Construct validated networked threshold-decryption parameters from [`JointRoundParams`].
    pub fn from_joint_round(jr: &crate::subring_ct_pt::JointRoundParams) -> Result<Self, ThresholdDecryptError> {
        Self::new(jr.q, jr.delta_bits, jr.m_bias)
    }

    /// Five-plane Bonsai parameters. The networked wrap opening has log2 distance at most -67.
    pub fn q5(delta_bits: u32, m_bias: u64) -> Result<Self, ThresholdDecryptError> {
        Self::new(Q5, delta_bits, m_bias)
    }

    /// Six-plane test parameters. The networked wrap opening has log2 distance at most -60.
    pub fn pt6() -> Self {
        Self::new(Q_PT6, 20, 41_748_994).expect("Q_PT6 preset is valid")
    }

    fn wrap_shift(&self) -> u32 {
        let cap = if self.q <= (1u64 << 53) / 50 { 53 } else { 61 };
        (64 - self.q.leading_zeros() + 6).min(cap)
    }

    /// Worst per-opening log2 distance across wrap extraction and phase truncation.
    pub fn networked_trunc_privacy_log2(&self) -> i32 {
        let shift = self.wrap_shift();
        RnsTruncParams::deployed(shift + 5, shift).privacy_log2().max(self.rns_trunc_privacy_log2())
    }

    pub const fn q(&self) -> u64 {
        self.q
    }

    pub const fn h(&self) -> u64 {
        self.h
    }

    pub const fn delta_bits(&self) -> u32 {
        self.delta_bits
    }

    pub const fn m_bias(&self) -> u64 {
        self.m_bias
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

/// Output of a verified in-process MPC rounding run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThresholdDecryptResult {
    /// Exact decrypted integer plaintexts with zero LWE noise residual.
    pub plaintexts: Vec<i64>,
    /// Number of `Ext2(p61) x Ext2(m61)` MAC-verified openings executed before plaintext release.
    pub mac_checked_openings: usize,
    /// `log2` statistical-distance bound per `rns_trunc` opening.
    pub rns_trunc_privacy_log2: i32,
}

/// Deterministic `TurboSHAKE256`-keyed `AES-128-CTR` stream for pair-seeded randomness and correlated preprocessing.
struct XofStream(dark_3pc_core::net::Stream);

impl XofStream {
    fn new(seed: &[u8; 32], label: &[u8], nonce: &[u8; 32]) -> Self {
        let mut h = Ts::new(ds::NOISE);
        h.absorb(b"hfhss/threshold-decrypt-2025-1781/v1")
            .absorb(label)
            .absorb(seed)
            .absorb(nonce);
        let key = h.digest();
        Self(dark_3pc_core::net::Stream::new(&key, "thresh/xof/v1", 0))
    }

    #[inline]
    fn next_u128(&mut self) -> u128 {
        self.0.u128()
    }

    fn next_u64(&mut self) -> u64 {
        self.next_u128() as u64
    }

    fn next_fp61(&mut self) -> u64 {
        self.next_below_u64(P61)
    }

    fn next_m61(&mut self) -> u64 {
        self.next_below_u64(M61)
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
#[cfg(test)]
#[derive(Clone, Copy)]
struct OpenedCheck {
    opened_p: u64,
    opened_q: u64,
    mp: [Ext2P61; 3],
    mq: [Ext2M61; 3],
}

/// Active-malicious two-plane `Ext2(p61) x Ext2(m61)` 3PC session engine (test-only single-process reference).
#[cfg(test)]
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

#[cfg(test)]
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
    /// openings. For a fixed nonzero residual in one plane a uniform independent
    /// weight cancels it with probability at most the inverse field size. Fiat–Shamir
    /// challenge selection additionally depends on the available transcript queries.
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

/// Owner-authorized decryption context, constructed from the intended job and
/// public LWE mask before settlement. Give its digest to the settlement prover.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Q5DecryptionContext {
    job: Digest,
    digest: Digest,
}

impl Q5DecryptionContext {
    pub fn digest(&self) -> &Digest { &self.digest }
}

/// Test-only in-process model of three custodians. Each pair seed derives one additive
/// ternary share of the LWE key. Production callers use [`NetworkedExt2Custodian`].
#[cfg(test)]
pub struct SmudgingFreeCustodianCluster {
    params: ThresholdDecryptParams,
    d_lwe: usize,
    n_out: usize,
    key_id: Digest,
    /// Pair seeds: `pair_seeds[k]` is shared by the two custodians OTHER than `k`.
    pair_seeds: [[u8; 32]; 3],
    /// Pair-known ternary secret-key shares `s_pair[missing][row * n_out + col] in {-1, 0, 1}`.
    s_pair: [Vec<i8>; 3],
}

#[cfg(test)]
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
        let len = d_lwe.checked_mul(n_out)
            .filter(|&len| len <= isize::MAX as usize)
            .ok_or(ThresholdDecryptError::DimensionMismatch)?;
        let mut h = Ts::new(ds::KEYGEN);
        h.absorb(b"hfhss/threshold-decrypt/key-id/v1");
        for seed in &pair_seeds {
            h.absorb(seed);
        }
        let key_id = h.digest();
        let s_pair: [Vec<i8>; 3] = std::array::from_fn(|missing| {
            let mut rng = XofStream::new(&pair_seeds[missing], b"lwe-secret-ternary", &[missing as u8; 32]);
            (0..len)
                .map(|_| {
                    let b = rng.next_u64() % 3;
                    (b as i8) - 1
                })
                .collect()
        });
        Ok(Self { params, d_lwe, n_out, key_id, pair_seeds, s_pair })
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

    /// Context to pass to Q5 lift settlement for this job, key, rounding rule and
    /// centered public LWE mask. The settled left operand is the separate matrix B_c.
    pub fn q5_settlement_context(
        &self, job: &Digest, rows: usize, a_pub: &[i64],
    ) -> Result<Q5DecryptionContext, ThresholdDecryptError> {
        if self.params.q != Q5 || rows == 0 || rows.checked_mul(self.d_lwe) != Some(a_pub.len())
            || a_pub.iter().any(|v| v.unsigned_abs() > H5)
        {
            return Err(ThresholdDecryptError::SettledStatementMismatch);
        }
        let mut h = Ts::new(ds::KEYGEN);
        h.absorb(b"hfhss/threshold-decrypt/q5-context/v1")
            .absorb(job).absorb(&self.key_id)
            .absorb_u64(self.params.q).absorb_u32(self.params.delta_bits)
            .absorb_u64(self.params.m_bias).absorb_u64(self.n_out as u64)
            .absorb(&signed_operand_digest(a_pub, rows, self.d_lwe, H5));
        Ok(Q5DecryptionContext { job: *job, digest: h.digest() })
    }

    fn fresh_run_seed(context: &Digest, session_nonce: &Digest) -> Result<Digest, ThresholdDecryptError> {
        let mut random = [0u8; 32];
        std::fs::File::open("/dev/urandom").and_then(|mut file| file.read_exact(&mut random))
            .map_err(|_| ThresholdDecryptError::EntropyUnavailable)?;
        let mut h = Ts::new(ds::NOISE);
        h.absorb(b"hfhss/threshold-decrypt/preprocessing/v1")
            .absorb(context).absorb(session_nonce).absorb(&random);
        Ok(h.digest())
    }

    /// Decrypt the settled output using the job and operand digests authorized by
    /// the caller. Retries draw fresh preprocessing even for an identical nonce.
    pub fn threshold_decrypt_settled_q5(
        &self,
        settled: &Settled<Vec<i64>>,
        expected_a_digest: &Digest,
        expected_w_digest: &Digest,
        expected: &Q5DecryptionContext,
        a_pub: &[i64],
        session_nonce: &Digest,
    ) -> Result<ThresholdDecryptResult, ThresholdDecryptError> {
        let st = settled.statement();
        if st.relation != SettledRelation::Q5Lift || st.n != self.n_out || st.k == 0
            || st.a_abs_max != H5 || st.a_digest != *expected_a_digest
            || st.w_digest != *expected_w_digest
            || st.m.checked_mul(st.n) != Some(settled.value().len())
            || st.context != expected.digest
            || *expected != self.q5_settlement_context(&expected.job, st.m, a_pub)?
        {
            return Err(ThresholdDecryptError::SettledStatementMismatch);
        }
        let seed = Self::fresh_run_seed(&st.context, session_nonce)?;
        self.threshold_decrypt_3pc_core(settled.value(), a_pub, st.m, &seed, #[cfg(test)] None)
    }

    fn threshold_decrypt_3pc_core(
        &self,
        y_pub: &[i64],
        a_pub: &[i64],
        m_rows: usize,
        session_nonce: &Digest,
        #[cfg(test)] tamper: Option<CustodianTamper>,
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
                let h_val = eng.pair_auth(pi, pj, partials[missing][idx] as i128);
                #[cfg(test)]
                let mut h_val = h_val;
                #[cfg(test)]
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

            #[cfg(test)]
            if let Some(CustodianTamper::PlanePZeroDivisor { party, index, delta_p }) = tamper {
                if index == idx {
                    u_off.vp[party] = fp61_add(u_off.vp[party], delta_p % P61);
                }
            }
            #[cfg(test)]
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
            let xhat_sh = sh_x.add(r_trunc_sum);
            #[cfg(test)]
            let mut xhat_sh = xhat_sh;
            #[cfg(test)]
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

            #[cfg(test)]
            let beaver_tamper = match tamper {
                Some(CustodianTamper::CorruptCarryBeaverOpening { party, index, delta }) if index == idx => {
                    Some((party, delta))
                }
                _ => None,
            };
            #[cfg(not(test))]
            let beaver_tamper = None;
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
        for (_idx, sh_m) in final_m_shares.into_iter().enumerate() {
            #[cfg(test)]
            let mut sh_m = sh_m;
            #[cfg(test)]
            if let Some(CustodianTamper::CorruptFinalPlaintextShare { party, index, delta }) = tamper {
                if index == _idx {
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

// =================================================================================================
// Real 3-Process Networked Ext2(p61) x Ext2(m61) Smudging-Free MPC-Rounded Threshold Decryption
// Over Bonsai Offline Weight Hints U_p = S_p * W (Zero Centralized Dealer!)
// =================================================================================================

/// Hard cap on any single framed socket message (`64 MiB`) to prevent OOM DoS on malformed peers.
pub const MAX_THRESHOLD_FRAME_BYTES: usize = 64 * 1024 * 1024;

pub(crate) fn os_random_32() -> Result<[u8; 32], ThresholdDecryptError> {
    let mut b = [0u8; 32];
    OsRng.try_fill_bytes(&mut b)
        .map_err(|_| ThresholdDecryptError::EntropyUnavailable)?;
    Ok(b)
}

/// Cap on a frame read before the peer has authenticated (handshake messages only).
pub const MAX_HANDSHAKE_FRAME_BYTES: usize = 256;

/// Byte stream under a [`ThresholdLink`]: a Unix socket on one host or TCP between hosts.
pub enum ThresholdStream {
    #[cfg(unix)]
    Unix(UnixStream),
    Tcp(TcpStream),
}

#[cfg(unix)]
impl From<UnixStream> for ThresholdStream {
    fn from(s: UnixStream) -> Self { Self::Unix(s) }
}

impl From<TcpStream> for ThresholdStream {
    fn from(s: TcpStream) -> Self {
        // Protocol rounds are small request/response frames; never wait on Nagle.
        let _ = s.set_nodelay(true);
        Self::Tcp(s)
    }
}

impl ThresholdStream {
    fn try_clone(&self) -> std::io::Result<Self> {
        Ok(match self {
            #[cfg(unix)]
            Self::Unix(s) => Self::Unix(s.try_clone()?),
            Self::Tcp(s) => Self::Tcp(s.try_clone()?),
        })
    }

    fn shutdown(&self) -> std::io::Result<()> {
        match self {
            #[cfg(unix)]
            Self::Unix(s) => s.shutdown(std::net::Shutdown::Both),
            Self::Tcp(s) => s.shutdown(std::net::Shutdown::Both),
        }
    }

    fn set_read_timeout(&self, timeout: Option<Duration>) -> std::io::Result<()> {
        match self {
            #[cfg(unix)]
            Self::Unix(s) => s.set_read_timeout(timeout),
            Self::Tcp(s) => s.set_read_timeout(timeout),
        }
    }

    fn set_timeouts(&self, timeout: Option<Duration>) -> std::io::Result<()> {
        match self {
            #[cfg(unix)]
            Self::Unix(s) => s.set_read_timeout(timeout).and_then(|()| s.set_write_timeout(timeout)),
            Self::Tcp(s) => s.set_read_timeout(timeout).and_then(|()| s.set_write_timeout(timeout)),
        }
    }
}

impl Read for ThresholdStream {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        match self {
            #[cfg(unix)]
            Self::Unix(s) => s.read(buf),
            Self::Tcp(s) => s.read(buf),
        }
    }
}

impl Write for ThresholdStream {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        match self {
            #[cfg(unix)]
            Self::Unix(s) => s.write(buf),
            Self::Tcp(s) => s.write(buf),
        }
    }

    fn flush(&mut self) -> std::io::Result<()> {
        match self {
            #[cfg(unix)]
            Self::Unix(s) => s.flush(),
            Self::Tcp(s) => s.flush(),
        }
    }
}

fn write_framed(stream: &mut ThresholdStream, payload: &[u8]) -> Result<(), ThresholdDecryptError> {
    if payload.len() > MAX_THRESHOLD_FRAME_BYTES {
        return Err(ThresholdDecryptError::Transport(format!(
            "outbound frame {} exceeds cap {}",
            payload.len(),
            MAX_THRESHOLD_FRAME_BYTES
        )));
    }
    let hdr = (payload.len() as u64).to_le_bytes();
    let io = |e: std::io::Error| ThresholdDecryptError::Transport(format!("socket write failed: {e}"));
    // One segment for a round-sized frame; a large frame streams after its prefix.
    if payload.len() <= 1 << 16 {
        let mut frame = Vec::with_capacity(8 + payload.len());
        frame.extend_from_slice(&hdr);
        frame.extend_from_slice(payload);
        return stream.write_all(&frame).map_err(io);
    }
    stream.write_all(&hdr).and_then(|()| stream.write_all(payload)).map_err(io)
}

fn read_exact_until(
    stream: &mut ThresholdStream,
    buf: &mut [u8],
    deadline: Instant,
) -> Result<(), ThresholdDecryptError> {
    let mut done = 0;
    while done < buf.len() {
        let left = deadline.checked_duration_since(Instant::now()).filter(|d| !d.is_zero())
            .ok_or_else(|| ThresholdDecryptError::Transport("handshake read deadline expired".into()))?;
        stream.set_read_timeout(Some(left)).map_err(|e| ThresholdDecryptError::Transport(e.to_string()))?;
        match stream.read(&mut buf[done..]) {
            Ok(0) => return Err(ThresholdDecryptError::Transport("handshake socket closed".into())),
            Ok(n) => done += n,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(e) if matches!(e.kind(), std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut) => {
                return Err(ThresholdDecryptError::Transport("handshake read deadline expired".into()));
            }
            Err(e) => return Err(ThresholdDecryptError::Transport(format!("handshake socket read failed: {e}"))),
        }
    }
    Ok(())
}

/// Read one frame of at most `cap` bytes. The length prefix is checked before any allocation. When a
/// deadline is present, every partial socket read gets only the time remaining on that one absolute clock.
fn read_framed(
    stream: &mut ThresholdStream,
    cap: usize,
    deadline: Option<Instant>,
) -> Result<Vec<u8>, ThresholdDecryptError> {
    let cap = cap.min(MAX_THRESHOLD_FRAME_BYTES);
    let mut hdr = [0u8; 8];
    if let Some(deadline) = deadline {
        read_exact_until(stream, &mut hdr, deadline)?;
    } else {
        stream.read_exact(&mut hdr)
            .map_err(|e| ThresholdDecryptError::Transport(format!("socket read header failed: {e}")))?;
    }
    let len_u64 = u64::from_le_bytes(hdr);
    if len_u64 > cap as u64 {
        return Err(ThresholdDecryptError::Transport(format!("inbound frame {len_u64} exceeds cap {cap}")));
    }
    let mut buf = vec![0u8; len_u64 as usize];
    if let Some(deadline) = deadline {
        read_exact_until(stream, &mut buf, deadline)?;
    } else {
        stream.read_exact(&mut buf)
            .map_err(|e| ThresholdDecryptError::Transport(format!("socket read body failed: {e}")))?;
    }
    Ok(buf)
}

/// AES-256-GCM-SIV tag length added to every encrypted frame.
const FRAME_TAG_BYTES: usize = 16;

/// Associated data of a peer abort frame. A data frame carries none, so a frame that authenticates
/// only under this label is an abort notice from the keyed peer and nothing else.
const PEER_ABORT_AAD: &[u8] = b"hfhss/threshold/peer-abort/v1";

struct PeerCipher {
    key: Digest,
    cipher: aes_gcm_siv::Aes256GcmSiv,
    sequence: u64,
}

impl PeerCipher {
    fn from_key(key: Digest) -> Self {
        use aes_gcm_siv::KeyInit;
        Self { key, cipher: aes_gcm_siv::Aes256GcmSiv::new((&key).into()), sequence: 0 }
    }

    /// Session key for one direction of a custodian pair link. `previous` is the handshake key of an
    /// authenticated transport, so the session key keeps that channel's forward secrecy and peer
    /// authentication and adds the pair seed and the session nonce. It is zero on an in-process link.
    fn for_session(previous: Option<&PeerCipher>, secret: &Digest, nonce: &Digest, from: usize, to: usize) -> Self {
        let mut kdf = Ts::new(ds::KEYGEN);
        kdf.absorb(b"threshold/link/v2").absorb(previous.map_or(&[0u8; 32], |c| &c.key))
            .absorb(secret).absorb(nonce).absorb(&[from as u8, to as u8]);
        Self::from_key(kdf.digest())
    }

    fn nonce(&mut self) -> Result<[u8; 12], ThresholdDecryptError> {
        let mut nonce = [0; 12];
        nonce[4..].copy_from_slice(&self.sequence.to_le_bytes());
        self.sequence = self.sequence.checked_add(1).ok_or(ThresholdDecryptError::SessionUnavailable)?;
        Ok(nonce)
    }
}

/// Framed Unix or TCP socket with optional directional authenticated encryption.
pub struct ThresholdLink {
    stream: ThresholdStream,
    pub sent: u64,
    pub recv: u64,
    tx: Option<PeerCipher>,
    rx: Option<PeerCipher>,
}

impl ThresholdLink {
    pub fn new(stream: impl Into<ThresholdStream>) -> Self {
        Self { stream: stream.into(), sent: 0, recv: 0, tx: None, rx: None }
    }

    /// Install directional AES-256-GCM-SIV frame keys agreed by an authenticated handshake.
    pub(crate) fn set_keys(&mut self, tx: Digest, rx: Digest) {
        self.tx = Some(PeerCipher::from_key(tx));
        self.rx = Some(PeerCipher::from_key(rx));
    }

    pub(crate) fn is_encrypted(&self) -> bool {
        self.tx.is_some() && self.rx.is_some()
    }

    pub(crate) fn set_timeouts(&self, timeout: Duration) -> Result<(), ThresholdDecryptError> {
        self.stream.set_timeouts(Some(timeout)).map_err(|e| ThresholdDecryptError::Transport(e.to_string()))
    }

    fn rekey_for_session(&mut self, secret: &Digest, nonce: &Digest, me: usize, peer: usize) {
        self.tx = Some(PeerCipher::for_session(self.tx.as_ref(), secret, nonce, me, peer));
        self.rx = Some(PeerCipher::for_session(self.rx.as_ref(), secret, nonce, peer, me));
    }

    pub fn send(&mut self, payload: &[u8]) -> Result<(), ThresholdDecryptError> {
        let payload = self.encode(payload.to_vec())?;
        write_framed(&mut self.stream, &payload)?;
        self.sent += 8 + payload.len() as u64;
        Ok(())
    }

    pub fn recv(&mut self) -> Result<Vec<u8>, ThresholdDecryptError> {
        self.recv_bounded(MAX_THRESHOLD_FRAME_BYTES)
    }

    /// Receive a frame whose plaintext is at most `max_plain` bytes. An oversized length prefix is
    /// rejected before allocation.
    pub fn recv_bounded(&mut self, max_plain: usize) -> Result<Vec<u8>, ThresholdDecryptError> {
        self.recv_bounded_inner(max_plain, None)
    }

    pub(crate) fn recv_bounded_until(
        &mut self,
        max_plain: usize,
        deadline: Instant,
    ) -> Result<Vec<u8>, ThresholdDecryptError> {
        self.recv_bounded_inner(max_plain, Some(deadline))
    }

    fn recv_bounded_inner(
        &mut self,
        max_plain: usize,
        deadline: Option<Instant>,
    ) -> Result<Vec<u8>, ThresholdDecryptError> {
        let tag = if self.rx.is_some() { FRAME_TAG_BYTES } else { 0 };
        let buf = read_framed(&mut self.stream, max_plain.saturating_add(tag), deadline)?;
        self.recv += 8 + buf.len() as u64;
        if let Some(rx) = &mut self.rx {
            use aes_gcm_siv::aead::Aead;
            use aes_gcm_siv::aead::Payload;
            let nonce = rx.nonce()?;
            return rx.cipher.decrypt((&nonce).into(), buf.as_slice()).map_err(|_| {
                let notice = Payload { msg: buf.as_slice(), aad: PEER_ABORT_AAD };
                match rx.cipher.decrypt((&nonce).into(), notice) {
                    Ok(code) => {
                        let stage = ThresholdDecryptError::from_wire(&code).ok().and_then(|e| e.stage());
                        ThresholdDecryptError::PeerAborted { stage: stage.unwrap_or("peer") }
                    }
                    Err(_) => ThresholdDecryptError::Transport("peer frame authentication failed".into()),
                }
            });
        }
        Ok(buf)
    }

    /// Tell the keyed peer that this custodian has left the protocol, so its next read fails at once
    /// with [`ThresholdDecryptError::PeerAborted`] instead of waiting out the link timeout. A link
    /// without frame keys carries no notice; closing it is the only signal.
    fn send_peer_abort(&mut self, why: &ThresholdDecryptError) -> Result<(), ThresholdDecryptError> {
        let Some(tx) = &mut self.tx else { return Ok(()) };
        use aes_gcm_siv::aead::{Aead, Payload};
        let nonce = tx.nonce()?;
        let code = why.wire_code();
        let frame = tx.cipher.encrypt((&nonce).into(), Payload { msg: &code, aad: PEER_ABORT_AAD })
            .map_err(|_| ThresholdDecryptError::Transport("peer frame encryption failed".into()))?;
        write_framed(&mut self.stream, &frame)
    }

    pub(crate) fn send_abort(&mut self, why: &ThresholdDecryptError) -> Result<(), ThresholdDecryptError> {
        let mut msg = std::process::id().to_le_bytes().to_vec();
        msg.push(0);
        msg.extend_from_slice(&why.wire_code());
        self.send(&msg)
    }

    fn encode(&mut self, payload: Vec<u8>) -> Result<Vec<u8>, ThresholdDecryptError> {
        if let Some(tx) = &mut self.tx {
            use aes_gcm_siv::aead::Aead;
            let nonce = tx.nonce()?;
            return tx.cipher.encrypt((&nonce).into(), payload.as_slice())
                .map_err(|_| ThresholdDecryptError::Transport("peer frame encryption failed".into()));
        }
        Ok(payload)
    }

    fn try_clone_stream(&self) -> Result<ThresholdStream, ThresholdDecryptError> {
        self.stream
            .try_clone()
            .map_err(|e| ThresholdDecryptError::Transport(format!("try_clone failed: {e}")))
    }
}

#[cfg(unix)]
fn connect_unix_retry(path: &Path, timeout: Duration) -> Result<UnixStream, ThresholdDecryptError> {
    let t0 = Instant::now();
    loop {
        match UnixStream::connect(path) {
            Ok(s) => return Ok(s),
            Err(_) if t0.elapsed() < timeout => std::thread::sleep(Duration::from_millis(5)),
            Err(e) => {
                return Err(ThresholdDecryptError::Transport(format!(
                    "connect {} failed: {e}",
                    path.display()
                )));
            }
        }
    }
}

/// Full 3-custodian peer mesh + client link for one custodian OS process.
pub struct ThresholdMesh {
    pub id: usize,
    peers: [Option<ThresholdLink>; 3],
    pub client: ThresholdLink,
}

impl ThresholdMesh {
    // This transport needs socket pairs and one worker thread per custodian.
    // Fail before computing any shares on hosts without Unix sockets.
    #[cfg(not(unix))]
    pub fn local_three() -> Result<(Vec<Self>, Vec<ThresholdLink>), ThresholdDecryptError> {
        Err(ThresholdDecryptError::Transport("local custody requires Unix sockets".into()))
    }

    #[cfg(unix)]
    /// Three role-local meshes connected by `UnixStream::pair()` sockets (zero shared state between roles).
    pub fn local_three() -> Result<(Vec<Self>, Vec<ThresholdLink>), ThresholdDecryptError> {
        let io = |e: std::io::Error| ThresholdDecryptError::Transport(e.to_string());
        let mut meshes = Vec::with_capacity(3);
        let mut clients = Vec::with_capacity(3);
        for id in 0..3 {
            let (left, right) = UnixStream::pair().map_err(io)?;
            clients.push(ThresholdLink::new(left));
            meshes.push(Self { id, peers: [None, None, None], client: ThresholdLink::new(right) });
        }
        for a in 0..3 {
            for b in (a + 1)..3 {
                let (left, right) = UnixStream::pair().map_err(io)?;
                meshes[a].peers[b] = Some(ThresholdLink::new(left));
                meshes[b].peers[a] = Some(ThresholdLink::new(right));
            }
        }
        Ok((meshes, clients))
    }

    /// Assemble a mesh from links the caller already authenticated (one per peer, none for `id`).
    pub(crate) fn from_links(
        id: usize, peers: [Option<ThresholdLink>; 3], client: ThresholdLink,
    ) -> Result<Self, ThresholdDecryptError> {
        if id >= 3 || (0..3).any(|j| peers[j].is_some() == (j == id)) {
            return Err(ThresholdDecryptError::InvalidParams("peer mesh is not fully connected"));
        }
        if !client.is_encrypted() || peers.iter().flatten().any(|link| !link.is_encrypted()) {
            return Err(ThresholdDecryptError::InvalidParams("mesh links must be authenticated"));
        }
        Ok(Self { id, peers, client })
    }

    /// Bind `peer{id}.sock`, connect to peers `< id`, accept peers `> id`, and connect to `client.sock`.
    #[cfg(unix)]
    pub fn connect(id: usize, dir: &Path) -> Result<Self, ThresholdDecryptError> {
        if id >= 3 {
            return Err(ThresholdDecryptError::InvalidParams("custodian id must be in 0..3"));
        }
        let peer_sock = dir.join(format!("peer{id}.sock"));
        let listener = UnixListener::bind(&peer_sock)
            .map_err(|e| ThresholdDecryptError::Transport(format!("bind {}: {e}", peer_sock.display())))?;
        let mut peers: [Option<ThresholdLink>; 3] = [None, None, None];
        for j in 0..id {
            let s = connect_unix_retry(&dir.join(format!("peer{j}.sock")), Duration::from_secs(30))?;
            let mut lk = ThresholdLink::new(s);
            lk.send(&[id as u8])?;
            peers[j] = Some(lk);
        }
        let timeout = Duration::from_secs(30);
        listener.set_nonblocking(true).map_err(|e| ThresholdDecryptError::Transport(e.to_string()))?;
        let start = Instant::now();
        for _ in (id + 1)..3 {
            let s = loop {
                match listener.accept() {
                    Ok((stream, _)) => break stream,
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock && start.elapsed() < timeout => {
                        std::thread::sleep(Duration::from_millis(5));
                    }
                    Err(e) => return Err(ThresholdDecryptError::Transport(format!("accept peer: {e}"))),
                }
            };
            s.set_nonblocking(false).map_err(|e| ThresholdDecryptError::Transport(e.to_string()))?;
            s.set_read_timeout(Some(timeout)).map_err(|e| ThresholdDecryptError::Transport(e.to_string()))?;
            let mut lk = ThresholdLink::new(s);
            let hello = lk.recv()?;
            if hello.len() != 1
                || (hello[0] as usize) <= id
                || (hello[0] as usize) >= 3
                || peers[hello[0] as usize].is_some()
            {
                return Err(ThresholdDecryptError::Transport("invalid peer handshake".into()));
            }
            peers[hello[0] as usize] = Some(lk);
        }
        for peer in peers.iter().flatten() {
            let timeout = Some(Duration::from_secs(30));
            peer.stream.set_timeouts(timeout).map_err(|e| ThresholdDecryptError::Transport(e.to_string()))?;
        }
        let cs = connect_unix_retry(&dir.join("client.sock"), Duration::from_secs(30))?;
        cs.set_read_timeout(Some(timeout)).and_then(|_| cs.set_write_timeout(Some(timeout)))
            .map_err(|e| ThresholdDecryptError::Transport(e.to_string()))?;
        let mut client = ThresholdLink::new(cs);
        client.send(&[id as u8])?;
        Ok(Self { id, peers, client })
    }

    /// Jointly establish fresh pairwise 32-byte seeds over the peer mesh using 2-party
    /// commit-then-reveal so neither custodian can bias a shared pair seed and no third custodian
    /// sees `{i, j}`'s seed.
    pub fn establish_pair_seeds(&mut self) -> Result<[[u8; 32]; 3], ThresholdDecryptError> {
        let mut pair = [[0u8; 32]; 3];
        for j in 0..3 {
            if j == self.id {
                continue;
            }
            let mine = os_random_32()?;
            let (lo_id, hi_id) = (self.id.min(j) as u8, self.id.max(j) as u8);
            let commit_of = |sender: usize, r: &[u8; 32]| -> [u8; 32] {
                let mut h = Ts::new(ds::KEYGEN);
                h.absorb(b"hfhss/thresh3p/pair-seed-commit/v1")
                    .absorb(&[lo_id, hi_id, sender as u8])
                    .absorb(r);
                h.digest()
            };
            let my_com = commit_of(self.id, &mine);
            let peer_com = self.exchange(vec![(j, my_com.to_vec())], &[j])?.pop().unwrap();
            if peer_com.len() != 32 {
                return Err(ThresholdDecryptError::Transport("bad pair seed commitment".into()));
            }
            let peer_open = self.exchange(vec![(j, mine.to_vec())], &[j])?.pop().unwrap();
            let theirs: [u8; 32] = peer_open
                .try_into()
                .map_err(|_| ThresholdDecryptError::Transport("bad pair seed opening".into()))?;
            if commit_of(j, &theirs).as_slice() != peer_com.as_slice() {
                return Err(ThresholdDecryptError::EquivocationDetected { stage: "pair_seed_setup" });
            }
            let (r_lo, r_hi) = if self.id < j { (&mine, &theirs) } else { (&theirs, &mine) };
            let mut h = Ts::new(ds::KEYGEN);
            h.absorb(b"hfhss/thresh3p/pair-seed/v1")
                .absorb(&[lo_id, hi_id])
                .absorb(r_lo)
                .absorb(r_hi);
            pair[j] = h.digest();
        }
        Ok(pair)
    }

    /// Concurrently send frames to `sends` and receive frames from `recv_from` without deadlocking.
    pub fn exchange(
        &mut self,
        sends: Vec<(usize, Vec<u8>)>,
        recv_from: &[usize],
    ) -> Result<Vec<Vec<u8>>, ThresholdDecryptError> {
        let mut write_tasks: Vec<(ThresholdStream, Vec<u8>)> = Vec::with_capacity(sends.len());
        for (j, payload) in sends {
            let lk = self.peers[j]
                .as_mut()
                .ok_or_else(|| ThresholdDecryptError::Transport(format!("missing peer {j}")))?;
            let payload = lk.encode(payload)?;
            lk.sent += 8 + payload.len() as u64;
            write_tasks.push((lk.try_clone_stream()?, payload));
        }

        let mut received: [Option<Vec<u8>>; 3] = [None, None, None];
        let mut read_res: Result<(), ThresholdDecryptError> = Ok(());
        let mut write_res: Result<(), ThresholdDecryptError> = Ok(());

        std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(write_tasks.len());
            for (mut st, payload) in write_tasks {
                handles.push(scope.spawn(move || write_framed(&mut st, &payload)));
            }
            for &j in recv_from {
                let lk = match self.peers[j].as_mut() {
                    Some(l) => l,
                    None => {
                        read_res = Err(ThresholdDecryptError::Transport(format!("missing peer {j}")));
                        break;
                    }
                };
                match lk.recv() {
                    Ok(buf) => received[j] = Some(buf),
                    Err(e) => {
                        read_res = Err(e);
                        break;
                    }
                }
            }
            for h in handles {
                match h.join() {
                    Ok(Ok(())) => {}
                    Ok(Err(e)) => {
                        if write_res.is_ok() {
                            write_res = Err(e);
                        }
                    }
                    Err(_) => {
                        if write_res.is_ok() {
                            write_res = Err(ThresholdDecryptError::Transport("writer thread panicked".into()));
                        }
                    }
                }
            }
        });
        // A peer that left the protocol also resets the link under a concurrent write. Its notice is
        // the cause; the write failure is the symptom.
        if let Err(why @ ThresholdDecryptError::PeerAborted { .. }) = read_res {
            return Err(why);
        }
        write_res?;
        read_res?;
        let mut out = Vec::with_capacity(recv_from.len());
        for &j in recv_from {
            out.push(received[j].take().unwrap());
        }
        Ok(out)
    }

    pub(crate) fn agree_settled(&mut self, settled: &Settled<Vec<i64>>, h_bound: u64) -> Result<bool, ThresholdDecryptError> {
        let st = settled.statement();
        let mut h = Ts::new(ds::KEYGEN);
        h.absorb(b"threshold/settled-view/v1").absorb(&st.context).absorb(&st.a_digest).absorb(&st.w_digest)
            .absorb(&signed_operand_digest(settled.value(), st.m, st.n, h_bound));
        let digest = h.digest();
        let agrees = self.all_gather(&digest)?.iter().all(|v| v == &digest);
        self.broadcast_ok(agrees)
    }

    fn all_gather(&mut self, msg: &[u8]) -> Result<[Vec<u8>; 3], ThresholdDecryptError> {
        let peers = [(self.id + 1) % 3, (self.id + 2) % 3];
        let replies = self.exchange(peers.iter().map(|&id| (id, msg.to_vec())).collect(), &peers)?;
        let mut values = std::array::from_fn(|_| Vec::new());
        values[self.id] = msg.to_vec();
        for (id, value) in peers.into_iter().zip(replies) { values[id] = value; }
        Ok(values)
    }

    fn session_entropy(&mut self, nonce: &Digest) -> Result<Digest, ThresholdDecryptError> {
        let mine = os_random_32()?;
        let commitment = |id: usize, contribution: &[u8]| {
            let mut h = Ts::new(ds::KEYGEN);
            h.absorb(b"threshold/session-commit/v1").absorb(nonce).absorb_u64(id as u64).absorb(contribution);
            h.digest()
        };
        let commits = self.all_gather(&commitment(self.id, &mine))?;
        let mut transcript = Ts::new(ds::KEYGEN);
        transcript.absorb(b"threshold/commit-view/v1").absorb(nonce);
        for c in &commits { transcript.absorb_u64(c.len() as u64).absorb(c); }
        let view = transcript.digest();
        let agreed = self.all_gather(&view)?.iter().all(|v| v == &view) && commits.iter().all(|v| v.len() == 32);
        if !self.broadcast_ok(agreed)? {
            return Err(ThresholdDecryptError::EquivocationDetected { stage: "session_entropy" });
        }
        let openings = self.all_gather(&mine)?;
        let mut h = Ts::new(ds::KEYGEN);
        h.absorb(b"threshold/session/v1").absorb(nonce);
        let mut valid = true;
        for (id, coin) in openings.iter().enumerate() {
            valid &= coin.len() == 32 && commits[id] == commitment(id, coin);
            h.absorb(coin);
        }
        let seed = h.digest();
        let echoes = self.all_gather(&seed)?;
        if !self.broadcast_ok(valid && echoes.iter().all(|v| *v == seed))? {
            return Err(ThresholdDecryptError::EquivocationDetected { stage: "session_entropy" });
        }
        Ok(seed)
    }

    fn close_peers(&self) {
        for link in self.peers.iter().flatten() {
            let _ = link.stream.shutdown();
        }
    }

    /// Leave the protocol on a local failure: notify both peers, then close both links. Every
    /// protocol step is a lockstep exchange, so a custodian that stops must release the two that are
    /// about to read from it.
    fn abort_peers(&mut self, why: &ThresholdDecryptError) {
        for link in self.peers.iter_mut().flatten() {
            let _ = link.send_peer_abort(why);
            let _ = link.stream.shutdown();
        }
    }

    /// Lockstep 1-byte health barrier across all three custodians so every honest custodian aborts
    /// before releasing any plaintext share whenever any pair detects a MAC or sacrifice error.
    pub fn broadcast_ok(&mut self, local_ok: bool) -> Result<bool, ThresholdDecryptError> {
        let p1 = (self.id + 1) % 3;
        let p2 = (self.id + 2) % 3;
        let tag = [u8::from(local_ok)];
        let got = self.exchange(vec![(p1, tag.to_vec()), (p2, tag.to_vec())], &[p1, p2])?;
        Ok(local_ok && got[0].as_slice() == [1u8] && got[1].as_slice() == [1u8])
    }
}

fn enc_zm(vp: &[u64], vq: &[u64]) -> Vec<u8> {
    debug_assert_eq!(vp.len(), vq.len());
    let mut out = Vec::with_capacity(16 * vp.len());
    for (&p, &q) in vp.iter().zip(vq) {
        out.extend_from_slice(&p.to_le_bytes());
        out.extend_from_slice(&q.to_le_bytes());
    }
    out
}

fn dec_zm(bytes: &[u8], expected_len: usize, sender: usize) -> Result<(Vec<u64>, Vec<u64>), ThresholdDecryptError> {
    if bytes.len() != 16 * expected_len {
        return Err(ThresholdDecryptError::Transport(format!(
            "zm frame length {} != {}",
            bytes.len(),
            16 * expected_len
        )));
    }
    let mut vp = Vec::with_capacity(expected_len);
    let mut vq = Vec::with_capacity(expected_len);
    for c in bytes.chunks_exact(16) {
        let p = u64::from_le_bytes(c[0..8].try_into().unwrap());
        let q = u64::from_le_bytes(c[8..16].try_into().unwrap());
        if p >= P61 {
            return Err(ThresholdDecryptError::UnreducedShare { party: sender, plane: "p61" });
        }
        if q >= M61 {
            return Err(ThresholdDecryptError::UnreducedShare { party: sender, plane: "m61" });
        }
        vp.push(p);
        vq.push(q);
    }
    Ok((vp, vq))
}

fn enc_ext2(mp: &[Ext2P61], mq: &[Ext2M61]) -> Vec<u8> {
    debug_assert_eq!(mp.len(), mq.len());
    let mut out = Vec::with_capacity(32 * mp.len());
    for (&p, &q) in mp.iter().zip(mq) {
        out.extend_from_slice(&p.0.to_le_bytes());
        out.extend_from_slice(&p.1.to_le_bytes());
        out.extend_from_slice(&q.0.to_le_bytes());
        out.extend_from_slice(&q.1.to_le_bytes());
    }
    out
}

fn dec_ext2(
    bytes: &[u8],
    expected_len: usize,
    sender: usize,
) -> Result<(Vec<Ext2P61>, Vec<Ext2M61>), ThresholdDecryptError> {
    if bytes.len() != 32 * expected_len {
        return Err(ThresholdDecryptError::Transport(format!(
            "ext2 frame length {} != {}",
            bytes.len(),
            32 * expected_len
        )));
    }
    let mut mp = Vec::with_capacity(expected_len);
    let mut mq = Vec::with_capacity(expected_len);
    for c in bytes.chunks_exact(32) {
        let p0 = u64::from_le_bytes(c[0..8].try_into().unwrap());
        let p1 = u64::from_le_bytes(c[8..16].try_into().unwrap());
        let q0 = u64::from_le_bytes(c[16..24].try_into().unwrap());
        let q1 = u64::from_le_bytes(c[24..32].try_into().unwrap());
        if p0 >= P61 || p1 >= P61 {
            return Err(ThresholdDecryptError::UnreducedShare { party: sender, plane: "Ext2(p61)" });
        }
        if q0 >= M61 || q1 >= M61 {
            return Err(ThresholdDecryptError::UnreducedShare { party: sender, plane: "Ext2(m61)" });
        }
        mp.push(Ext2P61(p0, p1));
        mq.push(Ext2M61(q0, q1));
    }
    Ok((mp, mq))
}

fn call_nonce(session_nonce: &[u8; 32], call: u64, a: usize, b: usize) -> [u8; 32] {
    let mut h = Ts::new(ds::NOISE);
    h.absorb(b"hfhss/thresh3p/call-nonce/v1")
        .absorb(session_nonce)
        .absorb_u64(call)
        .absorb(&[a.min(b) as u8, a.max(b) as u8]);
    h.digest()
}

/// Derive the pair-known ternary secret-key component `S_{i,j}` (`d_lwe x k`, entries in `{-1, 0, 1}`)
/// shared exclusively by custodians `i` and `j`.
pub fn derive_bonsai_pair_secret(
    pair_seed: &[u8; 32],
    i: usize,
    j: usize,
    key_id: &Digest,
    d_lwe: usize,
    k: usize,
) -> Vec<i8> {
    assert!(i < 3 && j < 3 && i != j);
    let mut nh = Ts::new(ds::KEYGEN);
    nh.absorb(b"hfhss/thresh3p/bonsai-pair-s/v1")
        .absorb(key_id)
        .absorb(&[i.min(j) as u8, i.max(j) as u8]);
    let nonce = nh.digest();
    let mut st = XofStream::new(pair_seed, b"bonsai-pair-s", &nonce);
    (0..d_lwe * k).map(|_| (st.next_u64() % 3) as i8 - 1).collect()
}

/// Precompute the exact integer offline Bonsai weight hint `U = S * W` (`d_lwe x n_out`) from a
/// ternary key share `S` (`d_lwe x k`) and public `IntWeight` `W` (`k x n_out`).
pub fn precompute_bonsai_hint_u(s: &[i8], d_lwe: usize, w: &IntWeight) -> Vec<i32> {
    assert_eq!(s.len(), d_lwe * w.k);
    let mut u = vec![0i32; d_lwe * w.n];
    crate::par::par_chunks_mut(&mut u, w.n, |d, u_row| {
        for kk in 0..w.k {
            let sv = s[d * w.k + kk] as i32;
            if sv != 0 {
                let w_row = &w.w[kk * w.n..(kk + 1) * w.n];
                for (dst, &wv) in u_row.iter_mut().zip(w_row) {
                    *dst += sv * (wv as i32);
                }
            }
        }
    });
    u
}

/// One custodian OS process's local Bonsai key shares and offline weight hints `U_p = S_p * W`.
///
/// Custodian `id` holds ONLY its two adjacent pair components `(S_{id, next}, S_{id, prev})` and
/// offline weight hints `(U_{id, next}, U_{id, prev})` with `U_{id, c} = S_{id, c} * W`. It NEVER
/// holds the third pair's seed, secret share, or weight hint.
pub struct BonsaiHintCustodianKey {
    context_domain: &'static [u8],
    pub id: usize,
    pub d_lwe: usize,
    pub k: usize,
    pub n_out: usize,
    pub key_id: Digest,
    pub w_digest: Digest,
    /// `u_pair[peer]` stores `U_{id, peer} = S_{id, peer} * W` (`d_lwe x n_out`) for `peer != id`.
    u_pair: [Option<Vec<i32>>; 3],
}

impl BonsaiHintCustodianKey {
    /// Setup custodian `id`'s local Bonsai weight hints `U_{id, peer} = S_{id, peer} * W` directly
    /// from its two pairwise seeds and public weight `w`.
    pub fn setup_from_weight(
        id: usize,
        key_id: Digest,
        d_lwe: usize,
        w: &IntWeight,
        pair_seeds: [[u8; 32]; 3],
    ) -> Result<Self, ThresholdDecryptError> {
        Self::setup_pairs(id, key_id, d_lwe, w, pair_seeds, b"hfhss/threshold-decrypt/q5-hint-context/v1",
            |seed, peer| derive_bonsai_pair_secret(seed, id, peer, &key_id, d_lwe, w.k))
    }

    /// Derive hints for ciphertexts produced by the co-held Q5 encryptor. Each unordered
    /// pair contributes both owner-specific components, counted exactly once during rounding.
    pub fn from_coheld_weight(
        id: usize, key_id: Digest, w: &IntWeight, pair_seeds: [Digest; 3],
    ) -> Result<Self, ThresholdDecryptError> {
        use crate::coheld5::fp::{key_component, key_share};
        Self::setup_pairs(id, key_id, crate::bonsai_ternary_pouw::D_LWE5, w, pair_seeds,
            b"hfhss/threshold-decrypt/coheld-context/v1", |seed, peer| {
                key_share(&key_component(seed, id, &key_id, w.k), &key_component(seed, peer, &key_id, w.k))
            })
    }

    fn setup_pairs(
        id: usize, key_id: Digest, d_lwe: usize, w: &IntWeight, mut pair_seeds: [Digest; 3],
        context_domain: &'static [u8], component: impl Fn(&Digest, usize) -> Vec<i8>,
    ) -> Result<Self, ThresholdDecryptError> {
        if id >= 3 || d_lwe == 0 || w.k == 0 || w.n == 0 || w.k.checked_mul(w.n) != Some(w.w.len())
            || d_lwe.checked_mul(w.k).is_none() || d_lwe.checked_mul(w.n).is_none()
            || w.k > i32::MAX as usize / 256 {
            return Err(ThresholdDecryptError::DimensionMismatch);
        }
        // Defensively clear the unused self-slot so this process never holds a 3rd seed.
        pair_seeds[id] = [0u8; 32];
        let w_digest = weight_digest_i8(&w.w, w.k, w.n);
        let mut u_pair: [Option<Vec<i32>>; 3] = [None, None, None];
        for peer in 0..3 {
            if peer == id {
                continue;
            }
            let s_ij = component(&pair_seeds[peer], peer);
            u_pair[peer] = Some(precompute_bonsai_hint_u(&s_ij, d_lwe, w));
        }
        Ok(Self { id, d_lwe, k: w.k, n_out: w.n, key_id, w_digest, u_pair, context_domain })
    }

    /// Combined offline hint `U_p = U_{p, next} + U_{p, prev} = S_p * W` (`d_lwe x n_out`).
    pub fn custodian_hint_u(&self) -> Vec<i32> {
        let p1 = (self.id + 1) % 3;
        let p2 = (self.id + 2) % 3;
        let u1 = self.u_pair[p1].as_ref().unwrap();
        let u2 = self.u_pair[p2].as_ref().unwrap();
        u1.iter().zip(u2).map(|(&a, &b)| a + b).collect()
    }

    /// Online `O(m_rows * d_lwe * n_out)` partial decryption `H_{id, peer} = center_Q(A * U_{id, peer})`
    /// computed directly from the precomputed Bonsai weight hint `U_{id, peer} = S_{id, peer} * W`.
    pub fn hint_partial_pair(
        &self,
        peer: usize,
        a_pub: &[i64],
        m_rows: usize,
        params: &ThresholdDecryptParams,
    ) -> Result<Vec<i64>, ThresholdDecryptError> {
        if peer >= 3 || peer == self.id || m_rows.checked_mul(self.d_lwe) != Some(a_pub.len())
            || m_rows.checked_mul(self.n_out).is_none() || a_pub.iter().any(|v| v.unsigned_abs() > params.h) {
            return Err(ThresholdDecryptError::DimensionMismatch);
        }
        let u = self.u_pair[peer].as_ref().ok_or(ThresholdDecryptError::DimensionMismatch)?;
        let q = params.q as i128;
        let h = params.h as i128;
        // Row-major accumulation walks each hint row once; rows run in parallel.
        let rows = crate::par::par_map(m_rows, |row| {
            let mut acc = vec![0i128; self.n_out];
            for (kk, &a) in a_pub[row * self.d_lwe..(row + 1) * self.d_lwe].iter().enumerate() {
                for (dst, &uv) in acc.iter_mut().zip(&u[kk * self.n_out..(kk + 1) * self.n_out]) {
                    *dst += (a as i128) * (uv as i128);
                }
            }
            acc.into_iter().map(|dot| {
                let r = dot.rem_euclid(q);
                (if r > h { r - q } else { r }) as i64
            }).collect::<Vec<i64>>()
        });
        Ok(rows.concat())
    }

    /// Context binding `(job, key_id, params, w_digest, a_pub)` for `settle_q5_lift`.
    pub fn q5_settlement_context(
        &self,
        params: &ThresholdDecryptParams,
        job: &Digest,
        rows: usize,
        a_pub: &[i64],
    ) -> Result<Q5DecryptionContext, ThresholdDecryptError> {
        if params.q != Q5
            || rows == 0
            || rows.checked_mul(self.d_lwe) != Some(a_pub.len())
            || a_pub.iter().any(|v| v.unsigned_abs() > H5)
        {
            return Err(ThresholdDecryptError::SettledStatementMismatch);
        }
        let mut h = Ts::new(ds::KEYGEN);
        h.absorb(self.context_domain)
            .absorb(job)
            .absorb(&self.key_id)
            .absorb(&self.w_digest)
            .absorb_u64(params.q)
            .absorb_u32(params.delta_bits)
            .absorb_u64(params.m_bias)
            .absorb_u64(self.n_out as u64)
            .absorb(&signed_operand_digest(a_pub, rows, self.d_lwe, H5));
        Ok(Q5DecryptionContext { job: *job, digest: h.digest() })
    }
}

/// One custodian's local two-plane `Ext2(p61) x Ext2(m61)` authenticated wire vector.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LocalExt2Wire {
    pub vp: Vec<u64>,
    pub vq: Vec<u64>,
    pub mp: Vec<Ext2P61>,
    pub mq: Vec<Ext2M61>,
}

impl LocalExt2Wire {
    pub fn zeros(n: usize) -> Self {
        Self {
            vp: vec![0; n],
            vq: vec![0; n],
            mp: vec![Ext2P61::ZERO; n],
            mq: vec![Ext2M61::ZERO; n],
        }
    }

    pub fn len(&self) -> usize {
        self.vp.len()
    }

    pub fn is_empty(&self) -> bool {
        self.vp.is_empty()
    }

    pub fn add(&self, o: &Self) -> Self {
        assert_eq!(self.len(), o.len());
        Self {
            vp: self.vp.iter().zip(&o.vp).map(|(&a, &b)| fp61_add(a, b)).collect(),
            vq: self.vq.iter().zip(&o.vq).map(|(&a, &b)| m61_add(a, b)).collect(),
            mp: self.mp.iter().zip(&o.mp).map(|(&a, &b)| a.add(b)).collect(),
            mq: self.mq.iter().zip(&o.mq).map(|(&a, &b)| a.add(b)).collect(),
        }
    }

    pub fn sub(&self, o: &Self) -> Self {
        assert_eq!(self.len(), o.len());
        Self {
            vp: self.vp.iter().zip(&o.vp).map(|(&a, &b)| fp61_sub(a, b)).collect(),
            vq: self.vq.iter().zip(&o.vq).map(|(&a, &b)| m61_sub(a, b)).collect(),
            mp: self.mp.iter().zip(&o.mp).map(|(&a, &b)| a.sub(b)).collect(),
            mq: self.mq.iter().zip(&o.mq).map(|(&a, &b)| a.sub(b)).collect(),
        }
    }

    pub fn scale_int(&self, s: i128) -> Self {
        let (sp, sq) = (p61_from_i128(s), m61_from_i128(s));
        Self {
            vp: self.vp.iter().map(|&v| fp61_mul(v, sp)).collect(),
            vq: self.vq.iter().map(|&v| m61_mul(v, sq)).collect(),
            mp: self.mp.iter().map(|&m| m.scale(sp)).collect(),
            mq: self.mq.iter().map(|&m| m.scale(sq)).collect(),
        }
    }

    pub fn scale_vec(&self, sp: &[u64], sq: &[u64]) -> Self {
        assert_eq!(self.len(), sp.len());
        assert_eq!(self.len(), sq.len());
        Self {
            vp: self.vp.iter().zip(sp).map(|(&v, &s)| fp61_mul(v, s)).collect(),
            vq: self.vq.iter().zip(sq).map(|(&v, &s)| m61_mul(v, s)).collect(),
            mp: self.mp.iter().zip(sp).map(|(&m, &s)| m.scale(s)).collect(),
            mq: self.mq.iter().zip(sq).map(|(&m, &s)| m.scale(s)).collect(),
        }
    }

    pub fn concat(&self, o: &Self) -> Self {
        let mut out = self.clone();
        out.vp.extend_from_slice(&o.vp);
        out.vq.extend_from_slice(&o.vq);
        out.mp.extend_from_slice(&o.mp);
        out.mq.extend_from_slice(&o.mq);
        out
    }

    pub fn slice(&self, range: std::ops::Range<usize>) -> Self {
        Self {
            vp: self.vp[range.clone()].to_vec(),
            vq: self.vq[range.clone()].to_vec(),
            mp: self.mp[range.clone()].to_vec(),
            mq: self.mq[range].to_vec(),
        }
    }
}

/// Adversarial fault-injection hooks for 3-process socket negative tests.
#[cfg(any(test, feature = "fault-injection"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NetworkedTamper {
    /// Corrupt custodian shifts its Bonsai hint partial `H_{id, peer}` by `delta_q`.
    CorruptHintShare { index: usize, delta_q: i64 },
    /// Corrupt custodian injects single-plane zero-divisor `(delta_p, 0)` on `p61` only.
    PlanePZeroDivisor { index: usize, delta_p: u64 },
    /// Corrupt custodian injects single-plane zero-divisor `(0, delta_m)` on `m61` only.
    PlaneQZeroDivisor { index: usize, delta_m: u64 },
    /// Corrupt Beaver role `d` deals `C = A*B + delta` with consistent MACs (caught by 2-probe sacrifice).
    CorruptBeaverTriple { index: usize, delta: u64 },
    /// Corrupt custodian alters its value share in `rns_trunc` masked opening `xhat`.
    CorruptRnsTruncOpening { index: usize, delta: u64 },
    /// Corrupt custodian alters its final plaintext share `[m]_p` during the final open.
    CorruptFinalPlaintextShare { index: usize, delta: u64 },
    /// Corrupt custodian shifts its value shares of pair bit vector `pair` (`0 = {0,1}`, `1 = {1,2}`,
    /// `2 = {0,2}`) in `exact_div8` so every bit of that vector reads `inv2 = (p + 1) / 2`, the
    /// absorbing element of `a + b - 2ab`. `round_stage` selects the carry extraction on the noisy
    /// phase instead of the wrap extraction.
    Inv2MaskBits { pair: usize, round_stage: bool },
    /// Corrupt Beaver dealer shifts the MAC of `B` at `index` by `delta` and the MACs of `C`, `C1`,
    /// `C2` by `A * delta`, `A1 * delta`, `A2 * delta`. Values and the `sigma` relation stay intact;
    /// the product then carries the MAC error `x * delta`, which vanishes exactly when `x = 0`.
    ShiftBeaverMacB { index: usize, delta: u64 },
    /// Corrupt Beaver evaluator shifts its share of `rho_1` at `index` by `delta`, reads the honest
    /// evaluator's `sigma` share first and answers with its negation, so the honest evaluator sees
    /// `sigma = 0` while the corrupt one learns `sigma = -delta * B`.
    ForgeSacrificeZero { index: usize, delta: u64 },
}

/// Parse a `class:index:delta` deviation for a diagnostic custodian (`hint`, `p61`, `m61`, `beaver`,
/// `trunc`, `final`, `inv2` as `inv2:pair:stage`, `bmac` or `sigma`).
#[cfg(any(test, feature = "fault-injection"))]
pub fn parse_networked_tamper(spec: &str) -> Option<NetworkedTamper> {
    let parts: Vec<&str> = spec.split(':').collect();
    match parts.as_slice() {
        ["hint", idx, dq] => Some(NetworkedTamper::CorruptHintShare {
            index: idx.parse().ok()?,
            delta_q: dq.parse().ok()?,
        }),
        ["p61", idx, dp] => Some(NetworkedTamper::PlanePZeroDivisor {
            index: idx.parse().ok()?,
            delta_p: dp.parse().ok()?,
        }),
        ["m61", idx, dm] => Some(NetworkedTamper::PlaneQZeroDivisor {
            index: idx.parse().ok()?,
            delta_m: dm.parse().ok()?,
        }),
        ["beaver", idx, d] => Some(NetworkedTamper::CorruptBeaverTriple {
            index: idx.parse().ok()?,
            delta: d.parse().ok()?,
        }),
        ["trunc", idx, d] => Some(NetworkedTamper::CorruptRnsTruncOpening {
            index: idx.parse().ok()?,
            delta: d.parse().ok()?,
        }),
        ["final", idx, d] => Some(NetworkedTamper::CorruptFinalPlaintextShare {
            index: idx.parse().ok()?,
            delta: d.parse().ok()?,
        }),
        ["inv2", pair, stage] => Some(NetworkedTamper::Inv2MaskBits {
            pair: pair.parse().ok().filter(|&p: &usize| p < 3)?,
            round_stage: stage.parse::<u8>().ok().filter(|&s| s < 2)? == 1,
        }),
        ["bmac", idx, d] => Some(NetworkedTamper::ShiftBeaverMacB {
            index: idx.parse().ok()?,
            delta: d.parse().ok()?,
        }),
        ["sigma", idx, d] => Some(NetworkedTamper::ForgeSacrificeZero {
            index: idx.parse().ok()?,
            delta: d.parse().ok()?,
        }),
        _ => None,
    }
}


#[derive(Clone)]
struct PeerCheckEntry {
    zp: u64,
    zq: u64,
    mp: Ext2P61,
    mq: Ext2M61,
}

/// Real single-custodian OS-process state for zero-dealer 3-process networked `Ext2(p61) x Ext2(m61)`
/// smudging-free MPC-rounded threshold decryption over Bonsai `U_p = S_p * W` hints.
pub struct NetworkedExt2Custodian {
    pub id: usize,
    pub mesh: ThresholdMesh,
    /// `pair_seeds[peer]` for `peer != id`; `pair_seeds[id]` is always `[0; 32]`.
    pair_seeds: [[u8; 32]; 3],
    /// `delta_p[missing]` known iff `id != missing`; `delta_p[id]` is always `ZERO`.
    delta_p: [Ext2P61; 3],
    /// `delta_q[missing]` known iff `id != missing`; `delta_q[id]` is always `ZERO`.
    delta_q: [Ext2M61; 3],
    session_nonce: [u8; 32],
    call_ctr: u64,
    lease: Option<SessionLease>,
    /// Pending openings audited by pair `{(d+1)%3, (d+2)%3}`, indexed by excluded role `d`.
    pending_checks: [Vec<PeerCheckEntry>; 3],
    /// Entries opened since the last batch MAC check, counted alike by all three roles.
    unverified: usize,
    /// Batch MAC checks run so far; separates their coin tosses.
    mac_round: u64,
    pub mac_checked_openings: usize,
    /// Diagnostic deviation of this custodian; `None` in an honest run.
    #[cfg(any(test, feature = "fault-injection"))]
    pub tamper: Option<NetworkedTamper>,
    /// Whether the one-shot deviation has been applied.
    #[cfg(any(test, feature = "fault-injection"))]
    pub tamper_fired: bool,
    /// Every opening this custodian received, as `(stage, entries)` in protocol order, with a
    /// `("tamper_fired", 0)` marker where its deviation was applied.
    #[cfg(any(test, feature = "fault-injection"))]
    pub opened_log: Vec<(&'static str, usize)>,
}

// Reservation and irreversible key use are distinct durable states. A clean pre-hint failure releases
// `in-flight`; `key-used` is synced before the first secret-dependent partial can leave the custodian.
struct SessionLease {
    dir: PathBuf,
    marker: PathBuf,
    used: PathBuf,
    committed: bool,
    used_created: bool,
    released: bool,
}

impl SessionLease {
    /// Journal directory of the local pair seeds: burned nonces, lease markers and the row ledger.
    fn key_dir(state: &Path, id: usize, pair: &[[u8; 32]; 3]) -> PathBuf {
        let mut h = Ts::new(ds::KEYGEN);
        h.absorb(b"threshold/local-key-id/v1").absorb_u64(id as u64);
        for seed in pair { h.absorb(seed); }
        state.join(h.digest().iter().map(|b| format!("{b:02x}")).collect::<String>())
    }

    fn create_marker(path: &Path) -> Result<std::fs::File, ThresholdDecryptError> {
        std::fs::OpenOptions::new().write(true).create_new(true).open(path).map_err(|e| match e.kind() {
            std::io::ErrorKind::AlreadyExists => ThresholdDecryptError::SessionUnavailable,
            _ => ThresholdDecryptError::Transport(e.to_string()),
        })
    }

    fn remove_if_present(path: &Path) -> std::io::Result<()> {
        match std::fs::remove_file(path) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
            out => out,
        }
    }

    fn reserve(state: &Path, id: usize, pair: &[[u8; 32]; 3], nonce: &Digest) -> Result<Self, ThresholdDecryptError> {
        use std::fs::File;
        let io = |e: std::io::Error| ThresholdDecryptError::Transport(e.to_string());
        let hex = |d: &Digest| d.iter().map(|b| format!("{b:02x}")).collect::<String>();
        let dir = Self::key_dir(state, id, pair);
        let mut missing = Vec::new();
        let absolute = std::path::absolute(&dir).map_err(io)?;
        for ancestor in absolute.ancestors().take_while(|p| !p.is_dir()) {
            if let Some(parent) = ancestor.parent() { missing.push(parent); }
        }
        std::fs::create_dir_all(&dir).map_err(io)?;
        for parent in missing.into_iter().rev() {
            File::open(parent).and_then(|f| f.sync_all()).map_err(io)?;
        }
        File::open(state).and_then(|f| f.sync_all()).map_err(io)?;
        let marker = dir.join("in-flight");
        let used = dir.join("key-used");
        for path in [&marker, &used] {
            match std::fs::symlink_metadata(path) {
                Ok(_) => return Err(ThresholdDecryptError::SessionUnavailable),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) => return Err(io(e)),
            }
        }
        Self::create_marker(&dir.join(hex(nonce)))?;
        Self::create_marker(&marker)?;
        let lease = Self { dir, marker, used, committed: false, used_created: false, released: false };
        File::open(&lease.dir).and_then(|f| f.sync_all()).map_err(io)?;
        Ok(lease)
    }

    /// Durably commit before the first hint-dependent MPC exchange. No such output occurs if this fails.
    fn commit(&mut self) -> Result<(), ThresholdDecryptError> {
        if self.committed {
            return Ok(());
        }
        let io = |e: std::io::Error| ThresholdDecryptError::Transport(e.to_string());
        let file = Self::create_marker(&self.used)?;
        self.used_created = true;
        file.sync_all().map_err(io)?;
        std::fs::File::open(&self.dir).and_then(|f| f.sync_all()).map_err(io)?;
        self.committed = true;
        Ok(())
    }

    fn release(&mut self) -> Result<(), ThresholdDecryptError> {
        if self.released {
            return Ok(());
        }
        let io = |e: std::io::Error| ThresholdDecryptError::Transport(e.to_string());
        Self::remove_if_present(&self.marker).map_err(io)?;
        if self.used_created {
            Self::remove_if_present(&self.used).map_err(io)?;
        }
        std::fs::File::open(&self.dir).and_then(|f| f.sync_all()).map_err(io)?;
        self.released = true;
        Ok(())
    }

    fn finish(mut self) -> Result<(), ThresholdDecryptError> {
        self.release()
    }

    /// At daemon startup no session can still be live. Without `key-used`, a marker left by process
    /// death names only a burned nonce, not a retired committee key.
    fn recover_pre_hint(state: &Path, id: usize, pair: &[[u8; 32]; 3]) -> Result<(), ThresholdDecryptError> {
        let dir = Self::key_dir(state, id, pair);
        let used = dir.join("key-used");
        match std::fs::symlink_metadata(&used) {
            Ok(_) => return Ok(()),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(ThresholdDecryptError::Transport(e.to_string())),
        }
        match std::fs::remove_file(dir.join("in-flight")) {
            Ok(()) => std::fs::File::open(&dir).and_then(|f| f.sync_all()),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
            Err(e) => Err(e),
        }
        .map_err(|e| ThresholdDecryptError::Transport(e.to_string()))
    }
}

impl Drop for SessionLease {
    fn drop(&mut self) {
        if !self.committed && !self.released {
            let _ = self.release();
        }
    }
}

pub(crate) fn recover_q5_pre_hint_lease(state: &Path, id: usize, pair: &[[u8; 32]; 3]) -> Result<(), ThresholdDecryptError> {
    SessionLease::recover_pre_hint(state, id, pair)
}

/// Rows custodian `id` may still decrypt under its local pair seeds, read from its durable ledger
/// without reserving a session or charging anything.
pub fn q5_rows_remaining(state_dir: &Path, id: usize, mut pair_seeds: [Digest; 3]) -> u64 {
    if id < 3 { pair_seeds[id] = [0; 32]; }
    let dir = SessionLease::key_dir(state_dir, id, &pair_seeds);
    let used = crate::xof::RowLedger::at(&dir, "q5-rows", &[0; 32]).used();
    crate::bonsai_ternary_pouw::SAMPLE_CAP5.saturating_sub(used)
}

/// Entries one MPC rounding call carries; a larger decryption runs as consecutive batches on the same
/// session. The largest frame of a call, the Beaver deal for the three mask bits of the carry
/// extraction, takes 1008 bytes per entry, so a batch stays under half of
/// [`MAX_THRESHOLD_FRAME_BYTES`] at any output width.
const ROUND_BATCH_ENTRIES: usize = 1 << 15;

impl NetworkedExt2Custodian {
    /// Initialize custodian `id` using ONLY its two pairwise seeds (`pair_seeds[id]` is zeroed).
    pub fn new(
        id: usize,
        mut mesh: ThresholdMesh,
        mut pair_seeds: [[u8; 32]; 3],
        requested_nonce: &[u8; 32],
        state_dir: &Path,
    ) -> Result<Self, ThresholdDecryptError> {
        if id >= 3 || mesh.id != id {
            return Err(ThresholdDecryptError::InvalidParams("custodian id mismatch"));
        }
        pair_seeds[id] = [0u8; 32];
        let lease = SessionLease::reserve(state_dir, id, &pair_seeds, requested_nonce);
        // Finish mesh setup on every role before a replaying role closes its sockets.
        // This public status exchange precedes any use of nonce-derived frame keys.
        if !mesh.broadcast_ok(lease.is_ok())? {
            let why = match lease {
                Ok(unstarted) => {
                    unstarted.finish()?;
                    ThresholdDecryptError::SessionUnavailable
                }
                Err(why) => why,
            };
            mesh.client.send_abort(&why)?;
            return Err(why);
        }
        Self::keyed(id, mesh, pair_seeds, requested_nonce, Some(lease?))
    }

    /// Initialize custodian `id` on an ephemeral in-process socket mesh (`ThresholdMesh::local_three()`)
    /// with full AEAD peer channel encryption, 3-way committed session entropy, and zero-dealer `Ext2`
    /// MAC key derivation (`pair_seeds[id]` is zeroed; custodian `id` never holds `delta[id]`).
    pub fn new_ephemeral_mesh(
        id: usize,
        mesh: ThresholdMesh,
        mut pair_seeds: [[u8; 32]; 3],
        requested_nonce: &[u8; 32],
    ) -> Result<Self, ThresholdDecryptError> {
        if id >= 3 || mesh.id != id {
            return Err(ThresholdDecryptError::InvalidParams("custodian id mismatch"));
        }
        pair_seeds[id] = [0u8; 32];
        Self::keyed(id, mesh, pair_seeds, requested_nonce, None)
    }

    /// Key the peer links to the session, agree on the session entropy and derive the MAC key shares.
    fn keyed(
        id: usize,
        mut mesh: ThresholdMesh,
        pair_seeds: [[u8; 32]; 3],
        requested_nonce: &[u8; 32],
        lease: Option<SessionLease>,
    ) -> Result<Self, ThresholdDecryptError> {
        for (peer, link) in mesh.peers.iter_mut().enumerate() {
            if let Some(link) = link {
                link.rekey_for_session(&pair_seeds[peer], requested_nonce, id, peer);
            }
        }
        let session_nonce = match mesh.session_entropy(requested_nonce) {
            Ok(nonce) => nonce,
            Err(why) => {
                mesh.abort_peers(&why);
                let _ = mesh.client.send_abort(&why);
                return Err(why);
            }
        };
        let mut delta_p = [Ext2P61::ZERO; 3];
        let mut delta_q = [Ext2M61::ZERO; 3];
        for missing in 0..3 {
            if missing == id {
                continue;
            }
            let peer = 3 - id - missing;
            let mut sp = XofStream::new(&pair_seeds[peer], b"thresh3p/mac-key-p61-ext2", &session_nonce);
            delta_p[missing] = sp.next_ext2_p61();
            let mut sq = XofStream::new(&pair_seeds[peer], b"thresh3p/mac-key-m61-ext2", &session_nonce);
            delta_q[missing] = sq.next_ext2_m61();
        }
        Ok(Self {
            id,
            mesh,
            pair_seeds,
            delta_p,
            delta_q,
            session_nonce,
            call_ctr: 0,
            lease,
            pending_checks: [Vec::new(), Vec::new(), Vec::new()],
            unverified: 0,
            mac_round: 0,
            mac_checked_openings: 0,
            #[cfg(any(test, feature = "fault-injection"))]
            tamper: None,
            #[cfg(any(test, feature = "fault-injection"))]
            tamper_fired: false,
            #[cfg(any(test, feature = "fault-injection"))]
            opened_log: Vec::new(),
        })
    }

    fn next_call(&mut self) -> u64 {
        let c = self.call_ctr;
        self.call_ctr += 1;
        c
    }

    /// This custodian's additive half of the pair key `Delta = K_a + K_b` for role `d`'s evaluators.
    fn pair_key_p(&self, d: usize) -> Ext2P61 {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        if self.id == a {
            self.delta_p[d].add(self.delta_p[b])
        } else {
            assert_eq!(self.id, b);
            self.delta_p[a]
        }
    }

    fn pair_key_q(&self, d: usize) -> Ext2M61 {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        if self.id == a {
            self.delta_q[d].add(self.delta_q[b])
        } else {
            assert_eq!(self.id, b);
            self.delta_q[a]
        }
    }

    /// Authenticate integer vector `vals` known to pair `{i, j}` locally (0 rounds, 0 bytes).
    pub fn pair_value(&self, i: usize, j: usize, vals: &[i128]) -> LocalExt2Wire {
        let (i, j) = (i.min(j), i.max(j));
        let k = 3 - i - j;
        let n = vals.len();
        if self.id == k {
            return LocalExt2Wire::zeros(n);
        }
        let vp: Vec<u64> = vals.iter().map(|&v| p61_from_i128(v)).collect();
        let vq: Vec<u64> = vals.iter().map(|&v| m61_from_i128(v)).collect();
        if self.id == i {
            let dp = self.delta_p[j].add(self.delta_p[k]);
            let dq = self.delta_q[j].add(self.delta_q[k]);
            let mp = vp.iter().map(|&v| dp.scale(v)).collect();
            let mq = vq.iter().map(|&v| dq.scale(v)).collect();
            LocalExt2Wire { vp, vq, mp, mq }
        } else {
            let dp = self.delta_p[i];
            let dq = self.delta_q[i];
            let mp = vp.iter().map(|&v| dp.scale(v)).collect();
            let mq = vq.iter().map(|&v| dq.scale(v)).collect();
            LocalExt2Wire { vp: vec![0; n], vq: vec![0; n], mp, mq }
        }
    }

    /// Add public vector `c` known to `d`'s evaluators `(a, b)` into `[x]` (0 rounds, 0 bytes).
    fn add_pair_public(&self, d: usize, x: &LocalExt2Wire, cp: &[u64], cq: &[u64]) -> LocalExt2Wire {
        if self.id == d {
            return x.clone();
        }
        let a = (d + 1) % 3;
        let kp = self.pair_key_p(d);
        let kq = self.pair_key_q(d);
        let mut out = x.clone();
        for idx in 0..x.len() {
            if self.id == a {
                out.vp[idx] = fp61_add(out.vp[idx], cp[idx]);
                out.vq[idx] = m61_add(out.vq[idx], cq[idx]);
            }
            out.mp[idx] = out.mp[idx].add(kp.scale(cp[idx]));
            out.mq[idx] = out.mq[idx].add(kq.scale(cq[idx]));
        }
        out
    }

    fn add_public_int(&self, x: &LocalExt2Wire, c: &[i128]) -> LocalExt2Wire {
        x.add(&self.pair_value(0, 1, c))
    }

    fn add_public_const(&self, x: &LocalExt2Wire, c: i128) -> LocalExt2Wire {
        self.add_public_int(x, &vec![c; x.len()])
    }

    /// Open 3-way wire `x` to role `d`'s evaluator pair `(a, b)` in 1 round via padded hand-over.
    ///
    /// Every value opened earlier is MAC-checked first (`stage` names that check), so `x` is a
    /// function of authenticated values only: a share or an opened value a custodian altered has
    /// already aborted the session, and what this opening reveals is what the honest protocol
    /// reveals. The evaluators record `(zp, zq, mp_comb, mq_comb)` for the next check.
    fn open_to_pair(
        &mut self,
        d: usize,
        x: &LocalExt2Wire,
        stage: &'static str,
    ) -> Result<(Vec<u64>, Vec<u64>), ThresholdDecryptError> {
        self.verify_all_pending_macs(stage)?;
        let n = x.len();
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let call = self.next_call();
        self.unverified += n;

        if self.id == d {
            let mut sta = XofStream::new(&self.pair_seeds[a], b"open-val", &call_nonce(&self.session_nonce, call, d, a));
            let (kap, kaq): (Vec<u64>, Vec<u64>) = (0..n).map(|_| (sta.next_fp61(), sta.next_m61())).unzip();
            let mut stb = XofStream::new(&self.pair_seeds[b], b"open-val", &call_nonce(&self.session_nonce, call, d, b));
            let (kbp, kbq): (Vec<u64>, Vec<u64>) = (0..n).map(|_| (stb.next_fp61(), stb.next_m61())).unzip();
            let mut stm = XofStream::new(&self.pair_seeds[b], b"open-mac", &call_nonce(&self.session_nonce, call, d, b));
            let (kmp, kmq): (Vec<Ext2P61>, Vec<Ext2M61>) = (0..n).map(|_| (stm.next_ext2_p61(), stm.next_ext2_m61())).unzip();

            let va_p: Vec<u64> = x.vp.iter().zip(&kbp).map(|(&v, &k)| fp61_sub(v, k)).collect();
            let va_q: Vec<u64> = x.vq.iter().zip(&kbq).map(|(&v, &k)| m61_sub(v, k)).collect();
            let ma_p: Vec<Ext2P61> = x.mp.iter().zip(&kmp).map(|(&m, &k)| m.sub(k)).collect();
            let ma_q: Vec<Ext2M61> = x.mq.iter().zip(&kmq).map(|(&m, &k)| m.sub(k)).collect();
            let mut to_a = enc_zm(&va_p, &va_q);
            to_a.extend_from_slice(&enc_ext2(&ma_p, &ma_q));

            let vb_p: Vec<u64> = x.vp.iter().zip(&kap).map(|(&v, &k)| fp61_sub(v, k)).collect();
            let vb_q: Vec<u64> = x.vq.iter().zip(&kaq).map(|(&v, &k)| m61_sub(v, k)).collect();
            let to_b = enc_zm(&vb_p, &vb_q);

            self.mesh.exchange(vec![(a, to_a), (b, to_b)], &[])?;
            return Ok((Vec::new(), Vec::new()));
        }

        let is_a = self.id == a;
        let other = if is_a { b } else { a };
        let mut st = XofStream::new(&self.pair_seeds[d], b"open-val", &call_nonce(&self.session_nonce, call, d, self.id));
        let (kp, kq): (Vec<u64>, Vec<u64>) = (0..n).map(|_| (st.next_fp61(), st.next_m61())).unzip();

        let send_p: Vec<u64> = x.vp.iter().zip(&kp).map(|(&v, &k)| fp61_add(v, k)).collect();
        let send_q: Vec<u64> = x.vq.iter().zip(&kq).map(|(&v, &k)| m61_add(v, k)).collect();
        let msgs = self.mesh.exchange(vec![(other, enc_zm(&send_p, &send_q))], &[d, other])?;

        let (fd_p, fd_q, mp_comb, mq_comb) = if is_a {
            if msgs[0].len() != 48 * n {
                return Err(ThresholdDecryptError::Transport("bad open hand-over to a".into()));
            }
            let (vp_d, vq_d) = dec_zm(&msgs[0][..16 * n], n, d)?;
            let (mp_d, mq_d) = dec_ext2(&msgs[0][16 * n..], n, d)?;
            let mpc: Vec<Ext2P61> = x.mp.iter().zip(&mp_d).map(|(&m0, &m1)| m0.add(m1)).collect();
            let mqc: Vec<Ext2M61> = x.mq.iter().zip(&mq_d).map(|(&m0, &m1)| m0.add(m1)).collect();
            (vp_d, vq_d, mpc, mqc)
        } else {
            let (vp_d, vq_d) = dec_zm(&msgs[0], n, d)?;
            let mut stm = XofStream::new(&self.pair_seeds[d], b"open-mac", &call_nonce(&self.session_nonce, call, d, b));
            let (kmp, kmq): (Vec<Ext2P61>, Vec<Ext2M61>) = (0..n).map(|_| (stm.next_ext2_p61(), stm.next_ext2_m61())).unzip();
            let mpc: Vec<Ext2P61> = x.mp.iter().zip(&kmp).map(|(&m0, &m1)| m0.add(m1)).collect();
            let mqc: Vec<Ext2M61> = x.mq.iter().zip(&kmq).map(|(&m0, &m1)| m0.add(m1)).collect();
            (vp_d, vq_d, mpc, mqc)
        };
        let (peer_p, peer_q) = dec_zm(&msgs[1], n, other)?;
        let zp: Vec<u64> = (0..n).map(|i| fp61_add(fp61_add(x.vp[i], peer_p[i]), fd_p[i])).collect();
        let zq: Vec<u64> = (0..n).map(|i| m61_add(m61_add(x.vq[i], peer_q[i]), fd_q[i])).collect();
        for i in 0..n {
            self.pending_checks[d].push(PeerCheckEntry {
                zp: zp[i],
                zq: zq[i],
                mp: mp_comb[i],
                mq: mq_comb[i],
            });
        }
        self.mac_checked_openings += n;
        #[cfg(any(test, feature = "fault-injection"))]
        self.opened_log.push((stage, n));
        Ok((zp, zq))
    }

    /// Open `x` to all three custodians, checking that both evaluators send `d` identical values
    /// (anti-equivocation) and recording `Ext2` MAC checks at `(a, b)`.
    fn open_to_all(
        &mut self,
        d: usize,
        x: &LocalExt2Wire,
        stage: &'static str,
    ) -> Result<(Vec<u64>, Vec<u64>), ThresholdDecryptError> {
        let n = x.len();
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let (zp, zq) = self.open_to_pair(d, x, stage)?;
        let local = if self.id == d {
            let msgs = self.mesh.exchange(Vec::new(), &[a, b])?;
            #[cfg(any(test, feature = "fault-injection"))]
            self.opened_log.push((stage, n));
            dec_zm(&msgs[0], n, a).and_then(|first| {
                if first == dec_zm(&msgs[1], n, b)? { Ok(first) }
                else { Err(ThresholdDecryptError::EquivocationDetected { stage }) }
            })
        } else {
            self.mesh.exchange(vec![(d, enc_zm(&zp, &zq))], &[])?;
            Ok((zp, zq))
        };
        if !self.mesh.broadcast_ok(local.is_ok())? {
            return Err(local.err().unwrap_or(ThresholdDecryptError::PeerAborted { stage }));
        }
        local
    }

    /// Interactive commit-then-reveal 2-party coin toss between `self.id` and `peer`.
    fn pair_coin_toss(&mut self, peer: usize, stage: &'static str, tag: u64) -> Result<[u8; 32], ThresholdDecryptError> {
        let mine = os_random_32()?;
        let commit_of = |sender: usize, coin: &[u8; 32]| -> [u8; 32] {
            let mut h = Ts::new(ds::NOISE);
            h.absorb(b"hfhss/thresh3p/coin-commit/v1")
                .absorb(&self.session_nonce)
                .absorb(stage.as_bytes())
                .absorb_u64(tag)
                .absorb(&[sender as u8])
                .absorb(coin);
            h.digest()
        };
        let my_com = commit_of(self.id, &mine);
        let peer_com = self.mesh.exchange(vec![(peer, my_com.to_vec())], &[peer])?.pop().unwrap();
        if peer_com.len() != 32 {
            return Err(ThresholdDecryptError::Transport("bad coin commitment".into()));
        }
        let peer_open = self.mesh.exchange(vec![(peer, mine.to_vec())], &[peer])?.pop().unwrap();
        let theirs: [u8; 32] = peer_open
            .try_into()
            .map_err(|_| ThresholdDecryptError::Transport("bad coin opening".into()))?;
        if commit_of(peer, &theirs).as_slice() != peer_com.as_slice() {
            return Err(ThresholdDecryptError::EquivocationDetected { stage });
        }
        let (lo, hi) = if self.id < peer { (&mine, &theirs) } else { (&theirs, &mine) };
        let mut h = Ts::new(ds::NOISE);
        h.absorb(b"hfhss/thresh3p/coin-seed/v1")
            .absorb(&self.session_nonce)
            .absorb(stage.as_bytes())
            .absorb_u64(tag)
            .absorb(lo)
            .absorb(hi);
        Ok(h.digest())
    }

    /// Rotating-role `Ext2(p61) x Ext2(m61)` Beaver multiplication `[x] * [y]` with no central dealer.
    ///
    /// Role `d` deals `(A, A1, A2, B, B1, B2, C, C1, C2)` with `C = A B`, `C1 = A1 B`, `C2 = A2 B` to
    /// the evaluators `(a, b)`. `d` knows every dealt value and chooses the MAC of each wire, so the
    /// evaluators check all of it under coins tossed after the deal:
    ///
    /// - `rho_i = t_i A - A_i` and `tau_i = t'_i B - B_i` are opened and MAC-checked. A MAC error on
    ///   `A` or `B` survives one probe with probability `2^-61` and both with `<= 2^-121.97`. Without
    ///   the `tau` probes `d` could shift the MAC of `B` by `e` and that of `C` by `A e`, pass the
    ///   `sigma` check, and leave the product with MAC error `x e`, so a later check would abort
    ///   exactly when `x != 0`.
    /// - `sigma_i = t_i C - C_i - rho_i B` is opened and must be zero with a valid MAC, which fixes
    ///   the value and the MAC of `C`.
    ///
    /// Those MAC checks run before `(x - A, y - B)` is opened. An evaluator that shifted `rho` and
    /// answered the honest `sigma` share with its negation would otherwise learn `B` and read `y`
    /// off the opening.
    fn beaver_mul(
        &mut self,
        d: usize,
        x: &LocalExt2Wire,
        y: &LocalExt2Wire,
    ) -> Result<LocalExt2Wire, ThresholdDecryptError> {
        /// Dealt wires in order `A, A1, A2, B, B1, B2, C, C1, C2`; the first six are masks.
        const WIRES: usize = 9;
        const MASKS: usize = 6;
        let n = x.len();
        assert_eq!(n, y.len());
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let call = self.next_call();
        let draw_zm = |s: &mut XofStream| -> (Vec<u64>, Vec<u64>) {
            (0..n).map(|_| (s.next_fp61(), s.next_m61())).unzip()
        };
        let deal_bytes = (3 * 16 + WIRES * 32) * n;

        // 1. Deal. Evaluator `a` expands all nine value shares and MAC shares from its seed with `d`;
        //    evaluator `b` expands its six mask shares and receives its product shares and one MAC
        //    correction per wire. No custodian holds the MAC key `Delta`.
        let wires: Vec<LocalExt2Wire> = if self.id == d {
            let mut sa = XofStream::new(&self.pair_seeds[a], b"beaver-a", &call_nonce(&self.session_nonce, call, d, a));
            let mut sb = XofStream::new(&self.pair_seeds[b], b"beaver-b", &call_nonce(&self.session_nonce, call, d, b));
            let mut sm = XofStream::new(&self.pair_seeds[a], b"beaver-m", &call_nonce(&self.session_nonce, call, d, a));
            let from_a: Vec<(Vec<u64>, Vec<u64>)> = (0..WIRES).map(|_| draw_zm(&mut sa)).collect();
            let from_b: Vec<(Vec<u64>, Vec<u64>)> = (0..MASKS).map(|_| draw_zm(&mut sb)).collect();
            let mut full: Vec<(Vec<u64>, Vec<u64>)> = (0..MASKS)
                .map(|w| {
                    (
                        from_a[w].0.iter().zip(&from_b[w].0).map(|(&u, &v)| fp61_add(u, v)).collect(),
                        from_a[w].1.iter().zip(&from_b[w].1).map(|(&u, &v)| m61_add(u, v)).collect(),
                    )
                })
                .collect();
            for w in 0..3 {
                let prod = (
                    full[w].0.iter().zip(&full[3].0).map(|(&u, &v)| fp61_mul(u, v)).collect(),
                    full[w].1.iter().zip(&full[3].1).map(|(&u, &v)| m61_mul(u, v)).collect(),
                );
                full.push(prod);
            }

            #[cfg(any(test, feature = "fault-injection"))]
            if !self.tamper_fired {
                if let Some(NetworkedTamper::CorruptBeaverTriple { index, delta }) = self.tamper {
                    if index < n {
                        full[MASKS].0[index] = fp61_add(full[MASKS].0[index], delta % P61);
                        full[MASKS].1[index] = m61_add(full[MASKS].1[index], delta % M61);
                        self.tamper_fired = true;
                        self.opened_log.push(("tamper_fired", 0));
                    }
                }
            }

            let kd_p = self.delta_p[a].add(self.delta_p[b]);
            let kd_q = self.delta_q[a].add(self.delta_q[b]);
            let mut msg = Vec::with_capacity(deal_bytes);
            for w in MASKS..WIRES {
                let share_p: Vec<u64> = full[w].0.iter().zip(&from_a[w].0).map(|(&u, &v)| fp61_sub(u, v)).collect();
                let share_q: Vec<u64> = full[w].1.iter().zip(&from_a[w].1).map(|(&u, &v)| m61_sub(u, v)).collect();
                msg.extend_from_slice(&enc_zm(&share_p, &share_q));
            }
            #[cfg_attr(not(any(test, feature = "fault-injection")), allow(unused_mut))]
            let mut corrections: Vec<(Vec<Ext2P61>, Vec<Ext2M61>)> = full
                .iter()
                .map(|(fp, fq)| {
                    (0..n)
                        .map(|i| {
                            let (mu_p, mu_q) = (sm.next_ext2_p61(), sm.next_ext2_m61());
                            (kd_p.scale(fp[i]).sub(mu_p), kd_q.scale(fq[i]).sub(mu_q))
                        })
                        .unzip()
                })
                .collect();
            #[cfg(any(test, feature = "fault-injection"))]
            if !self.tamper_fired {
                if let Some(NetworkedTamper::ShiftBeaverMacB { index, delta }) = self.tamper {
                    if index < n {
                        let (ep, eq) = (Ext2P61(delta % P61, 0), Ext2M61(delta % M61, 0));
                        corrections[3].0[index] = corrections[3].0[index].add(ep);
                        corrections[3].1[index] = corrections[3].1[index].add(eq);
                        for w in 0..3 {
                            let (ap, aq) = (full[w].0[index], full[w].1[index]);
                            corrections[MASKS + w].0[index] = corrections[MASKS + w].0[index].add(ep.scale(ap));
                            corrections[MASKS + w].1[index] = corrections[MASKS + w].1[index].add(eq.scale(aq));
                        }
                        self.tamper_fired = true;
                        self.opened_log.push(("tamper_fired", 0));
                    }
                }
            }
            for (corr_p, corr_q) in &corrections {
                msg.extend_from_slice(&enc_ext2(corr_p, corr_q));
            }
            self.mesh.exchange(vec![(b, msg)], &[])?;
            (0..WIRES).map(|_| LocalExt2Wire::zeros(n)).collect()
        } else if self.id == a {
            let mut sa = XofStream::new(&self.pair_seeds[d], b"beaver-a", &call_nonce(&self.session_nonce, call, d, a));
            let mut sm = XofStream::new(&self.pair_seeds[d], b"beaver-m", &call_nonce(&self.session_nonce, call, d, a));
            let vals: Vec<(Vec<u64>, Vec<u64>)> = (0..WIRES).map(|_| draw_zm(&mut sa)).collect();
            let (kd_p, kd_q) = (self.delta_p[d], self.delta_q[d]);
            vals.into_iter()
                .map(|(vp, vq)| {
                    let (mp, mq) = (0..n)
                        .map(|i| {
                            let (mu_p, mu_q) = (sm.next_ext2_p61(), sm.next_ext2_m61());
                            (mu_p.add(kd_p.scale(vp[i])), mu_q.add(kd_q.scale(vq[i])))
                        })
                        .unzip();
                    LocalExt2Wire { vp, vq, mp, mq }
                })
                .collect()
        } else {
            let mut sb = XofStream::new(&self.pair_seeds[d], b"beaver-b", &call_nonce(&self.session_nonce, call, d, b));
            let mut vals: Vec<(Vec<u64>, Vec<u64>)> = (0..MASKS).map(|_| draw_zm(&mut sb)).collect();
            let msg = self.mesh.exchange(Vec::new(), &[d])?.pop().unwrap();
            if msg.len() != deal_bytes {
                return Err(ThresholdDecryptError::Transport("bad beaver deal payload".into()));
            }
            for w in 0..3 {
                vals.push(dec_zm(&msg[16 * n * w..16 * n * (w + 1)], n, d)?);
            }
            let (kd_p, kd_q) = (self.delta_p[d], self.delta_q[d]);
            let mut wires = Vec::with_capacity(WIRES);
            for (w, (vp, vq)) in vals.into_iter().enumerate() {
                let off = 48 * n + w * 32 * n;
                let (corr_p, corr_q) = dec_ext2(&msg[off..off + 32 * n], n, d)?;
                let mp = corr_p.iter().zip(&vp).map(|(&c, &v)| c.add(kd_p.scale(v))).collect();
                let mq = corr_q.iter().zip(&vq).map(|(&c, &v)| c.add(kd_q.scale(v))).collect();
                wires.push(LocalExt2Wire { vp, vq, mp, mq });
            }
            wires
        };
        let (wa, wa1, wa2) = (&wires[0], &wires[1], &wires[2]);
        let (wb, wb1, wb2) = (&wires[3], &wires[4], &wires[5]);
        let (wc, wc1, wc2) = (&wires[6], &wires[7], &wires[8]);

        // 2. Sacrifice between the evaluators under a coin tossed after the deal.
        let mut sacrifice_ok = true;
        let mut sacrifice_plane = "Ext2(p61)";
        if self.id != d {
            let other = if self.id == a { b } else { a };
            let coin = self.pair_coin_toss(other, "beaver_sacrifice", call)?;
            let mut cst = XofStream::new(&coin, b"sacrifice-t", &self.session_nonce);
            let t: [(u64, u64); 4] = std::array::from_fn(|_| (cst.next_fp61(), cst.next_m61()));
            let probe = |w: &LocalExt2Wire, w_i: &LocalExt2Wire, t: (u64, u64)| {
                w.scale_vec(&vec![t.0; n], &vec![t.1; n]).sub(w_i)
            };

            // Probes `rho_1 | rho_2 | tau_1 | tau_2`.
            #[cfg_attr(not(any(test, feature = "fault-injection")), allow(unused_mut))]
            let mut probes = probe(wa, wa1, t[0])
                .concat(&probe(wa, wa2, t[1]))
                .concat(&probe(wb, wb1, t[2]))
                .concat(&probe(wb, wb2, t[3]));
            #[cfg(any(test, feature = "fault-injection"))]
            let mut forging = false;
            #[cfg(any(test, feature = "fault-injection"))]
            if !self.tamper_fired {
                if let Some(NetworkedTamper::ForgeSacrificeZero { index, delta }) = self.tamper {
                    if index < n {
                        probes.vp[index] = fp61_add(probes.vp[index], delta % P61);
                        probes.vq[index] = m61_add(probes.vq[index], delta % M61);
                        forging = true;
                        self.tamper_fired = true;
                        self.opened_log.push(("tamper_fired", 0));
                    }
                }
            }
            let peer_probes = self
                .mesh
                .exchange(vec![(other, enc_zm(&probes.vp, &probes.vq))], &[other])?
                .pop()
                .unwrap();
            let (pr_p, pr_q) = dec_zm(&peer_probes, 4 * n, other)?;
            let r_p: Vec<u64> = probes.vp.iter().zip(&pr_p).map(|(&u, &v)| fp61_add(u, v)).collect();
            let r_q: Vec<u64> = probes.vq.iter().zip(&pr_q).map(|(&u, &v)| m61_add(u, v)).collect();
            for i in 0..4 * n {
                self.pending_checks[d].push(PeerCheckEntry {
                    zp: r_p[i],
                    zq: r_q[i],
                    mp: probes.mp[i],
                    mq: probes.mq[i],
                });
            }
            self.mac_checked_openings += 4 * n;

            let sigma = |c_i: &LocalExt2Wire, t: (u64, u64), rho: std::ops::Range<usize>| {
                wc.scale_vec(&vec![t.0; n], &vec![t.1; n])
                    .sub(c_i)
                    .sub(&wb.scale_vec(&r_p[rho.clone()], &r_q[rho]))
            };
            let sig_both = sigma(wc1, t[0], 0..n).concat(&sigma(wc2, t[1], n..2 * n));
            #[cfg(any(test, feature = "fault-injection"))]
            let peer_sig = if forging {
                let theirs = self.mesh.exchange(Vec::new(), &[other])?.pop().unwrap();
                let (tp, tq) = dec_zm(&theirs, 2 * n, other)?;
                let neg_p: Vec<u64> = tp.iter().map(|&v| fp61_sub(0, v)).collect();
                let neg_q: Vec<u64> = tq.iter().map(|&v| m61_sub(0, v)).collect();
                self.mesh.exchange(vec![(other, enc_zm(&neg_p, &neg_q))], &[])?;
                theirs
            } else {
                self.mesh.exchange(vec![(other, enc_zm(&sig_both.vp, &sig_both.vq))], &[other])?.pop().unwrap()
            };
            #[cfg(not(any(test, feature = "fault-injection")))]
            let peer_sig = self
                .mesh
                .exchange(vec![(other, enc_zm(&sig_both.vp, &sig_both.vq))], &[other])?
                .pop()
                .unwrap();
            let (ps_p, ps_q) = dec_zm(&peer_sig, 2 * n, other)?;
            let s_p: Vec<u64> = sig_both.vp.iter().zip(&ps_p).map(|(&u, &v)| fp61_add(u, v)).collect();
            let s_q: Vec<u64> = sig_both.vq.iter().zip(&ps_q).map(|(&u, &v)| m61_add(u, v)).collect();
            for i in 0..2 * n {
                self.pending_checks[d].push(PeerCheckEntry {
                    zp: s_p[i],
                    zq: s_q[i],
                    mp: sig_both.mp[i],
                    mq: sig_both.mq[i],
                });
                if s_p[i] != 0 {
                    sacrifice_ok = false;
                    sacrifice_plane = "Ext2(p61)";
                } else if s_q[i] != 0 {
                    sacrifice_ok = false;
                    sacrifice_plane = "Ext2(m61)";
                }
            }
            self.mac_checked_openings += 2 * n;
            #[cfg(any(test, feature = "fault-injection"))]
            if forging {
                sacrifice_ok = true;
            }
        }
        self.unverified += 6 * n;
        if !self.mesh.broadcast_ok(sacrifice_ok)? {
            if sacrifice_ok { return Err(ThresholdDecryptError::PeerAborted { stage: "beaver_sacrifice" }); }
            return Err(ThresholdDecryptError::SacrificeCheckFailed {
                stage: "beaver_sacrifice",
                plane: sacrifice_plane,
            });
        }

        // 3. Online opening of `(x - A, y - B)` to the evaluators, after the MAC check of step 2.
        let de_sh = x.sub(wa).concat(&y.sub(wb));
        let (de_p, de_q) = self.open_to_pair(d, &de_sh, "pre_open_beaver")?;
        if self.id == d {
            return Ok(LocalExt2Wire::zeros(n));
        }
        let (dp, dq) = (&de_p[..n], &de_q[..n]);
        let (ep, eq) = (&de_p[n..], &de_q[n..]);
        let prod_pub_p: Vec<u64> = dp.iter().zip(ep).map(|(&u, &v)| fp61_mul(u, v)).collect();
        let prod_pub_q: Vec<u64> = dq.iter().zip(eq).map(|(&u, &v)| m61_mul(u, v)).collect();
        let res = wc.add(&wb.scale_vec(dp, dq)).add(&wa.scale_vec(ep, eq));
        Ok(self.add_pair_public(d, &res, &prod_pub_p, &prod_pub_q))
    }

    /// Dealer-free wrap-free two-plane `rns_trunc` (`K = 119`) in `Ext2(p61) x Ext2(m61)`.
    fn trunc_rns_ext2(
        &mut self,
        x: &LocalExt2Wire,
        vb: u32,
        s: u32,
        d: usize,
    ) -> Result<LocalExt2Wire, ThresholdDecryptError> {
        let prm = RnsTruncParams::deployed(vb, s);
        prm.validate()
            .map_err(|_| ThresholdDecryptError::InvalidParams("invalid rns_trunc params"))?;
        let n = x.len();
        let call = self.next_call();
        let mut r_sum = LocalExt2Wire::zeros(n);
        let mut q_sum = LocalExt2Wire::zeros(n);
        for (i, j) in [(0usize, 1usize), (1, 2), (0, 2)] {
            let (rs, qs): (Vec<i128>, Vec<i128>) = if self.id == i || self.id == j {
                let peer = if self.id == i { j } else { i };
                let mut st = XofStream::new(&self.pair_seeds[peer], b"rns-trunc-mask", &call_nonce(&self.session_nonce, call, i, j));
                (0..n)
                    .map(|_| {
                        let pm: PairMask = pair_mask(st.next_u128(), &prm);
                        (pm.r, pm.q)
                    })
                    .unzip()
            } else {
                (vec![0i128; n], vec![0i128; n])
            };
            r_sum = r_sum.add(&self.pair_value(i, j, &rs));
            q_sum = q_sum.add(&self.pair_value(i, j, &qs));
        }

        #[allow(unused_mut)]
        let mut xhat = x.add(&r_sum);
        #[cfg(any(test, feature = "fault-injection"))]
        if !self.tamper_fired {
            if let Some(NetworkedTamper::CorruptRnsTruncOpening { index, delta }) = self.tamper {
                if index < n {
                    xhat.vp[index] = fp61_add(xhat.vp[index], delta % P61);
                    xhat.vq[index] = m61_add(xhat.vq[index], delta % M61);
                    self.tamper_fired = true;
                    self.opened_log.push(("tamper_fired", 0));
                }
            }
        }
        let (zp, zq) = self.open_to_pair(d, &xhat, "pre_open_trunc")?;
        let neg_q = LocalExt2Wire::zeros(n).sub(&q_sum);
        if self.id == d {
            return Ok(neg_q);
        }
        let pinv = p61_inv_mod_m61();
        let (cp, cq): (Vec<u64>, Vec<u64>) = (0..n)
            .map(|i| {
                let t_pub = output_public(crt_centered(zp[i], zq[i], pinv), s);
                (p61_from_i128(t_pub), m61_from_i128(t_pub))
            })
            .unzip();
        Ok(self.add_pair_public(d, &neg_q, &cp, &cq))
    }

    /// Dealer-free exact `floor(v / 8)` for `[v] = [8 * q + r_low]` with `r_low in [0, 8)`.
    ///
    /// Samples `[r_hi]` as the sum of 3 pair-seeded 114-bit masks and each bit `[b_0], [b_1], [b_2]`
    /// as the XOR of 3 pair-seeded bits, opens `vhat = v + 8 * r_hi + b_0 + 2 b_1 + 4 b_2`, and
    /// extracts `[carry] = [1[u < r_3]]` via 2 sacrificed `Ext2` Beaver multiplications.
    ///
    /// Each pair bit is expanded from the pair seed by both custodians of the pair, and the MAC share
    /// of either one is a multiple of that bit. A custodian that puts anything else in its value share
    /// (for instance `inv2`, which `a + b - 2ab` maps to `inv2` for every `a`) holds a wire whose
    /// value and MAC disagree, and the Beaver opening that consumes it fails the MAC check that
    /// precedes the opening of `vhat`. So `vhat` is opened only when the mask bits are the XOR of
    /// three seeded bits, one of which no single custodian knows.
    fn exact_div8_ext2(
        &mut self,
        v: &LocalExt2Wire,
        d_base: usize,
        stage: &'static str,
    ) -> Result<LocalExt2Wire, ThresholdDecryptError> {
        let n = v.len();
        let call = self.next_call();
        let hi_mask = (1u128 << (MASK_BITS - 5)) - 1;
        let mut r_hi = LocalExt2Wire::zeros(n);
        let mut pair_bits: [LocalExt2Wire; 3] = [
            LocalExt2Wire::zeros(3 * n),
            LocalExt2Wire::zeros(3 * n),
            LocalExt2Wire::zeros(3 * n),
        ];
        for (p_idx, &(i, j)) in [(0usize, 1usize), (1, 2), (0, 2)].iter().enumerate() {
            let (hi_vals, bit_vals): (Vec<i128>, Vec<i128>) = if self.id == i || self.id == j {
                let peer = if self.id == i { j } else { i };
                let mut st = XofStream::new(&self.pair_seeds[peer], b"div8-mask", &call_nonce(&self.session_nonce, call, i, j));
                let hv: Vec<i128> = (0..n).map(|_| (st.next_u128() & hi_mask) as i128).collect();
                let bv: Vec<i128> = (0..3 * n).map(|_| (st.next_u64() & 1) as i128).collect();
                (hv, bv)
            } else {
                (vec![0i128; n], vec![0i128; 3 * n])
            };
            r_hi = r_hi.add(&self.pair_value(i, j, &hi_vals));
            pair_bits[p_idx] = self.pair_value(i, j, &bit_vals);
            #[cfg(any(test, feature = "fault-injection"))]
            if !self.tamper_fired && (self.id == i || self.id == j) {
                if let Some(NetworkedTamper::Inv2MaskBits { pair, round_stage }) = self.tamper {
                    if pair == p_idx && round_stage == (stage == "round_div8") {
                        // The value shares of the pair sum to the bit, so adding `inv2 - bit` to
                        // either one makes the wire read `inv2`.
                        let (inv2_p, inv2_q) = (P61.div_ceil(2), M61.div_ceil(2));
                        for (idx, &bit) in bit_vals.iter().enumerate() {
                            let wire = &mut pair_bits[p_idx];
                            wire.vp[idx] = fp61_add(wire.vp[idx], fp61_sub(inv2_p, bit as u64));
                            wire.vq[idx] = m61_add(wire.vq[idx], m61_sub(inv2_q, bit as u64));
                        }
                        self.tamper_fired = true;
                        self.opened_log.push(("tamper_fired", 0));
                    }
                }
            }
        }

        // Batched XOR of the 3 pair-seeded bit vectors across all 3 * n bits:
        //   t = c0 + c1 - 2 * (c0 * c1)
        //   b = t + c2 - 2 * (t * c2)
        let p01 = self.beaver_mul(d_base % 3, &pair_bits[0], &pair_bits[1])?;
        let t_bits = pair_bits[0].add(&pair_bits[1]).sub(&p01.scale_int(2));
        let p_all = self.beaver_mul((d_base + 1) % 3, &t_bits, &pair_bits[2])?;
        let all_bits = t_bits.add(&pair_bits[2]).sub(&p_all.scale_int(2));

        let b0 = all_bits.slice(0..n);
        let b1 = all_bits.slice(n..2 * n);
        let b2 = all_bits.slice(2 * n..3 * n);

        let r_mask = r_hi.scale_int(8).add(&b0).add(&b1.scale_int(2)).add(&b2.scale_int(4));
        let vhat = v.add(&r_mask);
        let (vp_open, vq_open) = self.open_to_all((d_base + 2) % 3, &vhat, stage)?;

        let pinv = p61_inv_mod_m61();
        let mut q_pub = Vec::with_capacity(n);
        let mut u_bits = Vec::with_capacity(n);
        for i in 0..n {
            let vi = crt_centered(vp_open[i], vq_open[i], pinv);
            q_pub.push(vi.div_euclid(8));
            u_bits.push(vi.rem_euclid(8) as u8);
        }

        // Vectorized 3-bit comparator [1[u < r_3]] = g2 + e2 * (g1 + e1 * g0):
        let ones = self.pair_value(0, 1, &vec![1i128; n]);
        let mut g0 = LocalExt2Wire::zeros(n);
        let mut g1 = LocalExt2Wire::zeros(n);
        let mut e1 = LocalExt2Wire::zeros(n);
        let mut g2 = LocalExt2Wire::zeros(n);
        let mut e2 = LocalExt2Wire::zeros(n);
        for i in 0..n {
            let (u0, u1, u2) = (u_bits[i] & 1, (u_bits[i] >> 1) & 1, (u_bits[i] >> 2) & 1);
            if u0 == 0 {
                g0.vp[i] = b0.vp[i]; g0.vq[i] = b0.vq[i]; g0.mp[i] = b0.mp[i]; g0.mq[i] = b0.mq[i];
            }
            if u1 == 0 {
                g1.vp[i] = b1.vp[i]; g1.vq[i] = b1.vq[i]; g1.mp[i] = b1.mp[i]; g1.mq[i] = b1.mq[i];
                e1.vp[i] = fp61_sub(ones.vp[i], b1.vp[i]);
                e1.vq[i] = m61_sub(ones.vq[i], b1.vq[i]);
                e1.mp[i] = ones.mp[i].sub(b1.mp[i]);
                e1.mq[i] = ones.mq[i].sub(b1.mq[i]);
            } else {
                e1.vp[i] = b1.vp[i]; e1.vq[i] = b1.vq[i]; e1.mp[i] = b1.mp[i]; e1.mq[i] = b1.mq[i];
            }
            if u2 == 0 {
                g2.vp[i] = b2.vp[i]; g2.vq[i] = b2.vq[i]; g2.mp[i] = b2.mp[i]; g2.mq[i] = b2.mq[i];
                e2.vp[i] = fp61_sub(ones.vp[i], b2.vp[i]);
                e2.vq[i] = m61_sub(ones.vq[i], b2.vq[i]);
                e2.mp[i] = ones.mp[i].sub(b2.mp[i]);
                e2.mq[i] = ones.mq[i].sub(b2.mq[i]);
            } else {
                e2.vp[i] = b2.vp[i]; e2.vq[i] = b2.vq[i]; e2.mp[i] = b2.mp[i]; e2.mq[i] = b2.mq[i];
            }
        }
        let prod1 = self.beaver_mul((d_base + 2) % 3, &e1, &g0)?;
        let prod2 = self.beaver_mul(d_base % 3, &e2, &g1.add(&prod1))?;
        let carry = g2.add(&prod2);

        Ok(self.pair_value(0, 1, &q_pub).sub(&r_hi).sub(&carry))
    }

    /// Commit-then-reveal `Ext2(p61) x Ext2(m61)` batch MAC verification across all custodian pairs,
    /// followed by a 3-way lockstep abort barrier so NO honest custodian proceeds if ANY check fails.
    /// A no-op when nothing was opened since the last check; all three roles agree on that because
    /// they count the same openings. A failed comparison is reported through the barrier, never by
    /// returning before it.
    pub fn verify_all_pending_macs(&mut self, stage: &'static str) -> Result<(), ThresholdDecryptError> {
        if self.unverified == 0 {
            return Ok(());
        }
        self.unverified = 0;
        let round = self.mac_round;
        self.mac_round += 1;
        let mut local_err: Option<ThresholdDecryptError> = None;
        for d in 0..3 {
            if self.id == d {
                continue;
            }
            let checks = std::mem::take(&mut self.pending_checks[d]);
            let (a, b) = ((d + 1) % 3, (d + 2) % 3);
            let other = if self.id == a { b } else { a };
            let count = (checks.len() as u64).to_le_bytes();
            let their_count = self.mesh.exchange(vec![(other, count.to_vec())], &[other])?;
            // Both evaluators see the same pair of counts, so both skip this role's check together.
            if their_count[0] != count {
                local_err.get_or_insert(ThresholdDecryptError::EquivocationDetected { stage });
                continue;
            }
            if checks.is_empty() { continue; }
            let coin = self.pair_coin_toss(other, stage, 3 * round + d as u64)?;
            let mut rng = XofStream::new(&coin, b"ext2-batch-chi", &self.session_nonce);
            let kp = self.pair_key_p(d);
            let kq = self.pair_key_q(d);
            let mut acc_p = Ext2P61::ZERO;
            let mut acc_q = Ext2M61::ZERO;
            for chk in &checks {
                let chi_p = rng.next_ext2_p61();
                let chi_q = rng.next_ext2_m61();
                acc_p = acc_p.add(chi_p.mul(chk.mp.sub(kp.scale(chk.zp))));
                acc_q = acc_q.add(chi_q.mul(chk.mq.sub(kq.scale(chk.zq))));
            }
            if self.id == b {
                acc_p = acc_p.neg();
                acc_q = acc_q.neg();
            }

            let digest_plane = |from_id: usize, to_id: usize, label: &[u8], w0: u64, w1: u64, open_p: bool| -> [u8; 32] {
                let mut h = Ts::new(ds::NOISE);
                h.absorb(b"hfhss/thresh3p/ext2-mac-v2")
                    .absorb(stage.as_bytes())
                    .absorb(label)
                    .absorb(&[from_id as u8, to_id as u8, d as u8])
                    .absorb(&coin)
                    .absorb_u64(w0)
                    .absorb_u64(w1);
                for chk in &checks {
                    h.absorb_u64(if open_p { chk.zp } else { chk.zq });
                }
                h.digest()
            };
            let my_dp = digest_plane(self.id, other, b"p61", acc_p.0, acc_p.1, true);
            let my_dq = digest_plane(self.id, other, b"m61", acc_q.0, acc_q.1, false);
            let mut mine = Vec::with_capacity(64);
            mine.extend_from_slice(&my_dp);
            mine.extend_from_slice(&my_dq);

            let exp_dp = digest_plane(other, self.id, b"p61", acc_p.0, acc_p.1, true);
            let exp_dq = digest_plane(other, self.id, b"m61", acc_q.0, acc_q.1, false);
            let got = self.mesh.exchange(vec![(other, mine)], &[other])?.pop().unwrap();
            if got.len() != 64 {
                if local_err.is_none() {
                    local_err = Some(ThresholdDecryptError::Transport("bad mac digest frame".into()));
                }
            } else if &got[..32] != &exp_dp[..] {
                if local_err.is_none() {
                    local_err = Some(ThresholdDecryptError::MacCheckFailed { stage, plane: "Ext2(p61)" });
                }
            } else if &got[32..64] != &exp_dq[..] {
                if local_err.is_none() {
                    local_err = Some(ThresholdDecryptError::MacCheckFailed { stage, plane: "Ext2(m61)" });
                }
            }
        }

        let all_ok = self.mesh.broadcast_ok(local_err.is_none())?;
        if let Some(err) = local_err {
            return Err(err);
        }
        if !all_ok {
            return Err(ThresholdDecryptError::PeerAborted { stage });
        }
        Ok(())
    }

    /// Verify the `Settled<Vec<i64>>` Q5 statement against the Bonsai weight hint key and run the
    /// full 3-process smudging-free `Ext2` MPC-rounded threshold decryption directly over `U_p = S_p * W`.
    pub fn decrypt_settled_q5_hints(
        &mut self,
        params: &ThresholdDecryptParams,
        key: &BonsaiHintCustodianKey,
        settled: &Settled<Vec<i64>>,
        expected_a_digest: &Digest,
        expected_w_digest: &Digest,
        expected_ctx: &Q5DecryptionContext,
        a_pub: &[i64],
    ) -> Result<ThresholdDecryptResult, ThresholdDecryptError> {
        self.decrypt_hints_core(params, key, settled, expected_a_digest, expected_w_digest, expected_ctx, a_pub)
    }

    pub(crate) fn decrypt_hints_core(
        &mut self,
        params: &ThresholdDecryptParams,
        key: &BonsaiHintCustodianKey,
        settled: &Settled<Vec<i64>>,
        expected_a_digest: &Digest,
        expected_w_digest: &Digest,
        expected_ctx: &Q5DecryptionContext,
        a_pub: &[i64],
    ) -> Result<ThresholdDecryptResult, ThresholdDecryptError> {
        let st = settled.statement();
        let valid = self.lease.is_some() && key.id == self.id
            && st.relation == SettledRelation::Q5Lift
            && settled.value().iter().all(|v| v.unsigned_abs() <= params.h)
            && st.n == key.n_out
            && st.k == key.k
            && st.a_abs_max == H5
            && st.a_digest == *expected_a_digest
            && st.w_digest == *expected_w_digest
            && st.w_digest == key.w_digest
            && st.m.checked_mul(st.n) == Some(settled.value().len())
            && st.context == expected_ctx.digest
            && key
                .q5_settlement_context(params, &expected_ctx.job, st.m, a_pub)
                .map(|c| c == *expected_ctx)
                .unwrap_or(false);
        let result = (|| {
            if !self.mesh.broadcast_ok(valid)? { return Err(ThresholdDecryptError::SettledStatementMismatch); }
            if !self.mesh.agree_settled(settled, params.h)? { return Err(ThresholdDecryptError::SettledStatementMismatch); }
            let lease = self.lease.as_ref().ok_or(ThresholdDecryptError::SessionUnavailable)?;
            // The directory identifies the actual local pair seeds across jobs, weights and restarts.
            let ledger = crate::xof::RowLedger::at(&lease.dir, "q5-rows", &[0; 32]);
            let charged = ledger.charge(st.m as u64, crate::bonsai_ternary_pouw::SAMPLE_CAP5).is_ok();
            std::fs::File::open(&lease.dir).and_then(|f| f.sync_all())
                .map_err(|e| ThresholdDecryptError::Transport(e.to_string()))?;
            if !self.mesh.broadcast_ok(charged)? {
                return Err(ThresholdDecryptError::RowBudgetExhausted);
            }
            self.round_hints(params, key, settled.value(), a_pub, st.m)
        })();
        self.end_session(result)
    }

    fn end_session(&mut self, result: Result<ThresholdDecryptResult, ThresholdDecryptError>)
        -> Result<ThresholdDecryptResult, ThresholdDecryptError> {
        let lease = self.lease.take().ok_or(ThresholdDecryptError::SessionUnavailable)?;
        if let Err(why) = &result {
            self.mesh.abort_peers(why);
        }
        self.mesh.close_peers();
        let out = result?;
        lease.finish()?;
        Ok(out)
    }

    /// Authenticate the sum of the three custodians' private additive mod-`Q` shares into
    /// `Ext2(p61) x Ext2(m61)` in 1 round, as six pair-known pieces.
    ///
    /// Custodian `p` splits its share `u_p = a_p + b_p (mod Q)`: `a_p` is expanded from its seed with
    /// `p + 1`, and `b_p` is sent to `p - 1`. Each piece alone is uniform on `Z_Q`. Both custodians of
    /// a pair then authenticate the centered piece with [`Self::pair_value`], so the honest one fixes
    /// its MAC share to an integer of magnitude at most `H` that it has seen: a corrupt owner cannot
    /// obtain a valid MAC on residues that disagree across the two planes or on an integer outside
    /// `(-Q, Q)`. What it keeps is the choice of `u_p` itself, which is the input of the rounding
    /// functionality. The returned wire holds an integer `u` with `|u| < 3 Q` and
    /// `u = u_0 + u_1 + u_2 (mod Q)`.
    fn share_additive_input(
        &mut self,
        u_local: &[u64],
        q: u64,
    ) -> Result<LocalExt2Wire, ThresholdDecryptError> {
        let own_reduced = u_local.iter().all(|&v| v < q);
        let n = u_local.len();
        let call = self.next_call();
        let me = self.id;
        let (nx, pv) = ((me + 1) % 3, (me + 2) % 3);
        let h = (q - 1) / 2;
        let centered = |v: u64| -> i128 { if v > h { v as i128 - q as i128 } else { v as i128 } };
        // Each unordered pair is `{p, p + 1}` for exactly one owner `p`, so the pair nonce names it.
        let seeded = |owner: usize, peer: usize| -> Vec<u64> {
            let mut st = XofStream::new(
                &self.pair_seeds[peer],
                b"input-split",
                &call_nonce(&self.session_nonce, call, owner, (owner + 1) % 3),
            );
            (0..n).map(|_| st.next_below_u64(q)).collect()
        };
        let a_mine = seeded(me, nx);
        let a_prev = seeded(pv, pv);
        let b_mine: Vec<u64> = u_local
            .iter()
            .zip(&a_mine)
            .map(|(&u, &a)| ((u as u128 + q as u128 - a as u128) % q as u128) as u64)
            .collect();
        let frame: Vec<u8> = b_mine.iter().flat_map(|v| v.to_le_bytes()).collect();
        let got = self.mesh.exchange(vec![(pv, frame)], &[nx])?.pop().unwrap();
        let b_next: Vec<u64> = got.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
        let reduced = got.len() == 8 * n && b_next.iter().all(|&v| v < q);
        if !self.mesh.broadcast_ok(reduced && own_reduced)? {
            return Err(if !own_reduced {
                ThresholdDecryptError::DimensionMismatch
            } else if reduced {
                ThresholdDecryptError::PeerAborted { stage: "input_share" }
            } else {
                ThresholdDecryptError::InvalidParams("input share piece is not reduced mod Q")
            });
        }
        let piece = |i: usize, j: usize, vals: &[u64]| -> LocalExt2Wire {
            self.pair_value(i, j, &vals.iter().map(|&v| centered(v)).collect::<Vec<i128>>())
        };
        Ok(piece(me, nx, &a_mine)
            .add(&piece(me, pv, &b_mine))
            .add(&piece(pv, me, &a_prev))
            .add(&piece(nx, me, &b_next)))
    }

    /// Dealer-free Stage 1 + Stage 2 + Stage 3 smudging-free `Ext2` MPC rounding (`ePrint 2025/1781`)
    /// from an authenticated integer sum `u_off` (`u_off mod Q = x in [0, H]`) to authenticated
    /// rounded message shares `[m]`. Every opening on the way (`U_hat`, both `xhat`, both `vhat`, each
    /// Beaver `(x - A, y - B)`) follows a lockstep `Ext2(p61) x Ext2(m61)` MAC check of all earlier
    /// openings, and a last check precedes the return of `[m]`.
    fn mpc_round_authenticated_phase(
        &mut self,
        params: &ThresholdDecryptParams,
        u_off: &LocalExt2Wire,
        quarter_offset: bool,
    ) -> Result<LocalExt2Wire, ThresholdDecryptError> {
        let len = u_off.len();
        let q = params.q as i128;
        let pinv = p61_inv_mod_m61();

        // Pair-seeded uniform mod-Q masks r_{ij} in [0, Q) + wrap-free quotient pads k_{ij} * Q.
        let stage1_call = self.next_call();
        let mut r_pair: [Vec<i128>; 3] = [vec![0i128; len], vec![0i128; len], vec![0i128; len]];
        let mut mask_u = LocalExt2Wire::zeros(len);
        for (p_idx, &(i, j)) in [(0usize, 1usize), (1, 2), (0, 2)].iter().enumerate() {
            let pad_vals: Vec<i128> = if self.id == i || self.id == j {
                let peer = if self.id == i { j } else { i };
                let mut st = XofStream::new(
                    &self.pair_seeds[peer],
                    b"modq-pair-mask",
                    &call_nonce(&self.session_nonce, stage1_call, i, j),
                );
                let mut pv = Vec::with_capacity(len);
                for idx in 0..len {
                    let r_ij = st.next_below_u64(params.q) as i128;
                    let k_ij = st.next_below_u128(params.k_q_max) as i128;
                    r_pair[p_idx][idx] = r_ij;
                    pv.push(r_ij + k_ij * q);
                }
                pv
            } else {
                vec![0i128; len]
            };
            mask_u = mask_u.add(&self.pair_value(i, j, &pad_vals));
        }

        // Open U_hat = u_off + sum (r_{ij} + k_{ij} Q) to pair {0, 1} (d = 2).
        let u_hat = u_off.add(&mask_u);
        let (up_open, uq_open) = self.open_to_pair(2, &u_hat, "pre_open_mod_q_mask")?;
        let r01_vals: Vec<i128> = if self.id == 0 || self.id == 1 {
            (0..len)
                .map(|idx| {
                    let z_open = crt_centered(up_open[idx], uq_open[idx], pinv).rem_euclid(q);
                    (z_open - r_pair[0][idx]).rem_euclid(q)
                })
                .collect()
        } else {
            vec![0i128; len]
        };

        // Exact integer [Z] = [R_01] - [r_12] - [r_20] + 2*Q = [x + q_wrap * Q] with q_wrap in {0, 1, 2}.
        let sh_z = self
            .pair_value(0, 1, &r01_vals)
            .sub(&self.pair_value(1, 2, &r_pair[1]))
            .sub(&self.pair_value(0, 2, &r_pair[2]));
        let sh_z = self.add_public_const(&sh_z, 2 * q);

        // Dealer-free wrap extraction: scale Z into 8 * (q_wrap + x/Q) + 2, truncate at s_w, then exact_div8.
        let s_w = params.wrap_shift();
        let vb_w = s_w + 5;
        let m_inv = ((1u128 << s_w) / (params.q as u128)) as i128;
        if m_inv < 50 {
            return Err(ThresholdDecryptError::InvalidParams("Q too large for wrap extraction"));
        }
        let sh_z_scaled = self.add_public_const(&sh_z.scale_int(8 * m_inv), 2i128 << s_w);
        let sh_yw = self.trunc_rns_ext2(&sh_z_scaled, vb_w, s_w, 0)?;
        let sh_qwrap = self.exact_div8_ext2(&sh_yw, 1, "wrap_div8")?;
        let sh_x = sh_z.sub(&sh_qwrap.scale_int(q));

        // Stage 2A: Dealer-free wrap-free rns_trunc at s' = delta_bits - 3
        let trunc_shift = params.delta_bits - 3;
        let sh_t = self.trunc_rns_ext2(&sh_x, params.value_bits, trunc_shift, 1)?;

        // Stage 2B: Exact 3-bit carry extraction on [v] = [t] + adj (2 for quarter-Delta offset, 4 for full-Delta offset)
        let (v_adj, bias_sub) = if quarter_offset {
            (2i128, -(params.m_bias as i128))
        } else {
            (4i128, -(params.m_bias as i128 + 1))
        };
        let sh_v = self.add_public_const(&sh_t, v_adj);
        let sh_m_shifted = self.exact_div8_ext2(&sh_v, 2, "round_div8")?;
        let sh_m = self.add_public_const(&sh_m_shifted, bias_sub);

        // Stage 3: check the last carry-extraction openings before `[m]` leaves this function.
        self.verify_all_pending_macs("pre_open_mpc_round")?;
        Ok(sh_m)
    }

    /// Round each custodian's private additive mod-`Q` phase share `u_local` (`sum u_p mod Q = Delta*m + e + offset`)
    /// directly into fresh, MAC-verified additive `Fp61` shares of `m` without opening `m` or any LWE noise.
    pub fn round_additive_shares(
        &mut self,
        params: &ThresholdDecryptParams,
        u_local: &[u64],
        quarter_offset: bool,
    ) -> Result<Vec<u64>, ThresholdDecryptError> {
        let out = self.round_additive_chunks(params, u_local, quarter_offset);
        if let Err(why) = &out {
            self.mesh.abort_peers(why);
        }
        out
    }

    fn round_additive_chunks(
        &mut self,
        params: &ThresholdDecryptParams,
        u_local: &[u64],
        quarter_offset: bool,
    ) -> Result<Vec<u64>, ThresholdDecryptError> {
        const ROUND_CHUNK: usize = 8192;
        let mut out = Vec::with_capacity(u_local.len());
        let me = self.id;
        let (nx, pv) = ((me + 1) % 3, (me + 2) % 3);
        for chunk in u_local.chunks(ROUND_CHUNK) {
            let u_sum = self.share_additive_input(chunk, params.q)?;
            let sh_m = self.mpc_round_authenticated_phase(params, &u_sum, quarter_offset)?;
            // Zero-sum Fp61 re-randomization so each party's output share is uniform in Fp61.
            let refresh_call = self.next_call();
            let mut st_nx = XofStream::new(&self.pair_seeds[nx], b"round-out-zero", &call_nonce(&self.session_nonce, refresh_call, me, nx));
            let mut st_pv = XofStream::new(&self.pair_seeds[pv], b"round-out-zero", &call_nonce(&self.session_nonce, refresh_call, pv, me));
            for &v in &sh_m.vp {
                let z = fp61_sub(st_nx.next_fp61(), st_pv.next_fp61());
                out.push(fp61_add(v, z));
            }
        }
        Ok(out)
    }

    fn round_hints(
        &mut self,
        params: &ThresholdDecryptParams,
        key: &BonsaiHintCustodianKey,
        y_pub: &[i64],
        a_pub: &[i64],
        m_rows: usize,
    ) -> Result<ThresholdDecryptResult, ThresholdDecryptError> {
        if self.lease.is_none() { return Err(ThresholdDecryptError::SessionUnavailable); }
        let len = y_pub.len();
        if key.id != self.id || m_rows == 0 || m_rows.checked_mul(key.n_out) != Some(len)
            || m_rows.checked_mul(key.d_lwe) != Some(a_pub.len())
            || a_pub.iter().chain(y_pub).any(|v| v.unsigned_abs() > params.h) {
            return Err(ThresholdDecryptError::DimensionMismatch);
        }

        // Bonsai hint partials H_{id, peer} = center_Q(A * U_{id, peer}) for this custodian's two pairs.
        let mut hints: [Option<Vec<i64>>; 3] = [None, None, None];
        for peer in (0..3).filter(|&peer| peer != self.id) {
            hints[peer] = Some(key.hint_partial_pair(peer, a_pub, m_rows, params)?);
        }
        // A slow or dropped peer during local hint computation is still a transient reservation failure.
        // Only after every custodian is ready does durable key-use commitment precede the first MPC output.
        if !self.mesh.broadcast_ok(true)? {
            return Err(ThresholdDecryptError::PeerAborted { stage: "pre_hint_ready" });
        }
        self.lease.as_mut().ok_or(ThresholdDecryptError::SessionUnavailable)?.commit()?;
        let mut plaintexts = Vec::with_capacity(len);
        for start in (0..len).step_by(ROUND_BATCH_ENTRIES) {
            let batch = start..(start + ROUND_BATCH_ENTRIES).min(len);
            let partials = std::array::from_fn(|peer| hints[peer].as_deref().map(|h| &h[batch.clone()]));
            plaintexts.extend(self.round_hint_batch(params, &y_pub[batch], partials)?);
        }
        Ok(ThresholdDecryptResult {
            plaintexts,
            mac_checked_openings: self.mac_checked_openings,
            rns_trunc_privacy_log2: params.networked_trunc_privacy_log2(),
        })
    }

    /// One batch of [`Self::round_hints`] given this custodian's hint partials by peer. Every opening
    /// is MAC-checked before the batch's plaintexts return.
    fn round_hint_batch(
        &mut self,
        params: &ThresholdDecryptParams,
        y_pub: &[i64],
        partials: [Option<&[i64]>; 3],
    ) -> Result<Vec<i64>, ThresholdDecryptError> {
        let len = y_pub.len();
        let offset = params.offset() as i128;
        let pinv = p61_inv_mod_m61();

        // Stage 1: Pair-authenticated Bonsai hint partials H_{ij} = center_Q(A * U_{ij})
        let y_off: Vec<i128> = y_pub.iter().map(|&y| y as i128 + offset).collect();
        let mut u_off = self.pair_value(0, 1, &y_off);
        for &(i, j) in &[(0usize, 1usize), (1, 2), (0, 2)] {
            #[cfg_attr(not(any(test, feature = "fault-injection")), allow(unused_mut))]
            let mut h_vals = if self.id == i || self.id == j {
                let peer = if self.id == i { j } else { i };
                let partial = partials[peer].ok_or(ThresholdDecryptError::DimensionMismatch)?;
                partial.iter().map(|&v| v as i128).collect::<Vec<_>>()
            } else {
                vec![0i128; len]
            };
            #[cfg(any(test, feature = "fault-injection"))]
            if let Some(NetworkedTamper::CorruptHintShare { index, delta_q }) = self.tamper {
                if (self.id == i || self.id == j) && index < len {
                    let peer = if self.id == i { j } else { i };
                    if peer == (self.id + 1) % 3 {
                        h_vals[index] += delta_q as i128;
                    }
                }
            }
            u_off = u_off.sub(&self.pair_value(i, j, &h_vals));
        }

        #[cfg(any(test, feature = "fault-injection"))]
        match self.tamper {
            Some(NetworkedTamper::PlanePZeroDivisor { index, delta_p }) if index < len => {
                u_off.vp[index] = fp61_add(u_off.vp[index], delta_p % P61);
            }
            Some(NetworkedTamper::PlaneQZeroDivisor { index, delta_m }) if index < len => {
                u_off.vq[index] = m61_add(u_off.vq[index], delta_m % M61);
            }
            _ => {}
        }

        let sh_m = self.mpc_round_authenticated_phase(params, &u_off, false)?;

        // Stage 4: Open [m] across all 3 custodians + final Ext2 MAC check!
        #[allow(unused_mut)]
        let mut sh_m_open = sh_m;
        #[cfg(any(test, feature = "fault-injection"))]
        if let Some(NetworkedTamper::CorruptFinalPlaintextShare { index, delta }) = self.tamper {
            if index < len {
                sh_m_open.vp[index] = fp61_add(sh_m_open.vp[index], delta % P61);
                sh_m_open.vq[index] = m61_add(sh_m_open.vq[index], delta % M61);
            }
        }
        let (mp_open, mq_open) = self.open_to_all(0, &sh_m_open, "final_plaintext_open")?;
        self.verify_all_pending_macs("final_plaintext_open")?;

        Ok((0..len).map(|i| crt_centered(mp_open[i], mq_open[i], pinv) as i64).collect())
    }

    /// Deliver the verified plaintext (or explicit abort status) to the client over its link.
    pub fn send_client_result(
        &mut self,
        res: &Result<ThresholdDecryptResult, ThresholdDecryptError>,
    ) -> Result<(), ThresholdDecryptError> {
        let pid = std::process::id();
        let mut msg = Vec::new();
        msg.extend_from_slice(&pid.to_le_bytes());
        match res {
            Ok(r) => {
                msg.push(1u8);
                msg.extend_from_slice(&(r.mac_checked_openings as u64).to_le_bytes());
                msg.extend_from_slice(&(r.plaintexts.len() as u64).to_le_bytes());
                for &v in &r.plaintexts {
                    msg.extend_from_slice(&v.to_le_bytes());
                }
            }
            Err(e) => return self.mesh.client.send_abort(e),
        }
        self.mesh.client.send(&msg)
    }
}

/// Client-side collector for 3-process networked threshold decryption over the three client links.
/// Returns `(plaintexts, custodian_pids, min_mac_checked_openings)` iff ALL three custodian
/// processes report `OK` with bit-identical plaintexts.
pub fn client_collect_threshold_decrypt(
    links: &mut [ThresholdLink; 3],
    expected_len: usize,
) -> Result<(Vec<i64>, [u32; 3], usize), ThresholdDecryptError> {
    let mut pids = [0u32; 3];
    let mut results: [Option<Vec<i64>>; 3] = [None, None, None];
    let mut min_checks = usize::MAX;
    let mut aborts = Vec::new();

    for id in 0..3 {
        let msg = links[id].recv()?;
        if msg.len() < 5 {
            return Err(ThresholdDecryptError::Transport("truncated client reply".into()));
        }
        pids[id] = u32::from_le_bytes(msg[0..4].try_into().unwrap());
        if msg[4] == 0u8 {
            aborts.push(ThresholdDecryptError::from_wire(&msg[5..])?);
        } else if msg[4] == 1 {
            if msg.len() < 21 {
                return Err(ThresholdDecryptError::Transport("truncated ok client reply".into()));
            }
            let checks = u64::from_le_bytes(msg[5..13].try_into().unwrap()) as usize;
            let n = u64::from_le_bytes(msg[13..21].try_into().unwrap()) as usize;
            if n != expected_len || n.checked_mul(8).and_then(|v| v.checked_add(21)) != Some(msg.len()) {
                return Err(ThresholdDecryptError::DimensionMismatch);
            }
            let pts: Vec<i64> = msg[21..]
                .chunks_exact(8)
                .map(|c| i64::from_le_bytes(c.try_into().unwrap()))
                .collect();
            min_checks = min_checks.min(checks);
            results[id] = Some(pts);
        } else { return Err(ThresholdDecryptError::Transport("unknown reply tag".into())); }
    }

    if !aborts.is_empty() {
        let index = aborts.iter().position(|e| !matches!(e, ThresholdDecryptError::PeerAborted { .. } | ThresholdDecryptError::Transport(_))).unwrap_or(0);
        return Err(aborts.swap_remove(index));
    }

    let p0 = results[0].take().unwrap();
    let p1 = results[1].take().unwrap();
    let p2 = results[2].take().unwrap();
    if p0 != p1 || p0 != p2 {
        return Err(ThresholdDecryptError::EquivocationDetected { stage: "client_collect" });
    }
    Ok((p0, pids, min_checks))
}

/// Run real 3-role networked zero-dealer `Ext2(p61) x Ext2(m61)` smudging-free MPC rounding
/// ([`NetworkedExt2Custodian`], `ePrint 2025/1781`) over `UnixStream::pair()` sockets, turning
/// three custodians' additive mod-`Q` phase shares (`u_shares[p]`, with custodian 0's share shifted
/// by `jr.offset()` when `quarter_offset == true` or `params.offset()` when `false`) into
/// MAC-verified additive `Fp61` shares of the exact rounded integer message `m`.
///
/// No custodian ever learns another party's share, the global MAC key, or any raw LWE noise.
pub fn networked_round_phase_shares_3pc(
    params: &ThresholdDecryptParams,
    u_shares: [&[u64]; 3],
    quarter_offset: bool,
    session_nonce: &Digest,
) -> Result<Vec<[u64; 3]>, ThresholdDecryptError> {
    const MIN_GROUP_LEN: usize = 8192;
    let len = u_shares[0].len();
    if u_shares[1].len() != len || u_shares[2].len() != len {
        return Err(ThresholdDecryptError::DimensionMismatch);
    }
    if len == 0 {
        return Ok(Vec::new());
    }
    let max_groups = (crate::par::num_threads() / 3).clamp(1, 8);
    let n_groups = if len <= MIN_GROUP_LEN {
        1
    } else {
        max_groups.min(len.div_ceil(MIN_GROUP_LEN))
    };
    let slice_len = len.div_ceil(n_groups);
    let mut group_meshes = Vec::with_capacity(n_groups);
    let mut group_clients = Vec::with_capacity(n_groups);
    for g in 0..n_groups {
        let start = g * slice_len;
        if start >= len {
            break;
        }
        let end = (start + slice_len).min(len);
        let group_nonce = if n_groups == 1 {
            *session_nonce
        } else {
            let mut h = Ts::new(ds::NOISE);
            h.absorb(session_nonce)
                .absorb(b"net3pc/group")
                .absorb_u64(g as u64)
                .absorb_u64(n_groups as u64);
            h.digest()
        };
        let (meshes, clients) = ThresholdMesh::local_three()?;
        group_meshes.push((start, end, group_nonce, meshes));
        group_clients.push(clients);
    }
    let group_results: Vec<[Result<Vec<u64>, ThresholdDecryptError>; 3]> = std::thread::scope(|scope| {
        let mut group_handles = Vec::with_capacity(group_meshes.len());
        for (start, end, group_nonce, meshes) in group_meshes {
            let mut handles = Vec::with_capacity(3);
            for (id, mut mesh) in meshes.into_iter().enumerate() {
                let my_u = &u_shares[id][start..end];
                handles.push(scope.spawn(move || -> Result<Vec<u64>, ThresholdDecryptError> {
                    let pair_seeds = mesh.establish_pair_seeds()?;
                    let mut custodian = NetworkedExt2Custodian::new_ephemeral_mesh(id, mesh, pair_seeds, &group_nonce)?;
                    custodian.round_additive_shares(params, my_u, quarter_offset)
                }));
            }
            group_handles.push(handles);
        }
        group_handles
            .into_iter()
            .map(|handles| {
                let mut it = handles.into_iter().map(|h| {
                    h.join().unwrap_or_else(|_| Err(ThresholdDecryptError::Transport("custodian thread panicked".into())))
                });
                [it.next().unwrap(), it.next().unwrap(), it.next().unwrap()]
            })
            .collect()
    });
    drop(group_clients);
    let mut out = Vec::with_capacity(len);
    for [r0, r1, r2] in group_results {
        let (s0, s1, s2) = (r0?, r1?, r2?);
        for i in 0..s0.len() {
            out.push([s0[i], s1[i], s2[i]]);
        }
    }
    Ok(out)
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
    fn pre_hint_transport_failure_and_restart_release_but_commitment_retires() {
        let state = std::env::temp_dir().join(format!("q5-two-phase-lease-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&state);
        std::fs::create_dir(&state).unwrap();
        let pair = [[0u8; 32], [7u8; 32], [8u8; 32]];
        let journal = SessionLease::key_dir(&state, 0, &pair);
        let burned = |nonce: &Digest| journal.join(nonce.iter().map(|b| format!("{b:02x}")).collect::<String>());

        // A real pre-keyed peer transport failure drops an uncommitted lease and permits a fresh nonce.
        let (mut meshes, _clients) = ThresholdMesh::local_three().unwrap();
        let mut mesh = meshes.remove(0);
        mesh.peers[1] = None;
        let failed = NetworkedExt2Custodian::new(0, mesh, pair, &[1u8; 32], &state);
        assert!(matches!(failed, Err(ThresholdDecryptError::Transport(_))));
        assert!(burned(&[1u8; 32]).exists(), "the failed nonce stays burned");
        assert!(!journal.join("in-flight").exists());
        assert!(!journal.join("key-used").exists());

        // Process death before commitment is recoverable at startup; the nonce is still not reusable.
        std::mem::forget(SessionLease::reserve(&state, 0, &pair, &[2u8; 32]).unwrap());
        assert!(journal.join("in-flight").exists());
        SessionLease::recover_pre_hint(&state, 0, &pair).unwrap();
        assert!(!journal.join("in-flight").exists());
        assert!(burned(&[2u8; 32]).exists());
        SessionLease::reserve(&state, 0, &pair, &[3u8; 32]).unwrap().finish().unwrap();

        // Once the synced key-use marker exists, an abort stays retired across the same recovery path.
        let mut committed = SessionLease::reserve(&state, 0, &pair, &[4u8; 32]).unwrap();
        committed.commit().unwrap();
        drop(committed);
        assert!(journal.join("in-flight").exists() && journal.join("key-used").exists());
        SessionLease::recover_pre_hint(&state, 0, &pair).unwrap();
        assert!(journal.join("in-flight").exists());
        assert!(matches!(SessionLease::reserve(&state, 0, &pair, &[5u8; 32]), Err(ThresholdDecryptError::SessionUnavailable)));
        let _ = std::fs::remove_dir_all(&state);
    }

    #[test]
    fn pair_hints_cancel_the_coheld_ciphertext_mask() {
        use crate::{bonsai_ternary_pouw::D_LWE5, coheld5::{fp, zq}};
        let seeds = [[1; 32], [2; 32], [3; 32]];
        let ctx = fp::BatchCtx { key_id: [17; 32], seed_a: [8; 32], batch: 1, t: 1 };
        let params = ThresholdDecryptParams::q5(18, 500_000).unwrap();
        let w = IntWeight::from_integers(1, 1, vec![3]).unwrap();
        let a = crate::bonsai_ternary_pouw::expand_a5(&ctx.seed_a, ctx.batch, 1);
        assert_eq!(a.len(), D_LWE5);
        let centered: Vec<_> = a.iter().copied().map(zq::center).collect();
        let mut correction = 0i128;
        let mut body = 0;
        for id in 0..3 {
            let next = fp::next(id);
            let prev = fp::prev(id);
            let mut local = [[0; 32]; 3];
            local[next] = seeds[prev];
            local[prev] = seeds[next];
            let secret = fp::key_share(&fp::key_component(&local[next], id, &ctx.key_id, 1),
                &fp::key_component(&local[prev], id, &ctx.key_id, 1));
            let share = fp::body_share(id, &ctx, &a, &secret, 1, 1 << 18, &[5 * u64::from(id == 0)], [&[0]; 2], [&[0]; 2]);
            body = zq::add(body, share.body[0]);
            let hints = BonsaiHintCustodianKey::from_coheld_weight(id, ctx.key_id, &w, local).unwrap();
            correction += hints.hint_partial_pair(next, &centered, 1, &params).unwrap()[0] as i128;
        }
        assert_eq!((3 * body as i128 - correction).rem_euclid(Q5 as i128), 15 << 18);
    }

    #[test]
    fn networked_opening_privacy_and_wire_authentication() {
        assert_eq!(ThresholdDecryptParams::q5(18, 500_000).unwrap().networked_trunc_privacy_log2(), -67);
        assert_eq!(ThresholdDecryptParams::pt6().networked_trunc_privacy_log2(), -60);
        let (a, b) = UnixStream::pair().unwrap();
        let (mut sender, mut receiver) = (ThresholdLink::new(a), ThresholdLink::new(b));
        let cipher = || PeerCipher::for_session(None, &[3; 32], &[5; 32], 0, 1);
        sender.tx = Some(cipher());
        receiver.rx = Some(cipher());
        let encoded = sender.encode(vec![7]).unwrap();
        write_framed(&mut sender.stream, &encoded).unwrap();
        assert_eq!(receiver.recv().unwrap(), [7]);
        write_framed(&mut sender.stream, &encoded).unwrap();
        assert!(matches!(receiver.recv(), Err(ThresholdDecryptError::Transport(_))));
        // An oversized length prefix is refused before the body is allocated or read.
        write_framed(&mut sender.stream, &vec![0; MAX_HANDSHAKE_FRAME_BYTES + FRAME_TAG_BYTES + 1]).unwrap();
        assert!(matches!(receiver.recv_bounded(MAX_HANDSHAKE_FRAME_BYTES), Err(ThresholdDecryptError::Transport(m)) if m.contains("exceeds cap")));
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
                .threshold_decrypt_3pc_core(&y_pub, &a_pub, m_rows, &nonce, None)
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

            // MPC rounding recovers the exact integer plaintext.
            let mut nonce = [0u8; 32];
            nonce[..8].copy_from_slice(&trial.to_le_bytes());
            let res = cluster
                .threshold_decrypt_3pc_core(&y_pub, &a_pub, m_rows, &nonce, None)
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
                .threshold_decrypt_3pc_core(&y_pub, &a_pub, m_rows, &nonce, None)
                .unwrap()
                .plaintexts,
            messages
        );

        // 1. Corrupt custodian partial decryption H_{ij} (both value-holder and MAC-partner, all 3 parties,
        //    including small +1 and reaction-oracle +Delta/2 shifts) -> MUST abort BEFORE plaintext open!
        for party in 0..3 {
            for delta_q in [1i64, -1, (params.delta() / 2) as i64] {
                let err = cluster
                    .threshold_decrypt_3pc_core(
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
            .threshold_decrypt_3pc_core(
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
            .threshold_decrypt_3pc_core(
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
            .threshold_decrypt_3pc_core(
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
            .threshold_decrypt_3pc_core(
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
            .threshold_decrypt_3pc_core(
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
        let bound = cluster.q5_settlement_context(&ctx, t_tok, &a_pub).unwrap();
        let settled = settle_q5_lift(&bc, &iw, &y_enc, &z_wrap, t_tok, bound.digest()).expect("settles");
        let st = *settled.statement();

        // Honest settled decrypt consumes settled.value() and recovers exact messages!
        let nonce = [0x55u8; 32];
        let res = cluster
            .threshold_decrypt_settled_q5(&settled, &st.a_digest, &st.w_digest, &bound, &a_pub, &nonce)
            .expect("settled threshold decrypt succeeds");
        assert_eq!(res.plaintexts, messages);

        let mut changed_mask = a_pub.clone();
        changed_mask[0] += 1;
        let mut other_keys = test_pair_seeds();
        other_keys[1][0] ^= 1;
        let other = SmudgingFreeCustodianCluster::setup(params, d_lwe, n, other_keys).unwrap();
        for (engine, mask) in [(&cluster, &changed_mask), (&other, &a_pub)] {
            assert_eq!(engine.threshold_decrypt_settled_q5(
                &settled, &st.a_digest, &st.w_digest, &bound, mask, &nonce,
            ), Err(ThresholdDecryptError::SettledStatementMismatch));
        }
        assert_eq!(cluster.threshold_decrypt_settled_q5(
            &settled, &st.a_digest, &st.w_digest, &bound, &a_pub, &nonce,
        ).unwrap().plaintexts, messages);
        assert_ne!(SmudgingFreeCustodianCluster::fresh_run_seed(bound.digest(), &nonce).unwrap(),
                   SmudgingFreeCustodianCluster::fresh_run_seed(bound.digest(), &nonce).unwrap());
        assert!(cluster.q5_settlement_context(&ctx, usize::MAX, &a_pub).is_err());
        let changed = cluster.q5_settlement_context(&ctx, t_tok, &changed_mask).unwrap();
        let resettled = settle_q5_lift(&bc, &iw, &y_enc, &z_wrap, t_tok, changed.digest()).unwrap();
        assert_eq!(cluster.threshold_decrypt_settled_q5(
            &resettled, &st.a_digest, &st.w_digest, &bound, &changed_mask, &nonce,
        ), Err(ThresholdDecryptError::SettledStatementMismatch));
        changed_mask[0] = i64::MIN;
        assert!(cluster.q5_settlement_context(&ctx, t_tok, &changed_mask).is_err());

        // Wrong a_digest, w_digest, or context MUST fail closed!
        let mut bad_a = st.a_digest;
        bad_a[0] ^= 1;
        assert_eq!(
            cluster
                .threshold_decrypt_settled_q5(&settled, &bad_a, &st.w_digest, &bound, &a_pub, &nonce)
                .unwrap_err(),
            ThresholdDecryptError::SettledStatementMismatch
        );
        let mut bad_w = st.w_digest;
        bad_w[0] ^= 1;
        assert_eq!(
            cluster
                .threshold_decrypt_settled_q5(&settled, &st.a_digest, &bad_w, &bound, &a_pub, &nonce)
                .unwrap_err(),
            ThresholdDecryptError::SettledStatementMismatch
        );
        let mut bad_ctx = ctx;
        bad_ctx[0] ^= 1;
        let bad_ctx = cluster.q5_settlement_context(&bad_ctx, t_tok, &a_pub).unwrap();
        assert_eq!(
            cluster
                .threshold_decrypt_settled_q5(&settled, &st.a_digest, &st.w_digest, &bad_ctx, &a_pub, &nonce)
                .unwrap_err(),
            ThresholdDecryptError::SettledStatementMismatch
        );
    }

    // -----------------------------------------------------------------------------------------
    // Real 3-Process OS-Socket Networked Ext2 Bonsai Hint (U_p = S_p * W) Threshold Decrypt Tests
    // -----------------------------------------------------------------------------------------

    /// Deterministic public Bonsai ternary `IntWeight` fixture (`k = 128`, `n = 8`, `lq = 4`).
    fn test_bonsai_weight() -> IntWeight {
        let (k, n) = (128usize, 8usize);
        let mut rng = 0xB045_A127_5120_1740u64;
        let codes_nk: Vec<i8> = (0..n * k).map(|_| (splitmix(&mut rng) % 3) as i8 - 1).collect();
        let scales: Vec<f32> = (0..n).map(|c| 0.5 + 0.1 * (c as f32)).collect();
        IntWeight::from_ternary("bonsai_thresh_hint_w", &codes_nk, &scales, n, k, 4)
    }

    /// Child OS-process entry point invoked by the real 3-process socket tests below.
    /// Each child runs in its own OS process with ONLY its two peer-established pair seeds and its
    /// own offline Bonsai weight hints `U_{id, peer} = S_{id, peer} * W`.
    #[test]
    #[ignore]
    fn custodian_worker_entry() {
        use crate::bonsai_ternary_pouw::settle_q5_lift;

        let id: usize = std::env::var("THRESH_CUSTODIAN_ID")
            .expect("THRESH_CUSTODIAN_ID")
            .parse()
            .unwrap();
        let dir = std::path::PathBuf::from(std::env::var("THRESH_SOCK_DIR").expect("THRESH_SOCK_DIR"));
        let tamper = std::env::var("THRESH_TAMPER")
            .ok()
            .and_then(|s| parse_networked_tamper(&s));

        let mut mesh = ThresholdMesh::connect(id, &dir).expect("custodian mesh connect");

        // Receive public job header from client:
        //   q(8) || delta_bits(4) || m_bias(8) || d_lwe(8) || m_rows(8) || use_settled(1)
        //   || key_id(32) || job_id(32) || session_nonce(32)
        //   || a_pub(8 * m_rows * d_lwe) || y_pub(8 * m_rows * n)
        //   || [if use_settled: bc(8 * m_rows * k) || z_wrap(8 * m_rows * n)]
        let cfg = mesh.client.recv().expect("custodian recv cfg");
        let mut pos = 0usize;
        let read_u64 = |b: &[u8], p: &mut usize| -> u64 {
            let v = u64::from_le_bytes(b[*p..*p + 8].try_into().unwrap());
            *p += 8;
            v
        };
        let read_u32 = |b: &[u8], p: &mut usize| -> u32 {
            let v = u32::from_le_bytes(b[*p..*p + 4].try_into().unwrap());
            *p += 4;
            v
        };
        let read_32 = |b: &[u8], p: &mut usize| -> [u8; 32] {
            let v: [u8; 32] = b[*p..*p + 32].try_into().unwrap();
            *p += 32;
            v
        };

        let q = read_u64(&cfg, &mut pos);
        let delta_bits = read_u32(&cfg, &mut pos);
        let m_bias = read_u64(&cfg, &mut pos);
        let d_lwe = read_u64(&cfg, &mut pos) as usize;
        let m_rows = read_u64(&cfg, &mut pos) as usize;
        let use_settled = cfg[pos] != 0;
        pos += 1;
        let key_id = read_32(&cfg, &mut pos);
        let job_id = read_32(&cfg, &mut pos);
        let session_nonce = read_32(&cfg, &mut pos);

        // Receive ONLY this custodian's 2 pairwise seeds from the peer mesh (no central dealer!).
        let pair_seeds = mesh.establish_pair_seeds().expect("establish pair seeds");

        // Setup local offline Bonsai hints U_{id, peer} = S_{id, peer} * W in this process.
        let w = test_bonsai_weight();
        let params = ThresholdDecryptParams::new(q, delta_bits, m_bias).expect("valid params");
        let key = BonsaiHintCustodianKey::setup_from_weight(id, key_id, d_lwe, &w, pair_seeds)
            .expect("setup hints");

        // Send this custodian's pair secret S_{id, next} (ONLY to test harness client during test fixture
        // encryption so the test client can encrypt a real ciphertext B = A * sum S_{ij} + Delta X + E).
        let next_peer = (id + 1) % 3;
        let s_pair_next = derive_bonsai_pair_secret(&pair_seeds[next_peer], id, next_peer, &key_id, d_lwe, w.k);
        let s_bytes: Vec<u8> = s_pair_next.iter().map(|&v| v as u8).collect();
        mesh.client.send(&s_bytes).expect("send test keygen share");

        // Receive ciphertext payload from client after encryption + mining.
        let ct_msg = mesh.client.recv().expect("recv ciphertext payload");
        let mut cpos = 0usize;
        let read_i64s = |b: &[u8], p: &mut usize, cnt: usize| -> Vec<i64> {
            let out: Vec<i64> = b[*p..*p + 8 * cnt]
                .chunks_exact(8)
                .map(|c| i64::from_le_bytes(c.try_into().unwrap()))
                .collect();
            *p += 8 * cnt;
            out
        };
        let a_pub = read_i64s(&ct_msg, &mut cpos, m_rows * d_lwe);
        let y_pub = read_i64s(&ct_msg, &mut cpos, m_rows * w.n);

        let mut custodian = NetworkedExt2Custodian::new(id, mesh, pair_seeds, &session_nonce, &dir)
            .expect("init networked custodian");
        custodian.tamper = tamper;

        let res = if use_settled {
            let bc = read_i64s(&ct_msg, &mut cpos, m_rows * w.k);
            let z_wrap: Vec<i32> = ct_msg[cpos..cpos + 4 * m_rows * w.n]
                .chunks_exact(4)
                .map(|c| i32::from_le_bytes(c.try_into().unwrap()))
                .collect();
            cpos += 4 * m_rows * w.n;
            assert_eq!(cpos, ct_msg.len(), "unexpected trailing bytes in settled ct payload");
            let ctx = key.q5_settlement_context(&params, &job_id, m_rows, &a_pub).expect("q5 ctx");
            let settled = settle_q5_lift(&bc, &w, &y_pub, &z_wrap, m_rows, ctx.digest())
                .expect("custodian verifies Q5 lift settlement");
            let st = *settled.statement();
            custodian.decrypt_settled_q5_hints(&params, &key, &settled, &st.a_digest, &st.w_digest, &ctx, &a_pub)
        } else {
            let r = custodian.round_hints(&params, &key, &y_pub, &a_pub, m_rows);
            custodian.end_session(r)
        };
        custodian.send_client_result(&res).expect("send client result");
    }

    /// Spawn 3 real separate OS custodian processes over `UnixStream` sockets, encrypt a real
    /// activation matrix `X` under `B = A * S + Delta * X + E mod Q`, evaluate the Bonsai weight
    /// product `Y = B * W mod Q` (+ `settle_q5_lift` when `use_settled = true`), and execute the
    /// 3-process networked `Ext2` smudging-free MPC-rounded decryption directly over `U_p = S_p * W`.
    fn run_real_3proc_hint_decrypt(
        tag: &str,
        params: ThresholdDecryptParams,
        use_settled: bool,
        tamper_party: Option<(usize, &str)>,
    ) -> (
        Result<(Vec<i64>, [u32; 3], usize), ThresholdDecryptError>,
        Vec<i64>,
    ) {
        use crate::bonsai_ternary_pouw::lift_quotient;
        use std::process::Command;

        let w = test_bonsai_weight();
        let (m_rows, d_lwe, k, n) = (4usize, 16usize, w.k, w.n);
        let _ = tag;
        let rnd = os_random_32().unwrap();
        let base_tmp = if std::path::Path::new("/tmp").is_dir() {
            std::path::PathBuf::from("/tmp")
        } else {
            std::env::temp_dir()
        };
        let dir = base_tmp.join(format!(
            "td-{}-{:02x}{:02x}{:02x}{:02x}{:02x}{:02x}",
            std::process::id(),
            rnd[0],
            rnd[1],
            rnd[2],
            rnd[3],
            rnd[4],
            rnd[5]
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create sock dir");

        let client_listener = UnixListener::bind(dir.join("client.sock")).expect("bind client.sock");
        let exe = std::env::current_exe().expect("current_exe");

        let mut children: Vec<std::process::Child> = Vec::with_capacity(3);
        for id in 0..3 {
            let mut cmd = Command::new(&exe);
            cmd.args(["--exact", "threshold_decrypt::tests::custodian_worker_entry", "--ignored"])
                .env("THRESH_CUSTODIAN_ID", id.to_string())
                .env("THRESH_SOCK_DIR", &dir);
            if let Some((tp, spec)) = tamper_party {
                if tp == id {
                    cmd.env("THRESH_TAMPER", spec);
                }
            }
            children.push(cmd.spawn().expect("spawn custodian process"));
        }

        let mut links_opt: [Option<ThresholdLink>; 3] = [None, None, None];
        for _ in 0..3 {
            let (s, _) = client_listener.accept().expect("accept custodian");
            let mut lk = ThresholdLink::new(s);
            let hello = lk.recv().expect("custodian hello");
            assert_eq!(hello.len(), 1);
            links_opt[hello[0] as usize] = Some(lk);
        }
        let mut links: [ThresholdLink; 3] = [
            links_opt[0].take().unwrap(),
            links_opt[1].take().unwrap(),
            links_opt[2].take().unwrap(),
        ];

        let key_id = [0x42u8; 32];
        let job_id = [0x77u8; 32];
        let session_nonce = [0xA5u8; 32];
        let mut cfg = Vec::new();
        cfg.extend_from_slice(&params.q.to_le_bytes());
        cfg.extend_from_slice(&params.delta_bits.to_le_bytes());
        cfg.extend_from_slice(&params.m_bias.to_le_bytes());
        cfg.extend_from_slice(&(d_lwe as u64).to_le_bytes());
        cfg.extend_from_slice(&(m_rows as u64).to_le_bytes());
        cfg.push(u8::from(use_settled));
        cfg.extend_from_slice(&key_id);
        cfg.extend_from_slice(&job_id);
        cfg.extend_from_slice(&session_nonce);
        for lk in &mut links {
            lk.send(&cfg).expect("send cfg");
        }

        // Collect the 3 pair secret matrices S_01, S_12, S_20 strictly to construct the test LWE ciphertext B.
        let mut s_tot = vec![0i64; d_lwe * k];
        for lk in &mut links {
            let sb = lk.recv().expect("recv pair secret for test fixture");
            assert_eq!(sb.len(), d_lwe * k);
            for (dst, &b) in s_tot.iter_mut().zip(&sb) {
                *dst += (b as i8) as i64;
            }
        }

        // Sample activations X (m_rows x k), public A (m_rows x d_lwe), and short LWE noise E (m_rows x k).
        let mut rng = 0xD00D_CAFE_5120_1781u64;
        let q = params.q as i128;
        let h = params.h as i128;
        let delta = params.delta() as i128;

        let x_act: Vec<i64> = (0..m_rows * k)
            .map(|_| (splitmix(&mut rng) % 17) as i64 - 8)
            .collect();
        let a_pub: Vec<i64> = (0..m_rows * d_lwe)
            .map(|_| {
                let r = (splitmix(&mut rng) % params.q) as i64;
                if r > params.h as i64 { r - params.q as i64 } else { r }
            })
            .collect();
        let e_lwe: Vec<i64> = (0..m_rows * k)
            .map(|_| (splitmix(&mut rng) % 5) as i64 - 2)
            .collect();

        // Exact expected integer product M = X * W (m_rows x n) and evaluation noise E_eval = E * W.
        let mut expected_m = vec![0i64; m_rows * n];
        for row in 0..m_rows {
            for col in 0..n {
                let mut acc = 0i128;
                let mut e_acc = 0i128;
                for kk in 0..k {
                    let wv = w.w[kk * n + col] as i128;
                    acc += (x_act[row * k + kk] as i128) * wv;
                    e_acc += (e_lwe[row * k + kk] as i128) * wv;
                }
                assert!(e_acc.abs() <= params.max_exact_noise() as i128, "test noise in exact window");
                assert!(acc >= params.msg_min() as i128 && acc <= params.msg_max() as i128);
                expected_m[row * n + col] = acc as i64;
            }
        }

        // Encrypt B_c = center_Q(A * S + Delta * X + E) (m_rows x k) and evaluate miner product Y = center_Q(B_c * W).
        let mut bc = vec![0i64; m_rows * k];
        for row in 0..m_rows {
            for kk in 0..k {
                let mut dot = 0i128;
                for d in 0..d_lwe {
                    dot += (a_pub[row * d_lwe + d] as i128) * (s_tot[d * k + kk] as i128);
                }
                let mut r = (dot + delta * (x_act[row * k + kk] as i128) + (e_lwe[row * k + kk] as i128)).rem_euclid(q);
                if r > h {
                    r -= q;
                }
                bc[row * k + kk] = r as i64;
            }
        }
        let mut y_pub = vec![0i64; m_rows * n];
        for row in 0..m_rows {
            for col in 0..n {
                let mut dot = 0i128;
                for kk in 0..k {
                    dot += (bc[row * k + kk] as i128) * (w.w[kk * n + col] as i128);
                }
                let mut r = dot.rem_euclid(q);
                if r > h {
                    r -= q;
                }
                y_pub[row * n + col] = r as i64;
            }
        }

        let mut ct_msg = Vec::new();
        for &v in &a_pub {
            ct_msg.extend_from_slice(&v.to_le_bytes());
        }
        for &v in &y_pub {
            ct_msg.extend_from_slice(&v.to_le_bytes());
        }
        if use_settled {
            let z_wrap = lift_quotient(&bc, m_rows, &w, &y_pub);
            for &v in &bc {
                ct_msg.extend_from_slice(&v.to_le_bytes());
            }
            for &v in &z_wrap {
                ct_msg.extend_from_slice(&v.to_le_bytes());
            }
        }
        for lk in &mut links {
            lk.send(&ct_msg).expect("send ct payload");
        }

        let outcome = client_collect_threshold_decrypt(&mut links, m_rows * n);
        for mut ch in children {
            let status = ch.wait().expect("wait custodian child");
            assert!(status.success(), "custodian child process exited abnormally: {status}");
        }
        let _ = std::fs::remove_dir_all(&dir);
        (outcome, expected_m)
    }

    #[test]
    fn honest_3proc_hint_threshold_decrypt_exact() {
        let parent_pid = std::process::id();
        // 1. Settled Q5 Bonsai hint path (real settle_q5_lift + 3 separate OS processes over Unix sockets).
        let q5_params = ThresholdDecryptParams::q5(18, 500_000).unwrap();
        let (res_q5, exp_q5) = run_real_3proc_hint_decrypt("honest-q5", q5_params, true, None);
        let (got_q5, pids_q5, checks_q5) = res_q5.expect("honest 3-process Q5 hint threshold decrypt succeeds");
        assert_eq!(got_q5, exp_q5, "Q5 3-process hint decrypt recovers exact X * W with zero noise residual");
        assert_ne!(pids_q5[0], pids_q5[1]);
        assert_ne!(pids_q5[1], pids_q5[2]);
        assert_ne!(pids_q5[0], pids_q5[2]);
        assert!(pids_q5.iter().all(|&p| p != parent_pid), "all 3 custodians must be separate OS processes");
        assert!(checks_q5 > 0, "Ext2 MAC checks executed");

        // 2. Q_PT6 Bonsai hint path across 3 separate OS processes.
        let pt6_params = ThresholdDecryptParams::pt6();
        let (res_pt6, exp_pt6) = run_real_3proc_hint_decrypt("honest-pt6", pt6_params, false, None);
        let (got_pt6, pids_pt6, checks_pt6) = res_pt6.expect("honest 3-process Q_PT6 hint threshold decrypt succeeds");
        assert_eq!(got_pt6, exp_pt6, "Q_PT6 3-process hint decrypt recovers exact X * W with zero noise residual");
        assert_ne!(pids_pt6[0], pids_pt6[1]);
        assert_ne!(pids_pt6[1], pids_pt6[2]);
        assert_ne!(pids_pt6[0], pids_pt6[2]);
        assert!(checks_pt6 > 0);
    }

    #[test]
    fn rejects_corrupted_custodian_hint_share_before_open() {
        let params = ThresholdDecryptParams::q5(18, 500_000).unwrap();

        // 1. Corrupt Bonsai hint partial H_{id, next} = A * U_{id, next} across all 3 custodian OS processes
        //    (covering both value-holder parties 0/1 and MAC-partner party 2, including +1, -1, and +Delta/2).
        for party in 0..3 {
            for delta_q in [1i64, -1, (params.delta() / 2) as i64] {
                let spec = format!("hint:3:{delta_q}");
                let (res, _) = run_real_3proc_hint_decrypt(
                    &format!("corrupt-hint-p{party}-d{delta_q}"),
                    params,
                    true,
                    Some((party, &spec)),
                );
                // `U_hat` carries the shifted share; the check before the next opening rejects it.
                assert_eq!(
                    res.unwrap_err(),
                    ThresholdDecryptError::MacCheckFailed {
                        stage: "pre_open_trunc",
                        plane: "Ext2(p61)",
                    },
                    "corrupted Bonsai hint share by party {party} (delta {delta_q}) must abort before the next opening"
                );
            }
        }

        // 2. Single-plane zero-divisor tamper on p61 ONLY -> caught by Ext2(p61) before open!
        let (res_p, _) = run_real_3proc_hint_decrypt("zd-p61", params, true, Some((1, "p61:2:7")));
        assert_eq!(
            res_p.unwrap_err(),
            ThresholdDecryptError::MacCheckFailed {
                stage: "pre_open_trunc",
                plane: "Ext2(p61)",
            }
        );

        // 3. Single-plane zero-divisor tamper on m61 ONLY -> caught by Ext2(m61) before open!
        let (res_q, _) = run_real_3proc_hint_decrypt("zd-m61", params, true, Some((2, "m61:5:13")));
        assert_eq!(
            res_q.unwrap_err(),
            ThresholdDecryptError::MacCheckFailed {
                stage: "pre_open_trunc",
                plane: "Ext2(m61)",
            }
        );

        // 4. Corrupt Beaver dealer triple C != A * B (with consistent MACs!) -> caught by 2-probe sacrifice!
        let (res_b, _) = run_real_3proc_hint_decrypt("bad-beaver", params, true, Some((1, "beaver:1:9")));
        assert!(matches!(
            res_b.unwrap_err(),
            ThresholdDecryptError::SacrificeCheckFailed { stage: "beaver_sacrifice", .. }
        ));

        // 5. Corrupt rns_trunc masked opening xhat -> caught by the Ext2 MAC check before the next opening.
        let (res_t, _) = run_real_3proc_hint_decrypt("bad-trunc", params, true, Some((0, "trunc:1:1")));
        assert!(matches!(
            res_t.unwrap_err(),
            ThresholdDecryptError::MacCheckFailed { stage: "pre_open_beaver", .. }
        ));

        // 7. inv2 injected into a carry-extraction mask bit vector, from a separate OS process.
        for (party, spec) in [(0usize, "inv2:2:1"), (1, "inv2:1:1"), (2, "inv2:2:0")] {
            let started = Instant::now();
            let (res_i, _) = run_real_3proc_hint_decrypt("inv2", params, true, Some((party, spec)));
            assert!(
                matches!(res_i, Err(ThresholdDecryptError::MacCheckFailed { .. })),
                "{spec} at custodian {party}: {res_i:?}"
            );
            assert!(started.elapsed() < Duration::from_secs(15), "{spec}: abort took {:?}", started.elapsed());
        }

        // 6. Corrupt final plaintext share [m]_p -> caught by final Ext2 MAC check before client release!
        let (res_f, _) = run_real_3proc_hint_decrypt("bad-final", params, true, Some((1, "final:0:1")));
        assert!(matches!(
            res_f.unwrap_err(),
            ThresholdDecryptError::MacCheckFailed { stage: "final_plaintext_open", .. }
        ));
    }

    #[test]
    fn networked_round_additive_shares_rejects_active_tamper() {
        let jr = crate::subring_ct_pt::JointRoundParams::pt6();
        let params = ThresholdDecryptParams::from_joint_round(&jr).unwrap();
        let msgs = [jr.msg_min(), -777, 0, 1, 42_424, jr.msg_max()];
        let mut rng = 0x9123_4567_89ab_cdefu64;
        let mut u0 = Vec::with_capacity(msgs.len());
        let mut u1 = Vec::with_capacity(msgs.len());
        let mut u2 = Vec::with_capacity(msgs.len());
        for &m in &msgs {
            let phase = (jr.delta() as i128) * (m as i128) + 17;
            let ph_q = phase.rem_euclid(jr.q as i128) as u64;
            let s1 = splitmix(&mut rng) % jr.q;
            let s2 = splitmix(&mut rng) % jr.q;
            let s0 = ((ph_q as i128 - s1 as i128 - s2 as i128).rem_euclid(jr.q as i128)) as u64;
            u0.push(jr.offset_share0(s0));
            u1.push(s1);
            u2.push(s2);
        }
        // Honest run recovers exact additive Fp61 shares of every message.
        let nonce = [0x5au8; 32];
        let out = networked_round_phase_shares_3pc(&params, [&u0, &u1, &u2], true, &nonce).unwrap();
        for (i, &m) in msgs.iter().enumerate() {
            let rec = fp61_add(fp61_add(out[i][0], out[i][1]), out[i][2]);
            let want = if m < 0 { P61 - (-m) as u64 } else { m as u64 };
            assert_eq!(rec, want, "honest networked additive round mismatch at {i}");
        }
        // Active tamper during networked additive rounding (corrupt Beaver triple & corrupt rns_trunc opening)
        // MUST abort ALL 3 custodians before returning any Fp61 share!
        for (tamper_party, tamper) in [
            (1usize, NetworkedTamper::CorruptBeaverTriple { index: 1, delta: 9 }),
            (0usize, NetworkedTamper::CorruptRnsTruncOpening { index: 2, delta: 1 }),
        ] {
            let (meshes, _clients) = ThresholdMesh::local_three().unwrap();
            let shares = [&u0[..], &u1[..], &u2[..]];
            let results: Vec<Result<Vec<u64>, ThresholdDecryptError>> = std::thread::scope(|scope| {
                meshes
                    .into_iter()
                    .enumerate()
                    .map(|(id, mut mesh)| {
                        let my_u = shares[id];
                        scope.spawn(move || {
                            let pair_seeds = mesh.establish_pair_seeds()?;
                            let mut c = NetworkedExt2Custodian::new_ephemeral_mesh(id, mesh, pair_seeds, &nonce)?;
                            if id == tamper_party {
                                c.tamper = Some(tamper);
                            }
                            c.round_additive_shares(&params, my_u, true)
                        })
                    })
                    .collect::<Vec<_>>()
                    .into_iter()
                    .map(|h| h.join().unwrap())
                    .collect()
            });
            assert!(
                results.iter().all(Result::is_err),
                "tamper {tamper:?} must abort ALL 3 custodians before emitting any share: {results:?}"
            );
        }
    }

    /// Phase shares of six messages with noise 17 for the additive rounding path, and the messages.
    fn additive_round_fixture() -> (ThresholdDecryptParams, [Vec<u64>; 3], Vec<i64>) {
        let jr = crate::subring_ct_pt::JointRoundParams::pt6();
        let params = ThresholdDecryptParams::from_joint_round(&jr).unwrap();
        let msgs = vec![jr.msg_min(), -777, 0, 1, 42_424, jr.msg_max()];
        let mut rng = 0x1781_2025_0bad_b175u64;
        let mut shares = [Vec::new(), Vec::new(), Vec::new()];
        for &m in &msgs {
            let phase = ((jr.delta() as i128) * (m as i128) + 17).rem_euclid(jr.q as i128);
            let s1 = splitmix(&mut rng) % jr.q;
            let s2 = splitmix(&mut rng) % jr.q;
            let s0 = (phase - s1 as i128 - s2 as i128).rem_euclid(jr.q as i128) as u64;
            shares[0].push(jr.offset_share0(s0));
            shares[1].push(s1);
            shares[2].push(s2);
        }
        (params, shares, msgs)
    }

    struct CustodianRun {
        result: Result<Vec<u64>, ThresholdDecryptError>,
        opened: Vec<(&'static str, usize)>,
        tamper_fired: bool,
    }

    impl CustodianRun {
        /// Openings this custodian received after it applied its deviation.
        fn opened_after_tamper(&self) -> &[(&'static str, usize)] {
            let at = self.opened.iter().position(|e| e.0 == "tamper_fired").expect("deviation was applied");
            &self.opened[at + 1..]
        }
    }

    /// Run the additive rounding on an in-process socket mesh with at most one deviating custodian.
    /// The sockets carry no timeout, so a custodian left waiting on a peer would never return; the
    /// harness gives every custodian 20 s, under the 30 s link timeout of a deployed mesh.
    fn run_additive_round(
        params: ThresholdDecryptParams,
        shares: &[Vec<u64>; 3],
        tamper: Option<(usize, NetworkedTamper)>,
    ) -> ([CustodianRun; 3], Duration) {
        let (meshes, _clients) = ThresholdMesh::local_three().unwrap();
        let (tx, rx) = std::sync::mpsc::channel();
        let started = Instant::now();
        for (id, mut mesh) in meshes.into_iter().enumerate() {
            let (tx, my_u) = (tx.clone(), shares[id].clone());
            std::thread::spawn(move || {
                let custodian = mesh
                    .establish_pair_seeds()
                    .and_then(|seeds| NetworkedExt2Custodian::new_ephemeral_mesh(id, mesh, seeds, &[0x5a; 32]));
                let run = match custodian {
                    Ok(mut c) => {
                        c.tamper = tamper.filter(|t| t.0 == id).map(|t| t.1);
                        let result = c.round_additive_shares(&params, &my_u, true);
                        CustodianRun { result, opened: c.opened_log.clone(), tamper_fired: c.tamper_fired }
                    }
                    Err(why) => CustodianRun { result: Err(why), opened: Vec::new(), tamper_fired: false },
                };
                let _ = tx.send((id, run));
            });
        }
        let mut runs: [Option<CustodianRun>; 3] = [None, None, None];
        for _ in 0..3 {
            let (id, run) = rx
                .recv_timeout(Duration::from_secs(20))
                .expect("a custodian is still waiting on a peer that left the protocol");
            runs[id] = Some(run);
        }
        (runs.map(Option::unwrap), started.elapsed())
    }

    /// Every honest custodian stopped on a failed MAC check or on a peer's report of one, at one of
    /// `stages`, and at least one of them saw the failure itself.
    fn assert_mac_abort(runs: &[CustodianRun; 3], corrupt: usize, stages: &[&str], what: &str) {
        let mut detected = false;
        for (id, run) in runs.iter().enumerate() {
            assert!(run.result.is_err(), "{what}: custodian {id} returned shares");
            if id == corrupt {
                continue;
            }
            match run.result.as_ref().unwrap_err() {
                ThresholdDecryptError::MacCheckFailed { stage, .. } if stages.contains(stage) => detected = true,
                ThresholdDecryptError::PeerAborted { stage } if stages.contains(stage) => {}
                other => panic!("{what}: honest custodian {id} stopped with {other:?}"),
            }
        }
        assert!(detected, "{what}: no honest custodian failed a MAC check");
    }

    /// `inv2` is absorbing for `a + b - 2ab` in both planes, and a mask whose three bits are all
    /// `inv2` comes off the opened `vhat` by subtracting `7 * inv2`. This is the arithmetic an
    /// opening of `vhat` ahead of the MAC check would hand a single custodian.
    #[test]
    fn inv2_absorbs_the_bit_xor_and_unmasks_v_mod_8() {
        let (inv2_p, inv2_q) = (P61.div_ceil(2), M61.div_ceil(2));
        assert_eq!(fp61_sub(1, fp61_mul(2, inv2_p)), 0);
        assert_eq!(m61_sub(1, m61_mul(2, inv2_q)), 0);
        let xor_p = |a: u64, b: u64| fp61_sub(fp61_add(a, b), fp61_mul(2, fp61_mul(a, b)));
        let xor_q = |a: u64, b: u64| m61_sub(m61_add(a, b), m61_mul(2, m61_mul(a, b)));
        let mut rng = 0x0123_4567_89ab_cdefu64;
        for a in [0u64, 1].into_iter().chain((0..64).map(|_| splitmix(&mut rng))) {
            assert_eq!(xor_p(a % P61, inv2_p), inv2_p);
            assert_eq!(xor_q(a % M61, inv2_q), inv2_q);
            // The second XOR, with the honest pair's bit, cannot leave `inv2` either.
            assert_eq!(xor_p(xor_p(a % P61, inv2_p), 1), inv2_p);
            assert_eq!(xor_q(xor_q(a % M61, inv2_q), 1), inv2_q);
        }
        let pinv = p61_inv_mod_m61();
        for _ in 0..256 {
            let v = (splitmix(&mut rng) >> 20) as i128;
            let r_hi = (splitmix(&mut rng) as i128) << 40;
            let masked = v + 8 * r_hi;
            let vhat_p = fp61_add(p61_from_i128(masked), fp61_mul(7, inv2_p));
            let vhat_q = m61_add(m61_from_i128(masked), m61_mul(7, inv2_q));
            let stripped = crt_centered(fp61_sub(vhat_p, fp61_mul(7, inv2_p)), m61_sub(vhat_q, m61_mul(7, inv2_q)), pinv);
            assert_eq!(stripped.rem_euclid(8), v.rem_euclid(8));
        }
    }

    #[test]
    fn rejects_inv2_mask_annihilation_before_any_opening() {
        let (params, shares, msgs) = additive_round_fixture();

        // Honest run: exact shares, and the instrumentation sees both `vhat` openings at every custodian.
        let (honest, _) = run_additive_round(params, &shares, None);
        let out: Vec<&Vec<u64>> = honest.iter().map(|r| r.result.as_ref().expect("honest run")).collect();
        for (i, &m) in msgs.iter().enumerate() {
            let rec = fp61_add(fp61_add(out[0][i], out[1][i]), out[2][i]);
            assert_eq!(rec, p61_from_i128(m as i128), "honest rounding mismatch at {i}");
        }
        for run in &honest {
            for stage in ["wrap_div8", "round_div8"] {
                assert!(run.opened.contains(&(stage, msgs.len())), "honest custodian received no {stage} opening");
            }
        }

        // Each custodian, on each pair bit vector it holds, in the wrap and in the noise extraction.
        for round_stage in [false, true] {
            for (corrupt, pair) in [(0usize, 0usize), (1, 0), (1, 1), (2, 1), (0, 2), (2, 2)] {
                let what = format!("inv2 by custodian {corrupt} on pair vector {pair}, round_stage {round_stage}");
                let tamper = NetworkedTamper::Inv2MaskBits { pair, round_stage };
                let (runs, elapsed) = run_additive_round(params, &shares, Some((corrupt, tamper)));
                assert!(runs[corrupt].tamper_fired, "{what}: deviation was not applied");
                assert!(elapsed < Duration::from_secs(5), "{what}: abort took {elapsed:?}");
                let div8 = if round_stage { "round_div8" } else { "wrap_div8" };
                assert_mac_abort(&runs, corrupt, &["pre_open_beaver", div8], &what);
                // After the injection the corrupt custodian received at most uniformly masked Beaver
                // openings: no `vhat`, no `xhat`, no `U_hat`, no output.
                let after = runs[corrupt].opened_after_tamper();
                assert!(after.iter().all(|e| e.0 == "pre_open_beaver"), "{what}: corrupt custodian received {after:?}");
                // No custodian received the `vhat` the collapsed mask would have exposed, nor anything
                // of the noise extraction when the wrap extraction was attacked.
                for (id, run) in runs.iter().enumerate() {
                    assert!(!run.opened.iter().any(|e| e.0 == div8), "{what}: custodian {id} received {div8}");
                    assert!(round_stage || !run.opened.iter().any(|e| e.0 == "round_div8"), "{what}: custodian {id}");
                }
            }
        }
    }

    /// A dealer that shifts the MAC of `B` by `e` and the MACs of `C, C1, C2` by `A e, A1 e, A2 e`
    /// keeps `sigma` valid. The `tau` probes reject it whatever the multiplicand is, so the abort
    /// tells the dealer nothing about a mask bit.
    #[test]
    fn rejects_beaver_dealer_mac_shift_whatever_the_multiplicand() {
        let (params, shares, _) = additive_round_fixture();
        for corrupt in 0..3 {
            // Indices cover mask bits of both values across the three bit positions.
            for index in [0usize, 3, 7, 11, 17] {
                let what = format!("B MAC shift by dealer {corrupt} at {index}");
                let tamper = NetworkedTamper::ShiftBeaverMacB { index, delta: 5 };
                let (runs, elapsed) = run_additive_round(params, &shares, Some((corrupt, tamper)));
                assert!(runs[corrupt].tamper_fired, "{what}: deviation was not applied");
                assert!(elapsed < Duration::from_secs(5), "{what}: abort took {elapsed:?}");
                assert_mac_abort(&runs, corrupt, &["pre_open_beaver"], &what);
                assert!(runs[corrupt].opened_after_tamper().is_empty(), "{what}");
            }
        }
    }

    /// An evaluator that shifts `rho` and cancels the honest `sigma` share learns `B`; the MAC check
    /// ahead of the `(x - A, y - B)` opening stops it from using that.
    #[test]
    fn rejects_forged_zero_sacrifice_before_the_beaver_opening() {
        let (params, shares, _) = additive_round_fixture();
        for corrupt in 0..3 {
            let what = format!("forged sigma by evaluator {corrupt}");
            let tamper = NetworkedTamper::ForgeSacrificeZero { index: 1, delta: 5 };
            let (runs, elapsed) = run_additive_round(params, &shares, Some((corrupt, tamper)));
            assert!(runs[corrupt].tamper_fired, "{what}: deviation was not applied");
            assert!(elapsed < Duration::from_secs(5), "{what}: abort took {elapsed:?}");
            assert_mac_abort(&runs, corrupt, &["pre_open_beaver"], &what);
            assert!(runs[corrupt].opened_after_tamper().is_empty(), "{what}");
        }
    }

    /// A custodian cannot get a MAC on an input piece that is not a residue mod `Q`: the pair partner
    /// that receives the piece range-checks it before authenticating it.
    #[test]
    fn rejects_unreduced_additive_input_piece() {
        let (params, mut shares, _) = additive_round_fixture();
        shares[1][2] = params.q();
        let (runs, elapsed) = run_additive_round(params, &shares, None);
        assert!(elapsed < Duration::from_secs(5), "abort took {elapsed:?}");
        assert_eq!(runs[1].result, Err(ThresholdDecryptError::DimensionMismatch));
        for id in [0, 2] {
            assert!(
                matches!(runs[id].result, Err(ThresholdDecryptError::PeerAborted { .. })),
                "custodian {id}: {:?}", runs[id].result
            );
        }
    }
}

#[cfg(test)]
mod rounding_window;
