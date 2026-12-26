// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pillar II — 2-Move Short-Coefficient Lattice TOPRF (`T-LeOPaRd` × Dovetail) + Rate-Token Hook.
//!
//! Derives `(name_key, K_enc)` for low-entropy public `@handle` and `web:<origin>/<handle>`
//! locators over cyclotomic ring `R_q = Z_q[X] / (X^256 + 1)` (`q = Q_STREAM`, Proth NTT prime
//! `(2^30 - 9) * 2^28 + 1`, output rounding modulus `p = 4` yielding 512 bits of rounded entropy).
//!
//! - **Short-Coefficient Sharing (`|lambda_{T, i}| <= 1`)**: `(t, N)` CNF replicated sub-shares
//!   eliminate `Z_q` Shamir Lagrange denominator blowup and single-release Reed–Solomon BDD attacks.
//! - **2-Move Isometric-Monomial + Module-LWE Blinding**: Client blinds `(H_0(x), H_1(x))` via
//!   `B_b = A_b * r + u * H_b(x) + e_b mod q` where `u = +- X^j in R_q^x` (`||u^{-1}||_1 = 1`),
//!   so unblinding `u^{-1} (sum_{i in T} y_i - r * pk)` introduces zero `r^{-1} mod q` noise wrap.
//! - **Per-Seat Dovetail-Ready Lattice Schnorr Consistency Proof**: Every seat proves in zero
//!   knowledge with rejection sampling that `y_i` and its public key share `vk_{T, i}` (pinned in
//!   `toprf_key_commit`) share the exact same short ring key `(k_{T,i,0}, k_{T,i,1})`.
//! - **`RateToken` Admission Hook**: Meters blind evaluations via monotonic `PayWordTick` hash
//!   chains or single-use MAC-authenticated `GgmTicket`s.

use std::collections::{BTreeMap, BTreeSet};

use dark_pouw::stream_reinspire::Q_STREAM;
use dsig_sheetpan::sorted_gap_nft::Digest50;
use zeroize::Zeroizing;

use crate::{clamp_digest50_open_domain, ct_eq_32, tshake32, tshake50, tshake_into, NamingError};

/// Cyclotomic degree `d = 256` (`R_q = Z_q[X] / (X^256 + 1)`).
pub const TOPRF_RING_D: usize = 256;
/// Prime modulus `q = Q_STREAM` (`(2^30 - 9) * 2^28 + 1 = 288_230_373_735_792_641`).
pub const TOPRF_Q: u64 = Q_STREAM;
/// Output rounding modulus `p = 4` (`2` bits × `256` coeffs = `512` bits of rounded PRF output).
pub const TOPRF_P: u64 = 4;
/// Maximum committee size for combinatorial CNF short-coefficient sharing (`N <= 10`).
pub const TOPRF_MAX_SEATS: usize = 10;

/// Centered binomial parameter `eta = 8` for short secrets and LWE noises (`|c| <= 8`).
const CBD_ETA_SHORT: usize = 8;
/// Per-seat smudging noise bound `B_smudge = 2^18` (`262_144 << floor(q / 8) ~ 3.6e16`).
const SMUDGE_BOUND: i64 = 1 << 18;
/// Sparse ternary challenge Hamming weight `kappa = 16` (`>= 128` bits of challenge entropy in `{-1,0,1}^256`).
const CHALLENGE_WEIGHT: usize = 16;
/// Schnorr rejection-sampling mask half-width for key/vk-error polynomials (`2^18`).
const MASK_KEY_BOUND: i64 = 1 << 18;
/// Schnorr rejection-sampling mask half-width for smudging error polynomial (`2^28`).
const MASK_SMUDGE_BOUND: i64 = 1 << 28;
/// Maximum short key infinity norm per seat (`binom(9, 4) * 8 = 126 * 8 = 1_008`).
const MAX_SEAT_KEY_NORM: i64 = 1_024;
/// Rejection threshold for `s_k` and `s_{e,vk}`: `MASK_KEY_BOUND - CHALLENGE_WEIGHT * MAX_SEAT_KEY_NORM`.
const ACCEPT_KEY_RESP_BOUND: i64 = MASK_KEY_BOUND - (CHALLENGE_WEIGHT as i64) * MAX_SEAT_KEY_NORM;
/// Rejection threshold for `s_{e,y}`: `MASK_SMUDGE_BOUND - CHALLENGE_WEIGHT * SMUDGE_BOUND`.
const ACCEPT_SMUDGE_RESP_BOUND: i64 =
    MASK_SMUDGE_BOUND - (CHALLENGE_WEIGHT as i64) * SMUDGE_BOUND;

const CRS_TAG: &[u8] = b"DRGTOPRF/CRS-A/v2";
const VK_COMMIT_TAG: &[u8] = b"DRGTOPRF/VK-COMMIT/v2";
const H2R_TAG: &[u8] = b"DRGTOPRF/H2R/v2";
const BLIND_PROOF_TAG: &[u8] = b"DRGTOPRF/BLIND-FS/v2";
const SEAT_PROOF_TAG: &[u8] = b"DRGTOPRF/DOVETAIL-EVAL/v2";
const TOPRF_KEY_TAG: &[u8] = b"DRGNAME/TOPRF/KEY/v2";
const TOPRF_AEAD_TAG: &[u8] = b"DRGNAME/TOPRF/AEAD/v2";
const PAYWORD_STEP_TAG: &[u8] = b"DRGTOPRF/PAYWORD/v2";
const GGM_TICKET_MAC_TAG: &[u8] = b"DRGTOPRF/GGM-TICKET/v2";

// ------------------------------------------------------------------------------------------------
// Errors
// ------------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ToprfError {
    InvalidCommitteeParams(&'static str),
    InvalidQuorum(&'static str),
    EpochMismatch { expected: u64, got: u64 },
    InvalidBlindRequest(&'static str),
    RateLimitRejected(&'static str),
    CorruptSeatShare { seat_id: u16, reason: &'static str },
    RejectionSamplingExhausted,
    Locator(NamingError),
}

// ------------------------------------------------------------------------------------------------
// Exact Arithmetic in `R_q = Z_q[X] / (X^256 + 1)`
// ------------------------------------------------------------------------------------------------

#[inline]
pub(crate) fn add_q(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= TOPRF_Q { s - TOPRF_Q } else { s }
}

#[inline]
pub(crate) fn sub_q(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { TOPRF_Q - (b - a) }
}

#[inline]
pub(crate) fn neg_q(a: u64) -> u64 {
    if a == 0 { 0 } else { TOPRF_Q - a }
}

#[inline]
pub(crate) fn mul_q(a: u64, b: u64) -> u64 {
    (((a as u128) * (b as u128)) % (TOPRF_Q as u128)) as u64
}

#[inline]
pub(crate) fn from_signed_q(v: i64) -> u64 {
    let m = (v as i128).rem_euclid(TOPRF_Q as i128);
    m as u64
}

#[inline]
pub(crate) fn center_q(v: u64) -> i64 {
    if v > TOPRF_Q / 2 {
        (v as i128 - TOPRF_Q as i128) as i64
    } else {
        v as i64
    }
}

/// Element of `R_q = Z_q[X] / (X^256 + 1)` in canonical coefficient form (`coeffs[i] < TOPRF_Q`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RingPoly256 {
    pub coeffs: [u64; TOPRF_RING_D],
}

impl RingPoly256 {
    pub const fn zero() -> Self {
        Self {
            coeffs: [0u64; TOPRF_RING_D],
        }
    }

    pub fn is_canonical(&self) -> bool {
        self.coeffs.iter().all(|&c| c < TOPRF_Q)
    }

    pub fn from_signed(src: &[i64; TOPRF_RING_D]) -> Self {
        let mut coeffs = [0u64; TOPRF_RING_D];
        for i in 0..TOPRF_RING_D {
            coeffs[i] = from_signed_q(src[i]);
        }
        Self { coeffs }
    }

    pub fn inf_norm_centered(&self) -> i64 {
        self.coeffs
            .iter()
            .map(|&c| center_q(c).abs())
            .max()
            .unwrap_or(0)
    }

    pub fn add(&self, rhs: &Self) -> Self {
        let mut coeffs = [0u64; TOPRF_RING_D];
        for i in 0..TOPRF_RING_D {
            coeffs[i] = add_q(self.coeffs[i], rhs.coeffs[i]);
        }
        Self { coeffs }
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        let mut coeffs = [0u64; TOPRF_RING_D];
        for i in 0..TOPRF_RING_D {
            coeffs[i] = sub_q(self.coeffs[i], rhs.coeffs[i]);
        }
        Self { coeffs }
    }

    pub fn scale_signed(&self, lam: i64) -> Self {
        if lam == 1 {
            return self.clone();
        }
        if lam == -1 {
            let mut coeffs = [0u64; TOPRF_RING_D];
            for i in 0..TOPRF_RING_D {
                coeffs[i] = neg_q(self.coeffs[i]);
            }
            return Self { coeffs };
        }
        let factor = from_signed_q(lam);
        let mut coeffs = [0u64; TOPRF_RING_D];
        for i in 0..TOPRF_RING_D {
            coeffs[i] = mul_q(self.coeffs[i], factor);
        }
        Self { coeffs }
    }

    /// Exact negacyclic product `self * rhs mod (X^256 + 1, TOPRF_Q)`.
    pub fn mul(&self, rhs: &Self) -> Self {
        let mut acc = [0u64; TOPRF_RING_D];
        for i in 0..TOPRF_RING_D {
            let ai = self.coeffs[i];
            if ai == 0 {
                continue;
            }
            for j in 0..TOPRF_RING_D {
                let prod = mul_q(ai, rhs.coeffs[j]);
                let idx = i + j;
                if idx < TOPRF_RING_D {
                    acc[idx] = add_q(acc[idx], prod);
                } else {
                    acc[idx - TOPRF_RING_D] = sub_q(acc[idx - TOPRF_RING_D], prod);
                }
            }
        }
        Self { coeffs: acc }
    }

    /// Isometric monomial multiplication `((-1)^neg * X^shift) * self mod (X^256 + 1)` (`shift < 256`).
    pub fn mul_monomial(&self, shift: usize, neg: bool) -> Self {
        let s = shift % TOPRF_RING_D;
        let mut out = [0u64; TOPRF_RING_D];
        for i in 0..TOPRF_RING_D {
            let v = if neg {
                neg_q(self.coeffs[i])
            } else {
                self.coeffs[i]
            };
            let dst = i + s;
            if dst < TOPRF_RING_D {
                out[dst] = v;
            } else {
                out[dst - TOPRF_RING_D] = neg_q(v);
            }
        }
        Self { coeffs: out }
    }

    /// Exact inverse of [`Self::mul_monomial`] (`||u^{-1}||_1 = 1`: zero noise amplification!).
    pub fn inv_mul_monomial(&self, shift: usize, neg: bool) -> Self {
        let s = shift % TOPRF_RING_D;
        if s == 0 {
            return self.mul_monomial(0, neg);
        }
        // `( (-1)^neg * X^s )^{-1} = (-1)^{neg ^ 1} * X^{256 - s}` since `X^s * (-X^{256-s}) = -X^256 = 1`.
        self.mul_monomial(TOPRF_RING_D - s, !neg)
    }

    pub fn to_le_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(TOPRF_RING_D * 8);
        for &c in &self.coeffs {
            out.extend_from_slice(&c.to_le_bytes());
        }
        out
    }

    /// Round every coefficient via `floor((4 * z + q) / (2 * q)) mod 4` and pack 4 Z_4 symbols per byte (`64 B`).
    pub fn round_and_pack_z4(&self) -> [u8; TOPRF_RING_D / 4] {
        let q = TOPRF_Q as u128;
        let p = TOPRF_P as u128;
        let mut packed = [0u8; TOPRF_RING_D / 4];
        for (i, &z) in self.coeffs.iter().enumerate() {
            let sym = (((2 * p * (z as u128) + q) / (2 * q)) % p) as u8;
            packed[i / 4] |= sym << ((i % 4) * 2);
        }
        packed
    }
}

/// Deterministic XOF expansions for uniform ring polynomials, `CBD(eta)` short polynomials,
/// uniform bounded masks, and weight-`16` ternary challenges.
fn expand_uniform_poly(tag: &[u8], parts: &[&[u8]]) -> RingPoly256 {
    let mut raw = vec![0u8; TOPRF_RING_D * 16];
    let mut all = Vec::with_capacity(parts.len() + 1);
    all.push(tag);
    all.extend_from_slice(parts);
    tshake_into(&all, &mut raw);
    let mut coeffs = [0u64; TOPRF_RING_D];
    for i in 0..TOPRF_RING_D {
        let lo = u64::from_le_bytes(raw[16 * i..16 * i + 8].try_into().unwrap()) as u128;
        let hi = u64::from_le_bytes(raw[16 * i + 8..16 * i + 16].try_into().unwrap()) as u128;
        let v = (lo | (hi << 64)) % (TOPRF_Q as u128);
        coeffs[i] = v as u64;
    }
    RingPoly256 { coeffs }
}

fn sample_cbd8_poly(tag: &[u8], parts: &[&[u8]]) -> [i64; TOPRF_RING_D] {
    let mut raw = Zeroizing::new([0u8; TOPRF_RING_D * 2]);
    let mut all = Vec::with_capacity(parts.len() + 1);
    all.push(tag);
    all.extend_from_slice(parts);
    tshake_into(&all, &mut raw[..]);
    let mut out = [0i64; TOPRF_RING_D];
    for i in 0..TOPRF_RING_D {
        let pos = raw[2 * i].count_ones() as i64;
        let neg = raw[2 * i + 1].count_ones() as i64;
        debug_assert!((pos - neg).abs() <= CBD_ETA_SHORT as i64);
        out[i] = pos - neg;
    }
    out
}

fn sample_bounded_signed_poly(tag: &[u8], parts: &[&[u8]], bound: i64) -> [i64; TOPRF_RING_D] {
    debug_assert!(bound > 0);
    let span = (2 * bound + 1) as u128;
    let mut raw = Zeroizing::new([0u8; TOPRF_RING_D * 8]);
    let mut all = Vec::with_capacity(parts.len() + 1);
    all.push(tag);
    all.extend_from_slice(parts);
    tshake_into(&all, &mut raw[..]);
    let mut out = [0i64; TOPRF_RING_D];
    for i in 0..TOPRF_RING_D {
        let u = u64::from_le_bytes(raw[8 * i..8 * i + 8].try_into().unwrap()) as u128;
        out[i] = ((u % span) as i64) - bound;
    }
    out
}

fn derive_ternary_challenge(parts: &[&[u8]]) -> [i64; TOPRF_RING_D] {
    let mut raw = [0u8; 256];
    tshake_into(parts, &mut raw);
    let mut c = [0i64; TOPRF_RING_D];
    let mut placed = 0usize;
    let mut cursor = 0usize;
    while placed < CHALLENGE_WEIGHT {
        if cursor + 1 >= raw.len() {
            let next = tshake32(&[&raw[..], &[placed as u8]]);
            raw[..32].copy_from_slice(&next);
            cursor = 0;
        }
        let pos = raw[cursor] as usize;
        let sign = if (raw[cursor + 1] & 1) == 0 { 1i64 } else { -1i64 };
        cursor += 2;
        if c[pos] == 0 {
            c[pos] = sign;
            placed += 1;
        }
    }
    c
}

fn mul_signed_polys(a: &[i64; TOPRF_RING_D], b: &[i64; TOPRF_RING_D]) -> [i64; TOPRF_RING_D] {
    let mut out = [0i64; TOPRF_RING_D];
    for i in 0..TOPRF_RING_D {
        if a[i] == 0 {
            continue;
        }
        for j in 0..TOPRF_RING_D {
            let prod = a[i] * b[j];
            let idx = i + j;
            if idx < TOPRF_RING_D {
                out[idx] += prod;
            } else {
                out[idx - TOPRF_RING_D] -= prod;
            }
        }
    }
    out
}

// ------------------------------------------------------------------------------------------------
// `RateToken` Admission Hook (`PayWordTick` / `GgmTicket`)
// ------------------------------------------------------------------------------------------------

/// Rate-limiting admission credential required on every Move-1 blind TOPRF request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RateToken {
    /// Hash-chain micropayment tick: `H^(tick_index - anchor_tick)(preimage) == anchor_root`.
    PayWordTick {
        chain_id: [u8; 32],
        tick_index: u64,
        preimage: [u8; 32],
    },
    /// Single-use epoch/slot GGM ticket with deterministic nullifier.
    GgmTicket {
        epoch: u64,
        slot: u64,
        nullifier: [u8; 32],
        mac_tag: [u8; 32],
    },
}

#[derive(Clone, Debug)]
struct PayWordCursor {
    current_tip: [u8; 32],
    current_tick: u64,
    max_ticks: u64,
}

/// Stateful seat admission gate verifying `PayWordTick` hash chains and single-use `GgmTicket`s.
#[derive(Clone, Debug)]
pub struct RateTokenAdmission {
    epoch: u64,
    issuer_secret: [u8; 32],
    payword_chains: BTreeMap<[u8; 32], PayWordCursor>,
    spent_ggm_nullifiers: BTreeSet<[u8; 32]>,
    prev_snapshot: Option<Box<RateTokenAdmissionSnapshot>>,
}

#[derive(Clone, Debug)]
struct RateTokenAdmissionSnapshot {
    payword_chains: BTreeMap<[u8; 32], PayWordCursor>,
    spent_ggm_nullifiers: BTreeSet<[u8; 32]>,
}

/// Advance a PayWord hash preimage forward by `steps` hashes.
pub fn hash_payword_steps(mut cur: [u8; 32], chain_id: &[u8; 32], steps: u64) -> [u8; 32] {
    for _ in 0..steps {
        cur = tshake32(&[PAYWORD_STEP_TAG, chain_id, &cur]);
    }
    cur
}

impl RateTokenAdmission {
    pub fn new(epoch: u64, issuer_secret: [u8; 32]) -> Self {
        Self {
            epoch,
            issuer_secret,
            payword_chains: BTreeMap::new(),
            spent_ggm_nullifiers: BTreeSet::new(),
            prev_snapshot: None,
        }
    }

    pub(crate) fn clone_without_last_consume(&self) -> Self {
        if let Some(snap) = &self.prev_snapshot {
            Self {
                epoch: self.epoch,
                issuer_secret: self.issuer_secret,
                payword_chains: snap.payword_chains.clone(),
                spent_ggm_nullifiers: snap.spent_ggm_nullifiers.clone(),
                prev_snapshot: None,
            }
        } else {
            self.clone()
        }
    }

    /// Enroll a client `PayWord` hash chain of capacity `max_ticks` anchored at `root_tip = H^max_ticks(seed)`.
    pub fn enroll_payword_chain(&mut self, chain_id: [u8; 32], root_tip: [u8; 32], max_ticks: u64) {
        self.payword_chains.insert(
            chain_id,
            PayWordCursor {
                current_tip: root_tip,
                current_tick: 0,
                max_ticks,
            },
        );
    }

    /// Mint a valid single-use `GgmTicket` for `(epoch, slot, nullifier)`.
    pub fn issue_ggm_ticket(&self, slot: u64, nullifier: [u8; 32]) -> RateToken {
        let mac_tag = tshake32(&[
            GGM_TICKET_MAC_TAG,
            &self.issuer_secret,
            &self.epoch.to_le_bytes(),
            &slot.to_le_bytes(),
            &nullifier,
        ]);
        RateToken::GgmTicket {
            epoch: self.epoch,
            slot,
            nullifier,
            mac_tag,
        }
    }

    /// Verify and atomically consume `token`, advancing PayWord chain state or spending the GGM nullifier.
    pub fn verify_and_consume(&mut self, token: &RateToken) -> Result<(), ToprfError> {
        let snap = RateTokenAdmissionSnapshot {
            payword_chains: self.payword_chains.clone(),
            spent_ggm_nullifiers: self.spent_ggm_nullifiers.clone(),
        };
        match token {
            RateToken::PayWordTick {
                chain_id,
                tick_index,
                preimage,
            } => {
                let cur = self
                    .payword_chains
                    .get_mut(chain_id)
                    .ok_or(ToprfError::RateLimitRejected("unknown PayWord chain_id"))?;
                if *tick_index <= cur.current_tick || *tick_index > cur.max_ticks {
                    return Err(ToprfError::RateLimitRejected(
                        "PayWord tick_index out of monotonic range",
                    ));
                }
                let delta = *tick_index - cur.current_tick;
                if delta > 1_024 {
                    return Err(ToprfError::RateLimitRejected(
                        "PayWord tick jump exceeds per-call step cap",
                    ));
                }
                let hashed = hash_payword_steps(*preimage, chain_id, delta);
                if !ct_eq_32(&hashed, &cur.current_tip) {
                    return Err(ToprfError::RateLimitRejected(
                        "PayWord hash chain preimage verification failed",
                    ));
                }
                cur.current_tip = *preimage;
                cur.current_tick = *tick_index;
                self.prev_snapshot = Some(Box::new(snap));
                Ok(())
            }
            RateToken::GgmTicket {
                epoch,
                slot,
                nullifier,
                mac_tag,
            } => {
                if *epoch != self.epoch {
                    return Err(ToprfError::RateLimitRejected("GgmTicket epoch mismatch"));
                }
                if ct_eq_32(nullifier, &[0u8; 32]) || self.spent_ggm_nullifiers.contains(nullifier)
                {
                    return Err(ToprfError::RateLimitRejected(
                        "GgmTicket nullifier already spent",
                    ));
                }
                let expected = tshake32(&[
                    GGM_TICKET_MAC_TAG,
                    &self.issuer_secret,
                    &epoch.to_le_bytes(),
                    &slot.to_le_bytes(),
                    nullifier,
                ]);
                if !ct_eq_32(&expected, mac_tag) {
                    return Err(ToprfError::RateLimitRejected("GgmTicket MAC invalid"));
                }
                self.spent_ggm_nullifiers.insert(*nullifier);
                self.prev_snapshot = Some(Box::new(snap));
                Ok(())
            }
        }
    }
}

// ------------------------------------------------------------------------------------------------
// Short-Coefficient `(t, N)` CNF Committee Setup (`|lambda_{T, i}| <= 1`)
// ------------------------------------------------------------------------------------------------

/// Enumerate all subsets of `0..total_seats` of exact cardinality `subset_len` as bitmasks.
fn enumerate_subset_masks(total_seats: u16, subset_len: u16) -> Vec<u16> {
    let mut out = Vec::new();
    for mask in 0u16..(1u16 << total_seats) {
        if mask.count_ones() as u16 == subset_len {
            out.push(mask);
        }
    }
    out
}

/// Canonical owner seat in active quorum `quorum_mask` for CNF sub-share `subset_mask`:
/// `min(S intersect T)` (guaranteed non-empty whenever `|T| >= t` and `|S| = N - t + 1`).
fn canonical_subshare_owner(subset_mask: u16, quorum_mask: u16) -> Option<u16> {
    let inter = subset_mask & quorum_mask;
    if inter == 0 {
        None
    } else {
        Some(inter.trailing_zeros() as u16)
    }
}

/// Public epoch parameters of the `(t, N)` short-coefficient lattice TOPRF, pinned on-ledger via
/// [`Self::toprf_key_commit`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ToprfPublicParams {
    pub epoch: u64,
    pub threshold: u16,
    pub total_seats: u16,
    pub crs_a0: RingPoly256,
    pub crs_a1: RingPoly256,
    /// Master verification key `pk = sum_S vk_S = A_0 * k_0 + A_1 * k_1 + e_pk mod q`.
    pub master_pk: RingPoly256,
    /// Per-CNF-subset public keys `(subset_mask, vk_S)` enabling quorum-agile Dovetail verification.
    pub subshare_vks: Vec<(u16, RingPoly256)>,
    /// 50-byte commitment stored in `DirState.toprfKeyCommit`.
    pub toprf_key_commit: Digest50,
}

impl ToprfPublicParams {
    /// Maximum reconstruction weight `B_lambda` (`1` under CNF replicated short-coefficient sharing).
    pub const fn max_lambda_weight(&self) -> i64 {
        1
    }

    /// Validate and canonicalize an active quorum `T` (`|T| >= threshold`, unique valid seat ids),
    /// returning `(quorum_bitmask, short_lambda_weights_by_seat)`.
    pub fn canonical_quorum_weights(
        &self,
        quorum_seats: &[u16],
    ) -> Result<(u16, BTreeMap<u16, i64>), ToprfError> {
        if (quorum_seats.len() as u16) < self.threshold {
            return Err(ToprfError::InvalidQuorum("quorum smaller than threshold t"));
        }
        let mut mask = 0u16;
        let mut weights = BTreeMap::new();
        for &s in quorum_seats {
            if s >= self.total_seats {
                return Err(ToprfError::InvalidQuorum("seat_id >= total_seats"));
            }
            if (mask & (1u16 << s)) != 0 {
                return Err(ToprfError::InvalidQuorum("duplicate seat_id in quorum"));
            }
            mask |= 1u16 << s;
            weights.insert(s, 1i64);
        }
        Ok((mask, weights))
    }

    /// Compute seat `seat_id`'s exact public verification key `vk_{T, seat_id}` for quorum `quorum_mask`.
    pub fn effective_seat_vk(&self, quorum_mask: u16, seat_id: u16) -> RingPoly256 {
        let mut acc = RingPoly256::zero();
        for (sub_mask, vk_s) in &self.subshare_vks {
            if canonical_subshare_owner(*sub_mask, quorum_mask) == Some(seat_id) {
                acc = acc.add(vk_s);
            }
        }
        acc
    }
}

#[derive(Clone)]
struct SecretSubShare {
    subset_mask: u16,
    k0: Zeroizing<[i64; TOPRF_RING_D]>,
    k1: Zeroizing<[i64; TOPRF_RING_D]>,
    e_vk: Zeroizing<[i64; TOPRF_RING_D]>,
}

/// One committee seat holding only its CNF subsets `{ S : seat_id in S }`.
#[derive(Clone)]
pub struct ToprfSeat {
    seat_id: u16,
    epoch: u64,
    subshares: Vec<SecretSubShare>,
}

/// Complete `(t, N)` short-coefficient TOPRF setup output.
pub struct ToprfCommitteeSetup {
    pub public: ToprfPublicParams,
    pub seats: Vec<ToprfSeat>,
}

impl ToprfCommitteeSetup {
    /// Deal a deterministic `(t, N)` short-coefficient lattice TOPRF committee for `epoch`.
    pub fn deal_deterministic(
        epoch: u64,
        threshold: u16,
        total_seats: u16,
        master_seed: &[u8; 32],
    ) -> Result<Self, ToprfError> {
        if threshold == 0
            || total_seats == 0
            || threshold > total_seats
            || (total_seats as usize) > TOPRF_MAX_SEATS
        {
            return Err(ToprfError::InvalidCommitteeParams(
                "require 1 <= threshold <= total_seats <= 10",
            ));
        }
        let ep_le = epoch.to_le_bytes();
        let crs_a0 = expand_uniform_poly(CRS_TAG, &[&ep_le, &[0]]);
        let crs_a1 = expand_uniform_poly(CRS_TAG, &[&ep_le, &[1]]);

        let subset_len = total_seats - threshold + 1;
        let masks = enumerate_subset_masks(total_seats, subset_len);

        let mut master_pk = RingPoly256::zero();
        let mut subshare_vks = Vec::with_capacity(masks.len());
        let mut all_subshares = Vec::with_capacity(masks.len());

        for &sub_mask in &masks {
            let m_le = sub_mask.to_le_bytes();
            let k0 = sample_cbd8_poly(b"DRGTOPRF/SUB-K0/v2", &[master_seed, &ep_le, &m_le]);
            let k1 = sample_cbd8_poly(b"DRGTOPRF/SUB-K1/v2", &[master_seed, &ep_le, &m_le]);
            let e_vk = sample_cbd8_poly(b"DRGTOPRF/SUB-EVK/v2", &[master_seed, &ep_le, &m_le]);

            let vk_s = crs_a0
                .mul(&RingPoly256::from_signed(&k0))
                .add(&crs_a1.mul(&RingPoly256::from_signed(&k1)))
                .add(&RingPoly256::from_signed(&e_vk));
            master_pk = master_pk.add(&vk_s);
            subshare_vks.push((sub_mask, vk_s));
            all_subshares.push(SecretSubShare {
                subset_mask: sub_mask,
                k0: Zeroizing::new(k0),
                k1: Zeroizing::new(k1),
                e_vk: Zeroizing::new(e_vk),
            });
        }

        // Commit all public parameters into `toprf_key_commit: Digest50`.
        let mut commit_buf = Vec::with_capacity(64 + (2 + masks.len()) * TOPRF_RING_D * 8);
        commit_buf.extend_from_slice(&ep_le);
        commit_buf.extend_from_slice(&threshold.to_le_bytes());
        commit_buf.extend_from_slice(&total_seats.to_le_bytes());
        commit_buf.extend_from_slice(&crs_a0.to_le_bytes());
        commit_buf.extend_from_slice(&crs_a1.to_le_bytes());
        commit_buf.extend_from_slice(&master_pk.to_le_bytes());
        for (m, vk_s) in &subshare_vks {
            commit_buf.extend_from_slice(&m.to_le_bytes());
            commit_buf.extend_from_slice(&vk_s.to_le_bytes());
        }
        let toprf_key_commit = tshake50(&[VK_COMMIT_TAG, &commit_buf]);

        let mut seats = Vec::with_capacity(total_seats as usize);
        for seat_id in 0..total_seats {
            let owned: Vec<SecretSubShare> = all_subshares
                .iter()
                .filter(|s| (s.subset_mask & (1u16 << seat_id)) != 0)
                .cloned()
                .collect();
            seats.push(ToprfSeat {
                seat_id,
                epoch,
                subshares: owned,
            });
        }

        Ok(Self {
            public: ToprfPublicParams {
                epoch,
                threshold,
                total_seats,
                crs_a0,
                crs_a1,
                master_pk,
                subshare_vks,
                toprf_key_commit,
            },
            seats,
        })
    }
}

// ------------------------------------------------------------------------------------------------
// Move 1 (Client Blind), Move 2 (Seat Blind Eval + Lattice Schnorr Proof), & Unblind
// ------------------------------------------------------------------------------------------------

/// Move-1 blinded request sent to at least `t` seats.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ToprfBlindRequest {
    pub epoch: u64,
    pub b0: RingPoly256,
    pub b1: RingPoly256,
    pub rate_token: RateToken,
    /// Fiat-Shamir commitment tag binding `(epoch, b0, b1)` to well-formed canonical polynomials.
    pub request_bind_tag: [u8; 32],
}

/// Client-private ephemeral unblinding state (zeroized on drop).
pub struct ToprfBlindState {
    epoch: u64,
    r_poly: RingPoly256,
    monomial_shift: usize,
    monomial_neg: bool,
    b0: RingPoly256,
    b1: RingPoly256,
}

impl Drop for ToprfBlindState {
    fn drop(&mut self) {
        self.r_poly.coeffs.fill(0);
        self.monomial_shift = 0;
        self.monomial_neg = false;
    }
}

/// Rejection-sampled Lattice Schnorr / Dovetail-ready linear consistency proof for seat `seat_id`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeatEvalProof {
    pub challenge: [i64; TOPRF_RING_D],
    pub s_k0: [i64; TOPRF_RING_D],
    pub s_k1: [i64; TOPRF_RING_D],
    pub s_evk: [i64; TOPRF_RING_D],
    pub s_ey: [i64; TOPRF_RING_D],
}

/// Move-2 response returned by one committee seat `seat_id`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ToprfSeatShare {
    pub seat_id: u16,
    pub y_i: RingPoly256,
    pub proof: SeatEvalProof,
}

/// Final deterministic unblinded keys derived from `>= t` verified seat evaluations.
pub struct ToprfUnblindedKeys {
    pub name_key: Digest50,
    pub k_enc: Zeroizing<[u8; 32]>,
    pub rounded_z4_packed: [u8; TOPRF_RING_D / 4],
}

/// Hash `(scope, input)` deterministically into `(H_0(x), H_1(x)) in R_q^2`.
pub fn hash_locator_to_ring_pair(scope: &[u8], input: &[u8]) -> (RingPoly256, RingPoly256) {
    let s_len = (scope.len() as u64).to_le_bytes();
    let i_len = (input.len() as u64).to_le_bytes();
    let h0 = expand_uniform_poly(H2R_TAG, &[&[0], &s_len, scope, &i_len, input]);
    let h1 = expand_uniform_poly(H2R_TAG, &[&[1], &s_len, scope, &i_len, input]);
    (h0, h1)
}

fn compute_request_bind_tag(epoch: u64, b0: &RingPoly256, b1: &RingPoly256) -> [u8; 32] {
    tshake32(&[
        BLIND_PROOF_TAG,
        &epoch.to_le_bytes(),
        &b0.to_le_bytes(),
        &b1.to_le_bytes(),
    ])
}

pub struct ToprfClient;

impl ToprfClient {
    /// **Move 1 (`blind_deterministic`)**: Blind `(scope, input)` under short RLWE secret `r`,
    /// short errors `(e_0, e_1)`, and isometric signed monomial `u = (-1)^neg * X^shift`.
    pub fn blind_deterministic(
        params: &ToprfPublicParams,
        scope: &[u8],
        input: &[u8],
        rate_token: RateToken,
        blind_seed: &[u8; 32],
    ) -> Result<(ToprfBlindRequest, ToprfBlindState), ToprfError> {
        if scope.is_empty() || input.is_empty() {
            return Err(ToprfError::InvalidBlindRequest(
                "scope and input must be non-empty",
            ));
        }
        let (h0, h1) = hash_locator_to_ring_pair(scope, input);
        let r_raw = sample_cbd8_poly(b"DRGTOPRF/BLIND-R/v2", &[blind_seed]);
        let e0_raw = sample_cbd8_poly(b"DRGTOPRF/BLIND-E0/v2", &[blind_seed]);
        let e1_raw = sample_cbd8_poly(b"DRGTOPRF/BLIND-E1/v2", &[blind_seed]);
        let mono_draw = tshake32(&[b"DRGTOPRF/BLIND-MONO/v2", blind_seed]);
        let monomial_shift = (mono_draw[0] as usize) % TOPRF_RING_D;
        let monomial_neg = (mono_draw[1] & 1) == 1;

        let r_poly = RingPoly256::from_signed(&r_raw);
        let u_h0 = h0.mul_monomial(monomial_shift, monomial_neg);
        let u_h1 = h1.mul_monomial(monomial_shift, monomial_neg);

        let b0 = params
            .crs_a0
            .mul(&r_poly)
            .add(&u_h0)
            .add(&RingPoly256::from_signed(&e0_raw));
        let b1 = params
            .crs_a1
            .mul(&r_poly)
            .add(&u_h1)
            .add(&RingPoly256::from_signed(&e1_raw));

        let request_bind_tag = compute_request_bind_tag(params.epoch, &b0, &b1);
        Ok((
            ToprfBlindRequest {
                epoch: params.epoch,
                b0: b0.clone(),
                b1: b1.clone(),
                rate_token,
                request_bind_tag,
            },
            ToprfBlindState {
                epoch: params.epoch,
                r_poly,
                monomial_shift,
                monomial_neg,
                b0,
                b1,
            },
        ))
    }

    /// Verify one seat's Move-2 partial evaluation and Dovetail-ready Lattice Schnorr proof
    /// against `params.toprf_key_commit`!
    pub fn verify_seat_share(
        params: &ToprfPublicParams,
        b0: &RingPoly256,
        b1: &RingPoly256,
        quorum_mask: u16,
        share: &ToprfSeatShare,
    ) -> Result<(), ToprfError> {
        let bad = |reason: &'static str| ToprfError::CorruptSeatShare {
            seat_id: share.seat_id,
            reason,
        };
        if share.seat_id >= params.total_seats || (quorum_mask & (1u16 << share.seat_id)) == 0 {
            return Err(bad("seat_id not in active quorum"));
        }
        if !share.y_i.is_canonical() {
            return Err(bad("y_i contains non-canonical residue >= TOPRF_Q"));
        }
        let prf = &share.proof;
        // 1. Check sparse ternary challenge format (`c_j in {-1, 0, 1}`, weight == 16).
        let mut weight = 0usize;
        for &cj in &prf.challenge {
            if cj != -1 && cj != 0 && cj != 1 {
                return Err(bad("non-ternary challenge coefficient"));
            }
            if cj != 0 {
                weight += 1;
            }
        }
        if weight != CHALLENGE_WEIGHT {
            return Err(bad("invalid challenge Hamming weight"));
        }

        // 2. Check strict short-norm bounds on `(s_k0, s_k1, s_evk, s_ey)`.
        for poly in [&prf.s_k0, &prf.s_k1, &prf.s_evk] {
            if poly.iter().any(|&v| v.abs() > ACCEPT_KEY_RESP_BOUND) {
                return Err(bad("key response norm exceeds Dovetail short bound"));
            }
        }
        if prf.s_ey.iter().any(|&v| v.abs() > ACCEPT_SMUDGE_RESP_BOUND) {
            return Err(bad("smudging response norm exceeds Dovetail short bound"));
        }

        // 3. Recompute commitments `W'_vk = A_0 s_k0 + A_1 s_k1 + s_evk - c * vk_{T, i}`
        //    and `W'_y = B_0 s_k0 + B_1 s_k1 + s_ey - c * y_i`.
        let vk_i = params.effective_seat_vk(quorum_mask, share.seat_id);
        let c_poly = RingPoly256::from_signed(&prf.challenge);
        let sk0_poly = RingPoly256::from_signed(&prf.s_k0);
        let sk1_poly = RingPoly256::from_signed(&prf.s_k1);
        let sevk_poly = RingPoly256::from_signed(&prf.s_evk);
        let sey_poly = RingPoly256::from_signed(&prf.s_ey);

        let w_vk = params
            .crs_a0
            .mul(&sk0_poly)
            .add(&params.crs_a1.mul(&sk1_poly))
            .add(&sevk_poly)
            .sub(&c_poly.mul(&vk_i));
        let w_y = b0
            .mul(&sk0_poly)
            .add(&b1.mul(&sk1_poly))
            .add(&sey_poly)
            .sub(&c_poly.mul(&share.y_i));

        let expected_c = derive_ternary_challenge(&[
            SEAT_PROOF_TAG,
            &params.toprf_key_commit,
            &quorum_mask.to_le_bytes(),
            &share.seat_id.to_le_bytes(),
            &b0.to_le_bytes(),
            &b1.to_le_bytes(),
            &share.y_i.to_le_bytes(),
            &w_vk.to_le_bytes(),
            &w_y.to_le_bytes(),
        ]);
        if expected_c != prf.challenge {
            return Err(bad("Lattice Schnorr Fiat-Shamir consistency check failed"));
        }
        Ok(())
    }

    /// **Unblind**: Verify all quorum seat proofs, combine with short coefficients `|lambda_{T,i}| <= 1`,
    /// subtract `r * master_pk`, apply isometric `u^{-1}`, round to `Z_4^256`, and derive `(name_key, K_enc)`.
    pub fn unblind(
        params: &ToprfPublicParams,
        state: &ToprfBlindState,
        quorum_seats: &[u16],
        shares: &[ToprfSeatShare],
    ) -> Result<ToprfUnblindedKeys, ToprfError> {
        if params.epoch != state.epoch {
            return Err(ToprfError::EpochMismatch {
                expected: state.epoch,
                got: params.epoch,
            });
        }
        let (quorum_mask, weights) = params.canonical_quorum_weights(quorum_seats)?;
        if shares.len() != weights.len() {
            return Err(ToprfError::InvalidQuorum(
                "share count does not match quorum_seats length",
            ));
        }

        let mut seen = BTreeSet::new();
        let mut combined = RingPoly256::zero();
        for share in shares {
            let &lam = weights.get(&share.seat_id).ok_or(ToprfError::InvalidQuorum(
                "received share from seat outside requested quorum",
            ))?;
            if !seen.insert(share.seat_id) {
                return Err(ToprfError::InvalidQuorum("duplicate seat response"));
            }
            Self::verify_seat_share(params, &state.b0, &state.b1, quorum_mask, share)?;
            combined = combined.add(&share.y_i.scale_signed(lam));
        }

        let unmasked = combined.sub(&state.r_poly.mul(&params.master_pk));
        let unblinded =
            unmasked.inv_mul_monomial(state.monomial_shift, state.monomial_neg);
        let rounded_z4_packed = unblinded.round_and_pack_z4();

        let name_key =
            clamp_digest50_open_domain(tshake50(&[TOPRF_KEY_TAG, &rounded_z4_packed]));
        let mut k_enc = Zeroizing::new([0u8; 32]);
        tshake_into(&[TOPRF_AEAD_TAG, &rounded_z4_packed], &mut k_enc[..]);

        Ok(ToprfUnblindedKeys {
            name_key,
            k_enc,
            rounded_z4_packed,
        })
    }
}

impl ToprfSeat {
    pub const fn seat_id(&self) -> u16 {
        self.seat_id
    }

    /// **Move 2 (`evaluate_blind`)**: Check `RateToken`, evaluate `y_i = B_0 k_{T,i,0} + B_1 k_{T,i,1} + e_smudge`,
    /// and construct a rejection-sampled Lattice Schnorr consistency proof against `toprf_key_commit`.
    pub fn evaluate_blind(
        &self,
        params: &ToprfPublicParams,
        req: &ToprfBlindRequest,
        quorum_seats: &[u16],
        admission: &mut RateTokenAdmission,
        eval_seed: &[u8; 32],
    ) -> Result<ToprfSeatShare, ToprfError> {
        if req.epoch != self.epoch || params.epoch != self.epoch {
            return Err(ToprfError::EpochMismatch {
                expected: self.epoch,
                got: req.epoch,
            });
        }
        if !req.b0.is_canonical() || !req.b1.is_canonical() {
            return Err(ToprfError::InvalidBlindRequest(
                "non-canonical ring polynomial in blind request",
            ));
        }
        let want_bind = compute_request_bind_tag(req.epoch, &req.b0, &req.b1);
        if !ct_eq_32(&want_bind, &req.request_bind_tag) {
            return Err(ToprfError::InvalidBlindRequest(
                "request_bind_tag mismatch",
            ));
        }
        let (quorum_mask, weights) = params.canonical_quorum_weights(quorum_seats)?;
        if !weights.contains_key(&self.seat_id) {
            return Err(ToprfError::InvalidQuorum(
                "this seat is not in the requested quorum",
            ));
        }

        // Enforce rate-limit admission BEFORE ring evaluation.
        admission.verify_and_consume(&req.rate_token)?;

        // Sum owned CNF sub-shares assigned to `self.seat_id` in `quorum_mask`.
        let mut k0_eff = Zeroizing::new([0i64; TOPRF_RING_D]);
        let mut k1_eff = Zeroizing::new([0i64; TOPRF_RING_D]);
        let mut evk_eff = Zeroizing::new([0i64; TOPRF_RING_D]);
        let mut assigned = 0i64;
        for sub in &self.subshares {
            if canonical_subshare_owner(sub.subset_mask, quorum_mask) == Some(self.seat_id) {
                assigned += 1;
                for j in 0..TOPRF_RING_D {
                    k0_eff[j] += sub.k0[j];
                    k1_eff[j] += sub.k1[j];
                    evk_eff[j] += sub.e_vk[j];
                }
            }
        }

        let e_smudge = Zeroizing::new(sample_bounded_signed_poly(
            b"DRGTOPRF/SMUDGE/v2",
            &[eval_seed, &self.seat_id.to_le_bytes(), &req.request_bind_tag],
            SMUDGE_BOUND,
        ));
        let y_i = req
            .b0
            .mul(&RingPoly256::from_signed(&k0_eff))
            .add(&req.b1.mul(&RingPoly256::from_signed(&k1_eff)))
            .add(&RingPoly256::from_signed(&e_smudge));

        // The assignment count is public. Each assigned subshare contributes at most
        // CBD_ETA_SHORT per coefficient, and the challenge has CHALLENGE_WEIGHT terms.
        // Cover the full verifier interval plus that worst-case shift on either side.
        // Padding every seat for the largest committee makes joint acceptance across
        // all three 256-coefficient responses exceedingly rare even on small quorums.
        let margin = assigned * CBD_ETA_SHORT as i64 * CHALLENGE_WEIGHT as i64;
        let key_mask_bound = ACCEPT_KEY_RESP_BOUND + margin;
        debug_assert!(key_mask_bound <= MASK_KEY_BOUND);
        for attempt in 0u32..16_384 {
            let att_le = attempt.to_le_bytes();
            let z_k0 = Zeroizing::new(sample_bounded_signed_poly(
                b"DRGTOPRF/ZK0/v2",
                &[eval_seed, &att_le],
                key_mask_bound,
            ));
            let z_k1 = Zeroizing::new(sample_bounded_signed_poly(
                b"DRGTOPRF/ZK1/v2",
                &[eval_seed, &att_le],
                key_mask_bound,
            ));
            let z_evk = Zeroizing::new(sample_bounded_signed_poly(
                b"DRGTOPRF/ZEVK/v2",
                &[eval_seed, &att_le],
                key_mask_bound,
            ));
            let z_ey = Zeroizing::new(sample_bounded_signed_poly(
                b"DRGTOPRF/ZEY/v2",
                &[eval_seed, &att_le],
                MASK_SMUDGE_BOUND,
            ));

            let zk0_poly = RingPoly256::from_signed(&z_k0);
            let zk1_poly = RingPoly256::from_signed(&z_k1);
            let w_vk = params
                .crs_a0
                .mul(&zk0_poly)
                .add(&params.crs_a1.mul(&zk1_poly))
                .add(&RingPoly256::from_signed(&z_evk));
            let w_y = req
                .b0
                .mul(&zk0_poly)
                .add(&req.b1.mul(&zk1_poly))
                .add(&RingPoly256::from_signed(&z_ey));

            let c = derive_ternary_challenge(&[
                SEAT_PROOF_TAG,
                &params.toprf_key_commit,
                &quorum_mask.to_le_bytes(),
                &self.seat_id.to_le_bytes(),
                &req.b0.to_le_bytes(),
                &req.b1.to_le_bytes(),
                &y_i.to_le_bytes(),
                &w_vk.to_le_bytes(),
                &w_y.to_le_bytes(),
            ]);

            let ck0 = mul_signed_polys(&c, &k0_eff);
            let ck1 = mul_signed_polys(&c, &k1_eff);
            let cevk = mul_signed_polys(&c, &evk_eff);
            let cey = mul_signed_polys(&c, &e_smudge);

            let mut s_k0 = [0i64; TOPRF_RING_D];
            let mut s_k1 = [0i64; TOPRF_RING_D];
            let mut s_evk = [0i64; TOPRF_RING_D];
            let mut s_ey = [0i64; TOPRF_RING_D];
            let mut ok = true;
            for j in 0..TOPRF_RING_D {
                s_k0[j] = z_k0[j] + ck0[j];
                s_k1[j] = z_k1[j] + ck1[j];
                s_evk[j] = z_evk[j] + cevk[j];
                s_ey[j] = z_ey[j] + cey[j];
                if s_k0[j].abs() > ACCEPT_KEY_RESP_BOUND
                    || s_k1[j].abs() > ACCEPT_KEY_RESP_BOUND
                    || s_evk[j].abs() > ACCEPT_KEY_RESP_BOUND
                    || s_ey[j].abs() > ACCEPT_SMUDGE_RESP_BOUND
                {
                    ok = false;
                }
            }
            if ok {
                return Ok(ToprfSeatShare {
                    seat_id: self.seat_id,
                    y_i,
                    proof: SeatEvalProof {
                        challenge: c,
                        s_k0,
                        s_k1,
                        s_evk,
                        s_ey,
                    },
                });
            }
        }
        Err(ToprfError::RejectionSamplingExhausted)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::living::NameLocator;

    #[test]
    fn different_quorums_yield_identical_name_key_and_k_enc_and_blind_requests_are_unlinkable() {
        let setup = ToprfCommitteeSetup::deal_deterministic(7, 3, 5, &[0x42; 32]).unwrap();
        assert_eq!(setup.public.max_lambda_weight(), 1);

        let mut admission = RateTokenAdmission::new(7, [0x99; 32]);
        let chain_id = [0x11; 32];
        let payword_seed = [0x77; 32];
        let root_tip = hash_payword_steps(payword_seed, &chain_id, 10);
        admission.enroll_payword_chain(chain_id, root_tip, 10);

        let loc_alice = NameLocator::GlobalHandle {
            handle: "alice".to_string(),
        };
        let loc_web = NameLocator::WebAttested {
            origin: "ember.software".to_string(),
            handle: "ember".to_string(),
        };
        let loc_bob = NameLocator::GlobalHandle {
            handle: "bob".to_string(),
        };

        // Session 1: Quorum {0, 1, 2} with PayWord tick 1.
        let tok1 = RateToken::PayWordTick {
            chain_id,
            tick_index: 1,
            preimage: hash_payword_steps(payword_seed, &chain_id, 9),
        };
        let q1 = [&setup.seats[0], &setup.seats[1], &setup.seats[2]];
        let (nk_q1, kenc_q1) = loc_alice
            .derive_keys_with_toprf(&setup.public, &q1, &mut admission, tok1.clone(), &[0x01; 32])
            .unwrap();

        // Session 2: Disjoint-overlap Quorum {1, 3, 4} with PayWord tick 2 & fresh blind_seed.
        let tok2 = RateToken::PayWordTick {
            chain_id,
            tick_index: 2,
            preimage: hash_payword_steps(payword_seed, &chain_id, 8),
        };
        let q2 = [&setup.seats[1], &setup.seats[3], &setup.seats[4]];
        let (nk_q2, kenc_q2) = loc_alice
            .derive_keys_with_toprf(&setup.public, &q2, &mut admission, tok2, &[0x02; 32])
            .unwrap();

        // Session 3: Quorum {0, 2, 4} with GGM ticket & 4-of-5 superset Quorum {0, 1, 3, 4}.
        let tok3 = admission.issue_ggm_ticket(100, [0xA3; 32]);
        let q3 = [&setup.seats[0], &setup.seats[2], &setup.seats[4]];
        let (nk_q3, kenc_q3) = loc_alice
            .derive_keys_with_toprf(&setup.public, &q3, &mut admission, tok3, &[0x03; 32])
            .unwrap();

        let tok4 = admission.issue_ggm_ticket(101, [0xA4; 32]);
        let q4 = [
            &setup.seats[0],
            &setup.seats[1],
            &setup.seats[3],
            &setup.seats[4],
        ];
        let (nk_q4, kenc_q4) = loc_alice
            .derive_keys_with_toprf(&setup.public, &q4, &mut admission, tok4, &[0x04; 32])
            .unwrap();

        // Every active quorum reconstructs the exact same `(name_key, K_enc)`!
        assert_eq!(nk_q1, nk_q2);
        assert_eq!(nk_q1, nk_q3);
        assert_eq!(nk_q1, nk_q4);
        assert_eq!(*kenc_q1, *kenc_q2);
        assert_eq!(*kenc_q1, *kenc_q3);
        assert_eq!(*kenc_q1, *kenc_q4);

        // Distinct handle or web origin yields distinct `(name_key, K_enc)`.
        let tok5 = admission.issue_ggm_ticket(102, [0xA5; 32]);
        let (nk_web, kenc_web) = loc_web
            .derive_keys_with_toprf(&setup.public, &q1, &mut admission, tok5, &[0x05; 32])
            .unwrap();
        let tok6 = admission.issue_ggm_ticket(103, [0xA6; 32]);
        let (nk_bob, _) = loc_bob
            .derive_keys_with_toprf(&setup.public, &q1, &mut admission, tok6, &[0x06; 32])
            .unwrap();
        assert_ne!(nk_q1, nk_web);
        assert_ne!(nk_q1, nk_bob);
        assert_ne!(*kenc_q1, *kenc_web);

        // Verify blinded requests across 2 sessions for the SAME handle "alice" are unlinkable
        // (zero shared ring residues across all 512 coordinates of `(b0, b1)`!).
        let (req_a, _) = ToprfClient::blind_deterministic(
            &setup.public,
            b"GLOBAL",
            b"alice",
            tok1.clone(),
            &[0xAA; 32],
        )
        .unwrap();
        let (req_b, _) = ToprfClient::blind_deterministic(
            &setup.public,
            b"GLOBAL",
            b"alice",
            tok1,
            &[0xBB; 32],
        )
        .unwrap();
        assert_ne!(req_a.b0, req_b.b0);
        assert_ne!(req_a.b1, req_b.b1);
        let equal_coords = req_a
            .b0
            .coeffs
            .iter()
            .zip(req_b.b0.coeffs.iter())
            .filter(|(a, b)| a == b)
            .count()
            + req_a
                .b1
                .coeffs
                .iter()
                .zip(req_b.b1.coeffs.iter())
                .filter(|(a, b)| a == b)
                .count();
        assert_eq!(equal_coords, 0);
    }

    #[test]
    fn corrupt_seat_share_and_replayed_rate_tokens_are_deterministically_rejected() {
        let setup = ToprfCommitteeSetup::deal_deterministic(12, 3, 5, &[0x55; 32]).unwrap();
        let mut admission = RateTokenAdmission::new(12, [0x33; 32]);
        let ticket = admission.issue_ggm_ticket(9, [0xC1; 32]);

        let (req, blind_state) = ToprfClient::blind_deterministic(
            &setup.public,
            b"GLOBAL",
            b"satoshi",
            ticket.clone(),
            &[0x19; 32],
        )
        .unwrap();

        let quorum = [0u16, 2u16, 4u16];
        let mut adm0 = admission.clone();
        let mut adm2 = admission.clone();
        let mut adm4 = admission.clone();

        let s0 = setup.seats[0]
            .evaluate_blind(&setup.public, &req, &quorum, &mut adm0, &[0xE0; 32])
            .unwrap();
        let s2 = setup.seats[2]
            .evaluate_blind(&setup.public, &req, &quorum, &mut adm2, &[0xE2; 32])
            .unwrap();
        let s4 = setup.seats[4]
            .evaluate_blind(&setup.public, &req, &quorum, &mut adm4, &[0xE4; 32])
            .unwrap();

        // Replaying the consumed GGM ticket on `adm0` is immediately rejected!
        assert!(matches!(
            setup.seats[0].evaluate_blind(&setup.public, &req, &quorum, &mut adm0, &[0xE9; 32]),
            Err(ToprfError::RateLimitRejected(_))
        ));

        // Forged GGM ticket MAC is rejected!
        let mut bad_req = req.clone();
        bad_req.rate_token = RateToken::GgmTicket {
            epoch: 12,
            slot: 9,
            nullifier: [0xC2; 32],
            mac_tag: [0xFF; 32],
        };
        assert!(matches!(
            setup.seats[0].evaluate_blind(&setup.public, &bad_req, &quorum, &mut admission, &[0xEE; 32]),
            Err(ToprfError::RateLimitRejected(_))
        ));

        // Tamper 1: Corrupt seat 2 alters `y_i.coeffs[0]` by `+1` -> pinpointed & rejected!
        let mut bad_s2 = s2.clone();
        bad_s2.y_i.coeffs[0] = add_q(bad_s2.y_i.coeffs[0], 1);
        let err = ToprfClient::unblind(
            &setup.public,
            &blind_state,
            &quorum,
            &[s0.clone(), bad_s2, s4.clone()],
        )
        .err()
        .unwrap();
        assert!(matches!(
            err,
            ToprfError::CorruptSeatShare { seat_id: 2, .. }
        ));

        // Tamper 2: Corrupt seat 4 exceeds short-norm response bound -> pinpointed & rejected!
        let mut norm_bad_s4 = s4.clone();
        norm_bad_s4.proof.s_k0[7] = ACCEPT_KEY_RESP_BOUND + 1;
        let err2 = ToprfClient::unblind(
            &setup.public,
            &blind_state,
            &quorum,
            &[s0.clone(), s2.clone(), norm_bad_s4],
        )
        .err()
        .unwrap();
        assert!(matches!(
            err2,
            ToprfError::CorruptSeatShare { seat_id: 4, .. }
        ));

        // Sub-threshold quorum (`2 < 3`) is rejected!
        assert!(matches!(
            ToprfClient::unblind(&setup.public, &blind_state, &[0, 2], &[s0, s2]),
            Err(ToprfError::InvalidQuorum(_))
        ));
    }
}

impl ToprfSeat {
    /// For offline distribution over a confidential channel. Never publish these
    /// bytes with the public parameters. Each node receives just its own subsets.
    pub fn export_private(&self) -> Zeroizing<Vec<u8>> {
        let mut out = Zeroizing::new(self.seat_id.to_le_bytes().to_vec());
        out.extend(self.epoch.to_le_bytes());
        for s in &self.subshares {
            out.extend(s.subset_mask.to_le_bytes());
            for p in [&s.k0, &s.k1, &s.e_vk] {
                out.extend(p.iter().map(|x| *x as i8 as u8));
            }
        }
        out
    }

    /// Check a provisioned seat against independently pinned public parameters.
    pub fn from_private(public: &ToprfPublicParams, mut input: &[u8]) -> Option<Self> {
        fn take<const N: usize>(b: &mut &[u8]) -> Option<[u8; N]> {
            let (head, rest) = b.split_first_chunk()?;
            *b = rest;
            Some(*head)
        }
        fn short(b: &mut &[u8]) -> Option<Zeroizing<[i64; TOPRF_RING_D]>> {
            let (head, rest) = b.split_first_chunk::<TOPRF_RING_D>()?;
            *b = rest;
            let mut out = Zeroizing::new([0; TOPRF_RING_D]);
            for (dst, &x) in out.iter_mut().zip(head) {
                *dst = x as i8 as i64;
                if dst.abs() > CBD_ETA_SHORT as i64 { return None; }
            }
            Some(out)
        }
        let seat_id = u16::from_le_bytes(take(&mut input)?);
        let epoch = u64::from_le_bytes(take(&mut input)?);
        if seat_id >= public.total_seats || seat_id as usize >= TOPRF_MAX_SEATS || epoch != public.epoch {
            return None;
        }
        let mut subshares = Vec::new();
        for &(subset_mask, ref expected) in &public.subshare_vks {
            if subset_mask & (1 << seat_id) == 0 { continue; }
            if u16::from_le_bytes(take(&mut input)?) != subset_mask { return None; }
            let (k0, k1, e_vk) = (short(&mut input)?, short(&mut input)?, short(&mut input)?);
            let actual = public.crs_a0.mul(&RingPoly256::from_signed(&k0))
                .add(&public.crs_a1.mul(&RingPoly256::from_signed(&k1)))
                .add(&RingPoly256::from_signed(&e_vk));
            if &actual != expected { return None; }
            subshares.push(SecretSubShare { subset_mask, k0, k1, e_vk });
        }
        (input.is_empty() && !subshares.is_empty()).then_some(Self { seat_id, epoch, subshares })
    }
}
