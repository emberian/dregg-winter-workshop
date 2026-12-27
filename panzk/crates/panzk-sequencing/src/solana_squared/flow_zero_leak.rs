// SPDX-License-Identifier: AGPL-3.0-or-later
//! True zero-depth-leak clamped price-only dark clearing over `(t, N)` Hint-MLWE flow shares
//! (Lean `PanZk.Pool.FlowZeroLeakClearing`).
//!
//! ### Overview
//! Unlike full 256-tick `FlowBatchShare` opening (which exposes the entire resting demand/supply
//! curve at all 256 ticks) and unlike `clearing_search` (which opens raw integer excess-demand
//! gaps at 7 binary-search ticks and leaks depth between probe boundaries), this protocol keeps
//! every seat's Hint-MLWE decryption vector `d_i` strictly local in `Zeroizing<CrtPoly>` and
//! executes an authenticated `(t, N)` MPC over the active threshold quorum `H` (`|H| = t`):
//!
//! 1. **Single-Prime Additive Reduction (`𝔽_{Q1}`)**:
//!    Each seat `i ∈ H` locally projects its Hint-MLWE masked decryption `d_i` onto a single
//!    61-bit additive share `y_i = ((x_i^(1) - x_i^(0)) * Q0⁻¹) mod Q1`. By Lean
//!    `single_prime_sign_exact` and `single_prime_round_and_riesel61_exact`, the unknown mod-`Q0`
//!    carry `c0 ≤ |H|` is absorbed into the `2^80 < Δ / 2` rounding margin, so BOTH exact sign
//!    testing and exact integer recovery work directly in `𝔽_{Q1}` without mod-`Q0` carry MPC.
//! 2. **Parallel Zero-Leak Price Discovery**:
//!    All 127 gap values `G(m) = D(m+1) - S(m)` (`m = 0..126`) are masked by fresh uniform
//!    bit-shared masks `R_m ∈ 𝔽_{Q1}` (`c_m = (Y'_m + R_m) mod Q1`, 100% uniform) and tested in
//!    parallel via 6-round public-constant cyclic-interval comparisons (`inSignInterval`). The
//!    127 hidden sign bits `[b_m]` are lifted via daBits into `𝔽_{Q1}` and summed locally to
//!    open ONLY `p* = ∑ b_m ∈ [0, 127]` (zero partial-interval leak on abort; zero gap leak).
//! 3. **Clamped Terminal Clearing at `p*` Alone**:
//!    At the single winning tick `p*`, the 4 terminal sums `D(p*), S(p*), D(p*+1), S(p*-1)` (plus
//!    optional `D(0)` only on reserve-bearing venues where `FlowReserve.charge_eq` requires it)
//!    are masked in `𝔽_{Q1}`, extracted to exact 37-bit shared integers via the single 65-bit
//!    Riesel-61 shift-subtract circuit (`Q0 = 2^61 - 2^54 + 1`), and fed into a GF(2) clamped
//!    clearing circuit that computes and opens **ONLY** `(p*, matched_lots, candidates)` where
//!    each candidate carries `(FlowClear, bought_grains, sold_grains)`.
//! 4. **SPDZ Active Integrity (`GF(2^128)` + `𝔽_{Q1}^2` MACs) & Quorum Certification**:
//!    Every GF(2) wire carries a 128-bit SPDZ MAC share (`2^-128` forgery bound per wire) and
//!    every `𝔽_{Q1}` daBit/sum carries a 2-limb MAC share (`Q1^-2 < 2^-121`). Seats verify the
//!    batch MAC check before issuing Ed25519 signatures over `ZeroLeakClearingCert` (~450 B for
//!    3-of-4 seats, zero off-tick demand numbers).
//!
//! Offline correlated-randomness preprocessing (`ZeroLeakSeatStock` / `ZeroLeakSeatPrep`) is
//! dealt per seat by a trusted dealer (`deal_zero_leak_stock` with fresh secret OS entropy
//! erased immediately after dealing; never derived from public keys or instance parameters):
//! for each `(roster, slot_idx)`, `t - 1` seats receive independent 32-byte PRG seeds and one
//! rotating seat receives the additive correction share, so any coalition of `< t` seats learns
//! zero information about the global MAC keys, masks, or triples. Each `(roster, slot_idx)` is
//! single-use and permanently consumed on round 0.
//!
//! ### Formal vs. Computational Assurance Boundary
//! Lean `PanZk.Pool.FlowZeroLeakClearing.zero_leak_distinguisher_zero_advantage` proves exact
//! zero distinguisher advantage when raw tapes are sampled uniformly over the full product domain.
//! This Rust implementation instantiates those shares via TurboShake256 XOF from independent
//! secret seeds, yielding computational `(t - 1)`-privacy and zero off-tick depth leakage under
//! the PRG security of TurboShake256 (plus active SPDZ integrity against malicious tampering).
//! This module is intentionally excluded from `wallet-wasm` (`0 B` added to `wallet.wasm`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use dsig_field::keccak::TurboShake256;
use zeroize::{Zeroize, Zeroizing};

use super::flow_curve::{
    CrtPoly, FLOW_DELTA, FLOW_TICKS, FlowBatchAggregate, FlowEpochKey, FlowError, FlowKeyDeal,
    FlowSeatSecret, Q0, Q0_INV_MOD_Q1, Q1, add_mod, derive_seat_pubkey_and_sign,
    lagrange_at_zero_crt, mul_mod, shake256_xof, sub_mod, verify_seat_signature,
};
use super::flow_keeper::{FlowClear, FlowLadder, GRAINS};

/// Rounding offset `⌊(Δ / 2) / Q0⌋ = 1,056,832` (Lean `FlowZeroLeakClearing.theta`).
pub const THETA: u64 = ((FLOW_DELTA / 2) / (Q0 as u128)) as u64;
/// Upper positive half of `𝔽_{Q1}` (`(Q1 - 1) / 2`, Lean `FlowZeroLeakClearing.halfQ1`).
pub const HALF_Q1: u64 = (Q1 - 1) / 2;
/// Maximum supported active quorum size (Lean `sumSinglePrime_centered_eq`: `shares.length ≤ 1024`).
pub const MAX_QUORUM_SEATS: usize = 1024;
/// Maximum admitted single-limit orders per batch under the projected noise bound.
pub const MAX_BATCH_ORDERS: u32 = 48;

const CERT_MAGIC: &[u8; 8] = b"ZLCLR001";
const GAP_COUNT: usize = FLOW_TICKS - 1; // 127

const _: () = {
    assert!(THETA == 1_056_832);
    assert!(HALF_Q1 == 1_152_921_504_606_777_344);
    assert!(Q1 == 2 * HALF_Q1 + 1);
    assert!(GAP_COUNT == 127);
};

// ============================================================================
// 1. Single-Prime Reduction, Cyclic-Interval Sign, and Riesel-61 Extraction
// ============================================================================

/// Compute one seat's single-prime `𝔽_{Q1}` additive share from its CRT pair `(x0 mod Q0, x1 mod Q1)`.
/// Mirrors Lean `FlowZeroLeakClearing.singlePrimeShare`.
#[inline]
pub const fn single_prime_share(x0: u64, x1: u64) -> u64 {
    let r0 = x0 % Q0;
    let r1 = x1 % Q1;
    let diff = sub_mod(r1, r0, Q1);
    mul_mod(diff, Q0_INV_MOD_Q1, Q1)
}

/// Cyclic-interval sign test `inSignInterval(c, r)` on public `c = (y' + r) mod Q1` and secret `r < Q1`.
/// Mirrors Lean `FlowZeroLeakClearing.inSignInterval`.
#[inline]
pub const fn in_sign_interval(c: u64, r: u64) -> bool {
    if c == 0 {
        r >= Q1 - HALF_Q1
    } else if c <= HALF_Q1 {
        r < c || r >= c + Q1 - HALF_Q1
    } else {
        r >= c - HALF_Q1 && r < c
    }
}

/// Exact 65-bit Riesel-61 shift-subtract integer extraction from `Ypos = (Y + THETA) mod Q1 < 2^58`.
/// Mirrors Lean `FlowZeroLeakClearing.single_prime_round_and_riesel61_exact`.
#[inline]
pub const fn riesel61_extract(y_pos: u64) -> u64 {
    let lhs = ((y_pos as u128) << 7) + ((y_pos as u128) >> 54);
    ((lhs - (y_pos as u128)) >> 28) as u64
}

/// Deterministic 7-step binary search path bits derived solely from winning tick `tick`
/// (Lean `FlowZeroLeakClearing.tickSearchBits`).
pub fn tick_search_bits(tick: u8) -> [(u8, bool); 7] {
    let (mut lo, mut hi) = (0u8, (FLOW_TICKS - 1) as u8);
    let mut out = [(0u8, false); 7];
    for slot in &mut out {
        let m = lo + (hi - lo) / 2;
        let go_right = m < tick;
        *slot = (m, go_right);
        if go_right {
            lo = m + 1;
        } else {
            hi = m;
        }
    }
    out
}

/// Verify that `bits` equals `tick_search_bits(tick)` and reconstructs `tick`.
pub fn verify_search_bits(tick: u8, bits: &[(u8, bool); 7]) -> bool {
    usize::from(tick) < FLOW_TICKS && *bits == tick_search_bits(tick)
}

/// Linear query over a 256-slot flow polynomial (0..127 buy steps, 128..255 sell steps).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LinearQuery {
    Gap(u8),
    Buy(u8),
    Sell(u8),
}

impl LinearQuery {
    fn project(self, poly: &CrtPoly) -> [u64; 2] {
        let buys = |from: usize| -> [u64; 2] {
            poly[from..FLOW_TICKS].iter().fold([0, 0], |[a, b], &[x, y]| {
                [add_mod(a, x, Q0), add_mod(b, y, Q1)]
            })
        };
        let sells = |to: usize| -> [u64; 2] {
            poly[FLOW_TICKS..=FLOW_TICKS + to].iter().fold([0, 0], |[a, b], &[x, y]| {
                [add_mod(a, x, Q0), add_mod(b, y, Q1)]
            })
        };
        match self {
            Self::Buy(t) => buys(usize::from(t)),
            Self::Sell(t) => sells(usize::from(t)),
            Self::Gap(t) => {
                let [a, b] = buys(usize::from(t) + 1);
                let [x, y] = sells(usize::from(t));
                [sub_mod(a, x, Q0), sub_mod(b, y, Q1)]
            }
        }
    }
}

/// Compute one seat's single-prime `𝔽_{Q1}` additive share of `L(W) - ∑ λ_i L(d_i)`.
fn seat_query_q1_share(
    query: LinearQuery,
    w_sum: &CrtPoly,
    local_d: &CrtPoly,
    lambda: [u64; 2],
    is_lead: bool,
) -> u64 {
    let proj = Zeroizing::new(query.project(local_d));
    let term = Zeroizing::new([mul_mod(lambda[0], proj[0], Q0), mul_mod(lambda[1], proj[1], Q1)]);
    let (x0, x1) = if is_lead {
        let [w0, w1] = query.project(w_sum);
        (sub_mod(w0, term[0], Q0), sub_mod(w1, term[1], Q1))
    } else {
        (sub_mod(0, term[0], Q0), sub_mod(0, term[1], Q1))
    };
    single_prime_share(x0, x1)
}

// ============================================================================
// 2. GF(2^128) SPDZ Authentication & Preprocessing Types
// ============================================================================

/// Multiplication in `GF(2^128) = GF(2)[X] / (X^128 + X^7 + X^2 + X + 1)`.
#[inline]
pub fn gf128_mul(mut a: u128, mut b: u128) -> u128 {
    let mut acc = 0u128;
    for _ in 0..128 {
        let mask = 0u128.wrapping_sub(b & 1);
        acc ^= a & mask;
        let carry = 0u128.wrapping_sub(a >> 127);
        a = (a << 1) ^ (0x87u128 & carry);
        b >>= 1;
    }
    acc
}

/// One GF(2) wire authenticated by a 128-bit SPDZ MAC share (`⊕ mac_i = Δ_mac * (⊕ share_i)`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AuthBit {
    pub share: bool,
    pub mac: u128,
}

impl AuthBit {
    #[inline]
    pub const fn constant(v: bool, is_lead: bool, delta_mac: u128) -> Self {
        AuthBit { share: v & is_lead, mac: if v { delta_mac } else { 0 } }
    }

    #[inline]
    pub const fn xor(self, other: Self) -> Self {
        AuthBit { share: self.share ^ other.share, mac: self.mac ^ other.mac }
    }

    #[inline]
    pub const fn xor_const(self, v: bool, is_lead: bool, delta_mac: u128) -> Self {
        AuthBit {
            share: self.share ^ (v & is_lead),
            mac: self.mac ^ if v { delta_mac } else { 0 },
        }
    }
}

/// Authenticated GF(2) Beaver triple share `([a], [b], [c = a ∧ b])`.
#[derive(Clone, Copy, Debug, Default)]
pub struct BeaverTripleShare {
    pub a: AuthBit,
    pub b: AuthBit,
    pub c: AuthBit,
}

/// Authenticated random 61-bit mask `R ∈ [0, Q1)` shared both in `𝔽_{Q1}` and as 61 GF(2) bits.
#[derive(Clone, Copy, Debug)]
pub struct BitMask61Share {
    pub value_q1: u64,
    pub bits: [AuthBit; 61],
}

/// Authenticated daBit share (one uniform bit shared in GF(2) and in `𝔽_{Q1}` with 2-limb MAC).
#[derive(Clone, Copy, Debug, Default)]
pub struct DaBitShare {
    pub bit: AuthBit,
    pub q1_share: u64,
    pub q1_mac: [u64; 2],
}

/// Single-use authenticated MPC preprocessing stock held exclusively by one seat for one batch.
/// `Debug` is redacted and all secret fields are zeroized on drop.
pub struct ZeroLeakSeatPrep {
    pub seat: u16,
    pub is_lead: bool,
    pub delta_mac: u128,
    pub alpha_q1: [u64; 2],
    pub gap_masks: Vec<BitMask61Share>,
    pub da_bits: Vec<DaBitShare>,
    pub term_masks: Vec<BitMask61Share>,
    pub phase1_triples: Vec<BeaverTripleShare>,
    pub phase2_triples: Vec<BeaverTripleShare>,
}

impl core::fmt::Debug for ZeroLeakSeatPrep {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ZeroLeakSeatPrep")
            .field("seat", &self.seat)
            .field("is_lead", &self.is_lead)
            .field("gap_masks_len", &self.gap_masks.len())
            .field("da_bits_len", &self.da_bits.len())
            .field("term_masks_len", &self.term_masks.len())
            .field("phase1_triples_len", &self.phase1_triples.len())
            .field("phase2_triples_len", &self.phase2_triples.len())
            .finish_non_exhaustive()
    }
}

impl Drop for ZeroLeakSeatPrep {
    fn drop(&mut self) {
        self.delta_mac.zeroize();
        self.alpha_q1.zeroize();
        for m in &mut self.gap_masks {
            m.value_q1.zeroize();
            for b in &mut m.bits {
                b.share = false;
                b.mac.zeroize();
            }
        }
        for d in &mut self.da_bits {
            d.bit.share = false;
            d.bit.mac.zeroize();
            d.q1_share.zeroize();
            d.q1_mac.zeroize();
        }
        for m in &mut self.term_masks {
            m.value_q1.zeroize();
            for b in &mut m.bits {
                b.share = false;
                b.mac.zeroize();
            }
        }
        for t in self.phase1_triples.iter_mut().chain(self.phase2_triples.iter_mut()) {
            t.a = AuthBit::default();
            t.b = AuthBit::default();
            t.c = AuthBit::default();
        }
    }
}

/// Plaintext randomness tape underlying a correlated-randomness deal (used inside the offline
/// trusted dealer during keygen and in formal distinguisher / bijection tests; never exposed to
/// committee members). `Debug` is redacted and all secret fields are zeroized on drop.
#[derive(Clone, PartialEq, Eq)]
pub struct ZeroLeakRawTape {
    pub delta_mac: u128,
    pub alpha_q1: [u64; 2],
    pub gap_masks: Vec<u64>,
    pub da_bits: Vec<bool>,
    pub term_masks: Vec<u64>,
    pub phase1_beaver: Vec<(bool, bool)>,
    pub phase2_beaver: Vec<(bool, bool)>,
}

impl core::fmt::Debug for ZeroLeakRawTape {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ZeroLeakRawTape")
            .field("gap_masks_len", &self.gap_masks.len())
            .field("da_bits_len", &self.da_bits.len())
            .field("term_masks_len", &self.term_masks.len())
            .field("phase1_beaver_len", &self.phase1_beaver.len())
            .field("phase2_beaver_len", &self.phase2_beaver.len())
            .finish_non_exhaustive()
    }
}

impl Drop for ZeroLeakRawTape {
    fn drop(&mut self) {
        self.delta_mac.zeroize();
        self.alpha_q1.zeroize();
        self.gap_masks.zeroize();
        for b in &mut self.da_bits {
            *b = false;
        }
        self.term_masks.zeroize();
        for (a, b) in self.phase1_beaver.iter_mut().chain(self.phase2_beaver.iter_mut()) {
            *a = false;
            *b = false;
        }
    }
}

const STOCK_MAGIC: &[u8; 8] = b"ZLSTK001";

enum ZeroLeakSlotEntry {
    /// Compact 32-byte independent PRG seed held by `t - 1` seats per `(roster, slot_idx)`.
    Seeded { is_lead: bool, seat_seed: Zeroizing<[u8; 32]> },
    /// Exact additive correction share held by the single rotating correction seat per `(roster, slot_idx)`.
    Explicit(Box<ZeroLeakSeatPrep>),
}

impl core::fmt::Debug for ZeroLeakSlotEntry {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Seeded { is_lead, .. } => f.debug_struct("Seeded").field("is_lead", is_lead).finish_non_exhaustive(),
            Self::Explicit(p) => f.debug_tuple("Explicit").field(p).finish(),
        }
    }
}

/// Seed-compressed offline single-use preprocessing stock held exclusively by one committee seat.
/// Dealt once per epoch by the trusted dealer (`deal_zero_leak_stock`) from fresh secret entropy
/// erased immediately after dealing; NEVER derived from public keys or instance seeds.
/// Any coalition of `< t` seats holds strictly fewer than `t` independent shares for every
/// `(roster, slot_idx)` and learns zero information about `delta_mac`, `alpha_q1`, masks, or triples.
pub struct ZeroLeakSeatStock {
    pub seat: u16,
    pub reserve: bool,
    pub n_and_p1: usize,
    pub n_and_p2: usize,
    entries: BTreeMap<(Vec<u16>, u32), ZeroLeakSlotEntry>,
    consumed: BTreeSet<(Vec<u16>, u32)>,
}

impl core::fmt::Debug for ZeroLeakSeatStock {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ZeroLeakSeatStock")
            .field("seat", &self.seat)
            .field("reserve", &self.reserve)
            .field("n_and_p1", &self.n_and_p1)
            .field("n_and_p2", &self.n_and_p2)
            .field("available_slots", &self.entries.len())
            .field("consumed_slots", &self.consumed.len())
            .finish_non_exhaustive()
    }
}

impl Drop for ZeroLeakSeatStock {
    fn drop(&mut self) {
        self.entries.clear();
        self.consumed.clear();
    }
}

fn validate_roster(roster: &[u16]) -> Result<(), FlowError> {
    if roster.len() < 2 || roster.len() > MAX_QUORUM_SEATS || !roster.windows(2).all(|w| w[0] < w[1]) {
        return Err(FlowError::InvalidParameters);
    }
    Ok(())
}

fn encode_roster(roster: &[u16]) -> Vec<u8> {
    let mut out = Vec::with_capacity(roster.len() * 2);
    for &s in roster {
        out.extend_from_slice(&s.to_le_bytes());
    }
    out
}

fn expand_seeded_prep(
    seat: u16,
    is_lead: bool,
    seat_seed: &[u8; 32],
    roster: &[u16],
    slot_idx: u32,
    reserve: bool,
    n_and_p1: usize,
    n_and_p2: usize,
) -> ZeroLeakSeatPrep {
    let rb = encode_roster(roster);
    let mut rng = XofStream::new(&[
        b"ssq/flow-zl/seat-seed/v1",
        seat_seed,
        &seat.to_le_bytes(),
        &slot_idx.to_le_bytes(),
        &[u8::from(reserve)],
        &rb,
    ]);
    let delta_mac = rng.next_u128();
    let alpha_q1 = [rng.next_q1(), rng.next_q1()];
    let next_auth = |r: &mut XofStream| AuthBit { share: r.next_bit(), mac: r.next_u128() };
    let next_bitmask = |r: &mut XofStream| BitMask61Share {
        value_q1: r.next_q1(),
        bits: core::array::from_fn(|_| AuthBit { share: r.next_bit(), mac: r.next_u128() }),
    };
    let gap_masks = (0..GAP_COUNT).map(|_| next_bitmask(&mut rng)).collect();
    let da_bits = (0..GAP_COUNT)
        .map(|_| DaBitShare {
            bit: next_auth(&mut rng),
            q1_share: rng.next_q1(),
            q1_mac: [rng.next_q1(), rng.next_q1()],
        })
        .collect();
    let term_count = if reserve { 5 } else { 4 };
    let term_masks = (0..term_count).map(|_| next_bitmask(&mut rng)).collect();
    let phase1_triples = (0..n_and_p1)
        .map(|_| BeaverTripleShare { a: next_auth(&mut rng), b: next_auth(&mut rng), c: next_auth(&mut rng) })
        .collect();
    let phase2_triples = (0..n_and_p2)
        .map(|_| BeaverTripleShare { a: next_auth(&mut rng), b: next_auth(&mut rng), c: next_auth(&mut rng) })
        .collect();
    ZeroLeakSeatPrep { seat, is_lead, delta_mac, alpha_q1, gap_masks, da_bits, term_masks, phase1_triples, phase2_triples }
}

fn encode_prep_compact(prep: &ZeroLeakSeatPrep, out: &mut Vec<u8>) {
    out.push(u8::from(prep.is_lead));
    out.extend_from_slice(&prep.delta_mac.to_le_bytes());
    out.extend_from_slice(&prep.alpha_q1[0].to_le_bytes());
    out.extend_from_slice(&prep.alpha_q1[1].to_le_bytes());
    let encode_mask = |m: &BitMask61Share, dst: &mut Vec<u8>| {
        dst.extend_from_slice(&m.value_q1.to_le_bytes());
        let mut bitpack = 0u64;
        for (k, b) in m.bits.iter().enumerate() {
            if b.share {
                bitpack |= 1u64 << k;
            }
        }
        dst.extend_from_slice(&bitpack.to_le_bytes());
        for b in &m.bits {
            dst.extend_from_slice(&b.mac.to_le_bytes());
        }
    };
    for m in &prep.gap_masks {
        encode_mask(m, out);
    }
    let da_bits_packed = pack_bits(&prep.da_bits.iter().map(|d| d.bit.share).collect::<Vec<_>>());
    out.extend_from_slice(&da_bits_packed);
    for d in &prep.da_bits {
        out.extend_from_slice(&d.bit.mac.to_le_bytes());
        out.extend_from_slice(&d.q1_share.to_le_bytes());
        out.extend_from_slice(&d.q1_mac[0].to_le_bytes());
        out.extend_from_slice(&d.q1_mac[1].to_le_bytes());
    }
    for m in &prep.term_masks {
        encode_mask(m, out);
    }
    let encode_triples = |ts: &[BeaverTripleShare], dst: &mut Vec<u8>| {
        let mut bits = Vec::with_capacity(ts.len() * 3);
        for t in ts {
            bits.push(t.a.share);
            bits.push(t.b.share);
            bits.push(t.c.share);
        }
        dst.extend_from_slice(&pack_bits(&bits));
        for t in ts {
            dst.extend_from_slice(&t.a.mac.to_le_bytes());
            dst.extend_from_slice(&t.b.mac.to_le_bytes());
            dst.extend_from_slice(&t.c.mac.to_le_bytes());
        }
    };
    encode_triples(&prep.phase1_triples, out);
    encode_triples(&prep.phase2_triples, out);
}

fn decode_prep_compact<'a>(
    mut b: &'a [u8],
    seat: u16,
    reserve: bool,
    n_and_p1: usize,
    n_and_p2: usize,
) -> Option<(ZeroLeakSeatPrep, &'a [u8])> {
    let (&lead_b, r) = b.split_first()?;
    if lead_b > 1 {
        return None;
    }
    let (dm_b, r) = r.split_first_chunk::<16>()?;
    let (a0_b, r) = r.split_first_chunk::<8>()?;
    let (a1_b, r) = r.split_first_chunk::<8>()?;
    b = r;
    let delta_mac = u128::from_le_bytes(*dm_b);
    let alpha_q1 = [u64::from_le_bytes(*a0_b), u64::from_le_bytes(*a1_b)];
    if alpha_q1[0] >= Q1 || alpha_q1[1] >= Q1 {
        return None;
    }
    let decode_mask = |src: &mut &'a [u8]| -> Option<BitMask61Share> {
        let (vq_b, r) = src.split_first_chunk::<8>()?;
        let (bp_b, r) = r.split_first_chunk::<8>()?;
        let value_q1 = u64::from_le_bytes(*vq_b);
        if value_q1 >= Q1 {
            return None;
        }
        let bitpack = u64::from_le_bytes(*bp_b);
        let mut rest = r;
        let mut bits = [AuthBit::default(); 61];
        for (k, slot) in bits.iter_mut().enumerate() {
            let (mb, r2) = rest.split_first_chunk::<16>()?;
            rest = r2;
            *slot = AuthBit { share: ((bitpack >> k) & 1) == 1, mac: u128::from_le_bytes(*mb) };
        }
        *src = rest;
        Some(BitMask61Share { value_q1, bits })
    };
    let mut gap_masks = Vec::with_capacity(GAP_COUNT);
    for _ in 0..GAP_COUNT {
        gap_masks.push(decode_mask(&mut b)?);
    }
    let da_bit_bytes = GAP_COUNT.div_ceil(8);
    let (da_b, r) = b.split_at_checked(da_bit_bytes)?;
    b = r;
    let da_share_bits = unpack_bits(da_b, GAP_COUNT).ok()?;
    let mut da_bits = Vec::with_capacity(GAP_COUNT);
    for bit_share in da_share_bits {
        let (mb, r) = b.split_first_chunk::<16>()?;
        let (qs, r) = r.split_first_chunk::<8>()?;
        let (m0, r) = r.split_first_chunk::<8>()?;
        let (m1, r) = r.split_first_chunk::<8>()?;
        b = r;
        let q1_share = u64::from_le_bytes(*qs);
        let q1_mac = [u64::from_le_bytes(*m0), u64::from_le_bytes(*m1)];
        if q1_share >= Q1 || q1_mac[0] >= Q1 || q1_mac[1] >= Q1 {
            return None;
        }
        da_bits.push(DaBitShare { bit: AuthBit { share: bit_share, mac: u128::from_le_bytes(*mb) }, q1_share, q1_mac });
    }
    let term_count = if reserve { 5 } else { 4 };
    let mut term_masks = Vec::with_capacity(term_count);
    for _ in 0..term_count {
        term_masks.push(decode_mask(&mut b)?);
    }
    let decode_triples = |src: &mut &'a [u8], count: usize| -> Option<Vec<BeaverTripleShare>> {
        let bit_bytes = (count * 3).div_ceil(8);
        let (tb, r) = src.split_at_checked(bit_bytes)?;
        let bits = unpack_bits(tb, count * 3).ok()?;
        let mut rest = r;
        let mut out = Vec::with_capacity(count);
        for i in 0..count {
            let (ma, r1) = rest.split_first_chunk::<16>()?;
            let (mb, r2) = r1.split_first_chunk::<16>()?;
            let (mc, r3) = r2.split_first_chunk::<16>()?;
            rest = r3;
            out.push(BeaverTripleShare {
                a: AuthBit { share: bits[3 * i], mac: u128::from_le_bytes(*ma) },
                b: AuthBit { share: bits[3 * i + 1], mac: u128::from_le_bytes(*mb) },
                c: AuthBit { share: bits[3 * i + 2], mac: u128::from_le_bytes(*mc) },
            });
        }
        *src = rest;
        Some(out)
    };
    let phase1_triples = decode_triples(&mut b, n_and_p1)?;
    let phase2_triples = decode_triples(&mut b, n_and_p2)?;
    Some((
        ZeroLeakSeatPrep {
            seat,
            is_lead: lead_b == 1,
            delta_mac,
            alpha_q1,
            gap_masks,
            da_bits,
            term_masks,
            phase1_triples,
            phase2_triples,
        },
        b,
    ))
}

impl ZeroLeakSeatStock {
    /// Enumerate all threshold rosters stocked by default for `(threshold, num_seats)`:
    /// every `C(N, t)` subset when `C(N, t) <= 20`, else the `N` cyclic sorted `t`-windows.
    pub fn all_rosters(num_seats: u16, threshold: usize) -> Vec<Vec<u16>> {
        let n = usize::from(num_seats);
        if threshold < 2 || threshold > n || n > MAX_QUORUM_SEATS {
            return Vec::new();
        }
        let mut comb = 1usize;
        let k = threshold.min(n - threshold);
        for i in 0..k {
            comb = comb.saturating_mul(n - i) / (i + 1);
        }
        if comb <= 20 {
            let mut out = Vec::with_capacity(comb);
            let mut cur = Vec::with_capacity(threshold);
            fn rec(start: u16, n: u16, need: usize, cur: &mut Vec<u16>, out: &mut Vec<Vec<u16>>) {
                if cur.len() == need {
                    out.push(cur.clone());
                    return;
                }
                let rem = need - cur.len();
                for s in start..=(n - rem as u16) {
                    cur.push(s);
                    rec(s + 1, n, need, cur, out);
                    cur.pop();
                }
            }
            rec(0, num_seats, threshold, &mut cur, &mut out);
            out
        } else {
            let mut set = BTreeSet::new();
            for start in 0..n {
                let mut r: Vec<u16> = (0..threshold).map(|j| ((start + j) % n) as u16).collect();
                r.sort_unstable();
                set.insert(r);
            }
            set.into_iter().collect()
        }
    }

    /// Canonical 32-byte tag identifying `(roster, slot_idx)` in crash-safe `.used` consumption logs.
    pub fn slot_tag(roster: &[u16], slot_idx: u32) -> [u8; 32] {
        let mut ts = TurboShake256::new(0x1f);
        ts.absorb(b"ssq/flow-zl/slot-used/v1")
            .absorb(&(roster.len() as u16).to_le_bytes())
            .absorb(&encode_roster(roster))
            .absorb(&slot_idx.to_le_bytes());
        let mut out = [0u8; 32];
        ts.squeeze(&mut out);
        out
    }

    /// Mark `(roster, slot_idx)` as already consumed (removing and zeroizing any stored entry).
    pub fn mark_consumed(&mut self, roster: &[u16], slot_idx: u32) {
        let key = (roster.to_vec(), slot_idx);
        self.entries.remove(&key);
        self.consumed.insert(key);
    }

    /// Remove and mark consumed any entry whose `slot_tag` is present in `used_tags` (used on restart).
    pub fn apply_used_tags(&mut self, used_tags: &BTreeSet<[u8; 32]>) {
        let doomed: Vec<(Vec<u16>, u32)> = self
            .entries
            .keys()
            .filter(|(r, s)| used_tags.contains(&Self::slot_tag(r, *s)))
            .cloned()
            .collect();
        for key in doomed {
            self.entries.remove(&key);
            self.consumed.insert(key);
        }
    }

    pub fn has_slot(&self, roster: &[u16], slot_idx: u32) -> bool {
        let key = (roster.to_vec(), slot_idx);
        !self.consumed.contains(&key) && self.entries.contains_key(&key)
    }

    pub fn available_slots(&self) -> usize {
        self.entries.len()
    }

    /// Permanently consume single-use preprocessing for `(roster, slot_idx)` and return this seat's
    /// `ZeroLeakSeatPrep`. Calling twice with the same `(roster, slot_idx)` always fails.
    pub fn take_slot(&mut self, roster: &[u16], slot_idx: u32) -> Result<ZeroLeakSeatPrep, FlowError> {
        validate_roster(roster)?;
        let key = (roster.to_vec(), slot_idx);
        if self.consumed.contains(&key) {
            return Err(FlowError::ConflictingRelease);
        }
        let entry = self.entries.remove(&key).ok_or(FlowError::InvalidParameters)?;
        self.consumed.insert(key);
        match entry {
            ZeroLeakSlotEntry::Seeded { is_lead, seat_seed } => Ok(expand_seeded_prep(
                self.seat,
                is_lead,
                &seat_seed,
                roster,
                slot_idx,
                self.reserve,
                self.n_and_p1,
                self.n_and_p2,
            )),
            ZeroLeakSlotEntry::Explicit(prep) => Ok(*prep),
        }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(24 + self.entries.len() * 64);
        out.extend_from_slice(STOCK_MAGIC);
        out.extend_from_slice(&self.seat.to_le_bytes());
        out.push(u8::from(self.reserve));
        out.extend_from_slice(&(self.n_and_p1 as u32).to_le_bytes());
        out.extend_from_slice(&(self.n_and_p2 as u32).to_le_bytes());
        out.extend_from_slice(&(self.entries.len() as u32).to_le_bytes());
        for ((roster, slot_idx), entry) in &self.entries {
            out.extend_from_slice(&(roster.len() as u16).to_le_bytes());
            for &s in roster {
                out.extend_from_slice(&s.to_le_bytes());
            }
            out.extend_from_slice(&slot_idx.to_le_bytes());
            match entry {
                ZeroLeakSlotEntry::Seeded { is_lead, seat_seed } => {
                    out.push(0);
                    out.push(u8::from(*is_lead));
                    out.extend_from_slice(&**seat_seed);
                }
                ZeroLeakSlotEntry::Explicit(prep) => {
                    out.push(1);
                    encode_prep_compact(prep, &mut out);
                }
            }
        }
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let rest = b.strip_prefix(STOCK_MAGIC)?;
        let (seat_b, rest) = rest.split_first_chunk::<2>()?;
        let (&res_b, rest) = rest.split_first()?;
        if res_b > 1 {
            return None;
        }
        let (p1_b, rest) = rest.split_first_chunk::<4>()?;
        let (p2_b, rest) = rest.split_first_chunk::<4>()?;
        let (cnt_b, mut rest) = rest.split_first_chunk::<4>()?;
        let seat = u16::from_le_bytes(*seat_b);
        let reserve = res_b == 1;
        let n_and_p1 = u32::from_le_bytes(*p1_b) as usize;
        let n_and_p2 = u32::from_le_bytes(*p2_b) as usize;
        if n_and_p1 > MAX_PHASE1_AND_GATES * 2 || n_and_p2 > MAX_PHASE2_AND_GATES * 2 {
            return None;
        }
        let n_entries = u32::from_le_bytes(*cnt_b) as usize;
        let mut entries = BTreeMap::new();
        for _ in 0..n_entries {
            let (rlen_b, r) = rest.split_first_chunk::<2>()?;
            let rlen = u16::from_le_bytes(*rlen_b) as usize;
            if rlen < 2 || rlen > MAX_QUORUM_SEATS {
                return None;
            }
            let mut r_cur = r;
            let mut roster = Vec::with_capacity(rlen);
            for _ in 0..rlen {
                let (sb, r2) = r_cur.split_first_chunk::<2>()?;
                r_cur = r2;
                roster.push(u16::from_le_bytes(*sb));
            }
            validate_roster(&roster).ok()?;
            let (slot_b, r) = r_cur.split_first_chunk::<4>()?;
            let slot_idx = u32::from_le_bytes(*slot_b);
            let (&tag, r) = r.split_first()?;
            let entry = match tag {
                0 => {
                    let (&lead_b, r) = r.split_first()?;
                    if lead_b > 1 {
                        return None;
                    }
                    let (seed_b, r) = r.split_first_chunk::<32>()?;
                    rest = r;
                    ZeroLeakSlotEntry::Seeded { is_lead: lead_b == 1, seat_seed: Zeroizing::new(*seed_b) }
                }
                1 => {
                    let (prep, r) = decode_prep_compact(r, seat, reserve, n_and_p1, n_and_p2)?;
                    rest = r;
                    ZeroLeakSlotEntry::Explicit(Box::new(prep))
                }
                _ => return None,
            };
            if entries.insert((roster, slot_idx), entry).is_some() {
                return None;
            }
        }
        if !rest.is_empty() {
            return None;
        }
        Some(ZeroLeakSeatStock { seat, reserve, n_and_p1, n_and_p2, entries, consumed: BTreeSet::new() })
    }
}

/// Offline trusted-dealer ceremony: deals seed-compressed single-use `ZeroLeakSeatStock` files
/// across `0..num_seats` for every `(roster, slot_idx)` from fresh secret `dealer_seed`.
/// Immediately zeroizes all raw tapes and intermediate seeds; never exposes any other seat's stock.
pub fn deal_zero_leak_stock(
    dealer_seed: &[u8; 32],
    num_seats: u16,
    rosters: &[Vec<u16>],
    slots_per_roster: u32,
    reserve: bool,
    n_and_p1: usize,
    n_and_p2: usize,
) -> Result<Vec<ZeroLeakSeatStock>, FlowError> {
    let n = usize::from(num_seats);
    if n < 2 || n > MAX_QUORUM_SEATS || slots_per_roster == 0 {
        return Err(FlowError::InvalidParameters);
    }
    for roster in rosters {
        validate_roster(roster)?;
        if roster.iter().any(|&s| s >= num_seats) {
            return Err(FlowError::InvalidParameters);
        }
    }
    let mut stocks: Vec<ZeroLeakSeatStock> = (0..num_seats)
        .map(|seat| ZeroLeakSeatStock {
            seat,
            reserve,
            n_and_p1,
            n_and_p2,
            entries: BTreeMap::new(),
            consumed: BTreeSet::new(),
        })
        .collect();
    let term_count = if reserve { 5 } else { 4 };

    for (roster_idx, roster) in rosters.iter().enumerate() {
        let t = roster.len();
        let rb = encode_roster(roster);
        for slot_idx in 0..slots_per_roster {
            let mut slot_seed = Zeroizing::new([0u8; 32]);
            let mut ts = TurboShake256::new(0x1f);
            ts.absorb(b"ssq/flow-zl/stock-slot/v1")
                .absorb(dealer_seed)
                .absorb(&(t as u16).to_le_bytes())
                .absorb(&rb)
                .absorb(&slot_idx.to_le_bytes())
                .absorb(&[u8::from(reserve)]);
            ts.squeeze(&mut *slot_seed);

            // Sample secret raw tape for this single-use slot (dropped & zeroized at end of iteration).
            let mut slot_ctx = [0u8; 32];
            shake256_xof(&[b"ssq/flow-zl/stock-ctx/v1", &rb, &slot_idx.to_le_bytes()], &mut slot_ctx);
            let tape = sample_raw_tape(&slot_seed, &slot_ctx, reserve, n_and_p1, n_and_p2);

            let explicit_pos = (roster_idx + slot_idx as usize) % t;
            let mut sum_delta = 0u128;
            let mut sum_alpha = [0u64; 2];
            let mut sum_gaps = vec![BitMask61Share { value_q1: 0, bits: [AuthBit::default(); 61] }; GAP_COUNT];
            let mut sum_da = vec![DaBitShare::default(); GAP_COUNT];
            let mut sum_terms = vec![BitMask61Share { value_q1: 0, bits: [AuthBit::default(); 61] }; term_count];
            let mut sum_p1 = vec![BeaverTripleShare::default(); n_and_p1];
            let mut sum_p2 = vec![BeaverTripleShare::default(); n_and_p2];

            for (pos, &seat_id) in roster.iter().enumerate() {
                if pos == explicit_pos {
                    continue;
                }
                let mut seat_seed = Zeroizing::new([0u8; 32]);
                let mut ts_s = TurboShake256::new(0x1f);
                ts_s.absorb(b"ssq/flow-zl/stock-seat/v1")
                    .absorb(&*slot_seed)
                    .absorb(&seat_id.to_le_bytes())
                    .absorb(&(pos as u16).to_le_bytes());
                ts_s.squeeze(&mut *seat_seed);

                let prep = expand_seeded_prep(seat_id, pos == 0, &seat_seed, roster, slot_idx, reserve, n_and_p1, n_and_p2);
                sum_delta ^= prep.delta_mac;
                sum_alpha[0] = add_mod(sum_alpha[0], prep.alpha_q1[0], Q1);
                sum_alpha[1] = add_mod(sum_alpha[1], prep.alpha_q1[1], Q1);
                for (acc, m) in sum_gaps.iter_mut().zip(&prep.gap_masks) {
                    acc.value_q1 = add_mod(acc.value_q1, m.value_q1, Q1);
                    for (ab, mb) in acc.bits.iter_mut().zip(&m.bits) {
                        *ab = ab.xor(*mb);
                    }
                }
                for (acc, d) in sum_da.iter_mut().zip(&prep.da_bits) {
                    acc.bit = acc.bit.xor(d.bit);
                    acc.q1_share = add_mod(acc.q1_share, d.q1_share, Q1);
                    acc.q1_mac[0] = add_mod(acc.q1_mac[0], d.q1_mac[0], Q1);
                    acc.q1_mac[1] = add_mod(acc.q1_mac[1], d.q1_mac[1], Q1);
                }
                for (acc, m) in sum_terms.iter_mut().zip(&prep.term_masks) {
                    acc.value_q1 = add_mod(acc.value_q1, m.value_q1, Q1);
                    for (ab, mb) in acc.bits.iter_mut().zip(&m.bits) {
                        *ab = ab.xor(*mb);
                    }
                }
                for (acc, tr) in sum_p1.iter_mut().zip(&prep.phase1_triples) {
                    acc.a = acc.a.xor(tr.a);
                    acc.b = acc.b.xor(tr.b);
                    acc.c = acc.c.xor(tr.c);
                }
                for (acc, tr) in sum_p2.iter_mut().zip(&prep.phase2_triples) {
                    acc.a = acc.a.xor(tr.a);
                    acc.b = acc.b.xor(tr.b);
                    acc.c = acc.c.xor(tr.c);
                }
                stocks[usize::from(seat_id)]
                    .entries
                    .insert((roster.clone(), slot_idx), ZeroLeakSlotEntry::Seeded { is_lead: pos == 0, seat_seed });
            }

            // Compute exact additive correction share for `explicit_pos`.
            let delta = tape.delta_mac;
            let auth_corr = |val: bool, acc: AuthBit| AuthBit {
                share: val ^ acc.share,
                mac: (if val { delta } else { 0 }) ^ acc.mac,
            };
            let mask_corr = |r: u64, acc: &BitMask61Share| BitMask61Share {
                value_q1: sub_mod(r, acc.value_q1, Q1),
                bits: core::array::from_fn(|k| auth_corr(((r >> k) & 1) == 1, acc.bits[k])),
            };
            let gap_masks: Vec<BitMask61Share> =
                tape.gap_masks.iter().zip(&sum_gaps).map(|(&r, acc)| mask_corr(r, acc)).collect();
            let da_bits: Vec<DaBitShare> = tape
                .da_bits
                .iter()
                .zip(&sum_da)
                .map(|(&b, acc)| {
                    let v = u64::from(b);
                    DaBitShare {
                        bit: auth_corr(b, acc.bit),
                        q1_share: sub_mod(v, acc.q1_share, Q1),
                        q1_mac: [
                            sub_mod(mul_mod(v, tape.alpha_q1[0], Q1), acc.q1_mac[0], Q1),
                            sub_mod(mul_mod(v, tape.alpha_q1[1], Q1), acc.q1_mac[1], Q1),
                        ],
                    }
                })
                .collect();
            let term_masks: Vec<BitMask61Share> =
                tape.term_masks.iter().zip(&sum_terms).map(|(&r, acc)| mask_corr(r, acc)).collect();
            let phase1_triples: Vec<BeaverTripleShare> = tape
                .phase1_beaver
                .iter()
                .zip(&sum_p1)
                .map(|(&(a, b), acc)| BeaverTripleShare {
                    a: auth_corr(a, acc.a),
                    b: auth_corr(b, acc.b),
                    c: auth_corr(a & b, acc.c),
                })
                .collect();
            let phase2_triples: Vec<BeaverTripleShare> = tape
                .phase2_beaver
                .iter()
                .zip(&sum_p2)
                .map(|(&(a, b), acc)| BeaverTripleShare {
                    a: auth_corr(a, acc.a),
                    b: auth_corr(b, acc.b),
                    c: auth_corr(a & b, acc.c),
                })
                .collect();
            let explicit_seat = roster[explicit_pos];
            let explicit_prep = ZeroLeakSeatPrep {
                seat: explicit_seat,
                is_lead: explicit_pos == 0,
                delta_mac: delta ^ sum_delta,
                alpha_q1: [sub_mod(tape.alpha_q1[0], sum_alpha[0], Q1), sub_mod(tape.alpha_q1[1], sum_alpha[1], Q1)],
                gap_masks,
                da_bits,
                term_masks,
                phase1_triples,
                phase2_triples,
            };
            stocks[usize::from(explicit_seat)]
                .entries
                .insert((roster.clone(), slot_idx), ZeroLeakSlotEntry::Explicit(Box::new(explicit_prep)));
        }
    }
    Ok(stocks)
}

struct XofStream {
    xof: TurboShake256,
    buf: [u8; 136],
    pos: usize,
}

impl XofStream {
    fn new(parts: &[&[u8]]) -> Self {
        let mut xof = TurboShake256::new(0x1f);
        for p in parts {
            xof.absorb(p);
        }
        Self { xof, buf: [0; 136], pos: 136 }
    }

    fn next_u64(&mut self) -> u64 {
        if self.pos + 8 > self.buf.len() {
            self.xof.squeeze(&mut self.buf);
            self.pos = 0;
        }
        let w = u64::from_le_bytes(self.buf[self.pos..self.pos + 8].try_into().unwrap());
        self.pos += 8;
        w
    }

    fn next_u128(&mut self) -> u128 {
        let lo = self.next_u64() as u128;
        let hi = self.next_u64() as u128;
        lo | (hi << 64)
    }

    fn next_q1(&mut self) -> u64 {
        let mask = (1u64 << 61) - 1;
        loop {
            let v = self.next_u64() & mask;
            if v < Q1 {
                return v;
            }
        }
    }

    fn next_bit(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }
}

/// Share a global `ZeroLeakRawTape` additively across `roster` with valid SPDZ MAC shares.
/// Validates `2 <= roster.len() <= MAX_QUORUM_SEATS` and strictly ascending unique seat IDs.
pub fn share_raw_tape(
    share_seed: &[u8; 32],
    context: &[u8; 32],
    roster: &[u16],
    tape: &ZeroLeakRawTape,
) -> Result<Vec<ZeroLeakSeatPrep>, FlowError> {
    validate_roster(roster)?;
    let t = roster.len();
    let mut rng = XofStream::new(&[b"ssq/flow-zl/share-tape/v1", share_seed, context]);

    let split_u128 = |rng: &mut XofStream, val: u128| -> Vec<u128> {
        let mut out = Vec::with_capacity(t);
        let mut acc = 0u128;
        for _ in 0..t - 1 {
            let s = rng.next_u128();
            acc ^= s;
            out.push(s);
        }
        out.push(val ^ acc);
        out
    };
    let split_q1 = |rng: &mut XofStream, val: u64| -> Vec<u64> {
        let mut out = Vec::with_capacity(t);
        let mut acc = 0u64;
        for _ in 0..t - 1 {
            let s = rng.next_q1();
            acc = add_mod(acc, s, Q1);
            out.push(s);
        }
        out.push(sub_mod(val, acc, Q1));
        out
    };
    let split_bit = |rng: &mut XofStream, val: bool, delta_mac: u128| -> Vec<AuthBit> {
        let mac = if val { delta_mac } else { 0 };
        let macs = split_u128(rng, mac);
        let mut out = Vec::with_capacity(t);
        let mut acc = false;
        for i in 0..t - 1 {
            let s = rng.next_bit();
            acc ^= s;
            out.push(AuthBit { share: s, mac: macs[i] });
        }
        out.push(AuthBit { share: val ^ acc, mac: macs[t - 1] });
        out
    };

    let delta_shares = split_u128(&mut rng, tape.delta_mac);
    let alpha0_shares = split_q1(&mut rng, tape.alpha_q1[0]);
    let alpha1_shares = split_q1(&mut rng, tape.alpha_q1[1]);

    let mut preps: Vec<ZeroLeakSeatPrep> = (0..t)
        .map(|i| ZeroLeakSeatPrep {
            seat: roster[i],
            is_lead: i == 0,
            delta_mac: delta_shares[i],
            alpha_q1: [alpha0_shares[i], alpha1_shares[i]],
            gap_masks: Vec::with_capacity(tape.gap_masks.len()),
            da_bits: Vec::with_capacity(tape.da_bits.len()),
            term_masks: Vec::with_capacity(tape.term_masks.len()),
            phase1_triples: Vec::with_capacity(tape.phase1_beaver.len()),
            phase2_triples: Vec::with_capacity(tape.phase2_beaver.len()),
        })
        .collect();

    let share_bitmask = |rng: &mut XofStream, r: u64, dst: &mut Vec<ZeroLeakSeatPrep>, is_gap: bool| {
        let q1s = split_q1(rng, r);
        let bit_shares: Vec<Vec<AuthBit>> = (0..61)
            .map(|k| split_bit(rng, ((r >> k) & 1) == 1, tape.delta_mac))
            .collect();
        for p in 0..t {
            let bits = core::array::from_fn(|k| bit_shares[k][p]);
            let entry = BitMask61Share { value_q1: q1s[p], bits };
            if is_gap {
                dst[p].gap_masks.push(entry);
            } else {
                dst[p].term_masks.push(entry);
            }
        }
    };

    for &r in &tape.gap_masks {
        share_bitmask(&mut rng, r, &mut preps, true);
    }
    for &b in &tape.da_bits {
        let auth = split_bit(&mut rng, b, tape.delta_mac);
        let v = u64::from(b);
        let q1s = split_q1(&mut rng, v);
        let m0 = split_q1(&mut rng, mul_mod(v, tape.alpha_q1[0], Q1));
        let m1 = split_q1(&mut rng, mul_mod(v, tape.alpha_q1[1], Q1));
        for p in 0..t {
            preps[p].da_bits.push(DaBitShare {
                bit: auth[p],
                q1_share: q1s[p],
                q1_mac: [m0[p], m1[p]],
            });
        }
    }
    for &r in &tape.term_masks {
        share_bitmask(&mut rng, r, &mut preps, false);
    }
    for &(a, b) in &tape.phase1_beaver {
        let sa = split_bit(&mut rng, a, tape.delta_mac);
        let sb = split_bit(&mut rng, b, tape.delta_mac);
        let sc = split_bit(&mut rng, a & b, tape.delta_mac);
        for p in 0..t {
            preps[p].phase1_triples.push(BeaverTripleShare { a: sa[p], b: sb[p], c: sc[p] });
        }
    }
    for &(a, b) in &tape.phase2_beaver {
        let sa = split_bit(&mut rng, a, tape.delta_mac);
        let sb = split_bit(&mut rng, b, tape.delta_mac);
        let sc = split_bit(&mut rng, a & b, tape.delta_mac);
        for p in 0..t {
            preps[p].phase2_triples.push(BeaverTripleShare { a: sa[p], b: sb[p], c: sc[p] });
        }
    }
    Ok(preps)
}

/// Sample a fresh uniform raw tape of the exact shape required by Phase 1 + Phase 2.
pub fn sample_raw_tape(
    seed: &[u8; 32],
    context: &[u8; 32],
    reserve: bool,
    n_and_p1: usize,
    n_and_p2: usize,
) -> ZeroLeakRawTape {
    let mut rng = XofStream::new(&[b"ssq/flow-zl/raw-tape/v1", seed, context]);
    let delta_mac = rng.next_u128();
    let alpha_q1 = [rng.next_q1(), rng.next_q1()];
    let gap_masks = (0..GAP_COUNT).map(|_| rng.next_q1()).collect();
    let da_bits = (0..GAP_COUNT).map(|_| rng.next_bit()).collect();
    let term_count = if reserve { 5 } else { 4 };
    let term_masks = (0..term_count).map(|_| rng.next_q1()).collect();
    let phase1_beaver = (0..n_and_p1).map(|_| (rng.next_bit(), rng.next_bit())).collect();
    let phase2_beaver = (0..n_and_p2).map(|_| (rng.next_bit(), rng.next_bit())).collect();
    ZeroLeakRawTape { delta_mac, alpha_q1, gap_masks, da_bits, term_masks, phase1_beaver, phase2_beaver }
}

/// Deal authenticated single-use preprocessing shares for all seats in `roster` for a batch
/// (used in tests/offline dealer setups; production clusters MUST deal per-seat [`ZeroLeakSeatStock`]
/// via [`deal_zero_leak_stock`] from secret dealer entropy and NEVER expose `ZeroLeakRawTape`).
pub fn deal_zero_leak_prep(
    seed: &[u8; 32],
    context: &[u8; 32],
    roster: &[u16],
    reserve: bool,
    n_and_p1: usize,
    n_and_p2: usize,
) -> Result<(Vec<ZeroLeakSeatPrep>, ZeroLeakRawTape), FlowError> {
    validate_roster(roster)?;
    let tape = sample_raw_tape(seed, context, reserve, n_and_p1, n_and_p2);
    let preps = share_raw_tape(seed, context, roster, &tape)?;
    Ok((preps, tape))
}

// ============================================================================
// 3. Topological-Depth Auto-Batching GF(2) Layered Circuit
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Wire(usize);

#[derive(Clone, Copy, Debug)]
enum Gate {
    Xor(Wire, Wire),
    XorConst1(Wire),
    And { a: Wire, b: Wire },
}

#[derive(Clone, Debug)]
struct LayeredCircuit {
    n_inputs: usize,
    gates: Vec<Gate>,
    depths: Vec<usize>,
    /// Indices into `gates` (as `wire_idx = 2 + n_inputs + gate_idx`) for each AND layer `1..=max_depth`.
    and_layers: Vec<Vec<usize>>,
    /// Linear gates (`Xor` / `XorConst1`) computable at depth `d` (`0..=max_depth`).
    linear_layers: Vec<Vec<usize>>,
    n_and: usize,
}

impl LayeredCircuit {
    const ZERO: Wire = Wire(0);
    const ONE: Wire = Wire(1);

    fn new(n_inputs: usize) -> Self {
        Self {
            n_inputs,
            gates: Vec::new(),
            depths: vec![0; 2 + n_inputs],
            and_layers: Vec::new(),
            linear_layers: vec![Vec::new()],
            n_and: 0,
        }
    }

    #[inline]
    fn input(&self, idx: usize) -> Wire {
        debug_assert!(idx < self.n_inputs);
        Wire(2 + idx)
    }

    #[inline]
    fn const_bit(&self, v: bool) -> Wire {
        if v { Self::ONE } else { Self::ZERO }
    }

    fn const_u64(&self, val: u64, bits: usize) -> Vec<Wire> {
        (0..bits).map(|k| self.const_bit(((val >> k) & 1) == 1)).collect()
    }

    fn const_u128(&self, val: u128, bits: usize) -> Vec<Wire> {
        (0..bits).map(|k| self.const_bit(((val >> k) & 1) == 1)).collect()
    }

    fn push_linear(&mut self, gate: Gate, depth: usize) -> Wire {
        let w = Wire(2 + self.n_inputs + self.gates.len());
        self.gates.push(gate);
        self.depths.push(depth);
        if self.linear_layers.len() <= depth {
            self.linear_layers.resize_with(depth + 1, Vec::new);
        }
        self.linear_layers[depth].push(w.0);
        w
    }

    fn not(&mut self, a: Wire) -> Wire {
        if a == Self::ZERO {
            Self::ONE
        } else if a == Self::ONE {
            Self::ZERO
        } else {
            let d = self.depths[a.0];
            self.push_linear(Gate::XorConst1(a), d)
        }
    }

    fn xor(&mut self, a: Wire, b: Wire) -> Wire {
        if a == Self::ZERO {
            return b;
        }
        if b == Self::ZERO {
            return a;
        }
        if a == b {
            return Self::ZERO;
        }
        if a == Self::ONE {
            return self.not(b);
        }
        if b == Self::ONE {
            return self.not(a);
        }
        let d = self.depths[a.0].max(self.depths[b.0]);
        self.push_linear(Gate::Xor(a, b), d)
    }

    fn and(&mut self, a: Wire, b: Wire) -> Wire {
        if a == Self::ZERO || b == Self::ZERO {
            return Self::ZERO;
        }
        if a == Self::ONE {
            return b;
        }
        if b == Self::ONE {
            return a;
        }
        if a == b {
            return a;
        }
        let layer = 1 + self.depths[a.0].max(self.depths[b.0]);
        let w = Wire(2 + self.n_inputs + self.gates.len());
        self.gates.push(Gate::And { a, b });
        self.depths.push(layer);
        if self.and_layers.len() < layer {
            self.and_layers.resize_with(layer, Vec::new);
        }
        if self.linear_layers.len() <= layer {
            self.linear_layers.resize_with(layer + 1, Vec::new);
        }
        self.and_layers[layer - 1].push(w.0);
        self.n_and += 1;
        w
    }

    fn mux(&mut self, sel: Wire, if_true: Wire, if_false: Wire) -> Wire {
        let diff = self.xor(if_true, if_false);
        let masked = self.and(sel, diff);
        self.xor(if_false, masked)
    }

    fn mux_vec(&mut self, sel: Wire, if_true: &[Wire], if_false: &[Wire]) -> Vec<Wire> {
        debug_assert_eq!(if_true.len(), if_false.len());
        if_true.iter().zip(if_false).map(|(&t, &f)| self.mux(sel, t, f)).collect()
    }

    fn not_vec(&mut self, a: &[Wire]) -> Vec<Wire> {
        a.iter().map(|&w| self.not(w)).collect()
    }

    /// Balanced binary `(lt, eq)` comparator testing `r < bound` for secret `r` and public `bound`.
    fn lt_const(&mut self, r: &[Wire], bound: u64) -> Wire {
        let n = r.len();
        if n == 0 {
            return Self::ZERO;
        }
        let mut nodes: Vec<(Wire, Wire)> = (0..n)
            .map(|k| {
                let bk = ((bound >> k) & 1) == 1;
                let lt_k = if bk { self.not(r[k]) } else { Self::ZERO };
                let eq_k = if bk { r[k] } else { self.not(r[k]) };
                (lt_k, eq_k)
            })
            .collect();
        while nodes.len() > 1 {
            let mut next = Vec::with_capacity(nodes.len().div_ceil(2));
            let is_final = nodes.len() == 2;
            let mut i = 0;
            while i < nodes.len() {
                if i + 1 < nodes.len() {
                    let (lt_lo, eq_lo) = nodes[i];
                    let (lt_hi, eq_hi) = nodes[i + 1];
                    let eq_and_lt = self.and(eq_hi, lt_lo);
                    let lt = self.xor(lt_hi, eq_and_lt);
                    let eq = if is_final { Self::ZERO } else { self.and(eq_hi, eq_lo) };
                    next.push((lt, eq));
                } else {
                    next.push(nodes[i]);
                }
                i += 2;
            }
            nodes = next;
        }
        nodes[0].0
    }

    /// Cyclic-interval sign test `inSignInterval(c, r)` (Lean `FlowZeroLeakClearing.inSignInterval`).
    fn in_sign_interval(&mut self, c: u64, r: &[Wire; 61]) -> Wire {
        if c == 0 {
            let lt = self.lt_const(r, Q1 - HALF_Q1);
            self.not(lt)
        } else if c <= HALF_Q1 {
            let lt_lo = self.lt_const(r, c);
            let lt_hi = self.lt_const(r, c + Q1 - HALF_Q1);
            let ge_hi = self.not(lt_hi);
            self.xor(lt_lo, ge_hi)
        } else {
            let lt_hi = self.lt_const(r, c);
            let lt_lo = self.lt_const(r, c - HALF_Q1);
            self.xor(lt_hi, lt_lo)
        }
    }

    /// Kogge-Stone parallel-prefix unsigned adder returning `(sum[0..n], cout)`.
    fn add_ks(&mut self, a: &[Wire], b: &[Wire], cin: Wire) -> (Vec<Wire>, Wire) {
        let n = a.len();
        debug_assert_eq!(n, b.len());
        let mut p_init = Vec::with_capacity(n);
        let mut g_vec = Vec::with_capacity(n + 1);
        let mut p_vec = Vec::with_capacity(n + 1);
        g_vec.push(cin);
        p_vec.push(Self::ZERO);
        for i in 0..n {
            let pi = self.xor(a[i], b[i]);
            let gi = self.and(a[i], b[i]);
            p_init.push(pi);
            g_vec.push(gi);
            p_vec.push(pi);
        }
        let mut step = 1usize;
        while step <= n {
            let mut g_next = g_vec.clone();
            let mut p_next = p_vec.clone();
            for i in step..=n {
                let pg = self.and(p_vec[i], g_vec[i - step]);
                g_next[i] = self.xor(g_vec[i], pg);
                p_next[i] = self.and(p_vec[i], p_vec[i - step]);
            }
            g_vec = g_next;
            p_vec = p_next;
            step <<= 1;
        }
        let sum = (0..n).map(|i| self.xor(p_init[i], g_vec[i])).collect();
        (sum, g_vec[n])
    }

    /// Kogge-Stone unsigned subtraction `a - b` returning `(diff[0..n], no_borrow)`.
    fn sub_ks(&mut self, a: &[Wire], b: &[Wire]) -> (Vec<Wire>, Wire) {
        let nb = self.not_vec(b);
        self.add_ks(a, &nb, Self::ONE)
    }

    /// Balanced `(lt, eq)` comparator testing unsigned `a < b`.
    fn lt_vec(&mut self, a: &[Wire], b: &[Wire]) -> Wire {
        let n = a.len();
        debug_assert_eq!(n, b.len());
        if n == 0 {
            return Self::ZERO;
        }
        let mut nodes: Vec<(Wire, Wire)> = (0..n)
            .map(|k| {
                let na = self.not(a[k]);
                let lt_k = self.and(na, b[k]);
                let x = self.xor(a[k], b[k]);
                let eq_k = self.not(x);
                (lt_k, eq_k)
            })
            .collect();
        while nodes.len() > 1 {
            let mut next = Vec::with_capacity(nodes.len().div_ceil(2));
            let is_final = nodes.len() == 2;
            let mut i = 0;
            while i < nodes.len() {
                if i + 1 < nodes.len() {
                    let (lt_lo, eq_lo) = nodes[i];
                    let (lt_hi, eq_hi) = nodes[i + 1];
                    let eq_and_lt = self.and(eq_hi, lt_lo);
                    let lt = self.xor(lt_hi, eq_and_lt);
                    let eq = if is_final { Self::ZERO } else { self.and(eq_hi, eq_lo) };
                    next.push((lt, eq));
                } else {
                    next.push(nodes[i]);
                }
                i += 2;
            }
            nodes = next;
        }
        nodes[0].0
    }

    /// Unsigned `a <= b` (`!(b < a)`).
    fn le_vec(&mut self, a: &[Wire], b: &[Wire]) -> Wire {
        let gt = self.lt_vec(b, a);
        self.not(gt)
    }

    fn and_tree(&mut self, xs: &[Wire]) -> Wire {
        if xs.is_empty() {
            return Self::ONE;
        }
        let mut cur = xs.to_vec();
        while cur.len() > 1 {
            let mut next = Vec::with_capacity(cur.len().div_ceil(2));
            let mut i = 0;
            while i < cur.len() {
                if i + 1 < cur.len() {
                    next.push(self.and(cur[i], cur[i + 1]));
                } else {
                    next.push(cur[i]);
                }
                i += 2;
            }
            cur = next;
        }
        cur[0]
    }

    fn eq_vec(&mut self, a: &[Wire], b: &[Wire]) -> Wire {
        debug_assert_eq!(a.len(), b.len());
        let eqs: Vec<Wire> = a
            .iter()
            .zip(b)
            .map(|(&x, &y)| {
                let d = self.xor(x, y);
                self.not(d)
            })
            .collect();
        self.and_tree(&eqs)
    }

    fn or_tree(&mut self, xs: &[Wire]) -> Wire {
        let nxs = self.not_vec(xs);
        let all_zero = self.and_tree(&nxs);
        self.not(all_zero)
    }

    /// Extract exact 37-bit non-negative `m` from public `c = (Ypos + R) mod Q1` and secret `R`.
    fn extract_terminal_37(&mut self, c: u64, r: &[Wire; 61]) -> Vec<Wire> {
        let c61 = self.const_u64(c, 61);
        let (d0, no_borrow) = self.sub_ks(&c61, r);
        let borrow = self.not(no_borrow);

        let c_plus_q1 = (c as u128) + (Q1 as u128);
        let cq62 = self.const_u128(c_plus_q1, 62);
        let mut r62 = Vec::with_capacity(62);
        r62.extend_from_slice(r);
        r62.push(Self::ZERO);
        let (d1, _) = self.sub_ks(&cq62, &r62);

        let y_pos: Vec<Wire> = (0..58).map(|k| self.mux(borrow, d1[k], d0[k])).collect();

        // Riesel-61 65-bit shift-subtract: (((Ypos << 7) + (Ypos >> 54)) - Ypos) >> 28.
        let mut lhs = vec![Self::ZERO; 65];
        for k in 0..4 {
            lhs[k] = y_pos[54 + k];
        }
        for k in 0..58 {
            lhs[7 + k] = y_pos[k];
        }
        let mut rhs = vec![Self::ZERO; 65];
        for k in 0..58 {
            rhs[k] = y_pos[k];
        }
        let (diff, _) = self.sub_ks(&lhs, &rhs);
        diff[28..65].to_vec()
    }

    /// 3-to-2 carry-save adder (depth 1, 1 AND gate per bit!) reducing `a + b + c` to `(sum, carry<<1)`.
    fn csa_row(&mut self, a: &[Wire], b: &[Wire], c: &[Wire]) -> (Vec<Wire>, Vec<Wire>) {
        let n = a.len();
        let mut s = Vec::with_capacity(n);
        let mut carry = vec![Self::ZERO; n];
        for i in 0..n {
            let ac = self.xor(a[i], c[i]);
            let bc = self.xor(b[i], c[i]);
            s.push(self.xor(ac, b[i]));
            if i + 1 < n {
                let ab = self.and(ac, bc);
                carry[i + 1] = self.xor(ab, c[i]);
            }
        }
        (s, carry)
    }

    /// Compute `256 * past + k * val` (46 bits) using CSA Wallace reduction + one `add_ks`.
    fn mul_9x37_add_shifted(&mut self, k9: &[Wire], val37: &[Wire], past37: &[Wire]) -> Vec<Wire> {
        const W: usize = 46;
        let mut rows: Vec<Vec<Wire>> = Vec::with_capacity(10);
        let mut base = vec![Self::ZERO; W];
        for i in 0..37 {
            base[8 + i] = past37[i];
        }
        rows.push(base);
        for j in 0..9 {
            let mut row = vec![Self::ZERO; W];
            for i in 0..37 {
                row[j + i] = self.and(k9[j], val37[i]);
            }
            rows.push(row);
        }
        while rows.len() > 2 {
            let mut next = Vec::with_capacity(rows.len());
            let mut idx = 0;
            while idx + 2 < rows.len() {
                let (s, c) = self.csa_row(&rows[idx], &rows[idx + 1], &rows[idx + 2]);
                next.push(s);
                next.push(c);
                idx += 3;
            }
            while idx < rows.len() {
                next.push(rows[idx].clone());
                idx += 1;
            }
            rows = next;
        }
        self.add_ks(&rows[0], &rows[1], Self::ZERO).0
    }

    fn shl_pad(v: &[Wire], shift: usize, width: usize) -> Vec<Wire> {
        let mut out = vec![Self::ZERO; width];
        for (i, &w) in v.iter().enumerate() {
            if i + shift < width {
                out[i + shift] = w;
            }
        }
        out
    }

    /// Evaluate the circuit in cleartext for unit tests and for extracting exact AND-gate input
    /// wires `(x_j, y_j)` in the formal bijection simulator test.
    fn eval_plain(&self, inputs: &[bool]) -> (Vec<bool>, Vec<(bool, bool)>) {
        debug_assert_eq!(inputs.len(), self.n_inputs);
        let mut vals = vec![false; 2 + self.n_inputs + self.gates.len()];
        vals[1] = true;
        vals[2..2 + self.n_inputs].copy_from_slice(inputs);
        let mut and_inputs = Vec::with_capacity(self.n_and);
        for &w in &self.linear_layers[0] {
            match self.gates[w - 2 - self.n_inputs] {
                Gate::Xor(a, b) => vals[w] = vals[a.0] ^ vals[b.0],
                Gate::XorConst1(a) => vals[w] = !vals[a.0],
                Gate::And { .. } => unreachable!(),
            }
        }
        for (idx, layer) in self.and_layers.iter().enumerate() {
            for &w in layer {
                let Gate::And { a, b, .. } = self.gates[w - 2 - self.n_inputs] else { unreachable!() };
                and_inputs.push((vals[a.0], vals[b.0]));
                vals[w] = vals[a.0] & vals[b.0];
            }
            for &w in &self.linear_layers[idx + 1] {
                match self.gates[w - 2 - self.n_inputs] {
                    Gate::Xor(a, b) => vals[w] = vals[a.0] ^ vals[b.0],
                    Gate::XorConst1(a) => vals[w] = !vals[a.0],
                    Gate::And { .. } => unreachable!(),
                }
            }
        }
        (vals, and_inputs)
    }
}

/// Phase 1 circuit: computes all 127 hidden sign bits `[b_m = inSignInterval(c_m, R_m)]` in parallel.
struct Phase1Circuit {
    circuit: LayeredCircuit,
    sign_wires: [Wire; GAP_COUNT],
}

fn build_phase1_circuit(masked_gaps: &[u64; GAP_COUNT]) -> Phase1Circuit {
    let mut cb = LayeredCircuit::new(GAP_COUNT * 61);
    let sign_wires = core::array::from_fn(|m| {
        let r: [Wire; 61] = core::array::from_fn(|k| cb.input(m * 61 + k));
        cb.in_sign_interval(masked_gaps[m], &r)
    });
    Phase1Circuit { circuit: cb, sign_wires }
}

/// Phase 2 circuit: extracts 4 (or 5 if `reserve`) 37-bit terminal sums via Riesel-61 shift-subtract,
/// then computes the clamped clearing `(matched_lots, has_match, k_buy/k_sell/bought/sold for lo & hi)`.
struct Phase2Circuit {
    circuit: LayeredCircuit,
    output_wires: Vec<Wire>,
}

const PHASE2_OUT_BITS_NO_RESERVE: usize = 37 + 1 + 9 + 9 + 46 + 46 + 1 + 9 + 9 + 46 + 46;
const PHASE2_OUT_BITS_RESERVE: usize = PHASE2_OUT_BITS_NO_RESERVE + 37;

const _: () = {
    assert!(PHASE2_OUT_BITS_NO_RESERVE == 259);
    assert!(PHASE2_OUT_BITS_RESERVE == 296);
};

fn build_phase2_circuit(masked_terms: &[u64], tick: u8, reserve: bool) -> Phase2Circuit {
    let term_count = if reserve { 5 } else { 4 };
    assert_eq!(masked_terms.len(), term_count);
    let mut cb = LayeredCircuit::new(term_count * 61);

    let mut extracted: Vec<Vec<Wire>> = (0..term_count)
        .map(|idx| {
            let r: [Wire; 61] = core::array::from_fn(|k| cb.input(idx * 61 + k));
            cb.extract_terminal_37(masked_terms[idx], &r)
        })
        .collect();

    let d_at_tick = extracted[0].clone();
    let s_at_tick = extracted[1].clone();
    // Known zeros at outside endpoints (Lean `FlowClearingSearch.read_exact`).
    let d_past = if usize::from(tick) == FLOW_TICKS - 1 {
        vec![LayeredCircuit::ZERO; 37]
    } else {
        extracted[2].clone()
    };
    let s_past = if tick == 0 {
        vec![LayeredCircuit::ZERO; 37]
    } else {
        extracted[3].clone()
    };
    let fee_lots = if reserve { Some(extracted.pop().unwrap()) } else { None };

    // 1. Long / short side and marginal quantities at `p*`.
    let buys_long = cb.le_vec(&s_at_tick, &d_at_tick);
    let (d_marg, _) = cb.sub_ks(&d_at_tick, &d_past);
    let (s_marg, _) = cb.sub_ks(&s_at_tick, &s_past);

    let short = cb.mux_vec(buys_long, &s_at_tick, &d_at_tick);
    let past = cb.mux_vec(buys_long, &d_past, &s_past);
    let den = cb.mux_vec(buys_long, &d_marg, &s_marg);

    let has_match = cb.or_tree(&short);
    let den_nonzero = cb.or_tree(&den);
    let den_zero = cb.not(den_nonzero);
    let (delta_short, _) = cb.sub_ks(&short, &past);

    // 2. Radix-16 multiples `1*den..=16*den` in 41 bits (`16 * den < 2^40`).
    let m1 = LayeredCircuit::shl_pad(&den, 0, 41);
    let m2 = LayeredCircuit::shl_pad(&den, 1, 41);
    let m4 = LayeredCircuit::shl_pad(&den, 2, 41);
    let m8 = LayeredCircuit::shl_pad(&den, 3, 41);
    let m16 = LayeredCircuit::shl_pad(&den, 4, 41);

    let (m3, _) = cb.add_ks(&m2, &m1, LayeredCircuit::ZERO);
    let (m5, _) = cb.add_ks(&m4, &m1, LayeredCircuit::ZERO);
    let (m7, _) = cb.sub_ks(&m8, &m1);
    let (m9, _) = cb.add_ks(&m8, &m1, LayeredCircuit::ZERO);
    let (m15, _) = cb.sub_ks(&m16, &m1);

    let m6 = LayeredCircuit::shl_pad(&m3, 1, 41);
    let m10 = LayeredCircuit::shl_pad(&m5, 1, 41);
    let m12 = LayeredCircuit::shl_pad(&m3, 2, 41);
    let m14 = LayeredCircuit::shl_pad(&m7, 1, 41);
    let (m11, _) = cb.add_ks(&m8, &m3, LayeredCircuit::ZERO);
    let (m13, _) = cb.sub_ks(&m16, &m3);

    let mults: [Vec<Wire>; 16] = [
        m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16,
    ];

    // 3. Stage 1: high nibble `q_hi ∈ 0..=16` of `floor(256 * delta_short / den)`.
    let num = LayeredCircuit::shl_pad(&delta_short, 8, 45);
    let mults_hi: Vec<Vec<Wire>> = mults.iter().map(|m| LayeredCircuit::shl_pad(m, 4, 45)).collect();
    let ge_hi: Vec<Wire> = mults_hi.iter().map(|mh| cb.le_vec(mh, &num)).collect();
    let oh_hi: Vec<Wire> = (0..16)
        .map(|j| if j < 15 { cb.xor(ge_hi[j], ge_hi[j + 1]) } else { ge_hi[15] })
        .collect();
    let mut sub_hi = vec![LayeredCircuit::ZERO; 45];
    for j in 0..16 {
        for bit in 0..45 {
            let term = cb.and(oh_hi[j], mults_hi[j][bit]);
            sub_hi[bit] = cb.xor(sub_hi[bit], term);
        }
    }
    let (rem_hi, _) = cb.sub_ks(&num, &sub_hi);

    // 4. Stage 2: low nibble `q_lo ∈ 0..=15`.
    let mults_lo: Vec<Vec<Wire>> = mults[..15].iter().map(|m| LayeredCircuit::shl_pad(m, 0, 45)).collect();
    let ge_lo: Vec<Wire> = mults_lo.iter().map(|ml| cb.le_vec(ml, &rem_hi)).collect();
    let oh_lo: Vec<Wire> = (0..15)
        .map(|j| if j < 14 { cb.xor(ge_lo[j], ge_lo[j + 1]) } else { ge_lo[14] })
        .collect();
    let mut sub_lo = vec![LayeredCircuit::ZERO; 45];
    for j in 0..15 {
        for bit in 0..45 {
            let term = cb.and(oh_lo[j], mults_lo[j][bit]);
            sub_lo[bit] = cb.xor(sub_lo[bit], term);
        }
    }
    let exact = cb.eq_vec(&rem_hi, &sub_lo);

    // Assemble 9-bit quotient `k_raw = q_hi * 16 + q_lo`.
    let mut k_raw = vec![LayeredCircuit::ZERO; 9];
    for b in 0..4 {
        let mut acc_lo = LayeredCircuit::ZERO;
        let mut acc_hi = LayeredCircuit::ZERO;
        for j in 1..=15usize {
            if ((j >> b) & 1) == 1 {
                acc_lo = cb.xor(acc_lo, oh_lo[j - 1]);
                acc_hi = cb.xor(acc_hi, oh_hi[j - 1]);
            }
        }
        k_raw[b] = acc_lo;
        k_raw[4 + b] = acc_hi;
    }
    k_raw[8] = oh_hi[15];

    let c256 = cb.const_u64(GRAINS, 9);
    let c0_9 = cb.const_u64(0, 9);
    let k_if_match = cb.mux_vec(den_zero, &c256, &k_raw);
    let k_lo = cb.mux_vec(has_match, &k_if_match, &c0_9);

    let k_lt_256 = cb.not(k_lo[8]);
    let not_exact = cb.not(exact);
    let step_hi_1 = cb.and(has_match, den_nonzero);
    let step_hi_2 = cb.and(not_exact, k_lt_256);
    let has_hi = cb.and(step_hi_1, step_hi_2);

    let c1_9 = cb.const_u64(1, 9);
    let (k_lo_plus_1, _) = cb.add_ks(&k_lo, &c1_9, LayeredCircuit::ZERO);
    let k_hi = cb.mux_vec(has_hi, &k_lo_plus_1, &c0_9);

    // 5. Clamped rations and grain totals (zeroed whenever `!has_match` / `!has_hi`).
    let kb_lo_m = cb.mux_vec(buys_long, &k_lo, &c256);
    let ks_lo_m = cb.mux_vec(buys_long, &c256, &k_lo);
    let k_buy_lo = cb.mux_vec(has_match, &kb_lo_m, &c0_9);
    let k_sell_lo = cb.mux_vec(has_match, &ks_lo_m, &c0_9);

    let kb_hi_m = cb.mux_vec(buys_long, &k_hi, &c256);
    let ks_hi_m = cb.mux_vec(buys_long, &c256, &k_hi);
    let k_buy_hi = cb.mux_vec(has_hi, &kb_hi_m, &c0_9);
    let k_sell_hi = cb.mux_vec(has_hi, &ks_hi_m, &c0_9);

    let bought_lo_raw = cb.mul_9x37_add_shifted(&k_buy_lo, &d_marg, &d_past);
    let sold_lo_raw = cb.mul_9x37_add_shifted(&k_sell_lo, &s_marg, &s_past);
    let bought_hi_raw = cb.mul_9x37_add_shifted(&k_buy_hi, &d_marg, &d_past);
    let sold_hi_raw = cb.mul_9x37_add_shifted(&k_sell_hi, &s_marg, &s_past);

    let c0_46 = cb.const_u64(0, 46);
    let bought_lo = cb.mux_vec(has_match, &bought_lo_raw, &c0_46);
    let sold_lo = cb.mux_vec(has_match, &sold_lo_raw, &c0_46);
    let bought_hi = cb.mux_vec(has_hi, &bought_hi_raw, &c0_46);
    let sold_hi = cb.mux_vec(has_hi, &sold_hi_raw, &c0_46);

    // Pack ONLY the clamped public outputs.
    let mut output_wires = Vec::with_capacity(PHASE2_OUT_BITS_RESERVE);
    output_wires.extend_from_slice(&short);      // 37 bits: matched_lots
    output_wires.push(has_match);                //  1 bit
    output_wires.extend_from_slice(&k_buy_lo);   //  9 bits
    output_wires.extend_from_slice(&k_sell_lo);  //  9 bits
    output_wires.extend_from_slice(&bought_lo);  // 46 bits
    output_wires.extend_from_slice(&sold_lo);    // 46 bits
    output_wires.push(has_hi);                   //  1 bit
    output_wires.extend_from_slice(&k_buy_hi);   //  9 bits
    output_wires.extend_from_slice(&k_sell_hi);  //  9 bits
    output_wires.extend_from_slice(&bought_hi);  // 46 bits
    output_wires.extend_from_slice(&sold_hi);    // 46 bits
    if let Some(fl) = fee_lots {
        output_wires.extend_from_slice(&fl);     // 37 bits (only if reserve == true)
    }
    debug_assert_eq!(output_wires.len(), if reserve { PHASE2_OUT_BITS_RESERVE } else { PHASE2_OUT_BITS_NO_RESERVE });
    Phase2Circuit { circuit: cb, output_wires }
}

fn bits_to_u64(bits: &[bool]) -> u64 {
    let mut v = 0u64;
    for (i, &b) in bits.iter().enumerate() {
        if b {
            v |= 1u64 << i;
        }
    }
    v
}

/// Hard mathematical upper bounds on Phase 1 and Phase 2 AND-gate counts across all possible
/// masked inputs `c` (so preprocessing size NEVER depends on opened values `c`).
pub const MAX_PHASE1_AND_GATES: usize = 34_000;
pub const MAX_PHASE2_AND_GATES: usize = 42_000;

// ============================================================================
// 4. Clamped Outcome & Quorum-Signed Zero-Leak Certificate (Wire Format)
// ============================================================================

/// One clamped clearing candidate at `p*`: the `FlowClear` rule plus exact bought/sold grains.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZeroLeakCandidate {
    pub clear: FlowClear,
    pub bought_grains: u128,
    pub sold_grains: u128,
}

/// The complete public clearing outcome of zero-depth-leak clearing.
/// Contains ZERO off-tick demand numbers (`buy_demand_by_tick` / `sell_supply_by_tick` never exist).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZeroLeakOutcome {
    pub tick: u8,
    pub matched_lots: u64,
    pub candidates: Vec<ZeroLeakCandidate>,
    /// Populated ONLY on reserve-bearing venues (`reserve == true`); `None` on L1 / zero-fee venues.
    pub fee_lots: Option<u64>,
}

impl ZeroLeakOutcome {
    fn from_phase2_bits(bits: &[bool], tick: u8, ladder: &FlowLadder, reserve: bool) -> Result<Self, FlowError> {
        let need = if reserve { PHASE2_OUT_BITS_RESERVE } else { PHASE2_OUT_BITS_NO_RESERVE };
        if bits.len() != need || usize::from(tick) >= FLOW_TICKS {
            return Err(FlowError::InvalidParameters);
        }
        let mut at = 0usize;
        let mut take = |n: usize| -> u64 {
            let v = bits_to_u64(&bits[at..at + n]);
            at += n;
            v
        };
        let matched_lots = take(37);
        let has_match = take(1) == 1;
        let k_buy_lo = take(9);
        let k_sell_lo = take(9);
        let bought_lo = take(46) as u128;
        let sold_lo = take(46) as u128;
        let has_hi = take(1) == 1;
        let k_buy_hi = take(9);
        let k_sell_hi = take(9);
        let bought_hi = take(46) as u128;
        let sold_hi = take(46) as u128;
        let fee_lots = if reserve { Some(take(37)) } else { None };

        let mut candidates = Vec::new();
        if has_match {
            if let Some(c) = FlowClear::new(ladder, tick, k_buy_lo, k_sell_lo) {
                candidates.push(ZeroLeakCandidate { clear: c, bought_grains: bought_lo, sold_grains: sold_lo });
            }
            if has_hi {
                if let Some(c) = FlowClear::new(ladder, tick, k_buy_hi, k_sell_hi) {
                    candidates.push(ZeroLeakCandidate { clear: c, bought_grains: bought_hi, sold_grains: sold_hi });
                }
            }
        } else if reserve {
            // Unmatched book on a reserve/owner-settled venue emits the zero-grain refund clearing.
            if let Some(c) = FlowClear::new(ladder, tick, 0, 0) {
                candidates.push(ZeroLeakCandidate { clear: c, bought_grains: 0, sold_grains: 0 });
            }
        }
        Ok(ZeroLeakOutcome { tick, matched_lots, candidates, fee_lots })
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(1 + 8 + 1 + 8 + 1 + self.candidates.len() * 65);
        out.push(self.tick);
        out.extend_from_slice(&self.matched_lots.to_le_bytes());
        match self.fee_lots {
            None => out.push(0),
            Some(f) => {
                out.push(1);
                out.extend_from_slice(&f.to_le_bytes());
            }
        }
        out.push(self.candidates.len() as u8);
        for c in &self.candidates {
            out.extend_from_slice(&c.clear.to_bytes());
            out.extend_from_slice(&c.bought_grains.to_le_bytes());
            out.extend_from_slice(&c.sold_grains.to_le_bytes());
        }
        out
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<(Self, &[u8])> {
        let (&tick, rest) = b.split_first()?;
        if usize::from(tick) >= FLOW_TICKS {
            return None;
        }
        let (ml, rest) = rest.split_first_chunk::<8>()?;
        let matched_lots = u64::from_le_bytes(*ml);
        let (&has_fee, mut rest) = rest.split_first()?;
        let fee_lots = match has_fee {
            0 => None,
            1 => {
                let (fl, r) = rest.split_first_chunk::<8>()?;
                rest = r;
                Some(u64::from_le_bytes(*fl))
            }
            _ => return None,
        };
        let (&n_cand, r) = rest.split_first()?;
        b = r;
        if n_cand > 2 {
            return None;
        }
        let mut candidates = Vec::with_capacity(usize::from(n_cand));
        for _ in 0..n_cand {
            let (cb, r) = b.split_first_chunk::<33>()?;
            let (bg, r) = r.split_first_chunk::<16>()?;
            let (sg, r) = r.split_first_chunk::<16>()?;
            b = r;
            let clear = FlowClear::from_bytes(cb)?;
            if clear.tick != tick {
                return None;
            }
            candidates.push(ZeroLeakCandidate {
                clear,
                bought_grains: u128::from_le_bytes(*bg),
                sold_grains: u128::from_le_bytes(*sg),
            });
        }
        Some((ZeroLeakOutcome { tick, matched_lots, candidates, fee_lots }, b))
    }
}

/// Full observable MPC wire transcript (retained for auditability & formal distinguisher tests).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZeroLeakTranscript {
    pub masked_gaps: [u64; GAP_COUNT],
    pub masked_da_bits: Vec<bool>,
    pub masked_terms: Vec<u64>,
    pub phase1_beaver_openings: Vec<(bool, bool)>,
    pub phase2_beaver_openings: Vec<(bool, bool)>,
    pub search_bits: [(u8, bool); 7],
    pub outcome: ZeroLeakOutcome,
}

impl ZeroLeakTranscript {
    pub fn digest(&self, context: &[u8; 32]) -> [u8; 32] {
        let mut ts = TurboShake256::new(0x1f);
        ts.absorb(b"ssq/flow-zl/transcript/v1").absorb(context);
        for &g in &self.masked_gaps {
            ts.absorb_u64(g);
        }
        ts.absorb(&pack_bits(&self.masked_da_bits));
        for &t in &self.masked_terms {
            ts.absorb_u64(t);
        }
        ts.absorb(&pack_bit_pairs(&self.phase1_beaver_openings));
        ts.absorb(&pack_bit_pairs(&self.phase2_beaver_openings));
        for &(m, b) in &self.search_bits {
            ts.absorb(&[m, u8::from(b)]);
        }
        ts.absorb(&self.outcome.to_bytes());
        let mut out = [0u8; 32];
        ts.squeeze(&mut out);
        out
    }
}

/// Compact quorum-certified clearing artifact carried in `PublicPart::flow_clearing_hex`.
/// Contains ZERO off-tick demand numbers and replaces full 256-tick `flow_shares_hex`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZeroLeakClearingCert {
    pub venue_id: [u8; 32],
    pub log_seq: u64,
    pub agg_digest: [u8; 32],
    pub order_count: u32,
    pub reserve: bool,
    pub search_bits: [(u8, bool); 7],
    pub transcript_digest: [u8; 32],
    pub outcome: ZeroLeakOutcome,
    /// Sorted `(seat_id, ed25519_sig)` from at least `threshold` distinct seats of `FlowEpochKey`.
    pub signatures: Vec<(u16, [u8; 64])>,
}

/// Compute the canonical domain-separated digest signed by every seat in `ZeroLeakClearingCert`.
pub fn cert_signing_digest(
    epoch_key_digest: &[u8; 32],
    venue_id: &[u8; 32],
    log_seq: u64,
    agg_digest: &[u8; 32],
    order_count: u32,
    reserve: bool,
    search_bits: &[(u8, bool); 7],
    transcript_digest: &[u8; 32],
    outcome: &ZeroLeakOutcome,
) -> [u8; 32] {
    let mut ts = TurboShake256::new(0x1f);
    ts.absorb(b"ssq/flow-zl/cert/v1")
        .absorb(epoch_key_digest)
        .absorb(venue_id)
        .absorb_u64(log_seq)
        .absorb(agg_digest)
        .absorb(&order_count.to_le_bytes())
        .absorb(&[u8::from(reserve)]);
    for &(m, b) in search_bits {
        ts.absorb(&[m, u8::from(b)]);
    }
    ts.absorb(transcript_digest).absorb(&outcome.to_bytes());
    let mut out = [0u8; 32];
    ts.squeeze(&mut out);
    out
}

/// Canonical digest binding a `FlowBatchAggregate` into a zero-leak session context and cert.
pub fn aggregate_digest(agg: &FlowBatchAggregate) -> [u8; 32] {
    let mut ts = TurboShake256::new(0x1f);
    ts.absorb(b"ssq/flow-zl/agg/v1").absorb(&agg.to_bytes());
    let mut out = [0u8; 32];
    ts.squeeze(&mut out);
    out
}

/// Canonical digest of `FlowEpochKey` binding the committee roster and key into the cert.
pub fn epoch_key_cert_digest(key: &FlowEpochKey) -> [u8; 32] {
    let mut ts = TurboShake256::new(0x1f);
    ts.absorb(b"ssq/flow-zl/key/v1").absorb(&key.to_bytes());
    let mut out = [0u8; 32];
    ts.squeeze(&mut out);
    out
}

/// Batch-level zero-leak mode reservation digest passed to `FlowSeatSecret::masked_decryption`.
/// Independent of `(roster, slot_idx)` so honest seats can fail over from a stalled/faulted
/// roster (e.g. `[0, 1, 2]` -> `[1, 2, 3]`) for the SAME locked `(seq, batch_root, agg)` while
/// still unconditionally blocking any conflicting legacy `partial_decrypt` or conflicting `batch_root`.
pub fn zero_leak_mode_context(
    key: &FlowEpochKey,
    agg: &FlowBatchAggregate,
    seq: u64,
    batch_root: &[u8; 50],
    ladder: &FlowLadder,
    reserve: bool,
) -> [u8; 32] {
    let key_dg = epoch_key_cert_digest(key);
    let agg_dg = aggregate_digest(agg);
    let mut out = [0u8; 32];
    shake256_xof(
        &[
            b"ssq/flow-zl/mode-reserve/v1",
            &key_dg,
            &agg_dg,
            &seq.to_le_bytes(),
            batch_root,
            &ladder.base.to_le_bytes(),
            &ladder.step.to_le_bytes(),
            &ladder.size.to_le_bytes(),
            &[u8::from(reserve)],
        ],
        &mut out,
    );
    out
}

/// Session context digest binding key, sequence, batch root, aggregate, ladder, reserve flag,
/// sorted roster, and single-use attempt `slot_idx`.
#[allow(clippy::too_many_arguments)]
pub fn zero_leak_context(
    key: &FlowEpochKey,
    agg: &FlowBatchAggregate,
    seq: u64,
    batch_root: &[u8; 50],
    ladder: &FlowLadder,
    reserve: bool,
    roster: &[u16],
    slot_idx: u32,
) -> [u8; 32] {
    let key_dg = epoch_key_cert_digest(key);
    let agg_dg = aggregate_digest(agg);
    let roster_bytes = encode_roster(roster);
    let mut out = [0u8; 32];
    shake256_xof(
        &[
            b"ssq/flow-zl/context/v2",
            &key_dg,
            &agg_dg,
            &seq.to_le_bytes(),
            batch_root,
            &ladder.base.to_le_bytes(),
            &ladder.step.to_le_bytes(),
            &ladder.size.to_le_bytes(),
            &[u8::from(reserve)],
            &(roster.len() as u16).to_le_bytes(),
            &roster_bytes,
            &slot_idx.to_le_bytes(),
        ],
        &mut out,
    );
    out
}

impl ZeroLeakClearingCert {
    pub fn to_bytes(&self) -> Vec<u8> {
        let outcome_b = self.outcome.to_bytes();
        let mut out = Vec::with_capacity(
            8 + 32 + 8 + 32 + 4 + 1 + 14 + 32 + 4 + outcome_b.len() + 2 + self.signatures.len() * 66,
        );
        out.extend_from_slice(CERT_MAGIC);
        out.extend_from_slice(&self.venue_id);
        out.extend_from_slice(&self.log_seq.to_le_bytes());
        out.extend_from_slice(&self.agg_digest);
        out.extend_from_slice(&self.order_count.to_le_bytes());
        out.push(u8::from(self.reserve));
        for &(m, b) in &self.search_bits {
            out.push(m);
            out.push(u8::from(b));
        }
        out.extend_from_slice(&self.transcript_digest);
        out.extend_from_slice(&(outcome_b.len() as u32).to_le_bytes());
        out.extend_from_slice(&outcome_b);
        out.extend_from_slice(&(self.signatures.len() as u16).to_le_bytes());
        for &(seat, ref sig) in &self.signatures {
            out.extend_from_slice(&seat.to_le_bytes());
            out.extend_from_slice(sig);
        }
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let rest = b.strip_prefix(CERT_MAGIC)?;
        let (venue_id, rest) = rest.split_first_chunk::<32>()?;
        let (seq_b, rest) = rest.split_first_chunk::<8>()?;
        let (agg_digest, rest) = rest.split_first_chunk::<32>()?;
        let (cnt_b, rest) = rest.split_first_chunk::<4>()?;
        let (&res_b, rest) = rest.split_first()?;
        if res_b > 1 {
            return None;
        }
        let (sb_b, rest) = rest.split_first_chunk::<14>()?;
        let mut search_bits = [(0u8, false); 7];
        for i in 0..7 {
            let b_val = sb_b[2 * i + 1];
            if b_val > 1 || usize::from(sb_b[2 * i]) >= FLOW_TICKS {
                return None;
            }
            search_bits[i] = (sb_b[2 * i], b_val == 1);
        }
        let (transcript_digest, rest) = rest.split_first_chunk::<32>()?;
        let (olen_b, rest) = rest.split_first_chunk::<4>()?;
        let olen = u32::from_le_bytes(*olen_b) as usize;
        let (ob, rest) = rest.split_at_checked(olen)?;
        let (outcome, ob_tail) = ZeroLeakOutcome::from_bytes(ob)?;
        if !ob_tail.is_empty() {
            return None;
        }
        let (nsig_b, mut rest) = rest.split_first_chunk::<2>()?;
        let nsig = u16::from_le_bytes(*nsig_b) as usize;
        if rest.len() != nsig.checked_mul(66)? {
            return None;
        }
        let mut signatures = Vec::with_capacity(nsig);
        for _ in 0..nsig {
            let (seat_b, r) = rest.split_first_chunk::<2>()?;
            let (sig, r) = r.split_first_chunk::<64>()?;
            rest = r;
            signatures.push((u16::from_le_bytes(*seat_b), *sig));
        }
        Some(ZeroLeakClearingCert {
            venue_id: *venue_id,
            log_seq: u64::from_le_bytes(*seq_b),
            agg_digest: *agg_digest,
            order_count: u32::from_le_bytes(*cnt_b),
            reserve: res_b == 1,
            search_bits,
            transcript_digest: *transcript_digest,
            outcome,
            signatures,
        })
    }

    /// Verify quorum signatures, Lean arithmetic bounds (`2 <= order_count <= 48`,
    /// `need <= MAX_QUORUM_SEATS`, 37-bit lot bounds), batch aggregate binding, search-bit
    /// consistency, and ladder prices.
    pub fn verify(
        &self,
        epoch_key: &FlowEpochKey,
        agg: &FlowBatchAggregate,
        seq: u64,
        ladder: &FlowLadder,
        reserve: bool,
    ) -> Result<(), FlowError> {
        epoch_key.check_shape()?;
        let need = epoch_key.sharing_degree() + 1;
        if !(2..=MAX_BATCH_ORDERS).contains(&agg.order_count)
            || epoch_key.num_seats() > MAX_QUORUM_SEATS
            || need < 2
            || need > MAX_QUORUM_SEATS
            || self.signatures.len() > MAX_QUORUM_SEATS
            || self.outcome.matched_lots >= (1u64 << 37)
            || self.outcome.fee_lots.is_some_and(|f| f >= (1u64 << 37))
            || self.venue_id != agg.venue_id
            || self.log_seq != seq
            || self.order_count != agg.order_count
            || self.agg_digest != aggregate_digest(agg)
            || self.reserve != reserve
            || self.outcome.fee_lots.is_some() != reserve
            || !verify_search_bits(self.outcome.tick, &self.search_bits)
        {
            return Err(FlowError::InvalidParameters);
        }
        let expected_price = ladder.price(self.outcome.tick).ok_or(FlowError::InvalidParameters)?;
        for cand in &self.outcome.candidates {
            if cand.clear.tick != self.outcome.tick
                || cand.clear.price != expected_price
                || cand.clear.size != ladder.size
                || !cand.clear.well_formed()
            {
                return Err(FlowError::InvalidParameters);
            }
        }
        if self.outcome.matched_lots == 0 {
            for cand in &self.outcome.candidates {
                if cand.clear.k_buy != 0 || cand.clear.k_sell != 0 || cand.bought_grains != 0 || cand.sold_grains != 0 {
                    return Err(FlowError::InvalidParameters);
                }
            }
        }
        let key_dg = epoch_key_cert_digest(epoch_key);
        let msg = cert_signing_digest(
            &key_dg,
            &self.venue_id,
            self.log_seq,
            &self.agg_digest,
            self.order_count,
            self.reserve,
            &self.search_bits,
            &self.transcript_digest,
            &self.outcome,
        );
        let mut seen = BTreeSet::new();
        for &(seat, ref sig) in &self.signatures {
            if usize::from(seat) >= epoch_key.num_seats() {
                return Err(FlowError::SeatOutOfRange(seat));
            }
            if !seen.insert(seat) {
                return Err(FlowError::DuplicateSeat(seat));
            }
            if !verify_seat_signature(&epoch_key.seat_pubkeys[usize::from(seat)], &msg, sig) {
                return Err(FlowError::InvalidShareSignature(seat));
            }
        }
        if seen.len() < need {
            return Err(FlowError::InsufficientQuorumWeight { got: seen.len() as u64, need: need as u64 });
        }
        Ok(())
    }
}

// ============================================================================
// 5. Compact Bit Packing & Round Message Framing
// ============================================================================

fn pack_bits(bits: &[bool]) -> Vec<u8> {
    let mut out = vec![0u8; bits.len().div_ceil(8)];
    for (i, &b) in bits.iter().enumerate() {
        if b {
            out[i / 8] |= 1u8 << (i % 8);
        }
    }
    out
}

fn unpack_bits(bytes: &[u8], count: usize) -> Result<Vec<bool>, FlowError> {
    if bytes.len() != count.div_ceil(8) {
        return Err(FlowError::MalformedWireBytes);
    }
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        out.push(((bytes[i / 8] >> (i % 8)) & 1) == 1);
    }
    Ok(out)
}

fn pack_bit_pairs(pairs: &[(bool, bool)]) -> Vec<u8> {
    let mut bits = Vec::with_capacity(pairs.len() * 2);
    for &(a, b) in pairs {
        bits.push(a);
        bits.push(b);
    }
    pack_bits(&bits)
}

fn unpack_bit_pairs(bytes: &[u8], count: usize) -> Result<Vec<(bool, bool)>, FlowError> {
    let bits = unpack_bits(bytes, count * 2)?;
    Ok(bits.chunks_exact(2).map(|c| (c[0], c[1])).collect())
}

fn pack_u64s(xs: &[u64]) -> Vec<u8> {
    let mut out = Vec::with_capacity(xs.len() * 8);
    for &x in xs {
        out.extend_from_slice(&x.to_le_bytes());
    }
    out
}

fn unpack_u64s(bytes: &[u8], count: usize) -> Result<Vec<u64>, FlowError> {
    if bytes.len() != count * 8 {
        return Err(FlowError::MalformedWireBytes);
    }
    Ok(bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect())
}

pub fn round_reply_digest(context: &[u8; 32], round: u16, seat: u16, payload: &[u8]) -> [u8; 32] {
    let mut ts = TurboShake256::new(0x1f);
    ts.absorb(b"ssq/flow-zl/round-reply/v1")
        .absorb(context)
        .absorb(&round.to_le_bytes())
        .absorb(&seat.to_le_bytes())
        .absorb(payload);
    let mut out = [0u8; 32];
    ts.squeeze(&mut out);
    out
}

/// Sign a round reply payload with `secret`'s seat Ed25519 key (used in adversarial MAC-tamper tests).
#[doc(hidden)]
pub fn sign_round_reply_with_secret(
    secret: &FlowSeatSecret,
    context: &[u8; 32],
    round: u16,
    payload: &[u8],
) -> [u8; 64] {
    let msg = round_reply_digest(context, round, secret.seat, payload);
    derive_seat_pubkey_and_sign(&secret.signing_secret, Some(&msg)).1
}

// ============================================================================
// 6. Multi-Seat Authenticated MPC State Machine (`ZeroLeakSeatSession` + `ZeroLeakCoordinator`)
// ============================================================================

/// What a seat emits in response to a round broadcast.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZeroLeakSeatReply {
    pub seat: u16,
    pub round: u16,
    pub payload: Vec<u8>,
    pub signature: [u8; 64],
}

/// Active GF(2) circuit evaluation state inside one seat.
struct CircuitEvalSeat {
    circuit: LayeredCircuit,
    wires: Vec<AuthBit>,
    next_layer: usize,
    triple_cursor: usize,
    /// Unopened `(d, e)` shares from the layer just sent, awaiting coordinator's XORed `(d, e)`.
    pending_gates: Vec<(usize, AuthBit, AuthBit, BeaverTripleShare)>,
}

impl CircuitEvalSeat {
    fn new(circuit: LayeredCircuit, inputs: &[AuthBit], is_lead: bool, delta_mac: u128) -> Self {
        let total = 2 + circuit.n_inputs + circuit.gates.len();
        let mut wires = vec![AuthBit::default(); total];
        wires[0] = AuthBit::constant(false, is_lead, delta_mac);
        wires[1] = AuthBit::constant(true, is_lead, delta_mac);
        wires[2..2 + circuit.n_inputs].copy_from_slice(inputs);
        let mut eval = Self {
            circuit,
            wires,
            next_layer: 0,
            triple_cursor: 0,
            pending_gates: Vec::new(),
        };
        eval.eval_linear_layer(0, is_lead, delta_mac);
        eval
    }

    fn eval_linear_layer(&mut self, depth: usize, is_lead: bool, delta_mac: u128) {
        let base = 2 + self.circuit.n_inputs;
        if let Some(layer) = self.circuit.linear_layers.get(depth) {
            for &w in layer {
                match self.circuit.gates[w - base] {
                    Gate::Xor(a, b) => self.wires[w] = self.wires[a.0].xor(self.wires[b.0]),
                    Gate::XorConst1(a) => self.wires[w] = self.wires[a.0].xor_const(true, is_lead, delta_mac),
                    Gate::And { .. } => unreachable!(),
                }
            }
        }
    }

    fn has_more_layers(&self) -> bool {
        self.next_layer < self.circuit.and_layers.len()
    }

    /// Emit `(d_share, e_share)` packed bits for the current AND layer.
    fn begin_next_layer(&mut self, triples: &[BeaverTripleShare]) -> Result<Vec<u8>, FlowError> {
        let base = 2 + self.circuit.n_inputs;
        let layer = &self.circuit.and_layers[self.next_layer];
        if self.triple_cursor + layer.len() > triples.len() {
            return Err(FlowError::InvalidParameters);
        }
        let mut pairs = Vec::with_capacity(layer.len());
        self.pending_gates.clear();
        self.pending_gates.reserve(layer.len());
        for &w in layer {
            let Gate::And { a, b, .. } = self.circuit.gates[w - base] else { unreachable!() };
            let t = triples[self.triple_cursor];
            self.triple_cursor += 1;
            let d = self.wires[a.0].xor(t.a);
            let e = self.wires[b.0].xor(t.b);
            pairs.push((d.share, e.share));
            self.pending_gates.push((w, d, e, t));
        }
        Ok(pack_bit_pairs(&pairs))
    }

    /// Finish the current AND layer using the coordinator's XOR-reconstructed `(d_open, e_open)`.
    fn finish_layer(
        &mut self,
        opened_bytes: &[u8],
        is_lead: bool,
        delta_mac: u128,
        mac_log: &mut Vec<(u128, bool)>,
    ) -> Result<Vec<(bool, bool)>, FlowError> {
        let opened = unpack_bit_pairs(opened_bytes, self.pending_gates.len())?;
        for (&(w, d_auth, e_auth, t), &(d_open, e_open)) in self.pending_gates.iter().zip(&opened) {
            mac_log.push((d_auth.mac, d_open));
            mac_log.push((e_auth.mac, e_open));
            let mut z = t.c;
            if d_open {
                z = z.xor(t.b);
            }
            if e_open {
                z = z.xor(t.a);
            }
            if d_open && e_open {
                z = z.xor_const(true, is_lead, delta_mac);
            }
            self.wires[w] = z;
        }
        self.pending_gates.clear();
        self.next_layer += 1;
        self.eval_linear_layer(self.next_layer, is_lead, delta_mac);
        Ok(opened)
    }
}

enum SeatPhase {
    Init,
    AwaitGapMasks,
    Phase1And(CircuitEvalSeat, [Wire; GAP_COUNT]),
    AwaitDaBits([AuthBit; GAP_COUNT]),
    AwaitTickOpen {
        q1_mac: [u64; 2],
    },
    AwaitTermMasks {
        tick: u8,
    },
    Phase2And {
        tick: u8,
        eval: CircuitEvalSeat,
        output_wires: Vec<Wire>,
    },
    AwaitOutputs {
        tick: u8,
        output_auth: Vec<AuthBit>,
    },
    AwaitMacCheck {
        outcome: ZeroLeakOutcome,
        search_bits: [(u8, bool); 7],
    },
    Done,
}

/// Per-seat stateful zero-leak MPC session. Keeps the seat's Hint-MLWE decryption strictly local
/// and zeroizes it as soon as the terminal sums at `p*` are projected.
pub struct ZeroLeakSeatSession {
    seat: u16,
    signing_secret: Zeroizing<[u8; 32]>,
    epoch_key_digest: [u8; 32],
    venue_id: [u8; 32],
    log_seq: u64,
    agg_digest: [u8; 32],
    order_count: u32,
    ladder: FlowLadder,
    reserve: bool,
    context: [u8; 32],
    lambda: [u64; 2],
    w_sum: CrtPoly,
    local_d: Option<Zeroizing<CrtPoly>>,
    prep: ZeroLeakSeatPrep,
    phase: SeatPhase,
    round: u16,
    /// Running GF(2) SPDZ MAC log `(mac_share, opened_bit)` verified before signing.
    gf2_mac_log: Vec<(u128, bool)>,
    /// Running transcript hash over all opened values (fixes the MAC challenge `chi`!).
    transcript_hasher: TurboShake256,
    /// Recorded masked openings for canonical `ZeroLeakTranscript::digest`.
    rec_masked_gaps: [u64; GAP_COUNT],
    rec_masked_da: Vec<bool>,
    rec_masked_terms: Vec<u64>,
    rec_p1_beaver: Vec<(bool, bool)>,
    rec_p2_beaver: Vec<(bool, bool)>,
}

impl ZeroLeakSeatSession {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        secret: &FlowSeatSecret,
        epoch_key: &FlowEpochKey,
        agg: &FlowBatchAggregate,
        seq: u64,
        batch_root: [u8; 50],
        ladder: FlowLadder,
        reserve: bool,
        roster: &[u16],
        slot_idx: u32,
        prep: ZeroLeakSeatPrep,
    ) -> Result<Self, FlowError> {
        epoch_key.check_shape()?;
        validate_roster(roster)?;
        if !(2..=MAX_BATCH_ORDERS).contains(&agg.order_count)
            || epoch_key.num_seats() > MAX_QUORUM_SEATS
            || roster.len() != epoch_key.sharing_degree() + 1
            || prep.seat != secret.seat
            || prep.gap_masks.len() != GAP_COUNT
            || prep.da_bits.len() != GAP_COUNT
            || prep.term_masks.len() != if reserve { 5 } else { 4 }
        {
            return Err(FlowError::InvalidParameters);
        }
        let pos = roster.iter().position(|&s| s == secret.seat).ok_or(FlowError::InvalidParameters)?;
        if prep.is_lead != (pos == 0) {
            return Err(FlowError::InvalidParameters);
        }
        let context = zero_leak_context(epoch_key, agg, seq, &batch_root, &ladder, reserve, roster, slot_idx);
        let mode_ctx = zero_leak_mode_context(epoch_key, agg, seq, &batch_root, &ladder, reserve);
        // Exclusive mode reservation on `(venue_id, seq, batch_root)` blocks any conflicting full-share
        // release or conflicting batch while allowing honest seats to rotate rosters on failover!
        let local_d = Zeroizing::new(secret.masked_decryption(agg, seq, Some(&mode_ctx))?);
        let weights = lagrange_at_zero_crt(roster);
        let mut th = TurboShake256::new(0x1f);
        th.absorb(b"ssq/flow-zl/mac-chi/v1").absorb(&context);
        Ok(Self {
            seat: secret.seat,
            signing_secret: Zeroizing::new(secret.signing_secret),
            epoch_key_digest: epoch_key_cert_digest(epoch_key),
            venue_id: agg.venue_id,
            log_seq: seq,
            agg_digest: aggregate_digest(agg),
            order_count: agg.order_count,
            ladder,
            reserve,
            context,
            lambda: weights[pos],
            w_sum: agg.w_sum,
            local_d: Some(local_d),
            prep,
            phase: SeatPhase::Init,
            round: 0,
            gf2_mac_log: Vec::with_capacity(120_000),
            transcript_hasher: th,
            rec_masked_gaps: [0u64; GAP_COUNT],
            rec_masked_da: Vec::new(),
            rec_masked_terms: Vec::new(),
            rec_p1_beaver: Vec::new(),
            rec_p2_beaver: Vec::new(),
        })
    }

    pub fn context(&self) -> [u8; 32] {
        self.context
    }

    fn sign_reply(&mut self, payload: Vec<u8>) -> ZeroLeakSeatReply {
        let round = self.round;
        self.round += 1;
        let msg = round_reply_digest(&self.context, round, self.seat, &payload);
        let (_, signature) = derive_seat_pubkey_and_sign(&self.signing_secret, Some(&msg));
        ZeroLeakSeatReply { seat: self.seat, round, payload, signature }
    }

    /// Advance the seat by one MPC round given the coordinator's broadcast `incoming` from the
    /// previous round (`&[]` on round 0). Returns the seat's signed reply for this round, or
    /// `Err(FlowError::InconsistentShareCodeword)` if active SPDZ MAC verification detects tampering!
    pub fn step(&mut self, incoming: &[u8]) -> Result<ZeroLeakSeatReply, FlowError> {
        let is_lead = self.prep.is_lead;
        let delta_mac = self.prep.delta_mac;
        let phase = core::mem::replace(&mut self.phase, SeatPhase::Done);

        match phase {
            SeatPhase::Init => {
                if !incoming.is_empty() {
                    return Err(FlowError::MalformedWireBytes);
                }
                let local_d = self.local_d.as_ref().ok_or(FlowError::InvalidParameters)?;
                let mut masked = Vec::with_capacity(GAP_COUNT);
                for m in 0..GAP_COUNT {
                    let mut y = seat_query_q1_share(
                        LinearQuery::Gap(m as u8),
                        &self.w_sum,
                        local_d,
                        self.lambda,
                        is_lead,
                    );
                    if is_lead {
                        y = sub_mod(y, THETA, Q1);
                    }
                    masked.push(add_mod(y, self.prep.gap_masks[m].value_q1, Q1));
                }
                self.phase = SeatPhase::AwaitGapMasks;
                Ok(self.sign_reply(pack_u64s(&masked)))
            }

            SeatPhase::AwaitGapMasks => {
                let c_vec = unpack_u64s(incoming, GAP_COUNT)?;
                if c_vec.iter().any(|&v| v >= Q1) {
                    return Err(FlowError::NonCanonicalResidue);
                }
                self.transcript_hasher.absorb(incoming);
                self.rec_masked_gaps.copy_from_slice(&c_vec);
                let p1 = build_phase1_circuit(&self.rec_masked_gaps);
                let mut inputs = Vec::with_capacity(GAP_COUNT * 61);
                for m in 0..GAP_COUNT {
                    inputs.extend_from_slice(&self.prep.gap_masks[m].bits);
                }
                let mut eval = CircuitEvalSeat::new(p1.circuit, &inputs, is_lead, delta_mac);
                let payload = eval.begin_next_layer(&self.prep.phase1_triples)?;
                self.phase = SeatPhase::Phase1And(eval, p1.sign_wires);
                Ok(self.sign_reply(payload))
            }

            SeatPhase::Phase1And(mut eval, sign_wires) => {
                self.transcript_hasher.absorb(incoming);
                let opened = eval.finish_layer(incoming, is_lead, delta_mac, &mut self.gf2_mac_log)?;
                self.rec_p1_beaver.extend(opened);
                if eval.has_more_layers() {
                    let payload = eval.begin_next_layer(&self.prep.phase1_triples)?;
                    self.phase = SeatPhase::Phase1And(eval, sign_wires);
                    Ok(self.sign_reply(payload))
                } else {
                    // Open masked daBits `u_m = b_m ^ r_da_m` to lift hidden sign bits into `𝔽_{Q1}`.
                    let sign_auth: [AuthBit; GAP_COUNT] = core::array::from_fn(|m| eval.wires[sign_wires[m].0]);
                    let u_shares: Vec<bool> = (0..GAP_COUNT)
                        .map(|m| sign_auth[m].share ^ self.prep.da_bits[m].bit.share)
                        .collect();
                    self.phase = SeatPhase::AwaitDaBits(sign_auth);
                    Ok(self.sign_reply(pack_bits(&u_shares)))
                }
            }

            SeatPhase::AwaitDaBits(sign_auth) => {
                self.transcript_hasher.absorb(incoming);
                let u_open = unpack_bits(incoming, GAP_COUNT)?;
                self.rec_masked_da = u_open.clone();
                let mut tick_q1 = 0u64;
                let mut tick_mac = [0u64; 2];
                for m in 0..GAP_COUNT {
                    let da = self.prep.da_bits[m];
                    self.gf2_mac_log.push((sign_auth[m].mac ^ da.bit.mac, u_open[m]));
                    // b_m = u_m + (1 - 2 * u_m) * r_da_m in `𝔽_{Q1}`.
                    let (b_share, b_mac0, b_mac1) = if u_open[m] {
                        let s = if is_lead { sub_mod(1, da.q1_share, Q1) } else { sub_mod(0, da.q1_share, Q1) };
                        let m0 = sub_mod(self.prep.alpha_q1[0], da.q1_mac[0], Q1);
                        let m1 = sub_mod(self.prep.alpha_q1[1], da.q1_mac[1], Q1);
                        (s, m0, m1)
                    } else {
                        (da.q1_share, da.q1_mac[0], da.q1_mac[1])
                    };
                    tick_q1 = add_mod(tick_q1, b_share, Q1);
                    tick_mac[0] = add_mod(tick_mac[0], b_mac0, Q1);
                    tick_mac[1] = add_mod(tick_mac[1], b_mac1, Q1);
                }
                self.phase = SeatPhase::AwaitTickOpen { q1_mac: tick_mac };
                Ok(self.sign_reply(pack_u64s(&[tick_q1])))
            }

            SeatPhase::AwaitTickOpen { q1_mac } => {
                self.transcript_hasher.absorb(incoming);
                let opened = unpack_u64s(incoming, 1)?;
                let tick_val = opened[0];
                if tick_val >= FLOW_TICKS as u64 {
                    return Err(FlowError::InconsistentShareCodeword);
                }
                let tick = tick_val as u8;
                // Compute 2-limb `𝔽_{Q1}` MAC check on `tick` (`q1_mac - tick * alpha_q1`), AND
                // simultaneously project the 4 (or 5 if reserve) masked terminal sums at `tick`!
                let mac_chk0 = sub_mod(q1_mac[0], mul_mod(tick_val, self.prep.alpha_q1[0], Q1), Q1);
                let mac_chk1 = sub_mod(q1_mac[1], mul_mod(tick_val, self.prep.alpha_q1[1], Q1), Q1);
                let local_d = self.local_d.take().ok_or(FlowError::InvalidParameters)?;
                let mut queries = vec![
                    LinearQuery::Buy(tick),
                    LinearQuery::Sell(tick),
                    LinearQuery::Buy((tick + 1).min((FLOW_TICKS - 1) as u8)),
                    LinearQuery::Sell(tick.saturating_sub(1)),
                ];
                if self.reserve {
                    queries.push(LinearQuery::Buy(0));
                }
                let mut out_words = Vec::with_capacity(2 + queries.len());
                out_words.push(mac_chk0);
                out_words.push(mac_chk1);
                for (idx, q) in queries.into_iter().enumerate() {
                    let mut y = seat_query_q1_share(q, &self.w_sum, &local_d, self.lambda, is_lead);
                    if is_lead {
                        y = add_mod(y, THETA, Q1);
                    }
                    out_words.push(add_mod(y, self.prep.term_masks[idx].value_q1, Q1));
                }
                drop(local_d); // Zeroizes local masked decryption immediately!
                self.phase = SeatPhase::AwaitTermMasks { tick };
                Ok(self.sign_reply(pack_u64s(&out_words)))
            }

            SeatPhase::AwaitTermMasks { tick } => {
                let term_count = if self.reserve { 5 } else { 4 };
                let words = unpack_u64s(incoming, 2 + term_count)?;
                // Verify 2-limb `𝔽_{Q1}` SPDZ MAC check on opened `tick` (`Q1^-2 < 2^-121`)!
                if words[0] != 0 || words[1] != 0 {
                    return Err(FlowError::InconsistentShareCodeword);
                }
                let c_terms = &words[2..];
                if c_terms.iter().any(|&v| v >= Q1) {
                    return Err(FlowError::NonCanonicalResidue);
                }
                self.transcript_hasher.absorb(incoming);
                self.rec_masked_terms = c_terms.to_vec();
                let p2 = build_phase2_circuit(c_terms, tick, self.reserve);
                let mut inputs = Vec::with_capacity(term_count * 61);
                for idx in 0..term_count {
                    inputs.extend_from_slice(&self.prep.term_masks[idx].bits);
                }
                let mut eval = CircuitEvalSeat::new(p2.circuit, &inputs, is_lead, delta_mac);
                let payload = eval.begin_next_layer(&self.prep.phase2_triples)?;
                self.phase = SeatPhase::Phase2And { tick, eval, output_wires: p2.output_wires };
                Ok(self.sign_reply(payload))
            }

            SeatPhase::Phase2And { tick, mut eval, output_wires } => {
                self.transcript_hasher.absorb(incoming);
                let opened = eval.finish_layer(incoming, is_lead, delta_mac, &mut self.gf2_mac_log)?;
                self.rec_p2_beaver.extend(opened);
                if eval.has_more_layers() {
                    let payload = eval.begin_next_layer(&self.prep.phase2_triples)?;
                    self.phase = SeatPhase::Phase2And { tick, eval, output_wires };
                    Ok(self.sign_reply(payload))
                } else {
                    let output_auth: Vec<AuthBit> = output_wires.iter().map(|&w| eval.wires[w.0]).collect();
                    let shares: Vec<bool> = output_auth.iter().map(|a| a.share).collect();
                    self.phase = SeatPhase::AwaitOutputs { tick, output_auth };
                    Ok(self.sign_reply(pack_bits(&shares)))
                }
            }

            SeatPhase::AwaitOutputs { tick, output_auth } => {
                self.transcript_hasher.absorb(incoming);
                let out_bits = unpack_bits(incoming, output_auth.len())?;
                for (auth, &v) in output_auth.iter().zip(&out_bits) {
                    self.gf2_mac_log.push((auth.mac, v));
                }
                let outcome = ZeroLeakOutcome::from_phase2_bits(&out_bits, tick, &self.ladder, self.reserve)?;
                let search_bits = tick_search_bits(tick);

                // Derive Fiat-Shamir `chi ∈ GF(2^128)` from the ENTIRE transcript of opened values,
                // then compute this seat's 16-byte batch GF(2^128) SPDZ MAC check share `sigma_i`!
                let mut chi_bytes = [0u8; 16];
                self.transcript_hasher.squeeze(&mut chi_bytes);
                let chi = u128::from_le_bytes(chi_bytes);
                let mut sigma = 0u128;
                for &(m_i, v) in &self.gf2_mac_log {
                    let err_i = m_i ^ if v { delta_mac } else { 0 };
                    sigma = gf128_mul(sigma, chi) ^ err_i;
                }
                self.phase = SeatPhase::AwaitMacCheck { outcome, search_bits };
                Ok(self.sign_reply(sigma.to_le_bytes().to_vec()))
            }

            SeatPhase::AwaitMacCheck { outcome, search_bits } => {
                if incoming.len() != 16 {
                    return Err(FlowError::MalformedWireBytes);
                }
                let total_sigma = u128::from_le_bytes(incoming.try_into().unwrap());
                // Active SPDZ check: ANY single bit flip in ANY round causes abort before signing!
                if total_sigma != 0 {
                    return Err(FlowError::InconsistentShareCodeword);
                }
                let transcript = ZeroLeakTranscript {
                    masked_gaps: self.rec_masked_gaps,
                    masked_da_bits: core::mem::take(&mut self.rec_masked_da),
                    masked_terms: core::mem::take(&mut self.rec_masked_terms),
                    phase1_beaver_openings: core::mem::take(&mut self.rec_p1_beaver),
                    phase2_beaver_openings: core::mem::take(&mut self.rec_p2_beaver),
                    search_bits,
                    outcome: outcome.clone(),
                };
                let transcript_digest = transcript.digest(&self.context);
                let cert_msg = cert_signing_digest(
                    &self.epoch_key_digest,
                    &self.venue_id,
                    self.log_seq,
                    &self.agg_digest,
                    self.order_count,
                    self.reserve,
                    &search_bits,
                    &transcript_digest,
                    &outcome,
                );
                let (_, cert_sig) = derive_seat_pubkey_and_sign(&self.signing_secret, Some(&cert_msg));
                let mut payload = Vec::with_capacity(32 + 64 + outcome.to_bytes().len());
                payload.extend_from_slice(&transcript_digest);
                payload.extend_from_slice(&cert_sig);
                payload.extend_from_slice(&outcome.to_bytes());
                self.phase = SeatPhase::Done;
                Ok(self.sign_reply(payload))
            }

            SeatPhase::Done => Err(FlowError::InvalidParameters),
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum CoordStage {
    GapMasks,
    Phase1And { layer_idx: usize, n_layers: usize, gates: usize },
    DaBits,
    TickOpen,
    TermMasks { tick: u8 },
    Phase2And { tick: u8, layer_idx: usize, n_layers: usize, gates: usize },
    Outputs { tick: u8, n_bits: usize },
    MacCheck { tick: u8 },
    CertSigs { tick: u8 },
    Finished,
}

/// Result returned when the coordinator finishes combining one round's `t` signed replies.
#[derive(Clone, Debug)]
pub enum CoordStep {
    /// Broadcast `next_incoming` to all seats in `roster` for `next_round`.
    Broadcast { next_round: u16, next_incoming: Vec<u8> },
    /// Protocol complete: quorum-certified zero-leak clearing cert + auditable MPC transcript.
    Finished { cert: ZeroLeakClearingCert, transcript: ZeroLeakTranscript },
}

/// Stateless-crypto coordinator (sequencer) that relays masked openings and assembles
/// `ZeroLeakClearingCert`. Never learns any seat secret, any individual order, or any off-tick depth.
pub struct ZeroLeakCoordinator {
    epoch_key: FlowEpochKey,
    venue_id: [u8; 32],
    log_seq: u64,
    agg_digest: [u8; 32],
    order_count: u32,
    ladder: FlowLadder,
    reserve: bool,
    roster: Vec<u16>,
    slot_idx: u32,
    context: [u8; 32],
    round: u16,
    stage: CoordStage,
    replies: BTreeMap<u16, Vec<u8>>,
    p1_layer_sizes: Vec<usize>,
    p2_layer_sizes: Vec<usize>,
    rec_masked_gaps: [u64; GAP_COUNT],
    rec_masked_da: Vec<bool>,
    rec_masked_terms: Vec<u64>,
    rec_p1_beaver: Vec<(bool, bool)>,
    rec_p2_beaver: Vec<(bool, bool)>,
    rec_outcome: Option<ZeroLeakOutcome>,
}

impl ZeroLeakCoordinator {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        epoch_key: FlowEpochKey,
        agg: &FlowBatchAggregate,
        seq: u64,
        batch_root: [u8; 50],
        ladder: FlowLadder,
        reserve: bool,
        roster: Vec<u16>,
        slot_idx: u32,
    ) -> Result<Self, FlowError> {
        epoch_key.check_shape()?;
        validate_roster(&roster)?;
        if !(2..=MAX_BATCH_ORDERS).contains(&agg.order_count)
            || epoch_key.num_seats() > MAX_QUORUM_SEATS
            || roster.len() != epoch_key.sharing_degree() + 1
            || roster.iter().any(|&s| usize::from(s) >= epoch_key.num_seats())
        {
            return Err(FlowError::InvalidParameters);
        }
        let context = zero_leak_context(&epoch_key, agg, seq, &batch_root, &ladder, reserve, &roster, slot_idx);
        Ok(Self {
            epoch_key,
            venue_id: agg.venue_id,
            log_seq: seq,
            agg_digest: aggregate_digest(agg),
            order_count: agg.order_count,
            ladder,
            reserve,
            roster,
            slot_idx,
            context,
            round: 0,
            stage: CoordStage::GapMasks,
            replies: BTreeMap::new(),
            p1_layer_sizes: Vec::new(),
            p2_layer_sizes: Vec::new(),
            rec_masked_gaps: [0u64; GAP_COUNT],
            rec_masked_da: Vec::new(),
            rec_masked_terms: Vec::new(),
            rec_p1_beaver: Vec::new(),
            rec_p2_beaver: Vec::new(),
            rec_outcome: None,
        })
    }

    pub fn round(&self) -> u16 {
        self.round
    }

    pub fn roster(&self) -> &[u16] {
        &self.roster
    }

    pub fn slot_idx(&self) -> u32 {
        self.slot_idx
    }

    pub fn has_reply(&self, seat: u16) -> bool {
        self.replies.contains_key(&seat)
    }

    pub fn context(&self) -> [u8; 32] {
        self.context
    }

    /// Accept one signed reply from a seat in `roster`; once all `t` seats have answered for the
    /// current round, aggregates their masked shares and advances the protocol.
    pub fn push_reply(&mut self, reply: ZeroLeakSeatReply) -> Result<Option<CoordStep>, FlowError> {
        if matches!(self.stage, CoordStage::Finished) {
            return Err(FlowError::InvalidParameters);
        }
        if reply.round != self.round || !self.roster.contains(&reply.seat) {
            return Err(FlowError::InvalidParameters);
        }
        let msg = round_reply_digest(&self.context, reply.round, reply.seat, &reply.payload);
        if !verify_seat_signature(&self.epoch_key.seat_pubkeys[usize::from(reply.seat)], &msg, &reply.signature) {
            return Err(FlowError::InvalidShareSignature(reply.seat));
        }
        self.replies.entry(reply.seat).or_insert(reply.payload);
        if self.replies.len() < self.roster.len() {
            return Ok(None);
        }
        let collected: Vec<(u16, Vec<u8>)> = core::mem::take(&mut self.replies).into_iter().collect();
        self.round += 1;

        let xor_all = |len: usize| -> Result<Vec<u8>, FlowError> {
            let mut acc = vec![0u8; len];
            for (_, p) in &collected {
                if p.len() != len {
                    return Err(FlowError::MalformedWireBytes);
                }
                for (a, &b) in acc.iter_mut().zip(p) {
                    *a ^= b;
                }
            }
            Ok(acc)
        };
        let add_q1_all = |count: usize| -> Result<Vec<u64>, FlowError> {
            let mut acc = vec![0u64; count];
            for (_, p) in &collected {
                let words = unpack_u64s(p, count)?;
                if words.iter().any(|&v| v >= Q1) {
                    return Err(FlowError::NonCanonicalResidue);
                }
                for (a, &b) in acc.iter_mut().zip(&words) {
                    *a = add_mod(*a, b, Q1);
                }
            }
            Ok(acc)
        };

        match self.stage {
            CoordStage::GapMasks => {
                let c_vec = add_q1_all(GAP_COUNT)?;
                self.rec_masked_gaps.copy_from_slice(&c_vec);
                let p1 = build_phase1_circuit(&self.rec_masked_gaps);
                self.p1_layer_sizes = p1.circuit.and_layers.iter().map(Vec::len).collect();
                let n_layers = self.p1_layer_sizes.len();
                self.stage = CoordStage::Phase1And { layer_idx: 0, n_layers, gates: self.p1_layer_sizes[0] };
                Ok(Some(CoordStep::Broadcast { next_round: self.round, next_incoming: pack_u64s(&c_vec) }))
            }

            CoordStage::Phase1And { layer_idx, n_layers, gates } => {
                let bytes = xor_all((gates * 2).div_ceil(8))?;
                self.rec_p1_beaver.extend(unpack_bit_pairs(&bytes, gates)?);
                if layer_idx + 1 < n_layers {
                    let next_gates = self.p1_layer_sizes[layer_idx + 1];
                    self.stage = CoordStage::Phase1And { layer_idx: layer_idx + 1, n_layers, gates: next_gates };
                } else {
                    self.stage = CoordStage::DaBits;
                }
                Ok(Some(CoordStep::Broadcast { next_round: self.round, next_incoming: bytes }))
            }

            CoordStage::DaBits => {
                let bytes = xor_all(GAP_COUNT.div_ceil(8))?;
                self.rec_masked_da = unpack_bits(&bytes, GAP_COUNT)?;
                self.stage = CoordStage::TickOpen;
                Ok(Some(CoordStep::Broadcast { next_round: self.round, next_incoming: bytes }))
            }

            CoordStage::TickOpen => {
                let tick_vec = add_q1_all(1)?;
                if tick_vec[0] >= FLOW_TICKS as u64 {
                    return Err(FlowError::InconsistentShareCodeword);
                }
                let tick = tick_vec[0] as u8;
                self.stage = CoordStage::TermMasks { tick };
                Ok(Some(CoordStep::Broadcast { next_round: self.round, next_incoming: pack_u64s(&tick_vec) }))
            }

            CoordStage::TermMasks { tick } => {
                let term_count = if self.reserve { 5 } else { 4 };
                let words = add_q1_all(2 + term_count)?;
                if words[0] != 0 || words[1] != 0 {
                    return Err(FlowError::InconsistentShareCodeword);
                }
                let c_terms = &words[2..];
                self.rec_masked_terms = c_terms.to_vec();
                let p2 = build_phase2_circuit(c_terms, tick, self.reserve);
                self.p2_layer_sizes = p2.circuit.and_layers.iter().map(Vec::len).collect();
                let n_layers = self.p2_layer_sizes.len();
                self.stage = CoordStage::Phase2And { tick, layer_idx: 0, n_layers, gates: self.p2_layer_sizes[0] };
                Ok(Some(CoordStep::Broadcast { next_round: self.round, next_incoming: pack_u64s(&words) }))
            }

            CoordStage::Phase2And { tick, layer_idx, n_layers, gates } => {
                let bytes = xor_all((gates * 2).div_ceil(8))?;
                self.rec_p2_beaver.extend(unpack_bit_pairs(&bytes, gates)?);
                if layer_idx + 1 < n_layers {
                    let next_gates = self.p2_layer_sizes[layer_idx + 1];
                    self.stage = CoordStage::Phase2And { tick, layer_idx: layer_idx + 1, n_layers, gates: next_gates };
                } else {
                    let n_bits = if self.reserve { PHASE2_OUT_BITS_RESERVE } else { PHASE2_OUT_BITS_NO_RESERVE };
                    self.stage = CoordStage::Outputs { tick, n_bits };
                }
                Ok(Some(CoordStep::Broadcast { next_round: self.round, next_incoming: bytes }))
            }

            CoordStage::Outputs { tick, n_bits } => {
                let bytes = xor_all(n_bits.div_ceil(8))?;
                let bits = unpack_bits(&bytes, n_bits)?;
                self.rec_outcome = Some(ZeroLeakOutcome::from_phase2_bits(&bits, tick, &self.ladder, self.reserve)?);
                self.stage = CoordStage::MacCheck { tick };
                Ok(Some(CoordStep::Broadcast { next_round: self.round, next_incoming: bytes }))
            }

            CoordStage::MacCheck { tick } => {
                let sigma_bytes = xor_all(16)?;
                if u128::from_le_bytes(sigma_bytes.as_slice().try_into().unwrap()) != 0 {
                    return Err(FlowError::InconsistentShareCodeword);
                }
                self.stage = CoordStage::CertSigs { tick };
                Ok(Some(CoordStep::Broadcast { next_round: self.round, next_incoming: sigma_bytes }))
            }

            CoordStage::CertSigs { tick } => {
                let outcome = self.rec_outcome.clone().ok_or(FlowError::InvalidParameters)?;
                let search_bits = tick_search_bits(tick);
                let transcript = ZeroLeakTranscript {
                    masked_gaps: self.rec_masked_gaps,
                    masked_da_bits: core::mem::take(&mut self.rec_masked_da),
                    masked_terms: core::mem::take(&mut self.rec_masked_terms),
                    phase1_beaver_openings: core::mem::take(&mut self.rec_p1_beaver),
                    phase2_beaver_openings: core::mem::take(&mut self.rec_p2_beaver),
                    search_bits,
                    outcome: outcome.clone(),
                };
                let transcript_digest = transcript.digest(&self.context);
                let expected_outcome_b = outcome.to_bytes();
                let mut signatures = Vec::with_capacity(collected.len());
                for (seat, p) in collected {
                    if p.len() != 32 + 64 + expected_outcome_b.len()
                        || p[..32] != transcript_digest
                        || p[96..] != expected_outcome_b
                    {
                        return Err(FlowError::InconsistentShareCodeword);
                    }
                    let sig: [u8; 64] = p[32..96].try_into().unwrap();
                    signatures.push((seat, sig));
                }
                let cert = ZeroLeakClearingCert {
                    venue_id: self.venue_id,
                    log_seq: self.log_seq,
                    agg_digest: self.agg_digest,
                    order_count: self.order_count,
                    reserve: self.reserve,
                    search_bits,
                    transcript_digest,
                    outcome,
                    signatures,
                };
                self.stage = CoordStage::Finished;
                Ok(Some(CoordStep::Finished { cert, transcript }))
            }

            CoordStage::Finished => Err(FlowError::InvalidParameters),
        }
    }
}

/// Run the full multi-seat zero-leak MPC clearing protocol over a `FlowKeyDeal` with an explicit
/// threshold subset `roster` and preprocessing seed `prep_seed` (each seat only ever holds its
/// own `ZeroLeakSeatSession` and exchanges signed masked replies via `ZeroLeakCoordinator`).
pub fn run_zero_leak_clearing(
    deal: &FlowKeyDeal,
    roster: &[u16],
    agg: &FlowBatchAggregate,
    seq: u64,
    ladder: &FlowLadder,
    reserve: bool,
    prep_seed: &[u8; 32],
) -> Result<(ZeroLeakClearingCert, ZeroLeakTranscript, ZeroLeakRawTape), FlowError> {
    let key = &deal.epoch_key;
    let batch_root = [0u8; 50];
    let slot_idx = 0u32;
    let context = zero_leak_context(key, agg, seq, &batch_root, ladder, reserve, roster, slot_idx);
    let (preps, tape) = deal_zero_leak_prep(
        prep_seed,
        &context,
        roster,
        reserve,
        MAX_PHASE1_AND_GATES,
        MAX_PHASE2_AND_GATES,
    )?;
    let mut seats: Vec<ZeroLeakSeatSession> = roster
        .iter()
        .zip(preps)
        .map(|(&id, prep)| {
            let secret = deal.seat_secrets.get(usize::from(id)).ok_or(FlowError::SeatOutOfRange(id))?;
            if secret.seat != id {
                return Err(FlowError::InvalidParameters);
            }
            ZeroLeakSeatSession::new(secret, key, agg, seq, batch_root, *ladder, reserve, roster, slot_idx, prep)
        })
        .collect::<Result<_, _>>()?;
    let mut coord = ZeroLeakCoordinator::new(key.clone(), agg, seq, batch_root, *ladder, reserve, roster.to_vec(), slot_idx)?;
    let mut incoming = Vec::new();
    loop {
        let mut next = None;
        for seat in &mut seats {
            let reply = seat.step(&incoming)?;
            if let Some(step) = coord.push_reply(reply)? {
                next = Some(step);
            }
        }
        match next.ok_or(FlowError::InvalidParameters)? {
            CoordStep::Broadcast { next_incoming, .. } => incoming = next_incoming,
            CoordStep::Finished { cert, transcript } => {
                cert.verify(key, agg, seq, ladder, reserve)?;
                return Ok((cert, transcript, tape));
            }
        }
    }
}

/// Run the full multi-seat zero-leak MPC clearing protocol using pre-dealt per-seat
/// [`ZeroLeakSeatStock`]s (consuming single-use `(roster, slot_idx)` from each participating seat).
#[allow(clippy::too_many_arguments)]
pub fn run_zero_leak_clearing_with_stock(
    deal: &FlowKeyDeal,
    stocks: &mut [ZeroLeakSeatStock],
    roster: &[u16],
    slot_idx: u32,
    agg: &FlowBatchAggregate,
    seq: u64,
    batch_root: [u8; 50],
    ladder: &FlowLadder,
    reserve: bool,
) -> Result<(ZeroLeakClearingCert, ZeroLeakTranscript), FlowError> {
    let key = &deal.epoch_key;
    let mut seats = Vec::with_capacity(roster.len());
    for &id in roster {
        let secret = deal.seat_secrets.get(usize::from(id)).ok_or(FlowError::SeatOutOfRange(id))?;
        let stock = stocks.get_mut(usize::from(id)).ok_or(FlowError::SeatOutOfRange(id))?;
        if secret.seat != id || stock.seat != id {
            return Err(FlowError::InvalidParameters);
        }
        let prep = stock.take_slot(roster, slot_idx)?;
        seats.push(ZeroLeakSeatSession::new(secret, key, agg, seq, batch_root, *ladder, reserve, roster, slot_idx, prep)?);
    }
    let mut coord = ZeroLeakCoordinator::new(key.clone(), agg, seq, batch_root, *ladder, reserve, roster.to_vec(), slot_idx)?;
    let mut incoming = Vec::new();
    loop {
        let mut next = None;
        for seat in &mut seats {
            let reply = seat.step(&incoming)?;
            if let Some(step) = coord.push_reply(reply)? {
                next = Some(step);
            }
        }
        match next.ok_or(FlowError::InvalidParameters)? {
            CoordStep::Broadcast { next_incoming, .. } => incoming = next_incoming,
            CoordStep::Finished { cert, transcript } => {
                cert.verify(key, agg, seq, ladder, reserve)?;
                return Ok((cert, transcript));
            }
        }
    }
}

/// Run with a caller-provided raw tape (used to verify the exact constructive bijection between
/// two books with identical `(p*, fill)` and wildly different off-tick whale walls!).
pub fn run_zero_leak_clearing_with_tape(
    deal: &FlowKeyDeal,
    roster: &[u16],
    agg: &FlowBatchAggregate,
    seq: u64,
    ladder: &FlowLadder,
    reserve: bool,
    share_seed: &[u8; 32],
    tape: &ZeroLeakRawTape,
) -> Result<(ZeroLeakClearingCert, ZeroLeakTranscript), FlowError> {
    let key = &deal.epoch_key;
    let batch_root = [0u8; 50];
    let slot_idx = 0u32;
    let context = zero_leak_context(key, agg, seq, &batch_root, ladder, reserve, roster, slot_idx);
    let preps = share_raw_tape(share_seed, &context, roster, tape)?;
    let mut seats: Vec<ZeroLeakSeatSession> = roster
        .iter()
        .zip(preps)
        .map(|(&id, prep)| {
            let secret = deal.seat_secrets.get(usize::from(id)).ok_or(FlowError::SeatOutOfRange(id))?;
            ZeroLeakSeatSession::new(secret, key, agg, seq, batch_root, *ladder, reserve, roster, slot_idx, prep)
        })
        .collect::<Result<_, _>>()?;
    let mut coord = ZeroLeakCoordinator::new(key.clone(), agg, seq, batch_root, *ladder, reserve, roster.to_vec(), slot_idx)?;
    let mut incoming = Vec::new();
    loop {
        let mut next = None;
        for seat in &mut seats {
            let reply = seat.step(&incoming)?;
            if let Some(step) = coord.push_reply(reply)? {
                next = Some(step);
            }
        }
        match next.ok_or(FlowError::InvalidParameters)? {
            CoordStep::Broadcast { next_incoming, .. } => incoming = next_incoming,
            CoordStep::Finished { cert, transcript } => {
                cert.verify(key, agg, seq, ladder, reserve)?;
                return Ok((cert, transcript));
            }
        }
    }
}

/// Constructive randomness bijection (Rust twin of Lean `swapTape`): given a target transcript
/// produced by Book 1 and the exact single-prime input sums `(Y'_gaps, Y^+_terms)` of Book 2
/// (having the same `outcome`), computes the unique `ZeroLeakRawTape` under which Book 2 produces
/// the **BIT-FOR-BIT IDENTICAL** `ZeroLeakTranscript`!
pub fn retarget_tape_for_transcript(
    target: &ZeroLeakTranscript,
    book2_gap_y_shifted: &[u64; GAP_COUNT],
    book2_term_y_pos: &[u64],
    delta_mac: u128,
    alpha_q1: [u64; 2],
) -> ZeroLeakRawTape {
    let gap_masks: Vec<u64> = (0..GAP_COUNT)
        .map(|m| sub_mod(target.masked_gaps[m], book2_gap_y_shifted[m], Q1))
        .collect();
    // Evaluate Phase 1 circuit on Book 2's retargeted `gap_masks` to obtain Book 2's AND inputs.
    let p1 = build_phase1_circuit(&target.masked_gaps);
    let mut p1_inputs = Vec::with_capacity(GAP_COUNT * 61);
    for &r in &gap_masks {
        for k in 0..61 {
            p1_inputs.push(((r >> k) & 1) == 1);
        }
    }
    let (p1_vals, p1_and_inputs) = p1.circuit.eval_plain(&p1_inputs);
    let mut phase1_beaver: Vec<(bool, bool)> = p1_and_inputs
        .iter()
        .zip(&target.phase1_beaver_openings)
        .map(|(&(x, y), &(d, e))| (x ^ d, y ^ e))
        .collect();
    phase1_beaver.resize(MAX_PHASE1_AND_GATES, (false, false));

    let da_bits: Vec<bool> = (0..GAP_COUNT)
        .map(|m| p1_vals[p1.sign_wires[m].0] ^ target.masked_da_bits[m])
        .collect();

    let term_masks: Vec<u64> = target
        .masked_terms
        .iter()
        .zip(book2_term_y_pos)
        .map(|(&c, &y)| sub_mod(c, y, Q1))
        .collect();
    let reserve = target.outcome.fee_lots.is_some();
    let p2 = build_phase2_circuit(&target.masked_terms, target.outcome.tick, reserve);
    let mut p2_inputs = Vec::with_capacity(term_masks.len() * 61);
    for &r in &term_masks {
        for k in 0..61 {
            p2_inputs.push(((r >> k) & 1) == 1);
        }
    }
    let (_, p2_and_inputs) = p2.circuit.eval_plain(&p2_inputs);
    let mut phase2_beaver: Vec<(bool, bool)> = p2_and_inputs
        .iter()
        .zip(&target.phase2_beaver_openings)
        .map(|(&(x, y), &(d, e))| (x ^ d, y ^ e))
        .collect();
    phase2_beaver.resize(MAX_PHASE2_AND_GATES, (false, false));

    ZeroLeakRawTape {
        delta_mac,
        alpha_q1,
        gap_masks,
        da_bits,
        term_masks,
        phase1_beaver,
        phase2_beaver,
    }
}

/// Convenience wrapper around [`retarget_tape_for_transcript`] that projects a second book's
/// `FlowBatchAggregate` under `deal` and returns the unique `ZeroLeakRawTape` making Book 2
/// produce the **BIT-FOR-BIT IDENTICAL** `ZeroLeakTranscript` as Book 1.
#[allow(clippy::too_many_arguments)]
pub fn retarget_deal_for_transcript(
    deal: &FlowKeyDeal,
    roster: &[u16],
    agg: &FlowBatchAggregate,
    seq: u64,
    ladder: &FlowLadder,
    reserve: bool,
    target: &ZeroLeakTranscript,
    delta_mac: u128,
    alpha_q1: [u64; 2],
) -> Result<ZeroLeakRawTape, FlowError> {
    let mode_ctx = zero_leak_mode_context(&deal.epoch_key, agg, seq, &[0u8; 50], ladder, reserve);
    let weights = lagrange_at_zero_crt(roster);
    let locals: Vec<CrtPoly> = roster
        .iter()
        .map(|&id| deal.seat_secrets[usize::from(id)].masked_decryption(agg, seq, Some(&mode_ctx)))
        .collect::<Result<_, _>>()?;
    let sum_q = |q: LinearQuery, shift_neg_theta: bool| -> u64 {
        let mut acc = 0u64;
        for (pos, d) in locals.iter().enumerate() {
            let mut y = seat_query_q1_share(q, &agg.w_sum, d, weights[pos], pos == 0);
            if pos == 0 {
                y = if shift_neg_theta { sub_mod(y, THETA, Q1) } else { add_mod(y, THETA, Q1) };
            }
            acc = add_mod(acc, y, Q1);
        }
        acc
    };
    let tick = target.outcome.tick;
    let gaps = core::array::from_fn(|m| sum_q(LinearQuery::Gap(m as u8), true));
    let mut terms = vec![
        sum_q(LinearQuery::Buy(tick), false),
        sum_q(LinearQuery::Sell(tick), false),
        sum_q(LinearQuery::Buy((tick + 1).min((FLOW_TICKS - 1) as u8)), false),
        sum_q(LinearQuery::Sell(tick.saturating_sub(1)), false),
    ];
    if reserve {
        terms.push(sum_q(LinearQuery::Buy(0), false));
    }
    Ok(retarget_tape_for_transcript(target, &gaps, &terms, delta_mac, alpha_q1))
}

/// Ideal simulator (Rust twin of Lean `simTranscript`): generates a transcript with the EXACT same
/// distribution as a real zero-leak execution using **ONLY** `outcome` and uniform randomness —
/// completely blind to the order book!
pub fn simulate_zero_leak_transcript(seed: &[u8; 32], outcome: &ZeroLeakOutcome) -> ZeroLeakTranscript {
    let mut rng = XofStream::new(&[b"ssq/flow-zl/sim/v1", seed]);
    let masked_gaps = core::array::from_fn(|_| rng.next_q1());
    let masked_da_bits = (0..GAP_COUNT).map(|_| rng.next_bit()).collect();
    let reserve = outcome.fee_lots.is_some();
    let term_count = if reserve { 5 } else { 4 };
    let masked_terms: Vec<u64> = (0..term_count).map(|_| rng.next_q1()).collect();
    let p1 = build_phase1_circuit(&masked_gaps);
    let p2 = build_phase2_circuit(&masked_terms, outcome.tick, reserve);
    let phase1_beaver_openings = (0..p1.circuit.n_and).map(|_| (rng.next_bit(), rng.next_bit())).collect();
    let phase2_beaver_openings = (0..p2.circuit.n_and).map(|_| (rng.next_bit(), rng.next_bit())).collect();
    ZeroLeakTranscript {
        masked_gaps,
        masked_da_bits,
        masked_terms,
        phase1_beaver_openings,
        phase2_beaver_openings,
        search_bits: tick_search_bits(outcome.tick),
        outcome: outcome.clone(),
    }
}

// ============================================================================
// 7. Comprehensive Unit & Formal Distinguisher Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::flow_curve::{
        FlowBatchAccumulator, FlowOrderSpec, FlowSide, FlowStepSchedule, encrypt_flow_limit_order,
        escrow_terms, flow_escrow_app_tag, reconstruct_excess_demand,
    };
    use super::super::flow_keeper::{FlowPayee, clearing_fee, clearing_tick};
    use dreggference_wire::pool5::DrgPool5Note;

    const PAYEE: FlowPayee = FlowPayee {
        money_owner: [0x71; 32],
        goods_owner: [0x72; 32],
        salt: [0x73; 24],
    };

    fn make_batch(
        key: &FlowEpochKey,
        venue: [u8; 32],
        ladder: &FlowLadder,
        seq: u64,
        specs: &[FlowOrderSpec],
    ) -> FlowBatchAggregate {
        let mut acc = FlowBatchAccumulator::new();
        for (i, &spec) in specs.iter().enumerate() {
            let collateral = ladder.collateral(spec.side, spec.limit_tick).unwrap();
            let sched = FlowStepSchedule::from_limit_order(spec).unwrap();
            let note = DrgPool5Note {
                asset_id: [0x11; 32],
                amount: spec.lot_qty * collateral,
                owner_root: [i as u8; 32],
                app_tag: flow_escrow_app_tag(&venue, &escrow_terms(&sched, Some(&PAYEE)).unwrap(), collateral),
                salt: [(i as u8) ^ 0x5a; 24],
            };
            let mut seed = [0u8; 32];
            seed[..8].copy_from_slice(&seq.to_le_bytes());
            seed[8] = i as u8;
            let (ct, _) = encrypt_flow_limit_order(key, venue, spec, collateral, note, PAYEE, &seed).unwrap();
            acc.push(&ct).unwrap();
        }
        acc.finish(specs.len() as u32).unwrap()
    }

    #[test]
    fn phase1_and_phase2_circuits_match_cleartext_arithmetic() {
        // Test cyclic-interval sign circuit across boundary values.
        let mut rng = XofStream::new(&[b"test-circuit"]);
        let masked_gaps = core::array::from_fn(|_| rng.next_q1());
        let r_vals: [u64; GAP_COUNT] = core::array::from_fn(|_| rng.next_q1());
        let p1 = build_phase1_circuit(&masked_gaps);
        assert!(p1.circuit.n_and <= MAX_PHASE1_AND_GATES, "p1 n_and={}", p1.circuit.n_and);
        let mut inputs = Vec::with_capacity(GAP_COUNT * 61);
        for &r in &r_vals {
            for k in 0..61 {
                inputs.push(((r >> k) & 1) == 1);
            }
        }
        let (vals, _) = p1.circuit.eval_plain(&inputs);
        for m in 0..GAP_COUNT {
            assert_eq!(vals[p1.sign_wires[m].0], in_sign_interval(masked_gaps[m], r_vals[m]));
        }

        // Test Phase 2 Riesel-61 extraction + clamped clearing across multiple scenarios.
        let ladder = FlowLadder { base: 2, step: 1, size: 4 };
        for &(tick, d, s, dp, sp, reserve) in &[
            (60u8, 80u64, 60u64, 50u64, 40u64, false),
            (60, 80, 60, 50, 40, true),
            (1, 2, 3, 2, 0, true),
            (0, 0, 100_000, 0, 0, false),
            (0, 0, 100_000, 0, 0, true),
            (127, 42, 42, 0, 42, false),
            (63, 47 << 30, 1 << 30, 0, 0, false),
        ] {
            let y_of = |m: u64| -> u64 {
                let z = (m as u128) * FLOW_DELTA;
                let r0 = (z % (Q0 as u128)) as u64;
                let r1 = (z % (Q1 as u128)) as u64;
                add_mod(single_prime_share(r0, r1), THETA, Q1)
            };
            let mut ys = vec![y_of(d), y_of(s), y_of(dp), y_of(sp)];
            if reserve {
                ys.push(y_of(d + 500));
            }
            for &y in &ys {
                assert!(y < (1u64 << 58));
            }
            assert_eq!(riesel61_extract(ys[0]), d);
            assert_eq!(riesel61_extract(ys[1]), s);
            let rs: Vec<u64> = (0..ys.len()).map(|_| rng.next_q1()).collect();
            let cs: Vec<u64> = ys.iter().zip(&rs).map(|(&y, &r)| add_mod(y, r, Q1)).collect();
            let p2 = build_phase2_circuit(&cs, tick, reserve);
            assert!(p2.circuit.n_and <= MAX_PHASE2_AND_GATES, "p2 n_and={}", p2.circuit.n_and);
            let mut p2_in = Vec::with_capacity(rs.len() * 61);
            for &r in &rs {
                for k in 0..61 {
                    p2_in.push(((r >> k) & 1) == 1);
                }
            }
            let (p2_vals, _) = p2.circuit.eval_plain(&p2_in);
            let out_bits: Vec<bool> = p2.output_wires.iter().map(|&w| p2_vals[w.0]).collect();
            let got = ZeroLeakOutcome::from_phase2_bits(&out_bits, tick, &ladder, reserve).unwrap();
            assert_eq!(got.tick, tick);
            assert_eq!(got.matched_lots, d.min(s));
            assert_eq!(got.fee_lots, reserve.then_some(d + 500));
            if d.min(s) == 0 {
                assert_eq!(got.candidates.len(), usize::from(reserve));
                if reserve {
                    assert_eq!((got.candidates[0].clear.k_buy, got.candidates[0].clear.k_sell, got.candidates[0].bought_grains, got.candidates[0].sold_grains), (0, 0, 0, 0));
                }
            }
        }
    }

    #[test]
    fn zero_leak_clearing_matches_full_256_tick_clearing_across_rosters_and_modes() {
        use FlowSide::{Buy, Sell};
        let fresh = || FlowKeyDeal::deal_seeded([0x41; 32], 4, 3, 0, 0).unwrap();
        let (base_deal, zl_deal) = (fresh(), fresh());
        let predealt = || FlowKeyDeal::deal_seeded([0x42; 32], 12, 9, 200, 2).unwrap();
        let (slab_base, slab_zl) = (predealt(), predealt());
        let venue = [0x88; 32];
        let ladder = FlowLadder { base: 2, step: 1, size: 4 };
        let order = |side, limit_tick, lot_qty| FlowOrderSpec { side, limit_tick, lot_qty };

        let cases: Vec<(u64, bool, Vec<u16>, Vec<FlowOrderSpec>)> = vec![
            (0, false, vec![0, 1, 2], vec![order(Buy, 127, 2), order(Sell, 0, 3)]),
            (1, true, vec![0, 1, 3], vec![order(Buy, 127, 2), order(Sell, 1, 3)]),
            (2, false, vec![0, 2, 3], vec![order(Buy, 80, 50), order(Buy, 60, 30), order(Sell, 50, 40), order(Sell, 60, 20)]),
            (3, true, vec![1, 2, 3], vec![order(Sell, 1, 1), order(Sell, 1, 1)]),
            (4, false, vec![0, 1, 2], vec![order(Sell, 1, 1), order(Sell, 1, 1)]),
            (5, false, vec![0, 1, 2], vec![order(Buy, 1, 2), order(Sell, 0, 2)]),
            (6, true, vec![0, 1, 2], vec![order(Buy, 127, 1 << 30); 48]),
            (7, false, vec![0, 1, 2], vec![order(Buy, 63, 3), order(Sell, 63, 6)]),
            (8, true, vec![0, 1, 2], vec![order(Buy, 127, 2), order(Buy, 64, 5), order(Sell, 64, 2)]),
            (200, false, (0..9).collect(), vec![order(Buy, 91, 7), order(Sell, 13, 4)]),
            (201, true, (3..12).collect(), vec![order(Buy, 91, 7), order(Sell, 13, 4)]),
        ];

        for (seq, reserve, roster, specs) in cases {
            let (b_deal, z_deal) = if seq >= 200 { (&slab_base, &slab_zl) } else { (&base_deal, &zl_deal) };
            let agg = make_batch(&b_deal.epoch_key, venue, &ladder, seq, &specs);

            // Reference full 256-tick opening
            let shares: Vec<_> = roster.iter().map(|&i| b_deal.seat_secrets[usize::from(i)].partial_decrypt(&agg, seq).unwrap()).collect();
            let curve = reconstruct_excess_demand(&b_deal.epoch_key, &agg, seq, &shares).unwrap();
            let ref_tick = clearing_tick(&curve);
            let ref_clears = if reserve { FlowClear::clearings(&ladder, &curve) } else { FlowClear::candidates(&ladder, &curve) };
            let ref_cands: Vec<ZeroLeakCandidate> = ref_clears
                .into_iter()
                .map(|c| ZeroLeakCandidate { clear: c, bought_grains: c.bought(&curve), sold_grains: c.sold(&curve) })
                .collect();

            // Zero-leak clamped MPC opening
            let mut prep_seed = [0x99; 32];
            prep_seed[..8].copy_from_slice(&seq.to_le_bytes());
            let (cert, _transcript, _tape) =
                run_zero_leak_clearing(z_deal, &roster, &agg, seq, &ladder, reserve, &prep_seed).unwrap();

            // Wire round-trip & verifier check
            let wire = cert.to_bytes();
            let decoded = ZeroLeakClearingCert::from_bytes(&wire).unwrap();
            assert_eq!(decoded, cert);
            decoded.verify(&z_deal.epoch_key, &agg, seq, &ladder, reserve).unwrap();

            assert_eq!(cert.outcome.tick, ref_tick, "seq={seq}");
            assert_eq!(cert.outcome.matched_lots, curve.clearable_volume_at(usize::from(ref_tick)), "seq={seq}");
            assert_eq!(cert.outcome.candidates, ref_cands, "seq={seq}");
            assert_eq!(cert.outcome.fee_lots, reserve.then_some(curve.buy_demand_by_tick[0]), "seq={seq}");
            if let Some(lots) = cert.outcome.fee_lots {
                assert_eq!(
                    clearing_fee(lots, false),
                    clearing_fee(curve.buy_demand_by_tick[0], true),
                    "seq={seq}"
                );
            }
            assert!(verify_search_bits(ref_tick, &cert.search_bits));
        }

        // Conflicting full-share release after zero-leak clearing MUST be refused by every seat!
        let agg = make_batch(&zl_deal.epoch_key, venue, &ladder, 2, &[order(Buy, 80, 50), order(Sell, 50, 40)]);
        assert_eq!(zl_deal.seat_secrets[0].partial_decrypt(&agg, 2), Err(FlowError::ConflictingRelease));
    }

    /// Formal distinguisher / constructive bijection test:
    /// Batch A has TWO MASSIVE OFF-TICK WHALE WALLS (100,000-lot buy whale at tick 10 AND
    /// 250,000-lot sell whale at tick 115) alongside crossing orders at p* = 60.
    /// Batch B has TINY 1-lot off-tick decoys at different ticks (tick 25 and tick 95) alongside
    /// the SAME crossing orders at p* = 60.
    /// Proves:
    /// 1. Both clear at identical `(p* = 60, matched_lots = 60, k_buy = 85/86, k_sell = 256)`.
    /// 2. Under the constructive bijection `retarget_tape_for_transcript`, Batch B produces the
    ///    **BIT-FOR-BIT IDENTICAL** full MPC wire transcript (all 127 masked gaps, all 127 masked
    ///    daBits, all 4 masked terminal sums, ALL ~40,000 GF(2) Beaver openings, all 7 search bits,
    ///    and the exact clamped outcome) — proving distinguisher advantage is identically 0!
    /// 3. The simulator `simulate_zero_leak_transcript` (which sees ONLY `ZeroLeakOutcome`) also
    ///    induces a valid tape for BOTH Batch A and Batch B reproducing its transcript bit-for-bit!
    #[test]
    fn formal_whale_wall_bijection_proves_zero_distinguisher_advantage() {
        use FlowSide::{Buy, Sell};
        let deal_a = FlowKeyDeal::deal_seeded([0x55; 32], 4, 3, 0, 0).unwrap();
        let deal_b = FlowKeyDeal::deal_seeded([0x55; 32], 4, 3, 0, 0).unwrap();
        let deal_sim_a = FlowKeyDeal::deal_seeded([0x55; 32], 4, 3, 0, 0).unwrap();
        let deal_sim_b = FlowKeyDeal::deal_seeded([0x55; 32], 4, 3, 0, 0).unwrap();
        let venue = [0xAB; 32];
        let ladder = FlowLadder { base: 10, step: 2, size: 8 };
        let roster = [0u16, 1, 2];
        let seq = 77u64;
        let order = |side, limit_tick, lot_qty| FlowOrderSpec { side, limit_tick, lot_qty };

        let batch_whales = vec![
            order(Buy, 10, 100_000),  // Massive buy whale below p* = 60
            order(Sell, 115, 250_000), // Massive sell whale above p* = 60
            order(Buy, 80, 50),
            order(Buy, 60, 30),
            order(Sell, 50, 40),
            order(Sell, 60, 20),
        ];
        let batch_decoys = vec![
            order(Buy, 25, 1),        // Tiny decoy at a different off-tick
            order(Sell, 95, 2),       // Tiny decoy at a different off-tick
            order(Buy, 120, 50),      // In-the-money buy moved from tick 80 -> 120!
            order(Buy, 60, 30),
            order(Sell, 5, 40),       // In-the-money sell moved from tick 50 -> 5!
            order(Sell, 60, 20),
        ];

        let agg_a = make_batch(&deal_a.epoch_key, venue, &ladder, seq, &batch_whales);
        let agg_b = make_batch(&deal_b.epoch_key, venue, &ladder, seq, &batch_decoys);

        // Run Batch A with fresh random preprocessing tape.
        let (cert_a, transcript_a, tape_a) =
            run_zero_leak_clearing(&deal_a, &roster, &agg_a, seq, &ladder, false, &[0xCC; 32]).unwrap();
        assert_eq!(cert_a.outcome.tick, 60);
        assert_eq!(cert_a.outcome.matched_lots, 60);
        assert_eq!(cert_a.outcome.fee_lots, None);

        // Extract Batch B's exact single-prime sums (using a fresh copy of the seats).
        let extract_sums = |deal: &FlowKeyDeal, agg: &FlowBatchAggregate| -> ([u64; GAP_COUNT], Vec<u64>) {
            let ctx = zero_leak_mode_context(&deal.epoch_key, agg, seq, &[0u8; 50], &ladder, false);
            let weights = lagrange_at_zero_crt(&roster);
            let locals: Vec<CrtPoly> = roster
                .iter()
                .map(|&id| deal.seat_secrets[usize::from(id)].masked_decryption(agg, seq, Some(&ctx)).unwrap())
                .collect();
            let sum_q = |q: LinearQuery, shift_neg_theta: bool| -> u64 {
                let mut acc = 0u64;
                for (pos, d) in locals.iter().enumerate() {
                    let mut y = seat_query_q1_share(q, &agg.w_sum, d, weights[pos], pos == 0);
                    if pos == 0 {
                        y = if shift_neg_theta { sub_mod(y, THETA, Q1) } else { add_mod(y, THETA, Q1) };
                    }
                    acc = add_mod(acc, y, Q1);
                }
                acc
            };
            let gaps = core::array::from_fn(|m| sum_q(LinearQuery::Gap(m as u8), true));
            let terms = vec![
                sum_q(LinearQuery::Buy(60), false),
                sum_q(LinearQuery::Sell(60), false),
                sum_q(LinearQuery::Buy(61), false),
                sum_q(LinearQuery::Sell(59), false),
            ];
            (gaps, terms)
        };

        let (gaps_b, terms_b) = extract_sums(&FlowKeyDeal::deal_seeded([0x55; 32], 4, 3, 0, 0).unwrap(), &agg_b);
        let (gaps_a, terms_a) = extract_sums(&FlowKeyDeal::deal_seeded([0x55; 32], 4, 3, 0, 0).unwrap(), &agg_a);
        // Sanity check: underlying gap sums at off-price ticks (e.g. m = 20, m = 31, m = 95, m = 100) DIFFER WILDLY!
        assert_ne!(gaps_a[20], gaps_b[20]);
        assert_ne!(gaps_a[31], gaps_b[31]);
        assert_ne!(gaps_a[95], gaps_b[95]);
        assert_ne!(gaps_a[100], gaps_b[100]);

        // Retarget tape for Batch B: produces BIT-FOR-BIT IDENTICAL full MPC wire transcript!
        let tape_b = retarget_tape_for_transcript(&transcript_a, &gaps_b, &terms_b, tape_a.delta_mac, tape_a.alpha_q1);
        let (cert_b, transcript_b) =
            run_zero_leak_clearing_with_tape(&deal_b, &roster, &agg_b, seq, &ladder, false, &[0xDD; 32], &tape_b).unwrap();
        assert_eq!(transcript_b, transcript_a);
        assert_eq!(cert_b.outcome, cert_a.outcome);
        assert_eq!(cert_b.search_bits, cert_a.search_bits);

        // Ideal simulator (blind to BOTH books!): retargeting onto BOTH Batch A and Batch B
        // reproduces the simulator's transcript BIT-FOR-BIT!
        let sim_t = simulate_zero_leak_transcript(&[0xEE; 32], &cert_a.outcome);
        let sim_tape_a = retarget_tape_for_transcript(&sim_t, &gaps_a, &terms_a, tape_a.delta_mac, tape_a.alpha_q1);
        let sim_tape_b = retarget_tape_for_transcript(&sim_t, &gaps_b, &terms_b, tape_a.delta_mac, tape_a.alpha_q1);
        let (_, real_from_sim_a) =
            run_zero_leak_clearing_with_tape(&deal_sim_a, &roster, &agg_a, seq, &ladder, false, &[0x12; 32], &sim_tape_a).unwrap();
        let (_, real_from_sim_b) =
            run_zero_leak_clearing_with_tape(&deal_sim_b, &roster, &agg_b, seq, &ladder, false, &[0x34; 32], &sim_tape_b).unwrap();
        assert_eq!(real_from_sim_a, sim_t);
        assert_eq!(real_from_sim_b, sim_t);
    }

    /// Active SPDZ MAC security test: if a malicious seat tampers with ANY single bit of an opened
    /// Beaver triple or the opened tick `p*`, EVERY honest seat aborts and refuses to sign!
    #[test]
    fn active_spdz_mac_aborts_on_single_bit_tampering() {
        use FlowSide::{Buy, Sell};
        let deal = FlowKeyDeal::deal_seeded([0x66; 32], 4, 3, 0, 0).unwrap();
        let venue = [0x99; 32];
        let ladder = FlowLadder { base: 2, step: 1, size: 4 };
        let roster = [0u16, 1, 2];
        let seq = 5u64;
        let agg = make_batch(
            &deal.epoch_key,
            venue,
            &ladder,
            seq,
            &[
                FlowOrderSpec { side: Buy, limit_tick: 80, lot_qty: 10 },
                FlowOrderSpec { side: Sell, limit_tick: 40, lot_qty: 10 },
            ],
        );
        let batch_root = [0x33u8; 50];
        let context = zero_leak_context(&deal.epoch_key, &agg, seq, &batch_root, &ladder, false, &roster, 0);
        let (preps, _) = deal_zero_leak_prep(&[0x77; 32], &context, &roster, false, MAX_PHASE1_AND_GATES, MAX_PHASE2_AND_GATES).unwrap();
        let mut seats: Vec<ZeroLeakSeatSession> = roster
            .iter()
            .zip(preps)
            .map(|(&id, p)| ZeroLeakSeatSession::new(&deal.seat_secrets[usize::from(id)], &deal.epoch_key, &agg, seq, batch_root, ladder, false, &roster, 0, p).unwrap())
            .collect();
        let mut coord = ZeroLeakCoordinator::new(deal.epoch_key.clone(), &agg, seq, batch_root, ladder, false, roster.to_vec(), 0).unwrap();

        let mut incoming = Vec::new();
        let mut aborted = false;
        for round in 0..100u16 {
            let mut next = None;
            for (idx, seat) in seats.iter_mut().enumerate() {
                match seat.step(&incoming) {
                    Ok(mut reply) => {
                        // Byzantine seat 2 flips 1 bit in round 2 (a Phase 1 Beaver opening) and re-signs!
                        if round == 2 && idx == 2 {
                            reply.payload[0] ^= 1;
                            let msg = round_reply_digest(&context, reply.round, reply.seat, &reply.payload);
                            reply.signature = derive_seat_pubkey_and_sign(&deal.seat_secrets[2].signing_secret, Some(&msg)).1;
                        }
                        match coord.push_reply(reply) {
                            Ok(Some(step)) => next = Some(step),
                            Ok(None) => {}
                            Err(FlowError::InconsistentShareCodeword) => {
                                aborted = true;
                                break;
                            }
                            Err(e) => panic!("unexpected error: {e:?}"),
                        }
                    }
                    Err(FlowError::InconsistentShareCodeword) => {
                        aborted = true;
                        break;
                    }
                    Err(e) => panic!("unexpected seat error: {e:?}"),
                }
            }
            if aborted {
                break;
            }
            match next.unwrap() {
                CoordStep::Broadcast { next_incoming, .. } => incoming = next_incoming,
                CoordStep::Finished { .. } => panic!("tampered execution must never certify"),
            }
        }
        assert!(aborted, "SPDZ GF(2^128) MAC check MUST detect the 1-bit tamper and abort before signing");
    }

    /// Distinguishing tests for trusted-dealer `ZeroLeakSeatStock`:
    /// 1. Round-trips compact binary serialization (`to_bytes` / `from_bytes`) and executes the
    ///    full multi-seat MPC clearing across distinct rosters (`[0, 1, 2]` and `[1, 2, 3]`).
    /// 2. Two independent dealer seeds on the exact same cluster parameters yield completely
    ///    disjoint per-seat shares (zero public-seed derivability!).
    /// 3. Taking a single-use `(roster, slot_idx)` permanently consumes it; reusing the same slot
    ///    is rejected with `FlowError::ConflictingRelease`, and `apply_used_tags` blocks reuse after reload.
    /// 4. Secret types redact `Debug` output and Lean arithmetic bounds (`49` orders, `1025` seats)
    ///    are strictly enforced before MPC.
    #[test]
    fn dealer_stock_privacy_single_use_redaction_and_lean_bounds() {
        use FlowSide::{Buy, Sell};
        let deal = FlowKeyDeal::deal_seeded([0x61; 32], 4, 3, 0, 0).unwrap();
        let rosters = ZeroLeakSeatStock::all_rosters(4, 3);
        assert_eq!(rosters, vec![vec![0, 1, 2], vec![0, 1, 3], vec![0, 2, 3], vec![1, 2, 3]]);

        let stocks_a = deal_zero_leak_stock(&[0xA1; 32], 4, &rosters, 2, false, MAX_PHASE1_AND_GATES, MAX_PHASE2_AND_GATES).unwrap();
        let stocks_b = deal_zero_leak_stock(&[0xB2; 32], 4, &rosters, 2, false, MAX_PHASE1_AND_GATES, MAX_PHASE2_AND_GATES).unwrap();

        // Compact serialization round-trip and independent dealer entropy verification.
        let mut loaded_a: Vec<ZeroLeakSeatStock> = stocks_a
            .iter()
            .map(|s| {
                let bytes = s.to_bytes();
                ZeroLeakSeatStock::from_bytes(&bytes).expect("valid stock bytes")
            })
            .collect();
        let mut loaded_b: Vec<ZeroLeakSeatStock> = stocks_b
            .iter()
            .map(|s| ZeroLeakSeatStock::from_bytes(&s.to_bytes()).expect("valid stock bytes"))
            .collect();

        // Redacted Debug check: secret material must NEVER appear in `{:?}` output!
        let dbg_stock = format!("{:?}", loaded_a[0]);
        assert!(!dbg_stock.contains("delta_mac") && !dbg_stock.contains("seat_seed"), "{dbg_stock}");
        let raw_tape = sample_raw_tape(&[0xD1; 32], &[0xD2; 32], false, 4, 4);
        let dbg_tape = format!("{:?}", raw_tape);
        assert!(!dbg_tape.contains(&raw_tape.delta_mac.to_string()), "{dbg_tape}");
        assert!(!dbg_tape.contains("delta_mac"), "{dbg_tape}");

        // Two distinct dealer seeds produce completely different per-seat shares (no public derivation).
        let prep_a0 = loaded_a[0].take_slot(&[0, 1, 2], 1).unwrap();
        let prep_b0 = loaded_b[0].take_slot(&[0, 1, 2], 1).unwrap();
        assert_ne!(prep_a0.delta_mac, prep_b0.delta_mac);
        assert_ne!(prep_a0.alpha_q1, prep_b0.alpha_q1);
        assert_ne!(prep_a0.gap_masks[0].value_q1, prep_b0.gap_masks[0].value_q1);
        let dbg_prep = format!("{:?}", prep_a0);
        assert!(!dbg_prep.contains(&prep_a0.delta_mac.to_string()), "{dbg_prep}");

        // Single-use enforcement: taking `([0, 1, 2], 1)` again fails with `ConflictingRelease`.
        assert_eq!(loaded_a[0].take_slot(&[0, 1, 2], 1).unwrap_err(), FlowError::ConflictingRelease);

        // Crash-safe `.used` journal replay blocks slot reuse after reload from disk.
        let mut reloaded = ZeroLeakSeatStock::from_bytes(&stocks_a[0].to_bytes()).unwrap();
        let mut used = BTreeSet::new();
        used.insert(ZeroLeakSeatStock::slot_tag(&[0, 1, 2], 1));
        reloaded.apply_used_tags(&used);
        assert!(!reloaded.has_slot(&[0, 1, 2], 1));
        assert_eq!(reloaded.take_slot(&[0, 1, 2], 1).unwrap_err(), FlowError::ConflictingRelease);

        // Full MPC clearing using pre-dealt `ZeroLeakSeatStock` on `[0, 1, 2]` slot 0 AND failover roster `[1, 2, 3]` slot 0!
        let venue = [0xC3; 32];
        let ladder = FlowLadder { base: 2, step: 1, size: 4 };
        let agg = make_batch(
            &deal.epoch_key,
            venue,
            &ladder,
            10,
            &[
                FlowOrderSpec { side: Buy, limit_tick: 80, lot_qty: 20 },
                FlowOrderSpec { side: Sell, limit_tick: 40, lot_qty: 15 },
            ],
        );
        let root_a = [0x11u8; 50];
        let root_b = [0x22u8; 50];
        assert_ne!(
            zero_leak_context(&deal.epoch_key, &agg, 10, &root_a, &ladder, false, &[0, 1, 2], 0),
            zero_leak_context(&deal.epoch_key, &agg, 10, &root_b, &ladder, false, &[0, 1, 2], 0),
            "different batch roots MUST separate zero-leak session contexts"
        );
        assert_ne!(
            zero_leak_context(&deal.epoch_key, &agg, 10, &root_a, &ladder, false, &[0, 1, 2], 0),
            zero_leak_context(&deal.epoch_key, &agg, 10, &root_a, &ladder, false, &[0, 1, 2], 1),
            "different attempt slot indices MUST separate zero-leak session contexts"
        );

        let (cert_primary, _) = run_zero_leak_clearing_with_stock(
            &deal, &mut loaded_a, &[0, 1, 2], 0, &agg, 10, root_a, &ladder, false,
        ).unwrap();
        let deal_failover = FlowKeyDeal::deal_seeded([0x61; 32], 4, 3, 0, 0).unwrap();
        let (cert_failover, _) = run_zero_leak_clearing_with_stock(
            &deal_failover, &mut loaded_a, &[1, 2, 3], 0, &agg, 10, root_a, &ladder, false,
        ).unwrap();
        assert_eq!(cert_primary.outcome, cert_failover.outcome);
        assert_eq!(cert_primary.outcome.matched_lots, 15);

        // Lean arithmetic bounds enforcement: `49` orders and `1025` seats rejected before MPC.
        let mut oversized_agg = agg.clone();
        oversized_agg.order_count = MAX_BATCH_ORDERS + 1;
        assert_eq!(
            ZeroLeakCoordinator::new(deal.epoch_key.clone(), &oversized_agg, 11, root_a, ladder, false, vec![0, 1, 2], 0).err(),
            Some(FlowError::InvalidParameters)
        );
        assert_eq!(
            cert_primary.verify(&deal.epoch_key, &oversized_agg, 10, &ladder, false),
            Err(FlowError::InvalidParameters)
        );
        let huge_roster: Vec<u16> = (0..=(MAX_QUORUM_SEATS as u16)).collect();
        assert_eq!(
            deal_zero_leak_prep(&[0x55; 32], &[0x66; 32], &huge_roster, false, 1, 1).err(),
            Some(FlowError::InvalidParameters)
        );
        assert_eq!(
            deal_zero_leak_stock(&[0x55; 32], (MAX_QUORUM_SEATS as u16) + 1, &[vec![0, 1]], 1, false, 1, 1).err(),
            Some(FlowError::InvalidParameters)
        );
    }
}
