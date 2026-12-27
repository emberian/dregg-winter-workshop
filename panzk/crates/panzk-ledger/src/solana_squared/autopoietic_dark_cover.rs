// SPDX-License-Identifier: AGPL-3.0-or-later
//! Autopoietic passive dark-batch cover liquidity, uniform dyadic 256-anchor ring selection, and
//! VK-independent `Pool5` cryptographic-agility migration (Lean `PanZk.Pool.OwlAgileComposablePrivacy`).
//!
//! ## What This Module Provides
//! 1. **Conserved Constant-Product Passive Dark Cover ([`AutopoieticDarkCoverPolicy`])**:
//!    - Derives a deterministic, strictly backed, constant-product (`base * quote` non-decreasing)
//!      passive AMM step-delta curve ([`FlowStepSchedule`]) over the 128-tick [`FlowLadder`] from
//!      an [`AutopoieticVenue`]'s protocol reserve balances ([`PassiveReserveState`]).
//!    - Injects the passive reserve curve + optional bounded, non-mirrored encrypted cover noise
//!      (`TurboShake256`, unbiased rejection sampling) into the dark-batch [`AggregateExcessDemand`].
//!    - Enables immediate 1-batch crossing for `N = 1` lone human traders within the reserve spread
//!      instead of waiting up to 10 minutes for a human counterparty, while enforcing BOTH exact
//!      `(base, quote)` conservation AND the strict `x * y` pricing law (`verify_authorized_passive_trade`)
//!      so off-market ticks, zero-price ladders, or adversarial order sequences can never drain
//!      protocol inventory.
//!    - *Claim boundary:* 1-batch execution and `x * y` non-decreasing conservation are proved
//!      algebraic invariants; sub-2s wall-clock latency is an operational measurement property of
//!      1-batch settlement, never traded against conservation or pricing checks.
//! 2. **Uniform Dyadic Anchor-Ring Selection ([`DyadicAnchorPolicy`])**:
//!    - Selects wallet spend anchors uniformly from a power-of-two age bucket `[min_age, min_age + 2^k)`
//!      inside the 256-anchor ring (`ANCHORS = 256`, newest-last indexing matching `View::anchors`),
//!      eliminating wallet sync-lag and activity-timing leakage caused by deterministic latest-anchor
//!      selection.
//! 3. **Assumption-Cone `Pool5` Agility & VK-Independent Nullifier Guard ([`UnifiedPool5AgilityState`])**:
//!    - Mirrors Lean `AgilePoolVk`, `DeprecationPolicy`, and `UnifiedPool5State.spendUnderVk`:
//!      derives canonical `Pool5` nullifiers exclusively via `dreggference_wire::pool5::pool5_nullifier`
//!      (independent of `vk_id`, `pool5_desc`, and assumption cone) so cross-VK spends during a
//!      bounded grace window (`vkOld` + `vkNew` both active) can NEVER double-spend a note.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use dreggference_wire::pool5::{
    POOL5_QUAD_DEPTH, Pool5SpendPublic, Pool5SpendWitness, pool5_input_index, pool5_nullifier,
};
use dsig_field::keccak::TurboShake256;

use super::autopoietic_venue::{AutopoieticVenue, VenueKey};
use super::compact_dark_order::{OrderStatus, OrderTerms};
use super::flow_curve::{
    AggregateExcessDemand, FLOW_MAX_AGGREGATE_LOTS, FLOW_TICKS, FlowOrderSpec, FlowSide,
    FlowStepSchedule,
};
use super::flow_keeper::{FlowClear, FlowLadder, GRAINS, clearing_tick};
use super::shielded_amm::ANCHORS;
use super::shielded_note::note_asset;

/// Exact anchor-ring capacity matching `dsig_solana_wire::note_out::ANCHORS` and Lean `anchorRingSize`.
pub const ANCHOR_RING_SIZE: usize = ANCHORS;
/// Maximum dyadic bucket exponent (`2^8 = 256 = ANCHORS`).
pub const MAX_DYADIC_BUCKET_LOG2: u8 = 8;
/// Basis-points denominator (`10,000 = 100%`).
pub const BPS_DENOM: u128 = 10_000;

const COVER_NOISE_DOMAIN: &[u8] = b"DRGADC/cover-noise/v1";
const DYADIC_ANCHOR_DOMAIN: &[u8] = b"DRGADC/dyadic-anchor/v1";

/// Errors returned by passive cover derivation, settlement, anchor selection, or agile VK checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AutopoieticCoverError {
    /// Ladder has zero base, zero step, zero size, or price overflows `u64`.
    InvalidLadder,
    /// Invalid spread, band width, or reserve fraction configuration.
    InvalidBandConfig,
    /// Protocol reserve has zero base or zero quote balance.
    ZeroReserve,
    /// Requested fill exceeds protocol reserve inventory or violates the `x * y` pricing law.
    UnauthorizedOrInsufficientReserve,
    /// Off-market tick violates the authorized side/price invariant.
    OffMarketTick,
    /// Order has invalid tick (`>= 128`), zero lots, or exceeds `FLOW_MAX_AGGREGATE_LOTS`.
    InvalidOrder,
    /// Arithmetic overflow in checked `u64`/`u128` accumulation.
    Overflow,
    /// Invalid anchor ring length (`0` or `> ANCHOR_RING_SIZE`).
    InvalidAnchorRing,
    /// Invalid dyadic bucket (`bucket_log2 == 0`, `> 8`, or `min_age + 2^k > ring_len`).
    InvalidAnchorBucket,
    /// Note is younger than the oldest anchor in the requested dyadic bucket.
    NoteTooYoungForBucket,
    /// Verification key is unregistered or retired past its grace window.
    InvalidVerificationKey,
    /// The Pool5 opening or its claimed public statement does not match this pool.
    InvalidSpendWitness,
    /// Anchor is not present in the active anchor ring.
    UnknownAnchor,
    /// Nullifier was already spent (including cross-VK replay during a migration grace window).
    DuplicateNullifier,
}

// ============================================================================
// 1. Protocol Passive Reserve State & Constant-Product Pricing Law
// ============================================================================

/// Protocol-owned passive reserve balances in base (goods) and quote (money) atomic units.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PassiveReserveState {
    pub base_units: u64,
    pub quote_units: u64,
}

impl PassiveReserveState {
    pub const fn new(base_units: u64, quote_units: u64) -> Self {
        Self { base_units, quote_units }
    }

    /// Derive the passive reserve balances directly from a live [`AutopoieticVenue`] and its [`VenueKey`].
    pub fn from_autopoietic_venue(
        venue: &AutopoieticVenue,
        key: &VenueKey,
    ) -> Result<Self, AutopoieticCoverError> {
        if !key.sound() || venue.vault.depth() == 0 {
            return Err(AutopoieticCoverError::ZeroReserve);
        }
        let base_units = venue
            .vault
            .base_lots
            .checked_mul(key.lot_size)
            .ok_or(AutopoieticCoverError::Overflow)?;
        let quote_units = venue.vault.quote;
        if base_units == 0 || quote_units == 0 {
            return Err(AutopoieticCoverError::ZeroReserve);
        }
        Ok(Self { base_units, quote_units })
    }

    /// Exact `u128` constant-product invariant `k = base_units * quote_units`.
    #[inline]
    pub const fn invariant_xy(&self) -> u128 {
        (self.base_units as u128) * (self.quote_units as u128)
    }

    /// Deterministically locate the largest tick `t ∈ 0..128` whose marginal price
    /// `ladder.price(t) / ladder.size` is `<= quote_units / base_units` (or `0` if spot is below tick 0),
    /// using exact `u128` cross-multiplication with zero floating point.
    pub fn spot_tick(&self, ladder: &FlowLadder) -> Result<u8, AutopoieticCoverError> {
        validate_ladder(ladder)?;
        if self.base_units == 0 || self.quote_units == 0 {
            return Err(AutopoieticCoverError::ZeroReserve);
        }
        let lhs_spot = u128::from(self.quote_units) * u128::from(ladder.size);
        let mut best: u8 = 0;
        for t in 0..(FLOW_TICKS as u8) {
            let p = ladder.price(t).ok_or(AutopoieticCoverError::InvalidLadder)?;
            let rhs = u128::from(self.base_units) * u128::from(p);
            if rhs <= lhs_spot {
                best = t;
            } else {
                break;
            }
        }
        Ok(best)
    }

    /// Authorize and apply a single passive reserve crossing of `grains` at `clear`
    /// (`sell_base = true`: reserve sells `grains` of base and receives quote;
    ///  `sell_base = false`: reserve buys `grains` of base and pays quote).
    ///
    /// Enforces:
    /// 1. Positive price and size (`clear.well_formed()`),
    /// 2. Exact balance solvency (`base_delta <= base_units` / `quote_delta <= quote_units`),
    /// 3. Exact `(base, quote)` conservation, AND
    /// 4. Exact constant-product pricing law `after.invariant_xy() >= self.invariant_xy()`
    ///    (blocking hostile off-market tick drainage).
    pub fn apply_authorized_crossing(
        &self,
        clear: &FlowClear,
        sell_base: bool,
        grains: u64,
    ) -> Result<Self, AutopoieticCoverError> {
        if !clear.well_formed() {
            return Err(AutopoieticCoverError::InvalidLadder);
        }
        if grains == 0 {
            return Ok(*self);
        }
        let base_delta_u128 = u128::from(grains)
            .checked_mul(u128::from(clear.size))
            .ok_or(AutopoieticCoverError::Overflow)?;
        let quote_delta_u128 = u128::from(grains)
            .checked_mul(u128::from(clear.price))
            .ok_or(AutopoieticCoverError::Overflow)?;
        let base_delta =
            u64::try_from(base_delta_u128).map_err(|_| AutopoieticCoverError::Overflow)?;
        let quote_delta =
            u64::try_from(quote_delta_u128).map_err(|_| AutopoieticCoverError::Overflow)?;

        let after = if sell_base {
            let base_after = self
                .base_units
                .checked_sub(base_delta)
                .ok_or(AutopoieticCoverError::UnauthorizedOrInsufficientReserve)?;
            // Constant-product sell-side pricing law:
            // (B - ΔB) * price >= Q * size  <=>  (B - ΔB) * (Q + ΔQ) >= B * Q
            let lhs = u128::from(base_after)
                .checked_mul(u128::from(clear.price))
                .ok_or(AutopoieticCoverError::Overflow)?;
            let rhs = u128::from(self.quote_units)
                .checked_mul(u128::from(clear.size))
                .ok_or(AutopoieticCoverError::Overflow)?;
            if lhs < rhs {
                return Err(AutopoieticCoverError::OffMarketTick);
            }
            let quote_after = self
                .quote_units
                .checked_add(quote_delta)
                .ok_or(AutopoieticCoverError::Overflow)?;
            Self { base_units: base_after, quote_units: quote_after }
        } else {
            let quote_after = self
                .quote_units
                .checked_sub(quote_delta)
                .ok_or(AutopoieticCoverError::UnauthorizedOrInsufficientReserve)?;
            let base_after = self
                .base_units
                .checked_add(base_delta)
                .ok_or(AutopoieticCoverError::Overflow)?;
            // Constant-product buy-side pricing law:
            // (B + ΔB) * price <= Q * size  <=>  (B + ΔB) * (Q - ΔQ) >= B * Q
            let lhs = u128::from(base_after)
                .checked_mul(u128::from(clear.price))
                .ok_or(AutopoieticCoverError::Overflow)?;
            let rhs = u128::from(self.quote_units)
                .checked_mul(u128::from(clear.size))
                .ok_or(AutopoieticCoverError::Overflow)?;
            if lhs > rhs {
                return Err(AutopoieticCoverError::OffMarketTick);
            }
            Self { base_units: base_after, quote_units: quote_after }
        };

        debug_assert!(after.invariant_xy() >= self.invariant_xy());
        Ok(after)
    }
}

/// Validate that `ladder` is strictly positive and strictly monotonically increasing across all 128 ticks.
pub fn validate_ladder(ladder: &FlowLadder) -> Result<(), AutopoieticCoverError> {
    if ladder.base == 0 || ladder.step == 0 || ladder.size == 0 {
        return Err(AutopoieticCoverError::InvalidLadder);
    }
    let top_price = ladder
        .price((FLOW_TICKS - 1) as u8)
        .ok_or(AutopoieticCoverError::InvalidLadder)?;
    // Ensure a single lot at top tick fits in u64 without overflow.
    top_price
        .checked_mul(GRAINS)
        .ok_or(AutopoieticCoverError::InvalidLadder)?;
    ladder
        .size
        .checked_mul(GRAINS)
        .ok_or(AutopoieticCoverError::InvalidLadder)?;
    Ok(())
}

// ============================================================================
// 2. Uniform Dyadic 256-Anchor Ring Policy (`DyadicAnchorPolicy`)
// ============================================================================

/// Quantized uniform dyadic anchor-age bucket policy over the 256-anchor ring
/// (Lean `PanZk.Pool.OwlAgileComposablePrivacy.AnchorPolicy`).
///
/// Samples an anchor age uniformly from `[min_age, min_age + 2^bucket_log2)` so any two wallets
/// with sync lag `<= min_age` and note age `>= min_age + 2^bucket_log2 - 1` emit identically
/// distributed anchor indices (`TV = 0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DyadicAnchorPolicy {
    /// Minimum anchor age (`>= max_wallet_sync_lag`).
    pub min_age: usize,
    /// Power-of-two bucket width exponent `k ∈ 1..=8` (`width = 2^k`).
    pub bucket_log2: u8,
}

/// Selected anchor index and metadata inside a newest-last anchor ring (`View::anchors`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnchorSelection {
    /// Anchor age in blocks (`0` = newest, `ring_len - 1` = oldest).
    pub age: usize,
    /// Exact slice index `ring_len - 1 - age` into newest-last `View::anchors`.
    pub ring_index: usize,
    /// Lower bound of the sampled dyadic age bucket.
    pub bucket_min_age: usize,
    /// Power-of-two cardinality `2^bucket_log2` of the sampled dyadic bucket.
    pub bucket_width: usize,
}

impl DyadicAnchorPolicy {
    pub const fn new(min_age: usize, bucket_log2: u8) -> Self {
        Self { min_age, bucket_log2 }
    }

    /// Bucket cardinality `2^bucket_log2` (`0` if `bucket_log2 > 8`).
    #[inline]
    pub const fn width(&self) -> usize {
        if self.bucket_log2 == 0 || self.bucket_log2 > MAX_DYADIC_BUCKET_LOG2 {
            0
        } else {
            1usize << self.bucket_log2
        }
    }

    /// Oldest anchor age included in this bucket (`min_age + width - 1`).
    pub const fn max_age(&self) -> Option<usize> {
        let w = self.width();
        if w == 0 {
            return None;
        }
        match self.min_age.checked_add(w - 1) {
            Some(m) if m < ANCHOR_RING_SIZE => Some(m),
            _ => None,
        }
    }

    /// Validate that this policy fits inside `ring_len <= ANCHOR_RING_SIZE`.
    pub fn validate(&self, ring_len: usize) -> Result<(), AutopoieticCoverError> {
        if ring_len == 0 || ring_len > ANCHOR_RING_SIZE {
            return Err(AutopoieticCoverError::InvalidAnchorRing);
        }
        let w = self.width();
        if w == 0 {
            return Err(AutopoieticCoverError::InvalidAnchorBucket);
        }
        let end = self
            .min_age
            .checked_add(w)
            .ok_or(AutopoieticCoverError::InvalidAnchorBucket)?;
        if end > ring_len {
            return Err(AutopoieticCoverError::InvalidAnchorBucket);
        }
        Ok(())
    }

    /// Choose the largest dyadic bucket `2^k` (`k ∈ 1..=8`) starting at `min_age` that fits both
    /// `ring_len` and `note_age` (every anchor in `[min_age, min_age + 2^k)` contains the note).
    pub fn largest_fitting(ring_len: usize, min_age: usize, note_age: usize) -> Option<Self> {
        if ring_len == 0 || ring_len > ANCHOR_RING_SIZE {
            return None;
        }
        let usable_end = ring_len.min(note_age.saturating_add(1));
        if min_age >= usable_end {
            return None;
        }
        let avail = usable_end - min_age;
        if avail < 2 {
            return None;
        }
        let mut k = MAX_DYADIC_BUCKET_LOG2;
        while k >= 1 {
            let w = 1usize << k;
            if w <= avail && min_age + w <= ring_len {
                return Some(Self { min_age, bucket_log2: k });
            }
            k -= 1;
        }
        None
    }

    /// Sample an unbiased uniform anchor age in `[min_age, min_age + 2^bucket_log2)` from
    /// 32-byte caller entropy (zero modulo bias because `width` is a power of two).
    ///
    /// Notice `note_age` is ONLY checked for eligibility (`note_age >= max_age`) and is NEVER
    /// absorbed into the XOF — ensuring identical distribution for all eligible note ages!
    pub fn select_anchor_index(
        &self,
        ring_len: usize,
        note_age: usize,
        entropy: &[u8; 32],
    ) -> Result<AnchorSelection, AutopoieticCoverError> {
        self.validate(ring_len)?;
        let w = self.width();
        let max_age = self.min_age + w - 1;
        if note_age < max_age {
            return Err(AutopoieticCoverError::NoteTooYoungForBucket);
        }
        let mut xof = TurboShake256::new(0x1f);
        xof.absorb(DYADIC_ANCHOR_DOMAIN)
            .absorb_u64(self.min_age as u64)
            .absorb_u64(u64::from(self.bucket_log2))
            .absorb(entropy);
        let mut raw = [0u8; 2];
        xof.squeeze(&mut raw);
        let mask = (w - 1) as u16;
        let offset = usize::from(u16::from_le_bytes(raw) & mask);
        let age = self.min_age + offset;
        let ring_index = ring_len - 1 - age;
        Ok(AnchorSelection {
            age,
            ring_index,
            bucket_min_age: self.min_age,
            bucket_width: w,
        })
    }

    /// Select an actual 32-byte anchor root from a newest-last anchor ring slice (`View::anchors`).
    pub fn select_anchor(
        &self,
        ring: &[[u8; 32]],
        note_age: usize,
        entropy: &[u8; 32],
    ) -> Result<([u8; 32], AnchorSelection), AutopoieticCoverError> {
        let sel = self.select_anchor_index(ring.len(), note_age, entropy)?;
        Ok((ring[sel.ring_index], sel))
    }
}

// ============================================================================
// 3. `AutopoieticDarkCoverPolicy` — Passive AMM Curve Injection & Settlement
// ============================================================================

/// Policy governing passive `AutopoieticVenue` reserve-band injection into dark batches and
/// dyadic anchor-ring selection for wallet spends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AutopoieticDarkCoverPolicy {
    pub ladder: FlowLadder,
    /// Minimum half-spread in ticks around the reserve spot tick (`>= 1` prevents self-crossing).
    pub half_spread_ticks: u8,
    /// Number of active passive price levels deployed on each side of the spread (`1..=64`).
    pub band_width_ticks: u8,
    /// Maximum fraction of base/quote reserves committed to any single batch in bps (`1..=10_000`).
    pub max_reserve_fraction_bps: u16,
    /// Maximum bounded cover-noise amplitude `M` per band tick (`0` = deterministic passive curve only).
    pub max_cover_noise_lots: u64,
    /// Wallet dyadic anchor-ring policy over the 256-anchor ring.
    pub anchor_policy: DyadicAnchorPolicy,
}

/// Deterministic constant-product passive AMM step schedule derived from a protocol reserve state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PassiveCoverCurve {
    pub spot_tick: u8,
    pub bid_tick: u8,
    pub ask_tick: u8,
    pub schedule: FlowStepSchedule,
    /// Dedicated constant-product noise headroom reserved at `bid_tick` (so random buy cover
    /// noise `c_buy ∈ [0, reserved_buy_noise_lots]` never violates `x * y`).
    pub reserved_buy_noise_lots: u64,
    /// Dedicated constant-product noise headroom reserved at `ask_tick` (so random sell cover
    /// noise `c_sell ∈ [0, reserved_sell_noise_lots]` never violates `x * y`).
    pub reserved_sell_noise_lots: u64,
    pub max_sell_lots: u64,
    pub max_buy_lots: u64,
    pub max_base_backing_units: u128,
    pub max_quote_backing_units: u128,
}

/// Result of clearing a dark batch with passive `AutopoieticVenue` reserve cover + optional noise.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DarkBatchWithCoverOutcome {
    pub clear: FlowClear,
    pub passive_curve: PassiveCoverCurve,
    pub combined_aggregate: AggregateExcessDemand,
    pub human_bought_grains: u64,
    pub human_sold_grains: u64,
    /// Net grains sold by the passive reserve (`> 0`: reserve sold base for quote; `< 0`: reserve bought base for quote).
    pub reserve_net_sold_grains: i128,
    /// Whether at least one human order crossed and filled immediately in this single batch.
    pub filled_immediately: bool,
    pub reserve_before: PassiveReserveState,
    pub reserve_after: PassiveReserveState,
}

impl AutopoieticDarkCoverPolicy {
    pub fn validate(&self) -> Result<(), AutopoieticCoverError> {
        validate_ladder(&self.ladder)?;
        if self.half_spread_ticks == 0 || self.half_spread_ticks >= 64 {
            return Err(AutopoieticCoverError::InvalidBandConfig);
        }
        if self.band_width_ticks == 0 || self.band_width_ticks > 64 {
            return Err(AutopoieticCoverError::InvalidBandConfig);
        }
        if self.max_reserve_fraction_bps == 0
            || u128::from(self.max_reserve_fraction_bps) > BPS_DENOM
        {
            return Err(AutopoieticCoverError::InvalidBandConfig);
        }
        if self.max_cover_noise_lots > FLOW_MAX_AGGREGATE_LOTS {
            return Err(AutopoieticCoverError::InvalidBandConfig);
        }
        Ok(())
    }

    /// Maximum cumulative passive sell lots authorized at `tick` under BOTH the constant-product
    /// `x * y` pricing law (`(B - L * 256 * size) * price(tick) >= Q * size`) AND the per-batch
    /// reserve cap `max_sell_base_cap`.
    fn max_xy_sell_lots_at(
        &self,
        reserve: &PassiveReserveState,
        tick: u8,
        max_sell_base_cap: u128,
    ) -> Result<u64, AutopoieticCoverError> {
        let price = u128::from(
            self.ladder
                .price(tick)
                .ok_or(AutopoieticCoverError::InvalidLadder)?,
        );
        let size = u128::from(self.ladder.size);
        let b = u128::from(reserve.base_units);
        let q = u128::from(reserve.quote_units);
        let b_times_p = b.checked_mul(price).ok_or(AutopoieticCoverError::Overflow)?;
        let q_times_s = q.checked_mul(size).ok_or(AutopoieticCoverError::Overflow)?;
        if b_times_p <= q_times_s {
            return Ok(0);
        }
        // Max grains G satisfying (B - G * size) * price >= Q * size:
        // G * size * price <= B * price - Q * size
        let denom = size
            .checked_mul(price)
            .ok_or(AutopoieticCoverError::Overflow)?;
        let max_grains_xy = (b_times_p - q_times_s) / denom;
        let max_grains_cap = max_sell_base_cap / size;
        let max_grains = max_grains_xy.min(max_grains_cap);
        let lots = (max_grains / u128::from(GRAINS)).min(u128::from(FLOW_MAX_AGGREGATE_LOTS));
        Ok(lots as u64)
    }

    /// Maximum cumulative passive buy lots authorized at `tick` under BOTH the constant-product
    /// `x * y` pricing law (`(B + L * 256 * size) * price(tick) <= Q * size`) AND the per-batch
    /// quote cap `max_buy_quote_cap`.
    fn max_xy_buy_lots_at(
        &self,
        reserve: &PassiveReserveState,
        tick: u8,
        max_buy_quote_cap: u128,
    ) -> Result<u64, AutopoieticCoverError> {
        let price = u128::from(
            self.ladder
                .price(tick)
                .ok_or(AutopoieticCoverError::InvalidLadder)?,
        );
        let size = u128::from(self.ladder.size);
        let b = u128::from(reserve.base_units);
        let q = u128::from(reserve.quote_units);
        let b_times_p = b.checked_mul(price).ok_or(AutopoieticCoverError::Overflow)?;
        let q_times_s = q.checked_mul(size).ok_or(AutopoieticCoverError::Overflow)?;
        if q_times_s <= b_times_p {
            return Ok(0);
        }
        // Max grains G satisfying (B + G * size) * price <= Q * size:
        // G * size * price <= Q * size - B * price
        let denom = size
            .checked_mul(price)
            .ok_or(AutopoieticCoverError::Overflow)?;
        let max_grains_xy = (q_times_s - b_times_p) / denom;
        let max_grains_cap = max_buy_quote_cap / price;
        let max_grains = max_grains_xy.min(max_grains_cap);
        let lots = (max_grains / u128::from(GRAINS)).min(u128::from(FLOW_MAX_AGGREGATE_LOTS));
        Ok(lots as u64)
    }

    /// Deterministically derive the conserved, constant-product-backed passive AMM step-delta curve
    /// over the 128-tick ladder from `reserve`.
    ///
    /// Guarantees:
    /// - `bid_tick < ask_tick` (strict non-self-crossing spread);
    /// - Every passive sell step lies on `t >= ask_tick` where `price(t) / size > Q / B`;
    /// - Every passive buy step lies on `t <= bid_tick` where `price(t) / size < Q / B`;
    /// - Cumulative sell supply at every tick `t` satisfies `(B - S(t)*256*size)*price(t) >= Q*size`;
    /// - Cumulative buy demand at every tick `t` satisfies `(B + D(t)*256*size)*price(t) <= Q*size`;
    /// - Total worst-case backing fits within `reserve.base_units` and `reserve.quote_units`.
    pub fn derive_passive_curve(
        &self,
        reserve: &PassiveReserveState,
    ) -> Result<PassiveCoverCurve, AutopoieticCoverError> {
        self.validate()?;
        let spot_tick = reserve.spot_tick(&self.ladder)?;
        let bid_tick = spot_tick.saturating_sub(self.half_spread_ticks);
        let mut ask_tick = spot_tick
            .saturating_add(self.half_spread_ticks)
            .min((FLOW_TICKS - 1) as u8);
        if ask_tick <= bid_tick {
            if bid_tick < (FLOW_TICKS - 1) as u8 {
                ask_tick = bid_tick + 1;
            } else {
                return Err(AutopoieticCoverError::InvalidBandConfig);
            }
        }

        let max_sell_base_cap =
            u128::from(reserve.base_units) * u128::from(self.max_reserve_fraction_bps) / BPS_DENOM;
        let max_buy_quote_cap =
            u128::from(reserve.quote_units) * u128::from(self.max_reserve_fraction_bps) / BPS_DENOM;

        let mut sell_steps = [0u64; FLOW_TICKS];
        let sell_end = ask_tick
            .saturating_add(self.band_width_ticks - 1)
            .min((FLOW_TICKS - 1) as u8);
        let mut cum_sell_reserved: u64 = 0;
        let mut cum_sell_det: u64 = 0;
        let mut reserved_sell_noise_lots: u64 = 0;
        for t in ask_tick..=sell_end {
            let target_cum = self.max_xy_sell_lots_at(reserve, t, max_sell_base_cap)?;
            if target_cum > cum_sell_reserved {
                let delta = target_cum - cum_sell_reserved;
                if t == ask_tick && self.max_cover_noise_lots > 0 && delta >= 2 {
                    // Reserve up to half of `ask_tick`'s x*y depth for independent cover noise,
                    // keeping deterministic passive depth + max noise <= target_cum at every tick!
                    let noise_cap = self.max_cover_noise_lots.min(delta / 2);
                    let det = delta - noise_cap;
                    sell_steps[usize::from(t)] = det;
                    reserved_sell_noise_lots = noise_cap;
                    cum_sell_det = cum_sell_det
                        .checked_add(det)
                        .ok_or(AutopoieticCoverError::Overflow)?;
                } else {
                    sell_steps[usize::from(t)] = delta;
                    cum_sell_det = cum_sell_det
                        .checked_add(delta)
                        .ok_or(AutopoieticCoverError::Overflow)?;
                }
                cum_sell_reserved = target_cum;
            }
        }

        let mut buy_steps = [0u64; FLOW_TICKS];
        let buy_start = bid_tick.saturating_sub(self.band_width_ticks - 1);
        let mut cum_buy_reserved: u64 = 0;
        let mut cum_buy_det: u64 = 0;
        let mut reserved_buy_noise_lots: u64 = 0;
        let mut worst_quote_backing: u128 = 0;
        // Walk downward from bid_tick to buy_start so cumulative buy demand increases at lower prices.
        for t in (buy_start..=bid_tick).rev() {
            let target_cum = self.max_xy_buy_lots_at(reserve, t, max_buy_quote_cap)?;
            if target_cum > cum_buy_reserved {
                let mut delta = target_cum - cum_buy_reserved;
                let price_lot = u128::from(
                    self.ladder
                        .price(t)
                        .ok_or(AutopoieticCoverError::InvalidLadder)?,
                ) * u128::from(GRAINS);
                // Ensure worst-case sum (including reserved noise at `bid_tick`) fits inside `max_buy_quote_cap`.
                let rem_quote = max_buy_quote_cap.saturating_sub(worst_quote_backing);
                let max_affordable_delta = (rem_quote / price_lot) as u64;
                delta = delta.min(max_affordable_delta);
                if delta > 0 {
                    if t == bid_tick && self.max_cover_noise_lots > 0 && delta >= 2 {
                        let noise_cap = self.max_cover_noise_lots.min(delta / 2);
                        let det = delta - noise_cap;
                        buy_steps[usize::from(t)] = det;
                        reserved_buy_noise_lots = noise_cap;
                        cum_buy_det = cum_buy_det
                            .checked_add(det)
                            .ok_or(AutopoieticCoverError::Overflow)?;
                    } else {
                        buy_steps[usize::from(t)] = delta;
                        cum_buy_det = cum_buy_det
                            .checked_add(delta)
                            .ok_or(AutopoieticCoverError::Overflow)?;
                    }
                    cum_buy_reserved = cum_buy_reserved
                        .checked_add(delta)
                        .ok_or(AutopoieticCoverError::Overflow)?;
                    worst_quote_backing = worst_quote_backing
                        .checked_add(u128::from(delta) * price_lot)
                        .ok_or(AutopoieticCoverError::Overflow)?;
                }
            }
        }

        let base_lot = u128::from(self.ladder.size) * u128::from(GRAINS);
        let max_base_backing_units = u128::from(cum_sell_reserved)
            .checked_mul(base_lot)
            .ok_or(AutopoieticCoverError::Overflow)?;

        debug_assert!(max_base_backing_units <= u128::from(reserve.base_units));
        debug_assert!(worst_quote_backing <= u128::from(reserve.quote_units));

        Ok(PassiveCoverCurve {
            spot_tick,
            bid_tick,
            ask_tick,
            schedule: FlowStepSchedule { buy_steps, sell_steps },
            reserved_buy_noise_lots,
            reserved_sell_noise_lots,
            max_sell_lots: cum_sell_det,
            max_buy_lots: cum_buy_det,
            max_base_backing_units,
            max_quote_backing_units: worst_quote_backing,
        })
    }

    /// Sample an unbiased, independent (non-mirrored) bounded cover-noise schedule strictly inside
    /// the constant-product headroom (`reserved_buy_noise_lots`, `reserved_sell_noise_lots`) set
    /// aside by [`Self::derive_passive_curve`].
    ///
    /// Drawing buy-side and sell-side noise independently prevents `AmbientFlowPrivacy.mirrored_reveals`
    /// and `balanced_reveals`, while staying strictly within BOTH `x * y` and reserve backing at
    /// every tick!
    pub fn sample_bounded_cover_noise(
        &self,
        curve: &PassiveCoverCurve,
        reserve: &PassiveReserveState,
        batch_seed: &[u8; 32],
    ) -> Result<FlowStepSchedule, AutopoieticCoverError> {
        self.validate()?;
        if self.max_cover_noise_lots == 0 {
            return Ok(FlowStepSchedule {
                buy_steps: [0u64; FLOW_TICKS],
                sell_steps: [0u64; FLOW_TICKS],
            });
        }

        let mut xof = TurboShake256::new(0x1f);
        xof.absorb(COVER_NOISE_DOMAIN)
            .absorb(batch_seed)
            .absorb_u64(u64::from(curve.bid_tick))
            .absorb_u64(u64::from(curve.ask_tick))
            .absorb_u64(reserve.base_units)
            .absorb_u64(reserve.quote_units);

        let mut buy_steps = [0u64; FLOW_TICKS];
        let mut sell_steps = [0u64; FLOW_TICKS];

        if curve.reserved_buy_noise_lots > 0 {
            buy_steps[usize::from(curve.bid_tick)] =
                sample_uniform_inclusive(&mut xof, curve.reserved_buy_noise_lots);
        }
        if curve.reserved_sell_noise_lots > 0 {
            sell_steps[usize::from(curve.ask_tick)] =
                sample_uniform_inclusive(&mut xof, curve.reserved_sell_noise_lots);
        }

        Ok(FlowStepSchedule { buy_steps, sell_steps })
    }

    /// Convert a list of human [`FlowOrderSpec`]s into an [`AggregateExcessDemand`].
    pub fn aggregate_human_orders(
        venue_id: [u8; 32],
        log_seq: u64,
        orders: &[FlowOrderSpec],
    ) -> Result<AggregateExcessDemand, AutopoieticCoverError> {
        let mut buy_demand = [0u64; FLOW_TICKS];
        let mut sell_supply = [0u64; FLOW_TICKS];
        for o in orders {
            if usize::from(o.limit_tick) >= FLOW_TICKS
                || o.lot_qty == 0
                || o.lot_qty > FLOW_MAX_AGGREGATE_LOTS
            {
                return Err(AutopoieticCoverError::InvalidOrder);
            }
            let lim = usize::from(o.limit_tick);
            match o.side {
                FlowSide::Buy => {
                    for slot in &mut buy_demand[..=lim] {
                        *slot = slot
                            .checked_add(o.lot_qty)
                            .filter(|v| *v <= FLOW_MAX_AGGREGATE_LOTS)
                            .ok_or(AutopoieticCoverError::Overflow)?;
                    }
                }
                FlowSide::Sell => {
                    for slot in &mut sell_supply[lim..] {
                        *slot = slot
                            .checked_add(o.lot_qty)
                            .filter(|v| *v <= FLOW_MAX_AGGREGATE_LOTS)
                            .ok_or(AutopoieticCoverError::Overflow)?;
                    }
                }
            }
        }
        Ok(AggregateExcessDemand {
            venue_id,
            log_seq,
            buy_demand_by_tick: buy_demand,
            sell_supply_by_tick: sell_supply,
        })
    }

    /// Inject a passive [`FlowStepSchedule`] (and optional bounded cover-noise schedule) into
    /// `human_agg`, preserving exact suffix-sum buy demand and prefix-sum sell supply monotonicity.
    pub fn inject_cover_into_aggregate(
        human_agg: &AggregateExcessDemand,
        passive: &FlowStepSchedule,
        noise: Option<&FlowStepSchedule>,
    ) -> Result<AggregateExcessDemand, AutopoieticCoverError> {
        let mut buy_steps = passive.buy_steps;
        let mut sell_steps = passive.sell_steps;
        if let Some(n) = noise {
            for t in 0..FLOW_TICKS {
                buy_steps[t] = buy_steps[t]
                    .checked_add(n.buy_steps[t])
                    .ok_or(AutopoieticCoverError::Overflow)?;
                sell_steps[t] = sell_steps[t]
                    .checked_add(n.sell_steps[t])
                    .ok_or(AutopoieticCoverError::Overflow)?;
            }
        }

        let mut out = human_agg.clone();
        // Suffix sum for buy demand D(t) = sum_{j = t..128} buy_steps[j].
        let mut suffix: u64 = 0;
        for t in (0..FLOW_TICKS).rev() {
            suffix = suffix
                .checked_add(buy_steps[t])
                .ok_or(AutopoieticCoverError::Overflow)?;
            out.buy_demand_by_tick[t] = out.buy_demand_by_tick[t]
                .checked_add(suffix)
                .filter(|v| *v <= FLOW_MAX_AGGREGATE_LOTS)
                .ok_or(AutopoieticCoverError::Overflow)?;
        }
        // Prefix sum for sell supply S(t) = sum_{j = 0..=t} sell_steps[j].
        let mut prefix: u64 = 0;
        for t in 0..FLOW_TICKS {
            prefix = prefix
                .checked_add(sell_steps[t])
                .ok_or(AutopoieticCoverError::Overflow)?;
            out.sell_supply_by_tick[t] = out.sell_supply_by_tick[t]
                .checked_add(prefix)
                .filter(|v| *v <= FLOW_MAX_AGGREGATE_LOTS)
                .ok_or(AutopoieticCoverError::Overflow)?;
        }
        Ok(out)
    }

    /// Clear a dark batch with passive `AutopoieticVenue` reserve cover + optional noise share,
    /// settle the net human residual against `reserve` under the strict constant-product `x * y`
    /// pricing law, and verify exact `(base, quote)` conservation!
    pub fn clear_and_settle_batch(
        &self,
        venue_id: [u8; 32],
        log_seq: u64,
        reserve: &PassiveReserveState,
        human_orders: &[FlowOrderSpec],
        cover_noise_seed: Option<&[u8; 32]>,
    ) -> Result<DarkBatchWithCoverOutcome, AutopoieticCoverError> {
        self.validate()?;
        let human_agg = Self::aggregate_human_orders(venue_id, log_seq, human_orders)?;
        let passive_curve = self.derive_passive_curve(reserve)?;
        let noise = match cover_noise_seed {
            Some(seed) => Some(self.sample_bounded_cover_noise(&passive_curve, reserve, seed)?),
            None => None,
        };
        let combined_aggregate =
            Self::inject_cover_into_aggregate(&human_agg, &passive_curve.schedule, noise.as_ref())?;

        let mut candidates = FlowClear::clearings(&self.ladder, &combined_aggregate);
        if candidates.is_empty() {
            if let Some(c) = FlowClear::new(&self.ladder, clearing_tick(&combined_aggregate), 0, 0) {
                candidates.push(c);
            }
        }
        if candidates.is_empty() {
            return Err(AutopoieticCoverError::InvalidLadder);
        }

        // Try each deterministic FlowClear candidate in order (`[few, more]`), accepting the first
        // candidate whose net human residual satisfies `apply_authorized_crossing` (exact x*y law).
        let mut last_err = AutopoieticCoverError::InvalidLadder;
        let mut chosen: Option<(FlowClear, u64, u64, i128, PassiveReserveState)> = None;
        for clear in candidates {
            let mut human_bought_grains: u64 = 0;
            let mut human_sold_grains: u64 = 0;
            for o in human_orders {
                let share = clear.share(o.side, o.limit_tick);
                let fill = o
                    .lot_qty
                    .checked_mul(share)
                    .ok_or(AutopoieticCoverError::Overflow)?;
                match o.side {
                    FlowSide::Buy => {
                        human_bought_grains = human_bought_grains
                            .checked_add(fill)
                            .ok_or(AutopoieticCoverError::Overflow)?;
                    }
                    FlowSide::Sell => {
                        human_sold_grains = human_sold_grains
                            .checked_add(fill)
                            .ok_or(AutopoieticCoverError::Overflow)?;
                    }
                }
            }
            let reserve_net_sold_grains =
                i128::from(human_bought_grains) - i128::from(human_sold_grains);
            let settled = if reserve_net_sold_grains > 0 {
                let delta_grains = u64::try_from(reserve_net_sold_grains)
                    .map_err(|_| AutopoieticCoverError::Overflow)?;
                reserve.apply_authorized_crossing(&clear, true, delta_grains)
            } else if reserve_net_sold_grains < 0 {
                let delta_grains = u64::try_from(-reserve_net_sold_grains)
                    .map_err(|_| AutopoieticCoverError::Overflow)?;
                reserve.apply_authorized_crossing(&clear, false, delta_grains)
            } else {
                Ok(*reserve)
            };
            match settled {
                Ok(reserve_after) => {
                    chosen = Some((
                        clear,
                        human_bought_grains,
                        human_sold_grains,
                        reserve_net_sold_grains,
                        reserve_after,
                    ));
                    break;
                }
                Err(e) => last_err = e,
            }
        }

        let (clear, human_bought_grains, human_sold_grains, reserve_net_sold_grains, reserve_after) =
            chosen.ok_or(last_err)?;

        // Explicit conservation check across human orders + passive reserve:
        // base_before + human_sold_base == base_after + human_bought_base
        // quote_before + human_bought_quote == quote_after + human_sold_quote
        let hb_base = u128::from(human_bought_grains) * u128::from(clear.size);
        let hs_base = u128::from(human_sold_grains) * u128::from(clear.size);
        let hb_quote = u128::from(human_bought_grains) * u128::from(clear.price);
        let hs_quote = u128::from(human_sold_grains) * u128::from(clear.price);
        debug_assert_eq!(
            u128::from(reserve.base_units) + hs_base,
            u128::from(reserve_after.base_units) + hb_base
        );
        debug_assert_eq!(
            u128::from(reserve.quote_units) + hb_quote,
            u128::from(reserve_after.quote_units) + hs_quote
        );

        let filled_immediately = human_bought_grains > 0 || human_sold_grains > 0;
        Ok(DarkBatchWithCoverOutcome {
            clear,
            passive_curve,
            combined_aggregate,
            human_bought_grains,
            human_sold_grains,
            reserve_net_sold_grains,
            filled_immediately,
            reserve_before: *reserve,
            reserve_after,
        })
    }

    /// Convenience bridge settling active `CompactDarkOrder` [`OrderTerms`] directly against
    /// `AutopoieticDarkCoverPolicy`, respecting [`OrderStatus::Malformed`] 0-fill refunds.
    pub fn clear_compact_orders_with_cover(
        &self,
        venue_id: [u8; 32],
        log_seq: u64,
        reserve: &PassiveReserveState,
        orders: &[(OrderTerms, OrderStatus)],
        cover_noise_seed: Option<&[u8; 32]>,
    ) -> Result<(DarkBatchWithCoverOutcome, Vec<(u64, u64, u64)>), AutopoieticCoverError> {
        let mut active_specs = Vec::with_capacity(orders.len());
        for (terms, status) in orders {
            if *status == OrderStatus::Active {
                terms
                    .check_well_funded(&self.ladder, FLOW_MAX_AGGREGATE_LOTS)
                    .map_err(|_| AutopoieticCoverError::InvalidOrder)?;
                active_specs.push(FlowOrderSpec {
                    side: terms.witness.side,
                    lot_qty: terms.witness.lots,
                    limit_tick: terms.witness.limit_tick,
                });
            }
        }
        let outcome =
            self.clear_and_settle_batch(venue_id, log_seq, reserve, &active_specs, cover_noise_seed)?;
        let mut settlements = Vec::with_capacity(orders.len());
        for (terms, status) in orders {
            let triple = terms
                .compute_settlement(&outcome.clear, *status)
                .map_err(|_| AutopoieticCoverError::InvalidOrder)?;
            settlements.push(triple);
        }
        Ok((outcome, settlements))
    }
}

/// Unbiased uniform sampling in `0..=max_inclusive` via rejection sampling on `TurboShake256`.
fn sample_uniform_inclusive(xof: &mut TurboShake256, max_inclusive: u64) -> u64 {
    if max_inclusive == 0 {
        return 0;
    }
    let span = u128::from(max_inclusive) + 1;
    let limit = (u128::from(u64::MAX) + 1) - ((u128::from(u64::MAX) + 1) % span);
    let mut buf = [0u8; 8];
    loop {
        xof.squeeze(&mut buf);
        let v = u128::from(u64::from_le_bytes(buf));
        if v < limit {
            return (v % span) as u64;
        }
    }
}

// ============================================================================
// 4. `AgilePoolVk`, Grace-Window Deprecation & VK-Independent Nullifier Guard
// ============================================================================

/// Cryptographic hardness assumption tag matching Lean `OwlAgileComposablePrivacy.CryptoPrimitiveTag`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CryptoPrimitiveTag {
    Sha3Qrom,
    Blake3Rom,
    ModuleSisKappaGe2,
    RlweRankGe2,
    VolePrg,
    Rank1SmoothRingSis,
    MlKem768,
    MlDsa65,
    ShamirGfQ1,
}

/// Bounded grace-window deprecation record matching Lean `DeprecationPolicy`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeprecationPolicy {
    pub tag: CryptoPrimitiveTag,
    pub deprecated_at: u64,
    pub grace_epochs: u64,
}

impl DeprecationPolicy {
    #[inline]
    pub const fn enforced_at(&self, cur_epoch: u64) -> bool {
        match self.deprecated_at.checked_add(self.grace_epochs) {
            Some(deadline) => cur_epoch >= deadline,
            None => false,
        }
    }
}

/// Agile `Pool5` verification key matching Lean `AgilePoolVk`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AgilePoolVk {
    pub vk_id: u64,
    pub epoch: u64,
    pub pool5_desc: [u8; 32],
    pub asset_scope: u64,
    pub floor_digest: [u8; 32],
    pub cone: Vec<CryptoPrimitiveTag>,
}

impl AgilePoolVk {
    pub fn valid_at(&self, policies: &[DeprecationPolicy], cur_epoch: u64) -> bool {
        self.cone.iter().all(|tag| {
            !policies
                .iter()
                .any(|p| p.enforced_at(cur_epoch) && p.tag == *tag)
        })
    }
}

/// Unified `Pool5` shielded-account agility state sharing ONE note tree, anchor ring, and
/// VK-independent nullifier set across rolling VK upgrades (Lean `UnifiedPool5State`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnifiedPool5AgilityState {
    /// Shielded::scope() of the ledger account, fixed across VK migrations.
    pub pool_scope: [u8; 32],
    pub asset_scope: u64,
    pub floor_digest: [u8; 32],
    pub active_vks: Vec<AgilePoolVk>,
    pub policies: Vec<DeprecationPolicy>,
    pub anchors: Vec<[u8; 32]>,
    pub spent_nullifiers: BTreeSet<[u8; 32]>,
    pub cur_epoch: u64,
    pub public_exits: u64,
}

impl UnifiedPool5AgilityState {
    /// Admit a successor `vk_new` and schedule bounded-grace deprecation of `compromised`
    /// without altering the anchor ring, spent nullifiers, or forcing public exits.
    pub fn migrate_vk(
        &mut self,
        vk_old_id: u64,
        vk_new: AgilePoolVk,
        compromised: CryptoPrimitiveTag,
        grace_epochs: u64,
    ) -> Result<(), AutopoieticCoverError> {
        let vk_old = self
            .active_vks
            .iter()
            .find(|v| v.vk_id == vk_old_id)
            .ok_or(AutopoieticCoverError::InvalidVerificationKey)?;
        if self.active_vks.iter().any(|v| v.vk_id == vk_new.vk_id)
            || vk_new.epoch <= vk_old.epoch
            || vk_new.asset_scope != self.asset_scope
            || vk_new.floor_digest != self.floor_digest
            || vk_new.cone.contains(&compromised)
        {
            return Err(AutopoieticCoverError::InvalidVerificationKey);
        }
        let deadline = self
            .cur_epoch
            .checked_add(grace_epochs)
            .ok_or(AutopoieticCoverError::Overflow)?;
        if !vk_new.valid_at(&self.policies, deadline) {
            return Err(AutopoieticCoverError::InvalidVerificationKey);
        }
        self.active_vks.push(vk_new);
        self.policies.push(DeprecationPolicy {
            tag: compromised,
            deprecated_at: self.cur_epoch,
            grace_epochs,
        });
        Ok(())
    }

    /// Canonical VK-independent `Pool5` nullifier (`dreggference_wire::pool5::pool5_nullifier`).
    /// Never mixes `vk_id`, `pool5_desc`, or assumption cone into the nullifier!
    pub fn canonical_nullifier(
        sk_spend: &[u8; 32],
        note_cm: &[u8; 32],
        leaf_idx: u64,
        pool_scope: &[u8; 32],
    ) -> [u8; 32] {
        pool5_nullifier(sk_spend, note_cm, leaf_idx, pool_scope)
    }

    /// Check the private opening against the whole public spend before consuming either
    /// nullifier. This is the witness-side transition, not an API for sending keys to a node.
    /// The statement's epoch claim cannot move the ledger clock back into grace.
    pub fn spend_under_vk(
        &mut self,
        vk: &AgilePoolVk,
        claimed_epoch: u64,
        statement: &Pool5SpendPublic,
        witness: &Pool5SpendWitness,
    ) -> Result<(), AutopoieticCoverError> {
        if claimed_epoch != self.cur_epoch
            || !self.active_vks.contains(vk)
            || vk.asset_scope != self.asset_scope
            || vk.floor_digest != self.floor_digest
            || !vk.valid_at(&self.policies, self.cur_epoch)
        {
            return Err(AutopoieticCoverError::InvalidVerificationKey);
        }
        if !self.anchors.contains(&witness.pool_root) {
            return Err(AutopoieticCoverError::UnknownAnchor);
        }
        if witness.depth != POOL5_QUAD_DEPTH
            || witness.pool_scope != self.pool_scope
            || ![note_asset(super::NATIVE), note_asset(self.asset_scope)].contains(&witness.tx_asset_id)
            || witness.in_notes.iter().all(|input| input.is_dummy)
        {
            return Err(AutopoieticCoverError::InvalidSpendWitness);
        }

        // Same owner, standard-note, exact slot/path, conservation and distinct-input
        // checks as Shielded's Pool5 trace. Never retain the private trace in state.
        let (checked, trace) = witness
            .build_statement_and_trace()
            .map_err(|_| AutopoieticCoverError::InvalidSpendWitness)?;
        drop(zeroize::Zeroizing::new(trace));
        let nfs = witness.in_notes.each_ref().map(|input| {
            Self::canonical_nullifier(
                &input.sk_spend,
                &input.note.commitment(),
                pool5_input_index(input.leaf_idx, input.is_dummy),
                &self.pool_scope,
            )
        });
        if &checked != statement || nfs != [checked.nf0, checked.nf1] {
            return Err(AutopoieticCoverError::InvalidSpendWitness);
        }
        if nfs.iter().any(|nf| self.spent_nullifiers.contains(nf)) {
            return Err(AutopoieticCoverError::DuplicateNullifier);
        }
        self.spent_nullifiers.extend(nfs);
        Ok(())
    }
}

// ============================================================================
// 5. Unit Tests (Conservation, Pricing Law, Instant N=1 Fill, Dyadic Anchors,
//    Cross-VK Double-Spend Prevention & Adversarial Controls)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::autopoietic_venue::{
        AutopoieticMove, Curve, DepthCurve, VenueKey, demo_kernel, kernel_digest,
    };
    use crate::solana_squared::bounty::KernelTerms;
    use crate::solana_squared::bounty_hunter::Weights;
    use crate::solana_squared::compact_dark_order::{KeeperMintCap, OrderWitness};
    use crate::solana_squared::market_evidence::Seen;
    use crate::solana_squared::NATIVE;

    fn test_policy() -> AutopoieticDarkCoverPolicy {
        AutopoieticDarkCoverPolicy {
            // Lean `sampleCoverBand` price shape: price(t) = 100 + 2 * t, size = 1.
            ladder: FlowLadder { base: 100, step: 2, size: 1 },
            half_spread_ticks: 1,
            band_width_ticks: 16,
            max_reserve_fraction_bps: 2_500, // 25% max reserve deployment per batch
            max_cover_noise_lots: 4,
            anchor_policy: DyadicAnchorPolicy::new(8, 4), // [8, 24)
        }
    }

    fn test_reserve() -> PassiveReserveState {
        // 1,000 lots of base (= 256,000 base units at size=1) and quote = 218 * 256,000 = 55,808,000
        // => exact spot = 218 => tick 59 (price(59) = 218), bid_tick = 58 (216), ask_tick = 60 (220).
        PassiveReserveState::new(1_000 * GRAINS, 218 * 1_000 * GRAINS)
    }

    #[test]
    fn lone_trader_executes_immediately_in_one_batch_without_stall() {
        let policy = test_policy();
        let reserve = test_reserve();
        let venue = [0x11; 32];

        // 1. Baseline WITHOUT passive cover: a lone human buyer stalls with 0 matched volume!
        let lone_buy = [FlowOrderSpec { side: FlowSide::Buy, lot_qty: 5, limit_tick: 65 }];
        let raw_agg =
            AutopoieticDarkCoverPolicy::aggregate_human_orders(venue, 1, &lone_buy).unwrap();
        let raw_clear = FlowClear::clearings(&policy.ladder, &raw_agg)[0];
        assert_eq!(raw_clear.bought(&raw_agg), 0, "without passive cover, lone buyer stalls");
        assert_eq!(raw_clear.tick, 65, "without passive cover, clearing tick leaks private limit");

        // 2. WITH AutopoieticDarkCoverPolicy: the exact same lone buyer fills 100% in 1 batch!
        let out_buy = policy
            .clear_and_settle_batch(venue, 1, &reserve, &lone_buy, Some(&[0xAA; 32]))
            .unwrap();
        assert!(out_buy.filled_immediately);
        assert_eq!(out_buy.clear.tick, 60, "clears at passive ask tick 60, hiding limit 65");
        assert_eq!(out_buy.human_bought_grains, 5 * GRAINS);
        assert_eq!(out_buy.human_sold_grains, 0);
        assert_eq!(out_buy.reserve_net_sold_grains, i128::from(5 * GRAINS));
        assert!(
            out_buy.reserve_after.invariant_xy() >= out_buy.reserve_before.invariant_xy(),
            "constant-product x*y must not decrease"
        );

        // 3. Lone human buyer with a DIFFERENT limit (75 vs 65) and DIFFERENT size (3 vs 5) clears
        // at the exact same tick 60, confirming tick-only invariance inside the passive band.
        let lone_buy_alt = [FlowOrderSpec { side: FlowSide::Buy, lot_qty: 3, limit_tick: 75 }];
        let out_buy_alt = policy
            .clear_and_settle_batch(venue, 2, &reserve, &lone_buy_alt, Some(&[0xAA; 32]))
            .unwrap();
        assert!(out_buy_alt.filled_immediately);
        assert_eq!(out_buy_alt.clear.tick, out_buy.clear.tick);
        assert_eq!(out_buy_alt.human_bought_grains, 3 * GRAINS);

        // 4. Lone human seller (limit 50 <= bid 58) also fills 100% immediately in 1 batch!
        let lone_sell = [FlowOrderSpec { side: FlowSide::Sell, lot_qty: 4, limit_tick: 50 }];
        let out_sell = policy
            .clear_and_settle_batch(venue, 3, &reserve, &lone_sell, Some(&[0xBB; 32]))
            .unwrap();
        assert!(out_sell.filled_immediately);
        assert_eq!(out_sell.clear.tick, 58, "clears at passive bid tick 58, hiding limit 50");
        assert_eq!(out_sell.human_sold_grains, 4 * GRAINS);
        assert_eq!(out_sell.human_bought_grains, 0);
        assert_eq!(out_sell.reserve_net_sold_grains, -i128::from(4 * GRAINS));
        assert!(out_sell.reserve_after.invariant_xy() >= out_sell.reserve_before.invariant_xy());
    }

    #[test]
    fn passive_reserve_conservation_and_xy_law_across_adversarial_sequence() {
        let policy = test_policy();
        let initial = test_reserve();
        let mut cur = initial;
        let venue = [0x22; 32];

        // Adversarial sequence: lone buy, lone sell, off-market buy (below ask -> 0 fill),
        // off-market sell (above bid -> 0 fill), large partial-fill buy, mixed batch, repeated buys.
        let batches: Vec<Vec<FlowOrderSpec>> = vec![
            vec![FlowOrderSpec { side: FlowSide::Buy, lot_qty: 6, limit_tick: 60 }],
            vec![FlowOrderSpec { side: FlowSide::Sell, lot_qty: 5, limit_tick: 58 }],
            // Off-market buy below ask tick 60 (limit 55): must NOT reduce passive reserve!
            vec![FlowOrderSpec { side: FlowSide::Buy, lot_qty: 10, limit_tick: 55 }],
            // Off-market sell above bid tick 58 (limit 70): must NOT drain passive reserve!
            vec![FlowOrderSpec { side: FlowSide::Sell, lot_qty: 10, limit_tick: 70 }],
            // Large buy spanning multiple ticks & partial ration:
            vec![FlowOrderSpec { side: FlowSide::Buy, lot_qty: 80, limit_tick: 66 }],
            // Mixed human crossing + residual absorbed by reserve:
            vec![
                FlowOrderSpec { side: FlowSide::Buy, lot_qty: 12, limit_tick: 68 },
                FlowOrderSpec { side: FlowSide::Sell, lot_qty: 7, limit_tick: 52 },
            ],
            // Round-trip sell back to the reserve:
            vec![FlowOrderSpec { side: FlowSide::Sell, lot_qty: 6, limit_tick: 50 }],
        ];

        let mut cumulative_human_net_base: i128 = 0;
        let mut cumulative_human_net_quote: i128 = 0;

        for (seq, orders) in batches.iter().enumerate() {
            let seed = [seq as u8; 32];
            let out = policy
                .clear_and_settle_batch(venue, seq as u64, &cur, orders, Some(&seed))
                .unwrap();

            let hb_base = i128::from(out.human_bought_grains) * i128::from(out.clear.size);
            let hs_base = i128::from(out.human_sold_grains) * i128::from(out.clear.size);
            let hb_quote = i128::from(out.human_bought_grains) * i128::from(out.clear.price);
            let hs_quote = i128::from(out.human_sold_grains) * i128::from(out.clear.price);

            // Exact per-batch balance conservation.
            assert_eq!(
                i128::from(cur.base_units) + hs_base,
                i128::from(out.reserve_after.base_units) + hb_base
            );
            assert_eq!(
                i128::from(cur.quote_units) + hb_quote,
                i128::from(out.reserve_after.quote_units) + hs_quote
            );
            // Constant-product pricing law across every single step!
            assert!(
                out.reserve_after.invariant_xy() >= cur.invariant_xy(),
                "batch {seq} violated x*y monotonicity"
            );

            // Off-market orders at seq 2 and 3 must not touch reserves.
            if seq == 2 || seq == 3 {
                assert_eq!(out.reserve_after, cur, "off-market order mutated reserve");
                assert!(!out.filled_immediately);
            }

            cumulative_human_net_base += hb_base - hs_base;
            cumulative_human_net_quote += hs_quote - hb_quote;
            cur = out.reserve_after;
        }

        // Global telescopic conservation across the entire multi-batch sequence.
        assert_eq!(
            i128::from(initial.base_units) - i128::from(cur.base_units),
            cumulative_human_net_base
        );
        assert_eq!(
            i128::from(cur.quote_units) - i128::from(initial.quote_units),
            -cumulative_human_net_quote
        );
        assert!(cur.invariant_xy() >= initial.invariant_xy());
    }

    #[test]
    fn hostile_off_market_and_zero_price_and_overflow_refused() {
        let reserve = test_reserve();
        let ladder = FlowLadder { base: 100, step: 2, size: 1 };

        // Negative control 1: hostile below-spot sale at tick 50 (price 200 < spot 218) MUST be refused!
        // Mirrors Lean `tooth_silent_assumption_creep_and_hostile_tick_drain`.
        let hostile_sell = FlowClear::new(&ladder, 50, GRAINS, GRAINS).unwrap();
        assert_eq!(
            reserve.apply_authorized_crossing(&hostile_sell, true, 10 * GRAINS),
            Err(AutopoieticCoverError::OffMarketTick)
        );

        // Negative control 2: hostile above-spot purchase at tick 70 (price 240 > spot 218) MUST be refused!
        let hostile_buy = FlowClear::new(&ladder, 70, GRAINS, GRAINS).unwrap();
        assert_eq!(
            reserve.apply_authorized_crossing(&hostile_buy, false, 10 * GRAINS),
            Err(AutopoieticCoverError::OffMarketTick)
        );

        // Negative control 3: zero-price / zero-size clearings MUST be refused!
        let zero_price = FlowClear { tick: 0, price: 0, size: 1, k_buy: GRAINS, k_sell: GRAINS };
        assert_eq!(
            reserve.apply_authorized_crossing(&zero_price, true, 1),
            Err(AutopoieticCoverError::InvalidLadder)
        );

        // Negative control 4: overflow-sized and zero-lot orders MUST be refused!
        let policy = test_policy();
        assert_eq!(
            policy.clear_and_settle_batch(
                [0; 32],
                0,
                &reserve,
                &[FlowOrderSpec { side: FlowSide::Buy, lot_qty: u64::MAX, limit_tick: 65 }],
                None
            ),
            Err(AutopoieticCoverError::InvalidOrder)
        );
        assert_eq!(
            policy.clear_and_settle_batch(
                [0; 32],
                0,
                &reserve,
                &[FlowOrderSpec { side: FlowSide::Buy, lot_qty: 0, limit_tick: 65 }],
                None
            ),
            Err(AutopoieticCoverError::InvalidOrder)
        );

        // Negative control 5: depletion beyond inventory MUST be refused!
        let at_top = FlowClear::new(&ladder, 127, GRAINS, GRAINS).unwrap();
        assert_eq!(
            reserve.apply_authorized_crossing(&at_top, true, reserve.base_units + 1),
            Err(AutopoieticCoverError::UnauthorizedOrInsufficientReserve)
        );
    }

    #[test]
    fn autopoietic_venue_derivation_and_cover_noise_backing() {
        let (slbc, slrn) = demo_kernel();
        let key = VenueKey {
            base: 7,
            lot_size: 1_000_000,
            quote: NATIVE,
            reward: 7,
            prices: (0..20).map(|i| 100_000_000 + 5_000_000 * i).collect(),
            kappa_bps: 12,
            kappa_prime_bps: 18,
            dealer: None,
            compile_bps: 1_500,
            keeper_bps: 500,
            reserve_floor: 100_000,
            epoch_cap: 50_000,
            epoch_slots: 1_000,
            liquidity: DepthCurve { target: 5_000, per_slot: 10_000 },
            feeds: vec![],
            keeper: Curve { grace: 10, per_slot: 1_000, cap: 5_000_000 },
            kernel: KernelTerms {
                owner: [0; 32],
                sponsor: [0; 32],
                reward: 50_000,
                given: 2,
                weights: Weights::default(),
                max_steps: 8,
                max_nodes: 64,
                number: 0,
            },
            first_kernel: kernel_digest(&slbc, &slrn),
            min_shares: 10,
            start_slot: 100,
            number: 0,
        };
        let v0 = key.genesis(slbc, slrn).unwrap();
        let stepped = v0
            .step(
                &key,
                100,
                &AutopoieticMove::LockShieldedLp { shares: 500, open_at: Some(10) },
                &[0; 4],
                &Seen::default(),
            )
            .unwrap();
        let reserve = PassiveReserveState::from_autopoietic_venue(&stepped.after, &key).unwrap();
        assert!(reserve.base_units > 0 && reserve.quote_units > 0);

        let ladder = FlowLadder::around(reserve.quote_units, reserve.base_units);
        let policy = AutopoieticDarkCoverPolicy {
            ladder,
            half_spread_ticks: 2,
            band_width_ticks: 12,
            max_reserve_fraction_bps: 2_000,
            max_cover_noise_lots: 3,
            anchor_policy: DyadicAnchorPolicy::new(8, 4),
        };
        let curve = policy.derive_passive_curve(&reserve).unwrap();
        assert!(curve.bid_tick < curve.ask_tick);
        assert!(curve.reserved_buy_noise_lots > 0);
        assert!(curve.reserved_sell_noise_lots > 0);
        assert!(curve.max_base_backing_units <= u128::from(reserve.base_units));
        assert!(curve.max_quote_backing_units <= u128::from(reserve.quote_units));

        // Verify independent non-mirrored cover noise stays backed across distinct seeds.
        let mut saw_asymmetric = false;
        for s in 0u8..32 {
            let noise = policy
                .sample_bounded_cover_noise(&curve, &reserve, &[s; 32])
                .unwrap();
            let b_noise = noise.buy_steps[usize::from(curve.bid_tick)];
            let s_noise = noise.sell_steps[usize::from(curve.ask_tick)];
            if b_noise != s_noise {
                saw_asymmetric = true;
            }
            assert!(b_noise <= policy.max_cover_noise_lots);
            assert!(s_noise <= policy.max_cover_noise_lots);
        }
        assert!(saw_asymmetric, "buy/sell cover noise must be independent, never mirrored");
    }

    #[test]
    fn uniform_dyadic_anchor_bucket_selection_and_ring_indexing() {
        // Full 256-anchor ring (newest at index 255, oldest at index 0).
        let ring: Vec<[u8; 32]> = (0..ANCHOR_RING_SIZE)
            .map(|i| {
                let mut h = [0u8; 32];
                h[0..8].copy_from_slice(&(i as u64).to_le_bytes());
                h
            })
            .collect();

        let pol = DyadicAnchorPolicy::new(8, 4); // ages [8, 24), width = 16
        assert_eq!(pol.width(), 16);
        assert_eq!(pol.max_age(), Some(23));

        // Note too young (< max_age = 23) MUST be refused.
        assert_eq!(
            pol.select_anchor(&ring, 22, &[1; 32]),
            Err(AutopoieticCoverError::NoteTooYoungForBucket)
        );
        // Bucket exceeding ring_len MUST be refused.
        assert_eq!(
            DyadicAnchorPolicy::new(250, 4).validate(ANCHOR_RING_SIZE),
            Err(AutopoieticCoverError::InvalidAnchorBucket)
        );
        // Timing independence: two notes of distinct eligible ages (30 vs 200) produce the EXACT
        // same anchor for identical entropy.
        let (a_young, sel_young) = pol.select_anchor(&ring, 30, &[0x5A; 32]).unwrap();
        let (a_old, sel_old) = pol.select_anchor(&ring, 200, &[0x5A; 32]).unwrap();
        assert_eq!(a_young, a_old);
        assert_eq!(sel_young, sel_old);
        assert_eq!(sel_young.ring_index, ANCHOR_RING_SIZE - 1 - sel_young.age);
        assert_eq!(a_young, ring[sel_young.ring_index]);

        // Empirical uniformity over 16,384 independent samples across all 16 slots of [8, 24).
        let mut counts = [0u64; 16];
        let samples: u64 = 16_384;
        for i in 0..samples {
            let mut ent = [0u8; 32];
            ent[0..8].copy_from_slice(&i.to_le_bytes());
            let sel = pol.select_anchor_index(ANCHOR_RING_SIZE, 100, &ent).unwrap();
            assert!((8..24).contains(&sel.age));
            assert_eq!(sel.ring_index, ANCHOR_RING_SIZE - 1 - sel.age);
            counts[sel.age - 8] += 1;
        }
        // Expected mean = 1024 per bucket (std dev ≈ 31); require every slot within [850, 1200].
        for (slot, &c) in counts.iter().enumerate() {
            assert!(
                (850..=1200).contains(&c),
                "dyadic bucket slot {slot} count {c} out of uniform tolerance"
            );
        }

        // Largest-fitting helper returns exact dyadic bucket [8, 24) for note_age = 30.
        let auto = DyadicAnchorPolicy::largest_fitting(ANCHOR_RING_SIZE, 8, 30).unwrap();
        assert_eq!(auto, DyadicAnchorPolicy::new(8, 4));
    }

    #[test]
    fn compact_dark_order_integration_with_autopoietic_cover_and_malformed_refund() {
        let policy = test_policy();
        let reserve = test_reserve();
        let venue = [0x33; 32];

        let col_buy = policy.ladder.collateral(FlowSide::Buy, 64).unwrap();
        let active_buy = OrderTerms {
            witness: OrderWitness { side: FlowSide::Buy, limit_tick: 64, flags: 0, lots: 3, blinding: [1; 32] },
            cap: KeeperMintCap {
                collateral_per_lot: col_buy,
                escrow_amount: 3 * col_buy,
                fee_cm: [2; 32],
                money_owner: [3; 32],
                goods_owner: [4; 32],
                salt_out: [5; 24],
                escrow_owner: [6; 32],
                salt_in: [7; 24],
            },
        };
        let malformed_sell = OrderTerms {
            witness: OrderWitness { side: FlowSide::Sell, limit_tick: 50, flags: 0, lots: 10, blinding: [8; 32] },
            cap: KeeperMintCap {
                collateral_per_lot: 1, // intentionally underfunded malformed order
                escrow_amount: 9_999,
                fee_cm: [9; 32],
                money_owner: [10; 32],
                goods_owner: [11; 32],
                salt_out: [12; 24],
                escrow_owner: [13; 32],
                salt_in: [14; 24],
            },
        };

        let (outcome, settlements) = policy
            .clear_compact_orders_with_cover(
                venue,
                7,
                &reserve,
                &[(active_buy, OrderStatus::Active), (malformed_sell, OrderStatus::Malformed)],
                Some(&[0xCC; 32]),
            )
            .unwrap();
        assert!(outcome.filled_immediately);
        assert_eq!(outcome.clear.tick, 60);
        // Active lone buyer fills 3 lots at price 220 (better than limit 64 -> 228!).
        assert_eq!(settlements[0].0, 3 * GRAINS);
        assert_eq!(settlements[0].2, 3 * GRAINS * policy.ladder.size);
        // Malformed sell receives 0 fill and 100% principal refund (9,999 goods).
        assert_eq!(settlements[1], (0, 0, 9_999));
        assert!(outcome.reserve_after.invariant_xy() >= reserve.invariant_xy());
    }

    use dreggference_wire::pool5::{DrgPool5Note, Pool5InputWitness, SparsePool5Tree};
    use crate::solana_squared::shielded_note::owner_of;

    fn agile_pool() -> (UnifiedPool5AgilityState, AgilePoolVk, AgilePoolVk, SparsePool5Tree) {
        let floor = [0x42; 32];
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        tree.insert(test_note(0).commitment()).unwrap();
        let (_, anchor_a) = tree.insert(test_note(1).commitment()).unwrap();
        let (_, anchor_b) = tree.insert(test_note(2).commitment()).unwrap();
        let vk_old = AgilePoolVk {
            vk_id: 1,
            epoch: 10,
            pool5_desc: [0x01; 32],
            asset_scope: 42,
            floor_digest: floor,
            cone: vec![CryptoPrimitiveTag::Sha3Qrom, CryptoPrimitiveTag::Rank1SmoothRingSis],
        };
        let vk_new = AgilePoolVk {
            vk_id: 2,
            epoch: 11,
            pool5_desc: [0x02; 32],
            asset_scope: 42,
            floor_digest: floor,
            cone: vec![
                CryptoPrimitiveTag::Sha3Qrom,
                CryptoPrimitiveTag::ModuleSisKappaGe2,
                CryptoPrimitiveTag::VolePrg,
            ],
        };
        let vk_orth = AgilePoolVk {
            vk_id: 3,
            epoch: 10,
            pool5_desc: [0x03; 32],
            asset_scope: 42,
            floor_digest: floor,
            cone: vec![CryptoPrimitiveTag::Sha3Qrom, CryptoPrimitiveTag::ModuleSisKappaGe2],
        };

        let mut st = UnifiedPool5AgilityState {
            pool_scope: [0x30; 32],
            asset_scope: 42,
            floor_digest: floor,
            active_vks: vec![vk_old.clone(), vk_orth.clone()],
            policies: vec![],
            anchors: vec![anchor_a, anchor_b],
            spent_nullifiers: BTreeSet::new(),
            cur_epoch: 10,
            public_exits: 0,
        };

        // Migrate with 5-epoch grace window retiring Rank1SmoothRingSis at epoch 15.
        st.migrate_vk(1, vk_new.clone(), CryptoPrimitiveTag::Rank1SmoothRingSis, 5)
            .unwrap();
        assert_eq!(st.public_exits, 0, "migration must not force public unshield-reshield");
        assert!(vk_old.valid_at(&st.policies, 14), "vkOld stays valid inside grace window");
        assert!(!vk_old.valid_at(&st.policies, 15), "vkOld retires at grace expiry");
        assert!(vk_new.valid_at(&st.policies, 15), "vkNew remains valid after expiry");
        assert!(vk_orth.valid_at(&st.policies, 15), "zero collateral invalidation of orthogonal VK");

        st.cur_epoch = 12;
        (st, vk_old, vk_new, tree)
    }

    fn test_note(i: u8) -> DrgPool5Note {
        DrgPool5Note::standard(note_asset(42), 5, owner_of(&[0x10; 32], &[7; 32]), [i; 24])
    }

    fn opening(tree: &SparsePool5Tree, i: u8, prefix: u32) -> Pool5SpendWitness {
        let (path, pool_root) = tree.opening_at(u32::from(i), prefix).unwrap();
        let real = Pool5InputWitness {
            note: test_note(i),
            is_dummy: false,
            leaf_idx: u64::from(i),
            sk_spend: [0x10; 32],
            guardian_policy_root: [7; 32],
            path,
        };
        let dummy = Pool5InputWitness {
            is_dummy: true,
            note: DrgPool5Note { amount: 0, salt: [i + 10; 24], ..real.note },
            ..real.clone()
        };
        Pool5SpendWitness {
            depth: POOL5_QUAD_DEPTH,
            pool_root,
            pool_scope: [0x30; 32],
            tx_asset_id: real.note.asset_id,
            out_notes: [DrgPool5Note { amount: 0, ..real.note }; 3],
            pub_out: real.note.amount,
            binding: [0x14; 32],
            in_notes: [real, dummy],
        }
    }

    fn statement(w: &Pool5SpendWitness) -> Pool5SpendPublic {
        w.build_statement_and_trace().unwrap().0
    }

    #[test]
    fn agile_pool5_vk_grace_window_and_cross_vk_double_spend_rejection() {
        let (mut st, old, new, tree) = agile_pool();
        let a = opening(&tree, 0, 2);
        let b = opening(&tree, 1, 3);
        let replay = Err(AutopoieticCoverError::DuplicateNullifier);
        st.spend_under_vk(&old, 12, &statement(&a), &a).unwrap();
        assert_eq!(st.spend_under_vk(&new, 12, &statement(&a), &a), replay);
        st.spend_under_vk(&new, 12, &statement(&b), &b).unwrap();
        assert_eq!(st.spend_under_vk(&old, 12, &statement(&b), &b), replay);

        // A later anchor and a fresh dummy must not mask reuse of the real note.
        st.cur_epoch = 13;
        let mut later = opening(&tree, 0, 3);
        later.in_notes[1].note.salt = [0x74; 24];
        assert_ne!(later.pool_root, a.pool_root);
        assert_eq!(statement(&later).nf0, statement(&a).nf0);
        assert_ne!(statement(&later).nf1, statement(&a).nf1);
        assert_eq!(st.spend_under_vk(&new, 13, &statement(&later), &later), replay);
    }

    #[test]
    fn two_caller_tags_for_one_pool5_witness_are_both_refused() {
        let (mut st, old, new, tree) = agile_pool();
        let w = opening(&tree, 0, 2);
        let valid = statement(&w);
        for (vk, tag) in [(&old, [0xAA; 32]), (&new, [0xBB; 32])] {
            assert_ne!(valid.nf0, tag);
            let forged = Pool5SpendPublic { nf0: tag, ..valid };
            assert_eq!(st.spend_under_vk(vk, 12, &forged, &w), Err(AutopoieticCoverError::InvalidSpendWitness));
        }
        assert!(st.spent_nullifiers.is_empty());
        st.spend_under_vk(&old, 12, &valid, &w).unwrap();
        assert_eq!(st.spent_nullifiers, BTreeSet::from([valid.nf0, valid.nf1]));
    }

    #[test]
    fn retired_vk_cannot_claim_an_in_grace_epoch() {
        let (mut st, old, new, tree) = agile_pool();
        let w = opening(&tree, 2, 3);
        let valid = statement(&w);
        st.cur_epoch = 15;
        let refused = Err(AutopoieticCoverError::InvalidVerificationKey);
        assert!(old.valid_at(&st.policies, 12));
        assert_eq!(st.spend_under_vk(&old, 12, &valid, &w), refused);
        assert_eq!(st.spend_under_vk(&old, 15, &valid, &w), refused);
        assert_eq!(st.spend_under_vk(&new, 12, &valid, &w), refused);
        let alias = AgilePoolVk { epoch: 99, ..new.clone() };
        assert_eq!(st.spend_under_vk(&alias, 15, &valid, &w), refused);
        assert!(st.spent_nullifiers.is_empty());
        st.spend_under_vk(&new, 15, &valid, &w).unwrap();
    }

    #[test]
    fn invalid_openings_and_spent_second_input_leave_no_partial_spend() {
        let (mut st, old, new, tree) = agile_pool();
        let a = opening(&tree, 0, 3);
        let valid = statement(&a);
        let invalid = Err(AutopoieticCoverError::InvalidSpendWitness);
        let mut wrong = a.clone();
        wrong.in_notes[0].sk_spend[0] ^= 1;
        assert_eq!(st.spend_under_vk(&old, 12, &valid, &wrong), invalid);
        let mut wrong = a.clone();
        wrong.in_notes[0].leaf_idx = 1;
        assert_eq!(st.spend_under_vk(&old, 12, &valid, &wrong), invalid);
        let mut wrong = a.clone();
        wrong.pool_scope[0] ^= 1;
        assert_eq!(st.spend_under_vk(&old, 12, &statement(&wrong), &wrong), invalid);
        assert!(st.spent_nullifiers.is_empty());

        st.spend_under_vk(&old, 12, &valid, &a).unwrap();
        let mut pair = opening(&tree, 1, 3);
        pair.in_notes[1] = a.in_notes[0].clone();
        pair.pub_out += a.in_notes[0].note.amount;
        let before = st.spent_nullifiers.clone();
        assert_eq!(st.spend_under_vk(&new, 12, &statement(&pair), &pair), Err(AutopoieticCoverError::DuplicateNullifier));
        assert_eq!(st.spent_nullifiers, before);
    }

    #[test]
    fn lean_rust_vector_parity_sample_cover_band_and_hostile_tick() {
        // Exact Lean `Examples.sampleCoverBand` vector:
        // baseReserve = 2000 lots (= 2000 * 256 units at size=1), quoteReserve = 436000 * 256,
        // priceAt t = 100 + 2 * t, bidTick = 58 (216), askTick = 60 (220).
        let ladder = FlowLadder { base: 100, step: 2, size: 1 };
        let reserve = PassiveReserveState::new(2_000 * GRAINS, 436_000 * GRAINS);
        assert_eq!(reserve.spot_tick(&ladder).unwrap(), 59);
        assert_eq!(ladder.price(58).unwrap(), 216);
        assert_eq!(ladder.price(60).unwrap(), 220);

        let policy = AutopoieticDarkCoverPolicy {
            ladder,
            half_spread_ticks: 1,
            band_width_ticks: 1,
            max_reserve_fraction_bps: 10_000,
            max_cover_noise_lots: 3,
            anchor_policy: DyadicAnchorPolicy::new(8, 4),
        };
        let curve = policy.derive_passive_curve(&reserve).unwrap();
        assert_eq!((curve.bid_tick, curve.ask_tick), (58, 60));
        // Authorized lone buyer at ask_tick = 60 for 12 lots (<= 15) crosses and preserves x*y.
        let out = policy
            .clear_and_settle_batch(
                [0x44; 32],
                1,
                &reserve,
                &[FlowOrderSpec { side: FlowSide::Buy, lot_qty: 12, limit_tick: 65 }],
                Some(&[0x55; 32]),
            )
            .unwrap();
        assert_eq!(out.clear.tick, 60);
        assert_eq!(out.human_bought_grains, 12 * GRAINS);
        assert_eq!(out.reserve_after.base_units, (2_000 - 12) * GRAINS);
        assert_eq!(out.reserve_after.quote_units, (436_000 + 12 * 220) * GRAINS);
        assert!(out.reserve_after.invariant_xy() >= reserve.invariant_xy());

        // Hostile below-spot sale at tick 50 (price 200) for 10 lots is rejected, matching Lean
        // `tooth_silent_assumption_creep_and_hostile_tick_drain`.
        let hostile = FlowClear::new(&ladder, 50, GRAINS, GRAINS).unwrap();
        assert_eq!(
            reserve.apply_authorized_crossing(&hostile, true, 10 * GRAINS),
            Err(AutopoieticCoverError::OffMarketTick)
        );
    }
}
