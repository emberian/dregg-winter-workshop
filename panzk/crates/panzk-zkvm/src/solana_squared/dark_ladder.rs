// SPDX-License-Identifier: AGPL-3.0-or-later
//! SolanaSquared `DarkLadder` venue & multi-tier directed network-incidence clearing integration:
//! - Re-exports the single-source zero-float reversible min-plus tap-out LP bins (`dark_ladder`)
//!   and directed network-incidence root-system + rational `RatPrice` clearing (`incidence`) from
//!   `panzk_unimodular_clearing` (matching Lean `PanZk.Zkvm.DarkLadderVenue`).
//! - Decodes cumulative Hint-MLWE [`AggregateExcessDemand`] curves directly into exact per-tick
//!   step schedules and clears them through `DarkLadderVault`, `solve_excess_demand_ticks`, and
//!   `solve_incidence_clearing`.
//! - Computes canonical `"SSQMOSVK1"` Mosaic VK digests and public-I/O witnesses matching Lean
//!   `PanZk.Zkvm.DarkLadderVenue.darkLadderCircuit` / `darkLadderMosaicVk`.

use super::flow_curve::{AggregateExcessDemand, FLOW_TICKS};
use super::operator::signed_by;
use super::scoring_dealer::gbf_structure_root;
use super::{Digest, LegStatement, NATIVE};
use crate::bushel_host::digest50;
use panzk_unimodular_clearing::ClearingError;
use panzk_unimodular_clearing::scoring_dealer::mosaic_vk_digest;
use panzk_unimodular_clearing::solver::{SolvedEquilibrium, solve_excess_demand_ticks};
use panzk_unimodular_clearing::unimodular::{
    BasketShape, OrderSide, ValuationTier, VenueSetFacility,
};

pub use panzk_unimodular_clearing::dark_ladder::*;
pub use panzk_unimodular_clearing::incidence::*;

/// Decode a cumulative Hint-MLWE [`AggregateExcessDemand`] (`D(t)` monotonically non-increasing,
/// `S(t)` monotonically non-decreasing) into exact per-tick step quantities
/// `(buy_step_by_tick, sell_step_by_tick)`.
pub fn decode_flow_curve_steps(
    curve: &AggregateExcessDemand,
) -> Result<([u64; FLOW_TICKS], [u64; FLOW_TICKS]), DarkLadderError> {
    let mut buy_steps = [0u64; FLOW_TICKS];
    let mut sell_steps = [0u64; FLOW_TICKS];

    for t in 0..(FLOW_TICKS - 1) {
        buy_steps[t] = curve.buy_demand_by_tick[t]
            .checked_sub(curve.buy_demand_by_tick[t + 1])
            .ok_or(DarkLadderError::InvalidTickCurve)?;
    }
    buy_steps[FLOW_TICKS - 1] = curve.buy_demand_by_tick[FLOW_TICKS - 1];

    sell_steps[0] = curve.sell_supply_by_tick[0];
    for t in 1..FLOW_TICKS {
        sell_steps[t] = curve.sell_supply_by_tick[t]
            .checked_sub(curve.sell_supply_by_tick[t - 1])
            .ok_or(DarkLadderError::InvalidTickCurve)?;
    }

    Ok((buy_steps, sell_steps))
}

/// Clear a [`DarkLadderVault`] directly against a decrypted Hint-MLWE [`AggregateExcessDemand`]
/// batch over `tick_prices`, preserving vault backing and emitting a verified [`PrefixOptimalCert`].
pub fn clear_ladder_against_flow_curve(
    vault: &mut DarkLadderVault,
    curve: &AggregateExcessDemand,
    tick_prices: &[u64; FLOW_TICKS],
) -> Result<LadderFlowClearResult, DarkLadderError> {
    let (buy_steps, sell_steps) = decode_flow_curve_steps(curve)?;
    vault.clear_against_excess_demand_ticks(&buy_steps, &sell_steps, tick_prices)
}

/// Lift a decrypted Hint-MLWE [`AggregateExcessDemand`] batch into exact multi-tier
/// piecewise-concave `ValuationTier` orders and clear it through `panzk-unimodular-clearing`'s
/// exact prefix-network Walrasian solver (`solve_excess_demand_ticks`).
pub fn clear_flow_curve_via_unimodular(
    k_goods: usize,
    basket: BasketShape,
    curve: &AggregateExcessDemand,
    tick_prices: &[i64; FLOW_TICKS],
    external_supply: &[i64],
    facility: Option<VenueSetFacility>,
) -> Result<SolvedEquilibrium, ClearingError> {
    let (buy_steps, sell_steps) =
        decode_flow_curve_steps(curve).map_err(|_| ClearingError::NonConcaveValuation)?;
    solve_excess_demand_ticks(
        k_goods,
        basket,
        &buy_steps,
        &sell_steps,
        tick_prices,
        external_supply,
        facility,
    )
}

/// Lift a decrypted Hint-MLWE [`AggregateExcessDemand`] batch on `leg` into multi-tier concave
/// [`IncidenceOrder`]s, merge `extra_orders` (such as directed `e_i - e_j` [`RootIncidenceLeg::Spread`]
/// arbitrage orders), and compute a self-verified rational [`IncidenceRatCertificate`] at price
/// denominator `denom`.
pub fn clear_flow_curve_via_incidence(
    k_goods: usize,
    price_scale: u64,
    leg: RootIncidenceLeg,
    curve: &AggregateExcessDemand,
    tick_prices: &[i64; FLOW_TICKS],
    extra_orders: &[IncidenceOrder],
    denom: u64,
) -> Result<IncidenceRatCertificate, ClearingError> {
    if tick_prices.windows(2).any(|w| w[0] > w[1]) {
        return Err(ClearingError::NonConcaveValuation);
    }
    let (buy_steps, sell_steps) =
        decode_flow_curve_steps(curve).map_err(|_| ClearingError::NonConcaveValuation)?;

    let mut buy_tiers = Vec::new();
    let mut sell_tiers = Vec::new();
    for idx in (0..FLOW_TICKS).rev() {
        let p = tick_prices[idx];
        if buy_steps[idx] > 0 {
            buy_tiers.push(ValuationTier {
                limit_price: p,
                lots: buy_steps[idx],
            });
        }
        if sell_steps[idx] > 0 {
            sell_tiers.push(ValuationTier {
                limit_price: p,
                lots: sell_steps[idx],
            });
        }
    }

    let mut orders = Vec::with_capacity(extra_orders.len() + 2);
    if !buy_tiers.is_empty() {
        orders.push(IncidenceOrder::concave(leg, OrderSide::Buy, buy_tiers)?);
    }
    if !sell_tiers.is_empty() {
        orders.push(IncidenceOrder::concave(leg, OrderSide::Sell, sell_tiers)?);
    }
    orders.extend_from_slice(extra_orders);

    solve_incidence_clearing(k_goods, price_scale, &orders, denom)
}

/// Domain-separation tag (`10` bytes) matching Lean `PanZk.Zkvm.DarkLadderVenue.darkLadderCommitTag`.
pub const DARK_LADDER_COMMIT_TAG: &[u8] = b"DRGLADDER1";

/// Canonical 32-byte `TurboSHAKE256("DRGLADDER1" || LE(prices), 0x1F, 32)` book commitment
/// as 4 little-endian `u64` words (matching Lean `turboShake1Block32 darkLadderCommitTag` bit-for-bit).
pub fn dark_ladder_book_commit(prices: &[u64]) -> [u64; 4] {
    let mut ts = dsig_field::keccak::TurboShake256::new(0x1F);
    ts.absorb(DARK_LADDER_COMMIT_TAG);
    for &p in prices {
        ts.absorb(&p.to_le_bytes());
    }
    let mut out = [0u8; 32];
    ts.squeeze(&mut out);
    std::array::from_fn(|i| u64::from_le_bytes(out[i * 8..(i + 1) * 8].try_into().unwrap()))
}

/// Public I/O word layout (`10` `u64` words) of Lean `PanZk.Zkvm.DarkLadderVenue.darkLadderCircuit`:
/// `[book_commit[0..4], cursor_after, base_after, y_quote_after, boundary_price,
///   clamp_lo, clamp_hi]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DarkLadderClearPublicInputs {
    pub book_commit: [u64; 4],
    pub cursor_after: u64,
    pub base_after: u64,
    pub y_quote_after: u64,
    pub boundary_price: u64,
    pub clamp_lo: u64,
    pub clamp_hi: u64,
}

impl DarkLadderClearPublicInputs {
    /// Construct the exact 10-word committed public I/O witness from a cleared `DarkLadderVault`
    /// and its verified [`LadderFlowClearResult`] over `[clamp_lo, clamp_hi]`.
    pub fn from_clear_result(
        vault: &DarkLadderVault,
        result: &LadderFlowClearResult,
        clamp_lo: u64,
        clamp_hi: u64,
    ) -> Self {
        let prices: Vec<u64> = vault.book.iter().map(|l| l.price).collect();
        Self {
            book_commit: dark_ladder_book_commit(&prices),
            cursor_after: result.cursor_after as u64,
            base_after: vault.base_x,
            y_quote_after: vault.quote_y,
            boundary_price: result.cert.boundary_price,
            clamp_lo,
            clamp_hi,
        }
    }

    /// Serialize to the exact 10-word public I/O vector checked by `darkLadderCircuit`.
    pub fn to_words(&self) -> [u64; 10] {
        [
            self.book_commit[0],
            self.book_commit[1],
            self.book_commit[2],
            self.book_commit[3],
            self.cursor_after,
            self.base_after,
            self.y_quote_after,
            self.boundary_price,
            self.clamp_lo,
            self.clamp_hi,
        ]
    }

    /// Check the full committed soundness invariant proved in Lean
    /// `PanZk.Zkvm.DarkLadderVenue.darkLadderCircuit_sat_sound` against `book`:
    /// 1. `book_commit` matches `TurboSHAKE256("DRGLADDER1" || LE(book.prices))`,
    /// 2. `book` is non-decreasing in price,
    /// 3. `base_after + cursor_after == book.len()`,
    /// 4. `clamp_lo <= cursor_after <= clamp_hi`,
    /// 5. `y_quote_after == cost(book[..cursor_after])`,
    /// 6. `boundary_price * cursor_after == y_quote_after + discount(boundary_price, book)`.
    pub fn verify_committed_sound_relation(&self, book: &[LadderLot]) -> bool {
        let prices: Vec<u64> = book.iter().map(|l| l.price).collect();
        if self.book_commit != dark_ladder_book_commit(&prices) {
            return false;
        }
        if prices.windows(2).any(|w| w[0] > w[1]) {
            return false;
        }
        let Ok(k) = usize::try_from(self.cursor_after) else {
            return false;
        };
        if k > book.len() {
            return false;
        }
        let base_ok = u128::from(self.base_after) + u128::from(self.cursor_after)
            == book.len() as u128;
        let clamp_ok = self.clamp_lo <= self.cursor_after && self.cursor_after <= self.clamp_hi;
        let Some(cost) = prices[..k].iter().try_fold(0u64, |acc, &p| acc.checked_add(p)) else {
            return false;
        };
        let quote_ok = self.y_quote_after == cost;
        let discount: u128 = prices
            .iter()
            .map(|&p| u128::from(self.boundary_price.saturating_sub(p)))
            .sum();
        let dual_ok = u128::from(self.boundary_price) * u128::from(self.cursor_after)
            == u128::from(self.y_quote_after) + discount;
        base_ok && clamp_ok && quote_ok && dual_ok
    }
}

/// Deterministic Mosaic Boolean subcube descriptor matching Lean
/// `PanZk.Zkvm.DarkLadderVenue.darkLadderSubcubeDesc` bit-for-bit:
/// `"dark_ladder_clear_v1" || le64(numWords=373) || le64(pubIo=10) || le64(andRows=382) ||
///  le64(mulRows=0) || le64(shoutReads=0) || le64(defs=359)`.
pub fn dark_ladder_subcube_desc() -> Vec<u8> {
    let mut out = b"dark_ladder_clear_v1".to_vec();
    for &w in &[373u64, 10, 382, 0, 0, 359] {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out
}

/// Canonical `"SSQMOSVK1"` Mosaic VK digest for `darkLadderCircuit` (`50` bytes):
/// `TurboSHAKE256("SSQMOSVK1" || dark_ladder_subcube_desc || gbf_structure_root(slbc, slrn))`.
pub fn dark_ladder_mosaic_vk(slbc: &[u8], slrn: &[u8]) -> [u8; 50] {
    let desc = dark_ladder_subcube_desc();
    let root = gbf_structure_root(slbc, slrn);
    mosaic_vk_digest(&desc, &root)
}

// ============================================================================
// Keyless On-Ledger `DarkLadder` Account Transition, Tap-In/Out & Wire Encoding
// ============================================================================

/// Maximum resting unit lots permitted in one serialized `DarkLadder` vault.
pub const MAX_LADDER_LOTS: usize = 4_096;

/// Legacy 63-bit bin number for imported positions. Only the full key authorizes tap-out.
pub fn owner_id_of(pubkey: &[u8; 32]) -> u64 {
    let d = digest50(b"solana-squared.dark-ladder.owner/v1", &[pubkey]);
    (u64::from_le_bytes(d[..8].try_into().expect("8 bytes")) & MAX_BIN_ID).max(1)
}

/// Insert `lots` unit [`LadderLot`]s for `owner` in a fresh bin at `price` while preserving non-decreasing
/// price sort order and exact vault backing (`base_x = book.len() - cursor`,
/// `quote_y = sum_{i < cursor} book[i].price`).
///
/// Returns `(quote_lamports_deposited, base_lots_deposited)`:
/// - If `cursor > 0 && price < book[cursor - 1].price`: enters as filled (`EntrySide::Quote`),
///   depositing `price * lots` quote lamports and advancing `cursor += lots`.
/// - Otherwise: enters as open (`EntrySide::Base`), depositing `lots` base lots and leaving `cursor` unchanged.
pub fn post_bin(
    vault: &mut DarkLadderVault,
    owner: [u8; 32],
    price: u64,
    lots: u64,
) -> Result<(u64, u64), DarkLadderError> {
    vault.assert_backed()?;
    let n = usize::try_from(lots).map_err(|_| DarkLadderError::ArithmeticOverflow)?;
    if n == 0 || vault.book.len().saturating_add(n) > MAX_LADDER_LOTS {
        return Err(DarkLadderError::ArithmeticOverflow);
    }
    // One right per post, even when earlier lots of this LP have already left.
    let bin_id = vault.last_bin_id.checked_add(1).filter(|&id| id <= MAX_BIN_ID).ok_or(DarkLadderError::InvalidBin)?;
    let lot = LadderLot { owner, bin_id, price };
    if vault.cursor > 0 && price < vault.book[vault.cursor - 1].price {
        let quote_in = price.checked_mul(lots).ok_or(DarkLadderError::ArithmeticOverflow)?;
        let next_quote = vault.quote_y.checked_add(quote_in).ok_or(DarkLadderError::ArithmeticOverflow)?;
        let pos = vault.book[..vault.cursor].partition_point(|l| l.price <= price);
        vault.book.splice(pos..pos, std::iter::repeat_n(lot, n));
        vault.cursor += n;
        vault.quote_y = next_quote;
        vault.last_bin_id = bin_id;
        vault.assert_backed()?;
        Ok((quote_in, 0))
    } else {
        let next_base = vault.base_x.checked_add(lots).ok_or(DarkLadderError::ArithmeticOverflow)?;
        let offset = vault.book[vault.cursor..].partition_point(|l| l.price <= price);
        let pos = vault.cursor + offset;
        vault.book.splice(pos..pos, std::iter::repeat_n(lot, n));
        vault.base_x = next_base;
        vault.last_bin_id = bin_id;
        vault.assert_backed()?;
        Ok((0, lots))
    }
}

/// Immutable parameters identifying an on-ledger `DarkLadder` vault (`VkDesc::DarkLadder`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DarkLadderKey {
    /// Base token asset traded against `NATIVE` quote lamports.
    pub asset: u64,
    /// Base token atoms represented by one unit lot in `DarkLadderVault`.
    pub lot_size: u64,
    /// Distinguishes multiple ladders on the same asset.
    pub number: u64,
}

impl DarkLadderKey {
    pub fn digest(&self) -> Digest {
        let mut buf = Vec::with_capacity(24);
        for w in [self.asset, self.lot_size, self.number] {
            buf.extend_from_slice(&w.to_le_bytes());
        }
        digest50(b"solana-squared.vk.dark-ladder/v1", &[&buf])
    }

    pub fn to_bytes(&self) -> [u8; 24] {
        let mut out = [0u8; 24];
        out[0..8].copy_from_slice(&self.asset.to_le_bytes());
        out[8..16].copy_from_slice(&self.lot_size.to_le_bytes());
        out[16..24].copy_from_slice(&self.number.to_le_bytes());
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != 24 {
            return None;
        }
        Some(Self {
            asset: u64::from_le_bytes(b[0..8].try_into().ok()?),
            lot_size: u64::from_le_bytes(b[8..16].try_into().ok()?),
            number: u64::from_le_bytes(b[16..24].try_into().ok()?),
        })
    }
}

/// Canonical commitment of a [`DarkLadderVault`] stored in its ledger account.
pub fn vault_commitment(vault: &DarkLadderVault) -> Digest {
    let mut raw = Vec::with_capacity(36 + vault.book.len() * 48);
    write_ladder_vault(&mut raw, vault);
    digest50(b"solana-squared.dark-ladder.state/v2", &[&raw])
}

/// Transition of a `DarkLadder` ledger account.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DarkLadderMove {
    /// LP posts `lots` unit bins at `price` (backed in base or quote depending on cursor).
    PostBin { owner: [u8; 32], price: u64, lots: u64 },
    /// LP taps out one lot at `price` or exits all lots (`price = None`, `cannot_exit_again`).
    TapOut { owner: [u8; 32], price: Option<u64> },
    /// Reversible min-plus cursor sweep by signed `delta_lots` (`> 0` buy base, `< 0` sell base).
    Sweep { delta_lots: i64 },
    /// Clear against a decrypted `FLOW_TICKS` excess-demand schedule with `PrefixOptimalCert`.
    ClearFlow {
        buy_steps: [u64; FLOW_TICKS],
        sell_steps: [u64; FLOW_TICKS],
        tick_prices: [u64; FLOW_TICKS],
    },
}

/// Ledger leg proof for a `DarkLadder` vault (`Proof::DarkLadder`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DarkLadderLeg {
    pub key: DarkLadderKey,
    pub before: DarkLadderVault,
    pub action: DarkLadderMove,
    /// LP Ed25519 signature required for `TapOut` so third parties cannot force-exit another LP's bin.
    pub signature: Option<[u8; 64]>,
}

impl DarkLadderLeg {
    /// Apply `action` to `before` and return `(after, lamports_delta_into_vault, tokens_delta_into_vault, clear_opt)`.
    pub fn step(&self) -> Result<(DarkLadderVault, i128, i128, Option<LadderFlowClearResult>), String> {
        if self.key.lot_size == 0 || self.key.asset == NATIVE {
            return Err("invalid dark ladder key".into());
        }
        let mut after = self.before.clone();
        after.assert_backed().map_err(|e| format!("unbacked dark ladder: {e:?}"))?;
        let lot_size = i128::from(self.key.lot_size);
        match &self.action {
            DarkLadderMove::PostBin { owner, price, lots } => {
                let (quote_in, base_in) = post_bin(&mut after, *owner, *price, *lots)
                    .map_err(|e| format!("dark ladder post_bin failed: {e:?}"))?;
                let tokens_in = i128::from(base_in).checked_mul(lot_size).ok_or("dark ladder token overflow")?;
                Ok((after, i128::from(quote_in), tokens_in, None))
            }
            DarkLadderMove::TapOut { owner, price } => {
                let (base_out, quote_out) = match price {
                    Some(p) => {
                        let s = after.tap_out(*owner, *p).map_err(|e| format!("dark ladder tap_out failed: {e:?}"))?;
                        (s.base_out, s.quote_out)
                    }
                    None => {
                        let s = after.leave_all(*owner).map_err(|e| format!("dark ladder leave_all failed: {e:?}"))?;
                        (s.base_out, s.quote_out)
                    }
                };
                after.assert_backed().map_err(|e| format!("unbacked after tap_out: {e:?}"))?;
                let tokens_out = i128::from(base_out).checked_mul(lot_size).ok_or("dark ladder token overflow")?;
                Ok((after, -i128::from(quote_out), -tokens_out, None))
            }
            DarkLadderMove::Sweep { delta_lots } => {
                let buy = (*delta_lots).max(0) as u64;
                let sell = (*delta_lots).min(0).unsigned_abs();
                let res = after.clear_against_net_demand(buy, sell).map_err(|e| format!("dark ladder sweep failed: {e:?}"))?;
                if !after.is_backed() || !res.cert.verify(&after.book) {
                    return Err("dark ladder sweep failed backing or PrefixOptimalCert".into());
                }
                let pub_in = DarkLadderClearPublicInputs::from_clear_result(&after, &res, 0, after.book.len() as u64);
                super::venue_circuit::ladder(&pub_in, &after.book)?;
                let tokens_delta = -i128::from(res.net_base_out).checked_mul(lot_size).ok_or("dark ladder token overflow")?;
                Ok((after, res.net_quote_into_vault, tokens_delta, Some(res)))
            }
            DarkLadderMove::ClearFlow { buy_steps, sell_steps, tick_prices } => {
                let res = after
                    .clear_against_excess_demand_ticks(buy_steps, sell_steps, tick_prices)
                    .map_err(|e| format!("dark ladder flow clear failed: {e:?}"))?;
                if !after.is_backed() || !res.cert.verify(&after.book) {
                    return Err("dark ladder flow clear failed backing or PrefixOptimalCert".into());
                }
                let pub_in = DarkLadderClearPublicInputs::from_clear_result(&after, &res, 0, after.book.len() as u64);
                super::venue_circuit::ladder(&pub_in, &after.book)?;
                let tokens_delta = -i128::from(res.net_base_out).checked_mul(lot_size).ok_or("dark ladder token overflow")?;
                Ok((after, res.net_quote_into_vault, tokens_delta, Some(res)))
            }
        }
    }

    /// Check that ledger leg `st` matches this `DarkLadder` transition.
    pub fn check(&self, name: &dyn Fn(&Digest) -> Digest, st: &LegStatement, signed: &Digest) -> Result<(), String> {
        self.checked_trade(name, st, signed).map(drop)
    }

    /// Only a clearing can pay a flow residual. Return the vault's signed deltas from
    /// the same step that checks its backing, circuit, commitments and asset.
    pub(super) fn checked_trade(
        &self, name: &dyn Fn(&Digest) -> Digest, st: &LegStatement, signed: &Digest,
    ) -> Result<Option<(u64, i128, i128)>, String> {
        if name(&vault_commitment(&self.before)) != st.before {
            return Err("not the dark ladder as it is now".into());
        }
        let (after, lamports, tokens, clear) = self.step()?;
        if name(&vault_commitment(&after)) != st.after {
            return Err("the dark ladder after it is another".into());
        }
        if let DarkLadderMove::TapOut { owner, .. } = &self.action {
            let sig = self.signature.as_ref().ok_or("the LP's signature for tap-out")?;
            if !signed_by(owner, signed, sig) {
                return Err("the LP's signature for tap-out".into());
            }
        }
        let mut got_native = 0i128;
        let mut got_asset = 0i128;
        for d in &st.deltas {
            if d.asset == NATIVE {
                got_native += i128::from(d.delta);
            } else if d.asset == self.key.asset {
                got_asset += i128::from(d.delta);
            } else if d.delta != 0 {
                return Err("the dark ladder leg moves another asset".into());
            }
        }
        if got_native != lamports || got_asset != tokens {
            return Err("the leg does not move what the dark ladder does".into());
        }
        Ok((clear.is_some() && tokens != 0).then_some((self.key.asset, lamports, tokens)))
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.key.to_bytes());
        write_ladder_vault(&mut out, &self.before);
        match &self.action {
            DarkLadderMove::PostBin { owner, price, lots } => {
                out.push(0);
                out.extend_from_slice(owner);
                out.extend_from_slice(&price.to_le_bytes());
                out.extend_from_slice(&lots.to_le_bytes());
            }
            DarkLadderMove::TapOut { owner, price } => {
                out.push(1);
                out.extend_from_slice(owner);
                match price {
                    Some(p) => {
                        out.push(1);
                        out.extend_from_slice(&p.to_le_bytes());
                    }
                    None => out.push(0),
                }
            }
            DarkLadderMove::Sweep { delta_lots } => {
                out.push(2);
                out.extend_from_slice(&delta_lots.to_le_bytes());
            }
            DarkLadderMove::ClearFlow { buy_steps, sell_steps, tick_prices } => {
                out.push(3);
                for arr in [buy_steps, sell_steps, tick_prices] {
                    for &v in arr {
                        out.extend_from_slice(&v.to_le_bytes());
                    }
                }
            }
        }
        match &self.signature {
            Some(s) => {
                out.push(1);
                out.extend_from_slice(s);
            }
            None => out.push(0),
        }
        out
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        if b.len() < 24 {
            return None;
        }
        let key = DarkLadderKey::from_bytes(&b[..24])?;
        b = &b[24..];
        let before = read_ladder_vault(&mut b)?;
        let tag = dl_u8(&mut b)?;
        let action = match tag {
            0 => DarkLadderMove::PostBin { owner: dl_fixed::<32>(&mut b)?, price: dl_u64(&mut b)?, lots: dl_u64(&mut b)? },
            1 => {
                let owner = dl_fixed::<32>(&mut b)?;
                let price = match dl_u8(&mut b)? {
                    0 => None,
                    1 => Some(dl_u64(&mut b)?),
                    _ => return None,
                };
                DarkLadderMove::TapOut { owner, price }
            }
            2 => DarkLadderMove::Sweep { delta_lots: dl_i64(&mut b)? },
            3 => {
                let mut read_arr = || -> Option<[u64; FLOW_TICKS]> {
                    let mut arr = [0u64; FLOW_TICKS];
                    for cell in &mut arr {
                        *cell = dl_u64(&mut b)?;
                    }
                    Some(arr)
                };
                DarkLadderMove::ClearFlow { buy_steps: read_arr()?, sell_steps: read_arr()?, tick_prices: read_arr()? }
            }
            _ => return None,
        };
        let signature = match dl_u8(&mut b)? {
            0 => None,
            1 => Some(dl_fixed::<64>(&mut b)?),
            _ => return None,
        };
        b.is_empty().then_some(Self { key, before, action, signature })
    }
}

pub fn write_ladder_vault(out: &mut Vec<u8>, v: &DarkLadderVault) {
    // The previous format only recorded a truncated identifier. It cannot establish
    // the signing key, so never decode an old lot as an authenticated position.
    out.extend_from_slice(b"DLV2");
    out.extend_from_slice(&v.last_bin_id.to_le_bytes());
    out.extend_from_slice(&(v.book.len() as u32).to_le_bytes());
    out.extend_from_slice(&(v.cursor as u32).to_le_bytes());
    out.extend_from_slice(&v.base_x.to_le_bytes());
    out.extend_from_slice(&v.quote_y.to_le_bytes());
    for lot in &v.book {
        out.extend_from_slice(&lot.owner);
        out.extend_from_slice(&lot.bin_id.to_le_bytes());
        out.extend_from_slice(&lot.price.to_le_bytes());
    }
}

pub fn read_ladder_vault(b: &mut &[u8]) -> Option<DarkLadderVault> {
    if dl_fixed::<4>(b)? != *b"DLV2" {
        return None;
    }
    let last_bin_id = dl_u64(b)?;
    let n = dl_u32(b)? as usize;
    if n > MAX_LADDER_LOTS {
        return None;
    }
    let cursor = dl_u32(b)? as usize;
    let base_x = dl_u64(b)?;
    let quote_y = dl_u64(b)?;
    let mut book = Vec::with_capacity(n);
    for _ in 0..n {
        book.push(LadderLot { owner: dl_fixed::<32>(b)?, bin_id: dl_u64(b)?, price: dl_u64(b)? });
    }
    let v = DarkLadderVault { book, last_bin_id, cursor, base_x, quote_y };
    v.is_backed().then_some(v)
}

fn dl_u8(b: &mut &[u8]) -> Option<u8> {
    let (&v, rest) = b.split_first()?;
    *b = rest;
    Some(v)
}

fn dl_u32(b: &mut &[u8]) -> Option<u32> {
    let (h, rest) = b.split_first_chunk::<4>()?;
    *b = rest;
    Some(u32::from_le_bytes(*h))
}

fn dl_u64(b: &mut &[u8]) -> Option<u64> {
    let (h, rest) = b.split_first_chunk::<8>()?;
    *b = rest;
    Some(u64::from_le_bytes(*h))
}

fn dl_i64(b: &mut &[u8]) -> Option<i64> {
    let (h, rest) = b.split_first_chunk::<8>()?;
    *b = rest;
    Some(i64::from_le_bytes(*h))
}

fn dl_fixed<const N: usize>(b: &mut &[u8]) -> Option<[u8; N]> {
    let (h, rest) = b.split_first_chunk::<N>()?;
    *b = rest;
    Some(*h)
}

#[cfg(test)]
mod tests {
    use super::super::Delta;
    use super::*;
    use ed25519_dalek::{Signer as _, SigningKey};

    #[test]
    fn high_bit_owner_survives_frozen_unwind() {
        use super::super::frozen_subasset_unwind::Worth;
        let pk = (0..=255).map(|n| [n; 32]).find(|p| digest50(b"solana-squared.dark-ladder.owner/v1", &[p])[7] & 128 != 0).unwrap();
        let bin_id = owner_id_of(&pk);
        let vault = DarkLadderVault::new(vec![LadderLot { owner: pk, bin_id, price: 37 }], 1).unwrap();
        for side in [EntrySide::Base, EntrySide::Quote] {
            let kind = bin_sub_asset_kind(bin_id, side);
            assert_eq!(kind >> 1, bin_id);
            assert_eq!(Worth::Ladder(&vault).rate(kind), Ok(37));
        }
    }

    #[test]
    fn a_bin_number_never_authorizes_a_tap_out() {
        let signer = SigningKey::from_bytes(&[11; 32]);
        let pk = signer.verifying_key().to_bytes();
        let mut other = pk;
        other[31] ^= 1;
        let bin_id = owner_id_of(&pk);
        let key = DarkLadderKey { asset: 7, lot_size: 1, number: 0 };
        let before = DarkLadderVault::new(vec![LadderLot { owner: other, bin_id, price: 37 }], 1).unwrap();
        let mut changed = before.clone();
        changed.book[0].owner = pk;
        assert_ne!(vault_commitment(&before), vault_commitment(&changed));
        for price in [None, Some(37)] {
            let mut tap = DarkLadderLeg {
                key, before: before.clone(), action: DarkLadderMove::TapOut { owner: pk, price }, signature: None,
            };
            assert!(tap.step().is_err());
            tap.action = DarkLadderMove::TapOut { owner: other, price };
            let after = tap.step().unwrap().0;
            let st = LegStatement {
                tx: [0; 50], key: [0; 50], nonce: 0, slot: 1, before: vault_commitment(&before),
                after: vault_commitment(&after), deltas: vec![Delta { asset: NATIVE, delta: -37 }],
            };
            tap.signature = Some(signer.sign(&st.digest()).to_bytes());
            assert!(tap.check(&|d| *d, &st, &st.digest()).unwrap_err().contains("signature"));
        }
    }

    #[test]
    fn bin_numbers_survive_exits_roundtrips_and_exhaustion() {
        let owner = [9; 32];
        let mut v = DarkLadderVault::new(vec![], 0).unwrap();
        let initial = vault_commitment(&v);
        post_bin(&mut v, owner, 22, 2).unwrap();
        assert_eq!(v.book.iter().map(|l| l.bin_id).collect::<Vec<_>>(), [1, 1]);
        v.leave_all(owner).unwrap();
        assert_ne!(vault_commitment(&v), initial);
        let mut raw = vec![];
        write_ladder_vault(&mut raw, &v);
        let mut v = read_ladder_vault(&mut raw.as_slice()).unwrap();
        post_bin(&mut v, owner, 22, 1).unwrap();
        assert_eq!(v.book[0].bin_id, 2);
        v.last_bin_id = MAX_BIN_ID - 1;
        post_bin(&mut v, owner, 10, 1).unwrap();
        assert_eq!(bin_sub_asset_kind(v.book[0].bin_id, EntrySide::Quote), u64::MAX);
        let full = v.clone();
        assert_eq!(post_bin(&mut v, owner, 8, 1), Err(DarkLadderError::InvalidBin));
        assert_eq!(v, full);
        for invalid in [0, MAX_BIN_ID + 1] {
            v.last_bin_id = invalid;
            let mut bytes = vec![];
            write_ladder_vault(&mut bytes, &v);
            assert!(read_ladder_vault(&mut bytes.as_slice()).is_none());
        }
        assert!(read_ladder_vault(&mut &[0; 24][..]).is_none());
    }

    #[test]
    fn dark_ladder_leg_post_sweep_and_signed_tap_out_roundtrip() {
        let lp = SigningKey::from_bytes(&[0x42; 32]);
        let pk = lp.verifying_key().to_bytes();
        let key = DarkLadderKey { asset: 7, lot_size: 1_000, number: 0 };
        assert_eq!(DarkLadderKey::from_bytes(&key.to_bytes()), Some(key));
        let empty = DarkLadderVault::new(vec![], 0).unwrap();

        // Post 2 base lots at price 100 and 1 at price 200.
        let post1 = DarkLadderLeg { key, before: empty.clone(), action: DarkLadderMove::PostBin { owner: pk, price: 100, lots: 2 }, signature: None };
        let (v1, l1, t1, _) = post1.step().unwrap();
        assert_eq!((l1, t1, v1.base_x, v1.quote_y, v1.cursor), (0, 2_000, 2, 0, 0));
        assert_eq!(DarkLadderLeg::from_bytes(&post1.to_bytes()), Some(post1));

        // Sweep +1 lot (buys 1 base lot at price 100).
        let sweep = DarkLadderLeg { key, before: v1.clone(), action: DarkLadderMove::Sweep { delta_lots: 1 }, signature: None };
        let (v2, l2, t2, _) = sweep.step().unwrap();
        assert_eq!((l2, t2, v2.base_x, v2.quote_y, v2.cursor), (100, -1_000, 1, 100, 1));

        // Post below cursor (price 50 < 100) enters as quote-backed lot.
        let post_q = DarkLadderLeg { key, before: v2.clone(), action: DarkLadderMove::PostBin { owner: pk, price: 50, lots: 1 }, signature: None };
        let (v3, l3, t3, _) = post_q.step().unwrap();
        assert_eq!((l3, t3, v3.base_x, v3.quote_y, v3.cursor), (50, 0, 1, 150, 2));

        // LP taps out all lots with signature.
        let mut tap = DarkLadderLeg { key, before: v3.clone(), action: DarkLadderMove::TapOut { owner: pk, price: None }, signature: None };
        let (v4, l4, t4, _) = tap.step().unwrap();
        assert_eq!((l4, t4, v4.book.len(), v4.cursor), (-150, -1_000, 0, 0));
        let st = LegStatement {
            tx: [0; 50],
            key: [0; 50],
            nonce: 0,
            slot: 1,
            before: vault_commitment(&v3),
            after: vault_commitment(&v4),
            deltas: vec![Delta { asset: NATIVE, delta: l4 as i64 }, Delta { asset: 7, delta: t4 as i64 }],
        };
        assert!(tap.check(&|d| *d, &st, &st.digest()).is_err(), "unsigned tap-out must fail");
        tap.signature = Some(lp.sign(&st.digest()).to_bytes());
        tap.check(&|d| *d, &st, &st.digest()).unwrap();
        assert_eq!(DarkLadderLeg::from_bytes(&tap.to_bytes()), Some(tap));
    }

    fn cumulative_curve_from_steps(
        buy_steps: &[u64; FLOW_TICKS],
        sell_steps: &[u64; FLOW_TICKS],
    ) -> AggregateExcessDemand {
        let mut buy_demand_by_tick = [0u64; FLOW_TICKS];
        let mut sell_supply_by_tick = [0u64; FLOW_TICKS];
        let mut b_acc = 0u64;
        for t in (0..FLOW_TICKS).rev() {
            b_acc += buy_steps[t];
            buy_demand_by_tick[t] = b_acc;
        }
        let mut s_acc = 0u64;
        for t in 0..FLOW_TICKS {
            s_acc += sell_steps[t];
            sell_supply_by_tick[t] = s_acc;
        }
        AggregateExcessDemand {
            venue_id: [0x11u8; 32],
            log_seq: 9,
            buy_demand_by_tick,
            sell_supply_by_tick,
        }
    }

    #[test]
    fn flow_curve_clears_dark_ladder_unimodular_and_incidence_with_valid_witness() {
        let mut buy_steps = [0u64; FLOW_TICKS];
        let mut sell_steps = [0u64; FLOW_TICKS];
        buy_steps[30] = 3;
        buy_steps[20] = 2;
        sell_steps[10] = 1;
        sell_steps[20] = 1;
        let curve = cumulative_curve_from_steps(&buy_steps, &sell_steps);

        let (dec_b, dec_s) = decode_flow_curve_steps(&curve).unwrap();
        assert_eq!(dec_b, buy_steps);
        assert_eq!(dec_s, sell_steps);

        let tick_prices_u64: [u64; FLOW_TICKS] = std::array::from_fn(|t| t as u64);
        let tick_prices_i64: [i64; FLOW_TICKS] = std::array::from_fn(|t| t as i64);

        // 1. DarkLadder clearing against AggregateExcessDemand
        let book = vec![
            LadderLot { owner: [1; 32], bin_id: 1, price: 10 },
            LadderLot { owner: [2; 32], bin_id: 2, price: 15 },
            LadderLot { owner: [3; 32], bin_id: 3, price: 25 },
            LadderLot { owner: [4; 32], bin_id: 4, price: 35 },
        ];
        let mut vault = DarkLadderVault::new(book, 0).unwrap();
        let res = clear_ladder_against_flow_curve(&mut vault, &curve, &tick_prices_u64).unwrap();
        assert!(vault.is_backed());
        assert!(res.cert.verify(&vault.book));
        let pub_in = DarkLadderClearPublicInputs::from_clear_result(&vault, &res, 0, 4);
        assert_eq!(pub_in.to_words().len(), 10);
        assert!(pub_in.verify_committed_sound_relation(&vault.book));
        let mut tampered = pub_in;
        tampered.book_commit[0] ^= 1;
        assert!(!tampered.verify_committed_sound_relation(&vault.book));

        // 2. Unimodular clearing directly from AggregateExcessDemand
        let solved = clear_flow_curve_via_unimodular(
            1,
            BasketShape::SingleGood(0),
            &curve,
            &tick_prices_i64,
            &[0],
            None,
        )
        .unwrap();
        assert_eq!(solved.certificate.prices, vec![30]);

        // 3. Incidence clearing mixing AggregateExcessDemand on SingleGood(0) with e_0 - e_1 spread
        let extra = vec![
            IncidenceOrder::limit(RootIncidenceLeg::SingleGood(1), OrderSide::Buy, 80, 2).unwrap(),
            IncidenceOrder::limit(
                RootIncidenceLeg::Spread {
                    receive_good: 0,
                    deliver_good: 1,
                },
                OrderSide::Buy,
                0,
                1,
            )
            .unwrap(),
        ];
        let inc_cert = clear_flow_curve_via_incidence(
            2,
            100,
            RootIncidenceLeg::SingleGood(0),
            &curve,
            &tick_prices_i64,
            &extra,
            2,
        )
        .unwrap();
        let verdict = verify_incidence_rat_certificate(
            &{
                let mut orders = vec![
                    IncidenceOrder::concave(
                        RootIncidenceLeg::SingleGood(0),
                        OrderSide::Buy,
                        vec![
                            ValuationTier { limit_price: 30, lots: 3 },
                            ValuationTier { limit_price: 20, lots: 2 },
                        ],
                    )
                    .unwrap(),
                    IncidenceOrder::concave(
                        RootIncidenceLeg::SingleGood(0),
                        OrderSide::Sell,
                        vec![
                            ValuationTier { limit_price: 20, lots: 1 },
                            ValuationTier { limit_price: 10, lots: 1 },
                        ],
                    )
                    .unwrap(),
                ];
                orders.extend(extra);
                orders
            },
            &inc_cert,
        )
        .unwrap();
        assert!(verdict.is_exact_walrasian);

        // 4. Mosaic VK digest determinism & domain separation
        let vk_dl = dark_ladder_mosaic_vk(b"SLBC_DL", b"SLRN_DL");
        let vk_sd = super::super::scoring_dealer::scoring_dealer_mosaic_vk(b"SLBC_DL", b"SLRN_DL");
        assert_ne!(vk_dl, vk_sd);
        assert_eq!(
            dark_ladder_subcube_desc().len(),
            b"dark_ladder_clear_v1".len() + 6 * 8
        );
    }
}
