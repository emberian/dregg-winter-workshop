// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reversible min-plus tap-out LP bins (`DarkLadderVenue`), matching Lean
//! `PanZk.Zkvm.DarkLadderVenue` definition by definition (`0` floats, WASM-ready).
//!
//! Core properties:
//! - Reversible cursor kinematics (`max(lo, min(hi, x + shift))` min-plus clamp monoid).
//! - Exact vault backing (`base_x = book.len() - cursor`, `quote_y = sum_{i < cursor} book[i].price`).
//! - Tap-out-only LP observation: an exiting LP observes solely whether its lot sits below or at/above
//!   the exit cursor (`payout(lot, pos < cursor)`), never intermediate round-trip cursor paths.
//! - Bearer `(bin_id, entry_side)` sub-assets derived via `"DRGRIGHT/v1"`.
//! - Direct clearing hooks for `FLOW_TICKS` excess-demand curves with verified `PrefixOptimalCert`.

use crate::scoring_dealer::derive_drg_right_sub_asset;

/// Typed errors returned by `DarkLadderVault` and `PrefixOptimalCert`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DarkLadderError {
    /// Book lot prices are not sorted non-decreasing (`book[index - 1].price > book[index].price`).
    UnsortedBook { index: usize, prev: u64, next: u64 },
    /// Cursor exceeds `book.len()`.
    CursorOutOfRange { cursor: usize, len: usize },
    /// Requested `(owner, price)` lot is not present in the book.
    LotNotFound { owner: [u8; 32], price: u64 },
    /// Owner has no active lots in the book (`DarkLadderVenue.Step.exit` active guard / `cannot_exit_again`).
    OwnerNotFound { owner: [u8; 32] },
    /// A bin cannot be encoded with its side, is ahead of the counter, or names two owners.
    InvalidBin,
    /// Vault balances do not match the canonical prefix backing invariant.
    UnbackedVault {
        base_x: u64,
        cursor: usize,
        book_len: usize,
        quote_y: u64,
        cost: u64,
    },
    /// Integer arithmetic overflow.
    ArithmeticOverflow,
    /// `ClampBlock` bounds satisfy `lo > hi`.
    InvalidClampBounds { lo: i64, hi: i64 },
    /// Prefix optimality certificate failed verification.
    InvalidCertificate,
    /// Flow-curve tick slices do not have matching lengths or non-decreasing prices.
    InvalidTickCurve,
}

/// Entry side of a bearer LP lot (`PanZk.Zkvm.DarkLadderVenue.EntrySide`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EntrySide {
    Base = 0,
    Quote = 1,
}

/// Largest bin number that leaves room for the entry side.
pub const MAX_BIN_ID: u64 = u64::MAX >> 1;

/// Canonical 64-bit `kind` tag for a `(bin_id, entry_side)` bearer sub-asset: `(bin_id << 1) | side`.
pub const fn bin_sub_asset_kind(bin_id: u64, side: EntrySide) -> u64 {
    assert!(bin_id <= MAX_BIN_ID, "bin number exceeds 63 bits");
    (bin_id << 1) | (side as u64)
}

/// Derive the `"DRGRIGHT/v1"` bearer sub-asset id for `(venue_home, bin_id, side)`,
/// matching Lean `DarkLadderVenue.binSubAsset` bit-for-bit.
pub fn bin_sub_asset(venue_home: &[u8; 50], bin_id: u64, side: EntrySide) -> u64 {
    derive_drg_right_sub_asset(venue_home, bin_sub_asset_kind(bin_id, side))
}

/// Single unit-lot LP order sitting at a discrete tick `price` (`DarkLadderVenue.Lot`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LadderLot {
    /// Only this full LP key can authorize removal of the lot.
    pub owner: [u8; 32],
    /// Bearer right shared by the unit lots of a post. It confers no signing authority.
    pub bin_id: u64,
    pub price: u64,
}

/// Min-plus clamped shift operator `x ↦ max(lo, min(hi, x + shift))` (`DarkLadderVenue.Block`).
/// Forms an associative monoid under `ClampBlock::follow` (`follow_apply`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClampBlock {
    pub shift: i64,
    pub lo: i64,
    pub hi: i64,
}

impl ClampBlock {
    /// Construct a validated clamp block (`lo <= hi`).
    pub fn new(shift: i64, lo: i64, hi: i64) -> Result<Self, DarkLadderError> {
        if lo > hi {
            return Err(DarkLadderError::InvalidClampBounds { lo, hi });
        }
        Ok(Self { shift, lo, hi })
    }

    /// Apply `max(lo, min(hi, x + shift))` using saturating intermediate addition.
    pub fn apply(&self, x: i64) -> i64 {
        let shifted = i128::from(x) + i128::from(self.shift);
        shifted
            .clamp(i128::from(self.lo), i128::from(self.hi)) as i64
    }

    /// Compose `self` followed by `next` (`(self.follow(next)).apply(x) == next.apply(self.apply(x))`
    /// whenever no 64-bit shift overflow occurs).
    pub fn follow(&self, next: &Self) -> Result<Self, DarkLadderError> {
        let shift = self
            .shift
            .checked_add(next.shift)
            .ok_or(DarkLadderError::ArithmeticOverflow)?;
        let lo = next.apply(self.lo);
        let hi = next.apply(self.hi);
        Ok(Self { shift, lo, hi })
    }
}

/// Dual optimality certificate for prefix `book[..cursor]` (`DarkLadderVenue.prefix_optimal`):
/// `boundary_price * cursor == cost + discount`, with every filled lot priced `<= boundary_price`
/// and every unfilled lot priced `>= boundary_price`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrefixOptimalCert {
    pub cursor: usize,
    pub boundary_price: u64,
    pub cost: u64,
    pub discount: u64,
}

impl PrefixOptimalCert {
    /// Verify exact prefix optimality against `book`.
    pub fn verify(&self, book: &[LadderLot]) -> bool {
        if self.cursor > book.len() {
            return false;
        }
        if book.windows(2).any(|w| w[0].price > w[1].price) {
            return false;
        }
        let Ok(cost) = DarkLadderVault::prefix_cost(book, self.cursor) else {
            return false;
        };
        if self.cost != cost {
            return false;
        }
        let Some(lhs) = u128::from(self.boundary_price).checked_mul(self.cursor as u128) else {
            return false;
        };
        let rhs = u128::from(self.cost) + u128::from(self.discount);
        if lhs != rhs {
            return false;
        }
        if self.cursor > 0 && book[self.cursor - 1].price > self.boundary_price {
            return false;
        }
        if self.cursor < book.len() && self.boundary_price > book[self.cursor].price {
            return false;
        }
        true
    }
}

/// Outcome of a single bearer-lot tap-out (`tap_out`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TapOutSettlement {
    pub lot: LadderLot,
    pub tapped_as_quote: bool,
    pub base_out: u64,
    pub quote_out: u64,
    pub post_cursor: usize,
}

/// Outcome of exiting ALL lots belonging to `owner` (`DarkLadderVenue.leave` + `payout`,
/// enforcing `cannot_exit_again` and `adjacent_exits`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OwnerExitSettlement {
    pub owner: [u8; 32],
    pub filled_lots_removed: usize,
    pub open_lots_removed: usize,
    pub base_out: u64,
    pub quote_out: u64,
    pub post_cursor: usize,
}

/// Result of clearing a `DarkLadderVault` against an aggregate flow curve.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LadderFlowClearResult {
    pub cursor_before: usize,
    pub cursor_after: usize,
    /// Net quote paid INTO the vault (`> 0` when traders buy base from the ladder, `< 0` when selling).
    pub net_quote_into_vault: i128,
    /// Net base units taken OUT of the vault (`cursor_after - cursor_before`, signed).
    pub net_base_out: i64,
    pub cert: PrefixOptimalCert,
}

/// Reversible min-plus tap-out LP ladder vault (`DarkLadderVenue.Vault`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DarkLadderVault {
    pub book: Vec<LadderLot>,
    /// Highest bin ever issued, including bins that have since left.
    pub last_bin_id: u64,
    pub cursor: usize,
    pub base_x: u64,
    pub quote_y: u64,
}

impl DarkLadderVault {
    /// Compute exact prefix cost `sum_{i < k} book[i].price`.
    pub fn prefix_cost(book: &[LadderLot], k: usize) -> Result<u64, DarkLadderError> {
        if k > book.len() {
            return Err(DarkLadderError::CursorOutOfRange {
                cursor: k,
                len: book.len(),
            });
        }
        book[..k]
            .iter()
            .try_fold(0u64, |acc, lot| {
                acc.checked_add(lot.price)
                    .ok_or(DarkLadderError::ArithmeticOverflow)
            })
    }

    fn check_sorted(book: &[LadderLot]) -> Result<(), DarkLadderError> {
        for i in 1..book.len() {
            if book[i - 1].price > book[i].price {
                return Err(DarkLadderError::UnsortedBook {
                    index: i,
                    prev: book[i - 1].price,
                    next: book[i].price,
                });
            }
        }
        Ok(())
    }

    fn check_bins(book: &[LadderLot], last: u64) -> Result<(), DarkLadderError> {
        if last > MAX_BIN_ID {
            return Err(DarkLadderError::InvalidBin);
        }
        let mut owners = std::collections::BTreeMap::new();
        for lot in book {
            if lot.bin_id > last || owners.insert(lot.bin_id, lot.owner).is_some_and(|old| old != lot.owner) {
                return Err(DarkLadderError::InvalidBin);
            }
        }
        Ok(())
    }

    /// Construct a genesis vault from initial lots. Restore live snapshots from the wire
    /// with their committed `last_bin_id`, since the largest issued bin may have left.
    pub fn new(book: Vec<LadderLot>, cursor: usize) -> Result<Self, DarkLadderError> {
        Self::check_sorted(&book)?;
        let last_bin_id = book.iter().map(|lot| lot.bin_id).max().unwrap_or(0);
        Self::check_bins(&book, last_bin_id)?;
        let quote_y = Self::prefix_cost(&book, cursor)?;
        let base_x = (book.len() - cursor) as u64;
        Ok(Self {
            book,
            last_bin_id,
            cursor,
            base_x,
            quote_y,
        })
    }

    /// Check the canonical vault backing invariant (`DarkLadderVenue.Backed`).
    pub fn is_backed(&self) -> bool {
        self.assert_backed().is_ok()
    }

    /// Check book order, cursor and both backing balances.
    pub fn assert_backed(&self) -> Result<(), DarkLadderError> {
        Self::check_sorted(&self.book)?;
        Self::check_bins(&self.book, self.last_bin_id)?;
        let cost = Self::prefix_cost(&self.book, self.cursor)?;
        if self.base_x != (self.book.len() - self.cursor) as u64 || self.quote_y != cost {
            return Err(DarkLadderError::UnbackedVault {
                base_x: self.base_x,
                cursor: self.cursor,
                book_len: self.book.len(),
                quote_y: self.quote_y,
                cost,
            });
        }
        Ok(())
    }

    /// Move the cursor reversibly to `next_cursor`, returning the net quote payment into the vault
    /// (`cost(next_cursor) - cost(cur)`). Round-tripping `k -> k' -> k` yields exact zero net payment.
    pub fn move_cursor(&mut self, next_cursor: usize) -> Result<i128, DarkLadderError> {
        self.assert_backed()?;
        let next_cost = Self::prefix_cost(&self.book, next_cursor)?;
        Ok(self.set_prefix(next_cursor, next_cost))
    }

    fn set_prefix(&mut self, next_cursor: usize, next_cost: u64) -> i128 {
        let net_quote_in = i128::from(next_cost) - i128::from(self.quote_y);
        self.cursor = next_cursor;
        self.base_x = (self.book.len() - next_cursor) as u64;
        self.quote_y = next_cost;
        net_quote_in
    }

    /// Apply a min-plus `ClampBlock` to the current cursor, clamping within `[0, book.len()]`.
    pub fn apply_clamp_block(&mut self, block: &ClampBlock) -> Result<i128, DarkLadderError> {
        let raw = block.apply(self.cursor as i64);
        let bounded = raw.clamp(0, self.book.len() as i64) as usize;
        self.move_cursor(bounded)
    }

    /// Exit ALL lots belonging to `owner` (`DarkLadderVenue.leave` + `Step.exit`):
    /// - Every lot of `owner` at `pos < cursor` pays `price` in quote and decrements `cursor`.
    /// - Every lot of `owner` at `pos >= cursor` pays `1` in base and leaves `cursor` unchanged.
    /// - Fails with `OwnerNotFound` if `owner` holds no lots (`cannot_exit_again`).
    ///
    /// Matches Lean `DarkLadderVenue.leave` definition-by-definition: preserves `is_backed()`,
    /// commutes across distinct owners (`adjacent_exits`), and satisfies `tap_out_only_observation`.
    pub fn leave_all(&mut self, owner: [u8; 32]) -> Result<OwnerExitSettlement, DarkLadderError> {
        self.assert_backed()?;
        let mut filled_removed = 0usize;
        let mut open_removed = 0usize;
        let mut quote_out = 0u64;
        let mut kept = Vec::with_capacity(self.book.len());
        for (pos, lot) in self.book.iter().copied().enumerate() {
            if lot.owner == owner {
                if pos < self.cursor {
                    filled_removed += 1;
                    quote_out = quote_out
                        .checked_add(lot.price)
                        .ok_or(DarkLadderError::ArithmeticOverflow)?;
                } else {
                    open_removed += 1;
                }
            } else {
                kept.push(lot);
            }
        }
        if filled_removed == 0 && open_removed == 0 {
            return Err(DarkLadderError::OwnerNotFound { owner });
        }
        let base_out = open_removed as u64;
        self.book = kept;
        self.cursor -= filled_removed;
        self.base_x = self
            .base_x
            .checked_sub(base_out)
            .ok_or(DarkLadderError::ArithmeticOverflow)?;
        self.quote_y = self
            .quote_y
            .checked_sub(quote_out)
            .ok_or(DarkLadderError::ArithmeticOverflow)?;
        Ok(OwnerExitSettlement {
            owner,
            filled_lots_removed: filled_removed,
            open_lots_removed: open_removed,
            base_out,
            quote_out,
            post_cursor: self.cursor,
        })
    }

    /// Tap out the first lot matching the full owner key and price. Use [`Self::leave_all`] for all of an LP's lots.
    /// - If the lot sits at `pos < cursor`: pays `(base = 0, quote = price)` and decrements `cursor`.
    /// - If the lot sits at `pos >= cursor`: pays `(base = 1, quote = 0)` and leaves `cursor` unchanged.
    ///
    /// Preserves `is_backed()` and satisfies tap-out-only observation: the LP sees only its exit
    /// payout determined by `cursor` at exit time, never intermediate cursor trajectories.
    pub fn tap_out(&mut self, owner: [u8; 32], price: u64) -> Result<TapOutSettlement, DarkLadderError> {
        self.assert_backed()?;
        let pos = self
            .book
            .iter()
            .position(|lot| lot.owner == owner && lot.price == price)
            .ok_or(DarkLadderError::LotNotFound { owner, price })?;
        let lot = self.book.remove(pos);
        if pos < self.cursor {
            self.cursor -= 1;
            self.quote_y = self
                .quote_y
                .checked_sub(lot.price)
                .ok_or(DarkLadderError::ArithmeticOverflow)?;
            Ok(TapOutSettlement {
                lot,
                tapped_as_quote: true,
                base_out: 0,
                quote_out: lot.price,
                post_cursor: self.cursor,
            })
        } else {
            self.base_x = self
                .base_x
                .checked_sub(1)
                .ok_or(DarkLadderError::ArithmeticOverflow)?;
            Ok(TapOutSettlement {
                lot,
                tapped_as_quote: false,
                base_out: 1,
                quote_out: 0,
                post_cursor: self.cursor,
            })
        }
    }

    /// Emit a verified `PrefixOptimalCert` for the current cursor.
    /// If `boundary_price` is `None`, selects the canonical separator (`book[cursor - 1].price`
    /// when `cursor > 0`, else `0`).
    pub fn prefix_optimal_cert(
        &self,
        boundary_price: Option<u64>,
    ) -> Result<PrefixOptimalCert, DarkLadderError> {
        self.assert_backed()?;
        self.cert_at(self.cursor, self.quote_y, boundary_price)
    }

    fn cert_at(&self, cursor: usize, cost: u64, boundary_price: Option<u64>) -> Result<PrefixOptimalCert, DarkLadderError> {
        let p = boundary_price.unwrap_or_else(|| cursor.checked_sub(1).map_or(0, |i| self.book[i].price));
        let lhs = u128::from(p)
            .checked_mul(cursor as u128)
            .ok_or(DarkLadderError::ArithmeticOverflow)?;
        let discount = lhs.checked_sub(u128::from(cost)).ok_or(DarkLadderError::InvalidCertificate)?;
        let discount = u64::try_from(discount)
            .map_err(|_| DarkLadderError::ArithmeticOverflow)?;
        let cert = PrefixOptimalCert {
            cursor,
            boundary_price: p,
            cost,
            discount,
        };
        if !cert.verify(&self.book) {
            return Err(DarkLadderError::InvalidCertificate);
        }
        Ok(cert)
    }

    // Both clearing paths check the opening vault first. Even a representable new cost can have
    // a discount too large for the certificate, so commit the prefix only after verification.
    fn certified_move(&mut self, cursor_after: usize) -> Result<LadderFlowClearResult, DarkLadderError> {
        let cursor_before = self.cursor;
        let cost = Self::prefix_cost(&self.book, cursor_after)?;
        let cert = self.cert_at(cursor_after, cost, None)?;
        let net_quote_into_vault = self.set_prefix(cursor_after, cost);
        Ok(LadderFlowClearResult {
            cursor_before,
            cursor_after,
            net_quote_into_vault,
            net_base_out: cursor_after as i64 - cursor_before as i64,
            cert,
        })
    }

    /// Clear against net aggregate demand `(buy_demand, sell_supply)` via the exact Lean
    /// `DarkLadderVenue.clearAgainstFlowCurve` min-plus clamp block `[0, book.len()]`.
    pub fn clear_against_net_demand(
        &mut self,
        buy_demand: u64,
        sell_supply: u64,
    ) -> Result<LadderFlowClearResult, DarkLadderError> {
        self.assert_backed()?;
        let signed = i128::from(buy_demand) - i128::from(sell_supply);
        let shift = signed.clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64;
        let block = ClampBlock::new(shift, 0, self.book.len() as i64)?;
        self.certified_move(block.apply(self.cursor as i64) as usize)
    }

    /// Clear against a full `FLOW_TICKS` excess-demand schedule `(buy_demand_by_tick,
    /// sell_supply_by_tick, tick_prices)` in `O(book.len() + tick_prices.len())`:
    /// treats filled ladder lots `0..cursor` as bids (willing to buy back base at their tick) and
    /// open ladder lots `cursor..book.len()` as asks (willing to sell base at their tick), merges
    /// them with trader bids/asks (traders first on equal prices), and matches greedily while
    /// `bid >= ask`. This achieves the global maximum total surplus over all feasible cursor moves
    /// and trader matchings while preserving exact vault backing and emitting a verified
    /// [`PrefixOptimalCert`].
    pub fn clear_against_excess_demand_ticks(
        &mut self,
        buy_demand_by_tick: &[u64],
        sell_supply_by_tick: &[u64],
        tick_prices: &[u64],
    ) -> Result<LadderFlowClearResult, DarkLadderError> {
        self.assert_backed()?;
        if buy_demand_by_tick.len() != sell_supply_by_tick.len()
            || buy_demand_by_tick.len() != tick_prices.len()
            || tick_prices.is_empty()
        {
            return Err(DarkLadderError::InvalidTickCurve);
        }
        if tick_prices.windows(2).any(|w| w[0] > w[1]) {
            return Err(DarkLadderError::InvalidTickCurve);
        }

        // 1. Merge trader bids (descending by tick) with filled ladder lots `0..cursor` (descending
        //    by price), placing trader bids ahead of ladder bids at equal prices.
        let mut bids: Vec<(u64, u64, bool)> =
            Vec::with_capacity(tick_prices.len() + self.cursor);
        let mut tb = tick_prices.len();
        let mut lb = self.cursor;
        while tb > 0 || lb > 0 {
            while tb > 0 && buy_demand_by_tick[tb - 1] == 0 {
                tb -= 1;
            }
            match (tb > 0, lb > 0) {
                (true, true) => {
                    let tp = tick_prices[tb - 1];
                    let lp = self.book[lb - 1].price;
                    if tp >= lp {
                        bids.push((tp, buy_demand_by_tick[tb - 1], true));
                        tb -= 1;
                    } else {
                        bids.push((lp, 1, false));
                        lb -= 1;
                    }
                }
                (true, false) => {
                    bids.push((tick_prices[tb - 1], buy_demand_by_tick[tb - 1], true));
                    tb -= 1;
                }
                (false, true) => {
                    bids.push((self.book[lb - 1].price, 1, false));
                    lb -= 1;
                }
                (false, false) => break,
            }
        }

        // 2. Merge trader asks (ascending by tick) with open ladder lots `cursor..book.len()`
        //    (ascending by price), placing trader asks ahead of ladder asks at equal prices.
        let mut asks: Vec<(u64, u64, bool)> =
            Vec::with_capacity(tick_prices.len() + (self.book.len() - self.cursor));
        let mut ta = 0usize;
        let mut la = self.cursor;
        while ta < tick_prices.len() || la < self.book.len() {
            while ta < tick_prices.len() && sell_supply_by_tick[ta] == 0 {
                ta += 1;
            }
            match (ta < tick_prices.len(), la < self.book.len()) {
                (true, true) => {
                    let tp = tick_prices[ta];
                    let lp = self.book[la].price;
                    if tp <= lp {
                        asks.push((tp, sell_supply_by_tick[ta], true));
                        ta += 1;
                    } else {
                        asks.push((lp, 1, false));
                        la += 1;
                    }
                }
                (true, false) => {
                    asks.push((tick_prices[ta], sell_supply_by_tick[ta], true));
                    ta += 1;
                }
                (false, true) => {
                    asks.push((self.book[la].price, 1, false));
                    la += 1;
                }
                (false, false) => break,
            }
        }

        // 3. Match unified bids against unified asks while `bid >= ask`.
        let mut bi = 0usize;
        let mut ai = 0usize;
        let mut open_matched = 0usize;
        let mut filled_matched = 0usize;
        while bi < bids.len() && ai < asks.len() {
            if bids[bi].1 == 0 {
                bi += 1;
                continue;
            }
            if asks[ai].1 == 0 {
                ai += 1;
                continue;
            }
            if bids[bi].0 < asks[ai].0 {
                break;
            }
            let matched = bids[bi].1.min(asks[ai].1);
            bids[bi].1 -= matched;
            asks[ai].1 -= matched;
            if !bids[bi].2 {
                filled_matched += matched as usize;
            }
            if !asks[ai].2 {
                open_matched += matched as usize;
            }
        }

        let k = self.cursor + open_matched - filled_matched;
        self.certified_move(k)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_discount_overflow_leaves_both_clears_uncommitted() {
        let high = (1u64 << 63) + 2;
        let book = [1, 1, high].into_iter().map(|price| LadderLot { owner: [1; 32], bin_id: 1, price }).collect();
        let mut vault = DarkLadderVault::new(book, 0).unwrap();
        let before = vault.clone();
        assert_eq!(vault.clear_against_net_demand(3, 0), Err(DarkLadderError::ArithmeticOverflow));
        assert_eq!(vault, before);
        assert_eq!(vault.clear_against_excess_demand_ticks(&[3], &[0], &[high]), Err(DarkLadderError::ArithmeticOverflow));
        assert_eq!(vault, before);
        vault.book.swap(0, 2);
        assert!(matches!(vault.assert_backed(), Err(DarkLadderError::UnsortedBook { index: 1, .. })));
    }

    #[test]
    fn dark_ladder_demo_reversibility_and_prefix_optimality() {
        // Exact vector from `docs/notes/DarkLadder.lean` / `DarkLadderVenue.lean`:
        // 5 lots at prices `[10, 12, 12, 15, 20]`.
        let book = vec![
            LadderLot { owner: [1; 32], bin_id: 1, price: 10 },
            LadderLot { owner: [2; 32], bin_id: 2, price: 12 },
            LadderLot { owner: [3; 32], bin_id: 3, price: 12 },
            LadderLot { owner: [4; 32], bin_id: 4, price: 15 },
            LadderLot { owner: [5; 32], bin_id: 5, price: 20 },
        ];
        let mut v = DarkLadderVault::new(book.clone(), 0).unwrap();
        assert!(v.is_backed());
        assert_eq!((v.base_x, v.quote_y), (5, 0));

        // Buy 3 units (cursor 0 -> 3): pays 10 + 12 + 12 = 34
        let pay_up = v.move_cursor(3).unwrap();
        assert_eq!(pay_up, 34);
        assert_eq!((v.base_x, v.quote_y), (2, 34));
        let cert = v.prefix_optimal_cert(Some(12)).unwrap();
        assert!(cert.verify(&v.book));
        assert_eq!((cert.cost, cert.discount), (34, 2)); // 12 * 3 = 34 + 2

        // Tampering with cert fails verification!
        let bad = PrefixOptimalCert {
            discount: cert.discount + 1,
            ..cert
        };
        assert!(!bad.verify(&v.book));

        // Round-trip sell back to cursor 0: exact zero net payment!
        let pay_back = v.move_cursor(0).unwrap();
        assert_eq!(pay_up + pay_back, 0);
        assert_eq!((v.base_x, v.quote_y), (5, 0));
    }

    #[test]
    fn clamp_block_monoid_associativity_and_tap_out_only_observation() {
        let a = ClampBlock::new(4, 1, 8).unwrap();
        let b = ClampBlock::new(-2, 0, 5).unwrap();
        let c = ClampBlock::new(3, 2, 7).unwrap();
        let ab = a.follow(&b).unwrap();
        let bc = b.follow(&c).unwrap();
        let ab_c = ab.follow(&c).unwrap();
        let a_bc = a.follow(&bc).unwrap();
        for x in -5..=12 {
            assert_eq!(ab.apply(x), b.apply(a.apply(x)));
            assert_eq!(ab_c.apply(x), a_bc.apply(x));
        }

        // Tap-out-only LP observation: two trajectories ending at the same cursor `k = 2`
        // produce byte-identical tap-out settlements for every LP!
        let book = vec![
            LadderLot { owner: [10; 32], bin_id: 10, price: 100 },
            LadderLot { owner: [20; 32], bin_id: 20, price: 105 },
            LadderLot { owner: [30; 32], bin_id: 30, price: 110 },
            LadderLot { owner: [40; 32], bin_id: 40, price: 120 },
        ];
        let mut v_direct = DarkLadderVault::new(book.clone(), 0).unwrap();
        v_direct.move_cursor(2).unwrap();

        let mut v_oscillate = DarkLadderVault::new(book, 0).unwrap();
        v_oscillate.move_cursor(4).unwrap();
        v_oscillate.move_cursor(0).unwrap();
        v_oscillate.move_cursor(3).unwrap();
        v_oscillate.move_cursor(2).unwrap();

        let s1 = v_direct.tap_out([20; 32], 105).unwrap();
        let s2 = v_oscillate.tap_out([20; 32], 105).unwrap();
        assert_eq!(s1, s2);
        assert!(s1.tapped_as_quote);
        assert_eq!((s1.base_out, s1.quote_out, s1.post_cursor), (0, 105, 1));
        assert!(v_direct.is_backed());

        // Adjacent exits commute (exiting `(10, 100)` then `(30, 110)` == reverse order)
        let mut a_v = v_direct.clone();
        let mut b_v = v_direct.clone();
        let a1 = a_v.tap_out([10; 32], 100).unwrap();
        let a2 = a_v.tap_out([30; 32], 110).unwrap();
        let b2 = b_v.tap_out([30; 32], 110).unwrap();
        let b1 = b_v.tap_out([10; 32], 100).unwrap();
        assert_eq!(a1.quote_out + a2.quote_out, b1.quote_out + b2.quote_out);
        assert_eq!(a1.base_out + a2.base_out, b1.base_out + b2.base_out);
        assert_eq!(a_v, b_v);
    }

    #[test]
    fn bearer_sub_asset_injective_and_flow_curve_clearing_backed() {
        let home = [0x42u8; 50];
        let b0_base = bin_sub_asset(&home, 0, EntrySide::Base);
        let b0_quote = bin_sub_asset(&home, 0, EntrySide::Quote);
        let b1_base = bin_sub_asset(&home, 1, EntrySide::Base);
        assert_ne!(b0_base, b0_quote);
        assert_ne!(b0_base, b1_base);
        assert_ne!(b0_base & (1u64 << 63), 0);

        let book = vec![
            LadderLot { owner: [1; 32], bin_id: 1, price: 10 },
            LadderLot { owner: [2; 32], bin_id: 2, price: 20 },
            LadderLot { owner: [3; 32], bin_id: 3, price: 30 },
            LadderLot { owner: [4; 32], bin_id: 4, price: 40 },
        ];
        let mut v = DarkLadderVault::new(book, 1).unwrap();
        // Tick prices [10, 20, 30, 40]: 3 buyers at price 30, 1 seller at price 20 ->
        // 1 matched peer-to-peer, 2 residual buyers cross lots at 20 and 30 -> cursor 1 -> 3!
        let res = v
            .clear_against_excess_demand_ticks(&[0, 0, 3, 0], &[0, 1, 0, 0], &[10, 20, 30, 40])
            .unwrap();
        assert_eq!(res.cursor_before, 1);
        assert_eq!(res.cursor_after, 3);
        assert_eq!(res.net_quote_into_vault, 50); // 20 + 30
        assert!(res.cert.verify(&v.book));
        assert!(v.is_backed());

        // Surplus-maximizing unified bid/ask merge: book [1], cursor 0, bid 10, ask 9 ->
        // matching bid 10 against open lot 1 gains surplus 9 (advancing cursor to 1), strictly
        // dominating peer-to-peer 10 vs 9 (surplus 1).
        let mut v2 = DarkLadderVault::new(vec![LadderLot { owner: [7; 32], bin_id: 7, price: 1 }], 0).unwrap();
        let r2 = v2
            .clear_against_excess_demand_ticks(&[0, 1], &[1, 0], &[9, 10])
            .unwrap();
        assert_eq!(r2.cursor_after, 1);
        assert_eq!(r2.net_quote_into_vault, 1);
        assert!(r2.cert.verify(&v2.book));
        assert!(v2.is_backed());
    }

    #[test]
    fn leave_all_matches_lean_cannot_exit_again_and_commutes() {
        // Exact Lean `DarkLadderVenue.demo`: owner 0 holds lots at prices [2, 4, 6, 9],
        // owner 1 holds lots at prices [1, 3, 7, 8], cursor = 3 (`[1, 2, 3]` filled).
        let demo = vec![
            LadderLot { owner: [1; 32], bin_id: 1, price: 1 },
            LadderLot { owner: [0; 32], bin_id: 0, price: 2 },
            LadderLot { owner: [1; 32], bin_id: 1, price: 3 },
            LadderLot { owner: [0; 32], bin_id: 0, price: 4 },
            LadderLot { owner: [0; 32], bin_id: 0, price: 6 },
            LadderLot { owner: [1; 32], bin_id: 1, price: 7 },
            LadderLot { owner: [1; 32], bin_id: 1, price: 8 },
            LadderLot { owner: [0; 32], bin_id: 0, price: 9 },
        ];
        let mut v_a = DarkLadderVault::new(demo.clone(), 0).unwrap();
        v_a.move_cursor(3).unwrap();
        // Oscillating trajectory ending at cursor = 3 must produce identical `leave_all` payout:
        let mut v_osc = DarkLadderVault::new(demo.clone(), 0).unwrap();
        v_osc.move_cursor(8).unwrap();
        v_osc.move_cursor(0).unwrap();
        v_osc.move_cursor(5).unwrap();
        v_osc.move_cursor(3).unwrap();

        let exit0 = v_a.leave_all([0; 32]).unwrap();
        let exit0_osc = v_osc.leave_all([0; 32]).unwrap();
        assert_eq!(exit0, exit0_osc);
        // Lean `payout 0 demo 3 = (3, 2)` (3 open base lots at 4,6,9; 1 filled quote lot at 2)
        assert_eq!((exit0.base_out, exit0.quote_out, exit0.post_cursor), (3, 2, 2));
        assert!(v_a.is_backed());
        // `cannot_exit_again`: second `leave_all(0)` must fail with `OwnerNotFound { owner: [0; 32] }`!
        assert_eq!(
            v_a.leave_all([0; 32]),
            Err(DarkLadderError::OwnerNotFound { owner: [0; 32] })
        );

        // `adjacent_exits`: exiting owner 0 then owner 1 == exiting owner 1 then owner 0!
        let mut v_b = DarkLadderVault::new(demo, 3).unwrap();
        let exit1_first = v_b.leave_all([1; 32]).unwrap();
        // Lean `payout 1 demo 3 = (2, 4)` (2 open base lots at 7,8; 2 filled quote lots at 1+3=4)
        assert_eq!(
            (exit1_first.base_out, exit1_first.quote_out, exit1_first.post_cursor),
            (2, 4, 1)
        );
        let exit0_second = v_b.leave_all([0; 32]).unwrap();
        let exit1_second = v_a.leave_all([1; 32]).unwrap();
        assert_eq!(exit0.base_out, exit0_second.base_out);
        assert_eq!(exit0.quote_out, exit0_second.quote_out);
        assert_eq!(exit1_first.base_out, exit1_second.base_out);
        assert_eq!(exit1_first.quote_out, exit1_second.quote_out);
        assert_eq!(v_a, v_b);
        assert!(v_a.book.is_empty() && v_a.cursor == 0 && v_a.base_x == 0 && v_a.quote_y == 0);
    }
}
