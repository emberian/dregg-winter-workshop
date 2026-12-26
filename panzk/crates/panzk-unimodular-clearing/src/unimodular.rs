// SPDX-License-Identifier: AGPL-3.0-or-later
//! Baldwin–Klemperer unimodular multi-good demand language (`SingleGood`, `CompleteSet`,
//! `IntervalBasket`), exact Bareiss integer determinant & total-unimodularity basis checker,
//! tropical/concave indirect-utility & subgradient demand evaluator, and an `O(M + K)`
//! Legendre–Fenchel primal-dual Walrasian equilibrium certificate verifier.

use crate::ClearingError;

/// Basket shape on Baldwin–Klemperer's maximal consecutive-interval unimodular demand boundary
/// over `K` ordered goods (`0..K`).
///
/// Under the unimodular upper-triangular basis transformation to cumulative claims
/// `c_k = 1[outcome <= k]`, every consecutive interval `[l, r]` maps to a directed network
/// edge `e_r - e_{l - 1}`, proving Total Unimodularity (`det in {-1, 0, +1}`) for all `K >= 1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BasketShape {
    /// Single good `k` (`e_k`, equivalent to interval `k..=k`).
    SingleGood(usize),
    /// Complete set `(1, 1, ..., 1)` across all `K` goods (`0..=K-1`).
    CompleteSet,
    /// Consecutive time, strike, or outcome interval `start..=end` (`0 <= start <= end < K`).
    IntervalBasket { start: usize, end: usize },
}

impl BasketShape {
    /// Resolve any unimodular basket into its contiguous `[start, end]` index span in `O(1)`.
    pub fn span(self, k_goods: usize) -> Result<(usize, usize), ClearingError> {
        if k_goods == 0 {
            return Err(ClearingError::InvalidDimensions);
        }
        match self {
            Self::SingleGood(k) => {
                if k >= k_goods {
                    return Err(ClearingError::InvalidBasketRange);
                }
                Ok((k, k))
            }
            Self::CompleteSet => Ok((0, k_goods - 1)),
            Self::IntervalBasket { start, end } => {
                if start > end || end >= k_goods {
                    return Err(ClearingError::InvalidBasketRange);
                }
                Ok((start, end))
            }
        }
    }

    /// Expand this basket to its `0/1` demand vector in `Z^K`.
    pub fn indicator_vector(self, k_goods: usize) -> Result<Vec<i64>, ClearingError> {
        let (start, end) = self.span(k_goods)?;
        let mut v = vec![0i64; k_goods];
        for item in &mut v[start..=end] {
            *item = 1;
        }
        Ok(v)
    }
}

/// Direction of an order leg.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OrderSide {
    /// Buyer demands `z_o in [0, q_o]` lots of `basket` with net trade `+z_o`.
    Buy,
    /// Seller brings `q_o` lots of `basket` into batch supply `S` and retains (buys back)
    /// `z_o in [0, q_o]` lots at its reservation ask limit, yielding net trade `z_o - q_o in [-q_o, 0]`.
    Sell,
}

/// One step of a piecewise-linear concave valuation over a [`BasketShape`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValuationTier {
    /// Marginal value / reservation limit per basket lot (must be `>= 0`).
    pub limit_price: i64,
    /// Maximum integer lots available on this marginal step.
    pub lots: u64,
}

/// Multi-good order on the unimodular demand boundary with exact piecewise-linear concave utility.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnimodularOrder {
    pub basket: BasketShape,
    pub side: OrderSide,
    /// Private so `total_lots` and the concavity invariant cannot go stale after construction.
    tiers: Vec<ValuationTier>,
    total_lots: u64,
}

impl UnimodularOrder {
    /// Construct a standard single-limit order (`limit_price >= 0`, `lots` integer units).
    pub fn limit(
        basket: BasketShape,
        side: OrderSide,
        limit_price: i64,
        lots: u64,
    ) -> Result<Self, ClearingError> {
        if limit_price < 0 {
            return Err(ClearingError::ArithmeticOutOfBounds);
        }
        let tiers = if lots == 0 {
            Vec::new()
        } else {
            vec![ValuationTier { limit_price, lots }]
        };
        Ok(Self {
            basket,
            side,
            tiers,
            total_lots: lots,
        })
    }

    /// Construct a multi-tier piecewise-linear concave order.
    /// Enforces `tiers[0].limit_price >= tiers[1].limit_price >= ... >= 0` so utility is concave.
    pub fn concave(
        basket: BasketShape,
        side: OrderSide,
        tiers: Vec<ValuationTier>,
    ) -> Result<Self, ClearingError> {
        let mut total_lots = 0u64;
        for (idx, t) in tiers.iter().enumerate() {
            if t.limit_price < 0 {
                return Err(ClearingError::ArithmeticOutOfBounds);
            }
            if idx > 0 && t.limit_price > tiers[idx - 1].limit_price {
                return Err(ClearingError::NonConcaveValuation);
            }
            total_lots = total_lots
                .checked_add(t.lots)
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
        }
        Ok(Self {
            basket,
            side,
            tiers,
            total_lots,
        })
    }

    pub fn total_lots(&self) -> u64 {
        self.total_lots
    }

    /// Marginal valuation steps in non-increasing `limit_price` order.
    pub fn tiers(&self) -> &[ValuationTier] {
        &self.tiers
    }

    /// Exact concave primal valuation `u_o(z)` for `z in 0..=total_lots`.
    pub fn primal_utility(&self, mut allocated_lots: u64) -> Result<i128, ClearingError> {
        if allocated_lots > self.total_lots {
            return Err(ClearingError::ArithmeticOutOfBounds);
        }
        let mut acc = 0i128;
        for tier in &self.tiers {
            if allocated_lots == 0 {
                break;
            }
            let take_lots = allocated_lots.min(tier.lots);
            acc = acc
                .checked_add(i128::from(take_lots) * i128::from(tier.limit_price))
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
            allocated_lots -= take_lots;
        }
        Ok(acc)
    }

    /// Exact Legendre–Fenchel conjugate (tropical indirect utility):
    /// `f_o(p) = max_{0 <= z <= q_o} (u_o(z) - z * <p, v_o>) = sum_t lots_t * max(0, limit_t - <p, v_o>)`.
    pub fn indirect_utility_at_basket_price(&self, basket_price: i128) -> Result<i128, ClearingError> {
        let mut acc = 0i128;
        for tier in &self.tiers {
            let margin = i128::from(tier.limit_price)
                .checked_sub(basket_price)
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
            if margin > 0 {
                let gain = i128::from(tier.lots)
                    .checked_mul(margin)
                    .ok_or(ClearingError::ArithmeticOutOfBounds)?;
                acc = acc
                    .checked_add(gain)
                    .ok_or(ClearingError::ArithmeticOutOfBounds)?;
            }
        }
        Ok(acc)
    }

    /// Exact subgradient optimal lot demand interval `[z_min, z_max] = arg max_z (u_o(z) - z * <p, v_o>)`.
    /// When `basket_price` lies on a tropical indifference wall `limit_t == basket_price`,
    /// `z_max - z_min` equals the indifferent marginal quantity on that wall.
    pub fn subgradient_demand_interval(&self, basket_price: i128) -> (u64, u64) {
        let mut z_min = 0u64;
        let mut z_max = 0u64;
        for tier in &self.tiers {
            let lim = i128::from(tier.limit_price);
            if lim > basket_price {
                z_min += tier.lots;
                z_max += tier.lots;
            } else if lim == basket_price {
                z_max += tier.lots;
            }
        }
        (z_min, z_max)
    }

    /// Evaluate `(indirect_utility, (z_min, z_max))` against a full `K`-good price vector `prices`.
    pub fn evaluate_at_prices(
        &self,
        prices: &[i64],
    ) -> Result<(i128, (u64, u64)), ClearingError> {
        let (start, end) = self.basket.span(prices.len())?;
        let mut basket_price = 0i128;
        for &pk in &prices[start..=end] {
            basket_price = basket_price
                .checked_add(i128::from(pk))
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
        }
        let f_o = self.indirect_utility_at_basket_price(basket_price)?;
        let range = self.subgradient_demand_interval(basket_price);
        Ok((f_o, range))
    }
}

// ---------------------------------------------------------------------------
// Exact Integer Determinant (Bareiss Algorithm) & Unimodularity Basis Checker
// ---------------------------------------------------------------------------

/// Compute the exact determinant of an `n x n` integer matrix using the fraction-free
/// Bareiss algorithm in `i128` arithmetic (zero floating-point rounding).
pub fn exact_integer_det(matrix: &[Vec<i128>]) -> Result<i128, ClearingError> {
    let n = matrix.len();
    if n == 0 {
        return Ok(1);
    }
    if matrix.iter().any(|row| row.len() != n) {
        return Err(ClearingError::InvalidDimensions);
    }
    let mut m = matrix.to_vec();
    let mut sign = 1i128;
    let mut prev_pivot = 1i128;

    for k in 0..n {
        if m[k][k] == 0 {
            let Some(swap_row) = ((k + 1)..n).find(|&r| m[r][k] != 0) else {
                return Ok(0);
            };
            m.swap(k, swap_row);
            sign = -sign;
        }
        let pivot = m[k][k];
        for i in (k + 1)..n {
            for j in (k + 1)..n {
                let num = m[i][j]
                    .checked_mul(pivot)
                    .and_then(|a| {
                        let b = m[i][k].checked_mul(m[k][j])?;
                        a.checked_sub(b)
                    })
                    .ok_or(ClearingError::ArithmeticOutOfBounds)?;
                // Bareiss invariant: `prev_pivot` divides `num` exactly.
                m[i][j] = num / prev_pivot;
            }
            m[i][k] = 0;
        }
        prev_pivot = pivot;
    }
    m[n - 1][n - 1]
        .checked_mul(sign)
        .ok_or(ClearingError::ArithmeticOutOfBounds)
}

/// Result of checking a set of multi-good wall normals / demand vectors against the
/// Baldwin–Klemperer Unimodularity Theorem (`det in {-1, 0, +1}`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnimodularityReport {
    /// Every `K x K` subset (including single-good coordinate extensions) has `det in {-1, 0, +1}`.
    Unimodular { bases_checked: usize },
    /// Exhibited `K` column vectors from the pool whose determinant has `|det| >= 2`,
    /// enclosing `|det| - 1` unreachable interior integer supply points (like Ann/Bo `det = 2`).
    NonUnimodular {
        column_vectors: Vec<Vec<i64>>,
        determinant: i128,
        unreachable_interior_points: u128,
    },
}

/// Test whether `demand_vectors` (adjoined with single-good unit basis vectors `e_0..e_{K-1}`
/// when `include_coordinate_axes` is true) forms a unimodular demand type in `Z^K`.
pub fn check_demand_type_unimodular(
    k_goods: usize,
    demand_vectors: &[Vec<i64>],
    include_coordinate_axes: bool,
) -> Result<UnimodularityReport, ClearingError> {
    if k_goods == 0 || demand_vectors.iter().any(|v| v.len() != k_goods) {
        return Err(ClearingError::InvalidDimensions);
    }
    // Widen before negation (including i64::MIN), keeping the original columns as witnesses.
    let mut pool: Vec<Vec<i64>> = Vec::new();
    let mut seen = std::collections::BTreeSet::<Vec<i128>>::new();
    let mut push_canon = |v: &[i64]| {
        let Some(&first) = v.iter().find(|&&x| x != 0) else { return };
        let sign = if first < 0 { -1i128 } else { 1i128 };
        let key = v.iter().map(|&x| sign * i128::from(x)).collect();
        if seen.insert(key) {
            pool.push(v.to_vec());
        }
    };
    for v in demand_vectors {
        push_canon(v);
    }
    if include_coordinate_axes {
        for g in 0..k_goods {
            let mut e = vec![0i64; k_goods];
            e[g] = 1;
            push_canon(&e);
        }
    }
    if pool.len() < k_goods {
        return Ok(UnimodularityReport::Unimodular { bases_checked: 0 });
    }

    // Enumerate all `K`-subsets of `pool`.
    let mut indices: Vec<usize> = (0..k_goods).collect();
    let mut bases_checked = 0usize;
    loop {
        let mut mat = vec![vec![0i128; k_goods]; k_goods];
        for (col, &vec_idx) in indices.iter().enumerate() {
            for row in 0..k_goods {
                mat[row][col] = i128::from(pool[vec_idx][row]);
            }
        }
        let det = exact_integer_det(&mat)?;
        bases_checked += 1;
        if det.unsigned_abs() >= 2 {
            let cols = indices.iter().map(|&idx| pool[idx].clone()).collect();
            return Ok(UnimodularityReport::NonUnimodular {
                column_vectors: cols,
                determinant: det,
                unreachable_interior_points: det.unsigned_abs() - 1,
            });
        }

        // Advance combination in lexicographic order.
        let Some(pos) = (0..k_goods)
            .rev()
            .find(|&i| indices[i] != i + pool.len() - k_goods)
        else {
            break;
        };
        indices[pos] += 1;
        for j in (pos + 1)..k_goods {
            indices[j] = indices[j - 1] + 1;
        }
    }
    Ok(UnimodularityReport::Unimodular { bases_checked })
}

/// Fast `O(M)` structural proof of Total Unimodularity for [`BasketShape`] profiles via
/// Baldwin–Klemperer's upper-triangular cumulative-claim basis change `U^{-1}` (`det(U) = 1`):
/// maps `IntervalBasket(l..=r)` to directed network incidence edge `(+1 at r, -1 at l - 1)`.
/// Every directed graph incidence matrix is Totally Unimodular for arbitrary `K`.
pub fn transform_baskets_to_network_edges(
    k_goods: usize,
    baskets: &[BasketShape],
) -> Result<Vec<(Option<usize>, usize)>, ClearingError> {
    let mut edges = Vec::with_capacity(baskets.len());
    for &b in baskets {
        let (start, end) = b.span(k_goods)?;
        let neg_node = start.checked_sub(1);
        edges.push((neg_node, end));
    }
    Ok(edges)
}

// ---------------------------------------------------------------------------
// `O(M + K)` Legendre–Fenchel Primal-Dual Walrasian Equilibrium Certificate Verifier
// ---------------------------------------------------------------------------

/// Optional venue complete-set mint/merge conversion facility :
/// converts `set_price` (`R_s`) units of money into one complete set `(1, ..., 1)` (`y* > 0`)
/// and merges one complete set back for `set_price` (`y* < 0`), bounded by `|y*| <= max_sets`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VenueSetFacility {
    pub set_price: i64,
    pub max_sets: u64,
}

/// Per-order Legendre–Fenchel dual witness accompanying a [`WalrasianCertificate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DualOrderWitness {
    /// Claimed indirect utility `f_o(p*) = max_z (u_o(z) - z * <p*, v_o>)`.
    pub indirect_utility: i128,
}

/// Succinct primal-dual Walrasian equilibrium certificate checked in `O(M + K)` arithmetic steps.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WalrasianCertificate {
    /// `K` non-negative integer clearing prices `p_0..p_{K-1}`.
    pub prices: Vec<i64>,
    /// `M` integer basket-lot allocations `z_o` (`0 <= z_o <= q_o`).
    pub lot_allocations: Vec<u64>,
    /// `M` per-order Legendre–Fenchel conjugate witnesses `f_o(p*)`.
    pub dual_witnesses: Vec<DualOrderWitness>,
    /// Net complete sets `y*` minted (`> 0`) or merged (`< 0`) by the venue facility (`0` if uncoupled).
    pub venue_minted_sets: i64,
    /// `K` unsold free-disposal leftovers (permitted strictly on goods where `prices[k] == 0`).
    pub free_disposal: Vec<u64>,
}

/// Verified outputs returned upon accepting a [`WalrasianCertificate`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedEquilibrium {
    pub total_primal_welfare: i128,
    pub lyapunov_dual_potential: i128,
    pub effective_supply_per_good: Vec<i128>,
    pub net_basket_trades: Vec<i128>,
}

fn checked_add(a: i128, b: i128) -> Result<i128, ClearingError> {
    a.checked_add(b).ok_or(ClearingError::ArithmeticOutOfBounds)
}

/// Add `amount` to every good in `l..=r` of a difference array of length `K + 1`.
fn diff_add(diff: &mut [i128], l: usize, r: usize, amount: i128) -> Result<(), ClearingError> {
    diff[l] = checked_add(diff[l], amount)?;
    diff[r + 1] = diff[r + 1]
        .checked_sub(amount)
        .ok_or(ClearingError::ArithmeticOutOfBounds)?;
    Ok(())
}

/// Evaluate the convex dual Lyapunov function `g(p) = <p, S_total> + sum_o f_o(p)` in `O(M + K)`.
pub fn evaluate_lyapunov_potential(
    k_goods: usize,
    prices: &[i64],
    orders: &[UnimodularOrder],
    external_supply: &[i64],
    venue_minted_sets: i64,
) -> Result<i128, ClearingError> {
    if k_goods == 0 || prices.len() != k_goods || external_supply.len() != k_goods {
        return Err(ClearingError::InvalidDimensions);
    }
    let mut price_prefix = vec![0i128; k_goods + 1];
    for k in 0..k_goods {
        price_prefix[k + 1] = price_prefix[k]
            .checked_add(i128::from(prices[k]))
            .ok_or(ClearingError::ArithmeticOutOfBounds)?;
    }

    let mut sell_diff = vec![0i128; k_goods + 1];
    let mut sum_f = 0i128;
    for order in orders {
        let (l, r) = order.basket.span(k_goods)?;
        let bp = price_prefix[r + 1] - price_prefix[l];
        let fo = order.indirect_utility_at_basket_price(bp)?;
        sum_f = sum_f
            .checked_add(fo)
            .ok_or(ClearingError::ArithmeticOutOfBounds)?;
        if order.side == OrderSide::Sell {
            let q = i128::from(order.total_lots());
            diff_add(&mut sell_diff, l, r, q)?;
        }
    }

    let mut running_sell = 0i128;
    let mut p_dot_s = 0i128;
    for k in 0..k_goods {
        running_sell = checked_add(running_sell, sell_diff[k])?;
        let sk = checked_add(
            checked_add(i128::from(external_supply[k]), running_sell)?,
            i128::from(venue_minted_sets),
        )?;
        p_dot_s = p_dot_s
            .checked_add(i128::from(prices[k]).checked_mul(sk).ok_or(ClearingError::ArithmeticOutOfBounds)?)
            .ok_or(ClearingError::ArithmeticOutOfBounds)?;
    }
    p_dot_s
        .checked_add(sum_f)
        .ok_or(ClearingError::ArithmeticOutOfBounds)
}

/// Verify a [`WalrasianCertificate`] in **strict `O(M + K)` exact integer arithmetic**
/// using cumulative price prefix sums and difference-array supply conservation.
///
/// Soundness theorem (Lean `walrasian_certificate_sound`):
/// Because `sum_o u_o(x_o) <= <p, S> + sum_o f_o(p) = g(p)` holds universally with equality
/// if and only if every `x_o` maximizes `u_o(x) - <p, x>` locally and `sum_o x_o` clears `S`
/// globally (with free disposal strictly at `p_k == 0`), even a 100% corrupt solver or
/// committee cannot pass this check on any off-equilibrium price or sub-optimal fill!
pub fn verify_walrasian_certificate(
    k_goods: usize,
    orders: &[UnimodularOrder],
    external_supply: &[i64],
    facility: Option<VenueSetFacility>,
    cert: &WalrasianCertificate,
    enforce_least_single_good_price: bool,
) -> Result<VerifiedEquilibrium, ClearingError> {
    let m = orders.len();
    if k_goods == 0
        || external_supply.len() != k_goods
        || cert.prices.len() != k_goods
        || cert.free_disposal.len() != k_goods
        || cert.lot_allocations.len() != m
        || cert.dual_witnesses.len() != m
    {
        return Err(ClearingError::InvalidDimensions);
    }

    // 1. O(K) non-negative price check, prefix-sum table, and free-disposal complementary slackness.
    let mut price_prefix = vec![0i128; k_goods + 1];
    for k in 0..k_goods {
        let pk = cert.prices[k];
        if pk < 0 {
            return Err(ClearingError::ArithmeticOutOfBounds);
        }
        if cert.free_disposal[k] > 0 && pk != 0 {
            return Err(ClearingError::ComplementarySlacknessViolation { good: k });
        }
        price_prefix[k + 1] = price_prefix[k]
            .checked_add(i128::from(pk))
            .ok_or(ClearingError::ArithmeticOutOfBounds)?;
    }

    // 2. O(1) complete-set venue facility dual arbitrage & capacity check.
    let y_star = cert.venue_minted_sets;
    match facility {
        None => {
            if y_star != 0 {
                return Err(ClearingError::VenueFacilityViolation);
            }
        }
        Some(fac) => {
            if fac.set_price < 0 || y_star.unsigned_abs() > fac.max_sets {
                return Err(ClearingError::VenueFacilityViolation);
            }
            let complete_set_price = price_prefix[k_goods];
            let rs = i128::from(fac.set_price);
            let max_y = i128::from(fac.max_sets);
            let y128 = i128::from(y_star);
            if max_y == 0 {
                if y128 != 0 {
                    return Err(ClearingError::VenueFacilityViolation);
                }
            } else if y128 > -max_y && y128 < max_y {
                if complete_set_price != rs {
                    return Err(ClearingError::VenueFacilityViolation);
                }
            } else if y128 == max_y {
                if complete_set_price < rs {
                    return Err(ClearingError::VenueFacilityViolation);
                }
            } else if complete_set_price > rs {
                return Err(ClearingError::VenueFacilityViolation);
            }
        }
    }

    // 3. O(M) per-order primal feasibility, Legendre–Fenchel conjugate equality, and difference arrays.
    let mut alloc_diff = vec![0i128; k_goods + 1];
    let mut sell_supply_diff = vec![0i128; k_goods + 1];
    let mut net_basket_trades = Vec::with_capacity(m);
    let mut total_primal_welfare = 0i128;
    let mut total_dual_surplus = 0i128;

    for (idx, order) in orders.iter().enumerate() {
        let (l, r) = order.basket.span(k_goods)?;
        let z_o = cert.lot_allocations[idx];
        if z_o > order.total_lots() {
            return Err(ClearingError::AllocationExceedsCapacity { order_index: idx });
        }

        let basket_price = price_prefix[r + 1] - price_prefix[l];
        let u_o = order.primal_utility(z_o)?;
        let exact_f_o = order.indirect_utility_at_basket_price(basket_price)?;
        let claimed_f_o = cert.dual_witnesses[idx].indirect_utility;
        if claimed_f_o != exact_f_o {
            return Err(ClearingError::DualWitnessMismatch {
                order_index: idx,
                got: claimed_f_o,
                expected: exact_f_o,
            });
        }

        // Fenchel–Young equality `u_o(z_o) - z_o * <p*, v_o> == f_o(p*)` <=> `z_o in arg max`!
        let achieved_surplus = u_o
            .checked_sub(
                i128::from(z_o)
                    .checked_mul(basket_price)
                    .ok_or(ClearingError::ArithmeticOutOfBounds)?,
            )
            .ok_or(ClearingError::ArithmeticOutOfBounds)?;
        if achieved_surplus != exact_f_o {
            return Err(ClearingError::SuboptimalOrderFill { order_index: idx });
        }

        total_primal_welfare = total_primal_welfare
            .checked_add(u_o)
            .ok_or(ClearingError::ArithmeticOutOfBounds)?;
        total_dual_surplus = total_dual_surplus
            .checked_add(exact_f_o)
            .ok_or(ClearingError::ArithmeticOutOfBounds)?;

        let z_i128 = i128::from(z_o);
        diff_add(&mut alloc_diff, l, r, z_i128)?;

        let net_trade = if order.side == OrderSide::Sell {
            let q_i128 = i128::from(order.total_lots());
            diff_add(&mut sell_supply_diff, l, r, q_i128)?;
            z_i128 - q_i128
        } else {
            z_i128
        };
        net_basket_trades.push(net_trade);
    }

    // 4. O(K) prefix scan verifying exact per-good supply clearing `agg_alloc + disposal == S_total`.
    let mut running_alloc = 0i128;
    let mut running_sell = 0i128;
    let mut p_dot_supply = 0i128;
    let mut effective_supply_per_good = Vec::with_capacity(k_goods);

    for k in 0..k_goods {
        running_alloc = checked_add(running_alloc, alloc_diff[k])?;
        running_sell = checked_add(running_sell, sell_supply_diff[k])?;
        let supply_k = i128::from(external_supply[k])
            .checked_add(running_sell)
            .and_then(|s| s.checked_add(i128::from(y_star)))
            .ok_or(ClearingError::ArithmeticOutOfBounds)?;
        if supply_k < 0 {
            return Err(ClearingError::MarketClearingMismatch {
                good: k,
                allocated: running_alloc,
                supply: supply_k,
            });
        }
        let lhs = running_alloc
            .checked_add(i128::from(cert.free_disposal[k]))
            .ok_or(ClearingError::ArithmeticOutOfBounds)?;
        if lhs != supply_k {
            return Err(ClearingError::MarketClearingMismatch {
                good: k,
                allocated: lhs,
                supply: supply_k,
            });
        }
        p_dot_supply = p_dot_supply
            .checked_add(
                i128::from(cert.prices[k])
                    .checked_mul(supply_k)
                    .ok_or(ClearingError::ArithmeticOutOfBounds)?,
            )
            .ok_or(ClearingError::ArithmeticOutOfBounds)?;
        effective_supply_per_good.push(supply_k);
    }

    // 5. Global strong-duality / Lyapunov identity check: `sum_o u_o(z_o) == <p*, S_total> + sum_o f_o(p*)`.
    let lyapunov_dual_potential = p_dot_supply
        .checked_add(total_dual_surplus)
        .ok_or(ClearingError::ArithmeticOutOfBounds)?;
    if total_primal_welfare != lyapunov_dual_potential {
        return Err(ClearingError::StrongDualityGap);
    }

    // 6. Optional O(M) canonical least-clearing-price check for 1-good books: `p* - 1` must not
    // clear. Demand is non-increasing and supply non-decreasing in price, so `p* - 1` fails to
    // clear exactly when strict demand there exceeds the LARGEST supply available there. A venue
    // facility makes supply elastic: at `p* - 1` it offers `+max_sets` when `p* - 1 >= R_s` and
    // withdraws `max_sets` (merging) when `p* - 1 < R_s`, independently of the certified `y*`.
    if enforce_least_single_good_price && k_goods == 1 && cert.prices[0] > 0 {
        let prev_p = i128::from(cert.prices[0] - 1);
        let mut strict_demand_at_prev = 0i128;
        for order in orders {
            let (z_strict, _) = order.subgradient_demand_interval(prev_p);
            strict_demand_at_prev = checked_add(strict_demand_at_prev, i128::from(z_strict))?;
        }
        let inelastic_supply = effective_supply_per_good[0] - i128::from(y_star);
        let max_supply_at_prev = match facility {
            None => inelastic_supply,
            Some(fac) => {
                let max_y = i128::from(fac.max_sets);
                if prev_p >= i128::from(fac.set_price) {
                    checked_add(inelastic_supply, max_y)?
                } else {
                    inelastic_supply - max_y
                }
            }
        };
        if strict_demand_at_prev <= max_supply_at_prev {
            return Err(ClearingError::NotLeastClearingPrice);
        }
    }

    Ok(VerifiedEquilibrium {
        total_primal_welfare,
        lyapunov_dual_potential,
        effective_supply_per_good,
        net_basket_trades,
    })
}

// ---------------------------------------------------------------------------
// Canonical Least-Prefix Price Witness (`O(K)` uniqueness check for every `K`)
// ---------------------------------------------------------------------------

/// One tight residual arc of the prefix network on nodes `0..=K`, where node `j` carries the
/// cumulative price `Phi_j = p_0 + ... + p_{j-1}` (`Phi_0 = 0`).
///
/// Equilibrium prices of a multi-good book are generally not unique and, because interval
/// baskets are complements, have no componentwise-least vector. In prefix coordinates the
/// equilibrium price set is cut out by difference constraints `Phi_u - Phi_v <= c(u, v)`, one per
/// residual arc of any equilibrium allocation, so it is a lattice with a unique least element:
/// the price vector whose EVERY prefix sum is simultaneously minimal. For `K = 1` this is the
/// least clearing price.
///
/// Each variant names an arc `tail -> head` whose constraint holds with equality at the certified
/// prices, so `Phi_head` cannot be lowered while `Phi_tail` stays put.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TightArc {
    /// `good -> good + 1`: `p_good == 0`, and prices are non-negative.
    ZeroPrice { good: usize },
    /// `good + 1 -> good`: positive free disposal on `good` pins `p_good == 0`.
    Disposal { good: usize },
    /// `l -> r + 1`: the order holds fewer lots than it would accept at its basket price
    /// (`z < z_max`), so a lower basket price would make it demand strictly more.
    OrderExpand { order_index: usize },
    /// `r + 1 -> l`: the order holds lots it is only indifferent to (`z > z_min`), so a higher
    /// basket price would make it release them.
    OrderRelease { order_index: usize },
    /// `0 -> K`: the venue is not at its merge bound (`y > -max_sets`) and the complete-set
    /// price equals `set_price`, so a lower complete-set price would make it merge more.
    VenueMerge,
}

/// Check in `O(K)` arc inspections that `cert.prices` is the canonical least-prefix equilibrium
/// price vector: `witness` must list `K` tight arcs, each leaving a node already reached from
/// node `0` and entering a new node.
///
/// Precondition: `cert` was accepted by [`verify_walrasian_certificate`] for the same inputs.
/// Soundness: any other equilibrium price vector `p'` supports the same allocation (equilibrium
/// prices and allocations form a product set), hence satisfies every residual-arc constraint of
/// this allocation; summing them along the tight path `0 -> v` gives `Phi'_v >= Phi_v`.
pub fn verify_least_prefix_witness(
    k_goods: usize,
    orders: &[UnimodularOrder],
    facility: Option<VenueSetFacility>,
    cert: &WalrasianCertificate,
    witness: &[TightArc],
) -> Result<(), ClearingError> {
    if k_goods == 0
        || cert.prices.len() != k_goods
        || cert.free_disposal.len() != k_goods
        || cert.lot_allocations.len() != orders.len()
    {
        return Err(ClearingError::InvalidDimensions);
    }
    if witness.len() != k_goods {
        return Err(ClearingError::NotLeastClearingPrice);
    }
    let mut price_prefix = vec![0i128; k_goods + 1];
    for k in 0..k_goods {
        price_prefix[k + 1] = checked_add(price_prefix[k], i128::from(cert.prices[k]))?;
    }
    let order_arc = |order_index: usize| -> Result<(usize, usize, u64, (u64, u64)), ClearingError> {
        let order = orders
            .get(order_index)
            .ok_or(ClearingError::NotLeastClearingPrice)?;
        let (l, r) = order.basket.span(k_goods)?;
        let basket_price = price_prefix[r + 1] - price_prefix[l];
        Ok((
            l,
            r + 1,
            cert.lot_allocations[order_index],
            order.subgradient_demand_interval(basket_price),
        ))
    };

    let mut reached = vec![false; k_goods + 1];
    reached[0] = true;
    for arc in witness {
        let (tail, head, tight) = match *arc {
            TightArc::ZeroPrice { good } => {
                if good >= k_goods {
                    return Err(ClearingError::NotLeastClearingPrice);
                }
                (good, good + 1, cert.prices[good] == 0)
            }
            TightArc::Disposal { good } => {
                if good >= k_goods {
                    return Err(ClearingError::NotLeastClearingPrice);
                }
                (
                    good + 1,
                    good,
                    cert.free_disposal[good] > 0 && cert.prices[good] == 0,
                )
            }
            TightArc::OrderExpand { order_index } => {
                let (lo, hi, z, (_, z_max)) = order_arc(order_index)?;
                (lo, hi, z < z_max)
            }
            TightArc::OrderRelease { order_index } => {
                let (lo, hi, z, (z_min, _)) = order_arc(order_index)?;
                (hi, lo, z > z_min)
            }
            TightArc::VenueMerge => {
                let fac = facility.ok_or(ClearingError::NotLeastClearingPrice)?;
                (
                    0,
                    k_goods,
                    i128::from(cert.venue_minted_sets) > -i128::from(fac.max_sets)
                        && price_prefix[k_goods] == i128::from(fac.set_price),
                )
            }
        };
        if !tight || !reached[tail] || reached[head] {
            return Err(ClearingError::NotLeastClearingPrice);
        }
        reached[head] = true;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signed_columns_are_deduplicated_without_negating_i64_min() {
        let columns = [vec![-1, i64::MIN], vec![1, i64::MIN]];
        assert!(matches!(
            check_demand_type_unimodular(2, &columns, false),
            Ok(UnimodularityReport::NonUnimodular { determinant, .. }) if determinant == 1i128 << 64
        ));
        assert_eq!(
            check_demand_type_unimodular(2, &[vec![-1, 2], vec![1, -2]], false),
            Ok(UnimodularityReport::Unimodular { bases_checked: 0 })
        );
    }

    #[test]
    fn baldwin_klemperer_ann_bo_det2_counterexample_vs_maximal_interval_baskets() {
        // 1. Ann/Bo K=2 counterexample (Lean `ann_bo_not_tu`):
        // Ann's either-or normal `(1, -1)` + Bo's complete-set normal `(1, 1)` has `det = 2`!
        let ann_either_or = vec![1i64, -1];
        let bo_complete_set = vec![1i64, 1];
        let rep = check_demand_type_unimodular(2, &[ann_either_or, bo_complete_set], true).unwrap();
        match rep {
            UnimodularityReport::NonUnimodular {
                determinant,
                unreachable_interior_points,
                ..
            } => {
                assert_eq!(determinant.abs(), 2);
                assert_eq!(unreachable_interior_points, 1);
            }
            _ => panic!("expected det = +-2 non-unimodular detection"),
        }

        // 2. All consecutive interval baskets on K = 4 outcomes (`4 * 5 / 2 = 10` primitive vectors):
        // Maximal unimodular demand type — EVERY 4x4 subset has `det in {-1, 0, +1}`!
        let k = 4;
        let mut baskets = Vec::new();
        let mut vectors = Vec::new();
        for l in 0..k {
            for r in l..k {
                let b = if l == r {
                    BasketShape::SingleGood(l)
                } else if l == 0 && r == k - 1 {
                    BasketShape::CompleteSet
                } else {
                    BasketShape::IntervalBasket { start: l, end: r }
                };
                baskets.push(b);
                vectors.push(b.indicator_vector(k).unwrap());
            }
        }
        assert_eq!(vectors.len(), 10);
        let uni = check_demand_type_unimodular(k, &vectors, true).unwrap();
        assert_eq!(uni, UnimodularityReport::Unimodular { bases_checked: 210 });
        assert_eq!(
            transform_baskets_to_network_edges(k, &baskets)
                .unwrap()
                .len(),
            10
        );
    }

    #[test]
    fn legendre_fenchel_certificate_accepts_equilibrium_and_rejects_corrupt_solver_tampering() {
        // K = 3 consecutive time/strike goods coupled with complete-set minting at R_s = 100.
        let k = 3;
        let orders = vec![
            // Buyer 0 bids 70 for interval 0..=1 (`p_0 + p_1 = 35 + 35 = 70`, marginal; filled 3 of 5).
            UnimodularOrder::limit(
                BasketShape::IntervalBasket { start: 0, end: 1 },
                OrderSide::Buy,
                70,
                5,
            )
            .unwrap(),
            // Buyer 1 bids 40 for SingleGood(2) (`p_2 = 30 < 40`, strictly in-the-money; must get all 2!).
            UnimodularOrder::limit(BasketShape::SingleGood(2), OrderSide::Buy, 40, 2).unwrap(),
            // Seller 2 asks 25 for SingleGood(2), bringing 1 lot (`p_2 = 30 > 25`; retains 0, sells 1!).
            UnimodularOrder::limit(BasketShape::SingleGood(2), OrderSide::Sell, 25, 1).unwrap(),
            // Buyer 3 bids 60 for interval 1..=2 (`p_1 + p_2 = 65 > 60`, out-of-the-money; gets 0!).
            UnimodularOrder::limit(
                BasketShape::IntervalBasket { start: 1, end: 2 },
                OrderSide::Buy,
                60,
                4,
            )
            .unwrap(),
            // Buyer 4 bids 35 for SingleGood(2) (`p_2 = 30 < 35`; gets all 2! Total good-2 demand = 4 = 1 seller + 3 minted!).
            UnimodularOrder::limit(BasketShape::SingleGood(2), OrderSide::Buy, 35, 2).unwrap(),
        ];
        // At `p* = [35, 35, 30]` (`sum = 100 = R_s`) and `y* = +3` minted complete sets:
        // Supply = [0, 0, 1] (from Seller 2) + [3, 3, 3] (minted) = [3, 3, 4].
        // Allocations: Buyer 0 gets 3 of [0..=1] -> [3, 3, 0]; Buyer 1 gets 2 of [2]; Seller 2 retains 0;
        // Buyer 3 gets 0; Buyer 4 gets 2 of [2] -> total allocated = [3, 3, 4] == Supply!
        let prices = vec![35, 35, 30];
        let dual_witnesses: Vec<DualOrderWitness> = orders
            .iter()
            .map(|o| DualOrderWitness {
                indirect_utility: o.evaluate_at_prices(&prices).unwrap().0,
            })
            .collect();

        let valid_cert = WalrasianCertificate {
            prices: prices.clone(),
            lot_allocations: vec![3, 2, 0, 0, 2],
            dual_witnesses,
            venue_minted_sets: 3,
            free_disposal: vec![0, 0, 0],
        };
        let facility = Some(VenueSetFacility {
            set_price: 100,
            max_sets: 10,
        });
        let summary =
            verify_walrasian_certificate(k, &orders, &[0, 0, 0], facility, &valid_cert, false)
                .unwrap();
        assert_eq!(summary.effective_supply_per_good, vec![3, 3, 4]);
        assert_eq!(summary.net_basket_trades, vec![3, 2, -1, 0, 2]);
        assert_eq!(
            summary.total_primal_welfare,
            evaluate_lyapunov_potential(k, &prices, &orders, &[0, 0, 0], 3).unwrap()
        );

        // Tamper 1: Corrupt solver under-fills in-the-money Buyer 1 (`2 -> 1`) and gives lot to OTM Buyer 3!
        let mut bad_fill = valid_cert.clone();
        bad_fill.lot_allocations = vec![3, 1, 0, 1, 2];
        assert!(matches!(
            verify_walrasian_certificate(k, &orders, &[0, 0, 0], facility, &bad_fill, false),
            Err(ClearingError::SuboptimalOrderFill { .. })
        ));

        // Tamper 2: Corrupt solver lies about Buyer 1's dual witness `f_1` to match the under-fill!
        let mut bad_dual = bad_fill;
        bad_dual.dual_witnesses[1].indirect_utility = 10;
        assert!(matches!(
            verify_walrasian_certificate(k, &orders, &[0, 0, 0], facility, &bad_dual, false),
            Err(ClearingError::DualWitnessMismatch { order_index: 1, .. })
        ));

        // Tamper 3: Corrupt solver claims positive free disposal at a positive price `p_0 = 35 > 0`!
        let mut bad_disposal = valid_cert;
        bad_disposal.lot_allocations[0] = 2;
        bad_disposal.free_disposal[0] = 1;
        bad_disposal.free_disposal[1] = 1;
        assert_eq!(
            verify_walrasian_certificate(k, &orders, &[0, 0, 0], facility, &bad_disposal, false),
            Err(ClearingError::ComplementarySlacknessViolation { good: 0 })
        );
    }

    #[test]
    fn concave_multitier_least_clearing_price_and_venue_arbitrage_checks() {
        // Non-concave tier ordering must be rejected.
        assert_eq!(
            UnimodularOrder::concave(
                BasketShape::SingleGood(0),
                OrderSide::Buy,
                vec![
                    ValuationTier { limit_price: 40, lots: 2 },
                    ValuationTier { limit_price: 50, lots: 2 },
                ],
            ),
            Err(ClearingError::NonConcaveValuation)
        );

        // Single-good concave book: Buyer bids 100 for 2 lots, 60 for 3 lots; Seller asks 20 for 2 lots.
        // External supply = 0 -> Total supply = 2 lots.
        // Any price p* in [60, 100] clears (Buyer takes 2 lots, Seller retains 0).
        // Canonical LEAST clearing price is p* = 60 (`D_>(59) = 5 > 2`), while p* = 80 fails `NotLeastClearingPrice` (`D_>(79) = 2 <= 2`).
        let orders = vec![
            UnimodularOrder::concave(
                BasketShape::SingleGood(0),
                OrderSide::Buy,
                vec![
                    ValuationTier { limit_price: 100, lots: 2 },
                    ValuationTier { limit_price: 60, lots: 3 },
                ],
            )
            .unwrap(),
            UnimodularOrder::limit(BasketShape::SingleGood(0), OrderSide::Sell, 20, 2).unwrap(),
        ];

        let make_cert = |p: i64| {
            let prices = vec![p];
            let duals = orders
                .iter()
                .map(|o| DualOrderWitness {
                    indirect_utility: o.evaluate_at_prices(&prices).unwrap().0,
                })
                .collect();
            WalrasianCertificate {
                prices,
                lot_allocations: vec![2, 0],
                dual_witnesses: duals,
                venue_minted_sets: 0,
                free_disposal: vec![0],
            }
        };

        // p* = 80 is an equilibrium, passes without least-price flag, FAILS with least-price flag!
        let cert80 = make_cert(80);
        assert!(verify_walrasian_certificate(1, &orders, &[0], None, &cert80, false).is_ok());
        assert_eq!(
            verify_walrasian_certificate(1, &orders, &[0], None, &cert80, true),
            Err(ClearingError::NotLeastClearingPrice)
        );
        // p* = 60 passes WITH least-price flag!
        let cert60 = make_cert(60);
        let eq = verify_walrasian_certificate(1, &orders, &[0], None, &cert60, true).unwrap();
        assert_eq!(eq.total_primal_welfare, 200);
        assert_eq!(eq.lyapunov_dual_potential, 200);

        // CompleteSet order + VenueSetFacility arbitrage enforcement:
        // K = 2, Buyer bids 120 for CompleteSet (1 lot), facility has R_s = 100, max_sets = 5.
        let cs_orders = vec![
            UnimodularOrder::limit(BasketShape::CompleteSet, OrderSide::Buy, 120, 1).unwrap(),
        ];
        // At prices = [55, 55] (sum = 110 != 100) and interior y* = 1 (< max_sets = 5):
        // Facility left arbitrage on the table -> MUST reject with VenueFacilityViolation!
        let bad_fac_cert = WalrasianCertificate {
            prices: vec![55, 55],
            lot_allocations: vec![1],
            dual_witnesses: vec![DualOrderWitness { indirect_utility: 10 }],
            venue_minted_sets: 1,
            free_disposal: vec![0, 0],
        };
        assert_eq!(
            verify_walrasian_certificate(
                2,
                &cs_orders,
                &[0, 0],
                Some(VenueSetFacility { set_price: 100, max_sets: 5 }),
                &bad_fac_cert,
                false,
            ),
            Err(ClearingError::VenueFacilityViolation)
        );
        // At prices = [50, 50] (sum = 100 == R_s) and y* = 1: accepted!
        let good_fac_cert = WalrasianCertificate {
            prices: vec![50, 50],
            lot_allocations: vec![1],
            dual_witnesses: vec![DualOrderWitness { indirect_utility: 20 }],
            venue_minted_sets: 1,
            free_disposal: vec![0, 0],
        };
        let res = verify_walrasian_certificate(
            2,
            &cs_orders,
            &[0, 0],
            Some(VenueSetFacility { set_price: 100, max_sets: 5 }),
            &good_fac_cert,
            false,
        )
        .unwrap();
        assert_eq!(res.total_primal_welfare, 120);
        assert_eq!(res.lyapunov_dual_potential, 120);
    }

    #[test]
    fn large_scale_certificate_verification_linear_time() {
        let k = 32usize;
        let prices: Vec<i64> = (0..k).map(|i| 10 + (i as i64 % 7)).collect();
        let mut orders = Vec::with_capacity(4_000);
        let mut allocs = Vec::with_capacity(4_000);
        let mut duals = Vec::with_capacity(4_000);
        let mut supply = vec![0i64; k];

        for idx in 0..4_000usize {
            let l = idx % k;
            let r = (l + (idx % 5)).min(k - 1);
            let basket = if idx % 17 == 0 {
                BasketShape::CompleteSet
            } else if l == r {
                BasketShape::SingleGood(l)
            } else {
                BasketShape::IntervalBasket { start: l, end: r }
            };
            let (bl, br) = basket.span(k).unwrap();
            let bp: i64 = prices[bl..=br].iter().sum();
            let (limit, z) = match idx % 3 {
                0 => (bp + 5, 2u64), // strictly ITM
                1 => (bp, 1u64),     // marginal
                _ => ((bp - 5).max(0), 0u64), // OTM
            };
            let order = UnimodularOrder::limit(basket, OrderSide::Buy, limit, 2).unwrap();
            let fo = order.evaluate_at_prices(&prices).unwrap().0;
            for g in bl..=br {
                supply[g] += z as i64;
            }
            orders.push(order);
            allocs.push(z);
            duals.push(DualOrderWitness { indirect_utility: fo });
        }

        let cert = WalrasianCertificate {
            prices,
            lot_allocations: allocs,
            dual_witnesses: duals,
            venue_minted_sets: 0,
            free_disposal: vec![0; k],
        };
        let verified = verify_walrasian_certificate(k, &orders, &supply, None, &cert, false).unwrap();
        assert_eq!(verified.total_primal_welfare, verified.lyapunov_dual_potential);
    }
}
