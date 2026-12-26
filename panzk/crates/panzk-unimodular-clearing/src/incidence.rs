// SPDX-License-Identifier: AGPL-3.0-or-later
//! Directed network-incidence root systems (`e_i - e_j` spreads + single goods + complete sets +
//! intervals), multi-tier piecewise-concave `ValuationTier` orders, and exact rational `RatPrice`
//! weak-duality & Walrasian equilibrium certification, matching Lean `PanZk.Zkvm.DarkLadderVenue`
//! (`RootIncidenceLeg`, `RatPrice`, `incidence_weak_duality_rat`, `root_system_spreads_tu`) and
//! `PanZk.Bushel.UnimodularClearing`.

use crate::ClearingError;
use crate::unimodular::{
    OrderSide, UnimodularityReport, ValuationTier, check_demand_type_unimodular, exact_integer_det,
};

/// Demand leg in the directed network-incidence root system (`A_n` spreads `e_i - e_j` combined
/// with single-good, complete-set, and consecutive-interval legs).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RootIncidenceLeg {
    /// Single outcome / good `+e_k`.
    SingleGood(usize),
    /// Complete set `(1, 1, ..., 1)` across all `K` goods.
    CompleteSet,
    /// Consecutive interval `start..=end` (`0 <= start <= end < K`).
    Interval { start: usize, end: usize },
    /// Directed swap / spread leg `+e_{receive_good} - e_{deliver_good}` (`receive != deliver`).
    Spread {
        receive_good: usize,
        deliver_good: usize,
    },
}

impl RootIncidenceLeg {
    /// Validate indices against `k_goods`.
    pub fn validate(self, k_goods: usize) -> Result<(), ClearingError> {
        if k_goods == 0 {
            return Err(ClearingError::InvalidDimensions);
        }
        match self {
            Self::SingleGood(k) => {
                if k >= k_goods {
                    return Err(ClearingError::InvalidBasketRange);
                }
            }
            Self::CompleteSet => {}
            Self::Interval { start, end } => {
                if start > end || end >= k_goods {
                    return Err(ClearingError::InvalidBasketRange);
                }
            }
            Self::Spread {
                receive_good,
                deliver_good,
            } => {
                if receive_good >= k_goods
                    || deliver_good >= k_goods
                    || receive_good == deliver_good
                {
                    return Err(ClearingError::InvalidBasketRange);
                }
            }
        }
        Ok(())
    }

    /// True iff this leg is a pure directed network-incidence column (`+e_i` or `+e_i - e_j`),
    /// which always forms a Totally Unimodular matrix (`network_incidence_det_tu`).
    pub const fn is_pure_network_incidence(self) -> bool {
        matches!(self, Self::SingleGood(_) | Self::Spread { .. })
    }

    /// Expand this leg into its signed demand vector in `Z^K`.
    pub fn demand_vector(self, k_goods: usize) -> Result<Vec<i64>, ClearingError> {
        self.validate(k_goods)?;
        let mut v = vec![0i64; k_goods];
        match self {
            Self::SingleGood(k) => v[k] = 1,
            Self::CompleteSet => v.fill(1),
            Self::Interval { start, end } => {
                for item in &mut v[start..=end] {
                    *item = 1;
                }
            }
            Self::Spread {
                receive_good,
                deliver_good,
            } => {
                v[receive_good] = 1;
                v[deliver_good] = -1;
            }
        }
        Ok(v)
    }
}

/// Multi-tier piecewise-concave order over any [`RootIncidenceLeg`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IncidenceOrder {
    pub leg: RootIncidenceLeg,
    pub side: OrderSide,
    tiers: Vec<ValuationTier>,
    total_lots: u64,
}

impl IncidenceOrder {
    /// Construct a single-tier order. Non-spread legs require `limit_price >= 0`; spread legs
    /// allow signed limit prices (willingness to pay/receive for swapping `deliver_good` -> `receive_good`).
    pub fn limit(
        leg: RootIncidenceLeg,
        side: OrderSide,
        limit_price: i64,
        lots: u64,
    ) -> Result<Self, ClearingError> {
        if !matches!(leg, RootIncidenceLeg::Spread { .. }) && limit_price < 0 {
            return Err(ClearingError::ArithmeticOutOfBounds);
        }
        let tiers = if lots == 0 {
            Vec::new()
        } else {
            vec![ValuationTier { limit_price, lots }]
        };
        Ok(Self {
            leg,
            side,
            tiers,
            total_lots: lots,
        })
    }

    /// Construct a multi-tier piecewise-linear concave order (`tiers` must have non-increasing
    /// `limit_price` values and positive `lots`).
    pub fn concave(
        leg: RootIncidenceLeg,
        side: OrderSide,
        tiers: Vec<ValuationTier>,
    ) -> Result<Self, ClearingError> {
        let mut total_lots = 0u64;
        let mut prev_price: Option<i64> = None;
        for t in &tiers {
            if t.lots == 0 {
                return Err(ClearingError::InvalidDimensions);
            }
            if !matches!(leg, RootIncidenceLeg::Spread { .. }) && t.limit_price < 0 {
                return Err(ClearingError::ArithmeticOutOfBounds);
            }
            if let Some(prev) = prev_price {
                if t.limit_price > prev {
                    return Err(ClearingError::NonConcaveValuation);
                }
            }
            prev_price = Some(t.limit_price);
            total_lots = total_lots
                .checked_add(t.lots)
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
        }
        Ok(Self {
            leg,
            side,
            tiers,
            total_lots,
        })
    }

    pub fn tiers(&self) -> &[ValuationTier] {
        &self.tiers
    }

    pub fn total_lots(&self) -> u64 {
        self.total_lots
    }

    /// Exact piecewise-linear concave utility `u(z)` for `0 <= z <= total_lots`.
    pub fn utility(&self, z: u64) -> Result<i128, ClearingError> {
        if z > self.total_lots {
            return Err(ClearingError::AllocationExceedsCapacity { order_index: 0 });
        }
        let mut rem = z;
        let mut acc = 0i128;
        for t in &self.tiers {
            if rem == 0 {
                break;
            }
            let take = rem.min(t.lots);
            acc = acc
                .checked_add(i128::from(t.limit_price) * i128::from(take))
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
            rem -= take;
        }
        Ok(acc)
    }

    /// Exact scaled indirect utility `max_{0 <= z <= total_lots} (denom * u(z) - leg_quote_num * z)`,
    /// matching Lean `DarkLadderVenue.scaledIndirectUtility`.
    pub fn scaled_indirect_utility(
        &self,
        leg_quote_num: i128,
        denom: i128,
    ) -> Result<i128, ClearingError> {
        if denom <= 0 {
            return Err(ClearingError::InvalidDimensions);
        }
        let mut acc = 0i128;
        for t in &self.tiers {
            let scaled_margin = denom
                .checked_mul(i128::from(t.limit_price))
                .and_then(|v| v.checked_sub(leg_quote_num))
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
            if scaled_margin > 0 {
                acc = acc
                    .checked_add(
                        scaled_margin
                            .checked_mul(i128::from(t.lots))
                            .ok_or(ClearingError::ArithmeticOutOfBounds)?,
                    )
                    .ok_or(ClearingError::ArithmeticOutOfBounds)?;
            }
        }
        Ok(acc)
    }

    /// Optimal demand interval `[z_lo, z_hi]` achieving `scaled_indirect_utility`:
    /// strictly profitable tiers (`denom * limit > leg_quote_num`) are forced full;
    /// indifferent tiers (`denom * limit == leg_quote_num`) may be split anywhere in `[z_lo, z_hi]`.
    pub fn demand_interval(
        &self,
        leg_quote_num: i128,
        denom: i128,
    ) -> Result<(u64, u64), ClearingError> {
        if denom <= 0 {
            return Err(ClearingError::InvalidDimensions);
        }
        let mut z_lo = 0u64;
        let mut z_hi = 0u64;
        for t in &self.tiers {
            let scaled_limit = denom
                .checked_mul(i128::from(t.limit_price))
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
            if scaled_limit > leg_quote_num {
                z_lo += t.lots;
                z_hi += t.lots;
            } else if scaled_limit == leg_quote_num {
                z_hi += t.lots;
            }
        }
        Ok((z_lo, z_hi))
    }
}

/// Exact rational price vector `p_k = num[k] / denom` (`denom > 0`, `0` floats),
/// matching Lean `DarkLadderVenue.RatPrice`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RatPrice {
    pub num: Vec<i64>,
    pub denom: u64,
}

impl RatPrice {
    pub fn new(num: Vec<i64>, denom: u64) -> Result<Self, ClearingError> {
        if denom == 0 || num.is_empty() {
            return Err(ClearingError::InvalidDimensions);
        }
        Ok(Self { num, denom })
    }

    pub fn from_integer(prices: Vec<i64>) -> Result<Self, ClearingError> {
        Self::new(prices, 1)
    }

    /// True iff every price is non-negative and `sum_k num[k] == price_scale * denom`.
    pub fn simplex_valid(&self, price_scale: u64) -> bool {
        if self.denom == 0 || self.num.is_empty() {
            return false;
        }
        if self.num.iter().any(|&p| p < 0) {
            return false;
        }
        let sum: u128 = self.num.iter().map(|&p| p as u128).sum();
        sum == u128::from(price_scale) * u128::from(self.denom)
    }

    /// Exact numerator `<num, demand_vector(leg)>` (rational leg price is `leg_quote_num / denom`).
    pub fn leg_quote_num(&self, leg: RootIncidenceLeg) -> Result<i128, ClearingError> {
        let k = self.num.len();
        leg.validate(k)?;
        match leg {
            RootIncidenceLeg::SingleGood(i) => Ok(i128::from(self.num[i])),
            RootIncidenceLeg::CompleteSet => Ok(self.num.iter().map(|&p| i128::from(p)).sum()),
            RootIncidenceLeg::Interval { start, end } => Ok(self.num[start..=end]
                .iter()
                .map(|&p| i128::from(p))
                .sum()),
            RootIncidenceLeg::Spread {
                receive_good,
                deliver_good,
            } => Ok(i128::from(self.num[receive_good]) - i128::from(self.num[deliver_good])),
        }
    }
}

/// Goods up to which a family that no structure decides is decided by its determinants.
pub const MAX_DETERMINANT_GOODS: usize = 6;

/// Whether every column has entries in `{-1, 0, 1}`, at most one `+1` and at most one `-1`: the incidence matrix of a directed graph,
/// possibly without a row, which is totally unimodular (Lean `network_incidence_det_tu`). Time linear in the entries.
pub fn is_network_matrix(columns: &[Vec<i64>]) -> bool {
    columns.iter().all(|column| {
        let (mut plus, mut minus) = (0, 0);
        column.iter().all(|&x| {
            plus += usize::from(x == 1);
            minus += usize::from(x == -1);
            (-1..=1).contains(&x) && plus <= 1 && minus <= 1
        })
    })
}

/// Whether the legs, with the single goods beside them, are a totally unimodular family over `k_goods`.
///
/// Decided by structure, in time linear in the entries of the matrix, when
/// - the legs are columns of a network matrix as they are (single goods and spreads, Lean `root_system_spreads_tu`);
/// - they are after each row is taken from the one before it, which is a change of basis of determinant 1 (single goods, intervals and
///   complete sets: the run `l..=r` becomes `+1` at `r` and `-1` at `l - 1`);
/// - a run or a complete set has both goods of a spread. The two columns have determinant 2 on those rows, so the family is not.
///
/// No determinant is computed in the first two cases (`bases_checked: 0`). What is left mixes spreads with runs that have at most one of
/// their goods; up to [`MAX_DETERMINANT_GOODS`] goods its determinants decide, and beyond that it is
/// [`ClearingError::DemandTypeUndecided`].
pub fn check_incidence_tu(
    k_goods: usize,
    legs: &[RootIncidenceLeg],
) -> Result<UnimodularityReport, ClearingError> {
    if k_goods == 0 {
        return Err(ClearingError::InvalidDimensions);
    }
    let columns = legs
        .iter()
        .map(|leg| leg.demand_vector(k_goods))
        .collect::<Result<Vec<_>, _>>()?;
    let differences = || -> Vec<Vec<i64>> {
        let next = |c: &[i64], i: usize| c.get(i + 1).copied().unwrap_or(0);
        columns.iter().map(|c| (0..k_goods).map(|i| c[i] - next(c, i)).collect()).collect()
    };
    if is_network_matrix(&columns) || is_network_matrix(&differences()) {
        return Ok(UnimodularityReport::Unimodular { bases_checked: 0 });
    }

    // Of the runs that begin at a good or before it, the one that reaches furthest.
    let mut furthest: Vec<Option<(usize, usize)>> = vec![None; k_goods];
    for (index, leg) in legs.iter().enumerate() {
        let (start, end) = match *leg {
            RootIncidenceLeg::CompleteSet => (0, k_goods - 1),
            RootIncidenceLeg::Interval { start, end } => (start, end),
            _ => continue,
        };
        furthest[start] = furthest[start].max(Some((end, index)));
    }
    for good in 1..k_goods {
        furthest[good] = furthest[good].max(furthest[good - 1]);
    }
    for (index, leg) in legs.iter().enumerate() {
        let RootIncidenceLeg::Spread { receive_good: a, deliver_good: b } = *leg else { continue };
        let (low, high) = (a.min(b), a.max(b));
        let Some((_, run)) = furthest[low].filter(|(end, _)| *end >= high) else { continue };
        let units = (0..k_goods).filter(|g| *g != a && *g != b).map(|g| {
            let mut unit = vec![0i64; k_goods];
            unit[g] = 1;
            unit
        });
        let column_vectors: Vec<Vec<i64>> =
            [columns[run].clone(), columns[index].clone()].into_iter().chain(units).collect();
        let rows: Vec<Vec<i128>> =
            (0..k_goods).map(|g| column_vectors.iter().map(|c| i128::from(c[g])).collect()).collect();
        let determinant = exact_integer_det(&rows)?;
        return Ok(UnimodularityReport::NonUnimodular {
            column_vectors,
            determinant,
            unreachable_interior_points: determinant.unsigned_abs() - 1,
        });
    }
    if k_goods > MAX_DETERMINANT_GOODS {
        return Err(ClearingError::DemandTypeUndecided { goods: k_goods });
    }
    check_demand_type_unimodular(k_goods, &columns, true)
}

/// Rational primal-dual clearing certificate over directed network-incidence orders.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IncidenceRatCertificate {
    pub k_goods: usize,
    pub price_scale: u64,
    pub rat_price: RatPrice,
    pub allocations: Vec<u64>,
    pub complete_sets_minted: u64,
    pub primal_surplus_scaled: i128,
    pub dual_bound_scaled: i128,
    pub duality_gap_scaled: i128,
}

/// Verified outcome of [`verify_incidence_rat_certificate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IncidenceRatVerdict {
    pub primal_surplus_scaled: i128,
    pub dual_bound_scaled: i128,
    pub duality_gap_scaled: i128,
    pub is_exact_walrasian: bool,
}

/// Compute net good demands `net[k] = sum_o net_z_o * v_o[k]` for an allocation vector.
pub fn compute_net_good_demands(
    k_goods: usize,
    orders: &[IncidenceOrder],
    allocations: &[u64],
) -> Result<Vec<i128>, ClearingError> {
    if k_goods == 0 || orders.len() != allocations.len() {
        return Err(ClearingError::InvalidDimensions);
    }
    let mut net = vec![0i128; k_goods];
    for (order_index, (o, &z)) in orders.iter().zip(allocations).enumerate() {
        if z > o.total_lots() {
            return Err(ClearingError::AllocationExceedsCapacity { order_index });
        }
        o.leg.validate(k_goods)?;
        let net_z: i128 = match o.side {
            OrderSide::Buy => i128::from(z),
            OrderSide::Sell => i128::from(z) - i128::from(o.total_lots()),
        };
        match o.leg {
            RootIncidenceLeg::SingleGood(i) => {
                net[i] = net[i]
                    .checked_add(net_z)
                    .ok_or(ClearingError::ArithmeticOutOfBounds)?;
            }
            RootIncidenceLeg::CompleteSet => {
                for cell in &mut net {
                    *cell = cell
                        .checked_add(net_z)
                        .ok_or(ClearingError::ArithmeticOutOfBounds)?;
                }
            }
            RootIncidenceLeg::Interval { start, end } => {
                for cell in &mut net[start..=end] {
                    *cell = cell
                        .checked_add(net_z)
                        .ok_or(ClearingError::ArithmeticOutOfBounds)?;
                }
            }
            RootIncidenceLeg::Spread {
                receive_good,
                deliver_good,
            } => {
                net[receive_good] = net[receive_good]
                    .checked_add(net_z)
                    .ok_or(ClearingError::ArithmeticOutOfBounds)?;
                net[deliver_good] = net[deliver_good]
                    .checked_sub(net_z)
                    .ok_or(ClearingError::ArithmeticOutOfBounds)?;
            }
        }
    }
    Ok(net)
}

/// Evaluate exact scaled dual Lyapunov objective `L_denom(rat_price)` for a simplex rational price.
pub fn evaluate_incidence_dual(
    orders: &[IncidenceOrder],
    rat_price: &RatPrice,
) -> Result<i128, ClearingError> {
    let denom = i128::from(rat_price.denom);
    let mut dual = 0i128;
    for o in orders {
        let q = rat_price.leg_quote_num(o.leg)?;
        let ind = o.scaled_indirect_utility(q, denom)?;
        dual = dual
            .checked_add(ind)
            .ok_or(ClearingError::ArithmeticOutOfBounds)?;
        if o.side == OrderSide::Sell {
            let supply_val = i128::from(o.total_lots())
                .checked_mul(q)
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
            dual = dual
                .checked_add(supply_val)
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
        }
    }
    Ok(dual)
}

/// Verify an [`IncidenceRatCertificate`] in `O(M * T + K)` exact integer arithmetic:
/// - checks simplex validity of `rat_price` (`sum(num) == price_scale * denom`, `num >= 0`);
/// - checks allocation bounds and material balance (`net_demand[k] <= complete_sets_minted` for all `k`);
/// - computes exact `primal_surplus_scaled` and `dual_bound_scaled`, verifying
///   `primal_surplus_scaled <= dual_bound_scaled` (`incidence_weak_duality_rat`) and exact witness fields.
pub fn verify_incidence_rat_certificate(
    orders: &[IncidenceOrder],
    cert: &IncidenceRatCertificate,
) -> Result<IncidenceRatVerdict, ClearingError> {
    if cert.k_goods == 0
        || cert.rat_price.num.len() != cert.k_goods
        || cert.allocations.len() != orders.len()
    {
        return Err(ClearingError::InvalidDimensions);
    }
    if !cert.rat_price.simplex_valid(cert.price_scale) {
        return Err(ClearingError::VenueFacilityViolation);
    }

    let net = compute_net_good_demands(cert.k_goods, orders, &cert.allocations)?;
    let sets_i = i128::from(cert.complete_sets_minted);
    for (good, &allocated) in net.iter().enumerate() {
        if allocated > sets_i {
            return Err(ClearingError::MarketClearingMismatch {
                good,
                allocated,
                supply: sets_i,
            });
        }
    }

    let denom = i128::from(cert.rat_price.denom);
    let mut util_sum = 0i128;
    for (o, &z) in orders.iter().zip(&cert.allocations) {
        util_sum = util_sum
            .checked_add(o.utility(z)?)
            .ok_or(ClearingError::ArithmeticOutOfBounds)?;
    }
    let set_cost = i128::from(cert.complete_sets_minted)
        .checked_mul(i128::from(cert.price_scale))
        .ok_or(ClearingError::ArithmeticOutOfBounds)?;
    let primal_surplus_scaled = denom
        .checked_mul(
            util_sum
                .checked_sub(set_cost)
                .ok_or(ClearingError::ArithmeticOutOfBounds)?,
        )
        .ok_or(ClearingError::ArithmeticOutOfBounds)?;

    let dual_bound_scaled = evaluate_incidence_dual(orders, &cert.rat_price)?;
    if primal_surplus_scaled > dual_bound_scaled {
        return Err(ClearingError::StrongDualityGap);
    }
    let duality_gap_scaled = dual_bound_scaled
        .checked_sub(primal_surplus_scaled)
        .ok_or(ClearingError::ArithmeticOutOfBounds)?;
    if cert.primal_surplus_scaled != primal_surplus_scaled
        || cert.dual_bound_scaled != dual_bound_scaled
        || cert.duality_gap_scaled != duality_gap_scaled
    {
        return Err(ClearingError::StrongDualityGap);
    }

    Ok(IncidenceRatVerdict {
        primal_surplus_scaled,
        dual_bound_scaled,
        duality_gap_scaled,
        is_exact_walrasian: duality_gap_scaled == 0,
    })
}

/// Compute exact primal surplus `sum_o u_o(z_o) - price_scale * max(0, max_k net_k)` (unscaled)
/// and the minimal feasible `complete_sets_minted` for `allocations`.
fn eval_primal(
    k_goods: usize,
    price_scale: u64,
    orders: &[IncidenceOrder],
    allocations: &[u64],
) -> Result<(i128, u64), ClearingError> {
    let net = compute_net_good_demands(k_goods, orders, allocations)?;
    let max_net = net.into_iter().max().unwrap_or(0).max(0);
    let sets = u64::try_from(max_net).map_err(|_| ClearingError::ArithmeticOutOfBounds)?;
    let mut util = 0i128;
    for (o, &z) in orders.iter().zip(allocations) {
        util = util
            .checked_add(o.utility(z)?)
            .ok_or(ClearingError::ArithmeticOutOfBounds)?;
    }
    let cost = i128::from(sets)
        .checked_mul(i128::from(price_scale))
        .ok_or(ClearingError::ArithmeticOutOfBounds)?;
    let surplus = util
        .checked_sub(cost)
        .ok_or(ClearingError::ArithmeticOutOfBounds)?;
    Ok((surplus, sets))
}

fn gcd_usize(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Generate all primitive balanced integer directions `ray ∈ Z^K` with `sum(ray) == 0`
/// induced by nonempty disjoint subsets `(S, T)` of `0..k_goods`:
/// `ray[i] = +|T|/g` for `i ∈ S`, `-|S|/g` for `i ∈ T`, `0` otherwise (`g = gcd(|S|, |T|)`).
/// For `k_goods <= 6`, this enumerates every ridge direction of the `A_{K-1}` / simplex dual fan
/// (e.g., `(+1, -1, 0)`, `(+2, -1, -1)`, `(+1, +1, -2)` for `K = 3`), preventing pairwise stalling.
fn balanced_subset_rays(k_goods: usize) -> Vec<Vec<i64>> {
    let mut rays = Vec::new();
    let full = (1usize << k_goods) - 1;
    for mask_s in 1usize..full {
        let comp = full ^ mask_s;
        let ns = mask_s.count_ones() as usize;
        let mut mask_t = comp;
        while mask_t > 0 {
            let nt = mask_t.count_ones() as usize;
            let g = gcd_usize(ns, nt);
            let up = (nt / g) as i64;
            let dn = (ns / g) as i64;
            let mut ray = vec![0i64; k_goods];
            for (i, cell) in ray.iter_mut().enumerate() {
                if ((mask_s >> i) & 1) == 1 {
                    *cell = up;
                } else if ((mask_t >> i) & 1) == 1 {
                    *cell = -dn;
                }
            }
            rays.push(ray);
            mask_t = (mask_t - 1) & comp;
        }
    }
    rays
}

/// The direction that raises the goods `up` and lowers the goods `down` so that the sum stays.
fn balanced_ray(k_goods: usize, up: &[usize], down: &[usize]) -> Vec<i64> {
    let g = gcd_usize(up.len(), down.len());
    let mut ray = vec![0i64; k_goods];
    up.iter().for_each(|&i| ray[i] = (down.len() / g) as i64);
    down.iter().for_each(|&i| ray[i] = -((up.len() / g) as i64));
    ray
}

/// Directions to try from `price` where all pairs of subsets are too many. There are at most `3 k^2`:
/// - one good against another;
/// - one group against another, where a group is the goods held together by spreads that are indifferent at `price`. A spread between two
///   goods of a group keeps its price, so these leave the ridge `p_1 - p_2 = c` by none of its sides: `(+2, -1, -1)` and the like;
/// - the goods most wanted against those least wanted, by the middle of the subgradient, for every two sizes.
fn ridge_rays(orders: &[IncidenceOrder], price: &RatPrice) -> Result<Vec<Vec<i64>>, ClearingError> {
    let k = price.num.len();
    let mut group: Vec<usize> = (0..k).collect();
    let mut wanted = vec![0i128; k];
    for o in orders {
        let (lo, hi) = o.demand_interval(price.leg_quote_num(o.leg)?, i128::from(price.denom))?;
        let brought = if o.side == OrderSide::Sell { 2 * i128::from(o.total_lots()) } else { 0 };
        let net = i128::from(lo) + i128::from(hi) - brought;
        for (cell, d) in wanted.iter_mut().zip(o.leg.demand_vector(k)?) {
            *cell += net * i128::from(d);
        }
        if let RootIncidenceLeg::Spread { receive_good, deliver_good } = o.leg
            && lo < hi
            && group[receive_good] != group[deliver_good]
        {
            let (from, to) = (group[receive_good], group[deliver_good]);
            group.iter_mut().filter(|g| **g == from).for_each(|g| *g = to);
        }
    }
    let singles: Vec<Vec<usize>> = (0..k).map(|i| vec![i]).collect();
    let groups: Vec<Vec<usize>> = (0..k)
        .map(|g| (0..k).filter(|&i| group[i] == g).collect::<Vec<_>>())
        .filter(|members| !members.is_empty())
        .collect();
    let mut rays = Vec::new();
    for family in [&singles, &groups] {
        for (i, up) in family.iter().enumerate() {
            for (j, down) in family.iter().enumerate() {
                if i != j {
                    rays.push(balanced_ray(k, up, down));
                }
            }
        }
        if groups.len() == k {
            break;
        }
    }
    let mut order: Vec<usize> = (0..k).collect();
    order.sort_by_key(|&i| std::cmp::Reverse(wanted[i]));
    for up in 1..k {
        for down in 1..=k - up {
            if up + down > 2 {
                rays.push(balanced_ray(k, &order[..up], &order[k - down..]));
            }
        }
    }
    Ok(rays)
}

/// Lower the convex piecewise-linear dual `L_denom(num)` over `{ num >= 0 : sum(num) = price_scale * denom }` from `start`, or from equal
/// prices, by the steepest of a set of balanced directions, with steps `2^p, .., 2, 1`: all pairs of disjoint subsets up to six goods,
/// plus single-coordinate balancing for intervals, and [`ridge_rays`] beyond. The result is a
/// dual bound. These directions need not find every mixed-book minimum.
fn minimize_dual_simplex(
    k_goods: usize,
    price_scale: u64,
    orders: &[IncidenceOrder],
    denom: u64,
    start: Option<Vec<i64>>,
) -> Result<(RatPrice, i128), ClearingError> {
    let total = simplex_total(price_scale, denom)?;
    let num = start.unwrap_or_else(|| {
        let (base, rem) = (total / k_goods as i64, (total % k_goods as i64) as usize);
        (0..k_goods).map(|i| base + i64::from(i < rem)).collect()
    });
    let mut cur_price = RatPrice::new(num, denom)?;
    let mut cur_val = evaluate_incidence_dual(orders, &cur_price)?;
    let every_ray = (k_goods <= 6).then(|| {
        let mut rays = balanced_subset_rays(k_goods);
        if orders.iter().any(|o| matches!(o.leg, RootIncidenceLeg::Interval { .. })) {
            // Interval ridges may need a third magnitude. One good balances unit moves on all others.
            for free in 0..k_goods {
                for mut code in 0..3usize.pow((k_goods - 1) as u32) {
                    let mut ray = vec![0i64; k_goods];
                    let mut sum = 0i64;
                    for (i, x) in ray.iter_mut().enumerate() {
                        if i != free {
                            *x = (code % 3) as i64 - 1;
                            code /= 3;
                            sum += *x;
                        }
                    }
                    if sum.abs() >= 2 {
                        ray[free] = -sum;
                        rays.push(ray);
                    }
                }
            }
        }
        rays
    });

    // The largest power of 2 that is no more than the total, and down to 1.
    let mut step = if total > 0 { 1i64 << total.ilog2() } else { 0 };
    while step >= 1 {
        loop {
            let some_rays;
            let rays = match &every_ray {
                Some(rays) => rays,
                None => {
                    some_rays = ridge_rays(orders, &cur_price)?;
                    &some_rays
                }
            };
            let mut best: Option<(RatPrice, i128)> = None;
            for ray in rays {
                let moved = cur_price.num.iter().zip(ray).map(|(p, r)| {
                    r.checked_mul(step).and_then(|d| p.checked_add(d)).filter(|p| *p >= 0)
                });
                let Some(num) = moved.collect::<Option<Vec<i64>>>() else { continue };
                let price = RatPrice { num, denom };
                let value = evaluate_incidence_dual(orders, &price)?;
                if value < best.as_ref().map_or(cur_val, |b| b.1) {
                    best = Some((price, value));
                }
            }
            let Some(better) = best else { break };
            (cur_price, cur_val) = better;
        }
        step /= 2;
    }
    Ok((cur_price, cur_val))
}

fn simplex_total(price_scale: u64, denom: u64) -> Result<i64, ClearingError> {
    price_scale
        .checked_mul(denom)
        .and_then(|t| i64::try_from(t).ok())
        .ok_or(ClearingError::ArithmeticOutOfBounds)
}

/// Prices in parts of `denom` that [`supporting_prices`] found.
enum Supporting {
    /// Every order wants what it has at them, and what is left over has no price: the gap is zero.
    Exact(Vec<i64>),
    /// Within one part of such prices in every good, where those themselves are no whole number of parts.
    Near(Vec<i64>),
}

/// Search unions of principal order ideals depth first. Equal-sized ideals can have different
/// overlaps with the next one, so only identical unions can share a search state.
fn rising_ideal(k_goods: usize, together: &[Vec<usize>], missing: usize) -> Option<Vec<bool>> {
    let empty = vec![false; k_goods];
    if missing == 0 {
        return Some(empty);
    }
    let mut pending = vec![(empty, 0)];
    let mut seen = std::collections::BTreeSet::new();
    while let Some((set, size)) = pending.pop() {
        for more in together {
            let extra = more.iter().filter(|&&g| !set[g]).count();
            if extra == 0 || extra > missing - size {
                continue;
            }
            let mut next = set.clone();
            more.iter().for_each(|&g| next[g] = true);
            if size + extra == missing {
                return Some(next);
            }
            if seen.insert(next.clone()) {
                pending.push((next, size + extra));
            }
        }
    }
    None
}

/// Prices that support an allocation of a book of single goods, spreads and complete sets, with `sets` sets minted.
///
/// By complementary slackness the gap is zero exactly when each order is indifferent or better about its last lot, indifferent or worse
/// about its next, and a good that is left over costs nothing. Those bound differences of two prices, with a ground node of price zero for
/// the single goods, so the tightest bounds are shortest paths: they are the potentials of the residual network. The prices that meet them
/// are closed under least and greatest and between `least` and `most`; `min(least + t, most)` goes from one to the other inside them, and
/// at some `t` its sum passes the scale. The parts still missing there are given to a set of goods that the tight bounds allow to rise
/// together. When a zero gap needs prices that are thirds or halves of a part no set fits, and the answer is `Near`; that happens for no
/// `denom` that all of `1..=k_goods` divide, since between two bounds at most `k_goods` prices rise at once.
///
/// `None`: the bounds contradict each other or meet the scale nowhere, or the book has a run of goods.
fn supporting_prices(
    k_goods: usize,
    price_scale: u64,
    orders: &[IncidenceOrder],
    allocations: &[u64],
    sets: u64,
    denom: u64,
) -> Result<Option<Supporting>, ClearingError> {
    let total = i128::from(simplex_total(price_scale, denom)?);
    let ground = k_goods;
    // `bound[u][v]`: the most `p_v - p_u` may be.
    let mut bound: Vec<Vec<Option<i128>>> = vec![vec![None; k_goods + 1]; k_goods + 1];
    let tighten = |cell: &mut Option<i128>, by: i128| *cell = Some(cell.map_or(by, |b| b.min(by)));
    let net = compute_net_good_demands(k_goods, orders, allocations)?;
    for good in 0..k_goods {
        bound[good][good] = Some(0);
        bound[good][ground] = Some(0);
        bound[ground][good] = Some(if net[good] < i128::from(sets) { 0 } else { total });
    }
    bound[ground][ground] = Some(0);
    for (o, &z) in orders.iter().zip(allocations) {
        let (from, to) = match o.leg {
            RootIncidenceLeg::SingleGood(good) => (ground, good),
            RootIncidenceLeg::Spread { receive_good, deliver_good } => (deliver_good, receive_good),
            RootIncidenceLeg::CompleteSet => continue,
            RootIncidenceLeg::Interval { .. } => return Ok(None),
        };
        let mut before = 0u64;
        for t in o.tiers() {
            let limit = i128::from(denom)
                .checked_mul(i128::from(t.limit_price))
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
            if before < z {
                tighten(&mut bound[from][to], limit);
            }
            before += t.lots;
            if z < before {
                tighten(&mut bound[to][from], -limit);
            }
        }
    }
    for via in 0..=k_goods {
        for u in 0..=k_goods {
            let Some(first) = bound[u][via] else { continue };
            for v in 0..=k_goods {
                if let Some(second) = bound[via][v] {
                    let path = first.checked_add(second).ok_or(ClearingError::ArithmeticOutOfBounds)?;
                    tighten(&mut bound[u][v], path);
                }
            }
        }
    }
    if (0..=k_goods).any(|u| bound[u][u] != Some(0)) {
        return Ok(None);
    }
    // Every good is bounded by the ground on both sides from the start.
    let least: Vec<i128> = (0..k_goods).map(|g| -bound[g][ground].unwrap_or(0)).collect();
    let most: Vec<i128> = (0..k_goods).map(|g| bound[ground][g].unwrap_or(total)).collect();
    let at = |t: i128| -> Vec<i128> { least.iter().zip(&most).map(|(l, m)| (l + t).min(*m)).collect() };
    let sum = |t: i128| at(t).into_iter().sum::<i128>();
    if sum(0) > total || sum(total) < total {
        return Ok(None);
    }
    let (mut low, mut high) = (0, total + 1);
    while high - low > 1 {
        let mid = low + (high - low) / 2;
        if sum(mid) <= total { low = mid } else { high = mid }
    }
    let prices = at(low);
    let missing = (total - prices.iter().sum::<i128>()) as usize;

    // Who has to rise with a good for no bound to break. This is transitive, for the bounds are shortest paths.
    let held = |good: usize, by: usize| {
        let price = if by == ground { 0 } else { prices[by] };
        bound[by][good].is_some_and(|most| prices[good] + 1 - price > most)
    };
    let together: Vec<Vec<usize>> = (0..k_goods)
        .filter(|&g| !held(g, ground))
        .map(|g| (0..k_goods).filter(|&h| h == g || held(g, h)).collect())
        .collect();
    let raised = |set: &dyn Fn(usize) -> bool| -> Result<Vec<i64>, ClearingError> {
        let price = |(g, p): (usize, &i128)| i64::try_from(p + i128::from(set(g)));
        prices.iter().enumerate().map(price).collect::<Result<_, _>>().map_err(|_| ClearingError::ArithmeticOutOfBounds)
    };
    Ok(Some(match rising_ideal(k_goods, &together, missing) {
        Some(set) => Supporting::Exact(raised(&|g| set[g])?),
        None => Supporting::Near(raised(&|g| g < missing)?),
    }))
}

fn priced(orders: &[IncidenceOrder], num: Vec<i64>, denom: u64) -> Result<(RatPrice, i128), ClearingError> {
    let price = RatPrice::new(num, denom)?;
    let dual = evaluate_incidence_dual(orders, &price)?;
    Ok((price, dual))
}

/// The prices with the least dual of all, where lots can be split and that gains more than whole ones.
///
/// Every lot is cut into as many parts as all of `1..=k_goods` divide. The dual grows by that factor at every price and so has the same
/// least prices, and the best split has whole parts: for a given number of sets the book is a network, and the number of sets at which its
/// best allocation changes is a whole number over at most `k_goods`, the goods that the ground does not balance. So the parts have
/// supporting prices, and no price has a lower dual. `None`: they are no whole number of parts of `denom`, no set is minted and they come
/// to less than the scale, or the parts are too many to count.
fn split_lot_prices(
    k_goods: usize,
    price_scale: u64,
    orders: &[IncidenceOrder],
    denom: u64,
) -> Result<Option<Vec<i64>>, ClearingError> {
    let parts = (1..=k_goods as u64).try_fold(1u64, |all, n| {
        all.checked_mul(n / gcd_usize(all as usize, n as usize) as u64)
    });
    let split = |o: &IncidenceOrder| {
        let tiers = o.tiers.iter().map(|t| Some(ValuationTier { lots: t.lots.checked_mul(parts?)?, ..*t }));
        Some(IncidenceOrder { tiers: tiers.collect::<Option<_>>()?, total_lots: o.total_lots.checked_mul(parts?)?, ..*o })
    };
    let Some(split) = orders.iter().map(split).collect::<Option<Vec<_>>>() else { return Ok(None) };
    let solved = solve_network_incidence_primal(k_goods, price_scale, &split).and_then(|(_, sets, alloc)| {
        supporting_prices(k_goods, price_scale, &split, &alloc, sets, denom)
    });
    match solved {
        Ok(Some(Supporting::Exact(num))) => Ok(Some(num)),
        Ok(_) | Err(ClearingError::ArithmeticOutOfBounds) => Ok(None),
        Err(e) => Err(e),
    }
}

#[derive(Clone, Debug)]
struct FlowEdge {
    to: usize,
    rev: usize,
    cap: i128,
    cost: i128,
    order_idx: Option<usize>,
    is_forward: bool,
    orig_cap: i128,
}

/// Exact integer min-cost circulation / flow solver over the `(K + 1)`-node `{SingleGood, Spread}`
/// network for a fixed complete-set good injection `s_net` (which may be negative when sellers
/// bring more supply than `s_net`). Pre-saturates all negative-cost finite-capacity arcs so every
/// residual arc has non-negative cost (zero negative cycles!), then solves via `SS -> TT`
/// Successive Shortest Paths with Johnson node potentials.
///
/// Returns `Ok(None)` when `s_net` is infeasible (negative residual good supply that cannot be
/// covered by spreads), or `Ok(Some((utility_sum, allocations)))` achieving the exact global
/// maximum integer utility over all `{SingleGood, Spread}` orders at supply `s_net`.
fn solve_single_spread_network_at_snet(
    k_goods: usize,
    orders: &[IncidenceOrder],
    s_net: i128,
) -> Result<Option<(i128, Vec<u64>)>, ClearingError> {
    let ground = k_goods;
    let ss = k_goods + 1;
    let tt = k_goods + 2;
    let n_nodes = k_goods + 3;
    let mut adj: Vec<Vec<FlowEdge>> = vec![Vec::new(); n_nodes];

    let add_edge = |adj: &mut Vec<Vec<FlowEdge>>,
                    u: usize,
                    v: usize,
                    cap: i128,
                    cost: i128,
                    order_idx: Option<usize>,
                    orig_cap: i128| {
        let rev_u = adj[v].len();
        let rev_v = adj[u].len();
        adj[u].push(FlowEdge {
            to: v,
            rev: rev_u,
            cap,
            cost,
            order_idx,
            is_forward: true,
            orig_cap,
        });
        adj[v].push(FlowEdge {
            to: u,
            rev: rev_v,
            cap: 0,
            cost: -cost,
            order_idx,
            is_forward: false,
            orig_cap,
        });
    };

    // Node balances `excess[u]` = required net outflow from `u`.
    let mut excess = vec![0i128; k_goods + 1];
    for k in 0..k_goods {
        excess[k] = s_net;
    }
    let mut total_abs_cap: i128 = s_net.abs() * (k_goods as i128);

    // Add seller-brought supplies to `excess[k]` for `SingleGood` and `Spread` orders.
    for o in orders {
        if o.side == OrderSide::Sell {
            let q = i128::from(o.total_lots());
            total_abs_cap = total_abs_cap
                .checked_add(q)
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
            match o.leg {
                RootIncidenceLeg::SingleGood(i) => excess[i] += q,
                RootIncidenceLeg::Spread {
                    receive_good,
                    deliver_good,
                } => {
                    excess[receive_good] += q;
                    excess[deliver_good] -= q;
                }
                RootIncidenceLeg::CompleteSet => {}
                RootIncidenceLeg::Interval { .. } => {
                    return Err(ClearingError::InvalidBasketRange);
                }
            }
        } else {
            total_abs_cap = total_abs_cap
                .checked_add(i128::from(o.total_lots()))
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
        }
    }
    let sum_goods: i128 = excess[..k_goods].iter().copied().sum();
    excess[ground] = -sum_goods;

    // Add order tier arcs: pre-saturate every arc with `cost = -limit < 0` so all residual costs >= 0.
    let mut base_cost: i128 = 0;
    let mut pre_saturated: Vec<(usize, usize, i128)> = Vec::new();
    for (order_idx, o) in orders.iter().enumerate() {
        let endpoints = match o.leg {
            RootIncidenceLeg::SingleGood(i) => (i, ground),
            RootIncidenceLeg::Spread {
                receive_good,
                deliver_good,
            } => (receive_good, deliver_good),
            RootIncidenceLeg::CompleteSet => continue,
            RootIncidenceLeg::Interval { .. } => return Err(ClearingError::InvalidBasketRange),
        };
        let (u, v) = endpoints;
        for t in o.tiers() {
            let cap = i128::from(t.lots);
            let cost = -i128::from(t.limit_price);
            if cost < 0 {
                // Pre-saturate forward flow = cap: residual goes v -> u with cap & cost = -cost > 0.
                base_cost = base_cost
                    .checked_add(cap * cost)
                    .ok_or(ClearingError::ArithmeticOutOfBounds)?;
                excess[u] -= cap;
                excess[v] += cap;
                let rev_u = adj[v].len();
                let rev_v = adj[u].len();
                adj[u].push(FlowEdge {
                    to: v,
                    rev: rev_u,
                    cap: 0,
                    cost,
                    order_idx: Some(order_idx),
                    is_forward: true,
                    orig_cap: cap,
                });
                adj[v].push(FlowEdge {
                    to: u,
                    rev: rev_v,
                    cap,
                    cost: -cost,
                    order_idx: Some(order_idx),
                    is_forward: false,
                    orig_cap: cap,
                });
                pre_saturated.push((u, rev_v, cap));
            } else {
                add_edge(&mut adj, u, v, cap, cost, Some(order_idx), cap);
            }
        }
    }

    // Free-disposal arcs `k -> ground` with unbounded capacity and cost 0.
    let inf_cap = total_abs_cap.saturating_add(1).max(1) * 4;
    for k in 0..k_goods {
        add_edge(&mut adj, k, ground, inf_cap, 0, None, inf_cap);
    }

    // Connect super-source `ss` to nodes with `excess > 0` and nodes with `excess < 0` to `tt`.
    let mut required_flow: i128 = 0;
    for u in 0..=ground {
        if excess[u] > 0 {
            add_edge(&mut adj, ss, u, excess[u], 0, None, excess[u]);
            required_flow += excess[u];
        } else if excess[u] < 0 {
            add_edge(&mut adj, u, tt, -excess[u], 0, None, -excess[u]);
        }
    }

    // Run exact SSP Dijkstra with Johnson potentials (all initial residual costs >= 0).
    let mut pot = vec![0i128; n_nodes];
    let mut pushed = 0i128;
    let mut flow_cost = base_cost;
    while pushed < required_flow {
        let mut dist: Vec<Option<i128>> = vec![None; n_nodes];
        let mut used = vec![false; n_nodes];
        let mut prev_node = vec![0usize; n_nodes];
        let mut prev_edge = vec![0usize; n_nodes];
        dist[ss] = Some(0);
        // Dense O(V^2) Dijkstra (optimal for K <= 32, zero heap overhead).
        for _ in 0..n_nodes {
            let mut best_u: Option<(usize, i128)> = None;
            for u in 0..n_nodes {
                if !used[u] {
                    if let Some(d) = dist[u] {
                        if best_u.is_none_or(|(_, bd)| d < bd) {
                            best_u = Some((u, d));
                        }
                    }
                }
            }
            let Some((u, du)) = best_u else {
                break;
            };
            used[u] = true;
            for (e_idx, e) in adj[u].iter().enumerate() {
                if e.cap <= 0 {
                    continue;
                }
                let rc = e.cost + pot[u] - pot[e.to];
                let cand = du + rc;
                if dist[e.to].is_none_or(|cur| cand < cur) {
                    dist[e.to] = Some(cand);
                    prev_node[e.to] = u;
                    prev_edge[e.to] = e_idx;
                }
            }
        }
        if dist[tt].is_none() {
            return Ok(None);
        }
        for v in 0..n_nodes {
            if let Some(d) = dist[v] {
                pot[v] += d;
            }
        }
        let mut add = required_flow - pushed;
        let mut v = tt;
        while v != ss {
            let u = prev_node[v];
            let e_idx = prev_edge[v];
            add = add.min(adj[u][e_idx].cap);
            v = u;
        }
        v = tt;
        while v != ss {
            let u = prev_node[v];
            let e_idx = prev_edge[v];
            let rev_idx = adj[u][e_idx].rev;
            let c = adj[u][e_idx].cost;
            adj[u][e_idx].cap -= add;
            adj[v][rev_idx].cap += add;
            flow_cost = flow_cost
                .checked_add(add * c)
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
            v = u;
        }
        pushed += add;
    }

    // Reconstruct exact integer allocations `z_o` from forward order arcs (`orig_cap - remaining_cap`).
    let mut alloc = vec![0u64; orders.len()];
    for edges in &adj {
        for e in edges {
            if e.is_forward {
                if let Some(oid) = e.order_idx {
                    let used_flow = e.orig_cap - e.cap;
                    let used_u64 = u64::try_from(used_flow)
                        .map_err(|_| ClearingError::ArithmeticOutOfBounds)?;
                    alloc[oid] = alloc[oid]
                        .checked_add(used_u64)
                        .ok_or(ClearingError::ArithmeticOutOfBounds)?;
                }
            }
        }
    }
    let _ = pre_saturated;
    Ok(Some((-flow_cost, alloc)))
}

/// Evaluate the exact optimal `CompleteSet` allocation + `sets >= 0` minting for a fixed
/// complete-set injection `s_net` into the `{SingleGood, Spread}` network:
/// maximizes `sum_{CS} u(z_o) - price_scale * sets` subject to `sets + Q_cs - sum_{CS} z_o >= s_net`
/// and `sets >= 0`.
fn solve_complete_sets_at_snet(
    price_scale: u64,
    orders: &[IncidenceOrder],
    s_net: i128,
) -> Result<(i128, u64, Vec<(usize, u64)>), ClearingError> {
    let mut q_cs = 0i128;
    // Collect `(limit_price, lots, order_idx)` for all CompleteSet tiers.
    let mut tiers: Vec<(i64, u64, usize)> = Vec::new();
    for (oid, o) in orders.iter().enumerate() {
        if o.leg == RootIncidenceLeg::CompleteSet {
            if o.side == OrderSide::Sell {
                q_cs += i128::from(o.total_lots());
            }
            for t in o.tiers() {
                tiers.push((t.limit_price, t.lots, oid));
            }
        }
    }
    tiers.sort_by(|a, b| b.0.cmp(&a.0));

    let scale_i = i64::try_from(price_scale).map_err(|_| ClearingError::ArithmeticOutOfBounds)?;
    let mut cs_alloc = vec![0u64; orders.len()];
    let mut z_high = 0i128;
    let mut util = 0i128;

    // 1. Always take every CompleteSet tier with `limit > price_scale` (profitable even if minted).
    for &(lim, lots, oid) in &tiers {
        if lim > scale_i {
            cs_alloc[oid] += lots;
            z_high += i128::from(lots);
            util = util
                .checked_add(i128::from(lim) * i128::from(lots))
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
        }
    }

    // 2. If `q_cs - s_net - z_high > 0`, free unminted sets remain for tiers with `0 < limit <= price_scale`.
    let mut free_sets = (q_cs - s_net - z_high).max(0);
    let mut z_low = 0i128;
    for &(lim, lots, oid) in &tiers {
        if lim <= scale_i && lim > 0 && free_sets > 0 {
            let take = i128::from(lots).min(free_sets);
            cs_alloc[oid] += take as u64;
            z_low += take;
            free_sets -= take;
            util = util
                .checked_add(i128::from(lim) * take)
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
        }
    }

    let sets_i = (s_net + z_high + z_low - q_cs).max(0);
    let sets = u64::try_from(sets_i).map_err(|_| ClearingError::ArithmeticOutOfBounds)?;
    let net_surplus = util
        .checked_sub(sets_i * i128::from(price_scale))
        .ok_or(ClearingError::ArithmeticOutOfBounds)?;
    let updates: Vec<(usize, u64)> = cs_alloc
        .into_iter()
        .enumerate()
        .filter(|&(oid, _)| orders[oid].leg == RootIncidenceLeg::CompleteSet)
        .collect();
    Ok((net_surplus, sets, updates))
}

/// Exact globally optimal primal solver for any `{SingleGood, Spread, CompleteSet}` book
/// (concave ternary search over `s_net`, calling exact integer min-cost flow at each step).
fn solve_network_incidence_primal(
    k_goods: usize,
    price_scale: u64,
    orders: &[IncidenceOrder],
) -> Result<(i128, u64, Vec<u64>), ClearingError> {
    let mut max_sell = 0i128;
    // Maximum positive net demand by good. Complete-set orders are accounted for separately
    // in solve_complete_sets_at_snet, and a sold spread consumes its delivery good.
    let mut upper = vec![0i128; k_goods];
    for o in orders {
        let q = i128::from(o.total_lots());
        let target = match (o.leg, o.side) {
            (RootIncidenceLeg::SingleGood(g), OrderSide::Buy) => Some(g),
            (RootIncidenceLeg::SingleGood(_), OrderSide::Sell) => None,
            (RootIncidenceLeg::Spread { receive_good, .. }, OrderSide::Buy) => Some(receive_good),
            (RootIncidenceLeg::Spread { deliver_good, .. }, OrderSide::Sell) => Some(deliver_good),
            (RootIncidenceLeg::CompleteSet, _) => continue,
            (RootIncidenceLeg::Interval { .. }, _) => return Err(ClearingError::InvalidBasketRange),
        };
        if o.side == OrderSide::Sell {
            max_sell = max_sell.checked_add(q).ok_or(ClearingError::ArithmeticOutOfBounds)?;
        }
        if let Some(g) = target {
            upper[g] = upper[g].checked_add(q).ok_or(ClearingError::ArithmeticOutOfBounds)?;
        }
    }

    let eval_snet = |s_net: i128| -> Result<Option<(i128, u64, Vec<u64>)>, ClearingError> {
        let Some((net_util, mut alloc)) =
            solve_single_spread_network_at_snet(k_goods, orders, s_net)?
        else {
            return Ok(None);
        };
        let (cs_surplus, sets, cs_updates) =
            solve_complete_sets_at_snet(price_scale, orders, s_net)?;
        for (oid, z) in cs_updates {
            alloc[oid] = z;
        }
        let total_surplus = net_util
            .checked_add(cs_surplus)
            .ok_or(ClearingError::ArithmeticOutOfBounds)?;
        Ok(Some((total_surplus, sets, alloc)))
    };

    // Binary search the minimal feasible `s_net` in `[-max_sell, max_sell]`.
    let mut feas_lo = -max_sell;
    let mut feas_hi = max_sell;
    while feas_lo < feas_hi {
        let mid = feas_lo + (feas_hi - feas_lo) / 2;
        if solve_single_spread_network_at_snet(k_goods, orders, mid)?.is_some() {
            feas_hi = mid;
        } else {
            feas_lo = mid + 1;
        }
    }
    let s_min = feas_lo;
    let s_max = upper.into_iter().max().unwrap_or(0).max(s_min);

    // Concave ternary search on `[s_min, s_max]` down to an interval of width <= 6,
    // then inspect every integer in the final bracket.
    let mut lo = s_min;
    let mut hi = s_max;
    while hi - lo > 6 {
        let m1 = lo + (hi - lo) / 3;
        let m2 = hi - (hi - lo) / 3;
        let v1 = eval_snet(m1)?.map_or(i128::MIN, |x| x.0);
        let v2 = eval_snet(m2)?.map_or(i128::MIN, |x| x.0);
        if v1 < v2 {
            lo = m1;
        } else {
            hi = m2;
        }
    }

    let mut best: Option<(i128, u64, Vec<u64>)> = None;
    for s in lo..=hi {
        if let Some(cand) = eval_snet(s)? {
            if best.as_ref().is_none_or(|b| cand.0 > b.0) {
                best = Some(cand);
            }
        }
    }
    let (surplus, sets, alloc) = best.ok_or(ClearingError::InfeasibleSupply { good: 0 })?;
    // Normalize `sets` to the minimal feasible non-negative complete-set mint count for `alloc`.
    let (exact_surplus, exact_sets) = eval_primal(k_goods, price_scale, orders, &alloc)?;
    if exact_surplus >= surplus {
        Ok((exact_surplus, exact_sets, alloc))
    } else {
        Ok((surplus, sets, alloc))
    }
}

/// Solve a multi-tier directed network-incidence clearing batch at rational price denominator
/// `denom` (use `denom = 1` for pure TU integer prices, or `denom = 2` for half-tick mixed
/// spread + complete-set equilibria), returning a self-verified [`IncidenceRatCertificate`].
///
/// - For all `{SingleGood, Spread, CompleteSet}` books, solves the primal allocation to **exact
///   global integer optimality** via pre-saturated SSP min-cost flow + concave ternary search over
///   complete-set injection `s_net`, and takes the prices from its residual network ([`supporting_prices`]), for any number of goods.
///   The gap that is left may be no fault of the prices: spreads beside complete sets are not unimodular, and splitting lots can gain more
///   than any whole allocation does. The prices are then those of the book whose lots are split ([`split_lot_prices`]), which no others
///   are better than.
/// - For mixed `{Interval, Spread}` books (outside the network-incidence boundary), runs
///   heuristic dual descent and single/pairwise primal ascent and certifies the exact gap.
pub fn solve_incidence_clearing(
    k_goods: usize,
    price_scale: u64,
    orders: &[IncidenceOrder],
    denom: u64,
) -> Result<IncidenceRatCertificate, ClearingError> {
    if k_goods == 0 || denom == 0 {
        return Err(ClearingError::InvalidDimensions);
    }
    for o in orders {
        o.leg.validate(k_goods)?;
    }

    // Preserve order indices and borrow the original book unless a run has a simpler spelling.
    let mut normalized = std::borrow::Cow::Borrowed(orders);
    for (i, o) in orders.iter().enumerate() {
        if let RootIncidenceLeg::Interval { start, end } = o.leg {
            let leg = if start == end {
                RootIncidenceLeg::SingleGood(start)
            } else if start == 0 && end == k_goods - 1 {
                RootIncidenceLeg::CompleteSet
            } else {
                continue;
            };
            normalized.to_mut()[i].leg = leg;
        }
    }
    let orders = normalized.as_ref();
    let denom_i = i128::from(denom);

    let has_interval = orders
        .iter()
        .any(|o| matches!(o.leg, RootIncidenceLeg::Interval { .. }));

    let (rat_price, dual_bound_scaled, best_surplus, best_sets, alloc) = if !has_interval {
        let (surplus, sets, alloc) = solve_network_incidence_primal(k_goods, price_scale, orders)?;
        let (price, dual) = match supporting_prices(k_goods, price_scale, orders, &alloc, sets, denom)? {
            Some(Supporting::Exact(num)) => priced(orders, num, denom)?,
            near => if let Some(num) = split_lot_prices(k_goods, price_scale, orders, denom)? {
                priced(orders, num, denom)?
            } else {
                let mut best = minimize_dual_simplex(k_goods, price_scale, orders, denom, None)?;
                if let Some(Supporting::Near(num)) = near {
                    let other = minimize_dual_simplex(k_goods, price_scale, orders, denom, Some(num))?;
                    if other.1 < best.1 {
                        best = other;
                    }
                }
                best
            }
        };
        (price, dual, surplus, sets, alloc)
    } else {
        let (rat_price, dual_bound_scaled) =
            minimize_dual_simplex(k_goods, price_scale, orders, denom, None)?;
        // Mixed Interval + Spread book: initialize at optimal demand lower bound and refine.
        let mut bounds = Vec::with_capacity(orders.len());
        let mut alloc = Vec::with_capacity(orders.len());
        for o in orders {
            let q = rat_price.leg_quote_num(o.leg)?;
            let (lo, hi) = o.demand_interval(q, denom_i)?;
            bounds.push((lo, hi));
            alloc.push(lo);
        }

        let (mut best_surplus, mut best_sets) = eval_primal(k_goods, price_scale, orders, &alloc)?;
        let target_surplus = dual_bound_scaled.div_euclid(denom_i);

        let mut improved = true;
        while improved && best_surplus < target_surplus {
            improved = false;
            for idx in 0..orders.len() {
                let cap = orders[idx].total_lots();
                if cap == 0 {
                    continue;
                }
                let cur = alloc[idx];
                let (lo, hi) = bounds[idx];
                let mut candidates = vec![lo, hi, 0, cap];
                let mut d = 1u64;
                while d <= cap {
                    if d <= cap - cur {
                        candidates.push(cur + d);
                    }
                    if cur >= d {
                        candidates.push(cur - d);
                    }
                    if d > cap / 2 {
                        break;
                    }
                    d *= 2;
                }
                for cand in candidates {
                    if cand == alloc[idx] {
                        continue;
                    }
                    let old = alloc[idx];
                    alloc[idx] = cand;
                    let (s, sets) = eval_primal(k_goods, price_scale, orders, &alloc)?;
                    if s > best_surplus {
                        best_surplus = s;
                        best_sets = sets;
                        improved = true;
                    } else {
                        alloc[idx] = old;
                    }
                }
            }
            if best_surplus >= target_surplus {
                break;
            }
            let m = orders.len();
            if m <= 64 {
                for i in 0..m {
                    for j in (i + 1)..m {
                        let cap_i = orders[i].total_lots();
                        let cap_j = orders[j].total_lots();
                        let max_d = cap_i.max(cap_j);
                        if max_d == 0 {
                            continue;
                        }
                        let mut step = 1u64;
                        while step <= max_d {
                            let deltas: [(i128, i128); 4] = [
                                (i128::from(step), i128::from(step)),
                                (i128::from(step), -i128::from(step)),
                                (-i128::from(step), i128::from(step)),
                                (-i128::from(step), -i128::from(step)),
                            ];
                            for (di, dj) in deltas {
                                let ni = i128::from(alloc[i]) + di;
                                let nj = i128::from(alloc[j]) + dj;
                                if ni < 0
                                    || ni > i128::from(cap_i)
                                    || nj < 0
                                    || nj > i128::from(cap_j)
                                {
                                    continue;
                                }
                                let (oi, oj) = (alloc[i], alloc[j]);
                                alloc[i] = ni as u64;
                                alloc[j] = nj as u64;
                                let (s, sets) = eval_primal(k_goods, price_scale, orders, &alloc)?;
                                if s > best_surplus {
                                    best_surplus = s;
                                    best_sets = sets;
                                    improved = true;
                                    break;
                                } else {
                                    alloc[i] = oi;
                                    alloc[j] = oj;
                                }
                            }
                            if step > max_d / 2 || best_surplus >= target_surplus {
                                break;
                            }
                            step *= 2;
                        }
                    }
                }
            }
        }
        (rat_price, dual_bound_scaled, best_surplus, best_sets, alloc)
    };

    let primal_surplus_scaled = best_surplus
        .checked_mul(denom_i)
        .ok_or(ClearingError::ArithmeticOutOfBounds)?;
    let duality_gap_scaled = dual_bound_scaled
        .checked_sub(primal_surplus_scaled)
        .ok_or(ClearingError::ArithmeticOutOfBounds)?;
    let cert = IncidenceRatCertificate {
        k_goods,
        price_scale,
        rat_price,
        allocations: alloc,
        complete_sets_minted: best_sets,
        primal_surplus_scaled,
        dual_bound_scaled,
        duality_gap_scaled,
    };
    let _ = verify_incidence_rat_certificate(orders, &cert)?;
    Ok(cert)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn supporting_prices_keep_distinct_ideals_of_the_same_size() {
        // Closed triples 012, 345 and 367. Only the latter two overlap to give five.
        let edges = [(0, 1), (1, 2), (2, 0), (4, 5), (5, 4), (4, 3), (6, 7), (7, 6), (6, 3)];
        let orders = edges.map(|(receive_good, deliver_good)| {
            let leg = RootIncidenceLeg::Spread { receive_good, deliver_good };
            IncidenceOrder::limit(leg, OrderSide::Sell, 0, 1).unwrap()
        });
        let result = supporting_prices(8, 5, &orders, &[1; 9], 0, 1).unwrap();
        let Some(Supporting::Exact(num)) = result else { panic!("missed a feasible union") };
        assert_eq!(num, [0, 0, 0, 1, 1, 1, 1, 1]);
        assert_eq!(priced(&orders, num, 1).unwrap().1, 0);
    }

    #[test]
    fn equivalent_runs_use_the_network_solver() {
        use RootIncidenceLeg::{CompleteSet, Interval, SingleGood};
        let buy = |leg, price| IncidenceOrder::limit(leg, OrderSide::Buy, price, 1).unwrap();
        let mut orders = [buy(SingleGood(0), 2), buy(Interval { start: 1, end: 1 }, 1), buy(SingleGood(2), 1)];
        let cert = solve_incidence_clearing(3, 3, &orders, 1).unwrap();
        assert_eq!(cert.allocations, [1, 1, 1]);
        assert_eq!(cert.complete_sets_minted, 1);
        assert!(verify_incidence_rat_certificate(&orders, &cert).unwrap().is_exact_walrasian);
        orders[1].leg = SingleGood(1);
        assert_eq!(solve_incidence_clearing(3, 3, &orders, 1), Ok(cert));
        let run = [buy(Interval { start: 0, end: 2 }, 4)];
        let cert = solve_incidence_clearing(3, 3, &run, 1).unwrap();
        assert!(verify_incidence_rat_certificate(&run, &cert).unwrap().is_exact_walrasian);
        assert_eq!(solve_incidence_clearing(3, 3, &[buy(CompleteSet, 4)], 1), Ok(cert));
    }

    #[test]
    fn supply_probes_do_not_add_unrelated_capacities() {
        use RootIncidenceLeg::{CompleteSet, SingleGood};
        let buy = |leg| IncidenceOrder::limit(leg, OrderSide::Buy, 2, u64::MAX).unwrap();
        for orders in [vec![buy(CompleteSet)], vec![buy(SingleGood(0)), buy(SingleGood(1))]] {
            let cert = solve_incidence_clearing(2, 1, &orders, 1).unwrap();
            assert_eq!(cert.complete_sets_minted, u64::MAX);
            assert_eq!(cert.allocations, vec![u64::MAX; orders.len()]);
            assert!(verify_incidence_rat_certificate(&orders, &cert).unwrap().is_exact_walrasian);
        }
    }

    #[test]
    fn mixed_ridge_needs_three_nonzero_magnitudes_with_sign() {
        use RootIncidenceLeg::{Interval, SingleGood, Spread};
        let run = Interval { start: 0, end: 1 };
        let mut orders = vec![
            IncidenceOrder::limit(run, OrderSide::Buy, 4, 1).unwrap(),
            IncidenceOrder::limit(run, OrderSide::Sell, 4, 1).unwrap(),
        ];
        for (receive_good, deliver_good) in [(1, 2), (2, 1), (2, 3), (3, 2)] {
            let leg = Spread { receive_good, deliver_good };
            orders.push(IncidenceOrder::limit(leg, OrderSide::Buy, 0, 1).unwrap());
        }
        orders.push(IncidenceOrder::limit(SingleGood(1), OrderSide::Buy, 3, 1).unwrap());
        let (price, dual) = minimize_dual_simplex(5, 10, &orders, 1, None).unwrap();
        assert_eq!((price.num, dual), (vec![1, 3, 3, 3, 0], 4));
    }

    #[test]
    fn simplex_product_and_gap_use_checked_widths() {
        assert!(!RatPrice::new(vec![1], u64::MAX).unwrap().simplex_valid(u64::MAX));
        let orders = [IncidenceOrder::limit(RootIncidenceLeg::SingleGood(0), OrderSide::Buy, i64::MAX, u64::MAX).unwrap()];
        let value = i128::from(i64::MAX) * i128::from(u64::MAX);
        let cert = IncidenceRatCertificate {
            k_goods: 2,
            price_scale: i64::MAX as u64,
            rat_price: RatPrice::from_integer(vec![0, i64::MAX]).unwrap(),
            allocations: vec![0],
            complete_sets_minted: u64::MAX,
            primal_surplus_scaled: -value,
            dual_bound_scaled: value,
            duality_gap_scaled: 0,
        };
        assert_eq!(verify_incidence_rat_certificate(&orders, &cert), Err(ClearingError::ArithmeticOutOfBounds));
    }

    #[test]
    fn root_system_spreads_are_totally_unimodular() {
        let legs = [
            RootIncidenceLeg::SingleGood(0),
            RootIncidenceLeg::SingleGood(1),
            RootIncidenceLeg::SingleGood(2),
            RootIncidenceLeg::Spread {
                receive_good: 0,
                deliver_good: 1,
            },
            RootIncidenceLeg::Spread {
                receive_good: 1,
                deliver_good: 2,
            },
            RootIncidenceLeg::Spread {
                receive_good: 2,
                deliver_good: 0,
            },
        ];
        assert!(legs.iter().all(|l| l.is_pure_network_incidence()));
        let report = check_incidence_tu(3, &legs).unwrap();
        assert!(matches!(report, UnimodularityReport::Unimodular { .. }));
    }

    #[test]
    fn tooth_half_tick_spread_rat_optimum_matches_lean() {
        // Exact witness from `DarkLadderVenue.tooth_half_tick_spread_rat_optimum`:
        // K = 2, price_scale = 1, 2 unit single-good buyers at limit 1 + symmetric 2-lot spreads at limit 0.
        let orders = vec![
            IncidenceOrder::limit(RootIncidenceLeg::SingleGood(0), OrderSide::Buy, 1, 1).unwrap(),
            IncidenceOrder::limit(RootIncidenceLeg::SingleGood(1), OrderSide::Buy, 1, 1).unwrap(),
            IncidenceOrder::limit(
                RootIncidenceLeg::Spread {
                    receive_good: 0,
                    deliver_good: 1,
                },
                OrderSide::Buy,
                0,
                2,
            )
            .unwrap(),
            IncidenceOrder::limit(
                RootIncidenceLeg::Spread {
                    receive_good: 1,
                    deliver_good: 0,
                },
                OrderSide::Buy,
                0,
                2,
            )
            .unwrap(),
        ];

        // Any integer simplex price (`denom = 1`) leaves a strictly positive duality gap (`2 > 0`).
        let int_cert = solve_incidence_clearing(2, 1, &orders, 1).unwrap();
        assert!(int_cert.duality_gap_scaled > 0);

        // Half-tick rational price `p = [1/2, 1/2]` (`denom = 2`) closes the gap to EXACT ZERO!
        let rat_cert = solve_incidence_clearing(2, 1, &orders, 2).unwrap();
        assert_eq!(rat_cert.rat_price, RatPrice::new(vec![1, 1], 2).unwrap());
        assert_eq!(rat_cert.allocations, vec![1, 1, 0, 0]);
        assert_eq!(rat_cert.complete_sets_minted, 1);
        assert_eq!(rat_cert.primal_surplus_scaled, 2);
        assert_eq!(rat_cert.dual_bound_scaled, 2);
        assert_eq!(rat_cert.duality_gap_scaled, 0);
        let verdict = verify_incidence_rat_certificate(&orders, &rat_cert).unwrap();
        assert!(verdict.is_exact_walrasian);
    }

    #[test]
    fn multi_tier_concave_spread_clearing_achieves_zero_gap_walrasian_equilibrium() {
        // K = 3 goods, complete-set scale = 100.
        // Multi-tier piecewise-concave buy schedules on goods 0, 1, 2 + directed spreads e_0 - e_1, e_1 - e_2.
        let orders = vec![
            IncidenceOrder::concave(
                RootIncidenceLeg::SingleGood(0),
                OrderSide::Buy,
                vec![
                    ValuationTier { limit_price: 60, lots: 2 },
                    ValuationTier { limit_price: 45, lots: 3 },
                ],
            )
            .unwrap(),
            IncidenceOrder::concave(
                RootIncidenceLeg::SingleGood(1),
                OrderSide::Buy,
                vec![
                    ValuationTier { limit_price: 40, lots: 3 },
                    ValuationTier { limit_price: 25, lots: 2 },
                ],
            )
            .unwrap(),
            IncidenceOrder::concave(
                RootIncidenceLeg::SingleGood(2),
                OrderSide::Buy,
                vec![
                    ValuationTier { limit_price: 35, lots: 3 },
                    ValuationTier { limit_price: 20, lots: 2 },
                ],
            )
            .unwrap(),
            IncidenceOrder::concave(
                RootIncidenceLeg::Spread {
                    receive_good: 0,
                    deliver_good: 1,
                },
                OrderSide::Buy,
                vec![
                    ValuationTier { limit_price: 20, lots: 1 },
                    ValuationTier { limit_price: 10, lots: 2 },
                ],
            )
            .unwrap(),
            IncidenceOrder::limit(RootIncidenceLeg::SingleGood(0), OrderSide::Sell, 30, 1).unwrap(),
        ];

        let cert = solve_incidence_clearing(3, 100, &orders, 2).unwrap();
        let verdict = verify_incidence_rat_certificate(&orders, &cert).unwrap();
        assert_eq!(verdict.duality_gap_scaled, 0);
        assert!(verdict.is_exact_walrasian);
    }

    /// Lower the dual by one good against another only, as far as that goes.
    fn pairwise(k: usize, scale: u64, orders: &[IncidenceOrder]) -> (Vec<i64>, i128) {
        let (base, rem) = (scale as i64 / k as i64, scale as usize % k);
        let mut num: Vec<i64> = (0..k).map(|i| base + i64::from(i < rem)).collect();
        let dual = |num: &[i64]| evaluate_incidence_dual(orders, &RatPrice::from_integer(num.to_vec()).unwrap()).unwrap();
        let mut value = dual(&num);
        loop {
            let moves = (1..=scale as i64).flat_map(|step| (0..k * k).map(move |ij| (step, ij / k, ij % k)));
            let best = moves
                .filter(|&(step, i, j)| i != j && num[j] >= step)
                .map(|(step, i, j)| {
                    let mut next = num.clone();
                    next[i] += step;
                    next[j] -= step;
                    (dual(&next), next)
                })
                .min();
            match best {
                Some((lower, next)) if lower < value => (value, num) = (lower, next),
                _ => return (num, value),
            }
        }
    }

    #[test]
    fn eight_goods_leave_a_ridge_that_no_pair_of_goods_leaves() {
        // Goods 1 and 2 are swapped freely, so their prices move together: down with good 0 going up by two for each part, or up with
        // others going down.
        for limits in [[60, 5, 5, 6, 6, 6, 6, 6], [40, 15, 15, 6, 6, 6, 6, 6]] {
            let mut orders: Vec<IncidenceOrder> = limits
                .iter()
                .enumerate()
                .map(|(g, &limit)| IncidenceOrder::limit(RootIncidenceLeg::SingleGood(g), OrderSide::Buy, limit, 1).unwrap())
                .collect();
            for (receive_good, deliver_good) in [(1, 2), (2, 1)] {
                let leg = RootIncidenceLeg::Spread { receive_good, deliver_good };
                orders.push(IncidenceOrder::limit(leg, OrderSide::Buy, 0, 1000).unwrap());
            }
            let (stalled, value) = pairwise(8, 100, &orders);
            assert_eq!(stalled[1], stalled[2]);
            assert!(value > 0, "{stalled:?}");

            let (price, dual) = minimize_dual_simplex(8, 100, &orders, 1, None).unwrap();
            assert_eq!((&price.num[..], dual), (&limits[..], 0));
            let cert = solve_incidence_clearing(8, 100, &orders, 1).unwrap();
            assert_eq!(cert.rat_price.num, limits);
            assert!(verify_incidence_rat_certificate(&orders, &cert).unwrap().is_exact_walrasian);
        }
    }

    // Preserve the exact stream that produced #1318, including the first book.
    fn many_good_books() -> impl Iterator<Item = (usize, u64, Vec<IncidenceOrder>)> {
        let mut seed = 0x9E37_79B9_7F4A_7C15u64;
        let mut below = move |n: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % n
        };
        (0..150).map(move |round| {
            let k = 7 + (round % 3);
            // All of 1..=k divide it.
            let denom = [420, 840, 2520][round % 3];
            let orders: Vec<IncidenceOrder> = (0..18)
                .map(|_| {
                    let a = below(k as u64) as usize;
                    let b = (a + 1 + below(k as u64 - 1) as usize) % k;
                    let (leg, low, high) = match below(8) {
                        0..4 => (RootIncidenceLeg::SingleGood(a), 0, 40),
                        4..7 => (RootIncidenceLeg::Spread { receive_good: a, deliver_good: b }, -15, 15),
                        _ => (RootIncidenceLeg::CompleteSet, 60, 140),
                    };
                    let side = if below(4) == 0 { OrderSide::Sell } else { OrderSide::Buy };
                    let limit = low + below((high - low) as u64 + 1) as i64;
                    let second = (limit - below(6) as i64).max(low);
                    let tiers = [limit, second].map(|limit_price| ValuationTier { limit_price, lots: 1 + below(4) });
                    IncidenceOrder::concave(leg, side, tiers.to_vec()).unwrap()
                })
                .collect();
            (k, denom, orders)
        })
    }

    fn split_lots(orders: &[IncidenceOrder], parts: u64) -> Vec<IncidenceOrder> {
        orders.iter().map(|o| {
            let tiers = o.tiers().iter().map(|t| ValuationTier { lots: t.lots * parts, ..*t }).collect();
            IncidenceOrder::concave(o.leg, o.side, tiers).unwrap()
        }).collect()
    }

    #[test]
    fn many_goods_with_spreads_have_prices_without_a_gap() {
        use RootIncidenceLeg::{SingleGood, Spread};
        for (round, (k, _, mut orders)) in many_good_books().enumerate() {
            orders.retain(|o| o.leg.is_pure_network_incidence());
            let spread = Spread { receive_good: round % k, deliver_good: (round + 1) % k };
            orders.push(IncidenceOrder::limit(spread, OrderSide::Sell, 0, 2).unwrap());
            // The order columns are TU, but variable minting itself adds an all-ones column.
            // Pin supply with a bid on a separate good. Beyond that bid an extra set earns
            // at most k * (40 + (k - 1) * 15) on simple network paths, below its cost.
            let sets = 1 + round as u64 % 5;
            orders.push(IncidenceOrder::limit(SingleGood(k), OrderSide::Buy, 2001, sets).unwrap());
            let legs: Vec<_> = orders.iter().map(|o| o.leg).collect();
            assert!(matches!(check_incidence_tu(k + 1, &legs), Ok(UnimodularityReport::Unimodular { .. })));
            let cert = solve_incidence_clearing(k + 1, 2000, &orders, 1).unwrap();
            let verdict = verify_incidence_rat_certificate(&orders, &cert).unwrap();
            assert_eq!(cert.complete_sets_minted, sets, "round {round}");
            assert!(verdict.is_exact_walrasian, "round {round}: {verdict:?}");
            assert_eq!(verdict.duality_gap_scaled, 0);
        }
    }

    #[test]
    fn many_goods_with_spreads_have_the_least_prices_there_are() {
        let (mut whole, mut half) = (0, 0);
        for (round, (k, denom, orders)) in many_good_books().enumerate() {
            let cert = solve_incidence_clearing(k, 100, &orders, denom).unwrap();
            let verdict = verify_incidence_rat_certificate(&orders, &cert).unwrap();
            let legs: Vec<_> = orders.iter().map(|o| o.leg).collect();
            let report = check_incidence_tu(k, &legs).unwrap();
            // Orders whose columns are unimodular may still leave a gap: minting adds a column of ones, and the best split of the
            // lots can mint a third of a set.
            if let UnimodularityReport::NonUnimodular { determinant, .. } = report {
                assert_eq!(determinant.abs(), 2);
            }
            if verdict.is_exact_walrasian {
                whole += 1;
            }
            // A minor of magnitude two alone doesn't tell us which LP vertices are optimal.
            // Split the lots to witness the relaxation, and compare both duals in the same units.
            let parts = split_lots(&orders, denom);
            let split = solve_incidence_clearing(k, 100, &parts, denom).unwrap();
            if split.complete_sets_minted > 0 {
                assert_eq!(split.duality_gap_scaled, 0, "round {round}: {orders:?}");
                assert_eq!(split.dual_bound_scaled, i128::from(denom) * verdict.dual_bound_scaled, "round {round}: {orders:?}");
                let fraction = split.complete_sets_minted % denom;
                if fraction == 0 {
                    // At fixed integral supply, the remaining problem is a network flow.
                    assert!(verdict.is_exact_walrasian, "integral round {round}: {verdict:?}");
                } else if fraction == denom / 2 {
                    // Rounding up the supply costs at most another half set.
                    assert!(verdict.duality_gap_scaled <= i128::from(100u64) * i128::from(denom) / 2,
                        "half-integral round {round}: {verdict:?}");
                    half += 1;
                }
            }
        }
        assert!(whole > 50 && half > 0, "{whole} exact, {half} half-integral");
    }

    #[test]
    fn round_zero_has_a_half_integral_optimum_and_a_real_gap() {
        use RootIncidenceLeg::{CompleteSet, Spread};
        let (k, denom, orders) = many_good_books().next().unwrap();
        assert_eq!((k, denom), (7, 420));
        let spread = Spread { receive_good: 1, deliver_good: 6 };
        assert!(orders.iter().any(|o| o.leg == CompleteSet));
        assert!(orders.iter().any(|o| o.leg == spread));
        let columns = [CompleteSet, spread].map(|leg| leg.demand_vector(k).unwrap());
        let minor = [1usize, 6].map(|i| columns.iter().map(|c| i128::from(c[i])).collect::<Vec<_>>());
        assert_eq!(exact_integer_det(&minor), Ok(-2));

        let cert = solve_incidence_clearing(k, 100, &orders, denom).unwrap();
        let verdict = verify_incidence_rat_certificate(&orders, &cert).unwrap();
        assert_eq!(cert.complete_sets_minted, 17);
        assert_eq!(verdict.primal_surplus_scaled, 419 * i128::from(denom));
        assert_eq!(verdict.dual_bound_scaled, 420 * i128::from(denom));
        assert_eq!(verdict.duality_gap_scaled, 420);
        assert!(!verdict.is_exact_walrasian);
        for (s_net, expected) in [(0, 412), (1, 419), (2, 415)] {
            let (utility, _) = solve_single_spread_network_at_snet(k, &orders, s_net).unwrap().unwrap();
            let (surplus, _, _) = solve_complete_sets_at_snet(100, &orders, s_net).unwrap();
            assert_eq!(utility + surplus, expected);
        }

        // In half lots, minting 33 halves attains the same bound, proving D_LP = 420.
        let halves = split_lots(&orders, 2);
        let split = solve_incidence_clearing(k, 100, &halves, denom).unwrap();
        let relaxed = verify_incidence_rat_certificate(&halves, &split).unwrap();
        assert_eq!(split.complete_sets_minted, 33);
        assert_eq!(relaxed.primal_surplus_scaled, 2 * verdict.dual_bound_scaled);
        assert!(relaxed.is_exact_walrasian);
    }

    #[test]
    fn total_unimodularity_of_many_goods_is_read_off_the_columns() {
        use RootIncidenceLeg::{CompleteSet, Interval, SingleGood, Spread};
        let spread = |receive_good, deliver_good| Spread { receive_good, deliver_good };
        let none = Ok(UnimodularityReport::Unimodular { bases_checked: 0 });
        let k = 32;
        let network: Vec<_> = (0..k)
            .map(SingleGood)
            .chain((0..k * k).filter(|ij| ij / k != ij % k).map(|ij| spread(ij / k, ij % k)))
            .collect();
        assert_eq!(check_incidence_tu(k, &network), none);
        let runs: Vec<_> = (0..k)
            .flat_map(|start| (start..k).map(move |end| Interval { start, end }))
            .chain([CompleteSet])
            .collect();
        assert_eq!(check_incidence_tu(k, &runs), none);

        // A run with both goods of a spread, whichever way round.
        for legs in [vec![CompleteSet, spread(20, 3)], vec![Interval { start: 0, end: 1 }, Interval { start: 2, end: 9 }, spread(4, 9)]] {
            let Ok(UnimodularityReport::NonUnimodular { column_vectors, determinant, unreachable_interior_points }) =
                check_incidence_tu(k, &legs)
            else {
                panic!("{legs:?}")
            };
            assert_eq!((column_vectors.len(), determinant.abs(), unreachable_interior_points), (k, 2, 1));
        }
        // A run with one of the spread's goods is left to the determinants.
        let apart = [Interval { start: 0, end: 1 }, spread(1, 2)];
        assert!(matches!(check_incidence_tu(4, &apart), Ok(UnimodularityReport::Unimodular { bases_checked: 1.. })));
        assert_eq!(check_incidence_tu(7, &apart), Err(ClearingError::DemandTypeUndecided { goods: 7 }));
        // The structure says what the determinants say.
        for legs in [&network[..6], &[CompleteSet, spread(0, 2)], &[Interval { start: 1, end: 3 }, SingleGood(2), CompleteSet]] {
            let small: Vec<_> = legs.iter().copied().filter(|l| l.validate(5).is_ok()).collect();
            let columns: Vec<_> = small.iter().map(|l| l.demand_vector(5).unwrap()).collect();
            let by_determinants = check_demand_type_unimodular(5, &columns, true).unwrap();
            let by_structure = check_incidence_tu(5, &small).unwrap();
            assert_eq!(
                matches!(by_structure, UnimodularityReport::Unimodular { .. }),
                matches!(by_determinants, UnimodularityReport::Unimodular { .. })
            );
        }
    }
}
