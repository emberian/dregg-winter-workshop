// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact integral Walrasian equilibrium solver for the unimodular order language.
//!
//! Every `SingleGood` / `CompleteSet` / `IntervalBasket` demand vector is a run of consecutive
//! ones, so differencing the per-good clearing equations turns the welfare-maximisation programme
//! into a min-cost flow on the prefix network with nodes `0..=K`:
//!
//! | variable                         | arc            | capacity   | cost       |
//! |----------------------------------|----------------|------------|------------|
//! | order tier on basket `l..=r`     | `l -> r + 1`   | `lots`     | `-limit`   |
//! | free disposal of good `k`        | `k -> k + 1`   | unbounded  | `0`        |
//! | venue mints a complete set       | `K -> 0`       | `max_sets` | `+R_s`     |
//! | venue merges a complete set      | `0 -> K`       | `max_sets` | `-R_s`     |
//!
//! with node supplies `b_j = S_j - S_{j-1}` (`S` = external + seller-brought supply, `S_{-1} =
//! S_K = 0`). Network matrices are totally unimodular, so an integral optimal flow and integral
//! optimal node potentials both exist; the potentials are the cumulative prices `Phi_j`.
//!
//! The flow is computed by capacity-scaling successive shortest paths (`O(m log U)` Dijkstra
//! runs for `m` arcs and largest capacity `U`, each over the `O(K^2)` node pairs rather than
//! the arcs) with exact lexicographic integer costs. Prices are
//! then read off as the least element of the dual optimal lattice, and the result is re-checked by
//! the `O(M + K)` certificate verifier before it is returned.

use crate::ClearingError;
use crate::no_starvation::{
    NoStarveCert, NoStarveVerdict, SequencedOrder, Side, Window, solve_with_verdict,
};
use crate::unimodular::{
    BasketShape, DualOrderWitness, OrderSide, TightArc, UnimodularOrder, ValuationTier,
    VenueSetFacility, VerifiedEquilibrium, WalrasianCertificate, verify_least_prefix_witness,
    verify_walrasian_certificate,
};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, VecDeque};
use std::ops::{Add, Neg, Sub};

/// Equilibrium computed by [`solve_unimodular_equilibrium`], already accepted by
/// [`verify_walrasian_certificate`] and [`verify_least_prefix_witness`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SolvedEquilibrium {
    pub certificate: WalrasianCertificate,
    /// `K` tight arcs proving `certificate.prices` is the canonical least-prefix price vector.
    pub least_prefix_witness: Vec<TightArc>,
    pub verified: VerifiedEquilibrium,
}

/// Lexicographically ordered arc cost.
///
/// `penalty` counts artificial "goods from nowhere" arcs and dominates everything, which is an
/// exact big-M: an optimal flow uses one iff no feasible allocation exists. `value` is the
/// negated welfare. `tie` only orders welfare-equal flows: it prefers matched volume (buyer
/// fills, seller sales) over inaction and inaction over free disposal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Cost {
    penalty: i64,
    value: i128,
    tie: i64,
}

impl Cost {
    const ZERO: Self = Self {
        penalty: 0,
        value: 0,
        tie: 0,
    };
}

impl Add for Cost {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self {
            penalty: self.penalty + rhs.penalty,
            value: self.value + rhs.value,
            tie: self.tie + rhs.tie,
        }
    }
}

impl Sub for Cost {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self + (-rhs)
    }
}

impl Neg for Cost {
    type Output = Self;
    fn neg(self) -> Self {
        Self {
            penalty: -self.penalty,
            value: -self.value,
            tie: -self.tie,
        }
    }
}

const TIE_BUYER_FILL: i64 = -2;
const TIE_SELLER_RETAIN: i64 = 2;
const TIE_VENUE: i64 = 1;
/// Per good-unit; exceeds `TIE_SELLER_RETAIN` so an unmatched seller keeps its lots.
const TIE_DISPOSAL: i64 = 5;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ArcKind {
    Tier { order_index: usize },
    Disposal { good: usize },
    /// `good + 1 -> good` with a unit penalty: negative disposal, i.e. an infeasible instance.
    Artificial { good: usize },
    Mint,
    Merge,
}

#[derive(Clone, Copy, Debug)]
struct Arc {
    tail: usize,
    head: usize,
    /// `None` is unbounded.
    capacity: Option<i128>,
    flow: i128,
    cost: Cost,
    kind: ArcKind,
}

impl Arc {
    fn has_forward_residual(&self, delta: i128) -> bool {
        self.capacity.is_none_or(|cap| cap - self.flow >= delta)
    }
}

/// A residual arc: `arcs[index]` traversed forwards or backwards.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Residual {
    index: usize,
    forward: bool,
}

/// Parallel arcs between one ordered node pair, indexed by cost. A shortest-path search only
/// ever wants the cheapest usable arc of a pair, so it inspects `O(K^2)` groups instead of
/// every order tier.
struct ArcGroup {
    tail: usize,
    head: usize,
    /// `(cost, arc)` of member arcs whose forward residual is at least the current `delta`.
    forward: BTreeSet<(Cost, usize)>,
    /// `(cost, arc)` of member arcs carrying at least `delta` units of flow.
    backward: BTreeSet<(Cost, usize)>,
}

struct PrefixNetwork {
    nodes: usize,
    arcs: Vec<Arc>,
    arc_group: Vec<usize>,
    groups: Vec<ArcGroup>,
    group_of_pair: BTreeMap<(usize, usize), usize>,
    /// Group indices incident to each node (as tail or head).
    incident: Vec<Vec<usize>>,
    excess: Vec<i128>,
    potential: Vec<Cost>,
    /// Current scaling threshold; group indices describe the `delta`-residual network.
    delta: i128,
}

impl PrefixNetwork {
    fn new(nodes: usize, excess: Vec<i128>) -> Self {
        Self {
            nodes,
            arcs: Vec::new(),
            arc_group: Vec::new(),
            groups: Vec::new(),
            group_of_pair: BTreeMap::new(),
            incident: vec![Vec::new(); nodes],
            excess,
            potential: vec![Cost::ZERO; nodes],
            delta: 1,
        }
    }

    fn add_arc(&mut self, tail: usize, head: usize, capacity: Option<i128>, cost: Cost, kind: ArcKind) {
        let group = *self.group_of_pair.entry((tail, head)).or_insert_with(|| {
            self.groups.push(ArcGroup {
                tail,
                head,
                forward: BTreeSet::new(),
                backward: BTreeSet::new(),
            });
            let group = self.groups.len() - 1;
            self.incident[tail].push(group);
            self.incident[head].push(group);
            group
        });
        self.arcs.push(Arc {
            tail,
            head,
            capacity,
            flow: 0,
            cost,
            kind,
        });
        self.arc_group.push(group);
    }

    /// Re-file `arcs[index]` under the current `delta` after its flow (or `delta`) changed.
    fn refile(&mut self, index: usize) {
        let arc = &self.arcs[index];
        let key = (arc.cost, index);
        let group = &mut self.groups[self.arc_group[index]];
        if arc.has_forward_residual(self.delta) {
            group.forward.insert(key);
        } else {
            group.forward.remove(&key);
        }
        if arc.flow >= self.delta {
            group.backward.insert(key);
        } else {
            group.backward.remove(&key);
        }
    }

    fn enter_phase(&mut self, delta: i128) {
        self.delta = delta;
        for index in 0..self.arcs.len() {
            self.refile(index);
        }
    }

    /// Cheapest usable residual arc out of `u` for each incident pair, with its true cost.
    fn cheapest_residuals_from(&self, u: usize) -> impl Iterator<Item = (usize, Cost, Residual)> + '_ {
        self.incident[u].iter().filter_map(move |&g| {
            let group = &self.groups[g];
            if group.tail == u {
                let &(cost, index) = group.forward.first()?;
                Some((group.head, cost, Residual { index, forward: true }))
            } else {
                let &(cost, index) = group.backward.last()?;
                Some((group.tail, -cost, Residual { index, forward: false }))
            }
        })
    }

    fn residual_capacity(&self, residual: Residual) -> Option<i128> {
        let arc = &self.arcs[residual.index];
        if residual.forward {
            arc.capacity.map(|cap| cap - arc.flow)
        } else {
            Some(arc.flow)
        }
    }

    fn source_of(&self, residual: Residual) -> usize {
        let arc = &self.arcs[residual.index];
        if residual.forward { arc.tail } else { arc.head }
    }

    fn push(&mut self, residual: Residual, amount: i128) {
        let arc = &mut self.arcs[residual.index];
        let (from, to) = if residual.forward {
            arc.flow += amount;
            (arc.tail, arc.head)
        } else {
            arc.flow -= amount;
            (arc.head, arc.tail)
        };
        self.excess[from] -= amount;
        self.excess[to] += amount;
        self.refile(residual.index);
    }

    /// Restore reduced-cost optimality on the `delta`-residual network by saturating every
    /// residual arc of capacity `>= delta` whose reduced cost is negative.
    fn saturate_violating_arcs(&mut self) {
        for index in 0..self.arcs.len() {
            let arc = self.arcs[index];
            // Reduced cost `c - pi(tail) + pi(head)` of the forward direction.
            let reduced = arc.cost - self.potential[arc.tail] + self.potential[arc.head];
            if reduced < Cost::ZERO {
                // Unbounded arcs lie in every `delta`-residual network, so the previous phase
                // (or the all-zero start, where their costs are non-negative) left them optimal.
                if let Some(cap) = arc.capacity
                    && cap - arc.flow >= self.delta
                {
                    self.push(Residual { index, forward: true }, cap - arc.flow);
                }
            } else if reduced > Cost::ZERO && arc.flow >= self.delta {
                self.push(Residual { index, forward: false }, arc.flow);
            }
        }
    }

    /// Dijkstra over the `delta`-residual network with reduced costs, from `source`. Returns the
    /// entering residual arc of every other node and lowers the potentials by the distances. The
    /// unbounded disposal and artificial chains make the network strongly connected, so every
    /// node is reached.
    fn shortest_path_tree(&mut self, source: usize) -> Vec<Option<Residual>> {
        let mut dist: Vec<Option<Cost>> = vec![None; self.nodes];
        let mut entering = vec![None; self.nodes];
        let mut settled = vec![false; self.nodes];
        let mut heap = BinaryHeap::new();
        dist[source] = Some(Cost::ZERO);
        heap.push(Reverse((Cost::ZERO, source)));
        while let Some(Reverse((d, u))) = heap.pop() {
            if settled[u] {
                continue;
            }
            settled[u] = true;
            for (v, cost, residual) in self.cheapest_residuals_from(u) {
                if settled[v] {
                    continue;
                }
                let candidate = d + cost - self.potential[u] + self.potential[v];
                if dist[v].is_none_or(|best| candidate < best) {
                    dist[v] = Some(candidate);
                    entering[v] = Some(residual);
                    heap.push(Reverse((candidate, v)));
                }
            }
        }
        // Keep potentials anchored at node 0 so they stay bounded by path costs.
        let anchor = self.potential[0] - dist[0].unwrap_or(Cost::ZERO);
        for v in 0..self.nodes {
            if let Some(d) = dist[v] {
                self.potential[v] = self.potential[v] - d - anchor;
            }
        }
        entering
    }

    /// Push as much as the tree path `source -> sink`, the source's excess and the sink's deficit
    /// allow; every path arc has residual `>= delta`, so at least `delta` units move.
    fn augment_along(&mut self, entering: &[Option<Residual>], source: usize, sink: usize) {
        let mut path = Vec::new();
        let mut amount = self.excess[source].min(-self.excess[sink]);
        let mut v = sink;
        while v != source {
            let residual = entering[v].expect("delta-residual network is strongly connected");
            if let Some(room) = self.residual_capacity(residual) {
                amount = amount.min(room);
            }
            path.push(residual);
            v = self.source_of(residual);
        }
        for residual in path {
            self.push(residual, amount);
        }
    }

    /// Capacity-scaling successive shortest paths: on return every excess is zero and the flow
    /// is lexicographically min-cost.
    fn solve(&mut self) {
        let largest = self
            .arcs
            .iter()
            .filter_map(|a| a.capacity)
            .chain(self.excess.iter().map(|e| e.abs()))
            .max()
            .unwrap_or(1)
            .max(1);
        let mut delta = 1i128 << largest.ilog2();
        while delta >= 1 {
            self.enter_phase(delta);
            self.saturate_violating_arcs();
            loop {
                let source = (0..self.nodes).find(|&v| self.excess[v] >= delta);
                let sink = (0..self.nodes).find(|&v| self.excess[v] <= -delta);
                let (Some(source), Some(sink)) = (source, sink) else {
                    break;
                };
                let entering = self.shortest_path_tree(source);
                self.augment_along(&entering, source, sink);
            }
            delta /= 2;
        }
    }

    /// Bellman–Ford from node `0` over the welfare component of every non-artificial residual arc
    /// of the final flow (the groups still describe the `delta = 1` residual network). `-dist[v]`
    /// is the least cumulative price `Phi_v` over ALL equilibria, and the entering arcs form a
    /// tree of tight arcs proving it.
    fn least_prefix_potentials(&self) -> (Vec<i128>, Vec<Option<Residual>>) {
        let mut dist: Vec<Option<i128>> = vec![None; self.nodes];
        let mut entering = vec![None; self.nodes];
        dist[0] = Some(0);
        let mut queue = VecDeque::from([0usize]);
        let mut queued = vec![false; self.nodes];
        queued[0] = true;
        while let Some(u) = queue.pop_front() {
            queued[u] = false;
            let du = dist[u].expect("queued nodes are labelled");
            for (v, cost, residual) in self.cheapest_residuals_from(u) {
                // Costs order by penalty first, so a pair's cheapest forward arc is artificial
                // only when it has no real one; a feasible flow never uses one backwards.
                if matches!(self.arcs[residual.index].kind, ArcKind::Artificial { .. }) {
                    continue;
                }
                let candidate = du + cost.value;
                if dist[v].is_none_or(|best| candidate < best) {
                    dist[v] = Some(candidate);
                    entering[v] = Some(residual);
                    if !queued[v] {
                        queued[v] = true;
                        queue.push_back(v);
                    }
                }
            }
        }
        let dist = dist
            .into_iter()
            .map(|d| d.expect("disposal arcs reach every node from node 0"))
            .collect();
        (dist, entering)
    }
}

/// Compute the exact integral least-prefix Walrasian equilibrium of an arbitrary batch of
/// unimodular orders, optionally coupled to a complete-set mint/merge facility.
///
/// The returned certificate maximises total welfare `sum_o u_o(z_o) - R_s * y` over all integer
/// allocations clearing `external_supply + seller supply + y * 1` with free disposal; among
/// welfare-equal allocations it prefers matched volume and avoids disposal; and its prices are the
/// unique equilibrium prices whose every prefix sum `p_0 + ... + p_j` is minimal.
///
/// Fails with [`ClearingError::InfeasibleSupply`] when some good's supply is negative beyond what
/// the facility may mint, and with the validation error of the offending input otherwise.
pub fn solve_unimodular_equilibrium(
    k_goods: usize,
    orders: &[UnimodularOrder],
    external_supply: &[i64],
    facility: Option<VenueSetFacility>,
) -> Result<SolvedEquilibrium, ClearingError> {
    if k_goods == 0 || external_supply.len() != k_goods {
        return Err(ClearingError::InvalidDimensions);
    }
    if let Some(fac) = facility
        && (fac.set_price < 0 || i64::try_from(fac.max_sets).is_err())
    {
        return Err(ClearingError::VenueFacilityViolation);
    }

    // Per-good inelastic supply `S_k = external_k + seller-brought lots covering k`.
    let mut supply_diff = vec![0i128; k_goods + 1];
    let mut spans = Vec::with_capacity(orders.len());
    for order in orders {
        let (l, r) = order.basket.span(k_goods)?;
        spans.push((l, r));
        if order.side == OrderSide::Sell {
            let q = i128::from(order.total_lots());
            supply_diff[l] = supply_diff[l]
                .checked_add(q)
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
            supply_diff[r + 1] -= q;
        }
    }
    let mut excess = vec![0i128; k_goods + 1];
    let mut running = 0i128;
    let mut previous = 0i128;
    for k in 0..k_goods {
        running += supply_diff[k];
        let supply_k = i128::from(external_supply[k])
            .checked_add(running)
            .ok_or(ClearingError::ArithmeticOutOfBounds)?;
        excess[k] = supply_k - previous;
        previous = supply_k;
    }
    excess[k_goods] = -previous;

    let mut net = PrefixNetwork::new(k_goods + 1, excess);
    for (order_index, (order, &(l, r))) in orders.iter().zip(&spans).enumerate() {
        let tie = match order.side {
            OrderSide::Buy => TIE_BUYER_FILL,
            OrderSide::Sell => TIE_SELLER_RETAIN,
        };
        for tier in order.tiers() {
            if tier.lots > 0 {
                net.add_arc(
                    l,
                    r + 1,
                    Some(i128::from(tier.lots)),
                    Cost {
                        penalty: 0,
                        value: -i128::from(tier.limit_price),
                        tie,
                    },
                    ArcKind::Tier { order_index },
                );
            }
        }
    }
    for good in 0..k_goods {
        net.add_arc(
            good,
            good + 1,
            None,
            Cost {
                penalty: 0,
                value: 0,
                tie: TIE_DISPOSAL,
            },
            ArcKind::Disposal { good },
        );
        net.add_arc(
            good + 1,
            good,
            None,
            Cost {
                penalty: 1,
                value: 0,
                tie: 0,
            },
            ArcKind::Artificial { good },
        );
    }
    if let Some(fac) = facility
        && fac.max_sets > 0
    {
        let cap = Some(i128::from(fac.max_sets));
        let set_price = i128::from(fac.set_price);
        net.add_arc(
            k_goods,
            0,
            cap,
            Cost {
                penalty: 0,
                value: set_price,
                tie: TIE_VENUE,
            },
            ArcKind::Mint,
        );
        net.add_arc(
            0,
            k_goods,
            cap,
            Cost {
                penalty: 0,
                value: -set_price,
                tie: TIE_VENUE,
            },
            ArcKind::Merge,
        );
    }

    net.solve();

    // Read the primal allocation off the flow.
    let mut lot_allocations = vec![0u64; orders.len()];
    let mut free_disposal = vec![0u64; k_goods];
    let mut minted = 0i128;
    for arc in &net.arcs {
        match arc.kind {
            ArcKind::Tier { order_index } => {
                // Tier flows of one order sum to at most `total_lots`, which fits `u64`.
                lot_allocations[order_index] += u64::try_from(arc.flow)
                    .map_err(|_| ClearingError::ArithmeticOutOfBounds)?;
            }
            ArcKind::Disposal { good } => {
                free_disposal[good] = u64::try_from(arc.flow)
                    .map_err(|_| ClearingError::ArithmeticOutOfBounds)?;
            }
            ArcKind::Artificial { good } => {
                if arc.flow != 0 {
                    return Err(ClearingError::InfeasibleSupply { good });
                }
            }
            ArcKind::Mint => minted += arc.flow,
            ArcKind::Merge => minted -= arc.flow,
        }
    }
    let venue_minted_sets =
        i64::try_from(minted).map_err(|_| ClearingError::ArithmeticOutOfBounds)?;

    // Least-prefix prices and their tight-arc tree, listed parents-first.
    let (dist, entering) = net.least_prefix_potentials();
    let mut prices = Vec::with_capacity(k_goods);
    for k in 0..k_goods {
        prices.push(
            i64::try_from(dist[k] - dist[k + 1])
                .map_err(|_| ClearingError::ArithmeticOutOfBounds)?,
        );
    }
    let mut children = vec![Vec::new(); k_goods + 1];
    for v in 1..=k_goods {
        let residual = entering[v].expect("disposal arcs reach every node from node 0");
        let arc = &net.arcs[residual.index];
        let parent = if residual.forward { arc.tail } else { arc.head };
        let tight = match (arc.kind, residual.forward) {
            (ArcKind::Tier { order_index }, true) => TightArc::OrderExpand { order_index },
            (ArcKind::Tier { order_index }, false) => TightArc::OrderRelease { order_index },
            (ArcKind::Disposal { good }, true) => TightArc::ZeroPrice { good },
            (ArcKind::Disposal { good }, false) => TightArc::Disposal { good },
            // Both remaining residual arcs into `K` run `0 -> K` at cost `-R_s`.
            (ArcKind::Mint, false) | (ArcKind::Merge, true) => TightArc::VenueMerge,
            (ArcKind::Mint, true) | (ArcKind::Merge, false) | (ArcKind::Artificial { .. }, _) => {
                unreachable!("no shortest-path tree arc enters node 0 or uses an artificial arc")
            }
        };
        children[parent].push((v, tight));
    }
    let mut least_prefix_witness = Vec::with_capacity(k_goods);
    let mut frontier = VecDeque::from([0usize]);
    while let Some(u) = frontier.pop_front() {
        for &(v, tight) in &children[u] {
            least_prefix_witness.push(tight);
            frontier.push_back(v);
        }
    }

    let dual_witnesses = orders
        .iter()
        .map(|order| {
            order
                .evaluate_at_prices(&prices)
                .map(|(indirect_utility, _)| DualOrderWitness { indirect_utility })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let certificate = WalrasianCertificate {
        prices,
        lot_allocations,
        dual_witnesses,
        venue_minted_sets,
        free_disposal,
    };

    // The verifier, not the flow computation, is what callers rely on.
    let verified = verify_walrasian_certificate(
        k_goods,
        orders,
        external_supply,
        facility,
        &certificate,
        true,
    )?;
    verify_least_prefix_witness(k_goods, orders, facility, &certificate, &least_prefix_witness)?;
    Ok(SolvedEquilibrium {
        certificate,
        least_prefix_witness,
        verified,
    })
}

/// Lift an aggregated tick-indexed excess-demand schedule (`buy_demand_by_tick`,
/// `sell_supply_by_tick`, non-decreasing non-negative `tick_prices`) into exact multi-tier
/// piecewise-concave [`UnimodularOrder`]s on `basket`.
///
/// Buyers and sellers each become one multi-tier concave order with tiers ordered from highest
/// tick price downward (so marginal utility / seller reservation utility is non-increasing).
pub fn orders_from_excess_demand_ticks(
    buy_demand_by_tick: &[u64],
    sell_supply_by_tick: &[u64],
    tick_prices: &[i64],
    basket: BasketShape,
) -> Result<Vec<UnimodularOrder>, ClearingError> {
    if buy_demand_by_tick.len() != sell_supply_by_tick.len()
        || buy_demand_by_tick.len() != tick_prices.len()
        || tick_prices.is_empty()
    {
        return Err(ClearingError::InvalidDimensions);
    }
    if tick_prices.iter().any(|&p| p < 0) || tick_prices.windows(2).any(|w| w[0] > w[1]) {
        return Err(ClearingError::NonConcaveValuation);
    }

    let mut buy_tiers = Vec::new();
    let mut sell_tiers = Vec::new();
    for idx in (0..tick_prices.len()).rev() {
        let price = tick_prices[idx];
        let b_qty = buy_demand_by_tick[idx];
        if b_qty > 0 {
            buy_tiers.push(ValuationTier {
                limit_price: price,
                lots: b_qty,
            });
        }
        let s_qty = sell_supply_by_tick[idx];
        if s_qty > 0 {
            sell_tiers.push(ValuationTier {
                limit_price: price,
                lots: s_qty,
            });
        }
    }

    let mut orders = Vec::new();
    if !buy_tiers.is_empty() {
        orders.push(UnimodularOrder::concave(basket, OrderSide::Buy, buy_tiers)?);
    }
    if !sell_tiers.is_empty() {
        orders.push(UnimodularOrder::concave(basket, OrderSide::Sell, sell_tiers)?);
    }
    Ok(orders)
}

/// Clear a tick-indexed excess-demand schedule (such as `panzk-zkvm`'s `AggregateExcessDemand`)
/// directly through [`solve_unimodular_equilibrium`], returning a verified least-prefix
/// Walrasian equilibrium certificate.
pub fn solve_excess_demand_ticks(
    k_goods: usize,
    basket: BasketShape,
    buy_demand_by_tick: &[u64],
    sell_supply_by_tick: &[u64],
    tick_prices: &[i64],
    external_supply: &[i64],
    facility: Option<VenueSetFacility>,
) -> Result<SolvedEquilibrium, ClearingError> {
    let orders =
        orders_from_excess_demand_ticks(buy_demand_by_tick, sell_supply_by_tick, tick_prices, basket)?;
    solve_unimodular_equilibrium(k_goods, &orders, external_supply, facility)
}

/// A window of the log, cleared: the price and fills its orders decide, and the same as an equilibrium of the general book.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SolvedWindow {
    pub cert: NoStarveCert,
    pub verdict: NoStarveVerdict,
    /// Accepted by [`verify_walrasian_certificate`]. A seller's allocation is what it keeps.
    pub certificate: WalrasianCertificate,
    pub verified: VerifiedEquilibrium,
}

/// The orders of `window` in its market as a book of one good. One of another market has no lots.
fn window_book(window: &Window, orders: &[SequencedOrder]) -> Result<Vec<UnimodularOrder>, ClearingError> {
    orders
        .iter()
        .map(|o| {
            let side = match o.side {
                Side::Buy => OrderSide::Buy,
                Side::Sell => OrderSide::Sell,
            };
            let lots = if o.market == window.market { o.capacity } else { 0 };
            let limit = if lots == 0 {
                0
            } else {
                i64::try_from(o.limit).map_err(|_| ClearingError::ArithmeticOutOfBounds)?
            };
            UnimodularOrder::limit(BasketShape::SingleGood(0), side, limit, lots)
        })
        .collect()
}

/// Clear a window by [`crate::no_starvation::solve_no_starve_clearing`] and check the general book certificate too.
///
/// [`solve_unimodular_equilibrium`] chooses among equilibria: it takes the least price, and which of the orders at the price are filled
/// is up to the order they are listed in. Here the log, the price rule and the drawn tie order leave no choice.
pub fn solve_sequenced_window(window: &Window, orders: &[SequencedOrder]) -> Result<SolvedWindow, ClearingError> {
    let (cert, verdict) = solve_with_verdict(window, orders)?;
    let book = window_book(window, orders)?;
    let prices = vec![i64::try_from(cert.price).map_err(|_| ClearingError::ArithmeticOutOfBounds)?];
    let dual = |o: &UnimodularOrder| Ok(DualOrderWitness { indirect_utility: o.evaluate_at_prices(&prices)?.0 });
    let certificate = WalrasianCertificate {
        dual_witnesses: book.iter().map(dual).collect::<Result<_, ClearingError>>()?,
        lot_allocations: orders
            .iter()
            .zip(&book)
            .zip(&cert.lots)
            .map(|((o, b), &got)| if o.side == Side::Buy { got } else { b.total_lots() - got })
            .collect(),
        prices,
        venue_minted_sets: 0,
        free_disposal: vec![0],
    };
    let verified = verify_walrasian_certificate(1, &book, &[0], None, &certificate, false)?;
    Ok(SolvedWindow { cert, verdict, certificate, verified })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::no_starvation::{NoStarveRefusal, fold_order_window};

    /// Windows of random orders: the fills the log decides are an equilibrium of the book, with the welfare of the one the network
    /// solver finds, whose price is the least and so no higher.
    #[test]
    fn a_sequenced_window_is_an_equilibrium_of_the_general_book() {
        let mut rng = Rng(17);
        let (mut traded, mut higher) = (0, 0);
        for _ in 0..400 {
            let scale = 40;
            let orders: Vec<SequencedOrder> = (0..1 + rng.below(20))
                .map(|i| SequencedOrder {
                    log_seq: 90 + i,
                    ticket_id: [rng.next(), i, 0, 0],
                    market: 3 + rng.below(8) / 7,
                    side: if rng.below(2) == 0 { Side::Buy } else { Side::Sell },
                    limit: rng.below(scale + 1),
                    capacity: rng.below(9),
                })
                .collect();
            let window = Window {
                settled: 90,
                next: 90 + orders.len() as u64,
                prev_chain: [1; 4],
                chain: fold_order_window([1; 4], &orders),
                beacon: [rng.next(); 4],
                market: 3,
                scale,
            };
            let solved = solve_sequenced_window(&window, &orders).unwrap();
            let least = solve_unimodular_equilibrium(1, &window_book(&window, &orders).unwrap(), &[0], None).unwrap();
            assert_eq!(solved.verified.total_primal_welfare, least.verified.total_primal_welfare);
            assert!(least.certificate.prices[0] <= solved.certificate.prices[0]);
            traded += u32::from(solved.verdict.volume > 0);
            higher += u32::from(least.certificate.prices[0] < solved.certificate.prices[0]);
        }
        assert!(traded > 200 && higher > 30, "{traded} {higher}");
    }

    #[test]
    fn a_foreign_limit_need_not_fit_the_active_book() {
        let buy = SequencedOrder { log_seq: 0, ticket_id: [0; 4], market: 9, side: Side::Buy, limit: 6, capacity: 1 };
        let orders = [
            buy,
            SequencedOrder { log_seq: 1, ticket_id: [1; 4], side: Side::Sell, limit: 4, ..buy },
            SequencedOrder { log_seq: 2, ticket_id: [2; 4], market: 8, limit: u64::MAX, ..buy },
        ];
        let window = Window {
            settled: 0,
            next: 3,
            prev_chain: [0; 4],
            chain: fold_order_window([0; 4], &orders),
            beacon: [0; 4],
            market: 9,
            scale: 10,
        };
        let solved = solve_sequenced_window(&window, &orders).unwrap();
        assert_eq!(solved.cert, NoStarveCert { price: 5, lots: vec![1, 1, 0] });
        assert_eq!(solved.verdict, NoStarveVerdict { volume: 1, surplus: 2 });
        assert_eq!(crate::no_starvation::check_no_starve_kkt_cert(&window, &orders, &solved.cert), Ok(solved.verdict));
    }

    #[test]
    fn a_window_that_does_not_clear_says_why() {
        let order = SequencedOrder { log_seq: 0, ticket_id: [0; 4], market: 1, side: Side::Buy, limit: 11, capacity: 1 };
        let window = Window {
            settled: 0,
            next: 1,
            prev_chain: [0; 4],
            chain: fold_order_window([0; 4], &[order]),
            beacon: [0; 4],
            market: 1,
            scale: 10,
        };
        let refused = |w: &Window, e| assert_eq!(solve_sequenced_window(w, &[order]), Err(ClearingError::Window(e)));
        refused(&window, NoStarveRefusal::NoClearingPrice);
        refused(&Window { next: 2, ..window }, NoStarveRefusal::WindowMismatch { index: 1 });
    }

    #[test]
    fn solve_excess_demand_ticks_clears_multi_tier_curve_with_verified_certificate() {
        // 4 ticks at prices [10, 20, 30, 40]:
        // Buyers: 2 @ 40, 3 @ 30, 4 @ 10. Sellers: 1 @ 10, 2 @ 20, 3 @ 40.
        // At p = 20: buyers demand 5 (2@40 + 3@30), sellers supply 3 (1@10 + 2@20) -> excess +2.
        // At p = 30: buyers demand 5 (or 2..5), sellers supply 3 -> excess 0..+2, clears 3 lots at p = 30!
        let solved = solve_excess_demand_ticks(
            1,
            BasketShape::SingleGood(0),
            &[4, 0, 3, 2],
            &[1, 2, 0, 3],
            &[10, 20, 30, 40],
            &[0],
            None,
        )
        .unwrap();
        assert_eq!(solved.certificate.prices, vec![30]);
        assert_eq!(solved.certificate.lot_allocations, vec![3, 3]); // buyer gets 3, seller retains 3 of 6 (sells 3)
        assert_eq!(solved.certificate.free_disposal, vec![0]);
    }

    /// SplitMix64: deterministic test instances without a dependency.
    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        }

        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }
    }

    struct Instance {
        k: usize,
        orders: Vec<UnimodularOrder>,
        supply: Vec<i64>,
        facility: Option<VenueSetFacility>,
    }

    fn random_basket(rng: &mut Rng, k: usize) -> BasketShape {
        match rng.below(4) {
            0 => BasketShape::CompleteSet,
            1 => BasketShape::SingleGood(rng.below(k as u64) as usize),
            _ => {
                let a = rng.below(k as u64) as usize;
                let b = rng.below(k as u64) as usize;
                BasketShape::IntervalBasket {
                    start: a.min(b),
                    end: a.max(b),
                }
            }
        }
    }

    fn random_instance(rng: &mut Rng, k: usize, max_orders: u64, max_limit: u64, max_lots: u64) -> Instance {
        let m = 1 + rng.below(max_orders) as usize;
        let orders = (0..m)
            .map(|_| {
                let side = if rng.below(3) == 0 {
                    OrderSide::Sell
                } else {
                    OrderSide::Buy
                };
                let mut limits: Vec<i64> = (0..1 + rng.below(2))
                    .map(|_| rng.below(max_limit + 1) as i64)
                    .collect();
                limits.sort_unstable_by(|a, b| b.cmp(a));
                let tiers = limits
                    .into_iter()
                    .map(|limit_price| ValuationTier {
                        limit_price,
                        lots: rng.below(max_lots + 1),
                    })
                    .collect();
                UnimodularOrder::concave(random_basket(rng, k), side, tiers).unwrap()
            })
            .collect();
        let supply = (0..k).map(|_| rng.below(3) as i64).collect();
        let facility = (rng.below(2) == 0).then(|| VenueSetFacility {
            set_price: rng.below(max_limit + 3) as i64,
            max_sets: rng.below(3),
        });
        Instance {
            k,
            orders,
            supply,
            facility,
        }
    }

    /// Naive `O(M * K)` transcription of the mechanised `CertValid` predicate
    /// (`aggAlloc`, `aggSellSupply`, `effectiveSupply`, `OrdersCertOk`, `VenueCertOk`), written
    /// against indicator vectors rather than prefix sums and difference arrays.
    mod mechanised {
        use super::*;

        pub fn indicator(k: usize, basket: BasketShape, good: usize) -> i128 {
            match basket.span(k) {
                Ok((l, r)) if l <= good && good <= r => 1,
                _ => 0,
            }
        }

        pub fn primal_utility(tiers: &[ValuationTier], z: u64) -> i128 {
            match tiers.split_first() {
                None => 0,
                Some((t, rest)) => {
                    let take = z.min(t.lots);
                    i128::from(take) * i128::from(t.limit_price) + primal_utility(rest, z - take)
                }
            }
        }

        pub fn indirect_utility(tiers: &[ValuationTier], basket_price: i128) -> i128 {
            tiers
                .iter()
                .map(|t| i128::from(t.lots) * 0.max(i128::from(t.limit_price) - basket_price))
                .sum()
        }

        pub fn basket_price(k: usize, prices: &[i64], basket: BasketShape) -> i128 {
            (0..k)
                .map(|g| i128::from(prices[g]) * indicator(k, basket, g))
                .sum()
        }

        pub fn agg_alloc(k: usize, orders: &[UnimodularOrder], alloc: &[u64], good: usize) -> i128 {
            orders
                .iter()
                .zip(alloc)
                .map(|(o, &z)| i128::from(z) * indicator(k, o.basket, good))
                .sum()
        }

        pub fn effective_supply(
            k: usize,
            orders: &[UnimodularOrder],
            ext: &[i64],
            venue_sets: i64,
            good: usize,
        ) -> i128 {
            let sell: i128 = orders
                .iter()
                .filter(|o| o.side == OrderSide::Sell)
                .map(|o| {
                    let lots: u64 = o.tiers().iter().map(|t| t.lots).sum();
                    i128::from(lots) * indicator(k, o.basket, good)
                })
                .sum();
            i128::from(ext[good]) + sell + i128::from(venue_sets)
        }

        pub fn venue_cert_ok(fac: VenueSetFacility, k: usize, prices: &[i64], y: i64) -> bool {
            let set_price: i128 = (0..k).map(|g| i128::from(prices[g])).sum();
            let (y, max, r) = (i128::from(y), i128::from(fac.max_sets), i128::from(fac.set_price));
            0 <= r && -max <= y && y <= max && (y >= max || set_price <= r) && (-max >= y || r <= set_price)
        }

        pub fn cert_valid(
            k: usize,
            orders: &[UnimodularOrder],
            ext: &[i64],
            fac: Option<VenueSetFacility>,
            cert: &WalrasianCertificate,
        ) -> bool {
            let facility_ok = match fac {
                None => cert.venue_minted_sets == 0,
                Some(f) => venue_cert_ok(f, k, &cert.prices, cert.venue_minted_sets),
            };
            let orders_ok = orders.len() == cert.lot_allocations.len()
                && orders.len() == cert.dual_witnesses.len()
                && orders
                    .iter()
                    .zip(&cert.lot_allocations)
                    .zip(&cert.dual_witnesses)
                    .all(|((o, &z), f)| {
                        let bp = basket_price(k, &cert.prices, o.basket);
                        let lots: u64 = o.tiers().iter().map(|t| t.lots).sum();
                        o.basket.span(k).is_ok()
                            && z <= lots
                            && f.indirect_utility == indirect_utility(o.tiers(), bp)
                            && primal_utility(o.tiers(), z) - i128::from(z) * bp == f.indirect_utility
                    });
            0 < k
                && (0..k).all(|g| 0 <= cert.prices[g])
                && (0..k).all(|g| cert.free_disposal[g] == 0 || cert.prices[g] == 0)
                && facility_ok
                && orders_ok
                && (0..k).all(|g| {
                    let supply = effective_supply(k, orders, ext, cert.venue_minted_sets, g);
                    0 <= supply
                        && agg_alloc(k, orders, &cert.lot_allocations, g) + i128::from(cert.free_disposal[g])
                            == supply
                })
        }
    }

    fn with_duals(inst: &Instance, mut cert: WalrasianCertificate) -> WalrasianCertificate {
        cert.dual_witnesses = inst
            .orders
            .iter()
            .map(|o| DualOrderWitness {
                indirect_utility: mechanised::indirect_utility(
                    o.tiers(),
                    mechanised::basket_price(inst.k, &cert.prices, o.basket),
                ),
            })
            .collect();
        cert
    }

    /// Every `(z, y, d)` that clears the book with non-negative disposal, by exhaustion.
    fn feasible_allocations(inst: &Instance) -> Vec<(Vec<u64>, i64, Vec<u64>)> {
        let max_sets = inst.facility.map_or(0, |f| f.max_sets as i64);
        let mut out = Vec::new();
        let mut z = vec![0u64; inst.orders.len()];
        loop {
            for y in -max_sets..=max_sets {
                let disposal: Option<Vec<u64>> = (0..inst.k)
                    .map(|g| {
                        let left = mechanised::effective_supply(inst.k, &inst.orders, &inst.supply, y, g)
                            - mechanised::agg_alloc(inst.k, &inst.orders, &z, g);
                        u64::try_from(left).ok()
                    })
                    .collect();
                if let Some(d) = disposal {
                    out.push((z.clone(), y, d));
                }
            }
            let Some(pos) = (0..z.len()).find(|&i| z[i] < inst.orders[i].total_lots()) else {
                return out;
            };
            z[pos] += 1;
            z[..pos].fill(0);
        }
    }

    fn welfare(inst: &Instance, z: &[u64], y: i64) -> i128 {
        let utility: i128 = inst
            .orders
            .iter()
            .zip(z)
            .map(|(o, &zo)| mechanised::primal_utility(o.tiers(), zo))
            .sum();
        utility - inst.facility.map_or(0, |f| i128::from(f.set_price) * i128::from(y))
    }

    /// Is `(prices; z, y, d)` a Walrasian equilibrium, straight from the definition?
    fn is_equilibrium(inst: &Instance, prices: &[i64], z: &[u64], y: i64, d: &[u64]) -> bool {
        let orders_optimal = inst.orders.iter().zip(z).all(|(o, &zo)| {
            let bp = mechanised::basket_price(inst.k, prices, o.basket);
            let surplus = |lots: u64| mechanised::primal_utility(o.tiers(), lots) - i128::from(lots) * bp;
            (0..=o.total_lots()).all(|other| surplus(other) <= surplus(zo))
        });
        let venue_optimal = inst.facility.is_none_or(|f| {
            let margin: i128 = prices.iter().map(|&p| i128::from(p)).sum::<i128>() - i128::from(f.set_price);
            let max = f.max_sets as i64;
            (-max..=max).all(|other| i128::from(other) * margin <= i128::from(y) * margin)
        });
        orders_optimal && venue_optimal && (0..inst.k).all(|g| d[g] == 0 || prices[g] == 0)
    }

    fn all_price_vectors(k: usize, bound: i64) -> Vec<Vec<i64>> {
        let mut out = vec![Vec::new()];
        for _ in 0..k {
            out = out
                .into_iter()
                .flat_map(|p| {
                    (0..=bound).map(move |next| {
                        let mut q = p.clone();
                        q.push(next);
                        q
                    })
                })
                .collect();
        }
        out
    }

    fn prefix_sums(prices: &[i64]) -> Vec<i64> {
        prices
            .iter()
            .scan(0i64, |acc, &p| {
                *acc += p;
                Some(*acc)
            })
            .collect()
    }

    fn all_witnesses(inst: &Instance) -> Vec<Vec<TightArc>> {
        let mut arcs = vec![TightArc::VenueMerge];
        for good in 0..inst.k {
            arcs.push(TightArc::ZeroPrice { good });
            arcs.push(TightArc::Disposal { good });
        }
        for order_index in 0..inst.orders.len() {
            arcs.push(TightArc::OrderExpand { order_index });
            arcs.push(TightArc::OrderRelease { order_index });
        }
        let mut out = vec![Vec::new()];
        for _ in 0..inst.k {
            out = out
                .into_iter()
                .flat_map(|w| {
                    arcs.iter().map(move |&a| {
                        let mut next = w.clone();
                        next.push(a);
                        next
                    })
                })
                .collect();
        }
        out
    }

    /// Against exhaustive search on small books: the solver's welfare is the maximum over every
    /// clearing allocation; its prices support an equilibrium; and their prefix sums are the
    /// componentwise minimum over the whole equilibrium price set. Also checks the product
    /// structure the least-prefix witness relies on (every equilibrium price supports every
    /// equilibrium allocation), and that a tight-arc witness exists exactly at the least prices.
    #[test]
    fn solver_matches_exhaustive_welfare_optimum_and_least_prefix_equilibrium() {
        let mut rng = Rng(0x5EED_0001);
        let price_bound = 12i64;
        let mut witnessed_non_least = 0usize;
        for round in 0..260 {
            let k = 1 + (round % 3);
            let inst = random_instance(&mut rng, k, if k == 3 { 3 } else { 4 }, 6, 2);
            let solved = solve_unimodular_equilibrium(inst.k, &inst.orders, &inst.supply, inst.facility)
                .expect("non-negative supply always clears");
            let cert = &solved.certificate;
            assert!(mechanised::cert_valid(inst.k, &inst.orders, &inst.supply, inst.facility, cert));

            let feasible = feasible_allocations(&inst);
            let best = feasible.iter().map(|(z, y, _)| welfare(&inst, z, *y)).max().unwrap();
            assert_eq!(welfare(&inst, &cert.lot_allocations, cert.venue_minted_sets), best);

            let optimal: Vec<_> = feasible
                .iter()
                .filter(|(z, y, _)| welfare(&inst, z, *y) == best)
                .collect();
            let equilibrium_prices: Vec<Vec<i64>> = all_price_vectors(k, price_bound)
                .into_iter()
                .filter(|p| feasible.iter().any(|(z, y, d)| is_equilibrium(&inst, p, z, *y, d)))
                .collect();
            assert!(equilibrium_prices.contains(&cert.prices));
            let least_prefix: Vec<i64> = (0..k)
                .map(|j| equilibrium_prices.iter().map(|p| prefix_sums(p)[j]).min().unwrap())
                .collect();
            assert_eq!(prefix_sums(&cert.prices), least_prefix, "round {round}");

            // Product structure: equilibrium allocations are exactly the welfare-optimal ones
            // whose disposal sits on zero-priced goods, under EVERY equilibrium price vector.
            for p in &equilibrium_prices {
                for (z, y, d) in &optimal {
                    let slack_ok = (0..k).all(|g| d[g] == 0 || p[g] == 0);
                    assert_eq!(is_equilibrium(&inst, p, z, *y, d), slack_ok);
                }
            }

            // Witness soundness and completeness, exhaustively over all arc sequences (K <= 2).
            if k <= 2 {
                let witnesses = all_witnesses(&inst);
                for p in &equilibrium_prices {
                    let is_least = *p == cert.prices;
                    for (z, y, d) in optimal.iter().filter(|(z, y, d)| is_equilibrium(&inst, p, z, *y, d)) {
                        let alt = with_duals(
                            &inst,
                            WalrasianCertificate {
                                prices: p.clone(),
                                lot_allocations: z.clone(),
                                dual_witnesses: Vec::new(),
                                venue_minted_sets: *y,
                                free_disposal: d.clone(),
                            },
                        );
                        let accepted =
                            verify_walrasian_certificate(k, &inst.orders, &inst.supply, inst.facility, &alt, false);
                        assert!(accepted.is_ok(), "equilibrium rejected: {accepted:?}");
                        let has_witness = witnesses.iter().any(|w| {
                            verify_least_prefix_witness(k, &inst.orders, inst.facility, &alt, w).is_ok()
                        });
                        assert_eq!(has_witness, is_least, "round {round} prices {p:?} alloc {z:?}");
                        if k == 1 {
                            let single = verify_walrasian_certificate(
                                k,
                                &inst.orders,
                                &inst.supply,
                                inst.facility,
                                &alt,
                                true,
                            );
                            assert_eq!(single.is_ok(), is_least, "round {round} price {p:?}: {single:?}");
                        }
                        witnessed_non_least += usize::from(!is_least);
                    }
                }
            }
        }
        assert!(witnessed_non_least > 100, "only {witnessed_non_least} non-least equilibria exercised");
    }

    /// The prefix-sum / difference-array verifier and the indicator-vector transcription of the
    /// mechanised predicate agree on acceptance AND rejection across solver outputs and single
    /// field mutations of them (fills, prices, duals, disposal, minted sets).
    #[test]
    fn verifier_agrees_with_mechanised_cert_valid_on_mutated_certificates() {
        let mut rng = Rng(0xC0FF_EE02);
        let (mut accepted, mut rejected) = (0usize, 0usize);
        for round in 0..400 {
            let k = 1 + (round % 4);
            let inst = random_instance(&mut rng, k, 6, 9, 4);
            let solved =
                solve_unimodular_equilibrium(inst.k, &inst.orders, &inst.supply, inst.facility).unwrap();
            for _ in 0..12 {
                let mut cert = solved.certificate.clone();
                let bump = |v: i64, rng: &mut Rng| if rng.below(2) == 0 { v + 1 } else { v - 1 };
                match rng.below(6) {
                    0 => {
                        let i = rng.below(cert.lot_allocations.len() as u64) as usize;
                        cert.lot_allocations[i] = bump(cert.lot_allocations[i] as i64, &mut rng).max(0) as u64;
                    }
                    1 => {
                        let g = rng.below(k as u64) as usize;
                        cert.prices[g] = bump(cert.prices[g], &mut rng);
                    }
                    2 => {
                        let g = rng.below(k as u64) as usize;
                        cert.prices[g] = bump(cert.prices[g], &mut rng);
                        cert = with_duals(&inst, cert);
                    }
                    3 => {
                        let i = rng.below(cert.dual_witnesses.len() as u64) as usize;
                        cert.dual_witnesses[i].indirect_utility += 1;
                    }
                    4 => {
                        let g = rng.below(k as u64) as usize;
                        cert.free_disposal[g] = bump(cert.free_disposal[g] as i64, &mut rng).max(0) as u64;
                    }
                    _ => cert.venue_minted_sets = bump(cert.venue_minted_sets, &mut rng),
                }
                let fast = verify_walrasian_certificate(k, &inst.orders, &inst.supply, inst.facility, &cert, false);
                let slow = mechanised::cert_valid(k, &inst.orders, &inst.supply, inst.facility, &cert);
                assert_eq!(fast.is_ok(), slow, "round {round}: {cert:?} -> {fast:?}");
                if slow {
                    accepted += 1;
                    let v = fast.unwrap();
                    for g in 0..k {
                        assert_eq!(
                            v.effective_supply_per_good[g],
                            mechanised::effective_supply(k, &inst.orders, &inst.supply, cert.venue_minted_sets, g)
                        );
                    }
                } else {
                    rejected += 1;
                }
            }
        }
        assert!(accepted > 50 && rejected > 1_000, "accepted {accepted}, rejected {rejected}");
    }

    /// Mixed buy/sell multi-tier interval book, with the seller buy-back reading pinned down:
    /// a `Sell` order adds its whole `total_lots` to supply on its basket, its allocation `z` is
    /// what it RETAINS, and its net trade is `z - total_lots`.
    #[test]
    fn mixed_buy_sell_multitier_interval_book_pins_seller_buy_back_semantics() {
        let tier = |limit_price, lots| ValuationTier { limit_price, lots };
        let interval = |start, end| BasketShape::IntervalBasket { start, end };
        let inst = Instance {
            k: 3,
            orders: vec![
                UnimodularOrder::concave(interval(0, 1), OrderSide::Buy, vec![tier(50, 2), tier(30, 3)]).unwrap(),
                UnimodularOrder::concave(interval(0, 1), OrderSide::Sell, vec![tier(40, 2), tier(20, 2)]).unwrap(),
                UnimodularOrder::limit(BasketShape::SingleGood(0), OrderSide::Buy, 25, 1).unwrap(),
                UnimodularOrder::limit(BasketShape::SingleGood(1), OrderSide::Sell, 5, 3).unwrap(),
                UnimodularOrder::concave(interval(1, 2), OrderSide::Buy, vec![tier(35, 2)]).unwrap(),
                UnimodularOrder::concave(BasketShape::SingleGood(2), OrderSide::Sell, vec![tier(12, 2), tier(8, 1)])
                    .unwrap(),
                UnimodularOrder::limit(BasketShape::CompleteSet, OrderSide::Buy, 44, 1).unwrap(),
            ],
            supply: vec![0, 0, 0],
            facility: None,
        };
        let solved = solve_unimodular_equilibrium(3, &inst.orders, &inst.supply, None).unwrap();
        let cert = &solved.certificate;
        assert!(mechanised::cert_valid(3, &inst.orders, &inst.supply, None, cert));

        // Sellers 1, 3, 5 bring 4 baskets on goods {0, 1}, 3 lots of good 1, 3 lots of good 2.
        assert_eq!(solved.verified.effective_supply_per_good, vec![4, 7, 3]);
        for (i, order) in inst.orders.iter().enumerate() {
            let z = i128::from(cert.lot_allocations[i]);
            let expected = match order.side {
                OrderSide::Buy => z,
                OrderSide::Sell => z - i128::from(order.total_lots()),
            };
            assert_eq!(solved.verified.net_basket_trades[i], expected);
        }
        // Exhaustive optimum over every clearing allocation of this book.
        let feasible = feasible_allocations(&inst);
        let best = feasible.iter().map(|(z, y, _)| welfare(&inst, z, *y)).max().unwrap();
        assert_eq!(solved.verified.total_primal_welfare, best);
        assert_eq!(
            (cert.prices.clone(), cert.lot_allocations.clone(), cert.free_disposal.clone()),
            // Basket {0, 1} clears at 32 between the 30 bid and the 40 retained ask; good 1 at
            // the 5 ask and good 2 at the 12 ask are both marginal sellers; the unfilled
            // complete-set bid of 44 then forces `p_0 >= 44 - 5 - 12 = 27`.
            (vec![27, 5, 12], vec![2, 2, 0, 1, 2, 1, 0], vec![0, 0, 0]),
        );
        assert_eq!(solved.verified.net_basket_trades, vec![2, -2, 0, -2, 2, -2, 0]);
        assert_eq!(solved.verified.total_primal_welfare, 267);
        // Tight tree: the unfilled marginal complete-set bid pins `Phi_3 >= 44`; the good-2
        // seller's retained marginal lot pins `Phi_2 >= Phi_3 - 12`; the good-1 seller's pins
        // `Phi_1 >= Phi_2 - 5`.
        assert_eq!(
            solved.least_prefix_witness,
            vec![
                TightArc::OrderExpand { order_index: 6 },
                TightArc::OrderRelease { order_index: 5 },
                TightArc::OrderRelease { order_index: 3 },
            ]
        );
        assert_eq!(cert.dual_witnesses.iter().map(|d| d.indirect_utility).collect::<Vec<_>>(), vec![36, 16, 0, 0, 36, 0, 0]);
    }


    /// One good coupled to a facility (`R_s = 10`, `max_sets = 5`): the book clears only at
    /// `p* = R_s` with an interior `y* = 2`. One tick lower the venue would merge its full
    /// capacity, so `p* - 1` cannot clear even though demand there fits inside `S + y*`.
    #[test]
    fn single_good_least_price_accounts_for_elastic_facility_supply() {
        let orders = vec![UnimodularOrder::limit(BasketShape::SingleGood(0), OrderSide::Buy, 12, 4).unwrap()];
        let facility = Some(VenueSetFacility { set_price: 10, max_sets: 5 });
        let solved = solve_unimodular_equilibrium(1, &orders, &[2], facility).unwrap();
        let cert = &solved.certificate;
        assert_eq!((cert.prices.clone(), cert.venue_minted_sets, cert.lot_allocations.clone()), (vec![10], 2, vec![4]));
        assert_eq!(solved.least_prefix_witness, vec![TightArc::VenueMerge]);
        assert!(verify_walrasian_certificate(1, &orders, &[2], facility, cert, true).is_ok());

        // Without the facility the same book clears at 0 with free disposal impossible (demand
        // 4 > supply 2), so the price rises to the bid and the buyer is rationed.
        let alone = solve_unimodular_equilibrium(1, &orders, &[2], None).unwrap();
        assert_eq!((alone.certificate.prices.clone(), alone.certificate.lot_allocations.clone()), (vec![12], vec![2]));
        assert_eq!(alone.least_prefix_witness, vec![TightArc::OrderExpand { order_index: 0 }]);

        // A higher-than-least equilibrium price is refused by both least-price checks. Book:
        // one buyer at 9 for 1 lot, 1 lot of external supply; every price in 0..=9 clears.
        let slack = vec![UnimodularOrder::limit(BasketShape::SingleGood(0), OrderSide::Buy, 9, 1).unwrap()];
        let least = solve_unimodular_equilibrium(1, &slack, &[1], None).unwrap();
        assert_eq!(least.certificate.prices, vec![0]);
        let mut high = least.certificate.clone();
        high.prices = vec![6];
        high.dual_witnesses = vec![DualOrderWitness { indirect_utility: 3 }];
        assert!(verify_walrasian_certificate(1, &slack, &[1], None, &high, false).is_ok());
        assert_eq!(
            verify_walrasian_certificate(1, &slack, &[1], None, &high, true),
            Err(ClearingError::NotLeastClearingPrice)
        );
        assert_eq!(
            verify_least_prefix_witness(1, &slack, None, &high, &least.least_prefix_witness),
            Err(ClearingError::NotLeastClearingPrice)
        );
    }

    /// Facility in both directions on a multi-good book, and supply that cannot be met.
    #[test]
    fn facility_mints_and_merges_and_negative_supply_is_reported_infeasible() {
        // Same candidate-first orders as the browser's order-quotes.test.mjs.
        // Trading at the limit adds no welfare. Volume and then arc order decide who fills.
        let leg = |i, side, limit| UnimodularOrder::limit(BasketShape::SingleGood(i), side, limit, 1).unwrap();
        let bid = leg(0, OrderSide::Buy, 10);
        let ask = leg(0, OrderSide::Sell, 10);
        let tied = solve_unimodular_equilibrium(1, &[bid.clone(), bid, ask], &[0], None).unwrap();
        assert_eq!(tied.verified.net_basket_trades, [1, 0, -1]);
        assert_eq!(tied.certificate.prices, [10]);

        let legs = [leg(0, OrderSide::Sell, 40), leg(1, OrderSide::Sell, 60)];
        let sets = Some(VenueSetFacility { set_price: 100, max_sets: 1 << 20 });
        let at_par = solve_unimodular_equilibrium(2, &legs, &[0, 0], sets).unwrap();
        assert_eq!(at_par.verified.net_basket_trades, [-1, -1]);
        assert_eq!(at_par.certificate.venue_minted_sets, -1);
        assert_eq!(at_par.certificate.prices, [40, 60]);

        let facility = Some(VenueSetFacility { set_price: 100, max_sets: 3 });
        // Complete-set bid above `R_s`: the venue mints to its bound and the price settles at
        // the bid only once capacity binds.
        let rich = vec![UnimodularOrder::limit(BasketShape::CompleteSet, OrderSide::Buy, 130, 5).unwrap()];
        let minted = solve_unimodular_equilibrium(2, &rich, &[0, 0], facility).unwrap();
        assert_eq!(minted.certificate.venue_minted_sets, 3);
        assert_eq!(minted.certificate.lot_allocations, vec![3]);
        assert_eq!(minted.certificate.prices.iter().sum::<i64>(), 130);

        // Complete sets offered below `R_s`: the venue merges them, paying `R_s` per set.
        let cheap = vec![UnimodularOrder::limit(BasketShape::CompleteSet, OrderSide::Sell, 60, 5).unwrap()];
        let merged = solve_unimodular_equilibrium(2, &cheap, &[0, 0], facility).unwrap();
        assert_eq!(merged.certificate.venue_minted_sets, -3);
        assert_eq!(merged.certificate.lot_allocations, vec![2]);
        assert_eq!(merged.certificate.prices.iter().sum::<i64>(), 60);
        assert_eq!(merged.verified.effective_supply_per_good, vec![2, 2]);

        // A short position of 2 on good 1 that nothing covers.
        assert_eq!(
            solve_unimodular_equilibrium(2, &[], &[0, -2], None).map(|s| s.certificate),
            Err(ClearingError::InfeasibleSupply { good: 1 })
        );
        // The facility can cover it by minting 2 sets; good 0's surplus is disposed of at 0.
        let covered = solve_unimodular_equilibrium(2, &[], &[0, -2], facility).unwrap();
        assert_eq!(covered.certificate.venue_minted_sets, 2);
        assert_eq!(covered.certificate.free_disposal, vec![2, 0]);
        assert_eq!(covered.certificate.prices, vec![0, 100]);
        // Beyond its capacity it cannot.
        assert_eq!(
            solve_unimodular_equilibrium(2, &[], &[0, -4], facility).map(|s| s.certificate),
            Err(ClearingError::InfeasibleSupply { good: 1 })
        );
        assert_eq!(
            solve_unimodular_equilibrium(2, &[], &[0], None).map(|s| s.certificate),
            Err(ClearingError::InvalidDimensions)
        );
    }

    /// Lot sizes near `2^62` exercise every scaling phase and the `i128` flow arithmetic.
    #[test]
    fn capacity_scaling_handles_lot_sizes_near_the_u64_range() {
        let big = 1u64 << 62;
        let orders = vec![
            UnimodularOrder::limit(BasketShape::SingleGood(0), OrderSide::Buy, 9, big + 12_345).unwrap(),
            UnimodularOrder::limit(BasketShape::SingleGood(0), OrderSide::Sell, 4, big).unwrap(),
            UnimodularOrder::limit(BasketShape::SingleGood(0), OrderSide::Sell, 7, big / 3).unwrap(),
        ];
        let solved = solve_unimodular_equilibrium(1, &orders, &[0], None).unwrap();
        // Demand `big + 12_345` exceeds both sellers' `big + big / 3`? No: it is smaller, so the
        // dearer seller is marginal at its ask of 7 and retains what the buyer does not take.
        assert_eq!(solved.certificate.prices, vec![7]);
        assert_eq!(solved.certificate.lot_allocations, vec![big + 12_345, 0, big / 3 - 12_345]);
        assert_eq!(solved.verified.net_basket_trades.iter().sum::<i128>(), 0);
    }

    /// `M = 4,000` orders over `K = 32` goods with buyers, sellers, multi-tier valuations and a
    /// facility. Prints the solve and verify times; run with `--release --nocapture` to read them.
    #[test]
    fn large_book_solves_and_verifies() {
        let mut rng = Rng(0xB16B_00C5);
        let k = 32usize;
        let orders: Vec<UnimodularOrder> = (0..4_000)
            .map(|_| {
                let side = if rng.below(5) < 2 { OrderSide::Sell } else { OrderSide::Buy };
                let basket = random_basket(&mut rng, k);
                let (l, r) = basket.span(k).unwrap();
                let width = (r - l + 1) as u64;
                let top = width * (20 + rng.below(40));
                let tiers = vec![
                    ValuationTier { limit_price: top as i64, lots: 1 + rng.below(50) },
                    ValuationTier { limit_price: (top / 2) as i64, lots: rng.below(50) },
                ];
                UnimodularOrder::concave(basket, side, tiers).unwrap()
            })
            .collect();
        let supply: Vec<i64> = (0..k).map(|_| rng.below(200) as i64).collect();
        let facility = Some(VenueSetFacility { set_price: 1_100, max_sets: 500 });

        let started = std::time::Instant::now();
        let solved = solve_unimodular_equilibrium(k, &orders, &supply, facility).unwrap();
        let solve_time = started.elapsed();
        let started = std::time::Instant::now();
        let verified =
            verify_walrasian_certificate(k, &orders, &supply, facility, &solved.certificate, false).unwrap();
        verify_least_prefix_witness(k, &orders, facility, &solved.certificate, &solved.least_prefix_witness).unwrap();
        let verify_time = started.elapsed();
        eprintln!(
            "M = {}, K = {k}: solve {solve_time:?}, verify {verify_time:?}, welfare {}, y* = {}",
            orders.len(),
            verified.total_primal_welfare,
            solved.certificate.venue_minted_sets
        );
        assert_eq!(verified, solved.verified);
        assert!(mechanised::cert_valid(k, &orders, &supply, facility, &solved.certificate));
        assert!(solved.certificate.prices.iter().any(|&p| p > 0));
    }
}
