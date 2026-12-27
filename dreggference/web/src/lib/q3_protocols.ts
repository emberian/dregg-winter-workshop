// SPDX-License-Identifier: AGPL-3.0-or-later
// claims::key_dealer_states, partition_key::Basis and ScoringDealerState::quote_fill.
import type { ClaimMarket, ScoringDealer } from "../../wallet-ext/src/node.ts";
import { Q62, boundedDealerLoss, evalBSplineBasisQ62, exp2NegQ62, listMinBigInt, lmsrExponentialsQ62, log2CeilQ62, normalizeDealerInventory, quoteWashInvariantFee } from "../quoting.ts";

export type { ScoringDealer, DarkLadder, PolytopeCover } from "../../wallet-ext/src/node.ts";
export { Q62 };
export const U64_MAX = (1n << 64n) - 1n;

export function uint(value: string | bigint, max = U64_MAX): bigint {
  if (typeof value !== "bigint" && (typeof value !== "string" || !/^(0|[1-9]\d{0,19})$/.test(value))) throw new Error("Enter a whole unsigned amount.");
  const n = BigInt(value);
  if (n < 0n || n > max) throw new Error("Amount outside the ledger range.");
  return n;
}

export function splineBasis(knots: readonly bigint[], degree: number, x: bigint) {
  const k = knots.length - degree - 1;
  if (!Number.isInteger(degree) || degree < 0 || degree > 3 || k <= degree || k > 64 ||
      knots[degree]! >= knots[k]! || knots.some((n, i) => i > 0 && n < knots[i - 1]!))
    throw new Error("Invalid spline knots or degree.");
  return evalBSplineBasisQ62(knots, degree, x);
}

// Round cumulative sums twice, first into payout lamports and then into Q62.
// This preserves both the full set and the exact outcome of every leg.
function apportion(weights: readonly bigint[], denom: bigint, target: bigint) {
  let sum = 0n, prior = 0n;
  return weights.map(w => {
    sum += w;
    const end = sum * target / denom, part = end - prior;
    prior = end;
    return part;
  });
}

// Match partition_key::bumps, including the clipped end cell. Round into
// integer collateral before lifting the payout back into Q62.
function forecast(cells: number, width: bigint, degree: number, x: bigint, q: bigint) {
  const cell = Math.min(Number(x / width), cells - 1), r = x - BigInt(cell) * width;
  let w = [1n], mass = 1n;
  for (let n = 0; n < degree; ++n) {
    const next = Array<bigint>(w.length + 1).fill(0n);
    w.forEach((a, i) => {
      next[i] = next[i]! + (BigInt(i + 1) * width - r) * a;
      next[i + 1] = next[i + 1]! + (r + BigInt(n - i) * width) * a;
    });
    w = next;
    mass *= BigInt(n + 1) * width;
  }
  return apportion(Array.from({ length: cells + degree }, (_, i) => w[i - cell] ?? 0n), mass, q);
}

export function dealerGrid(of: ClaimMarket["of"], stateCount?: number) {
  const k = of.legs.length, q = uint(of.q);
  if (!q || k < 2 || k > 64) throw new Error("Unsupported dealer terms.");
  const states: bigint[][] = [], samples: { x: bigint; basis: bigint[]; payout: bigint[] }[] = [];
  let spline: { degree: number; knots: bigint[] } | undefined;
  if ("curve" in of.shape) {
    const { degree, knots: raw, step } = of.shape.curve;
    const max = (1n << 63n) - 1n, knots = raw.map(x => uint(x, max)), spacing = uint(step, max);
    const lo = knots[degree], hi = knots[k];
    if (!spacing || knots.length !== k + degree + 1 || lo === undefined || hi === undefined ||
        hi <= lo || (hi - lo) / spacing >= 256n || knots.some(n => (n - lo) % spacing !== 0n))
      throw new Error("Invalid settlement grid.");
    spline = { degree, knots };
    for (let x = lo; x <= hi; x += spacing) {
      const basis = splineBasis(knots, degree, x), payout = apportion(basis, Q62, q);
      samples.push({ x, basis, payout });
      states.push(apportion(payout, q, Q62));
    }
  } else {
    if ("forecast" in of.shape) {
      const { cells, degree, width } = of.shape.forecast, h = uint(width);
      if (!Number.isInteger(cells) || !Number.isInteger(degree) || !h || cells < 1 || degree < 0 || degree > 4 || cells + degree !== k)
        throw new Error("Invalid forecast grid.");
      const end = BigInt(cells) * h;
      if (end < 511n) for (let x = 0n; x <= end; ++x)
        states.push(apportion(forecast(cells, h, degree, x, q), q, Q62));
    } else if ("loan" in of.shape) {
      const unit = uint(of.shape.loan.unit), debts = of.shape.loan.owed.map(s => uint(uint(s) * unit));
      if (!unit || debts.length + 1 !== k || debts.some((n,i) => i > 0 && n < debts[i-1]!)) throw new Error("Invalid loan.");
      let x = 0n;
      for (;;) {
        const ceil = (a: bigint, b: bigint) => (a + b - 1n) / b;
        const ends = debts.map(n => !n ? 0n : !x || n >= q * x ? q : ceil(n, x));
        const payout = [...ends, q].map((n,i) => n - (ends[i - 1] ?? 0n));
        states.push(apportion(payout, q, Q62));
        const jumps = ends.flatMap((n,i) => n > 1n ? [ceil(debts[i]!, n - 1n)] : []);
        if (!jumps.length) break;
        if (states.length >= 511) { states.length = 0; break; }
        x = jumps.reduce((a,b) => a < b ? a : b);
      }
    }
    // Previously seeded dealers, and domains too large to enumerate,
    // use the complete categorical envelope, never a partial grid.
    if (!states.length || (stateCount === k + 1 && states.length !== k)) {
      states.length = 0;
      for (let i = 0; i < k; i++) states.push(of.legs.map((_, j) => i === j ? Q62 : 0n));
    }
  }
  const failure = apportion(of.legs.map(() => 1n), BigInt(k), q);
  states.push(apportion(failure, q, Q62));
  return { states, samples, failure, spline };
}

export function foundingSubsidy(b: bigint, count: number) {
  if (!uint(b, Q62) || !Number.isInteger(count) || count < 1 || count > 512) throw new Error("Invalid liquidity or state count.");
  return uint(boundedDealerLoss(b, count));
}

export function densityQ62(basis: readonly bigint[], prices: readonly bigint[]) {
  if (basis.length !== prices.length) throw new Error("No projected prices for this curve.");
  return basis.reduce((sum, w, i) => sum + w * prices[i]!, 0n) >> 62n;
}

export type Fill = { receive: bigint[]; deliver: bigint[] };
export type DealerQuote = {
  dealer: string; debit: string; fee: string; netLamportsIntoDealer: string;
  potentialBefore: string; potentialAfter: string; inventoryAfter: string[]; current: ScoringDealer;
};

const dot = (row: readonly bigint[], inv: readonly bigint[]) =>
  row.reduce((s, p, i) => s + p * inv[i]!, 0n) >> 62n;

/** Validate the snapshot and compute its potential once per refresh, outside pointer events. */
export function prepareDealer(d: ScoringDealer, states: readonly (readonly bigint[])[]) {
  const b = uint(d.b, Q62), inv = d.inventory.map(v => uint(v)), cash = uint(d.cash);
  if (!b || inv.length < 2 || inv.length > 64 || d.stateCount !== states.length ||
      states.some(row => row.length !== inv.length || row.reduce((s, x) => s + uint(x, Q62), 0n) !== Q62))
    throw new Error("This dealer has a different payoff matrix.");
  if (foundingSubsidy(b, states.length) !== uint(d.subsidy)) throw new Error("The dealer subsidy does not match these terms.");
  // A moved spline handle touches only its support. Cache the costly Q62
  // exponentials by distance from the minimum, which can itself change.
  const exp = new Map<bigint, bigint>();
  // Maintain the unrounded dot products by leg. Each edit touches only the
  // ticks in that leg's support. Work before normalization so that changing
  // the minimum does not invalidate every column. Every row sums to one.
  const support = inv.map((_, i) => states.flatMap((row, j) => row[i] ? [j] : []));
  const dots = states.map(() => 0n);
  let previous = inv.map(() => 0n);
  const value = (v: bigint[]) => {
    if (exp.size > 2048) exp.clear();
    for (let i = 0; i < v.length; i++) {
      const change = v[i]! - previous[i]!;
      if (change) for (const j of support[i]!) dots[j] = dots[j]! + change * states[j]![i]!;
    }
    previous = v;
    const values = dots.map(x => x >> 62n);
    const low = listMinBigInt(values);
    let sum = 0n;
    for (const x of values) {
      const distance = x - low;
      let weight = exp.get(distance);
      if (!weight) exp.set(distance, weight = exp2NegQ62(b, distance));
      sum += weight;
    }
    return low - (b * log2CeilQ62(sum) + Q62 - 1n) / Q62;
  };
  const before = value(inv);
  if (cash + before !== BigInt(d.potential) || cash + before < 0n) throw new Error("Cannot reproduce this dealer’s current potential.");
  const kappa = uint(d.kappaBps), prime = uint(d.kappaPrimeBps);
  return (fill: Fill, bearer = true): DealerQuote => {
    if (fill.receive.length !== inv.length || fill.deliver.length !== inv.length) throw new Error("Missing trade legs.");
    const raw = inv.map((v, i) => {
      const available = v + uint(fill.receive[i]!), out = uint(fill.deliver[i]!);
      if (!bearer && out > uint(available)) throw new Error("The dealer holds too few of this claim.");
      return available - out;
    });
    // solana_squared::scoring_dealer::quote_bearer_fill. The transfer of whole
    // sets changes the trader's debit, but not the normalized dealer potential.
    const { normalizedInventoryAtoms: next, completeSetsMintedAtoms: minted } = normalizeDealerInventory(raw);
    if (!bearer && minted) throw new Error("At least one dealer inventory must stay at zero.");
    next.forEach(x => uint(x));
    const after = value(raw), debit = after - before;
    const fee = uint(quoteWashInvariantFee(inv.map((v, i) => v - next[i]!), kappa, prime).feeAtoms);
    const gain = fee - debit;
    if (cash + gain - minted < 0n) throw new Error("This trade exceeds the dealer’s available cash.");
    return { dealer: d.address, debit: String(debit), fee: String(fee), netLamportsIntoDealer: String(gain),
      potentialBefore: String(cash + before), potentialAfter: String(cash + before + fee), inventoryAfter: next.map(String), current: d };
  };
}

/** Strict, inventory-only fills for callers without bearer issuance. */
export function quoteDealer(d: ScoringDealer, states: readonly (readonly bigint[])[], fill: Fill) {
  return prepareDealer(d, states)(fill, false);
}

type Grid = ReturnType<typeof dealerGrid>;

/** Check the node's exposed prices against its sparse support to <1 Q62 unit.
 * The certificate uses the spline basis before settlement rounding. */
export function dealerHull(d: ScoringDealer, grid: Grid) {
  const k = d.inventory.length;
  if (!grid.spline || !d.dutchBookFree || d.pricesQ62.length !== k || !d.hullMass ||
      !d.hullAtoms.length || d.hullAtoms.length > k) return false;
  const mix = Array<bigint>(k).fill(0n);
  let mass = 0n;
  for (const a of d.hullAtoms) {
    const s = grid.samples.find(row => row.x === uint(a.world)), w = uint(a.weight);
    if (!s || !w) return false;
    mass += w;
    s.basis.forEach((n, i) => { mix[i] = mix[i]! + n * w; });
  }
  return String(mass) === d.hullMass && d.pricesQ62.every((p, i) => {
    const residual = mix[i]! - mass * uint(p, Q62);
    return -mass < residual && residual < mass;
  });
}

/** Indicative density after the trade. Keep all positive state weights instead
 * of compressing them into the node's rounded Carathéodory certificate. */
export function projectedPrices(grid: Grid, b: bigint, inv: bigint[]) {
  const weights = lmsrExponentialsQ62(b, grid.samples.map(s => dot(s.basis, inv)));
  const mass = weights.reduce((s, w) => s + w, 0n);
  return inv.map((_, i) => grid.samples.reduce((s, r, j) => s + weights[j]! * r.basis[i]!, 0n) / mass);
}
