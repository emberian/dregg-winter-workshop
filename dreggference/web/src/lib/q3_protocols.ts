// SPDX-License-Identifier: AGPL-3.0-or-later
// claims::key_dealer_states, partition_key::Basis and ScoringDealerState::quote_fill.
import type { ClaimMarket, ScoringDealer } from "../../wallet-ext/src/node.ts";
import { Q62, boundedDealerLoss, evalBSplineBasisQ62, lmsrValue, quoteWashInvariantFee } from "../quoting.ts";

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
  if (!Number.isInteger(degree) || degree < 0 || degree > 3 || k <= degree || k > 32 ||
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

export function dealerGrid(of: ClaimMarket["of"]) {
  const k = of.legs.length, q = uint(of.q);
  if (!q || k < 2 || k > 32) throw new Error("Unsupported dealer terms.");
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
    // Ranges pay one leg in full. Other non-knot shapes use the categorical envelope.
    for (let i = 0; i < k; i++) states.push(of.legs.map((_, j) => i === j ? Q62 : 0n));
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
  return basis.reduce((sum, w, i) => sum + ((w * prices[i]!) >> 62n), 0n);
}

export type Fill = { receive: bigint[]; deliver: bigint[] };
export type DealerQuote = {
  dealer: string; debit: string; fee: string; netLamportsIntoDealer: string;
  potentialBefore: string; potentialAfter: string; inventoryAfter: string[]; current: ScoringDealer;
};

/** receive and deliver are from the dealer's perspective. No implicit set minting. */
export function quoteDealer(d: ScoringDealer, states: readonly (readonly bigint[])[], fill: Fill): DealerQuote {
  const b = uint(d.b, Q62), inv = d.inventory.map(v => uint(v)), cash = uint(d.cash);
  if (!b || !inv.length || inv.length > 32 || d.stateCount !== states.length ||
      fill.receive.length !== inv.length || fill.deliver.length !== inv.length ||
      states.some(row => row.length !== inv.length || row.reduce((s, x) => s + uint(x, Q62), 0n) !== Q62))
    throw new Error("This dealer has a different payoff matrix.");
  if (foundingSubsidy(b, states.length) !== uint(d.subsidy)) throw new Error("The dealer subsidy does not match these terms.");
  const value = (v: bigint[]) => lmsrValue(b, states.map(row => row.reduce((s, p, i) => s + p * v[i]!, 0n) >> 62n));
  const before = value(inv);
  if (cash + before !== BigInt(d.potential) || cash + before < 0n) throw new Error("Cannot reproduce this dealer’s current potential.");
  const next = inv.map((v, i) => {
    const available = uint(v + uint(fill.receive[i]!)), out = uint(fill.deliver[i]!);
    if (out > available) throw new Error("The dealer holds too few of this claim.");
    return available - out;
  });
  if (!next.includes(0n)) throw new Error("At least one dealer inventory must stay at zero.");
  const after = value(next), debit = after - before;
  const fee = uint(quoteWashInvariantFee(inv.map((v, i) => v - next[i]!), uint(d.kappaBps), uint(d.kappaPrimeBps)).feeAtoms);
  const gain = fee - debit;
  if (cash + gain < 0n) throw new Error("This trade exceeds the dealer’s available cash.");
  return { dealer: d.address, debit: String(debit), fee: String(fee), netLamportsIntoDealer: String(gain),
    potentialBefore: String(cash + before), potentialAfter: String(cash + gain + after), inventoryAfter: next.map(String), current: d };
}
