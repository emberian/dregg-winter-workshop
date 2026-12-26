// SPDX-License-Identifier: AGPL-3.0-or-later
// Pure-BigInt Q62 / Q64.64 quoting in the browser, with no request to a node:
// 1. Q62 base-2 LMSR dealer over explicit outcome states (`PanZk.Zkvm.ScoringDealer`: `hullLmsrValue`, `hull_bounded_loss`), and the hull price certificate `checkHullPriceCert`
// 2. Non-uniform Cox–de Boor B-spline basis (`deg 0..3`)
// 3. `κG + κ'R` fee, which is zero on complete sets
// 4. `DarkLadder` bins by run length: `prefix_optimal` (`p·k = cost + discount`) and `tap_out`
// 5. Constant-product pool, concentrated pool, orderbook, and the basket hall cleared exactly as a circulation (`PanZk.Bushel.UnimodularClearing`)
// 6. A framed specimen and its verifier, for flipping bytes

export const Q62 = 1n << 62n;
export const Q62_MASK = Q62 - 1n;
/** Upper-bound slack on 62 floored squarings in `ScoringRuleV1.log2Ceil` (`128` Q62 ulps). */
export const LOG_SLACK = 128n;

/** Exact integer floor square root: `r * r <= n < (r + 1) * (r + 1)`. */
export function isqrt(n: bigint): bigint {
  if (n < 0n) throw new RangeError("isqrt requires non-negative bigint");
  if (n < 2n) return n;
  const bits = BigInt(n.toString(2).length);
  let x = 1n << ((bits + 1n) >> 1n);
  for (;;) {
    const y = (x + n / x) >> 1n;
    if (y >= x) return x;
    x = y;
  }
}

/**
 * `ScoringRuleV1.tableList` (`EXP2_NEG_TABLE_Q62`):
 * 63-entry Q62 floor square-root chain `table[k] = floor(2^62 * 2^(-2^(-k)))` for `k = 0..62`:
 * `table[0] = 2^61 = 2305843009213693952n`, `table[k + 1] = isqrt(table[k] * 2^62)`.
 */
export const EXP2_NEG_TABLE_Q62: readonly bigint[] = (() => {
  const table: bigint[] = [1n << 61n];
  for (let k = 0; k < 62; k++) {
    table.push(isqrt(table[k]! << 62n));
  }
  return table;
})();

export const ROOT_TABLE_63: readonly bigint[] = EXP2_NEG_TABLE_Q62;

/** `ScoringRuleV1.fracProduct`: `floor(2^62 * 2^(-fq / 2^62))` for `0 <= fq < 2^62`. */
export function fracProductNegQ62(fq: bigint): bigint {
  let acc = Q62;
  // The bits are read as two 31-bit numbers, so only a set bit costs a BigInt product. The products and their floors are the ones of the chain, in its order.
  const bits = fq & Q62_MASK;
  const high = Number(bits >> 31n);
  const low = Number(bits & 0x7fff_ffffn);
  for (let j = 0; j < 31; j++) {
    if ((high >>> (30 - j)) & 1) acc = (acc * EXP2_NEG_TABLE_Q62[j + 1]!) >> 62n;
  }
  for (let j = 31; j < 62; j++) {
    if ((low >>> (61 - j)) & 1) acc = (acc * EXP2_NEG_TABLE_Q62[j + 1]!) >> 62n;
  }
  return acc;
}

/**
 * `ScoringRuleV1.exp2Neg`: `Ê(d) = max(1, floor(2^62 * 2^(-d / b)))` for `d >= 0, b > 0`.
 * Fraction `(r * 2^62 + b - 1) / b` rounds UP so `2^(-d/b)` rounds DOWN at every step and never drops below `1`.
 */
export function exp2NegQ62(bAtoms: bigint, distanceAtoms: bigint): bigint {
  const b = bAtoms > 0n ? bAtoms : 1n;
  const d = distanceAtoms > 0n ? distanceAtoms : 0n;
  const n = d / b;
  const r = d % b;
  if (n >= 62n) return 1n;
  const fq = (r * Q62 + b - 1n) / b;
  if (fq >= Q62) {
    const shifted = Q62 >> (n + 1n);
    return shifted > 1n ? shifted : 1n;
  }
  const shifted = fracProductNegQ62(fq) >> n;
  return shifted > 1n ? shifted : 1n;
}

/** The largest whole part of an exponent that [`exp2Q62`] takes: its answer then has at most `62 + 1024 + 1` bits. */
export const EXP2_MAX_WHOLE = 1024n;

/**
 * `2^62 * 2^(xQ62 / 2^62)` for a signed Q62 exponent, never above the real value.
 * - `x <= 0`: [`exp2NegQ62`], which is at least `1`, so the answer for a very negative `x` is one unit and not zero.
 * - `x > 0` with whole part `n` and fraction `r`: `2^62 << n` when `r = 0`, and otherwise `fracProductNegQ62(2^62 - r) << (n + 1)`,
 *   since `2^(n + r/2^62) = 2^(n + 1) * 2^(-(2^62 - r)/2^62)`. The shift is exact, so the error is that of the product, shifted.
 * - `n > EXP2_MAX_WHOLE` is a `RangeError`: nothing is clamped.
 */
export function exp2Q62(xQ62: bigint): bigint {
  if (xQ62 <= 0n) {
    return exp2NegQ62(Q62, -xQ62);
  }
  const n = xQ62 >> 62n;
  if (n > EXP2_MAX_WHOLE) throw new RangeError(`exp2Q62 takes exponents up to ${EXP2_MAX_WHOLE}`);
  const r = xQ62 & Q62_MASK;
  if (r === 0n) return Q62 << n;
  return fracProductNegQ62(Q62 - r) << (n + 1n);
}

/**
 * `ScoringRuleV1.log2Ceil`: `L̂(s)` upper-bounded Q62 Base-2 logarithm for `s >= 2^62`
 * (62 floored squarings + `LOG_SLACK = 128n`).
 */
export function log2CeilQ62(sQ62: bigint): bigint {
  const s = sQ62 >= Q62 ? sQ62 : Q62;
  const bitLen = BigInt(s.toString(2).length - 1);
  const n = bitLen >= 62n ? bitLen - 62n : 0n;
  let x = s >> n;
  let frac = 0n;
  const twoOne = 2n * Q62;
  for (let j = 0; j < 62; j++) {
    const y = (x * x) / Q62;
    if (y >= twoOne) {
      frac += 1n << BigInt(61 - j);
      x = y >> 1n;
    } else {
      x = y;
    }
  }
  return n * Q62 + frac + LOG_SLACK;
}

/** General Q62 Base-2 logarithm `floor(log2(y / 2^62) * 2^62)` for `y > 0`. */
export function log2Q62(yQ62: bigint): bigint {
  if (yQ62 <= 0n) return -(62n << 62n);
  if (yQ62 >= Q62) return log2CeilQ62(yQ62) - LOG_SLACK;
  const bitLen = BigInt(yQ62.toString(2).length - 1);
  const intPart = bitLen - 62n;
  let z = yQ62 << (62n - bitLen);
  let frac = 0n;
  const twoQ62 = 2n << 62n;
  for (let k = 1; k <= 62; k++) {
    z = (z * z) >> 62n;
    if (z >= twoQ62) {
      z >>= 1n;
      frac |= 1n << BigInt(62 - k);
    }
  }
  return (intPart << 62n) + frac;
}

/** `ScoringRuleV1.listMin` over `bigint` coordinates. */
export function listMinBigInt(values: readonly bigint[]): bigint {
  if (values.length === 0) return 0n;
  let m = values[0]!;
  for (let i = 1; i < values.length; i++) {
    if (values[i]! < m) m = values[i]!;
  }
  return m;
}

/** `ScoringRuleV1.exponentials`: `Ê(inv_i - min(inv))` for each coordinate of dealer inventory `inv`. */
export function lmsrExponentialsQ62(bAtoms: bigint, dealerInventoryAtoms: readonly bigint[]): bigint[] {
  const m = listMinBigInt(dealerInventoryAtoms);
  return dealerInventoryAtoms.map(v => exp2NegQ62(bAtoms, v - m));
}

/** `ScoringRuleV1.liquidityCost`: `ceil(b * L̂(sum_i Ê(inv_i - m)) / 2^62)` in claim atoms. */
export function lmsrLiquidityCost(bAtoms: bigint, dealerInventoryAtoms: readonly bigint[]): bigint {
  if (dealerInventoryAtoms.length === 0 || bAtoms <= 0n) return 0n;
  const exps = lmsrExponentialsQ62(bAtoms, dealerInventoryAtoms);
  let sumExp = 0n;
  for (const e of exps) sumExp += e;
  return (bAtoms * log2CeilQ62(sumExp) + Q62 - 1n) / Q62;
}

/**
 * `ScoringRuleV1.lmsrValue` (`Ŵ(inv)`):
 * Concrete dominated integer potential `Ŵ(inv) = min(inv) - ceil(b * L̂(sum_i Ê(inv_i - min(inv))) / 2^62)`.
 * Satisfies exact translation equivariance `Ŵ(inv + c·1) === Ŵ(inv) + c` and dominance `Ŵ(inv) <= inv_i`.
 */
export function lmsrValue(bAtoms: bigint, dealerInventoryAtoms: readonly bigint[]): bigint {
  if (dealerInventoryAtoms.length === 0) return 0n;
  return listMinBigInt(dealerInventoryAtoms) - lmsrLiquidityCost(bAtoms, dealerInventoryAtoms);
}

/** Convert net-sold trader demand `q_sold` (`inv = -q_sold` up to complete sets) into normalized `dealerInventoryAtoms` (`min_i inv_i === 0n`). */
export function dealerInventoryFromNetDemand(netDemandAtoms: readonly bigint[]): bigint[] {
  if (netDemandAtoms.length === 0) return [];
  let maxQ = netDemandAtoms[0]!;
  for (const q of netDemandAtoms) if (q > maxQ) maxQ = q;
  return netDemandAtoms.map(q => maxQ - q);
}

/** Normalize a post-fill dealer inventory `inv - delta` by minting/merging `sets = -min_i(inv_i - delta_i)` complete sets so `min(nextInv) === 0n`. */
export function normalizeDealerInventory(rawInventoryAtoms: readonly bigint[]): {
  normalizedInventoryAtoms: bigint[];
  completeSetsMintedAtoms: bigint;
} {
  if (rawInventoryAtoms.length === 0) {
    return { normalizedInventoryAtoms: [], completeSetsMintedAtoms: 0n };
  }
  const m = listMinBigInt(rawInventoryAtoms);
  return {
    normalizedInventoryAtoms: rawInventoryAtoms.map(v => v - m),
    completeSetsMintedAtoms: -m,
  };
}

/** Exact `ceil(log2(k))` for worst-case Base-2 LMSR dealer loss `BoundedLoss <= ceil(b * log2(K))`. */
export function ceilLog2(k: number): bigint {
  if (k <= 1) return 0n;
  return BigInt((k - 1).toString(2).length);
}

/** `ScoringDealer.subsidyOf`: what a dealer over `count` states or legs is founded with, `-Ŵ(0, ..., 0) = ceil(b * L̂(count * 2^62) / 2^62)`, and the most it can lose. */
export function boundedDealerLoss(bAtoms: bigint, legs: number): bigint {
  if (legs <= 0 || bAtoms <= 0n) return 0n;
  return lmsrLiquidityCost(bAtoms, new Array<bigint>(legs).fill(0n));
}

/** Canonicalize non-negative weights so they sum identically to `targetSum` (`Q62`). */
function normalizeToSum(weights: readonly bigint[], targetSum: bigint): bigint[] {
  const n = weights.length;
  if (n === 0) return [];
  let total = 0n;
  for (const w of weights) total += w > 0n ? w : 0n;
  if (total <= 0n) {
    const base = targetSum / BigInt(n);
    const out = weights.map(() => base);
    out[0] = out[0]! + (targetSum - base * BigInt(n));
    return out;
  }
  const out: bigint[] = [];
  let acc = 0n;
  let bestIdx = 0;
  let bestVal = -1n;
  for (let i = 0; i < n; i++) {
    const w = weights[i]! > 0n ? weights[i]! : 0n;
    const scaled = (w * targetSum) / total;
    out.push(scaled);
    acc += scaled;
    if (w > bestVal) {
      bestVal = w;
      bestIdx = i;
    }
  }
  out[bestIdx] = out[bestIdx]! + (targetSum - acc);
  return out;
}

// --- Non-uniform B-spline basis (degrees 0..3) ---

/**
 * Build a clamped non-uniform knot vector of length `legs + degree + 1` from `interiorKnots`
 * inside `[domainMin, domainMax]`. Every point `x in [domainMin, domainMax]` satisfies partition of unity `sum_i B_{i,d}(x) = Q62`.
 */
export function buildClampedKnots(
  domainMin: bigint,
  domainMax: bigint,
  interiorKnots: readonly bigint[],
  degree: number,
): bigint[] {
  const d = Math.max(0, Math.min(3, Math.trunc(degree)));
  const hi = domainMax > domainMin ? domainMax : domainMin + 1n;
  const sorted = [...interiorKnots]
    .map(k => (k < domainMin ? domainMin : k > hi ? hi : k))
    .sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
  const knots: bigint[] = [];
  for (let i = 0; i <= d; i++) knots.push(domainMin);
  for (const k of sorted) knots.push(k);
  for (let i = 0; i <= d; i++) knots.push(hi);
  return knots;
}

/**
 * Exact integer Q62 Cox–de Boor evaluation of non-uniform B-Spline basis `B_{0..K-1, degree}(x)`.
 * Guaranteed non-negative and partition-of-unity exact: `sum_i B_i(x) === Q62`.
 */
export function evalBSplineBasisQ62(
  knots: readonly bigint[],
  degree: number,
  xRaw: bigint,
): bigint[] {
  const d = Math.max(0, Math.min(3, Math.trunc(degree)));
  const kCount = knots.length - d - 1;
  if (kCount <= 0) return [];
  const lo = knots[d]!;
  const hi = knots[kCount]!;
  const x = xRaw < lo ? lo : xRaw > hi ? hi : xRaw;

  // Find active knot span `span` in `[d, kCount - 1]` with `knots[span] <= x < knots[span + 1]` (or last non-empty span at `x === hi`).
  let span = d;
  if (x >= hi) {
    span = kCount - 1;
    while (span > d && knots[span]! === knots[span + 1]!) span--;
  } else {
    for (let i = d; i < kCount; i++) {
      if (x >= knots[i]! && x < knots[i + 1]!) {
        span = i;
        break;
      }
    }
  }

  let basis = new Array<bigint>(kCount + d).fill(0n);
  basis[span] = Q62;

  for (let p = 1; p <= d; p++) {
    const next = new Array<bigint>(kCount + d - p).fill(0n);
    for (let i = 0; i < next.length; i++) {
      let val = 0n;
      const denomL = knots[i + p]! - knots[i]!;
      if (denomL > 0n && basis[i]! > 0n) {
        val += ((x - knots[i]!) * basis[i]!) / denomL;
      }
      const denomR = knots[i + p + 1]! - knots[i + 1]!;
      if (denomR > 0n && basis[i + 1]! > 0n) {
        val += ((knots[i + p + 1]! - x) * basis[i + 1]!) / denomR;
      }
      next[i] = val > 0n ? val : 0n;
    }
    basis = next;
  }

  return normalizeToSum(basis.slice(0, kCount), Q62);
}

// --- Outcome states, the dealer's potential over them, and the hull of what they pay ---

/**
 * How an outcome `x` in `[lo, hi]` is one of the dealer's states:
 * - `"every-integer"`: every integer of the domain is a state.
 * - `"convex"`: the states are the knots, and what any `x` pays is a mixture of what two of them pay (degree 0, and degree 1 with distinct knots).
 * - `"ticks"`: the domain has more integers than states, and `x` settles as the largest tick that is not above it.
 */
export type Settlement = "every-integer" | "convex" | "ticks";

export type OutcomeStates = {
  legs: number;
  degree: number;
  lo: bigint;
  hi: bigint;
  settlement: Settlement;
  /** A coordinate for each state, ascending. */
  xs: readonly bigint[];
  /** What each leg pays in each state, in Q62: every row sums to `2^62`, and no two rows are equal. */
  payoffsQ62: readonly (readonly bigint[])[];
};

/** States a dealer has at most, unless it is asked for another number. A domain of up to that many integers has each of them as a state. */
export const DEFAULT_MAX_STATES = 257;

const TWO_62 = 2 ** 62;

type States = OutcomeStates & {
  maxStates: number;
  /** Every coordinate before equal rows were merged, ascending, and the state of each. */
  coords: readonly bigint[];
  stateOfCoord: readonly number[];
  /** `payoffsQ62` as doubles in `[0, 1]`, row after row: what the search for a support chooses by. */
  rows: Float64Array;
};

let statesKey = "";
let statesKept: States | undefined;

function statesOf(knots: readonly bigint[], degreeRaw: number, maxStatesRaw: number): States {
  const degree = Math.max(0, Math.min(3, Math.trunc(degreeRaw)));
  const maxStates = Math.max(2, Math.trunc(maxStatesRaw));
  const key = `${degree}|${maxStates}|${knots.join(",")}`;
  if (statesKept && statesKey === key) return statesKept;
  const legs = Math.max(0, knots.length - degree - 1);
  const lo = knots[degree] ?? 0n;
  const hi = legs > 0 && knots[legs]! > lo ? knots[legs]! : lo;
  let settlement: Settlement;
  let coords: bigint[] = [];
  let distinctSpans = true;
  for (let i = degree; i < legs; i++) if (knots[i]! >= knots[i + 1]!) distinctSpans = false;
  if (legs === 0) {
    settlement = "convex";
  } else if (degree === 0) {
    settlement = "convex";
    for (let i = 0; i < legs; i++) if (knots[i]! < knots[i + 1]!) coords.push(knots[i]!);
    if (coords.length === 0) coords.push(lo);
  } else if (degree === 1 && distinctSpans) {
    settlement = "convex";
    for (let i = 1; i <= legs; i++) coords.push(knots[i]!);
  } else if (hi - lo < BigInt(maxStates)) {
    settlement = "every-integer";
    for (let x = lo; x <= hi; x++) coords.push(x);
  } else {
    settlement = "ticks";
    const seen = new Set<bigint>();
    for (let m = 0; m < maxStates; m++) seen.add(lo + ((hi - lo) * BigInt(m)) / BigInt(maxStates - 1));
    for (const k of knots) if (k >= lo && k <= hi) seen.add(k);
    coords = [...seen].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
  }
  const xs: bigint[] = [];
  const payoffsQ62: bigint[][] = [];
  const stateOfCoord: number[] = [];
  const known = new Map<string, number>();
  for (const x of coords) {
    const pay = evalBSplineBasisQ62(knots, degree, x);
    const name = pay.join(",");
    let at = known.get(name);
    if (at === undefined) {
      at = xs.length;
      known.set(name, at);
      xs.push(x);
      payoffsQ62.push(pay);
    }
    stateOfCoord.push(at);
  }
  const rows = new Float64Array(xs.length * legs);
  for (let s = 0; s < xs.length; s++) for (let i = 0; i < legs; i++) rows[s * legs + i] = Number(payoffsQ62[s]![i]!) / TWO_62;
  statesKey = key;
  statesKept = { legs, degree, lo, hi, settlement, xs, payoffsQ62, maxStates, coords, stateOfCoord, rows };
  return statesKept;
}

/** The states a dealer of these knots has: what its potential sums over, and what an outcome settles as. */
export function outcomeStates(knots: readonly bigint[], degree: number, maxStates = DEFAULT_MAX_STATES): OutcomeStates {
  const { legs, degree: d, lo, hi, settlement, xs, payoffsQ62 } = statesOf(knots, degree, maxStates);
  return { legs, degree: d, lo, hi, settlement, xs, payoffsQ62 };
}

function settled(st: States, knots: readonly bigint[], xRaw: bigint): readonly bigint[] {
  const x = xRaw < st.lo ? st.lo : xRaw > st.hi ? st.hi : xRaw;
  if (st.settlement === "convex" || st.coords.length === 0) return evalBSplineBasisQ62(knots, st.degree, x);
  if (st.settlement === "every-integer") return st.payoffsQ62[st.stateOfCoord[Number(x - st.lo)]!]!;
  let a = 0;
  let b = st.coords.length - 1;
  while (a < b) {
    const mid = (a + b + 1) >> 1;
    if (st.coords[mid]! <= x) a = mid;
    else b = mid - 1;
  }
  return st.payoffsQ62[st.stateOfCoord[a]!]!;
}

/** What each leg pays, in Q62, when the outcome is `x`. For `"every-integer"` and `"ticks"` it is a state's row; for `"convex"` it is the basis at `x`, a mixture of two rows. */
export function settledPayoffQ62(knots: readonly bigint[], degree: number, x: bigint, maxStates = DEFAULT_MAX_STATES): readonly bigint[] {
  return settled(statesOf(knots, degree, maxStates), knots, x);
}

/** `ScoringDealer.stateInventory`: the claims of an inventory in one state, `floor(<inv, pay> / 2^62)`. An inventory that is short a leg counts as zero there. */
function stateInventories(st: States, inventoryAtoms: readonly bigint[]): bigint[] {
  return st.payoffsQ62.map(pay => {
    let dot = 0n;
    for (let i = 0; i < st.legs; i++) dot += (inventoryAtoms[i] ?? 0n) * pay[i]!;
    return dot >> 62n;
  });
}

/** Integers near `numerators[i] / total` that sum to `2^62`, each within one unit of its quotient. `numerators` sum to `total * 2^62`. */
function apportion(numerators: readonly bigint[], total: bigint): bigint[] {
  const out = numerators.map(n => n / total);
  let short = Q62;
  for (const q of out) short -= q;
  const byRemainder = numerators
    .map((n, i) => ({ i, r: n % total }))
    .sort((a, b) => (a.r > b.r ? -1 : a.r < b.r ? 1 : a.i - b.i));
  for (let j = 0; j < byRemainder.length && short > 0n; j++, short--) out[byRemainder[j]!.i] = out[byRemainder[j]!.i]! + 1n;
  return out;
}

type Side = {
  stateInventoryAtoms: bigint[];
  weightsQ62: bigint[];
  /** `ScoringDealer.hullLmsrValue`. */
  potentialAtoms: bigint;
  /** The weight of each state, as parts of `2^62`. */
  massQ62: bigint[];
  /** The gradient of the potential: the weighted mean of the states' rows. */
  pricesQ62: bigint[];
};

function sideOf(st: States, inventoryAtoms: readonly bigint[], bAtoms: bigint): Side {
  const stateInventoryAtoms = stateInventories(st, inventoryAtoms);
  if (st.xs.length === 0) return { stateInventoryAtoms, weightsQ62: [], potentialAtoms: 0n, massQ62: [], pricesQ62: [] };
  const weightsQ62 = lmsrExponentialsQ62(bAtoms, stateInventoryAtoms);
  let total = 0n;
  for (const w of weightsQ62) total += w;
  const potentialAtoms = listMinBigInt(stateInventoryAtoms) - (bAtoms * log2CeilQ62(total) + Q62 - 1n) / Q62;
  const numerators = new Array<bigint>(st.legs).fill(0n);
  for (let s = 0; s < weightsQ62.length; s++) {
    const pay = st.payoffsQ62[s]!;
    const w = weightsQ62[s]!;
    for (let i = 0; i < st.legs; i++) numerators[i] = numerators[i]! + w * pay[i]!;
  }
  return { stateInventoryAtoms, weightsQ62, potentialAtoms, massQ62: normalizeToSum(weightsQ62, Q62), pricesQ62: apportion(numerators, total) };
}

// --- The hull price certificate ---

export type HullSupportVertex = {
  x: bigint;
  weightQ62: bigint;
  payoffQ62: readonly bigint[];
};

export type HullPriceCert = {
  /** The candidate is a price vector, and a mixture of at most `maxAllowedRank` states gives it back to within `toleranceQ62`. */
  valid: boolean;
  dutchBookFree: boolean;
  /** The support passes `ScoringDealer.checkHullPriceCert` as it is, with nothing rounded ([`verifyHullAtoms`]). */
  exact: boolean;
  caratheodoryRank: number;
  maxAllowedRank: number;
  weightsSumQ62: bigint;
  /** The prices that were checked. */
  candidatePricesQ62: readonly bigint[];
  /** The dealer's own marginal prices over its states, which a check without a candidate is of. */
  hullPricesQ62: readonly bigint[];
  /** The prices of an LMSR over the legs alone, which at degree 2 and 3 need not be in the hull. */
  rawSimplexPricesQ62: readonly bigint[];
  /** `max_i |candidate_i - sum_r weight_r * payoff_i(x_r) / 2^62|`, rounded up to a whole unit of Q62. Zero when the mixture is the candidate exactly. */
  kktDualGapQ62: bigint;
  /** A mixture is written with weights in Q62, and so is a price: this is what that rounding can come to. */
  toleranceQ62: bigint;
  stateCount: number;
  support: readonly HullSupportVertex[];
};

/** `2^62 * candidate_i - sum_r weight_r * payoff_i(x_r)` for each leg. */
function mixtureResidual(st: States, candidate: readonly bigint[], cols: readonly number[], weights: readonly bigint[]): bigint[] {
  const out = candidate.map(c => c * Q62);
  for (let r = 0; r < cols.length; r++) {
    const pay = st.payoffsQ62[cols[r]!]!;
    for (let i = 0; i < st.legs; i++) out[i] = out[i]! - weights[r]! * pay[i]!;
  }
  return out;
}

/**
 * States and weights in Q62, summing to `2^62`, whose mixture is `candidate` or as near to it as was found, and how far it really is.
 *
 * It is the simplex method for `B w + s - t = candidate` with `w, s, t >= 0`, least in the sum of `s` and `t`, where the columns of `B` are
 * the states' rows: since every row sums to `2^62` and so does the candidate, `w` sums to one when nothing is left over, and what is left over
 * is how far the candidate is from the mixture, leg by leg. The basis starts as one slack a leg, and a column comes in while it lowers what
 * the slacks hold. A basis has `legs` columns, so no more states than that have a weight. Its inverse is kept as integers over one
 * denominator, so a weight is an exact fraction and nothing is lost to conditioning. Doubles choose which column to try, and whether it
 * helps is then computed exactly: a choice that was wrong costs a try, and a candidate that is not found to be in the hull is refused.
 */
function fitHull(st: States, candidate: readonly bigint[]): { cols: number[]; weights: bigint[]; gapQ62: bigint } {
  const legs = st.legs;
  const states = st.xs.length;
  /** The column that is basic in each row: a state, or `-1 - k` for what leg `k` has over the mixture, or `-1 - legs - k` for what it has under it. */
  const basis = Array.from({ length: legs }, (_, i) => -1 - i);
  let den = 1n;
  const inv: bigint[][] = Array.from({ length: legs }, (_, i) => Array.from({ length: legs }, (_, j) => (i === j ? 1n : 0n)));
  const held = [...candidate];
  const basic = new Uint8Array(states);
  const tried = new Uint8Array(states);
  const slackTried = new Uint8Array(2 * legs);
  const slope = new Float64Array(legs);
  const column = new Array<bigint>(legs).fill(0n);
  for (let pivots = 0, tries = 0; pivots < 8 * legs + 32 && tries < 4 * states + 64; tries++) {
    if (!basis.some((s, i) => s < 0 && held[i] !== 0n)) break;
    // What a unit of each leg takes off the slacks, as doubles: the sum of the slacks' rows of the inverse.
    const bits = den.toString(2).length;
    const down = bits > 900 ? BigInt(bits - 900) : 0n;
    const denominator = Number(den >> down);
    slope.fill(0);
    for (let i = 0; i < legs; i++) {
      if (basis[i]! >= 0) continue;
      for (let j = 0; j < legs; j++) slope[j] = slope[j]! + Number(inv[i]![j]! >> down) / denominator;
    }
    let size = 1;
    for (let j = 0; j < legs; j++) size += Math.abs(slope[j]!);
    let best: number | undefined;
    let most = 1e-12 * size;
    for (let s = 0; s < states; s++) {
      if (basic[s] || tried[s]) continue;
      let gain = 0;
      for (let j = 0; j < legs; j++) gain += slope[j]! * st.rows[s * legs + j]!;
      if (gain > most) {
        most = gain;
        best = s;
      }
    }
    // A slack costs one for each unit of it, which a state does not.
    for (let k = 0; k < 2 * legs; k++) {
      if (slackTried[k] || basis.includes(-1 - k)) continue;
      const gain = (k < legs ? slope[k]! : -slope[k - legs]!) - 1;
      if (gain > most) {
        most = gain;
        best = -1 - k;
      }
    }
    if (best === undefined) break;
    let gain = best < 0 ? -den : 0n;
    for (let i = 0; i < legs; i++) {
      let v = 0n;
      if (best >= 0) {
        const pay = st.payoffsQ62[best]!;
        for (let j = 0; j < legs; j++) v += inv[i]![j]! * pay[j]!;
      } else {
        v = -1 - best < legs ? inv[i]![-1 - best]! : -inv[i]![-1 - best - legs]!;
      }
      column[i] = v;
      if (basis[i]! < 0) gain += v;
    }
    // The row that runs out first, and among equals a slack's.
    let row = -1;
    for (let i = 0; i < legs; i++) {
      if (column[i]! <= 0n) continue;
      if (row < 0) {
        row = i;
        continue;
      }
      const [a, b] = [held[i]! * column[row]!, held[row]! * column[i]!];
      if (a < b || (a === b && basis[i]! < 0 && basis[row]! >= 0)) row = i;
    }
    if (gain <= 0n || row < 0) {
      if (best >= 0) tried[best] = 1;
      else slackTried[-1 - best] = 1;
      continue;
    }
    const pivot = column[row]!;
    for (let i = 0; i < legs; i++) {
      if (i === row || column[i] === 0n) continue;
      for (let j = 0; j < legs; j++) inv[i]![j] = (pivot * inv[i]![j]! - column[i]! * inv[row]![j]!) / den;
      held[i] = (pivot * held[i]! - column[i]! * held[row]!) / den;
    }
    // A row whose entry in the column is zero is only rescaled to the new denominator.
    for (let i = 0; i < legs; i++) {
      if (i === row || column[i] !== 0n) continue;
      for (let j = 0; j < legs; j++) inv[i]![j] = (pivot * inv[i]![j]!) / den;
      held[i] = (pivot * held[i]!) / den;
    }
    den = pivot;
    if (basis[row]! >= 0) basic[basis[row]!] = 0;
    basis[row] = best;
    if (best >= 0) basic[best] = 1;
    tried.fill(0);
    slackTried.fill(0);
    pivots++;
  }

  let cols: number[] = [];
  const parts: bigint[] = [];
  let total = 0n;
  for (let i = 0; i < legs; i++) {
    if (basis[i]! < 0 || held[i]! <= 0n) continue;
    cols.push(basis[i]!);
    parts.push(held[i]! * Q62);
    total += held[i]!;
  }
  let weights: bigint[];
  if (cols.length === 0) {
    // Nothing came in: the state nearest to the candidate, alone.
    let nearest = 0;
    let least = Infinity;
    for (let s = 0; s < states; s++) {
      let off = 0;
      for (let j = 0; j < legs; j++) off += Math.abs(st.rows[s * legs + j]! - Number(candidate[j]!) / TWO_62);
      if (off < least) {
        least = off;
        nearest = s;
      }
    }
    cols = [nearest];
    weights = [Q62];
  } else {
    weights = apportion(parts, total);
    const kept = cols.map((c, r) => ({ c, w: weights[r]! })).filter(a => a.w > 0n);
    cols = kept.map(a => a.c);
    weights = kept.map(a => a.w);
  }
  let gapQ62 = 0n;
  for (const v of mixtureResidual(st, candidate, cols, weights)) {
    const off = ((v < 0n ? -v : v) + Q62 - 1n) / Q62;
    if (off > gapQ62) gapQ62 = off;
  }
  return { cols, weights, gapQ62 };
}

/**
 * `ScoringDealer.checkHullPriceCert`, as it is checked where it counts: at most `k` atoms, each of a positive weight, and for every leg
 * `mass * price_j = sum over atoms of weight * payoff_j(x)`, where an atom's payoff is computed here from the knots.
 */
export function verifyHullAtoms(
  knots: readonly bigint[],
  degree: number,
  pricesQ62: readonly bigint[],
  atoms: readonly { x: bigint; weight: bigint }[],
  k: number,
  maxStates = DEFAULT_MAX_STATES,
): boolean {
  let mass = 0n;
  for (const a of atoms) {
    if (a.weight <= 0n) return false;
    mass += a.weight;
  }
  if (atoms.length > k || mass <= 0n) return false;
  const st = statesOf(knots, degree, maxStates);
  const got = new Array<bigint>(pricesQ62.length).fill(0n);
  for (const a of atoms) {
    const pay = settled(st, knots, a.x);
    for (let j = 0; j < got.length; j++) got[j] = got[j]! + a.weight * (pay[j] ?? 0n);
  }
  return pricesQ62.every((p, j) => mass * p === got[j]);
}

function certOf(st: States, knots: readonly bigint[], side: Side, rawSimplexPricesQ62: readonly bigint[], candidate: readonly bigint[]): HullPriceCert {
  const legs = st.legs;
  const maxAllowedRank = legs + 1;
  // A candidate within a unit of the hull in each leg is that many units from it in all, and the weights are rounded to units as well.
  const toleranceQ62 = BigInt(2 * legs + 2);
  let total = 0n;
  const wellFormed = candidate.length === legs && legs > 0 && candidate.every(c => c >= 0n);
  for (const c of candidate) total += c;
  if (!wellFormed || total !== Q62) {
    return {
      valid: false, dutchBookFree: false, exact: false, caratheodoryRank: 0, maxAllowedRank, weightsSumQ62: 0n, candidatePricesQ62: candidate,
      hullPricesQ62: side.pricesQ62, rawSimplexPricesQ62, kktDualGapQ62: Q62, toleranceQ62, stateCount: st.xs.length, support: [],
    };
  }
  const { cols, weights, gapQ62 } = fitHull(st, candidate);
  const support = cols.map((c, r) => ({ x: st.xs[c]!, weightQ62: weights[r]!, payoffQ62: st.payoffsQ62[c]! }));
  let weightsSumQ62 = 0n;
  for (const w of weights) weightsSumQ62 += w;
  const valid = support.length >= 1 && support.length <= maxAllowedRank && weightsSumQ62 === Q62 && gapQ62 <= toleranceQ62;
  return {
    valid,
    dutchBookFree: valid,
    exact: gapQ62 === 0n && verifyHullAtoms(knots, st.degree, candidate, support.map(v => ({ x: v.x, weight: v.weightQ62 })), maxAllowedRank, st.maxStates),
    caratheodoryRank: support.length,
    maxAllowedRank,
    weightsSumQ62,
    candidatePricesQ62: candidate,
    hullPricesQ62: side.pricesQ62,
    rawSimplexPricesQ62,
    kktDualGapQ62: gapQ62,
    toleranceQ62,
    stateCount: st.xs.length,
    support,
  };
}

/**
 * Whether `candidatePricesQ62` is in the hull of what the outcomes pay, `conv{ B(x) }`, over the states of a dealer with these knots.
 * Without a candidate it is the dealer's own marginal prices at `dealerInventoryAtoms`, from the same states its potential sums over.
 *
 * A support of at most `legs` states is searched for, and then the mixture is compared with the candidate in exact arithmetic:
 * `kktDualGapQ62` is that difference. A price outside the hull has none that comes near it. At degree 2 the middle leg never pays more
 * than half a set, so `[0, 2^62, 0]` is refused; `ScoringDealer.tooth_deg2_bspline_dutch_book_rejected` is the same fact.
 */
export function checkHullPriceCert(
  knots: readonly bigint[],
  degree: number,
  dealerInventoryAtoms: readonly bigint[],
  bAtoms: bigint,
  candidatePricesQ62?: readonly bigint[],
  maxStates = DEFAULT_MAX_STATES,
): HullPriceCert {
  const st = statesOf(knots, degree, maxStates);
  const bSafe = bAtoms > 0n ? bAtoms : 1n;
  const inventory = Array.from({ length: st.legs }, (_, i) => dealerInventoryAtoms[i] ?? 0n);
  const side = sideOf(st, inventory, bSafe);
  const raw = normalizeToSum(lmsrExponentialsQ62(bSafe, inventory), Q62);
  return certOf(st, knots, side, raw, candidatePricesQ62 ?? side.pricesQ62);
}

export type FeeGeometry = {
  /** Gross directional dispersion `G` (zero on complete sets). */
  grossDispersionAtoms: bigint;
  /** Strand residual span `R = max_i(dq_i) - min_i(dq_i)` (zero on complete sets). */
  residualSpanAtoms: bigint;
  kappaBps: bigint;
  kappaPrimeBps: bigint;
  feeAtoms: bigint;
  /** Every leg is traded by the same amount, so `G = R = 0` and nothing is charged. */
  completeSet: boolean;
};

/**
 * The `κG + κ'R` fee (`ScoringDealer.dispersionFee`). The same amount of every leg, `(c, c, ..., c)`, has `G = 0` and `R = 0` and pays nothing,
 * and adding it to any order leaves that order's fee as it was. Anything else pays `(kappa * G + kappaPrime * R) / 10_000`.
 */
export function quoteWashInvariantFee(
  deltaLegsAtoms: readonly bigint[],
  kappaBps = 12n,
  kappaPrimeBps = 18n,
): FeeGeometry {
  if (deltaLegsAtoms.length === 0) {
    return { grossDispersionAtoms: 0n, residualSpanAtoms: 0n, kappaBps, kappaPrimeBps, feeAtoms: 0n, completeSet: true };
  }
  let minD = deltaLegsAtoms[0]!;
  let maxD = deltaLegsAtoms[0]!;
  let sumD = 0n;
  for (const d of deltaLegsAtoms) {
    if (d < minD) minD = d;
    if (d > maxD) maxD = d;
    sumD += d;
  }
  const k = BigInt(deltaLegsAtoms.length);
  // `(1 / K) * sum_i |K * dq_i - sum dq|`, which is zero when all `dq_i` are equal.
  let scaledL1 = 0n;
  for (const d of deltaLegsAtoms) {
    const diff = k * d - sumD;
    scaledL1 += diff >= 0n ? diff : -diff;
  }
  const grossDispersionAtoms = scaledL1 / k;
  const residualSpanAtoms = maxD - minD;
  const feeAtoms = (kappaBps * grossDispersionAtoms + kappaPrimeBps * residualSpanAtoms) / 10_000n;
  return { grossDispersionAtoms, residualSpanAtoms, kappaBps, kappaPrimeBps, feeAtoms, completeSet: residualSpanAtoms === 0n };
}

export type SplineDealerQuote = {
  legs: number;
  degree: number;
  setUnitAtoms: bigint;
  /** How an outcome is one of the states the potential sums over, and how many there are. */
  settlement: Settlement;
  stateCount: number;
  /** The dealer's claims before the fill, least of them zero. */
  dealerInventoryBeforeAtoms: readonly bigint[];
  /** The dealer's claims after the fill, least of them zero. */
  dealerInventoryAfterAtoms: readonly bigint[];
  /** Complete sets minted (`> 0`) or merged (`< 0`) so that the least is zero again. */
  completeSetsMintedAtoms: bigint;
  /** `hullLmsrValue` before and after, in collateral atoms. */
  potentialBeforeAtoms: bigint;
  potentialAfterAtoms: bigint;
  costBeforeAtoms: bigint;
  costAfterAtoms: bigint;
  /** What the trader pays the dealer, `Ŵ(inv) - Ŵ(inv - delta)`: negative when the dealer pays. */
  principalCostAtoms: bigint;
  fee: FeeGeometry;
  totalOutlayAtoms: bigint;
  /** The most the order pays in any state, `max_s floor(<delta, B(x_s)> / 2^62)`. */
  maxExpiryPayoutAtoms: bigint;
  /**
   * For every outcome `x` and every order: `floor(<delta, payoff(x)> / 2^62) - principalCostAtoms <= boundedLossAtoms`.
   * It is `max_s stateInventory_s(inv) - Ŵ(inv)` of the inventory before the fill, which at an inventory of equal legs is `foundingSubsidyAtoms`.
   */
  boundedLossAtoms: bigint;
  /** `subsidyOf b M = ceil(b * L̂(M * 2^62) / 2^62)` for the `M` states: what a dealer can lose in all, from its founding (`hull_bounded_loss`). */
  foundingSubsidyAtoms: bigint;
  certBefore: HullPriceCert;
  certAfter: HullPriceCert;
  /** Points across the domain, for a plot: the weight the dealer gives the state of `x`, the basis there, and what the order pays there. */
  curve: readonly {
    x: bigint;
    densityBeforeQ62: bigint;
    densityAfterQ62: bigint;
    basisQ62: readonly bigint[];
    traderPayoffAtoms: bigint;
  }[];
  /** How long this took here, in milliseconds. */
  quoteMs: number;
};

let beforeKey = "";
let beforeKept: { states: States; side: Side; cert: HullPriceCert } | undefined;

/**
 * A quote of the Q62 base-2 LMSR dealer for a B-spline market (`deg 0..3`), as `PanZk.Zkvm.ScoringDealer` has it:
 * the potential is `hullLmsrValue` over the outcome states, so every state's row sums to `2^62` and a complete set costs exactly itself.
 * Pass the dealer's claims (`dealerInventoryAtoms`) or what traders hold net (`netDemandAtoms`, then `inv_i = max(q) - q_i`).
 * An order `delta_i > 0` buys leg `i` from the dealer and `delta_i < 0` sells it.
 */
export function quoteScoringDealerSpline(params: {
  knots: readonly bigint[];
  degree: number;
  dealerInventoryAtoms?: readonly bigint[];
  netDemandAtoms?: readonly bigint[];
  bAtoms: bigint;
  deltaLegsAtoms: readonly bigint[];
  setUnitAtoms: bigint;
  kappaBps?: bigint;
  kappaPrimeBps?: bigint;
  curveSamples?: number;
  maxStates?: number;
}): SplineDealerQuote {
  const t0 = performance.now();
  const st = statesOf(params.knots, params.degree, params.maxStates ?? DEFAULT_MAX_STATES);
  const { legs, degree } = st;
  const bSafe = params.bAtoms > 0n ? params.bAtoms : 1n;
  const given = params.dealerInventoryAtoms ?? (params.netDemandAtoms ? dealerInventoryFromNetDemand(params.netDemandAtoms) : []);
  const { normalizedInventoryAtoms: invBefore } = normalizeDealerInventory(Array.from({ length: legs }, (_, i) => given[i] ?? 0n));
  const delta = Array.from({ length: legs }, (_, i) => params.deltaLegsAtoms[i] ?? 0n);
  const { normalizedInventoryAtoms: invAfter, completeSetsMintedAtoms } = normalizeDealerInventory(invBefore.map((v, i) => v - delta[i]!));

  // The side before the fill is the same while only the order changes.
  const key = `${bSafe}|${invBefore.join(",")}`;
  if (!beforeKept || beforeKept.states !== st || beforeKey !== key) {
    const side = sideOf(st, invBefore, bSafe);
    beforeKey = key;
    beforeKept = { states: st, side, cert: certOf(st, params.knots, side, normalizeToSum(lmsrExponentialsQ62(bSafe, invBefore), Q62), side.pricesQ62) };
  }
  const before = beforeKept.side;
  const after = sideOf(st, invAfter, bSafe);
  const certAfter = certOf(st, params.knots, after, normalizeToSum(lmsrExponentialsQ62(bSafe, invAfter), Q62), after.pricesQ62);

  const principalCostAtoms = completeSetsMintedAtoms + before.potentialAtoms - after.potentialAtoms;
  const costBeforeAtoms = -before.potentialAtoms;
  const fee = quoteWashInvariantFee(delta, params.kappaBps ?? 12n, params.kappaPrimeBps ?? 18n);

  const pays = (basis: readonly bigint[]): bigint => {
    let dot = 0n;
    for (let i = 0; i < legs; i++) dot += delta[i]! * basis[i]!;
    return dot >> 62n;
  };
  let maxExpiryPayoutAtoms: bigint | undefined;
  let mostHeld = 0n;
  for (let s = 0; s < st.xs.length; s++) {
    const p = pays(st.payoffsQ62[s]!);
    if (maxExpiryPayoutAtoms === undefined || p > maxExpiryPayoutAtoms) maxExpiryPayoutAtoms = p;
    if (before.stateInventoryAtoms[s]! > mostHeld) mostHeld = before.stateInventoryAtoms[s]!;
  }

  // Where the states are the knots, a leg's weight is its state's, and a point between two knots has the mixture of theirs.
  const legMass = (mass: readonly bigint[]): bigint[] => {
    const out = new Array<bigint>(legs).fill(0n);
    st.payoffsQ62.forEach((pay, s) => {
      let top = 0;
      for (let i = 1; i < legs; i++) if (pay[i]! > pay[top]!) top = i;
      out[top] = out[top]! + mass[s]!;
    });
    return out;
  };
  const byLeg = st.settlement === "convex" ? [legMass(before.massQ62), legMass(after.massQ62)] as const : undefined;
  const shown = new Set<bigint>();
  if (st.settlement === "every-integer") st.coords.forEach(x => shown.add(x));
  else {
    const samples = Math.max(16, Math.trunc(params.curveSamples ?? 32));
    for (let m = 0; m <= samples; m++) shown.add(st.lo + ((st.hi - st.lo) * BigInt(m)) / BigInt(samples));
    for (const k of params.knots) if (k >= st.lo && k <= st.hi) shown.add(k);
  }
  const stateAt = (x: bigint): number => {
    if (st.settlement === "every-integer") return st.stateOfCoord[Number(x - st.lo)]!;
    let a = 0;
    let b = st.coords.length - 1;
    while (a < b) {
      const mid = (a + b + 1) >> 1;
      if (st.coords[mid]! <= x) a = mid;
      else b = mid - 1;
    }
    return st.stateOfCoord[a]!;
  };
  const curve = [...shown].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0)).map(x => {
    const basisQ62 = settled(st, params.knots, x);
    let densityBeforeQ62 = 0n;
    let densityAfterQ62 = 0n;
    if (byLeg) {
      for (let i = 0; i < legs; i++) {
        densityBeforeQ62 += byLeg[0][i]! * basisQ62[i]!;
        densityAfterQ62 += byLeg[1][i]! * basisQ62[i]!;
      }
      densityBeforeQ62 >>= 62n;
      densityAfterQ62 >>= 62n;
    } else if (st.xs.length) {
      const s = stateAt(x);
      densityBeforeQ62 = before.massQ62[s]!;
      densityAfterQ62 = after.massQ62[s]!;
    }
    return { x, densityBeforeQ62, densityAfterQ62, basisQ62, traderPayoffAtoms: pays(basisQ62) };
  });

  return {
    legs,
    degree,
    setUnitAtoms: params.setUnitAtoms,
    settlement: st.settlement,
    stateCount: st.xs.length,
    dealerInventoryBeforeAtoms: invBefore,
    dealerInventoryAfterAtoms: invAfter,
    completeSetsMintedAtoms,
    potentialBeforeAtoms: before.potentialAtoms,
    potentialAfterAtoms: after.potentialAtoms,
    costBeforeAtoms,
    costAfterAtoms: costBeforeAtoms + principalCostAtoms,
    principalCostAtoms,
    fee,
    totalOutlayAtoms: principalCostAtoms + fee.feeAtoms,
    maxExpiryPayoutAtoms: maxExpiryPayoutAtoms ?? 0n,
    boundedLossAtoms: mostHeld - before.potentialAtoms,
    foundingSubsidyAtoms: st.xs.length ? lmsrLiquidityCost(bSafe, new Array<bigint>(st.xs.length).fill(0n)) : 0n,
    certBefore: beforeKept.cert,
    certAfter,
    curve,
    quoteMs: performance.now() - t0,
  };
}

/**
 * What the module checks of itself when it loads:
 * 1. the 63 entries of `EXP2_NEG_TABLE_Q62` are the chain of floor square roots (`table_is_the_root_chain`),
 * 2. at each degree a complete set costs exactly itself and pays no fee,
 * 3. buying a leg costs something and raises that leg's price, among the legs alone and over the states,
 * 4. the dealer's own prices pass the hull check, and `[0, 2^62, 0]` at degree 2 does not.
 */
export function verifyScoringDealerInvariants(): true {
  if (EXP2_NEG_TABLE_Q62.length !== 63 || EXP2_NEG_TABLE_Q62[0] !== 2305843009213693952n) {
    throw new Error("the root chain does not begin with 2^61");
  }
  for (let k = 0; k < 62; k++) {
    const r = EXP2_NEG_TABLE_Q62[k + 1]!;
    const sq = EXP2_NEG_TABLE_Q62[k]! * Q62;
    if (!(r * r <= sq && sq < (r + 1n) * (r + 1n))) {
      throw new Error(`the root chain breaks at step ${k}`);
    }
  }
  const c = 3_000_000_000n;
  const b = 20_000_000_000n;
  for (const deg of [0, 1, 2, 3]) {
    const knots = buildClampedKnots(100n, 132n, [109n, 116n, 123n], deg);
    const legs = knots.length - deg - 1;
    const inv = Array.from({ length: legs }, (_, i) => BigInt(i) * 1_000_000_000n);
    const wash = quoteScoringDealerSpline({ knots, degree: deg, dealerInventoryAtoms: inv, bAtoms: b, deltaLegsAtoms: new Array<bigint>(legs).fill(c), setUnitAtoms: 1_000_000_000n });
    if (wash.principalCostAtoms !== c || wash.fee.feeAtoms !== 0n) {
      throw new Error(`a complete set does not cost itself at degree ${deg}`);
    }
    const buyIdx = Math.floor(legs / 2);
    const buy = quoteScoringDealerSpline({ knots, degree: deg, dealerInventoryAtoms: inv, bAtoms: b, deltaLegsAtoms: Array.from({ length: legs }, (_, i) => (i === buyIdx ? c : 0n)), setUnitAtoms: 1_000_000_000n });
    if (
      buy.principalCostAtoms <= 0n ||
      buy.certAfter.rawSimplexPricesQ62[buyIdx]! <= buy.certBefore.rawSimplexPricesQ62[buyIdx]! ||
      buy.certAfter.hullPricesQ62[buyIdx]! <= buy.certBefore.hullPricesQ62[buyIdx]!
    ) {
      throw new Error(`buying a leg does not raise its price at degree ${deg}`);
    }
    if (!buy.certBefore.valid || !buy.certAfter.valid) {
      throw new Error(`the dealer's prices are not in the hull at degree ${deg}`);
    }
  }
  if (checkHullPriceCert(buildClampedKnots(0n, 16n, [], 2), 2, [0n, 0n, 0n], b, [0n, Q62, 0n]).valid) {
    throw new Error("a price outside the hull passed");
  }
  return true;
}

/** `true`, or what [`verifyScoringDealerInvariants`] found wrong when the module loaded. */
export const scoringDealerSelfCheck: true | string = (() => {
  try {
    return verifyScoringDealerInvariants();
  } catch (e) {
    return e instanceof Error ? e.message : String(e);
  }
})();

// --- DarkLadder bins and tap-out (`docs/notes/DarkLadder.lean`) ---

export type DarkLadderBin = {
  binIndex: number;
  owner: number;
  ownerLabel: string;
  /** What one lot of this bin costs, in lamports. */
  priceLamports: bigint;
  /** How many lots the bin has. */
  lots: number;
};

/** A bin as it is given: its lots may be a `bigint`. */
export type DarkLadderBinInput = Omit<DarkLadderBin, "lots"> & { lots: number | bigint };

export type DarkLadderQuote = {
  totalLots: number;
  cursorBefore: number;
  cursorAfter: number;
  /** The price `p` at `cursorAfter`: that of the next lot, or of the whole ladder when none is left. */
  boundaryPriceLamports: bigint;
  /** `cost(take kNew) - cost(take kOld)`, negative when lots are sold back (`telescope`). */
  tradePaymentLamports: bigint;
  /** The quote `Y` the ladder holds at `cursorAfter`. */
  vaultQuoteLamports: bigint;
  /** The lots `X` the ladder holds at `cursorAfter`. */
  vaultBaseLots: number;
  /** `discount(p, xs)`. */
  dualDiscountLamports: bigint;
  /** `p * k = cost(take k) + discount(p, xs)` (`DarkLadder.prefix_optimal`). */
  prefixOptimalHolds: boolean;
  /** What each owner who stays is owed (`DarkLadder.payout`), which another owner's leaving does not change (`DarkLadder.tap_out`). */
  ownerPayouts: readonly {
    owner: number;
    ownerLabel: string;
    baseLots: number;
    quoteLamports: bigint;
  }[];
  binsAfterTapOut: readonly DarkLadderBin[];
  quoteMs: number;
};

/**
 * The fill of a `DarkLadder` from one cursor to another, and what each owner is owed, in exact integers.
 * A bin is one run of equal lots, so nothing here grows with the number of lots: a bin of 257 lots, or of a million, fills all of them.
 * The lots of all bins together have to be a safe integer, since cursors are numbers.
 */
export function quoteDarkLadderLocal(
  binsInput: readonly DarkLadderBinInput[],
  cursorBeforeRaw: number,
  deltaLots: number,
  tappedOutOwners: ReadonlySet<number> = new Set(),
): DarkLadderQuote {
  const t0 = performance.now();
  const lotsOf = (b: DarkLadderBinInput): bigint => (typeof b.lots === "bigint" ? b.lots : Number.isFinite(b.lots) ? BigInt(Math.trunc(b.lots)) : 0n);
  // By price (`Ordered xs`), and among equal prices in the order of the bins.
  const runs = binsInput
    .map(b => ({ bin: b, lots: lotsOf(b) }))
    .filter(r => r.lots > 0n && !tappedOutOwners.has(r.bin.owner))
    .sort((a, b) => (a.bin.priceLamports < b.bin.priceLamports ? -1 : a.bin.priceLamports > b.bin.priceLamports ? 1 : a.bin.binIndex - b.bin.binIndex));

  let total = 0n;
  for (const r of runs) total += r.lots;
  if (total > BigInt(Number.MAX_SAFE_INTEGER)) throw new RangeError("a ladder of more lots than a cursor can count");
  const clamp = (k: number): bigint => {
    const n = Number.isFinite(k) ? BigInt(Math.trunc(k)) : 0n;
    return n < 0n ? 0n : n > total ? total : n;
  };
  const cursorBefore = clamp(cursorBeforeRaw);
  const cursorAfter = clamp(Number(cursorBefore) + (Number.isFinite(deltaLots) ? Math.trunc(deltaLots) : 0));

  /** `cost (take k)`. */
  const prefixCost = (k: bigint): bigint => {
    let cost = 0n;
    let left = k;
    for (const r of runs) {
      if (left <= 0n) break;
      const take = left < r.lots ? left : r.lots;
      cost += take * r.bin.priceLamports;
      left -= take;
    }
    return cost;
  };
  const costAfter = prefixCost(cursorAfter);
  const tradePaymentLamports = costAfter - prefixCost(cursorBefore);

  // `boundary_exists`: the head of `drop k` when it has one, and otherwise `cost (take k)`.
  let boundaryPriceLamports = costAfter;
  let passed = 0n;
  for (const r of runs) {
    if (cursorAfter < passed + r.lots) {
      boundaryPriceLamports = r.bin.priceLamports;
      break;
    }
    passed += r.lots;
  }
  let dualDiscountLamports = 0n;
  for (const r of runs) {
    if (boundaryPriceLamports > r.bin.priceLamports) dualDiscountLamports += r.lots * (boundaryPriceLamports - r.bin.priceLamports);
  }
  const prefixOptimalHolds = boundaryPriceLamports * cursorAfter === costAfter + dualDiscountLamports;

  // `owned i (drop k)` in lots, and `cost (owned i (take k))` in lamports.
  const owed = new Map<number, { owner: number; ownerLabel: string; base: bigint; quoteLamports: bigint }>();
  for (const b of binsInput) {
    if (!tappedOutOwners.has(b.owner) && !owed.has(b.owner)) owed.set(b.owner, { owner: b.owner, ownerLabel: b.ownerLabel, base: 0n, quoteLamports: 0n });
  }
  passed = 0n;
  for (const r of runs) {
    const sold = cursorAfter <= passed ? 0n : cursorAfter - passed < r.lots ? cursorAfter - passed : r.lots;
    const entry = owed.get(r.bin.owner)!;
    entry.quoteLamports += sold * r.bin.priceLamports;
    entry.base += r.lots - sold;
    passed += r.lots;
  }

  return {
    totalLots: Number(total),
    cursorBefore: Number(cursorBefore),
    cursorAfter: Number(cursorAfter),
    boundaryPriceLamports,
    tradePaymentLamports,
    vaultQuoteLamports: costAfter,
    vaultBaseLots: Number(total - cursorAfter),
    dualDiscountLamports,
    prefixOptimalHolds,
    ownerPayouts: [...owed.values()].map(o => ({ owner: o.owner, ownerLabel: o.ownerLabel, baseLots: Number(o.base), quoteLamports: o.quoteLamports })),
    binsAfterTapOut: runs.map(r => ({ ...r.bin, lots: Number(r.lots) })),
    quoteMs: performance.now() - t0,
  };
}

// --- Constant-product pool, concentrated pool, orderbook, and the basket hall ---

/** Exact local constant-product (`DRGPOOL5`) AMM quote with zero HTTP round-trips. */
export function quoteConstantProductLocal(
  poolLamports: bigint,
  poolTokens: bigint,
  sellTokens: boolean,
  giveAtoms: bigint,
  feeBps = 30n,
): { paysAtoms: bigint; feeAtoms: bigint; impactPct: number; quoteMs: number } {
  const t0 = performance.now();
  if (giveAtoms <= 0n || poolLamports <= 0n || poolTokens <= 0n) {
    return { paysAtoms: 0n, feeAtoms: 0n, impactPct: 0, quoteMs: performance.now() - t0 };
  }
  const [reserveIn, reserveOut] = sellTokens ? [poolTokens, poolLamports] : [poolLamports, poolTokens];
  const feeAtoms = (giveAtoms * feeBps) / 10_000n;
  const netIn = giveAtoms - feeAtoms;
  const paysAtoms = (netIn * reserveOut) / (reserveIn + netIn);
  const idealOut = Number(giveAtoms) * (Number(reserveOut) / Number(reserveIn));
  const impactPct = idealOut > 0 ? Math.max(0, (1 - Number(paysAtoms) / idealOut) * 100) : 0;
  return { paysAtoms, feeAtoms, impactPct, quoteMs: performance.now() - t0 };
}

/** Exact local Q64.64 Concentrated Liquidity (`CLMM`) tick-stepping swap quote (`< 0.03 ms`). */
export function quoteClmmSwapLocal(params: {
  sqrtPriceQ64: bigint;
  activeTick: number;
  ticks: readonly { sqrtPrice: string; net: string }[];
  feePartsBps: bigint;
  sellTokens: boolean;
  giveAtoms: bigint;
}): { paysAtoms: bigint; crosses: number; nextSqrtPriceQ64: bigint; quoteMs: number } {
  const t0 = performance.now();
  const { ticks, sellTokens, giveAtoms, feePartsBps } = params;
  if (giveAtoms <= 0n || params.sqrtPriceQ64 <= 0n) {
    return { paysAtoms: 0n, crosses: 0, nextSqrtPriceQ64: params.sqrtPriceQ64, quoteMs: performance.now() - t0 };
  }
  const Q64 = 1n << 64n;
  // Reconstruct liquidity across tick intervals `[i, i+1)`.
  const intervals: { lo: bigint; hi: bigint; liq: bigint }[] = [];
  let running = 0n;
  for (let i = 0; i + 1 < ticks.length; i++) {
    running += BigInt(ticks[i]!.net);
    intervals.push({
      lo: BigInt(ticks[i]!.sqrtPrice),
      hi: BigInt(ticks[i + 1]!.sqrtPrice),
      liq: running > 0n ? running : 0n,
    });
  }
  if (intervals.length === 0) {
    return { paysAtoms: 0n, crosses: 0, nextSqrtPriceQ64: params.sqrtPriceQ64, quoteMs: performance.now() - t0 };
  }

  let curSqrt = params.sqrtPriceQ64;
  let idx = Math.max(0, Math.min(intervals.length - 1, params.activeTick));
  let remIn = (giveAtoms * (10_000n - feePartsBps)) / 10_000n;
  let totalOut = 0n;
  let crosses = 0;

  // `sqrtPrice` is `sqrt(lamports / token_atom) * 2^64`:
  // Buying tokens (`!sellTokens`, giving lamports `dy`): `sqrt` decreases toward `lo` or increases depending on convention.
  // In `ranges.tsx`: `priceOf(root) = root * root * 1_000_000 >> 128` = lamports per 1e6 token atoms!
  // So higher `sqrtPrice` = more lamports per token (higher token price in SOL):
  // - Buying token with SOL (`!sellTokens`, adding lamports): token gets more expensive -> `curSqrt` moves UP (`idx++`).
  // - Selling token for SOL (`sellTokens`, adding tokens): token gets cheaper -> `curSqrt` moves DOWN (`idx--`).
  while (remIn > 0n && idx >= 0 && idx < intervals.length) {
    const iv = intervals[idx]!;
    const L = iv.liq;
    if (L > 0n) {
      if (!sellTokens) {
        // Giving lamports `dLamports = L * (sqrtNew - curSqrt) >> 64`
        const target = iv.hi > curSqrt ? iv.hi : curSqrt;
        const maxLamports = (L * (target - curSqrt)) >> 64n;
        if (remIn >= maxLamports && maxLamports > 0n) {
          // Cross whole interval
          const outTok = curSqrt > 0n && target > 0n ? ((L * (target - curSqrt) * Q64) / (target * curSqrt)) : 0n;
          totalOut += outTok;
          remIn -= maxLamports;
          curSqrt = target;
          crosses++;
        } else if (target > curSqrt) {
          const nextSqrt = curSqrt + ((remIn << 64n) / L);
          const capped = nextSqrt > target ? target : nextSqrt;
          const outTok = curSqrt > 0n && capped > 0n ? ((L * (capped - curSqrt) * Q64) / (capped * curSqrt)) : 0n;
          totalOut += outTok;
          curSqrt = capped;
          remIn = 0n;
          crosses = Math.max(1, crosses);
          break;
        }
      } else {
        // Giving token atoms `dTokens = L * (curSqrt - sqrtNew) * 2^64 / (curSqrt * sqrtNew)`
        const target = iv.lo < curSqrt ? iv.lo : curSqrt;
        const maxTokens = target > 0n && curSqrt > target ? ((L * (curSqrt - target) * Q64) / (curSqrt * target)) : 0n;
        if (remIn >= maxTokens && maxTokens > 0n) {
          const outLamports = (L * (curSqrt - target)) >> 64n;
          totalOut += outLamports;
          remIn -= maxTokens;
          curSqrt = target;
          crosses++;
        } else if (curSqrt > target && target > 0n) {
          // `1/nextSqrt = 1/curSqrt + remIn / (L * 2^64) => nextSqrt = (L * 2^64 * curSqrt) / (L * 2^64 + remIn * curSqrt)`
          const num = L * Q64 * curSqrt;
          const den = L * Q64 + remIn * curSqrt;
          const nextSqrt = den > 0n ? num / den : target;
          const capped = nextSqrt < target ? target : nextSqrt;
          const outLamports = curSqrt > capped ? ((L * (curSqrt - capped)) >> 64n) : 0n;
          totalOut += outLamports;
          curSqrt = capped;
          remIn = 0n;
          crosses = Math.max(1, crosses);
          break;
        }
      }
    }
    idx += sellTokens ? -1 : 1;
  }

  return { paysAtoms: totalOut, crosses, nextSqrtPriceQ64: curSqrt, quoteMs: performance.now() - t0 };
}

/**
 * What a range of a concentrated pool takes of a deposit, in Q64.64. A range is the pool's own from its lower bound up to, and not at,
 * its upper bound: at `price = lower` it is in range, and all of what it takes is tokens, since no lamports are in it yet.
 */
export function quoteClmmRangeLocal(
  sqrtPriceQ64: bigint,
  lowerSqrtQ64: bigint,
  upperSqrtQ64: bigint,
  maxLamports: bigint,
  maxTokens: bigint,
): { liquidity: bigint; takesLamports: bigint; takesTokens: bigint; inRange: boolean } {
  const Q64 = 1n << 64n;
  if (lowerSqrtQ64 <= 0n || upperSqrtQ64 <= lowerSqrtQ64) {
    return { liquidity: 0n, takesLamports: 0n, takesTokens: 0n, inRange: false };
  }
  if (sqrtPriceQ64 <= lowerSqrtQ64) {
    // Entirely in tokens
    const liq = (maxTokens * lowerSqrtQ64 * upperSqrtQ64) / ((upperSqrtQ64 - lowerSqrtQ64) * Q64);
    const takesTokens = liq > 0n ? ((liq * (upperSqrtQ64 - lowerSqrtQ64) * Q64) / (lowerSqrtQ64 * upperSqrtQ64)) : 0n;
    return { liquidity: liq, takesLamports: 0n, takesTokens, inRange: sqrtPriceQ64 === lowerSqrtQ64 };
  }
  if (sqrtPriceQ64 >= upperSqrtQ64) {
    // Entirely in lamports
    const liq = (maxLamports << 64n) / (upperSqrtQ64 - lowerSqrtQ64);
    const takesLamports = (liq * (upperSqrtQ64 - lowerSqrtQ64)) >> 64n;
    return { liquidity: liq, takesLamports, takesTokens: 0n, inRange: false };
  }
  const liqLamports = (maxLamports << 64n) / (sqrtPriceQ64 - lowerSqrtQ64);
  const liqTokens = (maxTokens * sqrtPriceQ64 * upperSqrtQ64) / ((upperSqrtQ64 - sqrtPriceQ64) * Q64);
  const liq = liqLamports < liqTokens ? liqLamports : liqTokens;
  const takesLamports = (liq * (sqrtPriceQ64 - lowerSqrtQ64)) >> 64n;
  const takesTokens = (liq * (upperSqrtQ64 - sqrtPriceQ64) * Q64) / (sqrtPriceQ64 * upperSqrtQ64);
  return { liquidity: liq, takesLamports, takesTokens, inRange: true };
}

/**
 * A walk of an orderbook by price and then by time. A buyer pays for a slot its lamports rounded up, `ceil(qty * price / 1e6)`, which is
 * at least one for a slot that has anything, and of a slot it cannot pay for whole it gets what its lamports buy, never more than the slot has.
 */
export function quoteOrderbookLocal(params: {
  slots: readonly { maker: number; ask: boolean; price: string; qty: string; seq: string }[];
  feePartsBps: bigint;
  sellTokens: boolean;
  giveAtoms: bigint;
  limitPriceLamports?: bigint;
}): { paysAtoms: bigint; crosses: number; quoteMs: number } {
  const t0 = performance.now();
  const { slots, sellTokens, giveAtoms, feePartsBps, limitPriceLamports } = params;
  if (giveAtoms <= 0n) return { paysAtoms: 0n, crosses: 0, quoteMs: performance.now() - t0 };
  const SCALE = 1_000_000n;
  // If trader is buying tokens (`!sellTokens`), walk `ask === true` from lowest price up.
  // If trader is selling tokens (`sellTokens`), walk `ask === false` (bids) from highest price down.
  const matching = slots
    .filter(s => s.maker !== 0 && BigInt(s.qty) > 0n && s.ask === !sellTokens)
    .sort((a, b) => {
      const pa = BigInt(a.price);
      const pb = BigInt(b.price);
      if (pa !== pb) return !sellTokens ? (pa < pb ? -1 : 1) : (pa > pb ? -1 : 1);
      return BigInt(a.seq) < BigInt(b.seq) ? -1 : 1;
    });

  let remIn = (giveAtoms * (10_000n - feePartsBps)) / 10_000n;
  let totalOut = 0n;
  let crosses = 0;

  for (const s of matching) {
    const price = BigInt(s.price); // lamports per 1e6 token atoms
    const qtyTokens = BigInt(s.qty);
    if (price <= 0n) continue;
    if (limitPriceLamports !== undefined) {
      if (!sellTokens && price > limitPriceLamports) break;
      if (sellTokens && price < limitPriceLamports) break;
    }
    if (!sellTokens) {
      const slotCostLamports = (qtyTokens * price + SCALE - 1n) / SCALE;
      if (remIn >= slotCostLamports) {
        totalOut += qtyTokens;
        remIn -= slotCostLamports;
        crosses++;
      } else {
        const affordable = (remIn * SCALE) / price;
        const bought = affordable > qtyTokens ? qtyTokens : affordable;
        if (bought > 0n) {
          totalOut += bought;
          crosses++;
        }
        remIn = 0n;
        break;
      }
    } else {
      if (remIn >= qtyTokens) {
        totalOut += (qtyTokens * price) / SCALE;
        remIn -= qtyTokens;
        crosses++;
      } else {
        totalOut += (remIn * price) / SCALE;
        remIn = 0n;
        crosses++;
        break;
      }
    }
  }
  return { paysAtoms: totalOut, crosses, quoteMs: performance.now() - t0 };
}

export type CombinatorialOrderInput = {
  sell: boolean;
  basket: readonly [number, number];
  /** The limit for one lot of the whole basket, in lamports. */
  limitLamports: bigint;
  lots: bigint;
  isCandidate?: boolean;
};

/** A venue that mints and merges complete sets, one lot of every good, at one price (`UnimodularClearing.VenueFacility`). */
export type HallVenue = {
  setPriceLamports: bigint;
  /** Sets it mints at most in a batch. */
  maxSets: bigint;
  /** Sets there are, so that it merges at most that many, and at most `maxSets`. */
  preSets: bigint;
};

export type CombinatorialHallQuote = {
  pricesLamports: readonly bigint[];
  /** The lots of each order that trade, in the order given: bought by a buyer, sold by a seller. Never more than the order has. */
  fills: readonly bigint[];
  /** Sets the venue mints, or merges when below zero: never below `-preSets`. */
  venueSets: bigint;
  candidateFilledLots: bigint;
  candidateBundlePriceLamports: bigint;
  /** What the trades are worth to those who make them: `sum of buyers' fill * limit - sum of sellers' fill * limit - venueSets * setPrice`. */
  primalSurplusLamports: bigint;
  /**
   * `sum_i lots_i * max(0, sign_i * (limit_i - price of its basket))`, and for a venue what it could make of the gap between a set's price and the goods' prices.
   * No fills that clear every good are worth more than this at any prices that are not negative (`orders_weak_duality_le`).
   */
  dualUpperBoundLamports: bigint;
  /** `dualUpperBoundLamports - primalSurplusLamports`, which is zero exactly when the fills are the best there are and the prices support them. */
  kktGapLamports: bigint;
  /** The lots of each good that were sold in a bundle and that nobody took: `venueSets - (bought - sold)`, never below zero. Such a good's price is zero. */
  strandResiduals: readonly bigint[];
  /** The search ended with no better fills left. */
  optimal: boolean;
  quoteMs: number;
};

/**
 * One batch of the basket hall, cleared exactly: buyers and sellers of single goods and of runs of consecutive goods, at one price a good.
 *
 * Each good clears: what is bought of it is at most what is sold of it and what the venue mints (`netDemand_k <= venueSets`), an order
 * fills by at most its lots, and the venue merges at most the sets there are. Since baskets are runs of consecutive goods, the constraints
 * are those of a circulation on the nodes `0..K` (`interval_complete_set_tu`): a seller of `[a, b]` is an arc `a -> b + 1`, a buyer one
 * back, and a lot of a good that nobody takes an arc `k + 1 -> k`. The best fills are found by cancelling cycles of negative cost, in
 * whole lots, and the prices are differences of node potentials of what is left, so they support the fills and the gap is zero.
 */
export function quoteCombinatorialHallLocal(
  goodsCount: number,
  orders: readonly CombinatorialOrderInput[],
  venue?: HallVenue,
): CombinatorialHallQuote {
  const t0 = performance.now();
  const n = Math.max(1, Math.trunc(goodsCount));
  type Arc = { from: number; to: number; cap: bigint; cost: bigint; flow: bigint };
  const arcs: Arc[] = [];
  const arcOfOrder: number[] = [];
  let supplied = 0n;
  orders.forEach((o, i) => {
    const [a, b] = o.basket;
    arcOfOrder[i] = -1;
    if (o.lots <= 0n || !Number.isInteger(a) || !Number.isInteger(b) || a < 0 || b < a || b >= n) return;
    arcOfOrder[i] = arcs.length;
    arcs.push(o.sell ? { from: a, to: b + 1, cap: o.lots, cost: o.limitLamports, flow: 0n } : { from: b + 1, to: a, cap: o.lots, cost: -o.limitLamports, flow: 0n });
    if (o.sell) supplied += o.lots;
  });
  const mintCap = venue && venue.maxSets > 0n ? venue.maxSets : 0n;
  const mergeCap = venue ? (venue.preSets < mintCap ? (venue.preSets > 0n ? venue.preSets : 0n) : mintCap) : 0n;
  const setPrice = venue?.setPriceLamports ?? 0n;
  const mintArc = arcs.length;
  arcs.push({ from: 0, to: n, cap: mintCap, cost: setPrice, flow: 0n });
  const mergeArc = arcs.length;
  arcs.push({ from: n, to: 0, cap: mergeCap, cost: -setPrice, flow: 0n });
  const disposalArc = arcs.length;
  // No more of a good can be left over than was brought, so this never binds: the arc is always there, and it is what keeps a price from going below zero.
  for (let k = 0; k < n; k++) arcs.push({ from: k + 1, to: k, cap: supplied + mintCap + 1n, cost: 0n, flow: 0n });

  const nodes = n + 1;
  // A residual arc `2e` is arc `e` forward, and `2e + 1` is it backward.
  const tail = (r: number) => (r & 1 ? arcs[r >> 1]!.to : arcs[r >> 1]!.from);
  const head = (r: number) => (r & 1 ? arcs[r >> 1]!.from : arcs[r >> 1]!.to);
  const price = (r: number) => (r & 1 ? -arcs[r >> 1]!.cost : arcs[r >> 1]!.cost);
  const room = (r: number) => (r & 1 ? arcs[r >> 1]!.flow : arcs[r >> 1]!.cap - arcs[r >> 1]!.flow);

  /** Bellman and Ford from distances `start`, over the residual arcs and `more`. The node that still moved in the last pass, if one did, is on or behind a cycle of negative cost. */
  const relax = (start: readonly (bigint | undefined)[], reversed: boolean, more: readonly { from: number; to: number; cost: bigint }[] = []) => {
    const dist = [...start];
    const by = new Array<number>(nodes).fill(-1);
    let moved = -1;
    for (let pass = 0; pass <= nodes; pass++) {
      moved = -1;
      const step = (u: number, v: number, c: bigint, r: number) => {
        const du = dist[u];
        if (du === undefined) return;
        const dv = dist[v];
        if (dv === undefined || du + c < dv) {
          dist[v] = du + c;
          by[v] = r;
          moved = v;
        }
      };
      for (let r = 0; r < 2 * arcs.length; r++) {
        if (room(r) <= 0n) continue;
        if (reversed) step(head(r), tail(r), price(r), r);
        else step(tail(r), head(r), price(r), r);
      }
      more.forEach((m, j) => step(m.from, m.to, m.cost, -2 - j));
      if (moved < 0) break;
    }
    return { dist, by, moved };
  };

  const everywhere = new Array<bigint>(nodes).fill(0n);
  let optimal = false;
  for (let round = 0; round < 4096; round++) {
    const { by, moved } = relax(everywhere, false);
    if (moved < 0) {
      optimal = true;
      break;
    }
    let v = moved;
    for (let i = 0; i < nodes; i++) v = tail(by[v]!);
    const cycle: number[] = [];
    const first = v;
    do {
      const r = by[v]!;
      cycle.push(r);
      v = tail(r);
    } while (v !== first && cycle.length <= nodes);
    if (v !== first) break;
    let push = room(cycle[0]!);
    for (const r of cycle) if (room(r) < push) push = room(r);
    if (push <= 0n) break;
    for (const r of cycle) arcs[r >> 1]!.flow += r & 1 ? -push : push;
  }

  // Potentials with node 0 at zero. The lowest that support the fills are minus the distances to node 0, which every node reaches by the
  // arcs of what nobody takes. The highest are the distances from node 0, where no good is priced above the highest limit of an order of it.
  const fromZero = new Array<bigint | undefined>(nodes).fill(undefined);
  fromZero[0] = 0n;
  const lowest = relax(fromZero, true).dist.map(d => -(d ?? 0n));
  const ceilings: { from: number; to: number; cost: bigint }[] = [];
  for (let k = 0; k < n; k++) {
    let most = venue ? setPrice : 0n;
    for (const o of orders) if (o.lots > 0n && o.basket[0] <= k && k <= o.basket[1] && o.limitLamports > most) most = o.limitLamports;
    ceilings.push({ from: k, to: k + 1, cost: most });
  }
  const upper = relax(fromZero, false, ceilings);
  const highest = upper.moved < 0 && upper.dist.every(d => d !== undefined) ? (upper.dist as bigint[]) : lowest;

  const fills = orders.map((_, i) => (arcOfOrder[i]! < 0 ? 0n : arcs[arcOfOrder[i]!]!.flow));
  const venueSets = arcs[mintArc]!.flow - arcs[mergeArc]!.flow;
  const strandResiduals = Array.from({ length: n }, (_, k) => arcs[disposalArc + k]!.flow);
  let primalSurplusLamports = -venueSets * setPrice;
  orders.forEach((o, i) => {
    primalSurplusLamports += o.sell ? -fills[i]! * o.limitLamports : fills[i]! * o.limitLamports;
  });

  const bundlePrice = (p: readonly bigint[], [a, b]: readonly [number, number]): bigint => {
    let s = 0n;
    for (let k = Math.max(0, a); k <= b && k < n; k++) s += p[k]!;
    return s;
  };
  const dualOf = (p: readonly bigint[]): bigint => {
    let dual = 0n;
    orders.forEach((o, i) => {
      if (arcOfOrder[i]! < 0) return;
      const edge = o.sell ? bundlePrice(p, o.basket) - o.limitLamports : o.limitLamports - bundlePrice(p, o.basket);
      if (edge > 0n) dual += o.lots * edge;
    });
    const over = bundlePrice(p, [0, n - 1]) - setPrice;
    return dual + (over > 0n ? mintCap * over : mergeCap * -over);
  };
  // The middle of the two, rounded down, supports the fills as both do. Should it ever not close the gap, the lowest do.
  const pricesOf = (potential: readonly bigint[]) => Array.from({ length: n }, (_, k) => potential[k + 1]! - potential[k]!);
  let pricesLamports = pricesOf(lowest.map((d, v) => (d + highest[v]!) >> 1n));
  let dualUpperBoundLamports = dualOf(pricesLamports);
  if (dualUpperBoundLamports !== primalSurplusLamports && optimal) {
    pricesLamports = pricesOf(lowest);
    dualUpperBoundLamports = dualOf(pricesLamports);
  }

  const candidate = orders.findIndex(o => o.isCandidate);
  return {
    pricesLamports,
    fills,
    venueSets,
    candidateFilledLots: candidate < 0 ? 0n : fills[candidate]!,
    candidateBundlePriceLamports: candidate < 0 ? 0n : bundlePrice(pricesLamports, orders[candidate]!.basket),
    primalSurplusLamports,
    dualUpperBoundLamports,
    kktGapLamports: dualUpperBoundLamports - primalSurplusLamports,
    strandResiduals,
    optimal,
    quoteMs: performance.now() - t0,
  };
}

/** Exact integer payoff split of a zero-liquidation waterfall loan (`PartitionMarket` / `Basis::Waterfall`). */
export type WaterfallLoanPayoff = {
  collateralAtoms: bigint;
  seniorDebtUnits: bigint;
  spotPriceUnits: bigint;
  /** Senior lender's claim `min(collateralAtoms, floor(collateralAtoms * seniorDebtUnits / spotPriceUnits))`. */
  lenderAtoms: bigint;
  /** Junior borrower's claim `collateralAtoms - lenderAtoms`. */
  borrowerAtoms: bigint;
  /** Exact sum `lenderAtoms + borrowerAtoms === collateralAtoms`. */
  totalAtoms: bigint;
};

/**
 * Pure-BigInt waterfall split of `collateralAtoms` at `spotPriceUnits` (in the same quote unit as `seniorDebtUnits`, e.g. `10^-6` tUSD).
 * Satisfies exact conservation `lenderAtoms + borrowerAtoms === collateralAtoms` with zero floating-point arithmetic.
 */
export function quoteWaterfallLoanLocal(
  collateralAtoms: bigint,
  seniorDebtUnits: bigint,
  spotPriceUnits: bigint,
): WaterfallLoanPayoff {
  const col = collateralAtoms > 0n ? collateralAtoms : 0n;
  const debt = seniorDebtUnits > 0n ? seniorDebtUnits : 0n;
  if (col === 0n) {
    return { collateralAtoms: 0n, seniorDebtUnits: debt, spotPriceUnits, lenderAtoms: 0n, borrowerAtoms: 0n, totalAtoms: 0n };
  }
  const lenderAtoms = spotPriceUnits <= 0n
    ? col
    : (() => {
        const raw = (col * debt) / spotPriceUnits;
        return raw < col ? raw : col;
      })();
  const borrowerAtoms = col - lenderAtoms;
  return {
    collateralAtoms: col,
    seniorDebtUnits: debt,
    spotPriceUnits,
    lenderAtoms,
    borrowerAtoms,
    totalAtoms: lenderAtoms + borrowerAtoms,
  };
}

// --- A framed specimen and its verifier ---
//
// A specimen is 80 bytes laid out as the head of a proof is: eight bytes that name the kind, a version and a count of rounds, the parts, and a
// tag over all of them. It is not a proof. It is there so that a changed byte has something to be caught by: the checks below read the bytes
// that they are given and nothing else, as a verifier does.

export type ProofSpecimenKind = "mosaic_gbf2" | "zolean_ratchet" | "alpenglow_seal";

export type ProofByteRegion = {
  from: number;
  to: number;
  phase: string;
  field: string;
};

/** Which check refused the bytes. `"reference"`: they are a well-formed frame, and not the one they are compared with. */
export type FrameCheck = "length" | "magic" | "field" | "tag" | "reference";

export type ByteFlipVerdict = {
  valid: boolean;
  verifyMs: number;
  /** Where the bytes differ from the reference, as far as both go. */
  corruptedOffsets: readonly number[];
  firstFailure: {
    check: FrameCheck;
    /** The byte that the check stopped at. For a wrong length it is the first offset that one buffer has and the other does not. */
    byteOffset: number;
    flippedBitsMask: number;
    expectedByte: number;
    actualByte: number;
    region: ProofByteRegion;
    refutationEquation: string;
  } | null;
};

export const SPECIMEN_BYTES = 80;
const SPECIMEN_TAG_AT = 72;
const SPECIMEN_VERSION = 1;
const SPECIMEN_MOST_ROUNDS = 16;
const SPECIMEN_MAGIC: Record<ProofSpecimenKind, string> = { mosaic_gbf2: "DRGMOS02", zolean_ratchet: "ZOLN4371", alpenglow_seal: "SSQRTFY1" };

const SPECIMEN_REGIONS: Record<ProofSpecimenKind, readonly ProofByteRegion[]> = {
  mosaic_gbf2: [
    { from: 0, to: 8, phase: "Magic", field: "DRGMOS02" },
    { from: 8, to: 24, phase: "Commitment", field: "version, rounds, and the root that the witness is committed under" },
    { from: 24, to: 44, phase: "Sumcheck", field: "the round polynomials' values" },
    { from: 44, to: 60, phase: "Accumulator", field: "the deferred claim that the last round leaves" },
    { from: 60, to: 72, phase: "Opening", field: "a queried leaf and its path" },
    { from: 72, to: 80, phase: "Tag", field: "FNV-1a over bytes 0 to 71" },
  ],
  zolean_ratchet: [
    { from: 0, to: 8, phase: "Magic", field: "ZOLN4371" },
    { from: 8, to: 28, phase: "Environment", field: "version, rounds, and the root of the declarations" },
    { from: 28, to: 52, phase: "Derivation", field: "the steps of the equivalence" },
    { from: 52, to: 72, phase: "Cost", field: "the rows of the circuit before and after" },
    { from: 72, to: 80, phase: "Tag", field: "FNV-1a over bytes 0 to 71" },
  ],
  alpenglow_seal: [
    { from: 0, to: 8, phase: "Magic", field: "SSQRTFY1" },
    { from: 8, to: 32, phase: "Statement", field: "version, rounds, and the roots before and after" },
    { from: 32, to: 56, phase: "Exits and data", field: "the root of the exits and of the batch's data" },
    { from: 56, to: 72, phase: "Quorum", field: "the stake that signed" },
    { from: 72, to: 80, phase: "Tag", field: "FNV-1a over bytes 0 to 71" },
  ],
};

const MASK_64 = (1n << 64n) - 1n;

/** FNV-1a, 64 bits, over the first 72 bytes. */
function specimenTag(bytes: Uint8Array): bigint {
  let tag = 0xCBF2_9CE4_8422_2325n;
  for (let i = 0; i < SPECIMEN_TAG_AT; i++) {
    tag ^= BigInt(bytes[i] ?? 0);
    tag = (tag * 0x100_0000_01B3n) & MASK_64;
  }
  return tag;
}

/** The specimen of a kind: the same bytes for the same kind and salt. */
export function buildCanonicalSpecimen(kind: ProofSpecimenKind, seedSalt = 0): Uint8Array {
  const magic = SPECIMEN_MAGIC[kind];
  const out = new Uint8Array(SPECIMEN_BYTES);
  for (let i = 0; i < 8; i++) out[i] = magic.charCodeAt(i);
  // The parts are filled from xorshift64*, seeded by the salt.
  let s = (0x9E37_79B9_7F4A_7C15n ^ (BigInt(seedSalt + 1) * 0xBF58_476D_1CE4_E5B9n)) & MASK_64;
  for (let i = 8; i < SPECIMEN_TAG_AT; i++) {
    s ^= s >> 12n;
    s = (s ^ (s << 25n)) & MASK_64;
    s ^= s >> 27n;
    const mixed = (s * 0x2545_F491_4F6C_DD1Dn) & MASK_64;
    out[i] = Number((mixed >> BigInt((i & 7) * 8)) & 0xFFn);
  }
  out[8] = SPECIMEN_VERSION;
  out[9] = 1 + (out[9]! % SPECIMEN_MOST_ROUNDS);
  const tag = specimenTag(out);
  for (let j = 0; j < 8; j++) out[SPECIMEN_TAG_AT + j] = Number((tag >> BigInt(j * 8)) & 0xFFn);
  return out;
}

export function regionsOfSpecimen(kind: ProofSpecimenKind): readonly ProofByteRegion[] {
  return SPECIMEN_REGIONS[kind];
}

/**
 * Verify `mutated` as a specimen of `kind`, and say where it differs from `reference`.
 *
 * The bytes are checked by themselves first, in this order: their length, the magic, the version and the count of rounds, and the tag
 * computed again over the first 72 bytes. Only bytes that pass are then compared with `reference`. So two equal buffers that are no
 * specimen are refused, and so is a well-formed specimen other than the reference.
 */
export function verifyAndRefuteBytes(
  kind: ProofSpecimenKind,
  reference: Uint8Array,
  mutated: Uint8Array,
): ByteFlipVerdict {
  const t0 = performance.now();
  const regions = SPECIMEN_REGIONS[kind];
  const corruptedOffsets: number[] = [];
  const shared = Math.min(reference.length, mutated.length);
  for (let i = 0; i < shared; i++) {
    if (reference[i] !== mutated[i]) corruptedOffsets.push(i);
  }
  const hex2 = (b: number) => b.toString(16).padStart(2, "0");
  const refuse = (check: FrameCheck, byteOffset: number, why: string): ByteFlipVerdict => {
    const expectedByte = reference[byteOffset] ?? 0;
    const actualByte = mutated[byteOffset] ?? 0;
    const flippedBitsMask = expectedByte ^ actualByte;
    const region = regions.find(r => byteOffset >= r.from && byteOffset < r.to) ?? regions[regions.length - 1]!;
    const bits: number[] = [];
    for (let b = 0; b < 8; b++) if ((flippedBitsMask >> b) & 1) bits.push(b);
    const changed = byteOffset < shared && flippedBitsMask ? `byte[${byteOffset}] = 0x${hex2(actualByte)}, was 0x${hex2(expectedByte)} (bit ${bits.join(", ")}): ` : "";
    return {
      valid: false,
      verifyMs: performance.now() - t0,
      corruptedOffsets,
      firstFailure: { check, byteOffset, flippedBitsMask, expectedByte, actualByte, region, refutationEquation: changed + why },
    };
  };

  if (mutated.length !== SPECIMEN_BYTES) {
    // Too short: the first byte that is missing. Too long: the first byte past the end.
    const at = mutated.length < SPECIMEN_BYTES ? mutated.length : SPECIMEN_BYTES;
    return refuse("length", at, `${mutated.length} bytes, and a specimen has ${SPECIMEN_BYTES}: offset ${at} is the first that is ${mutated.length < SPECIMEN_BYTES ? "missing" : "past the end"}`);
  }
  const magic = SPECIMEN_MAGIC[kind];
  for (let i = 0; i < 8; i++) {
    if (mutated[i] !== magic.charCodeAt(i)) return refuse("magic", i, `the magic is not ${magic}`);
  }
  if (mutated[8] !== SPECIMEN_VERSION) return refuse("field", 8, `version ${mutated[8]}, and this verifier reads version ${SPECIMEN_VERSION}`);
  if (mutated[9]! < 1 || mutated[9]! > SPECIMEN_MOST_ROUNDS) return refuse("field", 9, `${mutated[9]} rounds, outside 1 to ${SPECIMEN_MOST_ROUNDS}`);
  const tag = specimenTag(mutated);
  let carried = 0n;
  for (let j = 0; j < 8; j++) carried |= BigInt(mutated[SPECIMEN_TAG_AT + j]!) << BigInt(j * 8);
  if (tag !== carried) {
    // The tag says that a byte changed and not which one. The reference does, where it has the same length.
    const at = corruptedOffsets[0] ?? SPECIMEN_TAG_AT;
    return refuse("tag", at, `the tag over bytes 0 to 71 is 0x${tag.toString(16).padStart(16, "0")}, and the frame carries 0x${carried.toString(16).padStart(16, "0")}`);
  }
  if (reference.length !== mutated.length) {
    const at = Math.min(reference.length, mutated.length);
    return refuse("reference", at, `a well-formed specimen, and the reference has ${reference.length} bytes`);
  }
  if (corruptedOffsets.length > 0) return refuse("reference", corruptedOffsets[0]!, "a well-formed specimen, and not the one it is compared with");
  return { valid: true, verifyMs: performance.now() - t0, corruptedOffsets: [], firstFailure: null };
}
