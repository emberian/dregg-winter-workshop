// SPDX-License-Identifier: AGPL-3.0-or-later
// Range partitions only. See partition_key::{even,Basis::pays} and
// polytope_margin::{Terms::floor,settle}. No price requests or signer needed.
import type { BearerPartition, Markets } from "./node.ts";

export type PortfolioMarket = BearerPartition & {
  q: string; opens?: string; prices: string[] | null; failurePrices?: string[]; participantOpened?: boolean;
  resolution: "resolved" | "equal_split_at_deadline" | "awaiting_resolution" | "awaiting_publication";
  feed: { time: string; rule: "two_of_three"; value: string | null };
};

export const LIMIT = 1n << 62n;
export const isKey = (s: unknown): s is string => typeof s === "string" && /^(?!0{64}$)[0-9a-f]{64}$/.test(s);
const natural = (s: unknown): s is string => typeof s === "string" && /^(0|[1-9]\d{0,19})$/.test(s) && BigInt(s) < 1n << 64n;
const positive = (s: unknown): s is string => natural(s) && BigInt(s) > 0n && BigInt(s) < LIMIT;
const labels = (xs: unknown): xs is string[] => Array.isArray(xs) && xs.length >= 2 && xs.length <= 64 &&
  xs.every(x => typeof x === "string" && x.trim().length > 0);

function split(q: bigint, k: number) {
  const at = (i: number) => q * BigInt(i) / BigInt(k);
  return Array.from({ length: k }, (_, i) => at(i + 1) - at(i));
}

export function isPortfolioMarket(m: BearerPartition): m is PortfolioMarket {
  const v = m as Partial<PortfolioMarket>, feed = v?.feed;
  if (!isKey(v?.address) || !positive(v.q) || !natural(v.cut) || !labels(v.legs) || v.legs.length !== 2 ||
      !natural(v.deadline) || !natural(v.publicationSlot) || BigInt(v.publicationSlot) >= BigInt(v.deadline) ||
      !feed || !isKey(feed.address) || feed.time !== v.publicationSlot || feed.rule !== "two_of_three" ||
      !Array.isArray(feed.reporters) || feed.reporters.length !== 3 || !feed.reporters.every(isKey) ||
      new Set(feed.reporters).size !== 3 || !(feed.value === null || natural(feed.value)) ||
      !(v.opens === undefined || natural(v.opens)) ||
      !(v.resolution === "awaiting_publication" || v.resolution === "awaiting_resolution" ||
        v.resolution === "equal_split_at_deadline" || v.resolution === "resolved")) return false;
  if (v.failurePrices !== undefined && (!Array.isArray(v.failurePrices) || v.failurePrices.length !== 2 ||
      split(BigInt(v.q), 2).some((n, i) => v.failurePrices![i] !== String(n)))) return false;
  return v.resolution === "resolved"
    ? Array.isArray(v.prices) && v.prices.length === 2 && v.prices.every(natural) &&
      BigInt(v.prices[0]!) + BigInt(v.prices[1]!) === BigInt(v.q)
    : v.prices === null;
}

export type RangeMarket = {
  address: string; name: string; legs: string[]; cuts: bigint[]; q: bigint; rule: string;
  issuer?: PortfolioMarket;
};

export function issuerRange(v: PortfolioMarket): RangeMarket {
  return { address: v.address, name: v.name, legs: v.legs, cuts: [BigInt(v.cut)], q: BigInt(v.q),
    rule: "feed/" + v.feed.address + "/" + v.feed.time, issuer: v };
}

// The private template is never a substitute for the issuer. It can still
// illustrate a range payoff locally when no pair has proof support.
export function portfolioMarkets(m: Pick<Markets, "claims" | "bearerPartitions" | "slot">): RangeMarket[] {
  const issuers = (m.bearerPartitions ?? []).filter(isPortfolioMarket)
    .filter(v => v.resolution === "awaiting_publication" && v.feed.value === null &&
      BigInt(m.slot) < BigInt(v.publicationSlot)).map(issuerRange);
  const ranges = m.claims.flatMap<RangeMarket>(({ of, name, outcome, baseObservation }) => {
    if (baseObservation || outcome || !("ranges" in of.shape) || !positive(of.q) || !labels(of.legs) ||
        !isKey(of.address) || !natural(of.deadline) || BigInt(m.slot) >= BigInt(of.deadline)) return [];
    const { cuts } = of.shape.ranges;
    if (!Array.isArray(cuts) || cuts.length + 1 !== of.legs.length || !cuts.every(natural) ||
        cuts.some((c, i) => i && BigInt(cuts[i-1]!) > BigInt(c))) return [];
    const rule = /^(?:[0-9a-f]{2})+$/.test(of.rule) ? "rule/" + of.rule : "unknown/" + of.address;
    return [{ address: of.address, name, legs: of.legs, cuts: cuts.map(BigInt), q: BigInt(of.q), rule }];
  });
  const all = [...issuers, ...ranges];
  const seen = new Set<string>(), duplicates = new Set<string>();
  for (const v of all) {
    if (seen.has(v.address)) duplicates.add(v.address);
    seen.add(v.address);
  }
  return all.filter(v => !duplicates.has(v.address));
}

export function units(text: string) {
  if (!/^-?\d{1,19}$/.test(text) || BigInt(text) < -(1n << 63n) || BigInt(text) >= 1n << 63n)
    throw new Error("Enter whole claim units within the signed 64-bit range.");
  return BigInt(text);
}

const debt = (n: bigint) => n < 0n ? -n : 0n;
const max = (x: bigint, y: bigint) => x > y ? x : y;

function outcomes(m: RangeMarket, coef: bigint[]) {
  if (coef.length !== m.legs.length || !coef.some(n => n !== 0n) ||
      coef.some(n => n < -(1n << 63n) || n >= 1n << 63n)) throw new Error("Choose at least one outcome in each market.");
  const failure = split(m.q, coef.length);
  const valid = coef.map((n, i) => ({
    name: m.legs[i]!, net: n * m.q, low: m.cuts[i-1] ?? 0n, high: m.cuts[i] ?? (1n << 64n),
  })).filter(row => row.low < row.high);
  // Missed deadlines are independent even on a single feed. Failure is
  // compatible with every interval, including failure of the other market.
  valid.push({ name: "Failure", net: failure.reduce((s, n, i) => s + n * coef[i]!, 0n), low: 0n, high: 1n << 64n });
  return { valid, failure, separate: coef.reduce((s, n) => max(s, debt(n) * m.q), 0n) };
}

export function planPair(markets: [RangeMarket, RangeMarket], coef: [bigint[], bigint[]]) {
  const [a, b] = markets;
  if (a.address === b.address) throw new Error("Choose two different markets.");
  const first = outcomes(a, coef[0]), second = outcomes(b, coef[1]);
  const shared = a.rule === b.rule;
  const rows = first.valid.flatMap(x => second.valid.flatMap(y => {
    if (shared && (x.low >= y.high || y.low >= x.high)) return [];
    const net = x.net + y.net;
    return [{ a: x.name, b: y.name, net, claim: debt(net), prompt: debt(x.net) + debt(y.net) }];
  }));
  const separate = first.separate + second.separate;
  const posted = rows.reduce((v, r) => max(v, r.claim), 0n);
  const prompt = rows.reduce((v, r) => max(v, r.prompt), 0n);
  return { markets, coef, shared, separate, posted, prompt, savings: separate - posted,
    failure: [first.failure, second.failure],
    scenarios: rows.map(r => ({ ...r, refund: posted - r.claim, promptRefund: prompt - r.claim })) };
}
export type PortfolioPlan = ReturnType<typeof planPair>;
