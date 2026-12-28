// SPDX-License-Identifier: AGPL-3.0-or-later
import { U64, actionJson, words, type Markets, type NodeState, type VenueStatus } from "./node.ts";
import { actionReadiness, type Method } from "./readiness.ts";
import { LIMIT, isKey, isPortfolioMarket, issuerRange, planPair, units, type PortfolioMarket, type PortfolioPlan } from "./portfolio.ts";
import { opening, paymentMessage, releaseSalt, type BoundPosition, type Share } from "./portfolio-proof.ts";

export const portfolioFee = 5000n;
export type Position = BoundPosition & VenueStatus & {
  settled: boolean; paidAlone: Share | null; lockedLamports: string;
  liabilityOwed: string | null; excessCollateralRefund: string | null;
};
export type PortfolioSnapshot = Markets & { marginShape?: string | null; marginPositions?: Position[] };
export type PortfolioIntent =
  | { kind: "fund"; markets: string[]; coef: string[][]; claimant: string; salt: string; terms: string }
  | { kind: "release"; escrow: string; only: Share };
type Owner = { seq: string; lamports: string; nonce: string; under: string | null; commitment: string };

export function termsOf(p: PortfolioPlan) {
  return JSON.stringify(p.markets.map(({ issuer: v }) => v && [
    v.address, v.q, v.cut, v.publicationSlot, v.feed.address, v.feed.reporters, v.opens, v.hall?.closes, v.deadline, v.legs,
  ]));
}

export function checkFields(got: unknown, expected: object) {
  if (!got || typeof got !== "object" || Object.entries(expected).some(([k, v]) =>
      JSON.stringify((got as Record<string, unknown>)[k]) !== JSON.stringify(v)))
    throw new Error("The node’s portfolio terms, amounts or transaction differ from this review.");
}

function issuer(m: Markets, address: string) {
  const found = m.bearerPartitions?.filter(x => x.address === address);
  if (found?.length !== 1 || !isPortfolioMarket(found[0]!)) throw new Error("Missing or ambiguous public issuer.");
  return found[0]!;
}

function prices(v: PortfolioMarket, slot: bigint, failure: bigint[]) {
  if (v.prices && v.feed.value !== null) {
    const expected = BigInt(v.feed.value) < BigInt(v.cut) ? [v.q, "0"] : ["0", v.q];
    if (v.prices.every((n, i) => n === expected[i])) return expected.map(BigInt);
  }
  if (slot >= BigInt(v.deadline) && (!v.prices || v.prices.every((n, i) => n === String(failure[i])))) return failure;
  throw new Error("Wait for both issuers to resolve or reach their deadlines.");
}

function payout(p: PortfolioPlan, slot: bigint) {
  const rows = p.markets.map((m, i) => prices(m.issuer!, slot, p.failure[i]!));
  const net = rows.reduce((s, row, i) => row.reduce((t, n, j) => t + n * p.coef[i]![j]!, s), 0n);
  const claim = net < 0n ? -net : 0n;
  if (claim > p.posted) throw new Error("The selected outcomes exceed the funded amount.");
  return { rows, claim, refund: p.posted - claim };
}

export function cutoff(v: PortfolioMarket) {
  const at = v.opens ?? v.hall?.closes;
  if (!at || !/^[1-9]\d{0,19}$/.test(at) || BigInt(at) > BigInt(v.publicationSlot) ||
      (v.hall && v.hall.closes !== at)) throw new Error("The issuer has no consistent funding window.");
  return BigInt(at);
}

export function portfolioOrder(method: Method, state: NodeState, m: PortfolioSnapshot, instance: string,
  holder: string, a: Owner, intent: PortfolioIntent, reviewedUntil?: string) {
  const slot = BigInt(state.slot) + 1n;
  if (method !== "proof" || !state.slot || state.slot !== m.slot || !isKey(m.marginShape) ||
      !Array.isArray(m.marginPositions) || !m.venueProofs || BigInt(a.seq) + 1n !== BigInt(state.batches) ||
      !isKey(a.under) || a.commitment !== "01" + "00".repeat(49))
    throw new Error("This account needs a current proof network, margin key and one-time wallet.");
  const available = (venue: string, target: VenueStatus & { address: string }) => target.proofMode === "l1_proof" &&
    actionReadiness(method, venue, target.address, target, state, m) === "available";
  const release = intent.kind === "release" ? intent : undefined;
  const records = release && m.marginPositions.filter(v => v.address === release.escrow);
  const old = records?.length === 1 ? records[0] : undefined;
  if (release && (!old || !available("polytopeMargin", old) || old.settled !== false ||
      (old.paidAlone !== null && old.paidAlone !== "claim" && old.paidAlone !== "refund") ||
      old.paidAlone === release.only || (release.only !== "claim" && release.only !== "refund")))
    throw new Error("This share is already paid or has no proof-supported escrow.");
  const src = intent.kind === "fund" ? intent : old!;
  if (src.markets.length !== 2 || src.coef.length !== 2) throw new Error("Two public markets are required.");
  const x = issuer(m, src.markets[0]!), y = issuer(m, src.markets[1]!);
  if (![x,y].every(v => available("claims", v))) throw new Error("Both issuer accounts need current L1 proof support.");
  const plan = planPair([issuerRange(x), issuerRange(y)], [src.coef[0]!.map(units), src.coef[1]!.map(units)]);
  const { posted } = plan;
  if (!posted || posted >= LIMIT || plan.separate >= 1n << 64n) throw new Error("No positive, representable margin deposit.");
  const fee = old ? 0n : portfolioFee;
  let until = slot + 20n;
  if (intent.kind === "fund") {
    if (intent.terms !== termsOf(plan)) throw new Error("The selected contract terms changed.");
    for (const v of [x,y]) {
      const end = cutoff(v);
      if (slot >= end || v.resolution !== "awaiting_publication" || v.feed.value !== null)
        throw new Error("The issuer’s funding window is closed.");
      if (until >= end) until = end - 1n;
    }
  }
  if (reviewedUntil !== undefined) {
    const fixed = BigInt(reviewedUntil);
    if (fixed < slot || fixed > until) throw new Error("The reviewed portfolio expired. Check it again.");
    until = fixed;
  }
  const salt = intent.kind === "fund" ? intent.salt : old!.positionSalt;
  const bound = opening(plan, old?.payer ?? holder, src.claimant, salt, m.marginShape);
  const home = bound.address;
  let delta = -(posted + fee), keys = [home, holder], txSalt = salt;
  let liabilityOwed: string | null = null, excessCollateralRefund: string | null = null;
  let left = posted, paidAlone: Share | null = null;
  const pickup = !!old?.paidAlone;
  if (old && release) {
    checkFields(old, bound);
    if ((release.only === "claim" ? old.claimant : old.payer) !== holder)
      throw new Error("This account is not the beneficiary of that share.");
    const paid = payout(plan, slot);
    delta = paid[release.only];
    if (!delta) throw new Error("This share pays zero. No receipt is needed.");
    left = pickup ? 0n : posted - delta;
    if (old.lockedLamports !== String(delta + left)) throw new Error("Unexpected remaining collateral.");
    liabilityOwed = String(paid.claim);
    excessCollateralRefund = String(paid.refund);
    if (pickup || old.liabilityOwed !== null || old.excessCollateralRefund !== null)
      checkFields(old, { liabilityOwed, excessCollateralRefund });
    if (!pickup) keys = [home, x.address, y.address, holder];
    paidAlone = left ? release.only : null;
    txSalt = releaseSalt(bound, release.only, paid.rows, delta, left, pickup);
  } else if (m.marginPositions.some(v => v.address === home) || [state, m].some(s => s.venueProofs?.some(v => v.address === home))) {
    throw new Error("This escrow already exists. Check the previous payment.");
  }
  if (BigInt(a.lamports) + delta < 0n) throw new Error("Insufficient SOL for the collateral and fee.");
  if (BigInt(a.lamports) + delta >= LIMIT || delta <= -LIMIT || until >= 1n << 64n)
    throw new Error("The portfolio transfer exceeds the ledger limit.");
  const action = release ? { do: "release", escrow_hex: home, only: release.only } : {
    do: "fund", markets: bound.markets, coef: plan.coef.map(row => row.map(n => new U64(n))),
    claimant: bound.claimant, salt: words(salt), fee: new U64(fee), posted: new U64(posted),
  };
  const order = { owner_key: words(holder), until: new U64(until), action };
  const expected = { ...bound, ...paymentMessage(keys, txSalt, delta, a.under, instance, a.nonce, until),
    home, holder, keys, salt: txSalt, fee: String(fee), nonce: a.nonce, slot: String(slot), until: String(until),
    lamports: String(delta), asset: "0", amount: "0", liabilityOwed, excessCollateralRefund,
    paidAlone, settled: !left, closes: !left, lockedLamports: String(left), proofMode: "l1_proof" };
  const margin = release ? { receive: { escrow: home, markets: pickup ? null : bound.markets } }
    : { fund: { escrow: home, markets: bound.markets, coef: bound.coef, payer: holder, claimant: bound.claimant,
      system: bound.systemHex, shape: bound.shapeHex } };
  const approval = { update: { nonce: a.nonce, commitment: a.commitment, key: a.under, lamports: release ? delta : posted,
    fee, maxFee: fee, what: { margin }, until, salt: txSalt } };
  // Batches can advance during review. Recheck admission, balances and the
  // current slot every time, retaining the original absolute expiry.
  return { order, expected, approval, fingerprint: actionJson([instance, termsOf(plan), order, { ...expected, slot: null }]) };
}
export type PortfolioOrder = ReturnType<typeof portfolioOrder>;
