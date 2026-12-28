// SPDX-License-Identifier: AGPL-3.0-or-later
import { sha256 } from "@noble/hashes/sha2.js";
import { opening } from "../../wallet-ext/src/portfolio-proof.ts";
import { checkFields, cutoff, portfolioFee, termsOf, type PortfolioSnapshot } from "../../wallet-ext/src/portfolio-order.ts";
import { LIMIT, isKey, isPortfolioMarket, issuerRange, planPair, portfolioMarkets, units, type PortfolioPlan } from "../../wallet-ext/src/portfolio.ts";
import type { Network } from "../../wallet-ext/src/wallet.ts";
import { hex } from "../../wallet-ext/src/wire.ts";

// No node URL, free text, signer inputs or amounts supplied by the sender.
// The checksum detects edits and stale terms. Anyone can make another valid
// proposal, so the payer must independently supply the claimant at funding.
const version = "proposal/v1";
const digest = (fields: unknown[]) => hex(sha256(new TextEncoder().encode(JSON.stringify(fields))));
function deployment(n: Network | undefined) {
  if (!n || ![n.bridge, n.vault, n.chain, n.instance, n.anchor].every(x => typeof x === "string" && x.length))
    throw new Error("Wait for the current network.");
  return digest([version, n.bridge, n.vault, n.chain, n.instance, n.anchor]);
}

function termsPath(n: Network | undefined, m: PortfolioSnapshot, plan: PortfolioPlan, payer: string, claimant: string) {
  const ids = plan.markets.map(x => x.address);
  if (![...ids, payer, claimant].every(isKey) || new Set([...ids, payer, claimant]).size !== 4)
    throw new Error("Use distinct issuer, payer and claimant accounts.");
  if (!isKey(m.marginShape)) throw new Error("This network has no portfolio proof key.");
  if (!plan.posted || plan.posted + portfolioFee >= LIMIT || plan.separate >= 1n << 64n)
    throw new Error("Choose a positive reserve within the ledger limit.");
  const fields = [version, deployment(n), ...ids, payer, claimant, ...plan.coef.flat().map(String)];
  const check = digest([fields, termsOf(plan), plan.markets.map(v => [v.name, v.issuer?.basisOf, v.issuer?.hall?.address]),
    m.marginShape, String(plan.posted), String(portfolioFee)]);
  return [...fields, check].join(".");
}

export function proposalFor(n: Network | undefined, m: PortfolioSnapshot, plan: PortfolioPlan, payer: string, claimant: string) {
  const path = termsPath(n, m, plan, payer, claimant);
  const ends = plan.markets.map(({ issuer, address }) => {
    const matches = m.bearerPartitions?.filter(v => v.address === address);
    if (!issuer || matches?.length !== 1 || matches[0] !== issuer || issuer.resolution !== "awaiting_publication" ||
        issuer.feed.value !== null || issuer.proofMode !== "l1_proof")
      throw new Error("Choose two open, proof-supported public issuers.");
    const end = cutoff(issuer);
    if (BigInt(m.slot) + 1n >= end) throw new Error("The funding window has closed.");
    return end;
  });
  const lastSlot = (ends[0]! < ends[1]! ? ends[0]! : ends[1]!) - 1n;
  return { path, plan, payer, claimant, lastSlot };
}
export type Proposal = ReturnType<typeof proposalFor>;

function decode(path: string, n: Network | undefined) {
  const invalid = new Error("Invalid portfolio proposal. Ask for a new link.");
  if (path.length > 512) throw invalid;
  const [tag, network, a, b, payer, claimant, ...rest] = path.split(".");
  if (tag !== version || !isKey(network) || !isKey(a) || !isKey(b) || !isKey(payer) || !isKey(claimant) ||
      rest.length !== 5 || !isKey(rest[4])) throw invalid;
  if (network !== deployment(n)) throw new Error("This proposal is for a different network.");
  const coef: [bigint[], bigint[]] = [rest.slice(0, 2).map(units), rest.slice(2, 4).map(units)];
  return { a, b, payer, claimant, coef };
}

export function readProposal(path: string, n: Network | undefined, m: PortfolioSnapshot): Proposal {
  const { a, b, payer, claimant, coef } = decode(path, n);
  const markets = portfolioMarkets(m);
  const issuer = (id: string) => {
    const match = markets.find(v => v.address === id);
    if (!match?.issuer) throw new Error("A proposed issuer is missing, ambiguous or closed.");
    return match;
  };
  const plan = planPair([issuer(a), issuer(b)], coef);
  const result = proposalFor(n, m, plan, payer, claimant);
  if (result.path !== path) throw new Error("The proposal or issuer terms changed. Ask for a new link.");
  return result;
}

/** The same unsigned proposal can describe several positions. Return only
 * locally reconstructed addresses. A listing cannot establish funding,
 * settlement, or that this URL was how either party reached the terms. */
export function proposalPositions(path: string, n: Network | undefined, m: PortfolioSnapshot): string[] {
  if (!Array.isArray(m.marginPositions) || !m.marginPositions.length || !isKey(m.marginShape)) return [];
  try {
    const { a, b, payer, claimant, coef } = decode(path, n);
    // Closed issuers may still have an unpaid position. They must never
    // flow back into the open-issuer funding path above.
    const issuer = (address: string) => {
      const found = m.bearerPartitions?.filter(v => v.address === address);
      const v = found?.[0];
      if (!v || found?.length !== 1 || !isPortfolioMarket(v) || v.proofMode !== "l1_proof" ||
          m.claims.some(c => c.of.address === address)) throw new Error("Missing or ambiguous issuer.");
      return issuerRange(v);
    };
    const plan = planPair([issuer(a), issuer(b)], coef);
    if (termsPath(n, m, plan, payer, claimant) !== path) return [];
    const counts = new Map<string, number>();
    for (const row of m.marginPositions) {
      if (row) counts.set(row.address, (counts.get(row.address) ?? 0) + 1);
    }
    const matches: string[] = [];
    for (const row of m.marginPositions) {
      if (!row || counts.get(row.address) !== 1 || row.proofMode !== "l1_proof" ||
          row.payer !== payer || row.claimant !== claimant || row.markets?.[0] !== a || row.markets?.[1] !== b ||
          row.posted !== String(plan.posted) || row.shapeHex !== m.marginShape || !isKey(row.positionSalt)) continue;
      try {
        const bound = opening(plan, payer, claimant, row.positionSalt, m.marginShape);
        checkFields(row, bound);
        matches.push(bound.address);
      } catch { /* One mismatched listing need not hide a different position. */ }
    }
    return matches.sort();
  } catch { return []; }
}
