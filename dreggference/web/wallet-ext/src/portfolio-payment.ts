// SPDX-License-Identifier: AGPL-3.0-or-later
import type { VenuePayment } from "./book-receipt.ts";
import { isKey } from "./portfolio.ts";
import { portfolioFee, type PortfolioIntent, type PortfolioOrder } from "./portfolio-order.ts";
import type { Step } from "./tape.ts";

// Keep the intent and absolute expiry for a fresh admission, never an
// authorization. The review identifier also covers the deployment pins.
export type PortfolioReview = {
  intent: PortfolioIntent; expected: PortfolioOrder["expected"]; fingerprint: string;
};
type MarginPayment = {
  key: string; escrowKey: string; salt: string; issuers: string[]; fee: string;
};
export type Payment = VenuePayment & { margin?: MarginPayment };

export function marginPayment(r: PortfolioOrder): MarginPayment {
  const q = r.expected;
  return { key: r.approval.update.key, escrowKey: q.vkHex, salt: q.salt, issuers: q.keys.slice(1, -1), fee: q.fee };
}

type Approval = {
  from: string; to: string; until: string; tx: string; auth: string[];
  uses: { account: string; nonce: string; digest: string }[];
  change: null | { account: string; next: string; auth: string };
};
const valid = (a: unknown) => typeof a === "string" && /^(?:[0-9a-f]{2})+$/.test(a);
export function signedMargin(r: PortfolioOrder, response: Record<string, unknown>) {
  const q = r.expected, s = response as Approval, use = s.uses?.[0];
  const bad = new Error("The wallet did not approve the reviewed portfolio payment.");
  if (!use || s.uses.length !== 1 || use.account !== q.holder || s.from !== q.holder || s.to !== q.home ||
      s.until !== q.until || !Array.isArray(s.auth)) throw bad;
  if (s.change) {
    if (s.auth.length || s.tx !== "00".repeat(32) || s.change.account !== q.holder ||
        !isKey(s.change.next) || !valid(s.change.auth)) throw bad;
    return { change: s.change };
  }
  if (s.change !== null || use.nonce !== q.nonce || use.digest !== q.message_hex ||
      s.tx !== q.tx || s.auth.length !== 1 || !valid(s.auth[0])) throw bad;
  return { action: { act: "margin", order: r.order, signature_hex: s.auth[0]! } };
}

// The tape has already passed verifyBatch. The fee closes the transaction.
// Funding creates the account before the transaction. First release reads
// both issuers, while pickup needs only the outstanding partial escrow.
export function marginDelta(batch: Step[], p: VenuePayment, m: MarginPayment): bigint {
  const found = batch.filter(t => t.digest === p.tx);
  const items = found[0]?.items ?? [], escrow = items[0], mine = items.at(-2), fee = items.at(-1);
  const cost = BigInt(p.cost), funding = cost > 0n, charge = funding ? portfolioFee : 0n;
  const nonce = funding ? 0n : m.issuers.length ? 1n : 2n;
  const bad = new Error("The batch does not show this signed portfolio payment.");
  if (found.length !== 1 || found[0]?.salt !== m.salt || items.length !== m.issuers.length + 3 ||
      cost === 0n || p.fee !== String(charge) || p.fee !== m.fee || (funding && m.issuers.length) ||
      ![0, 2].includes(m.issuers.length) || new Set([p.account, p.venue, ...m.issuers]).size !== m.issuers.length + 2 ||
      escrow?.is !== "leg" || escrow.signed || escrow.account !== p.venue || escrow.key !== m.escrowKey ||
      escrow.floor !== null || escrow.nonce !== nonce || escrow.lamports !== cost ||
      mine?.is !== "leg" || !mine.signed || mine.account !== p.account || mine.key !== m.key || mine.floor !== null ||
      mine.nonce !== BigInt(p.nonce) || mine.until !== BigInt(p.until) || mine.lamports !== -cost - charge ||
      fee?.is !== "fee" || fee.lamports !== charge ||
      items.slice(0, -1).some(x => x.is !== "leg" || x.asset !== "0" || x.amount !== 0n)) throw bad;
  m.issuers.forEach((issuer, i) => {
    const leg = items[i + 1];
    if (leg?.is !== "leg" || leg.signed || leg.account !== issuer || leg.lamports !== 0n) throw bad;
  });
  return mine.lamports;
}
