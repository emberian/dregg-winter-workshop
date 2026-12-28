// SPDX-License-Identifier: AGPL-3.0-or-later
import { U64, Unconfirmed, type Markets, type Node } from "../../wallet-ext/src/node.ts";
import { isKey, isPortfolioMarket, LIMIT, type PortfolioMarket } from "../../wallet-ext/src/portfolio.ts";
import { actionReadiness } from "../../wallet-ext/src/readiness.ts";
import { base58 } from "../../wallet-ext/src/wire.ts";

export type Terms = { feed: string; cut: bigint; q: bigint; closes: bigint; deadline: bigint };
export type Review = {
  address: string; hall: string; basisOf: string; feed: string; reporters: string[];
  publicationSlot: string; cut: string; q: string; closes: string; deadline: string;
  rule: "two_of_three"; failurePrices: string[]; proofMode: "l1_proof";
};

export function hallLink(basis: string, hall: string) {
  return "#/markets/claims/" + base58(basis) + "/hall/" + base58(hall);
}

export function matchesHall(at: string, id: string) {
  return !at.startsWith("hall/") || (isKey(id) && at === "hall/" + base58(id));
}

// Only genesis entries on nodes that understand participant openings.
// A claim template, dealer or new issuer is never an enrollment source.
export function sources(m: Markets) {
  return (m.bearerPartitions ?? []).filter(isPortfolioMarket).filter(v =>
    v.participantOpened === false && !!v.failurePrices && v.resolution === "awaiting_publication" &&
    v.feed.value === null && BigInt(v.publicationSlot) >= BigInt(m.slot) + 3n &&
    isKey(v.basisOf) && m.claims.some(c => c.of.address === v.basisOf) &&
    !!m.venueProofs && actionReadiness("proof", "claims", v.address, v, m) === "available" &&
    !!v.hall && actionReadiness("proof", "hall", v.hall.address, v.hall, m) === "available");
}

export function wire(t: Terms, v: PortfolioMarket, slot: string) {
  if (t.feed !== v.feed.address || t.cut <= 0n || t.cut >= 1n << 64n)
    throw new Error("Choose an enrolled feed and a positive 64-bit cutoff.");
  if (t.q <= 0n || t.q >= LIMIT) throw new Error("Enter a positive set price within the ledger limit.");
  const time = BigInt(v.publicationSlot);
  if (t.closes < BigInt(slot) + 3n || t.closes > time)
    throw new Error("Leave a full order slot after creation and close by publication.");
  if (t.deadline < time + 5n || t.deadline >= 1n << 64n)
    throw new Error("Allow at least five slots after publication for resolution.");
  return { feed: t.feed, cut: new U64(t.cut), q: new U64(t.q), closes: new U64(t.closes), deadline: new U64(t.deadline) };
}

function same(a: unknown, b: string[]) {
  return Array.isArray(a) && a.length === b.length && a.every((x, i) => x === b[i]);
}

export function checkReview(r: Review, t: Terms, v: PortfolioMarket, expected?: Review) {
  if (!r || !isKey(r.address) || !isKey(r.hall) || r.address === r.hall || r.address === v.address ||
      r.hall === v.hall?.address || r.basisOf !== v.basisOf || r.feed !== t.feed || r.feed !== v.feed.address ||
      r.publicationSlot !== v.publicationSlot || !same(r.reporters, v.feed.reporters) ||
      r.proofMode !== "l1_proof" || r.rule !== "two_of_three" || r.q !== String(t.q) || r.cut !== String(t.cut) ||
      r.closes !== String(t.closes) || r.deadline !== String(t.deadline) ||
      !same(r.failurePrices, [String(t.q / 2n), String(t.q - t.q / 2n)]) ||
      (expected && (r.address !== expected.address || r.hall !== expected.hall)))
    throw new Error("The node returned different partition terms or accounts.");
  return r;
}

export function listed(m: Markets | null, r: Review) {
  const rows = m?.bearerPartitions?.filter(v => v.address === r.address || v.hall?.address === r.hall);
  const x = rows?.[0];
  return !!m?.venueProofs && rows?.length === 1 && !!x && isPortfolioMarket(x) && x.participantOpened === true &&
    x.address === r.address && x.basisOf === r.basisOf && x.hall?.address === r.hall &&
    x.feed.address === r.feed && same(x.feed.reporters, r.reporters) && x.publicationSlot === r.publicationSlot &&
    x.q === r.q && x.cut === r.cut && x.hall.closes === r.closes && x.opens === r.closes &&
    x.deadline === r.deadline && same(x.failurePrices, r.failurePrices) &&
    actionReadiness("proof", "claims", x.address, x, m) === "available" &&
    actionReadiness("proof", "hall", x.hall.address, x.hall, m) === "available";
}

export async function review(node: Node, t: Terms, source: PortfolioMarket, slot: string) {
  const config = wire(t, source, slot);
  const result = await node.marketQuote<Review>({ venue: "open_partition", terms: config });
  return checkReview(result, t, source);
}

export async function open(node: Node, t: Terms, source: PortfolioMarket, slot: string, approved: Review) {
  const terms = wire(t, source, slot);
  checkReview(approved, t, source);
  const result = await node.market<Review>({ act: "open_partition", terms });
  try {
    checkReview(result, t, source, approved);
    if (listed(await node.markets(), approved)) return;
  } catch {
    // A write may already have reached a batch. Never replay it to recover a reply.
  }
  throw new Unconfirmed("Look up the reviewed issuer and hall in the markets list.");
}
