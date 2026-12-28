// SPDX-License-Identifier: AGPL-3.0-or-later
import { publicQuotes, type QuoteFloor, type QuoteKind, type PublicQuote } from "../../src/lib/public_quotes.ts";
import { quoteOrderbookLocal } from "../../src/quoting.ts";
import { verifySharedBook } from "./checked-book.ts";
import type { Core } from "./core.ts";
import type { Markets, Node, NodeState } from "./node.ts";
import { actionReadiness } from "./readiness.ts";
import { base58 } from "./wire.ts";

export type BookSnapshot = { opening: boolean; address: string; anchor: string; commitment: string; slot: string; asset: string; feeParts: string };
export type Review = Omit<BookSnapshot, "opening"> & {
  pays: bigint; sell?: boolean; give?: bigint;
  kind?: QuoteKind; floor?: QuoteFloor;
};

const changed = "The comparison changed. Review both quotes again.";

type Reply = { pays: string; crosses: number; proofSteps: number | null };

/** The wallet computes the full fill from the opened slots. The node can
 * refuse it for lack of room, but cannot supply the signed payout. */
export async function sharedQuote(core: Core, node: Node, before: NodeState, m: Markets, review: Review,
  address: string, sell: boolean, give: bigint, bound: bigint | undefined, pays: bigint, error = "The book quote changed. Review the order again.") {
  if (review.sell !== sell || review.give !== give || review.asset !== m.asset || bound === undefined)
    throw new Error(error);
  const book = await verifySharedBook(core, review.anchor, node, before, m, address);
  const q = quoteOrderbookLocal({ slots: book.slots, feePartsBps: BigInt(m.feeParts),
    sellTokens: sell, giveAtoms: give, limitPriceLamports: bound });
  const p = book.reserves!;
  const incoming = sell ? BigInt(p.tokens) + BigInt(p.withheld) : BigInt(p.lamports) + BigInt(p.fees);
  if (incoming + give >= 1n << 62n || q.crosses > 3 || q.paysAtoms <= 0n || q.paysAtoms !== pays ||
      (sell ? pays + q.feeAtoms > BigInt(p.lamports) : pays > BigInt(p.tokens))) throw new Error(error);
  const reply = await node.marketQuote<Reply>({ venue: "book", address, sell, amount: String(give) });
  if (reply.pays !== String(pays) || reply.crosses !== q.crosses || reply.proofSteps !== q.crosses)
    throw new Error(error);
  return q.paysAtoms;
}

/** Reprice both full orders on the wallet's own fresh snapshot. No second
 *  signature or reservation. The ledger enforces the resulting numeric least
 *  on a successful fill, not the availability of the unused route. */
export async function compareOrders(core: Core, node: Node, before: NodeState, m: Markets, review: Review, floor: QuoteFloor,
  sell: boolean, give: bigint, least: bigint, limit: bigint | undefined, fee: bigint) {
  if (floor.sell !== sell || floor.give !== give || floor.slot !== before.slot || floor.asset !== m.asset ||
      floor.fee !== fee || floor.address === review.address || floor.pays <= 0n || least < floor.pays ||
      (before.of && before.of.asset !== m.asset)) throw new Error(changed);
  const rows = publicQuotes(m, { sell, give, asset: m.asset, slot: before.slot, limit: floor.limit, tolerance: floor.tolerance },
    (kind, v) => actionReadiness("proof", kind, v.address, v, before, m) === "available");
  const selected = rows.find(r => r.address === review.address), alternative = rows.find(r => r.address === floor.address);
  if (!selected?.fill || !alternative?.fill || selected.kind !== review.kind || alternative.kind !== floor.kind ||
      selected.fill.pays !== review.pays || selected.fill.bound !== limit || alternative.fill.pays !== floor.pays ||
      least !== (selected.fill.least > floor.pays ? selected.fill.least : floor.pays) || least > selected.fill.pays)
    throw new Error(changed);
  async function confirm(r: PublicQuote) {
    if (r.kind === "shared" && r.fill) {
      await sharedQuote(core, node, before, m, review, r.address, sell, give, r.fill.bound, r.fill.pays, changed);
      return;
    }
    const venue = r.venue === "clmm" ? { venue: "clmm" } : { venue: "book", address: r.address };
    const reply = await node.marketQuote<Reply>(
      { ...venue, sell, amount: String(give) });
    if (!r.fill || reply.pays !== String(r.fill.pays) || reply.crosses !== r.fill.crosses ||
        (reply.proofSteps !== null && reply.proofSteps !== r.fill.steps)) throw new Error(changed);
  }
  await Promise.all([confirm(selected), confirm(alternative)]);
  const end = await node.state();
  if (end.slot !== before.slot || end.commitment !== before.commitment) throw new Error(changed);
  const units = sell ? "lamports" : "units of asset " + m.asset;
  const reference = alternative.name + " " + base58(floor.address) + " quoted " + floor.pays + " " + units + " at slot " + floor.slot + ".";
  return { minimum: " Minimum on a fill was " + least + " " + units + ". " + reference,
    gain: selected.fill.pays === floor.pays ? " Matched that quote." : " Received " + (selected.fill.pays - floor.pays) + " " + units + " more than that quote." };
}
