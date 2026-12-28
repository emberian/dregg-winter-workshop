// SPDX-License-Identifier: AGPL-3.0-or-later
import type { Markets } from "../../wallet-ext/src/node";
import { quoteClmmSwapLocal, quoteOrderbookLocal, rootOf } from "../quoting.ts";

// Ledger.trade charges this separately, even if a signed order doesn't fill.
export const ORDER_FEE = 5_000n;

type Venue = Markets["clmm"] | Markets["books"][number];
export const quoteKind = (v: Venue) => !("slots" in v) ? "clmm" : v.shared ? "shared" : v.house ? "house" : "personal";
export type QuoteKind = ReturnType<typeof quoteKind>;
type Draft = {
  asset: string;
  slot: string | undefined; // absent while the node or its markets are refreshing
  sell: boolean;
  give: bigint;
  tolerance: bigint; // basis points
  limit: bigint | undefined; // lamports per whole token
};
type Fill = {
  pays: bigint;
  least: bigint;
  fee: bigint;
  bound: bigint | undefined; // venue units for Ledger.trade
  steps: number;
  crosses: number;
  quoteMs: number;
};
export type PublicQuote = {
  address: string;
  venue: "clmm" | "book";
  name: string;
  kind: QuoteKind;
  takersOnly: boolean;
} & ({ fill: Fill; reason?: never } | { reason: string; fill?: never });

// The sell floor rounds up so that converting to Q64.64 cannot weaken it.
function poolLimit(price: bigint, sell: boolean) {
  const root = rootOf(price);
  return sell && root * root * 1_000_000n < (price << 128n) ? root + 1n : root;
}

/** One exact input against one /markets response. Keep snapshot order, even for ties.
 *  Only the node can check accumulated fees and the remaining room in a batch. */
export function publicQuotes(
  m: Markets, draft: Draft, ready: (kind: "clmm" | "orderbook", venue: Venue) => boolean,
): PublicQuote[] {
  const { asset, slot, sell, give, tolerance, limit } = draft;
  const venues = [m.clmm, ...m.books];
  const seen = new Set<string>(), repeated = new Set<string>();
  for (const v of venues) {
    if (seen.has(v.address)) repeated.add(v.address);
    seen.add(v.address);
  }
  return venues.map((v): PublicQuote => {
    const book = "slots" in v;
    const row = {
      address: v.address, kind: quoteKind(v), venue: book ? "book" as const : "clmm" as const, takersOnly: v.takersOnly === true,
      name: !book ? "Concentrated pool" : v.shared ? "Shared book" : v.house ? "House book" : "Maker book",
    };
    const skip = (reason: string) => ({ ...row, reason });
    if (!slot || slot !== m.slot) return skip("Waiting for a current market snapshot.");
    if (!/^[1-9]\d*$/.test(asset) || asset !== m.asset || ("asset" in v && v.asset !== asset)) return skip("Different or unknown asset.");
    if (!/^[0-9a-f]{64}$/.test(v.address) || repeated.has(v.address)) return skip("Missing or ambiguous venue address.");
    if (!ready(book ? "orderbook" : "clmm", v)) return skip("Unavailable on this network.");
    if (book && (typeof v.house !== "boolean" || (v.shared && v.house))) return skip("Unknown book type.");
    if (give <= 0n || give >= 1n << 62n) return skip("Enter a valid amount above zero.");
    if (tolerance < 0n || tolerance >= 10_000n) return skip("Enter a tolerance below 100%.");
    if (limit !== undefined && limit <= 0n) return skip("Enter a valid price limit.");
    if (limit !== undefined && row.takersOnly) return skip("This venue cannot use your price limit.");
    if (!/^\d+$/.test(m.feeParts) || BigInt(m.feeParts) > 10_000n) return skip("Unknown trading fee.");

    // fission_child::{CLMM_STEPS, ORDERBOOK_STEPS} and fission_lob::shared::K.
    // A larger advertised limit cannot enlarge the installed proof.
    const cap = !book ? 8 : v.shared ? 3 : 16;
    const reported = v.batchStepLimit ?? cap;
    if (!Number.isSafeInteger(reported) || reported <= 0) return skip("Unknown proof capacity.");
    const max = Math.min(cap, reported);
    const common = { giveAtoms: give, sellTokens: sell, feePartsBps: BigInt(m.feeParts) };
    try {
      let bound = limit;
      if (!book && limit !== undefined) bound = poolLimit(limit, sell);
      const q = book
        ? quoteOrderbookLocal({ ...common, slots: v.slots, ...(bound !== undefined && { limitPriceLamports: bound }) })
        : quoteClmmSwapLocal({
          ...common, sqrtPriceQ64: BigInt(v.sqrtPrice), activeTick: v.tick, ticks: v.ticks,
          liquidity: BigInt(v.liquidity), reserves: v.reserves, ...(bound !== undefined && { limitSqrtPriceQ64: bound }),
        });
      const { paysAtoms: pays, feeAtoms: fee, crosses, quoteMs } = q;
      if (!pays) return skip(limit === undefined ? "No full fill for this amount." : "No full fill within your limit.");
      const steps = "steps" in q ? q.steps : crosses;
      if (steps > max) return skip(book && v.shared && max === 3
        ? "Needs more than three offers. The shared book takes at most three."
        : `Needs ${steps} proof steps. This venue allows ${max}.`);
      // Personal and shared listings require an explicit signed price.
      if (book && !v.house && bound === undefined && "lastPrice" in q) bound = q.lastPrice;
      if (bound !== undefined && bound >= 1n << (book ? 64n : 128n)) return skip("Price outside the venue’s range.");
      const least = (pays * (10_000n - tolerance) + 9_999n) / 10_000n;
      return { ...row, fill: { pays, least, fee, bound, steps, crosses, quoteMs } };
    } catch {
      return skip("Incomplete market data.");
    }
  });
}

// Both trades spend the same input and the same separate SOL fee. Compare
// post-trading-fee receipts in the output asset, never a SOL/token sum.
export type QuoteFloor = Draft & { slot: string; address: string; kind: QuoteKind; pays: bigint; fee: bigint };

export function captureFloor(row: PublicQuote, draft: Draft): QuoteFloor {
  if (!row.fill || !draft.slot) throw new Error("Select a current quote first.");
  return { ...draft, slot: draft.slot, address: row.address, kind: row.kind, pays: row.fill.pays, fee: ORDER_FEE };
}

export function priceWithFloor(selected: PublicQuote | undefined, reference: QuoteFloor | undefined) {
  const fill = selected?.fill;
  if (!fill) return;
  if (!reference) return { least: fill.least, short: false };
  const least = fill.least > reference.pays ? fill.least : reference.pays;
  return { least, short: fill.pays < least, difference: fill.pays - reference.pays };
}
