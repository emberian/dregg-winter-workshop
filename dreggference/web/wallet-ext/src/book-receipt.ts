// SPDX-License-Identifier: AGPL-3.0-or-later
import type { Step } from "./tape.ts";

// The existing Activity record contains no signature or action to resubmit.
// Cost and amount are signed changes to the venue, excluding the network fee.
// Hall and dealer records (including older wallets') have no token movement.
export type BookSlip = [bigint, bigint, bigint, bigint, bigint, bigint, bigint, bigint];
export type BookMovement = { asset: string; amount: string };
export type VenuePayment = {
  vault: string; chain: string; anchor: string; bridge: string; instance?: string; account: string; venue: string;
  tx: string; nonce: string; until: string; from: string; cost: string; fee: string; detail: string;
  header?: string; settled?: boolean;
} & ((BookMovement & { key: string }) | {
  asset?: never; amount?: never; key?: never;
  // Older cash receipts predate the stored signing key and order kind.
  cash?: { kind: "hall" | "dealer"; key: string };
});

/** Read the exact slip handed to wallet-wasm's listing(). Maker returns are
 *  signed words, and a partial fill can return both cash and tokens. */
export function bookOrder(kind: "shared" | "personal", market: string, asset: string, slip: BookSlip, fee: bigint) {
  if (!/^[1-9][0-9]{0,19}$/.test(asset) || BigInt(asset) >= 1n << 64n)
    throw new Error("The order book needs a non-native asset.");
  const [tag, amount, qty, paid, id, x, y] = slip;
  const maker = tag === 6n || tag === 7n;
  if (!maker && tag !== 2n && tag !== 3n) throw new Error("Unknown book order.");
  if (!maker && (paid <= 0n || paid < qty)) throw new Error("The book does not pay the signed minimum.");
  const cash = maker ? BigInt.asIntN(64, x) : tag === 3n ? paid : -amount;
  const tokens = maker ? BigInt.asIntN(64, y) : tag === 3n ? -amount : paid;
  // A personal quote signs the slot and maker 1. Only shared quotes have a stable order ID.
  const shared = kind === "shared";
  const action = maker ? (qty ? "Offer posted" : "Offer cancelled and collected") + (shared ? " #" + id : "") : "Filled";
  const listing = { market, asset, slip };
  return {
    what: shared && maker ? { sharedListing: listing } : { listing },
    cost: -cash, movement: { asset, amount: String(-tokens) },
    // Keep the last personal order's exact payout text across reloads.
    detail: !shared && !maker ? `Filled: ${paid} ${tag === 3n ? "lamports" : "units of asset " + asset}.`
      : `${action}. Account change before fees is ${cash} lamports and ${tokens} units of asset ${asset}. Fee of ${fee} lamports.`,
  };
}

/** Only called on the tape authenticated by verifyBatch. Both books use
 *  a claimed venue leg followed by the owner's signed leg, even at creation.
 *  Dealer rights can have additional legs and prove the signature separately. */
export function paymentDelta(batch: Step[], p: VenuePayment, fee: bigint): bigint {
  const matches = batch.filter(t => t.digest === p.tx);
  const items = matches[0]?.items ?? [];
  const [book, mine] = items;
  const cost = BigInt(p.cost), paid = -cost - fee;
  const asset = p.asset ?? "0", amount = p.asset === undefined ? 0n : BigInt(p.amount);
  if (matches.length !== 1 || p.account === p.venue || p.fee !== String(fee) ||
      book?.is !== "leg" || book.account !== p.venue || book.lamports !== cost || book.asset !== asset || book.amount !== amount ||
      mine?.is !== "leg" || mine.account !== p.account || mine.nonce !== BigInt(p.nonce) ||
      mine.lamports !== paid || mine.asset !== asset || mine.amount !== -amount ||
      items.find(x => x.is === "fee")?.lamports !== fee)
    throw new Error("The batch does not show the signed venue payment.");
  if (p.asset !== undefined && (asset === "0" || items.length !== 3 || book.signed ||
      !mine.signed || mine.key !== p.key || mine.until !== BigInt(p.until)))
    throw new Error("The batch does not show the signed book order.");
  if (p.asset === undefined) {
    // An ordinary bid carries a signature and its absolute expiry on the holder leg.
    // SignedRights checks the dealer signature outside the tape. The claimed holder
    // leg gives the execution slot, followed by the two cells and the rights account.
    const hall = p.cash ? p.cash.kind === "hall" : mine.signed;
    const last = items.at(-1);
    if (book.signed || (p.cash && mine.key !== p.cash.key) || last?.is !== "fee" || last.lamports !== fee ||
        (hall ? items.length !== 3 || !mine.signed || mine.until !== BigInt(p.until)
          : items.length !== 6 || mine.signed || mine.until > BigInt(p.until) ||
            items.slice(2, -1).some(x => x.is !== "leg" || x.signed || x.lamports !== 0n || x.asset !== "0" || x.amount !== 0n)))
      throw new Error("The batch does not show the approved hall or dealer payment.");
  }
  return paid;
}

/** A collection spends one outstanding offer. A partly filled bid pays
 *  both the unspent SOL (rounded up) and the tokens bought so far. */
type Offer = import("./node.ts").Markets["books"][number]["slots"][number];
export function offerReturns(s: Pick<Offer, "qty" | "owed" | "price" | "ask">) {
  const qty = BigInt(s.qty), owed = BigInt(s.owed);
  return s.ask ? { cash: owed, tokens: qty }
    : { cash: (BigInt(s.price) * qty + 999_999n) / 1_000_000n, tokens: owed };
}

export type Collection = {
  owner: string; asset: string; fee: bigint; ask: boolean; price: string; qty: string; owed: string;
};

export function collection(s: Offer, owner: string, asset: string, fee: bigint): Collection {
  const { ask, price, qty, owed } = s;
  return { owner, asset, fee, ask, price, qty, owed };
}

export function requireCollection(s: Offer, owner: string, asset: string, fee: bigint, seen?: Collection) {
  if (!seen || owner !== seen.owner || asset !== seen.asset || fee !== seen.fee ||
      s.ask !== seen.ask || s.price !== seen.price || s.qty !== seen.qty || s.owed !== seen.owed)
    throw new Error("The offer changed. Review what you will collect before signing.");
}
