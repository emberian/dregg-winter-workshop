// SPDX-License-Identifier: AGPL-3.0-or-later
// Node markets.rs and claims.rs. Only the ladder, dealer and escrow are accounts.
// BlindCombinatorial is the implementation of the indicative RootBook.
import { hex } from "../../wallet-ext/src/wire";
import { amount, bytes, positive, vector } from "./kernel_evm";

export type RootBook = {
  indicative: true; venue: string; cash: string; assets: string[]; channels: number; tiers: number; queuedOrders: number;
  lastClear: { seq: string; orders: number; pricesNum: string[]; pricesDenom: string; fills: string[] } | null;
};

export type EscrowQuote = { venue: string; indicative: boolean; requiredCash: string; requiredGoods: string[] };
export function rootLots(book: RootBook, f: FormData) {
  const lots = vector(f, "lots", book.channels * book.tiers);
  if (!lots.some(x => x.n)) throw new Error("Enter at least one lot.");
  return lots;
}
export function rootOrder(book: RootBook, f: FormData, lots: ReturnType<typeof rootLots>, quote: EscrowQuote) {
  if (quote.venue !== book.venue || !quote.indicative || quote.requiredGoods.length !== book.assets.length)
    throw new Error("The quote does not match this indicative book.");
  const salt = () => hex(crypto.getRandomValues(new Uint8Array(24)));
  return { act: "root_book_order", lots, owner_hex: bytes(f, "owner_hex", 32),
    cash_amount: amount(quote.requiredCash, "required cash"), cash_salt_hex: salt(),
    good_amounts: quote.requiredGoods.map(x => amount(x, "required goods")), good_salts_hex: book.assets.map(salt) };
}
export function rootClear(f: FormData) {
  const search_budget = positive(f, "search_budget");
  if (search_budget.n > 4096n) throw new Error("Search budget cannot exceed 4,096.");
  return { act: "root_book_clear", scale: positive(f, "scale"), search_budget };
}
