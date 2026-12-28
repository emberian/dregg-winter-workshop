// SPDX-License-Identifier: AGPL-3.0-or-later
// Rust fission_lob::shared::Book with next=258, default minima, and
// either no receipts or receipt #3 belonging to 33…33. The ledger tests
// play the WASM responses. The wallet runs the real snapshot reader.
const address = "1414fff35dfce4cd88c00e39560f45b21eff3437d1207b77b7c1cfe8a3ddccaf";
const under = "a178d3e38cf5ee05d997ae2acc1dfe9b52250767175d7043af5a383b13377f94";
const asset = "9007199254740993", feeParts = "10";
const sharedMinimum = { quote: "100000000", base: "100000" };
const mode = "l1_proof";
const rust = {
  unused: ["0e9b0d7d9395e82945ebbcb3eb0a6f3dfacd14196e086024f8821cdf0374a12b",
    "9e7852d7ca273eede0e3221fdabc77dd26ef5e3b70a7ee3aab1b37ee66b1d1dc",
    "6c0a891886526b17b0f1fabe4aa18e5137487f7b0a420888ff8652faf7a902c0"],
  partial: ["8f4c23218f080d3b3a6a4fbbb5a4f6ded2e4ef5db42e6df76067bd425b828e8a",
    "105d18b9fede9d009aff92c4579b86a6fc3ef17a74c1d46533e5d01cafffd611",
    "71449dbdf1a9234706399f547c93542e4f9dccce2ac56c449be73704d11b2985"],
  purchase: ["06288e18b15fd81b37aa91e3e22765e0f168c0adaa625b4bad4cc3c5faae5c0e",
    "105d18b9fede9d009aff92c4579b86a6fc3ef17a74c1d46533e5d01cafffd611",
    "973ce9e9ff405aa1c40fb32b2b32c3a3bbb081d9ebd85ecd33bd7ad7d13ce983"],
};

export function journalBook(kind = "unused") {
  const [ordersRoot, fillsRoot, commitment] = rust[kind];
  const slots = Array.from({ length: 256 }, () =>
    ({ maker: 0, orderId: "0", ask: false, price: "0", qty: "0", owed: "0", seq: "0" }));
  const makers = [];
  if (kind !== "unused") {
    makers.push("33".repeat(32));
    Object.assign(slots[0], { maker: 1, orderId: "3", seq: "2", ask: kind === "purchase",
      price: "5000000", qty: "12499999", owed: "12500001", postingNonce: "8" });
  }
  const [lamports, tokens] = { unused: ["0", "0"], partial: ["62499995", "12500001"], purchase: ["12500001", "12499999"] }[kind];
  const row = { address, house: false, shared: true, proofMode: mode, l1Proved: true, takersOnly: false,
    batchStepLimit: 3, capacity: 256, minQuote: sharedMinimum.quote, minBase: sharedMinimum.base, nextOrderId: "259",
    ordersRoot, fillsRoot, makers, slots, reserves: { lamports, tokens, fees: "0", withheld: "0" } };
  const shown = { under, commitment: commitment + "00".repeat(18), lamports, tokens, asset, nonce: "271" };
  return {
    address, row, shown, terms: { asset, feeParts, sharedMinimum },
    review: (anchor, slot = "9", opening = false) => ({ opening, anchor, slot, address, asset, feeParts, commitment: "s" }),
    account(slot = "9") {
      const bytes = Buffer.alloc(89);
      bytes.writeBigUInt64LE(BigInt(slot), 81);
      return { package_hex: "99", owner_hex: null, escape: { self: bytes.toString("hex") } };
    },
  };
}
