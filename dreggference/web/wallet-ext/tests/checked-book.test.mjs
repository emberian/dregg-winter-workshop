// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { test } from "node:test";
import { readSharedBook, sharedTerms, verifySharedBook } from "../src/checked-book.ts";

// Rust Book::root(), Book::commitment(), key_of().bound_vk() and home_of().
// "snapshot" is markets::shared::public_snapshot_opens_without_maker_history,
// with the real descriptor and the home for fee 10, asset 9 and minima 100/25.
const address = "1cb27ebb6bde414411eb5ef19ff614f8215f1633cc38238e00aeebc8f3de80b6";
const under = "0b18df5a33b4ecf81c773c002e5bba93bf773972b38366311a7cb3b8a0cf832c";
const rust = {
  empty: ["0e9b0d7d9395e82945ebbcb3eb0a6f3dfacd14196e086024f8821cdf0374a12b",
    "9e7852d7ca273eede0e3221fdabc77dd26ef5e3b70a7ee3aab1b37ee66b1d1dc",
    "5f94d6513b20601bc5a20b5c93f658ae4317508d5119ce3b991fbc3cf8089188"],
  snapshot: ["182989b9db6ce843125e5fbc649bd3c038b0667365ec359e91824486431af72e",
    "5e494369d5eb0562e600a8c11cc697583dc62c28920e982094384ea5329faf65",
    "f1fcffad28f1958eca0c50ee845d24b69c21cb0a07d57d6ac161b18b85ff99bb"],
  mixed: ["1845097b97fc2305cc16fb74aa069f5f657deb942c109af3e259d4f0d87ba67c",
    "d4f28a1ec37de7167a736ce7f28b6e6584eb40387fb35845b34e2dc3b6c8aa44",
    "66d6382c213c29c8f429edf4cb5878ebf11c151e42df97c1afb6e3fa44fbe513"],
  bids: ["3ab7634378b390ea71cb6ab2e600598a0161f8b4ac3ae52dcf4d3ce52a9496a8",
    "7b6cd05bed223a2f9b1551a86cea1b524b6d0097e635523e34c099adca311ba6",
    "056d8dad0fc2e1d6f85eb63c79910ae8e9be358319bb54bde13ef60b57aa8279"],
};
const owner = n => (n + "00000000000000").repeat(4);
function sample(kind = "snapshot") {
  const [ordersRoot, fillsRoot, digest] = rust[kind];
  const slots = Array.from({ length: 256 }, () =>
    ({ maker: 0, orderId: "0", ask: false, price: "0", qty: "0", owed: "0", seq: "0" }));
  const makers = [], reserves = { lamports: "0", tokens: "0", fees: "0", withheld: "0" };
  if (kind !== "empty") {
    makers.push(owner("2c"));
    Object.assign(slots[7], { maker: 1, orderId: "170", ask: true, price: "4000000", qty: "37",
      owed: "43", seq: "169", postingNonce: "18014398509481989" });
    Object.assign(reserves, { lamports: "43", tokens: "37", fees: "17", withheld: "3" });
  }
  if (kind === "mixed" || kind === "bids") {
    makers.push(owner("37"));
    Object.assign(slots[0], { maker: 1, orderId: "201", ask: true, price: "1", owed: "8", seq: "200", postingNonce: "18" });
    Object.assign(slots[1], { maker: 2, orderId: "198", price: "3100001", qty: "51", owed: "3", seq: "197", postingNonce: "0" });
    Object.assign(slots[255], { maker: 1, orderId: "202", price: "3100001", qty: "49", seq: "201", postingNonce: "18446744073709551615" });
    Object.assign(reserves, { lamports: "362", tokens: "40" });
  }
  if (kind === "bids") {
    slots[0] = slots[7] = slots[2];
    makers.reverse();
    Object.assign(slots[1], { maker: 1, owed: "0" });
    slots[255].maker = 2;
    Object.assign(reserves, { lamports: "311", tokens: "0", fees: "9", withheld: "0" });
  }
  const book = { address, shared: true, proofMode: "l1_proof", l1Proved: true, takersOnly: false, house: false, batchStepLimit: 3,
    capacity: 256, nextOrderId: kind === "empty" ? "1" : "203", minQuote: "100", minBase: "25", makers, slots, ordersRoot, fillsRoot, reserves };
  const m = { books: [book], slot: "9", sharedMinimum: { quote: "100", base: "25" }, asset: "9", feeParts: "10" };
  const [lamports, tokens] = { empty: ["0","0"], snapshot: ["60","40"], mixed: ["379","43"], bids: ["320","0"] }[kind];
  return { book, m, a: { under, seq: "7", commitment: digest + "00".repeat(18), lamports, asset: tokens === "0" ? "0" : "9", tokens } };
}

test("Rust book roots, commitments, key and home agree for empty, partly filled, tied, exhausted and cash-only offers", () => {
  for (const kind of Object.keys(rust)) {
    const { m, book, a } = sample(kind);
    assert.equal(sharedTerms(m, address).under, under);
    assert.equal(readSharedBook(m, address, a), book);
    if (a.tokens === "0") {
      readSharedBook(m, address, { ...a, asset: "9" });
      assert.throws(() => readSharedBook(m, address, { ...a, asset: "8" }));
      assert.throws(() => readSharedBook({ ...m, asset: "8" }, address, a));
    }
  }
});

test("refuse malformed or substituted openings, including a remapped owner with identical roots", () => {
  for (const change of [
    b => b.capacity--, b => b.slots.pop(), b => b.makers.push(owner("11")), b => b.makers[0] = owner("12"),
    b => { b.makers.reverse(); for (const s of b.slots) if (s.maker) s.maker = 3 - s.maker; },
    b => b.slots[7].maker = 2, b => b.slots[7].postingNonce = "18014398509481988", b => delete b.slots[1].postingNonce,
    b => b.slots[2].orderId = "1", b => b.slots[2].postingNonce = "0", b => b.slots[0].owed = "0",
    b => b.slots[7].ask = false, b => b.slots[7].price = "3100001", b => b.slots[255].orderId = "198",
    b => b.slots[1].qty = "051", b => b.slots[1].seq = 197, b => b.slots[255].postingNonce = String(1n << 64n),
    b => b.nextOrderId = "0", b => b.nextOrderId = "204", b => b.minBase = "26", b => b.minQuote = "99",
    b => b.proofMode = "unproved", b => b.ordersRoot = b.fillsRoot, b => b.fillsRoot = b.ordersRoot,
    b => delete b.reserves, b => b.reserves.withheld = "0", b => b.reserves.fees = "16",
    b => b.reserves.tokens = String(1n << 62n), b => b.slots[7].extra = true, b => b.extra = true,
  ]) {
    const { book, m, a } = sample("mixed");
    change(book);
    assert.throws(() => readSharedBook(m, address, a), String(change));
  }
  const { m, a } = sample();
  for (const patch of [{ lamports: "59" }, { tokens: "37" }, { under: address }, { asset: "0" },
    { commitment: a.commitment.slice(0, 64) }, { commitment: a.commitment.slice(0, -1) + "1" }])
    assert.throws(() => readSharedBook(m, address, { ...a, ...patch }));
  for (const patch of [{ books: [...m.books, ...m.books] }, { feeParts: "11" }, { asset: "10" },
    { sharedMinimum: { base: "25", quote: "101" } }, { clmm: { address } }])
    assert.throws(() => readSharedBook({ ...m, ...patch }, address, a));
  assert.throws(() => sharedTerms(m, under));
});

test("light and account use the same bytes, pinned anchor, exact post-state and authenticated ledger slot", async () => {
  const { book, m, a } = sample();
  const state = { slot: "9", commitment: "12".repeat(50), batches: "8" };
  const header = { seq: "7", postState: state.commitment };
  const row = { package_hex: "1234", owner_hex: null, escape: { self: "00".repeat(81) + "09" + "00".repeat(7) } };
  let bytes;
  const core = { call(req, blob) {
    if (req.verifyLight) {
      assert.equal(req.verifyLight.anchor, "pin");
      assert.equal(Buffer.from(blob).toString("hex"), row.package_hex);
      bytes = blob;
      return header;
    }
    assert.equal(blob, bytes);
    assert.deepEqual(req.verifyAccount, { anchor: "pin", account: { address, opening: row.escape.self, held: null } });
    return a;
  } };
  const run = patch => verifySharedBook(core, "pin", { account: async k => k === address && row }, { ...state, ...patch }, m, address);
  assert.equal(await run(), book);
  for (const patch of [{ commitment: "13".repeat(50) }, { batches: "9" }, { slot: "10" }, { of: { asset: "8" } }])
    await assert.rejects(run(patch));
  m.slot = "10";
  await assert.rejects(run({ slot: "10" }));
  m.slot = "9";
  a.seq = "8";
  await assert.rejects(run());
});
