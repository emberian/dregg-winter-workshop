// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import test from "node:test";
import { bookTransfer, checkBook } from "./shared-book-check.mjs";

const book = "fe".repeat(32), owner = "12".repeat(32), other = "34".repeat(32), asset = "97";
const nonce = 34n, digest = "65".repeat(32), position = 6n;
const action = { book: Array(4).fill(0xfefefefefefefefen), fee: 5000n, once: nonce, until: 299n };
const signed = { owner, nonce, action };
const expected = { book, asset, position, cash: 62_499_995n, tokens: 12_500_001n };
const venue = { is: "leg", account: book, nonce: position, signed: false, asset, amount: -12_500_001n, lamports: -62_499_995n };
const wallet = { is: "leg", account: owner, nonce, signed: true, until: 299n, asset, amount: 12_500_001n, lamports: 62_494_995n };
const fee = { is: "fee", lamports: 5000n };
const tx = { digest, items: [venue, wallet, fee] };

test("bind an exact two-asset collection to a signed nonce and one step of this book", () => {
  const read = (...items) => bookTransfer([{ digest, items }], signed, expected);
  assert.equal(read(venue, wallet, fee), digest);
  assert.throws(() => read(wallet, venue, fee));
  assert.throws(() => read(venue, wallet, wallet, fee));
  assert.throws(() => read(venue, wallet, { ...fee, lamports: 0n }));
  for (const delta of [{ asset: "0" }, { signed: true }, { nonce: position + 1n }, { account: other }, { lamports: -62_499_994n }, { amount: 0n }])
    assert.throws(() => read({ ...venue, ...delta }, wallet, fee));
  for (const delta of [{ asset: "0" }, { until: 298n }, { signed: false }, { nonce: nonce + 1n }, { account: other }, { lamports: 62_499_995n }, { amount: 12_500_000n }])
    assert.throws(() => read(venue, { ...wallet, ...delta }, fee));
  for (const delta of [{ book: [0n, ...action.book.slice(1)] }, { once: nonce + 1n }, { fee: 0n }])
    assert.throws(() => bookTransfer([tx], { ...signed, action: { ...action, ...delta } }, expected));
  assert.throws(() => bookTransfer([tx, tx], signed, expected));
  assert.throws(() => bookTransfer([{ ...tx, digest: null }], signed, expected));
  assert.throws(() => bookTransfer([{ digest, items: [venue] }, { digest, items: [wallet, fee] }], signed, expected));
});

test("a sweep pays the older tied maker first, then preserves every outstanding claim", () => {
  const slots = [[1, 4, 25_000_000], [1, 5, 0], [2, 5, 12_499_999], [2, 6, 0]].map(([maker, price, qty], i) => ({
    maker, ask: false, price: String(price * 1e6), qty: String(qty), owed: String(25e6 - qty), seq: String(i), orderId: String(i + 1),
  }));
  const b = { address: book, shared: true, proofMode: "l1_proof", l1Proved: true, batchStepLimit: 3, nextOrderId: "5", makers: [owner, other], slots };
  const read = (v, gone) => checkBook({ books: [v] }, book, [owner, other], 4, true, gone);
  assert.equal(read(b), b);
  assert.throws(() => read({ ...b, makers: [other, owner] }));
  const three = { ...b, slots: slots.filter(s => s.orderId !== "3") };
  assert.throws(() => read(three));
  assert.equal(read(three, [3]), three);
  assert.throws(() => read(three, [2]));
  const reverse = slots.map((s, i) => ({ ...s, ...([1, 2].includes(i) ? { qty: slots[3 - i].qty, owed: slots[3 - i].owed } : {}) }));
  assert.throws(() => read({ ...b, slots: reverse }));
});
