// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import test from "node:test";
import { collection, offerReturns, requireCollection } from "../wallet-ext/src/book-receipt.ts";
import { bookTransfer, checkBook, checkClosingBalances, checkJourney } from "./shared-book-check.mjs";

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

test("maker receives both unspent reserves and what was sold, with the exact reviewed terms", () => {
  const slot = { maker: 2, orderId: "3", ask: false, qty: "12499999", price: "5000000", owed: "12500001", seq: "2" };
  assert.deepEqual(offerReturns(slot), { cash: 62_499_995n, tokens: 12_500_001n });
  assert.deepEqual(offerReturns({ ...slot, ask: true }), { cash: 12_500_001n, tokens: 12_499_999n });
  assert.deepEqual(offerReturns({ ...slot, qty: "3", price: "1000001", owed: "0" }), { cash: 4n, tokens: 0n });
  const seen = collection(slot, owner, asset, 5000n);
  requireCollection(slot, owner, asset, 5000n, seen);
  for (const change of [{ qty: "12499998" }, { owed: "12500002" }, { price: "5000001" },
    { ask: true }, { asset: "98" }, { owner: other }, { fee: 0n }])
    assert.throws(() => requireCollection(slot, owner, asset, 5000n, { ...seen, ...change }), /offer changed/);
  assert.throws(() => requireCollection(slot, owner, asset, 5000n), /offer changed/);
});

test("three grants, deposits, the inventory trade and all exits belong to the same participants", () => {
  const users = [owner, other, "56".repeat(32)].map((account, i) => ({
    owner: account, to: String(71 + i).repeat(32), grant: 20_000_000n,
    deposit: i < 2 ? 300_000_000n : 500_000_000n, amount: [100_000_000n, 62_499_995n, 337_162_504n][i],
  }));
  const clmm = "ab".repeat(32), bought = 89_904_319n;
  const deposit = users.flatMap(u => [u.grant, u.deposit].map(lamports => ({ items: [{ is: "deposit", to: u.owner, lamports }] })));
  const inventory = { digest: "aa".repeat(32), salt: "00".repeat(8) + Buffer.from("ssq-prov").toString("hex"), items: [
    { is: "leg", account: users[2].owner, signed: false, asset, amount: bought, lamports: -400_005_000n },
    { is: "leg", account: clmm, signed: false, asset, amount: -bought, lamports: 400_000_000n }, fee,
  ] };
  const exits = users.map(u => ({ digest: u.to, items: [
    { is: "leg", account: u.owner, signed: true, lamports: -u.amount - 5000n, amount: 0n },
    { is: "exit", to: u.to, lamports: u.amount }, fee,
  ] }));
  const all = [...deposit, inventory, tx, ...exits];
  const read = tape => checkJourney(tape, { users, clmm, asset, bought, transfers: [digest] });
  read(all);
  for (const change of [
    a => { a[2].items[0].to = owner; },
    a => { a[5].items[0].lamports++; },
    a => { a[6].items[0].amount++; },
    a => { a[6].items[1].account = owner; },
    a => { a[7].digest = "78".repeat(32); },
    a => { a[8].items[0].account = other; },
    a => { a[8].items[0].signed = false; },
    a => { a[9].items[1].to = users[0].to; },
    a => { a[9].items[1].lamports--; },
    a => { a[10].items[2] = { is: "fee", lamports: 0n }; },
    a => { a.push(a[10]); },
    a => { a.pop(); },
  ]) {
    const tape = structuredClone(all);
    change(tape);
    assert.throws(() => read(tape), assert.AssertionError);
  }
});

test("a settled balance needs the closing header, its asset, and every last atom", () => {
  const users = [
    { deposit: 300_000_000n, cash: 94_975_000n, tokens: 25_000_000n, amount: 100_000_000n },
    { deposit: 300_000_000n, cash: 44_975_000n, tokens: 37_500_001n, amount: 62_499_995n },
    { deposit: 500_000_000n, cash: 119_985_000n, tokens: 27_404_318n, amount: 337_162_504n },
  ].map(u => ({ ...u, grant: 20_000_000n }));
  const accounts = users.map(u => ({ seq: "22", asset, lamports: String(u.cash), tokens: String(u.tokens) }));
  const reserves = { lamports: "0", tokens: "0", fees: "337501", withheld: "0" };
  const check = (a, r = reserves, u = users) => checkClosingBalances({ seq: "22" }, asset, u, a, r, 89_904_319n);
  check(accounts);
  for (const change of [{ tokens: "25000001" }, { seq: "21" }, { lamports: "94975001" }, { asset: "1" }]) {
    assert.throws(() => check([{ ...accounts[0], ...change }, ...accounts.slice(1)]));
  }
  assert.throws(() => check(accounts, { ...reserves, fees: "337500" }));
  assert.throws(() => check(accounts, reserves, [{ ...users[0], amount: users[0].amount + 1n }, ...users.slice(1)]));
});
