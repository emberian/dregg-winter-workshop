// SPDX-License-Identifier: AGPL-3.0-or-later
import test from "node:test";
import assert from "node:assert/strict";
import { base58, hex } from "../wallet-ext/src/wire.ts";
import { stepWord } from "../wallet-ext/src/polytope.ts";
import { checkPublicTrade, listingId, rpcMessage } from "./public-trade-receipt.mjs";

const words = i => [BigInt(i), 0n, 0n, 0n];
const key = i => hex(stepWord(...words(i)));
const maker = key(1), taker = key(2), pool = key(3), book = key(4), asset = "7777";
const price = 4488887n, bought = 890198n, owed = 3996000n, grant = 20000000n;
const tip = { seq: "16", digest: key(20) };
const charge = (lamports = 5000n) => ({ is: "fee", lamports });
const account = (lamports, tokens) => ({ seq: tip.seq, asset, lamports, tokens });
const deposit = (to, lamports) => [{ items: [{ is: "deposit", to, lamports }] }];
const leg = (account, nonce, signed, lamports, amount, until = 42n) => ({ is: "leg", account, nonce, signed, asset, lamports, amount, until });
const send = (to, lamports, fee, nonce = 0n) => [{ items: [{ ...leg(maker, nonce, true, -lamports - fee, 0n), asset: "0" }, { is: "exit", to, lamports }, charge(fee)] }];
const offer = (nonce, qty) => ({ owner: maker, nonce, action: {
  act: "quote", ask: true, book: words(4), slot: 0n, price: qty ? price : 0n, qty, once: nonce, until: 42n, fee: 5000n,
} });
const post = offer(2n, 2000000n), collect = offer(3n, 0n);
const fill = { owner: taker, nonce: 0n, action: {
  act: "order", venue: words(4), sell: false, amount: 4000000n, least: 885747n, limit: "4488887", once: 0n, until: 42n, fee: 5000n,
} };
const poolOrder = { owner: maker, nonce: 1n, action: {
  act: "order", sell: false, venue: words(3), amount: 50000000n, least: 11000000n, fee: 5000n, until: 29n, limit: null,
} };
const action = (signed, position, cash, tokens) => [{ digest: listingId(signed, cash, tokens), items: [
  leg(book, position, false, -cash, -tokens), leg(signed.owner, signed.nonce, true, cash - 5000n, tokens), charge(),
] }];
const history = [
  [], [], [], [], deposit(maker, grant), deposit(maker, 300000000n), [], send(key(10), 1000000n, 0n),
  [{ digest: key(30), items: [leg(maker, 1n, false, -50005000n, 11238661n), leg(pool, 0n, false, 50000000n, -11238661n), charge()] }],
  action(post, 0n, 0n, -2000000n), [], deposit(taker, grant), action(fill, 1n, -4000000n, bought),
  action(collect, 2n, owed, 2000000n - bought),
  send(key(11), 100000000n, 5000n, 4n), send(key(12), 10000000n, 5000n, 5n), send(key(13), 20000000n, 5000n, 6n),
];
const params = {
  tip, pool, poolOrder, maker, taker, book, asset, grant, feeParts: "10", price, bought, owed, post, fill, collect, treasury: base58(key(10)),
  makerAccount: account("142966000", "10348463"), takerAccount: account("15995000", "890198"),
  stages: [
    { name: "name", lease: "1000000" }, { name: "swap", paid: "11238661" }, { name: "collect", lamports: "3991000" },
    { name: "withdraw", to: base58(key(11)), lamports: "100000000" },
    { name: "no proof, no payment", previous: 14, certified: 15, l1Seq: 15 },
    { name: "then a good proof pays", to: base58(key(12)), lamports: "10000000" },
    { name: "damaged proof refused", previous: 15, certified: 16, l1Seq: 16 },
    { name: "then a good proof pays", to: base58(key(13)), lamports: "20000000" },
  ],
};

test("the two parties recover the partial fill and three exact payouts at one final header", () => {
  const result = checkPublicTrade(history, params);
  assert.deepEqual(result.bookTransactions, [9, 12, 13].map(i => history[i][0].digest));
  assert.equal(result.poolEffect, key(30));
});

test("no substitution of matching amounts, signing terms, recipients, fees, or an earlier certificate", () => {
  for (const change of [
    (h, p) => { p.fill.action.least++; }, (h, p) => { p.fill.action.limit = "4488886"; },
    (h, p) => { p.collect.action.slot++; }, (h, p) => { p.post.action.price++; p.price++; },
    (h, p) => { p.poolOrder.nonce++; }, (h, p) => { p.takerAccount.seq = "15"; },
    (h, p) => { p.makerAccount.tokens = "10348464"; }, (h, p) => { p.stages[4].previous = 15; },
    (h, p) => { p.stages[6].certified = 15; }, (h, p) => { p.treasury = base58(key(15)); },
    h => { h[5][0].items[0].to = taker; }, h => { h[8][0].items[1].amount--; },
    h => { h[12][0].items[1].signed = false; }, h => { h[13][0].items[2].lamports = 0n; },
    h => { h[14][0].items[1].to = key(13); }, h => { h[16][0].items[0].account = taker; },
    (h, p) => { p.poolOrder.action.once = 999n; }, (h, p) => { p.poolOrder.action.limit = "42"; },
    h => { delete h[8][0].digest; }, h => { h[8][0].digest = h[9][0].digest; },
    h => { h[14][0].items[0].nonce = 999n; }, h => { h[15][0].items[0].asset = asset; },
    h => { h[9].push(h[9][0]); }, h => { h.pop(); },
  ]) {
    const h = structuredClone(history), p = structuredClone(params);
    change(h, p);
    assert.throws(() => checkPublicTrade(h, p), assert.AssertionError);
  }
});

test("a transaction has to belong to this RPC row without dynamically loaded keys", () => {
  const row = { signature: "example", slot: 77, err: null };
  const message = { accountKeys: [] };
  const result = { transaction: { signatures: [row.signature], message }, meta: { err: null }, slot: row.slot };
  assert.equal(rpcMessage(row, result), message);
  result.meta.loadedAddresses = { readonly: [], writable: [] };
  assert.equal(rpcMessage(row, result), message);
  for (const change of [
    r => { r.transaction.signatures.unshift("different"); }, r => { r.slot++; },
    r => { r.meta.err = "failed"; }, r => { delete r.meta.err; },
    r => { r.meta.loadedAddresses.writable.push("extra"); },
  ]) {
    const copy = structuredClone(result);
    change(copy);
    assert.throws(() => rpcMessage(row, copy));
  }
});

test("self-consistent balances cannot hide a short payment to the maker", () => {
  const h = structuredClone(history), p = structuredClone(params);
  p.owed = 100_000n;
  p.stages.find(s => s.name === "collect").lamports = "95000";
  h[13] = action(p.collect, 2n, p.owed, 2_000_000n - p.bought);
  p.makerAccount.lamports = String(BigInt(p.makerAccount.lamports) + p.owed - owed);
  assert.throws(() => checkPublicTrade(h, p), /personal fill differs from the quoted price or toll/);
});
