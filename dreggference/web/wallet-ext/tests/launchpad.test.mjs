// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { test } from "node:test";
import { affordable, launches, price, slack } from "../src/launchpad.ts";

const h = "ff".repeat(32), k = "10".repeat(32);
// As the ledger's test has it: 334 lamports against 67 + 900 tokens (`launchpad_funded.rs`).
const v = { symbol: "SKY", number: 0, home: k, nonce: "1", commitment: h, asset: String(1n << 63n), creator: h, virtualSol: "334", virtualTokens: "67", supply: "1000", goal: "1000", least: "8",
  sol: "0", tokens: "900", grant: "100", trades: "0", cliffSlot: "300", pool: null, pockets: [], nextIndex: 0 };
const p = { index: 3, signer: k, cash: "530", tokens: "0", opened: "1", turns: "0", session: h, exitKey: k, parked: false };

test("a price is the ledger's, both ways, and nobody buys the last token", () => {
  assert.equal(price(v, 300n), 151n);
  const after = { ...v, sol: "151", tokens: "600" };
  assert.ok(price(after, -300n) <= 151n && price(after, -300n) >= 150n);
  assert.equal(price(v, 900n), undefined);
  assert.equal(price(v, 0n), undefined);
  // It bought 100 tokens more than it sold SOL for: the creator's.
  assert.equal(price({ ...after, sol: "10" }, -300n), undefined);
  const n = affordable(v, 151n);
  assert.ok(price(v, n) <= 151n && price(v, n + 1n) > 151n);
  const pool = { ...v, pool: { bid: "5", ask: "6", buys: "10" } };
  assert.deepEqual([price(pool, 2n), price(pool, -2n), price(pool, -11n)], [13n, 9n, undefined]);
  assert.deepEqual([slack(5n, 100n), slack(-5n, 100n)], [103n, 98n]);
});

test("a list that a page could not show rightly is refused", () => {
  const list = change => launches({ next: { number: 1, home: h }, epochSlots: "1024", fee: "1000000", venues: [{ ...v, ...change }] });
  assert.equal(list({ pockets: [p] }).venues[0].pockets[0].cash, "530");
  for (const change of [{ symbol: "<b>" }, { sol: "-1" }, { home: "x" }, { pool: { bid: "1" } }, { pockets: [{ ...p, index: 128 }] }, { pockets: [{ ...p, session: "" }] }, { nextIndex: -1 }])
    assert.throws(() => list(change));
  assert.throws(() => launches({ next: null, epochSlots: "1", fee: "0", venues: [v, v] }));
});
