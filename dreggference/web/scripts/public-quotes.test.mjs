// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import test from "node:test";
import { ORDER_FEE, captureFloor, priceWithFloor, publicQuotes } from "../src/lib/public_quotes.ts";

const unit = 1n << 64n;
const pool = {
  address: "aa".repeat(32), tick: 1, sqrtPrice: String(5n * unit / 2n), liquidity: "1000",
  reserves: { lamports: "10000", tokens: "10000" }, batchStepLimit: 8,
  ticks: [1n, 2n, 3n, 4n].map((x, i) => ({ sqrtPrice: String(x * unit), net: ["1000", "0", "0", "-1000"][i] })),
};
const ask = { maker: 1, seq: "1", ask: true, price: "7500000", qty: "100", owed: "0" };
const book = { address: "bb".repeat(32), house: true, slots: [ask, { ...ask, seq: "2", ask: false, price: "5000000" }] };
const markets = { slot: "7", asset: "42", feeParts: "1", clmm: pool, books: [book] };
const draft = { slot: "7", asset: "42", sell: false, give: 501n, tolerance: 100n };
const compare = (m, d, open = () => true) => publicQuotes({ ...markets, ...m }, { ...draft, ...d }, open);
const figures = rows => rows.map(({ fill: q }) => [q.pays, q.fee, q.least, q.steps]);

test("same exact SOL input, rounded-up fee before buying, no preference on a tie", () => {
  const rows = compare();
  assert.deepEqual(rows.map(r => r.address), [pool.address, book.address]);
  // 501 less 1 buys 66 atoms on either venue. The separate 5000 lamports never enter that division.
  assert.deepEqual(figures(rows), [[66n, 1n, 66n, 1], [66n, 1n, 66n, 1]]);
  assert.equal(ORDER_FEE, 5000n);
  assert.deepEqual(figures(compare({ feeParts: "0" }, { give: 500n })), [[66n, 0n, 66n, 1], [66n, 0n, 66n, 1]]);
});

test("sell exact tokens, minimum rounds up on the net SOL receipt, even below the separate fee", () => {
  const sale = { sell: true, give: 100n, limit: 4000000n };
  const rows = compare({}, sale);
  assert.deepEqual(figures(rows), [[499n, 1n, 495n, 1], [499n, 1n, 495n, 1]]);
  assert.deepEqual(rows.map(r => r.fill.bound), [2n * unit, 4000000n]);
  const [poolRow, bookRow] = compare({}, { ...sale, limit: 4000001n });
  assert.match(poolRow.reason, /limit/);
  assert.equal(bookRow.fill.bound, 4000001n);
});

test("the final partial range takes another proof step, an exact crossing does not", () => {
  const m = { clmm: { ...pool, batchStepLimit: 1 } };
  assert.equal(compare(m)[0].fill.steps, 1);
  assert.match(compare(m, { give: 502n })[0].reason, /2 proof steps/);
  assert.equal(compare({}, { give: 502n })[0].fill.crosses, 1);
  assert.equal(compare({}, { give: 502n })[0].fill.steps, 2);
});

test("fourth offer has depth but cannot fit a shared take, and a smaller reported cap also binds", () => {
  const slots = [4, 2, 1, 3].map(i => ({ ...ask, seq: String(i), price: String(i * 1000000) }));
  const shared = { ...book, house: false, shared: true, slots, batchStepLimit: 99 };
  const m = { feeParts: "0", books: [shared, { ...shared, address: "cc".repeat(32), shared: false, batchStepLimit: 2 }] };
  const [, three, two] = compare(m, { give: 600n });
  assert.equal(three.fill.bound, 3000000n);
  assert.equal(three.fill.pays, 300n);
  assert.match(two.reason, /3 proof steps/);
  assert.match(compare(m, { give: 604n })[1].reason, /three offers/);
  assert.match(compare(m, { give: 600n, limit: 2999999n })[1].reason, /limit/);
  assert.equal(compare(m, { give: 600n, limit: 4000000n })[1].fill.bound, 4000000n);
  assert.equal(compare({ ...m, books: [{ ...book, slots }] }, { give: 604n })[1].fill.pays, 301n);
});

test("stale, unsupported, different asset and invalid drafts do not yield selectable quotes", () => {
  for (const d of [{ slot: "8" }, { slot: undefined }, { asset: "1" }, { give: 0n }, { give: 1n << 62n },
    { limit: 0n }, { tolerance: 10000n }]) assert.ok(compare({}, d).every(r => r.reason && !r.fill));
  const m = { clmm: { ...pool, takersOnly: true }, books: [book, { ...book, asset: "3", address: "cc".repeat(32) }],
    claims: [{ address: "dd".repeat(32) }], darkLadder: { asset: "42" }, hall: {} };
  const rows = compare(m, { limit: 9000000n }, (kind, v) => kind === "clmm" && v.address === pool.address);
  assert.equal(rows.length, 3);
  assert.match(rows[0].reason, /price limit/);
  assert.match(rows[1].reason, /network/);
  assert.match(rows[2].reason, /asset/);
  assert.ok(compare({ books: [book, book] }).slice(1).every(r => !r.fill));
  assert.match(compare({ books: [{ ...book, slots: [{ ...ask, price: "unknown" }] }] })[1].reason, /data/);
});

test("compare post-fee output without weakening the trader's own floor", () => {
  const [poolRow, same] = compare({}, { tolerance: 300n });
  const floor = captureFloor(poolRow, { ...draft, tolerance: 300n });
  assert.equal(same.fill.least, 65n);
  assert.deepEqual(priceWithFloor(same, floor), { least: 66n, difference: 0n, short: false });
  const bid = price => compare({ books: [{ ...book, slots: [{ ...ask, price }] }] })[1];
  assert.deepEqual(priceWithFloor(bid("7000000"), floor), { least: 71n, difference: 5n, short: false });
  assert.deepEqual(priceWithFloor(bid("7600000"), floor), { least: 66n, difference: -1n, short: true });
  const unavailable = compare({}, { give: 0n })[0];
  assert.throws(() => captureFloor(unavailable, draft));
  assert.equal(priceWithFloor(unavailable, floor), undefined);
});
