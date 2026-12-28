// SPDX-License-Identifier: AGPL-3.0-or-later
import test from "node:test";
import assert from "node:assert/strict";
import { isPortfolioMarket, planPair, portfolioMarkets, units } from "../wallet-ext/src/portfolio.ts";

const id = n => n.toString(16).padStart(2, "0").repeat(32);
const issuer = (i, cut, q = "101", feed = 3) => ({
  address: id(i), basisOf: id(99), name: "Index " + i, legs: ["Low", "High"], q, cut, proofMode: "l1_proof",
  prices: null, deadline: "85", publicationSlot: "80", resolution: "awaiting_publication", hall: { closes: "79" },
  feed: { address: id(feed), time: "80", value: null, rule: "two_of_three", reporters: [5, 6, 7].map(id) },
});
const a = issuer(1, "10"), b = issuer(2, "20");
const list = (...bearerPartitions) => portfolioMarkets({ claims: [], slot: "3", bearerPartitions });
const shorts = [[-1n, 0n], [0n, -1n]];

test("two cuts on one observation exclude the simultaneous shorts, but either deadline can fail", () => {
  const p = planPair(list(a, b), shorts);
  assert.deepEqual(p.markets.map(m => m.address), [id(1), id(2)]);
  assert.equal(p.separate, 202n);
  assert.equal(p.posted, 152n);
  assert.equal(p.savings, 50n);
  assert.deepEqual(p.failure, [[50n, 51n], [50n, 51n]]);
  assert.deepEqual(p.scenarios.map(r => [r.a, r.b, r.claim, r.refund]), [
    ["Low", "Low", 101n, 51n], ["Low", "Failure", 152n, 0n],
    ["High", "Low", 0n, 152n], ["High", "High", 101n, 51n], ["High", "Failure", 51n, 101n],
    ["Failure", "Low", 50n, 102n], ["Failure", "High", 151n, 1n], ["Failure", "Failure", 101n, 51n],
  ]);
  assert.equal(planPair(list(a, { ...b, cut: "10" }), shorts).scenarios.length, 7);
  const independent = planPair(list(a, issuer(2, "20", "101", 4)), shorts);
  assert.equal(independent.scenarios.length, 9);
  assert.equal(independent.posted, 202n);
  assert.equal(independent.savings, 0n);
});

test("a pending long can increase the prompt reserve without changing any final claim", () => {
  const p = planPair(list(a, b), [[-2n, 0n], [1n, 0n]]);
  assert.equal(p.posted, 152n);
  assert.equal(p.prompt, 202n);
  assert.ok(p.scenarios.some(r => r.net > 0n && r.claim === 0n));
  for (const r of p.scenarios) {
    assert.equal(r.claim + r.refund, p.posted);
    assert.equal(r.claim + r.promptRefund, p.prompt);
    assert.ok(r.refund >= 0n && r.promptRefund >= 0n);
  }
});

test("native quantities stay exact above 2^53 and unrepresentable rows fail closed", () => {
  const q = "9007199254740993", n = units(q);
  const p = planPair(list(issuer(1, q, q), issuer(2, "9007199254740994", q)), shorts);
  assert.equal(p.posted, n + (n + 1n) / 2n);
  assert.equal(p.scenarios.length, 8);
  assert.equal(planPair(list(a, b), [[-n, 0n], [0n, -n]]).posted, 152n * n);
  assert.throws(() => planPair(list(a, b), [[0n, 0n], shorts[1]]));
  assert.throws(() => planPair(list(a, b), [[1n], shorts[1]]));
  assert.throws(() => planPair([list(a)[0], list(a)[0]], shorts));
  for (const s of ["1.2", "1e4", "", " 2", "9223372036854775808", "-9223372036854775809"]) assert.throws(() => units(s));
});

test("ignore duplicate, stale, malformed and mismatched issuer terms", () => {
  assert.deepEqual(list(a, a), []);
  for (const patch of [
    { prices: ["101", "0"] }, { q: 101 }, { q: "0" }, { q: String(1n << 62n) }, { cut: "-1" },
    { feed: { ...a.feed, time: "81" } }, { failurePrices: ["51", "50"] }, { legs: ["x"] },
  ]) assert.equal(isPortfolioMarket({ ...a, ...patch }), false);
  assert.deepEqual(list({ ...a, resolution: "resolved", prices: ["0", "101"] }), []);
  assert.deepEqual(list({ ...a, resolution: "equal_split_at_deadline" }), []);
});

test("a real private range can be compared locally and never inherits public proof support", () => {
  const of = { address: id(99), q: "7", shape: { ranges: { cuts: ["10","15"] } }, legs: ["X","Y","Z"], rule: "aa", deadline: "85" };
  const markets = portfolioMarkets({ claims: [{ of, outcome: null, name: "source" }], bearerPartitions: [a], slot: "3" });
  const p = planPair(markets, [shorts[0], [0n,-1n,0n]]);
  assert.equal(p.markets[1].issuer, undefined);
  assert.equal(p.shared, false);
  assert.equal(p.posted, 108n);
  assert.deepEqual(p.failure[1], [2n,2n,3n]);
});
