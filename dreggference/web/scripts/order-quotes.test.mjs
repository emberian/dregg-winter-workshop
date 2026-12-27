// SPDX-License-Identifier: AGPL-3.0-or-later
// Pure order checks for the batch integrator. Browser scenarios are in order-integrity-check.mjs.
import assert from "node:assert/strict";
import test from "node:test";
import * as q from "../src/quoting.ts";
import { flowLimit, flowQuote, lotSize, split } from "../src/flow-order.ts";
import { units } from "../wallet-ext/src/wire.ts";

const check = (name, ok) => assert.ok(ok, name);

test("Invalid editor inputs cannot become executable quantities", () => {
  for (const [value, decimals] of [["", 9], ["1,500", 9], ["1.0000000001", 9], ["bad", 6], ["1.5", 0], ["oops", 9]]) {
    assert.equal(units(value, decimals), undefined);
  }
  assert.equal(units("3.145728", 6), 3145728n);
});

test("A comma followed by three digits is unambiguous only after a zero integer part", () => {
  assert.equal(units("0,125", 6), 125_000n);
  assert.equal(units("00,125", 6), 125_000n);
  assert.equal(units("1,125", 6), undefined);
  assert.equal(units("01,125", 6), undefined);
  assert.equal(units("1,12", 6), 1_120_000n);
});

test("Book depth, limit prices and fees on the SOL side", () => {
  const ask = { maker: 1, ask: true, seq: "0", qty: "100", price: "1000000" };
  const book = (giveAtoms, options) => q.quoteOrderbookLocal({ slots: [ask], feePartsBps: 0n, sellTokens: false, giveAtoms, ...options });
  check("one atom below, at and above ask depth", book(99n).paysAtoms === 99n && book(100n).paysAtoms === 100n && book(101n).paysAtoms === 0n);
  check("stop at limit with residual input", book(101n, { slots: [ask, { ...ask, price: "1000001" }], limitPriceLamports: 1000000n }).paysAtoms === 0n);
  check("buy fee rounded up on SOL input", book(101n, { feePartsBps: 1n }).paysAtoms === 100n);
  const sell = { sellTokens: true, slots: [{ ...ask, ask: false, price: "2500000" }], feePartsBps: 1n };
  check("sell fee rounded up on SOL output", book(100n, sell).paysAtoms === 249n && book(101n, sell).paysAtoms === 0n);
  check("count exact sell only once", book(100n, { ...sell, slots: [...sell.slots, ...sell.slots] }).crosses === 1);
});

test("CLMM exact crossings, bounds and SOL fee", () => {
  const unit = 1n << 64n;
  const ticks = [1n, 2n, 3n, 4n].map((price, i) => ({ sqrtPrice: String(price * unit), net: ["101", "0", "0", "-101"][i] }));
  const swap = (giveAtoms, sellTokens, options) => q.quoteClmmSwapLocal({
    sqrtPriceQ64: unit * 5n / 2n, activeTick: 1, ticks, giveAtoms, sellTokens, feePartsBps: 0n, ...options,
  });
  // L=101. Going up takes ceil(101/2)=51 lamports. Going down takes ceil(101/10)=11 tokens.
  for (const [sell, need, outer, boundary] of [[false, 51n, 152n, 3n * unit], [true, 11n, 62n, 2n * unit]]) {
    const before = swap(need - 1n, sell), at = swap(need, sell), after = swap(need + 1n, sell);
    check(`inner tick, sell=${sell}`, before.paysAtoms > 0n && !before.crosses && at.crosses === 1 && at.nextSqrtPriceQ64 === boundary && after.crosses === 1);
    check(`inclusive price limit, sell=${sell}`, swap(need, sell, { limitSqrtPriceQ64: boundary }).paysAtoms === at.paysAtoms &&
      swap(need + 1n, sell, { limitSqrtPriceQ64: boundary }).paysAtoms === 0n);
    check(`outer edge, sell=${sell}`, swap(outer - 1n, sell).paysAtoms > 0n && !swap(outer, sell).paysAtoms && !swap(outer + 1n, sell).paysAtoms);
  }
  check("no active interval after crossing", !swap(51n, false, { ticks: ticks.map((t, i) => i === 2 ? { ...t, net: "-101" } : t) }).paysAtoms);
  check("SOL fee charged once on gross sell output", swap(11n, true, { feePartsBps: 1n }).paysAtoms === 49n);
  check("buy pays the SOL fee before crossing", swap(52n, false, { feePartsBps: 1n }).paysAtoms === 6n);
});

test("Flow sells split whole lots and use the pinned ladder", () => {
  const flow = { size: "4096", base: "10", step: "2" }, lot = lotSize(flow);
  const parts = split(3n, [50, 50]).map(n => n * lot);
  check("three lots split 50/50", parts[0] === 2n * lot && parts[1] === lot && lot === 1048576n);
  check("misaligned total", !flowLimit(flow, true, 2500000n, 1n));
  check("sell first matching tick", flowLimit(flow, true, 3n * lot, 3n * 10n * 256n + 1n)?.tick === 1);
  check("buy last matching tick with rounded lots", flowLimit(flow, false, 24n * 256n, lot + 1n)?.tick === 1);
  check("no matching tick", !flowLimit(flow, false, 10n * 256n - 1n, 1n) && !flowLimit(flow, true, lot, 264n * 256n + 1n));
});

test("Private buy quotes and limits fund the same whole lots as the wallet", () => {
  const flow = { size: "4096", base: "284", step: "284" }, lot = lotSize(flow);
  const price = 4_653_056n, rate = 5_000n, budget = 3n * (price + rate);
  assert.deepEqual(flowQuote(flow, false, budget, rate, price, lot), { tick: 63, lots: 3n, pays: 3n * lot, fee: 15_000n });
  assert.deepEqual(flowLimit(flow, false, budget, 3n * lot, rate), { tick: 63, lots: 3n, unit: price, fee: 15_000n });
  assert.equal(flowLimit(flow, false, budget - 1n, 3n * lot, rate)?.tick, 62);
  assert.equal(flowQuote(flow, false, price + rate - 1n, rate, price, lot), undefined);
  assert.equal(flowQuote(flow, true, lot, rate, price, lot)?.fee, 0n);
  assert.equal(flowQuote(flow, false, price, 0n, price, lot)?.fee, 0n);
});

test("A hall clears at the least prices, against orders of its own batch", () => {
  const order = (sell, a, b, limit, isCandidate) => ({ sell, basket: [a, b], limitLamports: limit, lots: 1n, ...(isCandidate && { isCandidate }) });
  // Any price from 10 to 20 clears one seller and one buyer. `solve_unimodular_equilibrium` takes 10, so 15 would promise the seller five too many.
  const one = q.quoteCombinatorialHallLocal(1, [order(true, 0, 0, 10n, true), order(false, 0, 0, 20n)]);
  assert.deepEqual([one.candidateFilledLots, one.pricesLamports, one.optimal], [1n, [10n], true]);
  // Match solver.rs::facility_mints_and_merges_and_negative_supply_is_reported_infeasible.
  // At equal limits the first of two identical bids gets the single lot.
  const bid = { sell: false, basket: [0, 0], limit: "10", lots: "1" }, ask = { ...bid, sell: true };
  const posted = { ...ask, house: true, batch: "4", deposit: "a" };
  const hall = { batch: "4", quotes: [ask, bid], waiting: [posted, { ...bid, house: true, batch: "3" }] };
  const resting = q.matchingHallOrders(hall);
  assert.deepEqual(resting, [{ ...bid, house: true }, posted]);
  const tied = q.quoteCombinatorialHallLocal(1, [order(false, 0, 0, 10n, true),
    ...resting.map(o => ({ ...o, lots: BigInt(o.lots), limitLamports: BigInt(o.limit) }))]);
  assert.deepEqual([tied.fills, tied.pricesLamports, tied.candidateFilledLots], [[1n, 0n, 1n], [10n], 1n]);
  // A customer's identical order cannot replace the house's offer.
  const visitor = { ...posted, house: false };
  assert.deepEqual(q.matchingHallOrders({ ...hall, waiting: [visitor] }),
    [{ ...ask, house: true }, { ...bid, house: true }, visitor]);
  const venue = { setPriceLamports: 100n, maxSets: 1n << 20n, preSets: 1n << 20n };
  const atPar = q.quoteCombinatorialHallLocal(2, [order(true, 0, 0, 40n, true), order(true, 1, 1, 60n)], venue);
  assert.deepEqual([atPar.fills, atPar.venueSets, atPar.pricesLamports], [[1n, 1n], -1n, [40n, 60n]]);
  // One leg each from two sellers is a set, which its venue takes back for 100. The first prefix is least, 30, and what is left of the set is 70.
  const legs = [order(true, 0, 0, 30n, true), order(true, 1, 1, 40n)];
  const merged = q.quoteCombinatorialHallLocal(2, legs, venue), none = q.quoteCombinatorialHallLocal(2, legs);
  assert.deepEqual([merged.fills, merged.venueSets, merged.pricesLamports], [[1n, 1n], -1n, [30n, 70n]]);
  assert.deepEqual([none.fills, none.venueSets], [[0n, 0n], 0n]);
});

test("A range is still paid for when the price has moved by its slack", () => {
  const unit = 1n << 64n, most = 1_000_000_000n, plenty = 1n << 61n;
  // From 1 to 4 at 2, a unit of liquidity takes a lamport. At 2.01 it takes 1.01, and 10^9 / 1.01 is 990,099,009.9.
  const range = (slack, root = 2n * unit) => q.quoteClmmRangeLocal(root, unit, 4n * unit, most, plenty, slack);
  assert.equal(range(0n).liquidity, most);
  assert.deepEqual([range(50n).liquidity, range(50n).takesLamports], [990_099_009n, 990_099_009n]);
  // Below its lower price a range takes tokens alone, and one atom pays for one unit from 1 to 4 (3/4 of an atom, rounded up).
  const least = q.quoteClmmRangeLocal(unit, unit, 4n * unit, 0n, 1n);
  assert.deepEqual([least.liquidity, least.takesLamports, least.takesTokens], [1n, 0n, 1n]);
});

test("A split gives every unit to a step, and none to a step of nothing", () => {
  // 2.6, 3.7 and 3.7: the two that are left over go to the two that miss the most.
  assert.deepEqual(split(10n, [26, 37, 37]), [2n, 4n, 4n]);
  assert.deepEqual(split(1n, [50, 0, 50]), [1n, 0n, 0n]);
  assert.deepEqual(split(7n, []), []);
});
