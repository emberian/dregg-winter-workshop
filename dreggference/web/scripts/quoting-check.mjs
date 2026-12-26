// SPDX-License-Identifier: AGPL-3.0-or-later
// What `src/quoting.ts` promises, checked: `node scripts/quoting-check.mjs` (Node 23.6 or later reads the TypeScript as it is).
// Every number here comes from a fixed seed, so two runs check the same cases.
import * as q from "../src/quoting.ts";
import { flowLimit, lotSize, split } from "../src/flow-order.ts";

const Q = q.Q62;
let failed = 0;
let checks = 0;
function check(name, ok, detail = "") {
  checks++;
  if (!ok) {
    failed++;
    console.log(`  FAIL ${name}${detail ? ": " + detail : ""}`);
  }
}
function section(name, run) {
  const [f0, c0] = [failed, checks];
  run();
  console.log(`${failed === f0 ? "ok  " : "FAIL"} ${name} (${checks - c0} checks)`);
}
let seed = 0x2545f491;
const rnd = () => {
  seed ^= seed << 13;
  seed ^= seed >>> 17;
  seed ^= seed << 5;
  return (seed >>> 0) / 0x1_0000_0000;
};
const upTo = n => Math.floor(rnd() * n);
const big = n => BigInt(Math.floor(rnd() * n));
const dot = (a, b) => a.reduce((s, v, i) => s + v * b[i], 0n);

// 1. The dealer loses no more than it says, whatever is ordered and however it comes out.
section("1. dealer loss is within the bound in every outcome", () => {
  const bezier = q.buildClampedKnots(0n, 100n, [], 2);
  const delta = [-65536n, 65536n, -65536n];
  const r = q.quoteScoringDealerSpline({ knots: bezier, degree: 2, dealerInventoryAtoms: [0n, 0n, 0n], bAtoms: 1n, deltaLegsAtoms: delta, setUnitAtoms: 1n });
  let worst;
  for (let x = 0n; x <= 100n; x++) {
    const loss = (dot(delta, q.settledPayoffQ62(bezier, 2, x)) >> 62n) - r.principalCostAtoms;
    if (worst === undefined || loss > worst) worst = loss;
  }
  check("the reviewer's order", worst <= r.boundedLossAtoms, `loses ${worst}, bound ${r.boundedLossAtoms}`);
  check("its bound is the subsidy of its states", r.boundedLossAtoms === r.foundingSubsidyAtoms && r.foundingSubsidyAtoms === q.boundedDealerLoss(1n, r.stateCount) && r.stateCount === 101);
  console.log(`     order [-65536, 65536, -65536], b = 1, degree 2: the trader is paid ${-r.principalCostAtoms}, the dealer loses at most ${worst}, bound ${r.boundedLossAtoms} over ${r.stateCount} states`);

  for (const degree of [0, 1, 2, 3]) {
    for (let round = 0; round < 60; round++) {
      // Among the knots: equal ones, a domain with more integers than states, and a domain of a few.
      const wide = round % 6 === 5;
      const lo = BigInt(upTo(50));
      const hi = lo + (wide ? 1_000_000n + big(1000) : BigInt(8 + upTo(120)));
      const inner = Array.from({ length: upTo(4) }, () => lo + 1n + big(Number(hi - lo - 1n)));
      if (round % 4 === 3 && inner.length) inner.push(inner[0]);
      const knots = q.buildClampedKnots(lo, hi, inner, degree);
      const legs = knots.length - degree - 1;
      const founded = round % 3 === 0;
      const inv = Array.from({ length: legs }, () => (founded ? 0n : big(5e9)));
      const b = round % 5 === 0 ? 1n + big(4) : 1n + big(3e9);
      const d = Array.from({ length: legs }, () => big(8e9) - 4_000_000_000n);
      const quote = q.quoteScoringDealerSpline({ knots, degree, dealerInventoryAtoms: inv, bAtoms: b, deltaLegsAtoms: d, setUnitAtoms: 1_000_000_000n });
      const xs = wide ? [lo, hi, ...Array.from({ length: 400 }, () => lo + big(Number(hi - lo)))] : Array.from({ length: Number(hi - lo) + 1 }, (_, i) => lo + BigInt(i));
      let most;
      for (const x of xs) {
        const loss = (dot(d, q.settledPayoffQ62(knots, degree, x)) >> 62n) - quote.principalCostAtoms;
        if (most === undefined || loss > most) most = loss;
      }
      check(`degree ${degree}, round ${round}`, most <= quote.boundedLossAtoms, `loses ${most}, bound ${quote.boundedLossAtoms}, ${quote.settlement}`);
      if (founded) check(`degree ${degree}, round ${round}: founded`, quote.boundedLossAtoms === quote.foundingSubsidyAtoms && quote.foundingSubsidyAtoms === q.boundedDealerLoss(b, quote.stateCount));
      if (degree <= 1 && new Set(inner).size === inner.length) check(`degree ${degree}, round ${round}: one state a leg`, quote.stateCount <= legs && quote.settlement === "convex");
      // A complete set costs itself and pays no fee, from any inventory.
      const c = 1n + big(40);
      const set = q.quoteScoringDealerSpline({ knots, degree, dealerInventoryAtoms: inv, bAtoms: b, deltaLegsAtoms: new Array(legs).fill(c * 1_000_000_000n), setUnitAtoms: 1_000_000_000n });
      check(`degree ${degree}, round ${round}: complete set`, set.principalCostAtoms === c * set.setUnitAtoms && set.fee.feeAtoms === 0n && set.fee.completeSet);
      const back = q.quoteScoringDealerSpline({ knots, degree, dealerInventoryAtoms: inv, bAtoms: b, deltaLegsAtoms: new Array(legs).fill(-c * 1_000_000_000n), setUnitAtoms: 1_000_000_000n });
      check(`degree ${degree}, round ${round}: complete set sold back`, back.principalCostAtoms === -c * back.setUnitAtoms && back.fee.feeAtoms === 0n);
    }
  }
  check("the module's own check", q.scoringDealerSelfCheck === true, String(q.scoringDealerSelfCheck));
});

// 2. The hull check is of the candidate it is given.
section("2. hull price certificate", () => {
  const bezier = q.buildClampedKnots(0n, 100n, [], 2);
  const out = q.checkHullPriceCert(bezier, 2, [0n, 0n, 0n], 1n, [0n, Q, 0n]);
  check("[0, 2^62, 0] at degree 2", !out.valid && !out.dutchBookFree && out.kktDualGapQ62 > 0n, `gap ${out.kktDualGapQ62}`);
  // It is refused for a reason: three sets short four of the middle leg never lose, and at that price they are paid to be held.
  const position = [3n, -1n, 3n];
  let least;
  for (let x = 0n; x <= 100n; x++) {
    const pays = dot(position, q.settledPayoffQ62(bezier, 2, x));
    if (least === undefined || pays < least) least = pays;
  }
  check("the arbitrage it would allow", least >= 0n && dot(position, [0n, Q, 0n]) < 0n);
  console.log(`     [0, 2^62, 0] at degree 2: valid ${out.valid}, gap ${out.kktDualGapQ62} (2^62 / 2 = ${Q / 2n})`);

  const tooth = q.buildClampedKnots(0n, 4n, [], 2);
  const off = q.checkHullPriceCert(tooth, 2, [0n, 0n, 0n], 1n, [Q / 8n, (3n * Q) / 4n, Q / 8n]);
  const on = q.checkHullPriceCert(tooth, 2, [0n, 0n, 0n], 1n, [Q / 4n, Q / 2n, Q / 4n]);
  check("the tooth of ScoringDealer.lean, [2, 12, 2] of 16", !off.valid && off.kktDualGapQ62 > 0n);
  check("its hull price, [4, 8, 4] of 16", on.valid && on.exact && on.kktDualGapQ62 === 0n && on.caratheodoryRank === 1 && on.support[0].x === 2n);
  check("the exact check of given atoms", q.verifyHullAtoms(tooth, 2, [Q / 4n, Q / 2n, Q / 4n], [{ x: 2n, weight: 1n }], 4) && !q.verifyHullAtoms(tooth, 2, [Q / 8n, (3n * Q) / 4n, Q / 8n], [{ x: 2n, weight: 1n }], 4)
    && !q.verifyHullAtoms(tooth, 2, [Q / 4n, Q / 2n, Q / 4n], [{ x: 2n, weight: 0n }], 4) && !q.verifyHullAtoms(tooth, 2, [Q / 4n, Q / 2n, Q / 4n], [{ x: 2n, weight: 1n }], 0));
  check("a candidate that is no price vector", !q.checkHullPriceCert(tooth, 2, [0n, 0n, 0n], 1n, [Q, Q, 0n]).valid && !q.checkHullPriceCert(tooth, 2, [0n, 0n, 0n], 1n, [Q]).valid && !q.checkHullPriceCert(tooth, 2, [0n, 0n, 0n], 1n, [Q + 1n, -1n, 0n]).valid);

  let worstGap = 0n;
  let most = 0;
  for (const degree of [0, 1, 2, 3]) {
    for (let round = 0; round < 250; round++) {
      const knots = q.buildClampedKnots(100n, 260n, [130n + big(30), 170n + big(30), 210n + big(40)], degree);
      const legs = knots.length - degree - 1;
      const inv = Array.from({ length: legs }, () => big(round % 7 === 0 ? 4e12 : 4e10));
      const cert = q.checkHullPriceCert(knots, degree, inv, 1n + big(3e10));
      check(`the dealer's own prices, degree ${degree}, round ${round}`, cert.valid && cert.dutchBookFree && cert.caratheodoryRank <= legs + 1 && cert.weightsSumQ62 === Q && cert.kktDualGapQ62 <= cert.toleranceQ62
        && cert.support.every(v => v.weightQ62 > 0n) && cert.candidatePricesQ62.reduce((s, v) => s + v, 0n) === Q, `gap ${cert.kktDualGapQ62}, rank ${cert.caratheodoryRank}`);
      if (cert.kktDualGapQ62 > worstGap) worstGap = cert.kktDualGapQ62;
      most = Math.max(most, cert.caratheodoryRank - legs);
      // A mixture of two states is in the hull. A price that gives a leg more than it pays in any state is not: sets short that leg never lose,
      // and would be paid for. What the mixture then misses the price by is at least that excess.
      if (degree >= 2) {
        const states = q.outcomeStates(knots, degree);
        const [a, b] = [states.payoffsQ62[upTo(states.xs.length)], states.payoffsQ62[upTo(states.xs.length)]];
        const mid = a.map((v, i) => (v + b[i]) / 2n);
        mid[0] += Q - mid.reduce((s, v) => s + v, 0n);
        const inside = q.checkHullPriceCert(knots, degree, inv, 1n, mid);
        check(`a mixture of two states, degree ${degree}, round ${round}`, inside.valid, `gap ${inside.kktDualGapQ62}`);
        const j = 1 + upTo(legs - 2);
        const pushed = mid.map((v, i) => (i === j ? v + (Q - v) / 2n : v - v / 2n));
        pushed[j] += Q - pushed.reduce((s, v) => s + v, 0n);
        const outside = q.checkHullPriceCert(knots, degree, inv, 1n, pushed);
        const top = states.payoffsQ62.reduce((m, pay) => (pay[j] > m ? pay[j] : m), 0n);
        if (pushed[j] - top > outside.toleranceQ62) check(`a leg priced above all it pays, degree ${degree}, round ${round}`, !outside.valid && outside.kktDualGapQ62 >= pushed[j] - top, `gap ${outside.kktDualGapQ62}, excess ${pushed[j] - top}`);
        else check(`a price inside what the leg pays, degree ${degree}, round ${round}`, outside.kktDualGapQ62 >= 0n);
      }
    }
  }
  console.log(`     1,000 dealers: worst gap ${worstGap} units of Q62, support never above legs + ${most}`);
});

// 3. A buyer gets no more of a slot than it has.
section("3. orderbook partial buy", () => {
  const one = { maker: 1, ask: true, price: "1", qty: "1", seq: "0" };
  const r = q.quoteOrderbookLocal({ slots: [one], feePartsBps: 0n, sellTokens: false, giveAtoms: 1n });
  check("price 1, quantity 1, one lamport", r.paysAtoms === 1n && r.crosses === 1, `pays ${r.paysAtoms}`);
  check("reject excess input instead of returning a partial", q.quoteOrderbookLocal({ slots: [one], feePartsBps: 0n, sellTokens: false, giveAtoms: 1_000_000n }).paysAtoms === 0n);
  const ask = { ...one, qty: "100", price: "1000000" };
  const book = (giveAtoms, options) => q.quoteOrderbookLocal({ slots: [ask], feePartsBps: 0n, sellTokens: false, giveAtoms, ...options });
  check("one atom below, at and above ask depth", book(99n).paysAtoms === 99n && book(100n).paysAtoms === 100n && book(101n).paysAtoms === 0n);
  check("stop at limit with residual input", book(101n, { slots: [ask, { ...ask, price: "1000001" }], limitPriceLamports: 1000000n }).paysAtoms === 0n);
  check("buy fee rounded up on SOL input", book(101n, { feePartsBps: 1n }).paysAtoms === 100n);
  const sell = { sellTokens: true, slots: [{ ...ask, ask: false, price: "2500000" }], feePartsBps: 1n };
  check("sell fee rounded up on SOL output", book(100n, sell).paysAtoms === 249n && book(101n, sell).paysAtoms === 0n);
  check("count exact sell only once", book(100n, { ...sell, slots: [...sell.slots, ...sell.slots] }).crosses === 1);
  for (let round = 0; round < 400; round++) {
    const slots = Array.from({ length: 1 + upTo(6) }, (_, i) => ({ maker: 1 + upTo(3), ask: true, price: String(1 + upTo(round % 2 ? 5 : 3_000_000)), qty: String(1 + upTo(round % 3 ? 9 : 5_000_000)), seq: String(i) }));
    const give = 1n + big(round % 4 ? 50 : 5e7);
    const got = q.quoteOrderbookLocal({ slots, feePartsBps: BigInt(upTo(40)), sellTokens: false, giveAtoms: give });
    const has = slots.reduce((s, x) => s + BigInt(x.qty), 0n);
    // What is paid for is at least its price, slot by slot from the cheapest.
    let left = give;
    let afford = 0n;
    for (const s of [...slots].sort((a, b) => Number(BigInt(a.price) - BigInt(b.price)) || Number(a.seq) - Number(b.seq))) {
      const whole = (BigInt(s.qty) * BigInt(s.price) + 999_999n) / 1_000_000n;
      if (left >= whole) { afford += BigInt(s.qty); left -= whole; } else { const part = (left * 1_000_000n) / BigInt(s.price); afford += part > BigInt(s.qty) ? BigInt(s.qty) : part; break; }
    }
    check(`book ${round}`, got.paysAtoms <= has && got.paysAtoms <= afford, `pays ${got.paysAtoms} of ${has}, affords ${afford}`);
  }
});

section("3a. CLMM exact crossings, bounds and SOL fee", () => {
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

section("3b. Flow sells split whole lots and use the pinned ladder", () => {
  const flow = { size: "4096", base: "10", step: "2" }, lot = lotSize(flow);
  const parts = split(3n, [50, 50]).map(n => n * lot);
  check("three lots split 50/50", parts[0] === 2n * lot && parts[1] === lot && lot === 1048576n);
  check("misaligned total", !flowLimit(flow, true, 2500000n, 1n));
  check("sell first matching tick", flowLimit(flow, true, 3n * lot, 3n * 10n * 256n + 1n)?.tick === 1);
  check("buy last matching tick with rounded lots", flowLimit(flow, false, 24n * 256n, lot + 1n)?.tick === 1);
  check("no matching tick", !flowLimit(flow, false, 10n * 256n - 1n, 1n) && !flowLimit(flow, true, lot, 264n * 256n + 1n));
});

// 4. A bin fills all its lots.
section("4. ladder bins of any size", () => {
  const bin = (binIndex, owner, price, lots) => ({ binIndex, owner, ownerLabel: "LP " + owner, priceLamports: BigInt(price), lots });
  const r = q.quoteDarkLadderLocal([bin(0, 0, 5, 257), bin(1, 1, 7, 3)], 0, 257);
  check("257 lots", r.totalLots === 260 && r.cursorAfter === 257 && r.tradePaymentLamports === 257n * 5n && r.binsAfterTapOut[0].lots === 257 && r.boundaryPriceLamports === 7n && r.prefixOptimalHolds
    && r.ownerPayouts[0].quoteLamports === 1285n && r.ownerPayouts[0].baseLots === 0 && r.ownerPayouts[1].baseLots === 3);
  const huge = q.quoteDarkLadderLocal([bin(0, 0, 5, 3_000_000_000n), bin(1, 1, 7, 10n ** 12n)], 0, 4_000_000_000);
  check("lots as bigint", huge.totalLots === 1_003_000_000_000 && huge.cursorAfter === 4_000_000_000 && huge.tradePaymentLamports === 3_000_000_000n * 5n + 1_000_000_000n * 7n && huge.prefixOptimalHolds);
  for (let round = 0; round < 300; round++) {
    const bins = Array.from({ length: 1 + upTo(7) }, (_, i) => bin(i, upTo(3), 1 + upTo(9), upTo(round % 2 ? 400 : 6)));
    const out = new Set(round % 5 === 0 ? [upTo(3)] : []);
    // Lot by lot, as `DarkLadder.lean` has it.
    const lots = bins.filter(b => b.lots > 0 && !out.has(b.owner)).sort((a, b) => Number(a.priceLamports - b.priceLamports) || a.binIndex - b.binIndex).flatMap(b => Array.from({ length: b.lots }, () => b));
    const k0 = upTo(lots.length + 2);
    const dk = upTo(2 * lots.length + 3) - lots.length;
    const got = q.quoteDarkLadderLocal(bins, k0, dk, out);
    const a = Math.min(lots.length, k0);
    const k = Math.max(0, Math.min(lots.length, a + dk));
    const cost = n => lots.slice(0, n).reduce((s, x) => s + x.priceLamports, 0n);
    const p = k < lots.length ? lots[k].priceLamports : cost(k);
    const discount = lots.reduce((s, x) => s + (p > x.priceLamports ? p - x.priceLamports : 0n), 0n);
    const owners = [...new Set(bins.filter(b => !out.has(b.owner)).map(b => b.owner))];
    check(`ladder ${round}`, got.totalLots === lots.length && got.cursorBefore === a && got.cursorAfter === k && got.tradePaymentLamports === cost(k) - cost(a) && got.boundaryPriceLamports === p
      && got.dualDiscountLamports === discount && got.prefixOptimalHolds && got.vaultBaseLots === lots.length - k && got.vaultQuoteLamports === cost(k)
      && owners.every(o => { const mine = got.ownerPayouts.find(x => x.owner === o); return mine && mine.baseLots === lots.slice(k).filter(x => x.owner === o).length && mine.quoteLamports === lots.slice(0, k).filter(x => x.owner === o).reduce((s, x) => s + x.priceLamports, 0n); })
      && got.ownerPayouts.length === owners.length && got.binsAfterTapOut.reduce((s, b) => s + b.lots, 0) === lots.length);
  }
});

// 5. The hall fills only what clears, and its bound is one.
section("5. basket hall clears every good", () => {
  const order = (sell, a, b, limit, lots, isCandidate) => ({ sell, basket: [a, b], limitLamports: BigInt(limit), lots: BigInt(lots), ...(isCandidate ? { isCandidate } : {}) });
  // Sellers that the price is above, of ten lots each, and buyers for four.
  const few = [order(true, 0, 0, 10, 10), order(true, 1, 1, 12, 10), order(false, 0, 1, 80, 4, true)];
  const r = q.quoteCombinatorialHallLocal(2, few);
  check("ten lots offered, four wanted", r.fills[0] === 4n && r.fills[1] === 4n && r.fills[2] === 4n && r.candidateFilledLots === 4n && r.primalSurplusLamports === 4n * (80n - 22n) && r.kktGapLamports === 0n && r.optimal,
    `fills ${r.fills}, primal ${r.primalSurplusLamports}, dual ${r.dualUpperBoundLamports}`);
  console.log(`     ten lots of each good offered, four bundles wanted: fills ${r.fills.join(", ")}, prices ${r.pricesLamports.join(", ")}, surplus ${r.primalSurplusLamports} = bound ${r.dualUpperBoundLamports}`);
  const left = q.quoteCombinatorialHallLocal(3, [order(true, 0, 2, 30, 5), order(false, 0, 1, 50, 3)]);
  check("a bundle sold to a buyer of part of it", left.fills[0] === 3n && left.strandResiduals[2] === 3n && left.pricesLamports[2] === 0n && left.kktGapLamports === 0n);

  const feasible = (n, orders, venue, x) => {
    for (let k = 0; k < n; k++) {
      let net = 0n;
      orders.forEach((o, i) => { if (o.basket[0] <= k && k <= o.basket[1]) net += o.sell ? -x.fills[i] : x.fills[i]; });
      if (net > x.venueSets || x.strandResiduals[k] !== x.venueSets - net || x.strandResiduals[k] < 0n) return false;
      if (x.strandResiduals[k] > 0n && x.pricesLamports[k] !== 0n) return false;
    }
    const most = venue ? venue.maxSets : 0n;
    const merges = venue ? (venue.preSets < venue.maxSets ? venue.preSets : venue.maxSets) : 0n;
    return orders.every((o, i) => x.fills[i] >= 0n && x.fills[i] <= o.lots) && x.venueSets <= most && x.venueSets >= -merges && x.pricesLamports.every(p => p >= 0n);
  };
  for (let round = 0; round < 500; round++) {
    const n = 1 + upTo(4);
    const orders = Array.from({ length: 1 + upTo(5) }, () => { const a = upTo(n); return order(rnd() < 0.5, a, a + upTo(n - a), upTo(40), upTo(4)); });
    const venue = round % 3 === 0 ? { setPriceLamports: big(60), maxSets: big(4), preSets: big(3) } : undefined;
    const got = q.quoteCombinatorialHallLocal(n, orders, venue);
    // Every way to fill them, in whole lots.
    let best = 0n;
    const fill = new Array(orders.length).fill(0n);
    const net = new Array(n).fill(0n);
    const walk = (i, worth) => {
      if (i === orders.length) {
        const lo = venue ? -(venue.preSets < venue.maxSets ? venue.preSets : venue.maxSets) : 0n;
        const hi = venue ? venue.maxSets : 0n;
        for (let y = lo; y <= hi; y++) if (net.every(v => v <= y) && worth - y * (venue?.setPriceLamports ?? 0n) > best) best = worth - y * (venue?.setPriceLamports ?? 0n);
        return;
      }
      const o = orders[i];
      for (let f = 0n; f <= o.lots; f++) {
        for (let k = o.basket[0]; k <= o.basket[1]; k++) net[k] += o.sell ? -f : f;
        walk(i + 1, worth + (o.sell ? -f : f) * o.limitLamports);
        for (let k = o.basket[0]; k <= o.basket[1]; k++) net[k] -= o.sell ? -f : f;
      }
    };
    walk(0, 0n);
    check(`hall ${round}`, feasible(n, orders, venue, got) && got.optimal && got.primalSurplusLamports === best && got.dualUpperBoundLamports === best && got.kktGapLamports === 0n,
      `primal ${got.primalSurplusLamports}, best ${best}, dual ${got.dualUpperBoundLamports}, fills ${got.fills}`);
    // The bound holds at any prices: these are others than the hall's.
    const other = got.pricesLamports.map(p => p + big(9));
    let bound = 0n;
    orders.forEach(o => {
      let bp = 0n;
      for (let k = o.basket[0]; k <= o.basket[1]; k++) bp += other[k];
      const edge = o.sell ? bp - o.limitLamports : o.limitLamports - bp;
      if (edge > 0n) bound += o.lots * edge;
    });
    if (!venue) check(`hall ${round}: weak duality at other prices`, bound >= got.primalSurplusLamports);
  }
});

// 6. The frame is verified before it is compared.
section("6. frame verifier, exponent, range", () => {
  const zero = q.verifyAndRefuteBytes("mosaic_gbf2", new Uint8Array(80), new Uint8Array(80));
  check("two equal buffers of zeros", !zero.valid && zero.firstFailure.check === "magic" && zero.firstFailure.byteOffset === 0);
  for (const kind of ["mosaic_gbf2", "zolean_ratchet", "alpenglow_seal"]) {
    const ref = q.buildCanonicalSpecimen(kind, 0);
    check(`${kind}: the specimen`, q.verifyAndRefuteBytes(kind, ref, new Uint8Array(ref)).valid && ref.length === q.SPECIMEN_BYTES);
    const regions = q.regionsOfSpecimen(kind);
    check(`${kind}: its regions cover it`, regions[0].from === 0 && regions.at(-1).to === 80 && regions.every((r, i) => i === 0 || r.from === regions[i - 1].to));
    let caught = 0;
    for (let at = 0; at < 80; at++) {
      for (let bit = 0; bit < 8; bit++) {
        const m = new Uint8Array(ref);
        m[at] ^= 1 << bit;
        const v = q.verifyAndRefuteBytes(kind, ref, m);
        if (!v.valid && v.firstFailure.byteOffset === at && v.firstFailure.flippedBitsMask === 1 << bit && v.corruptedOffsets.length === 1 && v.firstFailure.check !== "reference") caught++;
      }
    }
    check(`${kind}: every one of 640 flipped bits is caught where it is`, caught === 640, `${caught}`);
    const short = q.verifyAndRefuteBytes(kind, ref, ref.slice(0, 79));
    const long = q.verifyAndRefuteBytes(kind, ref, Uint8Array.from([...ref, 0]));
    const none = q.verifyAndRefuteBytes(kind, ref, new Uint8Array(0));
    check(`${kind}: a byte short, a byte long, none`, !short.valid && short.firstFailure.check === "length" && short.firstFailure.byteOffset === 79 && !long.valid && long.firstFailure.check === "length" && long.firstFailure.byteOffset === 80
      && !none.valid && none.firstFailure.byteOffset === 0);
    const other = q.buildCanonicalSpecimen(kind, 1);
    const swapped = q.verifyAndRefuteBytes(kind, ref, other);
    check(`${kind}: another well-formed specimen`, q.verifyAndRefuteBytes(kind, other, new Uint8Array(other)).valid && !swapped.valid && swapped.firstFailure.check === "reference");
    check(`${kind}: of another kind`, !q.verifyAndRefuteBytes(kind === "mosaic_gbf2" ? "zolean_ratchet" : "mosaic_gbf2", ref, new Uint8Array(ref)).valid);
    // A version this verifier does not read, under a tag that is right for it.
    const next = new Uint8Array(ref);
    next[8] = 2;
    const retagged = q.buildCanonicalSpecimen(kind, 0);
    retagged[8] = 2;
    let tag = 0xCBF29CE484222325n;
    for (let i = 0; i < 72; i++) tag = ((tag ^ BigInt(retagged[i])) * 0x100000001B3n) & ((1n << 64n) - 1n);
    for (let j = 0; j < 8; j++) retagged[72 + j] = Number((tag >> BigInt(8 * j)) & 0xFFn);
    const v2 = q.verifyAndRefuteBytes(kind, ref, retagged);
    check(`${kind}: a version out of bounds`, !v2.valid && v2.firstFailure.check === "field" && v2.firstFailure.byteOffset === 8);
  }

  check("exp2Q62 at 0, 1, -1", q.exp2Q62(0n) === Q && q.exp2Q62(Q) === 2n * Q && q.exp2Q62(-Q) === Q / 2n);
  check("exp2Q62 of a large exponent is not clamped", q.exp2Q62(200n * Q) === Q << 200n && q.exp2Q62(61n * Q + Q / 2n) > q.exp2Q62(61n * Q) && q.exp2Q62(q.EXP2_MAX_WHOLE * Q) === Q << q.EXP2_MAX_WHOLE);
  let threw = false;
  try { q.exp2Q62((q.EXP2_MAX_WHOLE + 1n) * Q); } catch (e) { threw = e instanceof RangeError; }
  check("exp2Q62 past its range is an error", threw);
  check("exp2Q62 far below zero is one unit", q.exp2Q62(-500n * Q) === 1n);
  let rising = true;
  let below = true;
  let was = 0n;
  for (let i = -400; i <= 400; i++) {
    const x = (BigInt(i) * Q) / 37n;
    const y = q.exp2Q62(x);
    if (y < was) rising = false;
    was = y;
    // Against the same power in doubles, which is good to one part in 2^52.
    const real = 2 ** (i / 37);
    if (Number(y) / 2 ** 62 > real * (1 + 1e-12)) below = false;
    if (Number(y) / 2 ** 62 < real * (1 - 1e-12)) below = false;
  }
  check("exp2Q62 rises, and is the power", rising && below);
  // The chain of products is the one of before, bit by bit.
  for (let i = 0; i < 300; i++) {
    const fq = (big(2 ** 31) << 31n) | big(2 ** 31);
    let acc = Q;
    for (let j = 0; j < 62; j++) if ((fq >> BigInt(61 - j)) & 1n) acc = (acc * q.EXP2_NEG_TABLE_Q62[j + 1]) / Q;
    if (acc !== q.fracProductNegQ62(fq)) { check("fracProductNegQ62", false, String(fq)); break; }
  }
  check("fracProductNegQ62 is the chain", true);

  const [lower, upper] = [3n << 64n, 5n << 64n];
  const at = q.quoteClmmRangeLocal(lower, lower, upper, 10n ** 9n, 10n ** 9n);
  check("a range at its lower bound", at.inRange && at.takesLamports === 0n && at.takesTokens > 0n);
  check("a range below, at its upper bound, and inside", !q.quoteClmmRangeLocal(lower - 1n, lower, upper, 10n ** 9n, 10n ** 9n).inRange && !q.quoteClmmRangeLocal(upper, lower, upper, 10n ** 9n, 10n ** 9n).inRange
    && q.quoteClmmRangeLocal(upper - 1n, lower, upper, 10n ** 9n, 10n ** 9n).inRange && q.quoteClmmRangeLocal(4n << 64n, lower, upper, 10n ** 9n, 10n ** 9n).inRange);

  // Exact integer waterfall loan conservation: lender + borrower === collateral for every price including crash and zero.
  const col = 1_000_000_000n, debt = 145_000_000n;
  for (const spot of [0n, 1n, 100_000_000n, 145_000_000n, 180_000_000n, 240_000_000n, 10_000_000_000n]) {
    const w = q.quoteWaterfallLoanLocal(col, debt, spot);
    check(`waterfall loan conservation at spot ${spot}`, w.lenderAtoms + w.borrowerAtoms === col && w.totalAtoms === col && w.lenderAtoms >= 0n && w.borrowerAtoms >= 0n);
  }
  check("waterfall loan full capture under debt cap", q.quoteWaterfallLoanLocal(col, debt, 100_000_000n).lenderAtoms === col && q.quoteWaterfallLoanLocal(col, debt, 100_000_000n).borrowerAtoms === 0n);
  check("waterfall loan exact split above debt cap", q.quoteWaterfallLoanLocal(col, debt, 290_000_000n).lenderAtoms === 500_000_000n && q.quoteWaterfallLoanLocal(col, debt, 290_000_000n).borrowerAtoms === 500_000_000n);
});

// How long a quote takes here. The first runs of each warm it up.
const time = (run, n) => {
  for (let i = 0; i < Math.min(n, 400); i++) run(i);
  const t0 = performance.now();
  for (let i = 0; i < n; i++) run(i);
  return (performance.now() - t0) / n;
};
const WITHIN = 0.05;
const knotsOf = d => q.buildClampedKnots(100n, 260n, [145n, 180n, 215n], d);
const dealer = d => {
  const knots = knotsOf(d);
  const legs = knots.length - d - 1;
  const inv = Array.from({ length: legs }, (_, i) => BigInt(i) * 1_000_000_000n);
  return i => q.quoteScoringDealerSpline({ knots, degree: d, dealerInventoryAtoms: inv, bAtoms: 25_000_000_000n, deltaLegsAtoms: inv.map((_, j) => (j === 2 ? BigInt(1 + (i % 25)) * 1_000_000_000n : 0n)), setUnitAtoms: 1_000_000_000n });
};
const ladder = [4, 6, 8, 10, 9, 7, 5, 4].map((lots, i) => ({ binIndex: i, owner: i % 3, ownerLabel: "LP", priceLamports: BigInt(4_800_000 + i * 200_000), lots }));
const book = Array.from({ length: 16 }, (_, i) => ({ maker: 1 + (i % 4), ask: true, price: String(5_000_000 + i * 10_000), qty: String(40_000_000 + i), seq: String(i) }));
const hall = [[true, 0, 0, 38, 12], [true, 1, 1, 21, 12], [true, 2, 2, 14, 12], [true, 3, 3, 9, 12], [true, 0, 2, 69, 8], [false, 0, 1, 56, 6], [false, 1, 3, 42, 6], [false, 0, 2, 74, 4]].map(([sell, a, b, l, n]) => ({ sell, basket: [a, b], limitLamports: BigInt(l) * 1_000_000n, lots: BigInt(n) }));
const specimen = q.buildCanonicalSpecimen("mosaic_gbf2");
const flipped = new Uint8Array(specimen);
flipped[26] ^= 4;
const timed = [
  ["constant-product swap", () => q.quoteConstantProductLocal(1_250_000_000_000n, 225_000_000_000n, false, 2_500_000_000n), 20000, true],
  ["orderbook, 16 slots", () => q.quoteOrderbookLocal({ slots: book, feePartsBps: 30n, sellTokens: false, giveAtoms: 900_000_000n }), 5000, true],
  ["ladder, 8 bins", i => q.quoteDarkLadderLocal(ladder, 18, (i % 30) - 10), 10000, true],
  ["range deposit", () => q.quoteClmmRangeLocal(4n << 64n, 3n << 64n, 5n << 64n, 10n ** 9n, 10n ** 9n), 20000, true],
  ["frame verifier, one bit flipped", () => q.verifyAndRefuteBytes("mosaic_gbf2", specimen, flipped), 10000, true],
  ["dealer, degree 0 (5 states)", dealer(0), 3000, false],
  ["dealer, degree 1 (5 states)", dealer(1), 3000, false],
  ["dealer, degree 2 (161 states)", dealer(2), 1500, false],
  ["dealer, degree 3 (161 states)", dealer(3), 1500, false],
  ["basket hall, 4 goods and 8 orders", () => q.quoteCombinatorialHallLocal(4, hall), 3000, false],
];
console.log(`\nmilliseconds a quote (${WITHIN} ms is asked of the first five; the dealer's are as measured):`);
for (const [name, run, n, bounded] of timed) {
  const ms = time(run, n);
  console.log(`  ${name.padEnd(36)} ${ms.toFixed(4)}${bounded ? (ms < WITHIN ? "  within" : "  OVER") : ""}`);
  if (bounded) check(`${name} within ${WITHIN} ms`, ms < WITHIN, `${ms.toFixed(4)} ms`);
}

console.log(`\n${checks - failed} of ${checks} checks hold`);
process.exit(failed ? 1 : 0);
