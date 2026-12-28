// SPDX-License-Identifier: AGPL-3.0-or-later
import test from "node:test";
import assert from "node:assert/strict";
import { marginDelta, marginPayment, signedMargin } from "../wallet-ext/src/portfolio-payment.ts";
import { actionJson } from "../wallet-ext/src/node.ts";
import { compressStep } from "../wallet-ext/src/polytope.ts";
import { planPair, portfolioMarkets } from "../wallet-ext/src/portfolio.ts";
import { checkFields, portfolioOrder, termsOf } from "../wallet-ext/src/portfolio-order.ts";

const id = i => Buffer.alloc(32, i).toString("hex");
const claimant = id(7), payer = id(8), instance = id(9);
function pair() {
  const bearerPartitions = [1,2].map(i => ({
    address: id(i), basisOf: id(10), name: "Index", legs: ["Low","High"], q: "101", cut: String(10*i),
    prices: null, proofMode: "l1_proof", deadline: "85", publicationSlot: "80", resolution: "awaiting_publication",
    hall: { closes: "20" }, feed: { address: id(3), time: "80", value: null, rule: "two_of_three", reporters: [4,5,6].map(id) },
  }));
  const venueProofs = bearerPartitions.map(v => ({ venue: "claims", address: v.address, proofMode: v.proofMode }));
  const m = { slot: "4", claims: [], bearerPartitions, marginShape: id(11), marginPositions: [], venueProofs };
  const state = { slot: m.slot, commitment: id(12), batches: "4", l1Proved: true, venueProofs: structuredClone(venueProofs) };
  const owner = { seq: "3", lamports: "5152", nonce: "5", commitment: "01" + "00".repeat(49), under: id(13) };
  const p = planPair(portfolioMarkets(m), [[-1n,0n],[0n,-1n]]);
  const intent = { kind: "fund", claimant, markets: p.markets.map(v => v.address), coef: p.coef.map(row => row.map(String)),
    salt: id(255), terms: termsOf(p) };
  const order = (who = payer, act = intent, method = "proof", until) => portfolioOrder(method, state, m, instance, who, owner, act, until);
  return { m, state, owner, intent, order };
}
test("funding binds the two thresholds, signed coefficients, parties, key, fee and last open slot", () => {
  const { order } = pair();
  const { expected: q, approval, order: wire } = order();
  const block = (...values) => {
    const b = Buffer.alloc(32);
    values.forEach((n, i) => b.writeBigInt64LE(BigInt(n), 8*i));
    return b;
  };
  // Floor is -152, -101, -151 across successive cells. Thus +51, -50,
  // the box bounds, and the implication from the upper cut to the lower.
  const rows = [[51,-50,-1],[1,0,1],[0,1,1],[-1,0,0],[0,-1,0],[-1,1,0]];
  let s = compressStep(block(0x4641524b415331n), block(6,2,152,1));
  for (let j = 0; j <= 2; j++) rows.forEach((r, i) => { s = compressStep(s, block(j,i,r[j])); });
  assert.equal(q.systemHex, Buffer.from(s).toString("hex"));
  assert.equal(q.posted, "152");
  assert.equal(q.lamports, "-5152");
  assert.equal(q.until, "19");
  assert.deepEqual(q.keys, [q.home,payer]);
  assert.equal(approval.update.what.margin.fund.escrow, q.home);
  assert.match(actionJson(wire), /"coef":\[\[-1,0\],\[0,-1\]\].*"salt":\[18446744073709551615,.*"posted":152/);
  for (const patch of [{ home: id(99) }, { keys: q.keys.slice().reverse() }, { holder: claimant }, { until:"20" },
    { posted: "151" }, { nonce: "6" }, { proofMode: "circuit_checked" }, { message_hex: q.tx }, { claimant: payer },
    { coef: [["0","1"],["0","-1"]] }, { shapeHex: id(98) }, { lockedLamports: "0" }, { lamports: "-5153" }])
    assert.throws(() => checkFields({ ...q, ...patch }, q));
});
test("no signature request for stale, closed, ambiguous, unproved or underfunded accounts", () => {
  for (const mutate of [
    x => x.owner.lamports = "5151", x => x.owner.seq = "2", x => x.state.slot = "3",
    x => x.m.bearerPartitions[0].hall.closes = "5", x => x.intent.claimant = payer,
    x => x.state.venueProofs[0].proofMode = "unproved", x => x.m.venueProofs.push(x.m.venueProofs[0]),
    x => x.m.marginShape = null, x => x.m.bearerPartitions[1].q = "100", x => x.intent.markets[0] = id(10),
  ]) {
    const x = pair();
    mutate(x);
    assert.throws(() => x.order());
  }
  assert.throws(() => pair().order(undefined, undefined, "unsupported"));
});
test("unilateral receipt binds both final prices, then only the unpaid party can pick up the remainder", () => {
  const { order, m, state } = pair();
  const pos = { ...order().expected };
  m.marginPositions.push(pos);
  const row = { venue: "polytopeMargin", address: pos.address, proofMode: "l1_proof" };
  m.venueProofs.push(row);
  state.venueProofs.push(row);
  const take = only => ({ kind: "release", escrow: pos.address, only });
  assert.throws(() => order(claimant, take("claim")), /resolve/);
  state.slot = m.slot = "81";
  for (const v of m.bearerPartitions) {
    v.resolution = "resolved"; v.feed.value = "25"; v.prices = ["0","101"];
  }
  const receipt = order(claimant, take("claim"));
  checkReceipt(receipt, 1n);
  const first = receipt.expected;
  assert.deepEqual(first.keys, [pos.address,id(1),id(2),claimant]);
  assert.equal(first.lamports,"101");
  assert.equal(first.lockedLamports,"51");
  assert.equal(first.paidAlone,"claim");
  assert.equal(first.fee,"0");
  Object.assign(pos, first);
  assert.throws(() => order(claimant, take("claim")));
  assert.throws(() => order(claimant, take("refund")));
  const refund = order(payer, take("refund"));
  checkReceipt(refund, 2n);
  const last = refund.expected;
  assert.deepEqual(last.keys, [pos.address,payer]);
  assert.equal(last.lamports,"51");
  assert.equal(last.lockedLamports,"0");
  assert.ok(last.closes);
  pos.lockedLamports = "50";
  assert.throws(() => order(payer, take("refund")));
});

function checkReceipt(r, nonce) {
  const q = r.expected, m = marginPayment(r), cost = -BigInt(q.lamports) - BigInt(q.fee);
  const p = { account: q.holder, venue: q.home, tx: q.tx, nonce: q.nonce, until: q.until, fee: q.fee, cost: String(cost) };
  const leg = { is: "leg", floor: null, asset: "0", amount: 0n, signed: false, until: 0n };
  const step = { digest: q.tx, salt: q.salt, items: [
    { ...leg, account: q.home, key: q.vkHex, nonce, lamports: cost },
    ...q.keys.slice(1, -1).map(account => ({ ...leg, account, lamports: 0n })),
    { ...leg, account: q.holder, key: id(13), nonce: 5n, until: BigInt(q.until), signed: true, lamports: BigInt(q.lamports) },
    { is: "fee", lamports: BigInt(q.fee) },
  ] };
  assert.equal(marginDelta([step], p, m), BigInt(q.lamports));
  assert.throws(() => marginDelta([step,step], p, m));
  for (const mutate of [
    t => t.salt = id(16), t => t.items[0].nonce++, t => t.items[0].key = id(17), t => t.items[0].lamports++,
    t => t.items.at(-2).until++, t => t.items.at(-2).signed = false, t => t.items.at(-2).amount++,
    t => t.items.at(-1).lamports++, t => t.items[1].account = id(18),
  ]) {
    const t = structuredClone(step);
    mutate(t);
    assert.throws(() => marginDelta([t], p, m));
  }
}
test("approval preserves the original expiry across batches and checks the signer’s single matching nonce", () => {
  const { order, state, m } = pair(), r = order(), q = r.expected;
  checkReceipt(r, 0n);
  m.slot = state.slot = "7";
  state.commitment = id(19);
  assert.equal(order(payer, undefined, "proof", q.until).fingerprint, r.fingerprint);
  assert.throws(() => order(payer, undefined, "proof", "7"), /expired/);
  const use = { account: payer, nonce: q.nonce, digest: q.message_hex };
  const s = { from: payer, to: q.home, tx: q.tx, until: q.until, auth: ["aa"], uses: [use], change: null };
  assert.deepEqual(signedMargin(r, s), { action: { act: "margin", order: r.order, signature_hex: "aa" } });
  const change = { account: payer, next: id(20), auth: "cc" };
  assert.deepEqual(signedMargin(r, { ...s, tx: id(0), change, auth: [] }), { change });
  for (const patch of [
    { from: claimant }, { to: id(21) }, { tx: id(22) }, { until: "20" }, { auth: [] }, { uses: [] },
    { uses: [use, use] }, { uses: [{ ...use, digest: q.tx }] }, { uses: [{ ...use, nonce: "6" }] }, { change },
  ]) assert.throws(() => signedMargin(r, { ...s, ...patch }));
});
