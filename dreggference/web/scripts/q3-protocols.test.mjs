// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import test from "node:test";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { Node, actionJson } from "../wallet-ext/src/node.ts";
import { exp2NegQ62, log2CeilQ62 } from "../src/quoting.ts";
import { Q62, dealerGrid, densityQ62, quoteDealer, splineBasis } from "../src/lib/q3_protocols.ts";
import { MarketClient, signingRequest } from "../src/lib/node.ts";
import { invoiceNameKey, namedInvoice } from "../src/lib/named_invoice.ts";
import { followedHeads, gaugeAt, venueSnapshot, recoveryStatement, liveOpening, tickGaugeOrder, endowOrder, relayerBountyOrder, venuePrizeAction } from "../src/lib/venue.ts";
import { polytopeClosedCommitment, polytopeEscrow, polytopeHalfCommitment } from "../wallet-ext/src/polytope.ts";
import { read } from "../src/evm_onboarding.ts";

const bytes = (v, n = 32) => Buffer.alloc(n, v);
const hex = b => Buffer.from(b).toString("hex");
const repeat = (v, n) => hex(bytes(v, n));
const le = n => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(n)); return b; };
const u32 = n => { const b = Buffer.alloc(4); b.writeUInt32LE(n); return b; };
const blob = b => Buffer.concat([u32(b.length), b]);
const cat = (...bs) => Buffer.concat(bs.map(b => typeof b === "string" ? Buffer.from(b) : b));
const terms = { q: "100", legs: ["low", "high"], shape: { ranges: { cuts: ["10"] } } };

test("Rust scoring_dealer integer vectors, zero inventory and a complete round trip", () => {
  const b = 1n << 30n;
  assert.equal(exp2NegQ62(b, b / 2n), 3260954456333195553n);
  assert.equal(exp2NegQ62(b, b - 1n), 2305843010702216160n);
  assert.equal(exp2NegQ62(b, 3n * b + 7n), 576460749698509580n);
  assert.equal(exp2NegQ62(b, 62n * b), 1n);
  assert.equal(log2CeilQ62(5n * Q62), 10708003330985790334n);
  const { states } = dealerGrid(terms);
  const d = { address: repeat(1), b: "1000000", inventory: ["0", "0"], cash: "1584963", subsidy: "1584963",
    potential: "0", stateCount: 3, kappaBps: "12", kappaPrimeBps: "18" };
  const sell = { receive: [1000000n, 0n], deliver: [0n, 0n] };
  const q = quoteDealer(d, states, sell);
  assert.deepEqual([q.debit, q.fee, q.netLamportsIntoDealer, q.potentialAfter], ["442806", "3000", "-439806", "3000"]);
  const buy = { receive: sell.deliver, deliver: sell.receive };
  const back = quoteDealer({ ...d, cash: "1145157", potential: "3000", inventory: q.inventoryAfter }, states, buy);
  assert.deepEqual([back.debit, back.netLamportsIntoDealer, back.potentialAfter], ["-442806", "445806", "6000"]);
  assert.throws(() => quoteDealer(d, states, buy), /too few/);
  assert.throws(() => quoteDealer(d, states, { ...sell, receive: [1n, 1n] }), /zero/);
  assert.throws(() => quoteDealer({ ...d, potential: "1" }, states, sell), /potential/);
});

test("Cox–de Boor partitions unity at repeated knots, endpoints and outside the domain", () => {
  for (let degree = 0; degree <= 3; degree++) {
    const end = Array(degree + 1), knots = [...end.fill(0n), 3n, 7n, ...end.fill(11n)];
    for (let x = -2n; x <= 13n; x++) {
      const row = splineBasis(knots, degree, x);
      assert.equal(row.reduce((a, v) => a + v), Q62);
      assert.ok(row.every(v => v >= 0n));
      if (x <= 0n) assert.equal(row[0], Q62);
      if (x >= 11n) assert.equal(row.at(-1), Q62);
    }
  }
  const third = Q62 / 3n;
  assert.deepEqual(splineBasis([0n, 0n, 3n, 3n], 1, 2n), [third + 1n, 2n * third]);
  const curve = { degree: 1, knots: ["0", "0", "3", "3"], step: "1" };
  const { states, samples, failure } = dealerGrid({ ...terms, q: "7", shape: { curve } });
  assert.deepEqual(samples.map(s => s.payout), [[7n, 0n], [4n, 3n], [2n, 5n], [0n, 7n]]);
  assert.deepEqual(failure, [3n, 4n]);
  assert.equal(states.at(-1)[0], 3n * Q62 / 7n);
  assert.throws(() => dealerGrid({ ...terms, shape: { curve: { ...curve, step: "0" } } }));
  assert.throws(() => dealerGrid({ ...terms, shape: { curve: { ...curve, knots: ["0","0",String(2n**63n),String(2n**63n)] } } }));
});

test("market requests retain u64 roots, signed i64 coefficients and distinct tap-out signatures", async () => {
  const log = [], node = new Node("https://localhost"), api = new MarketClient(node);
  node.marketQuote = node.market = async act => { log.push(actionJson(act)); };
  const a = { owner: repeat(255), publicKey: repeat(2), salt: repeat(3), fee: 5000n };
  const sig = { account: repeat(4, 64), lp: repeat(5, 64) };
  const portfolio = { markets: [a.owner, repeat(1)], coef: [[-9007199254740993n], [1n]], prompt: true, salt: a.salt };
  await api.margin(portfolio, true);
  assert.match(log[0], /"markets":\[\[18446744073709551615,/);
  assert.match(log[0], /"coef":\[\[-9007199254740993\],\[1\]\]/);
  await api.dealer(a.owner, { receive: [9007199254740993n], deliver: [0n] });
  assert.match(log[1], /"venue":"scoring_dealer".*"receive":\[9007199254740993\]/);
  const tap = { kind: "dark_ladder_tap_out", price: null };
  assert.throws(() => api.submit(tap, a, { account: sig.account }), /also sign/);
  assert.doesNotMatch(signingRequest(tap, a), /signature_hex/);
  await api.submit(tap, a, sig);
  const t = JSON.parse(log[2]);
  assert.deepEqual([t.price, t.lp_signature_hex, t.account_signature_hex], [null, sig.lp, sig.account]);
  await api.submit({ kind: "dealer_trade", market: a.owner, net: -100n, fill: { receive: [2n, 0n], deliver: [0n, 0n] } }, a, sig);
  const trade = JSON.parse(log[3]);
  assert.equal(trade.act, "claims");
  assert.equal(trade.of.do, "dealer_trade");
  assert.equal(trade.of.min_payout, 100);
  assert.equal(trade.of.payer.account.signature_hex, sig.account);
});

test("Followed bytes, a venue's fee and stale-feed caps, and public guardian statements", () => {
  const blocks = cat(u32(1), le(123), bytes(2, 64));
  const slots = cat(u32(1), blob(cat("SOLANCH2", le(77), bytes(1))));
  const followed_hex = hex(cat(u32(1), le(8453), blob(blocks), u32(0), bytes(0, 1), u32(1), bytes(1), blob(slots)));
  assert.deepEqual(followedHeads({ followed_hex }).map(h => h.height), [123n, 77n]);
  assert.throws(() => followedHeads({ followed_hex: followed_hex.slice(0, -2) }));
  const words = (...xs) => cat(...xs.map(le));
  const key = cat(words(5, 1, 0, 8), u32(1), words(10, 12, 18), bytes(0, 1), words(500, 125, 20, 100, 100, 50, 5),
    u32(1), bytes(2, 1), le(8453), bytes(1, 52), words(2, 10, 150, 1, 100), bytes(0, 234));
  const state = cat(words(0, 0, 0, 0), bytes(0, 1), u32(0), bytes(0), words(0, 0, 95, 0, 0, 0, 0, 30, 10, 5),
    u32(1), words(120, 10), bytes(1), u32(0), u32(0), bytes(7, 1));
  const venue = venueSnapshot(hex(cat(blob(key), state)));
  assert.deepEqual(venueSnapshot(JSON.stringify({ ok: { opening: hex(cat(blob(key), state)) } })), venue);
  assert.equal(venue.key.lpBps, 9375n);
  assert.equal(gaugeAt(venue, 11n).feeds[0].bounty, 0n);
  assert.equal(gaugeAt(venue, 20n).feeds[0].bounty, 70n);
  const header = cat(bytes(2, 50), bytes(3, 50), le(7), le(2));
  assert.equal(recoveryStatement(hex(cat(header, bytes(1), bytes(2)))).attempt, 7n);
  assert.throws(() => recoveryStatement(hex(cat(header, bytes(1), bytes(1)))), /Duplicate/);
  assert.throws(() => recoveryStatement(hex(cat(header, bytes(1), bytes(2), bytes(4)))));
});

test("named invoice keeps the handle private and binds NoteBox, chain, gate, fee and memo", () => {
  const route = { chainId: 1, gate: repeat(3, 20), escrow: repeat(4, 20), program: repeat(5), genesis: repeat(6),
    vault: repeat(7), notes: repeat(8) };
  const req = { route, name: "@orchard", owner: repeat(9), principalPin: repeat(10), minRecordSeq: 19n,
    maker: repeat(11, 20), amount: 10n ** 18n, lamports: 1000000n, fee: 5000n, back: repeat(12), expiry: 2000000000n, nullifier: repeat(13) };
  const record = { commitment: repeat(14), ciphertext: repeat(15, 1584), body: repeat(16, 40) };
  const build = (patch = {}, rec = record) => namedInvoice({ ...req, ...patch }, repeat(17, 1584), rec, 1900000000n);
  const bill = build(), base = build({ route: { ...route, chainId: 8453 } });
  assert.equal(bill.transaction.data, "0xb60d4288" + hex(cat("DRGXC/TERMS/v1", bill.terms)));
  assert.equal(bill.transaction.data.length, 2 + 394 * 2);
  assert.equal(bill.transaction.value, "0xde0b6b3a7640000");
  assert.equal(bill.invoice.length, 130);
  assert.equal(hex(bill.invoice.slice(40, 48)), hex(le(1005000)));
  assert.equal(hex(bill.invoice.slice(48, 98)), hex(cat(bill.plan.account, bytes(0, 18))));
  assert.equal(hex(bill.box), hex(cat(bytes(8), bytes(14), le(1000000), le(5000), bill.plan.memo)));
  assert.equal(hex(read(bill.terms, bill.invoice, bill.plan.memo).account), hex(bill.plan.account));
  assert.equal(hex(base.plan.origin), hex(keccak_256(cat("DRGXC/ORIGIN/v1", bytes(0, 30), Buffer.from("2105", "hex"), bytes(0, 12), bytes(3, 20)))));
  assert.notEqual(hex(base.id), hex(bill.id));
  assert.notEqual(hex(build({ fee: 5001n }).plan.account), hex(bill.plan.account));
  assert.notEqual(hex(build({}, { ...record, body: repeat(18, 40) }).plan.account), hex(bill.plan.account));
  const scoped = build({ name: "@orchard/pay" });
  assert.equal(hex(scoped.nameKey), hex(turboshake256(cat("DRGNAME/SCOPED-PUBLIC-KEY/v1", bytes(9), le(3), "pay", bytes(0, 61)), { dkLen: 50, D: 31 })));
  assert.equal(scoped.transaction.data, bill.transaction.data);
  assert.notEqual(hex(scoped.message), hex(bill.message));
  assert.throws(() => invoiceNameKey("@orchard/sol", req.owner));
  for (const patch of [{ expiry: 1n }, { route: { ...route, chainId: 10 } }, { route: { ...route, escrow: route.gate } },
    { amount: 1n << 128n }, { lamports: Q62 }, { nullifier: repeat(0) }]) assert.throws(() => build(patch));
});

test("an independently pinned ML-DSA-44 invoice signature binds the entire billing message", async () => {
  const { ml_dsa44 } = await import("@noble/post-quantum/ml-dsa.js");
  const { checkBillingSignature } = await import("../src/lib/named_invoice.ts");
  const { publicKey, secretKey } = ml_dsa44.keygen(bytes(23));
  const tag = Buffer.from("solana-squared/named-crosschain-invoice/v1");
  const frame = b => cat(le(b.length), b);
  const digest = (label, data) => turboshake256(cat(frame(Buffer.from(label)), frame(data)), { D: 31, dkLen: 50 });
  const pin = digest("bushel.id.principal.v1", digest("bushel.id.principal.key.v1", publicKey)).slice(0, 32);
  const route = { chainId: 8453, gate: repeat(2, 20), escrow: repeat(3, 20), program: repeat(4), genesis: repeat(5),
    vault: repeat(6), notes: repeat(7) };
  const bill = namedInvoice({ route, name: "@orchard", owner: repeat(8), principalPin: hex(pin), minRecordSeq: 44n,
    maker: repeat(9, 20), amount: 1n, lamports: 10000000n, fee: 0n, back: repeat(10), expiry: 2000000000n, nullifier: repeat(11) },
    repeat(12, 1584), { commitment: repeat(13), ciphertext: repeat(14, 1584), body: repeat(15, 40) }, 1900000000n);
  const message = keccak_256(cat(tag, bill.nameKey, pin, le(44), bytes(0, 20), keccak_256(bytes(12, 1584)), bill.order));
  const signature = ml_dsa44.sign(message, secretKey, { context: tag, extraEntropy: false });
  const check = b => checkBillingSignature(b, hex(publicKey), hex(signature));
  assert.equal(await check(bill), true);
  assert.equal(await check({ ...bill, message: bill.order }), false);
  assert.equal(await check({ ...bill, pin: bytes(1) }), false);
});

test("margin destinations survive posting and settlement uses one receipt per account credit", async () => {
  const log = [], node = new Node("https://localhost"), api = new MarketClient(node);
  node.marketQuote = node.market = async act => { log.push(JSON.parse(actionJson(act))); };
  const publicKey = repeat(3), escrow = repeat(4), salt = repeat(5);
  const portfolio = { markets: [repeat(1), repeat(2)], coef: [[1, -2], [3, -4]].map(xs => xs.map(BigInt)), salt, prompt: true,
    destinations: { claimant: { note: repeat(6, 1584) }, refund: { account: publicKey } } };
  const quote = { posted: "54", bandsProofHex: null, bandsSets: null, bands4Proven: false, certHex: "aabb" };
  const order = { kind: "polytope_cover", portfolio, quote };
  const from = { publicKey, salt, fee: 5000n }, signature = repeat(7, 64);
  await api.margin(portfolio);
  assert.throws(() => signingRequest(order, { ...from, publicKey: repeat(8) }), /Refunds/);
  await api.submit(order, from, { account: signature });
  assert.deepEqual(log[0].destinations, log[1].of.destinations);
  assert.equal(log[1].of.destinations.claimant.note.payment_address_hex, repeat(6, 1584));
  assert.equal(log[1].of.destinations.refund.account.signer_pubkey_hex, publicKey);
  await api.settlement(escrow);
  assert.deepEqual(log[2], { venue: "polytope_settle", escrow_hex: escrow });
  const plan = { escrow, accounts: [{ lamports: "54" }] };
  assert.throws(() => api.settle(plan, []), /receipt/);
  await api.settle(plan, [{ publicKey, signature }]);
  assert.deepEqual(log[3], { act: "claims", of: { do: "polytope_settle", escrow_hex: escrow,
    receipts: [{ signer_pubkey_hex: publicKey, signature_hex: signature }] } });
});

function publicGauge() {
  const venue = {
    address: repeat(7), lastSlot: "12", base: "7", lotSize: "100", quote: "0", reward: "7",
    dreggAsset: "7", lockedDregg: "9007199254740993", lockedReward: "9007199254740993", totalShares: "10",
    feePerShareQ62: String(2n * Q62), rewardPerShareQ62: String(Q62), reward_per_share_x64: String(Q62 * 4n),
  };
  return {
    venue, slot: "14", quoteSlot: "15", epoch: "3", epochSlots: "5", rewardPerShareQ62: String(Q62 * 3n),
    reward_per_share_x64: String(Q62 * 12n), feePot: "20", rewardPot: "30", endowment: "60", spent: "20",
    epochCap: "90", reserveFloor: "10", room: "50", target: "20", liquidityPerSlot: "5",
    proverPerWeight: "1", proverPot: "3", keeperCap: "7", keeperPot: "10", compileBps: "300", keeperBps: "500",
    cohorts: [{ epoch: "2", shares: "10", asset: "42", feeStartQ62: "0", rewardStartQ62: String(Q62 / 2n) }],
    feeds: [{ source: { kind: "EVM", chain: "8453", account: repeat(5, 20) }, block: "9007199254740992",
      clock: "7", stale: "8", grace: "2", perSlot: "10", cap: "55", slotsPerBlock: "2",
      fullRefresh: "50", finalizedTip: "9007199254740993", claimable: "15" }],
    position: null, relayer: null,
  };
}

test("both public mounts discover spline, ladder, cover and venue and quote via the read-only route", async t => {
  const { venue } = publicGauge();
  const curve = { degree: 1, knots: ["0", "0", "3", "3"], step: "1" };
  const of = { ...terms, shape: { curve }, address: repeat(9) };
  const { samples } = dealerGrid(of);
  const dealer = { keyless: true, pricesQ62: [String(Q62 / 2n), String(Q62 / 2n)],
    nurbsDensity: samples.map(s => ({ x: String(s.x), basisQ62: s.basis.map(String), densityQ62: String(Q62 / 2n) })) };
  const markets = { slot: "14", claims: [{ of, dealer }], autopoieticVenues: [venue],
    darkLadder: { backed: true, bins: [{ price: "20", filledLots: "2", openLots: "3", totalLots: "5" }] },
    polytopeCovers: [{ settled: false, posted: "30", lockedLamports: "30" }] };
  const mounts = [];
  t.mock.method(globalThis, "fetch", async (url, init) => {
    const path = new URL(url).pathname;
    mounts.push(path);
    if (path.endsWith("/markets")) return Response.json({ ok: markets });
    assert.ok(path.endsWith("/markets/quote"));
    assert.equal(init.method, "POST");
    assert.equal(init.credentials, "omit");
    const g = publicGauge();
    if (init.body.includes('"position"')) {
      assert.equal(init.body, '{"venue":"autopoietic_venue","address":"' + venue.address +
        '","position":{"epoch":2,"shares":3},"tip":{"feed":0,"block":9007199254740993}}');
      g.position = { epoch: "2", shares: "3", unlocked: true, baseLots: "2", quote: "20", fees: "6", patronage: "7",
        claimableFees: "6", claimableReward: "7", claims: [] };
      g.relayer = { feed: 0, block: "9007199254740993", amount: "15" };
    }
    return Response.json({ ok: g });
  });
  for (const prefix of ["/node", "/play/node"]) {
    const api = new MarketClient(new Node("https://localhost" + prefix));
    const m = await api.markets();
    const claim = m.claims[0];
    assert.deepEqual(dealerGrid(claim.of).samples.map(s => s.basis), claim.dealer.nurbsDensity.map(d => d.basisQ62.map(BigInt)));
    const [bin] = m.darkLadder.bins;
    assert.equal(BigInt(bin.filledLots) + BigInt(bin.openLots), BigInt(bin.totalLots));
    assert.equal(m.polytopeCovers[0].lockedLamports, "30");
    const g = await api.gauge(m.autopoieticVenues[0].address);
    assert.equal(g.venue.lockedDregg, "9007199254740993");
    assert.equal(g.feeds[0].claimable, "15");
    const out = await api.gauge(g.venue.address, { position: { epoch: 2n, shares: 3n }, tip: { feed: 0, block: 9007199254740993n } });
    assert.deepEqual([out.position.claimableReward, out.position.claimableFees, out.relayer.amount], ["7", "6", "15"]);
    assert.deepEqual(mounts.splice(0), [prefix + "/markets", prefix + "/markets/quote", prefix + "/markets/quote"]);
  }
});

test("the gauge rejects rounded numbers, wrong cohorts, stale tips and incorrect epoch or Q62 arithmetic", async () => {
  const node = new Node("https://localhost"), api = new MarketClient(node), { address } = publicGauge().venue;
  for (const corrupt of [
    g => g.venue.address = repeat(8), g => g.venue.lockedDregg = 100, g => g.epoch = "2",
    g => g.reward_per_share_x64 = "3", g => g.cohorts[0].shares = "9", g => g.cohorts[0].epoch = "4",
    g => g.feeds[0].claimable = "50", g => g.feeds[0].finalizedTip = g.feeds[0].block, g => g.room = "70",
  ]) {
    node.marketQuote = async () => { const g = publicGauge(); corrupt(g); return g; };
    await assert.rejects(api.gauge(address));
  }
  node.marketQuote = async () => publicGauge();
  await assert.rejects(api.gauge(address, { tip: { feed: 0, block: 12n } }));
  await assert.rejects(api.gauge(address, { position: { epoch: 2n, shares: 3n } }));
  await assert.rejects(api.gauge(address, { position: { epoch: 2n, shares: 0n } }));
});

test("Q62 dealer prices use all forecast and loan rows and admit 64 legs", () => {
  assert.equal(densityQ62([Q62/2n,Q62/2n], [1n,1n]), 1n);
  const grid = shape => dealerGrid({ ...terms, q: "8", shape });
  const f = grid({ forecast: { cells: 1, width: "4", degree: 1 } });
  assert.equal(f.states.length, 6);
  assert.deepEqual(f.states[1], [3n * Q62 / 4n, Q62 / 4n]);
  const loan = grid({ loan: { unit: "1", owed: ["6"] } });
  assert.deepEqual(loan.states.map(r => r[0]), [8n,6n,3n,2n,1n,4n].map(x => x * Q62 / 8n));
  const wide = { ...terms, legs: Array(64).fill("leg"), shape: { ranges: { cuts: Array.from({length:63}, (_,i) => String(i+1)) } } };
  assert.equal(dealerGrid(wide).states[63][63], Q62);
  assert.throws(() => dealerGrid({ ...wide, legs: Array(65).fill("leg") }));
});

test("AutopoieticVenue dependency stream wire builders and unilateral PolytopeMargin settlement match runtime codecs", async () => {
  const words64 = (...xs) => cat(...xs.map(le));
  const key = cat(words64(5, 1, 0, 7), u32(1), words64(10, 12, 18), bytes(0, 1), words64(500, 125, 20, 100, 5, 20, 5),
    u32(1), bytes(2, 1), le(8453), bytes(1, 52), words64(2, 10, 55, 2, 100), bytes(0, 210), le(1), bytes(0, 16));
  const state = cat(words64(0, 0, 0, 0), bytes(0, 1), u32(1), le(2), bytes(0, 16), bytes(0, 16), le(10),
    le(2n * Q62), le(0), le(Q62), le(0),
    words64(20, 30, 60, 0, 3, 10, 3, 20, 12, 12),
    u32(1), words64(100, 7), bytes(1), u32(0), u32(0), bytes(7, 1));
  const g = { ...publicGauge(), opening: hex(cat(blob(key), state)), relayer: { feed: 0, block: "9007199254740993", amount: "15" } };
  g.venue.base = "5"; g.venue.lotSize = "1"; g.venue.reward = "7";
  const open = liveOpening(g);
  const tick = tickGaugeOrder(g, open);
  assert.equal(tick.cash, 0n);
  assert.equal(tick.changes.length, 0);
  assert.ok(String(tick.action.leg_hex).endsWith("07"));
  const endow = endowOrder(g, open, 500n);
  assert.equal(endow.cash, 0n);
  assert.deepEqual(endow.token, { asset: "7", amount: -500n });
  assert.ok(String(endow.action.leg_hex).endsWith("00" + hex(le(500))));
  const rel = relayerBountyOrder(g, open, 0, 9007199254740993n, "deadbeef");
  assert.deepEqual(rel.token, { asset: "7", amount: 15n });
  assert.ok(String(rel.action.leg_hex).endsWith("05" + hex(le(0)) + hex(le(9007199254740993n)) + "deadbeef"));
  const prize = venuePrizeAction(open, "aa", "bb", "cc", repeat(9), repeat(8));
  assert.equal(prize.act, "claims");
  assert.equal(prize.of.do, "venue_prize");
  assert.ok(prize.of.leg_hex.endsWith(repeat(9) + repeat(8) + "00"));

  // Deterministic PolytopeEscrow address & unilateral half vs full closed commitments.
  const e1 = polytopeEscrow({
    owner: repeat(1), markets: [repeat(2), repeat(3)], posted: 100n, separableCollateral: 150n,
    bandsSets: 4n, certDigest: repeat(4), positionHex: repeat(5),
  });
  const e2 = polytopeEscrow({
    owner: repeat(1), markets: [repeat(2), repeat(3)], posted: 100n, separableCollateral: 150n,
    bandsSets: 4n, certDigest: repeat(4), positionHex: repeat(5),
  });
  assert.deepEqual(e1, e2);
  assert.equal(e1.address.length, 64);
  const halfClaim = polytopeHalfCommitment(e1.commitment, 40n, 60n, "claim");
  const halfRefund = polytopeHalfCommitment(e1.commitment, 40n, 60n, "refund");
  const closed = polytopeClosedCommitment(e1.commitment, 40n, 60n, 0n);
  assert.notEqual(halfClaim, halfRefund);
  assert.notEqual(halfClaim, closed);

  // MarketClient passes `only` on unilateral settlement & `claim_hall` quote.
  const log = [], node = new Node("https://localhost"), api = new MarketClient(node);
  node.marketQuote = node.market = async act => { log.push(JSON.parse(actionJson(act))); };
  await api.settlement(repeat(4), undefined, "claim");
  await api.settle({ escrow: repeat(4), accounts: [{ lamports: "40" }] }, [{ publicKey: repeat(3), signature: repeat(7, 64) }], undefined, "claim");
  await api.claimHall(repeat(2), [0, 1], false, 55n, 3n);
  assert.equal(log[0].only, "claim");
  assert.equal(log[1].of.only, "claim");
  assert.deepEqual(log[2], { venue: "claim_hall", address: repeat(2), basket: [0, 1], sell: false, limit: 55, lots: 3 });
});
