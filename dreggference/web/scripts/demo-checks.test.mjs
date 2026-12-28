// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { swapId, swapAnswer } from "./swap-observer.mjs";
import { EventEmitter, once } from "node:events";
import { createServer } from "node:http";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { nextReads } from "./market-responses.mjs";
import { flowQuote, flowLimit } from "../src/flow-order.ts";
import { networkOf } from "../wallet-ext/src/wallet.ts";
import { units } from "../wallet-ext/src/wire.ts";
import { recordNode, DEMO_BUY_SOL, noteTotal, reviewPrivateBuy, localProofEnv, checkClearing, flowEvidence, observeCollection, observeSwap, proofNetwork, readyNode, failedJourneyCleanup } from "./demo-checks.mjs";

test("wallet approval matches the minimum and asset and note amounts retain base units", () => {
  const review = "Submit a shielded flow order\nGives at most\n0.005 SOL, of a shielded note\nFor at least\n1038090 base units of asset 7 where it is filled whole";
  const quote = "1.03809 tUSD 1% less";
  assert.equal(reviewPrivateBuy(review, quote, "7"), 1_038_090n);
  assert.throws(() => reviewPrivateBuy(review.replace("1038090", "1"), quote, "7"), /minimum differs/);
  assert.throws(() => reviewPrivateBuy(review, quote, "8"), /different asset/);
  const notes = ["0.01 SOL", "0.000000001 SOL", "1,000.000001 tUSD"];
  assert.equal(noteTotal(notes, "SOL"), 10_000_001n);
  assert.equal(noteTotal(notes, "tUSD"), 1_000_000_001n);
});

test("demo buyers can afford one lot at the initial proof pool price in both editors", () => {
  const ladder = { size: "4096", base: "284", step: "284" }, sol = 400_000_000_000n, usd = 90_000_000_000n;
  const quote = n => flowQuote(ladder, false, n, 0n, sol, usd);
  assert.equal(quote(4_000_000n), undefined);
  const budget = units(DEMO_BUY_SOL, 9), q = quote(budget);
  assert.equal(q.lots, 1n);
  const denom = sol * 18n;
  for (const minimum of [q.pays * 99n / 100n, (budget * usd * 16n + denom - 1n) / denom]) {
    const limit = flowLimit(ladder, false, budget, minimum);
    assert.equal(limit.lots, 1n);
    assert.ok(limit.tick >= q.tick, "buy limit must reach the current pool price");
  }
});

const input = "aa".repeat(32), escrow = "bb".repeat(32);
const receipt = { money: "cc".repeat(32), goods: "dd".repeat(32) };
const packet = {
  flowCiphertext: "01", keeperCap: "02", flowAdmit: "03", epochKey: "test",
  spend: "00".repeat(32) + input + "00".repeat(32) + escrow + "00".repeat(65),
  payout: { commitment: escrow },
};

test("a resting order, another key or a missing proof cannot count as a keeper fill", () => {
  assert.throws(() => flowEvidence(packet, { ...receipt, waits: true }, "test"), /no matching/);
  assert.throws(() => flowEvidence(packet, receipt, "wrong"), /epoch key/);
  assert.throws(() => flowEvidence({ ...packet, flowAdmit: "" }, receipt, "test"), /admission/);
  assert.throws(() => flowEvidence({ ...packet, keeperCap: undefined }, receipt, "test"), /keeper/);
  assert.throws(() => flowEvidence({ ...packet, payout: {} }, receipt, "test"), /escrow/);
});

test("owner collection must match the pending escrow and both approved commitments", () => {
  const { keeperCap, ...order } = packet;
  const pending = { pendingSelfSettle: true, escrowCm: escrow };
  const request = { escrowCm: escrow, proof: "01", moneyRecord: { commitment: receipt.money }, goodsRecord: { commitment: receipt.goods } };
  assert.deepEqual(flowEvidence(order, pending, "test", { request, payout: receipt }), { input, ...receipt });
  for (const key of ["keeperCap", "keeper_cap", "sell", "size", "limitTick", "least", "amount"]) {
    assert.throws(() => flowEvidence({ ...order, [key]: keeperCap }, pending, "test", { request, payout: receipt }), /owner order field/);
    assert.throws(() => flowEvidence(order, pending, "test", { request: { ...request, [key]: keeperCap }, payout: receipt }), /collection field/);
  }
  assert.throws(() => flowEvidence(order, pending, "test", { request, payout: { ...receipt, money: "other" } }), /collection/);
  assert.throws(() => flowEvidence(order, pending, "test", { request: { ...request, escrowCm: "other" }, payout: receipt }), /collection/);
});

// The CLI compares generated network shapes. Two keys can have matching lengths
// and still disagree, and an array can have the right type but no members.
test("the recorded proof network opens in the wallet with its own bridge, members and tickets", () => {
  const recorded = JSON.parse(readFileSync(new URL("network.json", import.meta.url), "utf8"));
  const pin = networkOf(recorded);
  assert.equal(pin.proved, true);
  assert.equal(pin.l1Proofs.room, "venues");
  assert.equal(pin.escape.direct, true);
  assert.equal(pin.escape.verifier, pin.bridge);
  assert.equal(pin.members.length, 4);
  assert.notEqual(pin.relays.first.seat, pin.relays.second.seat);
  assert.match(pin.tickets, /^[0-9a-f]{64}$/);
  assert.equal(pin.flow.keeper, pin.sequencer);
  assert.deepEqual(recorded.flow.proofWindow, { first: "0", endExclusive: "1", required: false });
  assert.deepEqual(pin.flow.proofWindow, recorded.flow.proofWindow, "the wallet pins the complete coverage declaration");
  assert.match(recorded.agentShape, /^[0-9a-f]{64}$/);
  assert.ok(recorded.agentBeacon.roots.length && recorded.agentBeacon.holders.length);

  const other = (pin.bridge[0] === "0" ? "1" : "0") + pin.bridge.slice(1);
  assert.throws(() => networkOf({ ...recorded, escape: { ...recorded.escape, verifier: other } }), /pinned bridge/);
});

const execution = { mode: "l1-zk-proof", room: "venues:" + "ab".repeat(32) };
test("live journeys require proof settlement in the sealed venues room", () => {
  const net = { vault: "test", settledBy: "proof" }, manifest = { vault_address_hex: net.vault, execution };
  const status = { settled_by: "proof" };
  proofNetwork(net, manifest, status);
  for (const other of [undefined, { ...execution, mode: "step-ledger-run" },
    ...["wallet:" + "ab".repeat(32), "venues", "venues:" + "0".repeat(64), execution.room + "0"].map(room => ({ ...execution, room }))]) {
    assert.throws(() => proofNetwork(net, { ...manifest, execution: other }, status));
  }
  assert.throws(() => proofNetwork({ ...net, settledBy: "committee" }, manifest, status));
  assert.throws(() => proofNetwork(net, { ...manifest, vault_address_hex: "other" }, status));
  assert.throws(() => proofNetwork(net, manifest, { settled_by: "committee" }));
});

const local = { DEMO_BASE: "26000", DEMO_NET_DIR: "net", DEMO_SITE: "http://localhost:26090", DEMO_NODE: "http://localhost:26090/node" };

test("failed journey waits through the last certified batch without following later work", async t => {
  const messages = [], reads = [];
  t.mock.method(globalThis, "fetch", async url => {
    reads.push(url);
    return Response.json({ ok: { settled_by: "proof", certified_seq: reads.length === 1 ? 24 : 27, l1_seq: reads.length < 3 ? 24 : 25 } });
  });
  const after = failedJourneyCleanup(local, 5_000);
  let cleanup;
  after({ after: f => { cleanup = f; }, diagnostic: m => messages.push(m) });
  assert.equal(reads.length, 0);
  await cleanup();
  assert.deepEqual(reads, Array(3).fill(local.DEMO_NODE + "/status"));
  assert.match(messages.at(-1), /settled through batch 24/);
});

test("failed journey leaves filtered and external runs alone and waits only once at a stalled L1 position", async t => {
  const messages = [], run = { after: f => f(), diagnostic: m => messages.push(m) };
  let reads = 0, next = 24, mode = "proof";
  t.mock.method(globalThis, "fetch", async () => {
    reads++;
    return Response.json({ ok: { settled_by: mode, certified_seq: 24, l1_seq: next } });
  });
  for (const change of [{ DEMO_ONLY: "name" }, { DEMO_NET_DIR: undefined }, { DEMO_NODE: "https://example.invalid/node" }, { DEMO_BASE: "25000" }])
    await failedJourneyCleanup({ ...local, ...change }, 1)(run);
  assert.equal(reads, 0);
  const after = failedJourneyCleanup(local, 1);
  await after(run);
  assert.match(messages.at(-1), /timed out/);
  assert.equal(reads, 2);
  await after(run);
  assert.equal(reads, 3);
  next = 25;
  await after(run);
  assert.equal(reads, 4);
  mode = "committee";
  await after(run);
  assert.match(messages.at(-1), /settlement mode changed/);
  assert.ok(!messages.some(m => m.startsWith("L1 settled")));
});

test("owner collection needs the pinned custody circuit in the room and the vault", () => {
  const net = { vault: "test", settledBy: "proof" }, status = { settled_by: "proof" };
  const pin = "cd".repeat(32);
  const custody = { batch_circuit: Array(32).fill(0xcd) };
  const manifest = { vault_address_hex: net.vault, execution: { ...execution, room: "custody:" + pin }, custody };
  proofNetwork(net, manifest, status, pin);
  assert.throws(() => proofNetwork(net, manifest, status));
  assert.throws(() => proofNetwork(net, { ...manifest, execution }, status, pin));
  assert.throws(() => proofNetwork(net, { ...manifest, custody: null }, status, pin));
  assert.throws(() => proofNetwork(net, { ...manifest, custody: { batch_circuit: Array(32).fill(1) } }, status, pin));
  assert.throws(() => proofNetwork(net, manifest, status, "00".repeat(32)));
});

test("only the selected request and a matching settled batch pass the gate", async t => {
  const before = { batches: "2", pool: { tokens: "1", lamports: "1" }, of: { account: "test", leaves: [], spent: [] } };
  let state = before, l1 = 1, manifest = {};
  const server = createServer((req, res) => {
    const ok = {
      "/node/network": { vault: "test", settledBy: "proof", flow: { keeper: "sequencer", epochKey: "test" } },
      "/node/manifest": { execution, vault_address_hex: "test", ...manifest }, "/node/state": state, "/node/status": { settled_by: "proof", l1_seq: l1 },
    }[req.url];
    res.end(JSON.stringify({ ok }));
  }).listen(0, "127.0.0.1");
  t.after(() => { server.close(); server.closeAllConnections(); });
  await once(server, "listening");
  const site = "http://127.0.0.1:" + server.address().port;
  // Whoever checks the proofs is named: the custody programs, or the verifier of notes beside a vault that checks its batches itself.
  await assert.rejects(readyNode(site, undefined, 1000, true), /neither custody programs nor an exit verifier/);
  manifest = { genesis_pool: { exit_verifier_hex: "00".repeat(32) } };
  await assert.rejects(readyNode(site, undefined, 1000, true), /neither custody programs nor an exit verifier/);
  manifest = { genesis_pool: { exit_verifier_hex: "ab".repeat(32) } };
  assert.equal(await readyNode(site, undefined, 2000, true), site + "/node");
  manifest = { custody: {} };
  const url = await readyNode(site, undefined, 2000, true);
  assert.equal(url, site + "/node");
  l1 = 0;
  await assert.rejects(readyNode(site, undefined, 100), /first settled batch/);
  l1 = 1;
  const context = new EventEmitter();
  const network = { vault: "07".repeat(32), flow: { epochKey: "test" } };
  const wire = Buffer.from(JSON.stringify(packet));
  const reply = { status: () => 200,
    json: async () => ({ ok: receipt, receipt: swapId(network.vault, "/swap", wire), seq: "2", state: "included" }),
    request: () => ({ url: () => url + "/swap", postDataBuffer: () => wire, postDataJSON: () => packet }) };
  const capture = observeSwap(context, url);
  context.emit("response", reply);
  context.emit("request", { method: () => "POST", url: () => site + "/swap" });
  await assert.rejects(capture(), /did not submit/);
  const next = observeSwap(context, url);
  context.emit("request", { method: () => "POST", url: () => url + "/swap", response: () => reply });
  assert.equal(await next(), reply);
  const keeper = observeSwap(context, url);
  context.emit("request", { method: () => "POST", url: () => url + "/swap/keeper", response: () => reply });
  assert.equal(await keeper(), reply);
  // An order that the wallet proves first is sent a while after the press.
  const late = observeSwap(context, url);
  setTimeout(() => context.emit("request", { method: () => "POST", url: () => url + "/swap", response: () => reply }), 300);
  await assert.rejects(observeSwap(context, url)(), /did not submit/);
  assert.equal(await late(5_000), reply);
  const check = () => checkClearing(reply, url, before, network, 100);
  state = { batches: "3", of: { spent: [input], leaves: [receipt.money, "other"] }, cleared: { seq: "2", amount: "1", filled: 2 } };
  await assert.rejects(check(), /nullifier/);
  state.of.leaves.push(receipt.goods);
  await assert.rejects(check(), /L1 to settle/);
  l1 = 3;
  await check();
  await assert.rejects(checkClearing(reply, url, state, network, 100), /replayed/);
});

test("the demo waits through arrival and a resting order without reposting the packet", async t => {
  const vault = "07".repeat(32), bytes = Buffer.from('{ "spend": "ab" }');
  const id = swapId(vault, "/swap/keeper", bytes);
  const utf8 = Buffer.from('{"until":"7","memo":"snow 雪"}');
  assert.equal(swapId("ab".repeat(32), "/swap", utf8), "dabcdd0de9f6f14d0a2aaea420cccdcd7221ba1051739980688053968da37308");
  assert.equal(swapId("ab".repeat(32), "/swap/keeper", utf8), "c8a94e522560a32cbb77df35e75533f2722404778f04eef1fe1ed2760dc7a831");
  assert.notEqual(id, swapId(vault, "/swap", bytes));
  assert.notEqual(id, swapId(vault, "/swap/keeper", Buffer.from('{"spend":"ab"}')));
  const asked = [];
  const server = createServer(async (q, r) => {
    asked.push([q.method, q.url, JSON.parse(Buffer.concat(await Array.fromAsync(q)).toString())]);
    const ok = asked.length === 1 ? { waits: true } : receipt;
    r.end(JSON.stringify({ ok, receipt: id, state: "included", seq: String(asked.length) }));
  }).listen(0, "127.0.0.1");
  t.after(() => { server.close(); server.closeAllConnections(); });
  await once(server, "listening");
  const url = "http://127.0.0.1:" + server.address().port;
  const pending = { receipt: id, state: "received" };
  const response = { status: () => 202, request: () => ({ url: () => url + "/swap/keeper", postDataBuffer: () => bytes }),
    json: async () => ({ pending }) };
  for (const bad of [{ pending, ok: receipt }, { pending: { ...pending, receipt: "ab".repeat(32) } }]) {
    await assert.rejects(swapAnswer({ ...response, json: async () => bad }, url, vault, 100), /invalid pending/);
  }
  for (const ok of [{}, { money: "01", goods: "02" }, { waits: true, met: "false" }, { pendingSelfSettle: true, escrowCm: "ab" }]) {
    const bad = { ...response, status: () => 200, json: async () => ({ receipt: id, state: "included", seq: "2", ok }) };
    await assert.rejects(swapAnswer(bad, url, vault, 100), /exact order/);
  }
  const answer = await swapAnswer(response, url, vault, 5000, true);
  assert.deepEqual(answer.ok, receipt);
  assert.equal(answer.seq, "2");
  assert.deepEqual(asked, Array(2).fill(["POST", "/swap/status", { receipt: id }]));
});

test("a 503 reading the next batch needs a later successful read of that URL", () => {
  const next = nextReads(), url = "http://localhost/node/next";
  const answer = (code, method = "GET", at = url) => next.response({
    request: () => ({ method: () => method }), url: () => at, status: () => code,
  });
  const line = { location: () => ({ url }), text: () => "Failed to load resource: the server responded with a status of 503 (Service Unavailable)" };
  assert.equal(answer(503, "POST"), false);
  assert.equal(answer(503, "GET", url + "-other"), false);
  assert.equal(answer(500), false);
  assert.equal(next.consoleLine(line), false);
  answer(200);
  assert.equal(answer(503), true);
  assert.equal(next.consoleLine(line), true);
  assert.equal(next.consoleLine(line), false);
  answer(200, "POST");
  answer(200, "GET", url + "?different");
  answer(200, "GET", "http://localhost/play/node/next");
  assert.deepEqual([...next.waiting], [url]);
  answer(503);
  answer(200);
  assert.deepEqual([...next.waiting], []);
  answer(503);
  assert.deepEqual([...next.waiting], [url]);
});

test("a collection that began before the order cannot supply its receipt", async () => {
  const context = new EventEmitter(), url = "http://localhost/node";
  const request = seq => ({ method: () => "POST", url: () => url + "/flow-settle", response: async () => ({ seq }) });
  const old = request(1);
  context.emit("request", old);
  const collect = observeCollection(context, url, 100);
  context.emit("response", { url: old.url, request: () => old, seq: 1 });
  context.emit("request", request(2));
  assert.deepEqual(await collect(), { seq: 2 });
  assert.equal(context.listenerCount("request"), 0);
});

test("local proof launch uses the bundled verifier and respects an explicit pin", t => {
  const dir = mkdtempSync(join(tmpdir(), "demo-programs-"));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const vault = join(dir, "solana_squared_sbf.so"), verifier = join(dir, "dsig_solana_sbf.so"), pinned = join(dir, "other.so");
  writeFileSync(verifier, "verifier");
  assert.deepEqual(localProofEnv(vault, { FLAG: "one" }), { FLAG: "one", DSIG_SOLANA_SBF_SO: verifier });
  assert.throws(() => localProofEnv(vault, { DSIG_SOLANA_SBF_SO: pinned }), /DSIG_SOLANA_SBF_SO/);
  writeFileSync(pinned, "selected");
  assert.equal(localProofEnv(vault, { DSIG_SOLANA_SBF_SO: pinned }).DSIG_SOLANA_SBF_SO, pinned);
});

test("the recording node sees mounted and standalone requests, never the page assets", async () => {
  const origin = "http://localhost:4000", calls = [];
  let matches, reply;
  await recordNode({ routeWebSocket() {}, route(m, r) { matches = m; reply = r; } }, origin,
    (path, body) => { calls.push([path, body]); return 7; });
  const ask = url => {
    assert.ok(matches(new URL(url)));
    return reply({ request: () => ({ url: () => url, postData: () => "draft" }), fulfill: r => JSON.parse(r.body) });
  };
  for (const asset of ["/", "/assets/prover.wasm", "/node.js", "/studio/abc"]) assert.ok(!matches(new URL(origin + asset)));
  assert.deepEqual(ask(origin + "/networks"), { ok: [] });
  for (const url of [origin + "/node/submit?q=1", "http://localhost:18902/submit"]) assert.deepEqual(ask(url), { ok: 7 });
  assert.deepEqual(calls, [["/submit", "draft"], ["/submit", "draft"]]);
});
