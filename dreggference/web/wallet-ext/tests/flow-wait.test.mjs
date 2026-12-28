// SPDX-License-Identifier: AGPL-3.0-or-later
// Condition 1 of the K=3 private-order crowd rule:
// - No silent fallback when a quiet batch waits (even past wait timeout or expiry).
// - Wallet reports exact non-public vs public standing-maker window counts.
// - Owner explicitly chooses wait on, trade now (bound into signed order), or take it back.
import assert from "node:assert/strict";
import { createServer } from "node:http";
import { test } from "node:test";
import { FLOW_WAIT_ASK_MS, LEAST_PRIVATE_ORDERS, Ledger } from "../src/ledger.ts";
import { Names } from "../src/names.ts";

const h = (n, b = "11") => b.repeat(n);
const ANA = h(32, "aa");
const BASE58 = "LbUiWL3xVV8hTFYBVdbTNrpDo41NKS6o3LHHuDzjfcY";

async function flowHarness(t, opts = {}) {
  const state = {
    batches: "1",
    slot: "10",
    commitment: h(50, "22"),
    light: h(128, "33"),
    of: {
      account: h(32, "44"),
      asset: "7",
      pool: h(32, "55"),
      spent: [],
      leaves: [],
      records: [],
      proofMode: "l1_proof",
      exit: { legs: false },
    },
    pool: { lamports: "1000000000", tokens: "1000000000", proofMode: "l1_proof" },
    window: opts.window ?? [],
    openedNotes: [],
    pendingFlowSettles: [],
    cleared: null,
  };
  const posted = [];
  const server = createServer((req, res) => {
    const chunks = [];
    req.on("data", c => chunks.push(c));
    req.on("end", () => {
      const url = new URL(req.url, "http://127.0.0.1");
      if (url.pathname === "/state") {
        res.writeHead(200, { "content-type": "application/json" });
        return res.end(JSON.stringify({ ok: state }));
      }
      if (url.pathname === "/status") {
        res.writeHead(200, { "content-type": "application/json" });
        return res.end(JSON.stringify({ ok: { l1_seq: 1, vault: { seq: 1 } } }));
      }
      if (url.pathname.startsWith("/light/account/")) {
        res.writeHead(200, { "content-type": "application/json" });
        return res.end(JSON.stringify({ ok: null }));
      }
      if (url.pathname === "/renew") {
        posted.push({ path: "/renew", body: JSON.parse(Buffer.concat(chunks).toString()) });
        res.writeHead(200, { "content-type": "application/json" });
        return res.end(JSON.stringify({ ok: { seq: "2" } }));
      }
      if (url.pathname === "/rpc") {
        res.writeHead(200, { "content-type": "application/json" });
        return res.end(JSON.stringify({ jsonrpc: "2.0", id: 1, result: { context: {}, value: 0 } }));
      }
      res.writeHead(404, { "content-type": "application/json" });
      res.end(JSON.stringify({ error: "no such thing here" }));
    });
  });
  await new Promise(r => server.listen(0, "127.0.0.1", r));
  t.after(() => server.close());
  const baseUrl = `http://127.0.0.1:${server.address().port}`;
  const lists = new Map();
  const approved = [];
  const askedWait = [];
  let waitChoice = opts.waitChoice ?? null;
  let seqNum = 0;

  const party = {
    core: {
      call(req) {
        if (req.verifyLight || req.light) return { seq: "0", postState: state.commitment, signers: 4, soundnessBits: 128 };
        if (req.signerKey) return h(32, "bc");
        if (req.accountAt) return ANA;
        if (req.places) return { vault: BASE58, records: [BASE58] };
        if (req.exits) return [];
        throw new Error("unexpected core.call: " + JSON.stringify(req));
      },
    },
    lists: () => ({
      get: async k => lists.get(k),
      set: async (k, v) => { lists.set(k, v); },
    }),
    account: { address: BASE58, publicKey: h(32, "bb") },
    network: async () => ({
      name: "test-net",
      sequencer: baseUrl,
      rpc: baseUrl + "/rpc",
      vault: h(32, "77"),
      anchor: h(32, "88"),
      oneTime: false,
      notes: true,
      proved: true,
      flow: { keeper: baseUrl, epochKey: h(64, "99"), base: "1000", step: "10", size: "1" },
    }),
    pins: async () => ({}),
    askFlowWait: async details => {
      askedWait.push(details);
      return waitChoice;
    },
    approve: async req => {
      if (req.flowReceipt) return {};
      approved.push(req);
      if (req.submitFlowOrder) {
        seqNum += 1;
        const escrow = h(32, seqNum === 1 ? "c1" : "c2");
        const nf = h(32, "d1");
        const spend = h(96, "00") + escrow + h(32, "00");
        return {
          spend,
          nullifier: nf,
          until: String(req.submitFlowOrder.until),
          clearingFee: "5000",
          settled: opts.result ?? { waits: true },
        };
      }
      if (req.shieldedRenew) {
        return { spend: h(64, "e1"), payout: { commitment: h(32, "e2") }, change: { commitment: h(32, "e3") } };
      }
      throw new Error("unexpected approve: " + JSON.stringify(req));
    },
    holdings: async () => [],
    claims: async () => [],
    oneTimeKey: async () => h(32, "f1"),
    holdsKey: async () => true,
    madeOneTime: async () => {},
    receive: async () => h(32, "f2"),
    pieces: async () => [],
  };
  const ledger = new Ledger(party, new Names(async () => { throw new Error("no names"); }));
  return { state, lists, approved, askedWait, posted, ledger, setWaitChoice: c => { waitChoice = c; } };
}

test("Activity keeps the offer and distinguishes no-trade reports without asserting a credit", async t => {
  for (const [flag, reason] of [["rolledBack", /rolled back.*settled notes/], ["withdrawn", /renewal withdrew.*replacement note/]]) {
    const result = { waits: false, met: false, [flag]: true };
    const { ledger, approved, posted } = await flowHarness(t, { result });
    const first = await ledger.swap(false, 1_000_000n, 100n);
    const entry = (await ledger.activity()).find(e => e.id === first.id);
    assert.match(entry.detail, reason);
    assert.deepEqual([entry.status, entry.seq, entry.moved], ["unconfirmed", undefined, undefined]);
    assert.equal(entry.offer.intent, h(32, "c1"));
    assert.equal(approved.length, 1);
    assert.equal(posted.length, 0);
  }
});

test("waiting private order counts non-public vs standing maker, never falls back silently, and honors owner choice", async t => {
  const escrow1 = h(32, "c1");
  const makerEscrow = h(32, "a0");
  const { state, lists, approved, askedWait, posted, ledger, setWaitChoice } = await flowHarness(t, {
    window: [
      { intent: makerEscrow, until: "5000", crowd: "public_maker" },
      { intent: escrow1, until: "1510" },
    ],
  });

  // 1. Place default private order (K = 3 non-public, standing maker not counted).
  const first = await ledger.swap(false, 1_000_000n, 100n);
  assert.equal(first.status, "done");
  assert.equal(approved.length, 1);
  assert.equal(approved[0].submitFlowOrder.tradeNow, undefined, "default order must not set tradeNow");

  // While wait timer has not run out, order reports live counts and waited=undefined (zero silent fallback).
  const early = await ledger.overview();
  assert.equal(early.waiting.length, 1);
  assert.equal(early.waiting[0].windowTotal, 2);
  assert.equal(early.waiting[0].windowNonPublic, 1, "standing maker must not count toward non-public orders");
  assert.equal(early.waiting[0].windowPublicMaker, 1);
  assert.equal(early.waiting[0].waited, undefined);
  assert.equal(approved.length, 1, "no silent fallback while waiting");

  // 2. Expire the local wait timer: overview MUST mark waited=true and STILL perform ZERO silent fallback.
  const act = lists.get("activity");
  act[0].offer.waitUntilMs = Date.now() - 1_000;
  lists.set("activity", act);
  const expired = await ledger.overview();
  assert.equal(expired.waiting.length, 1);
  assert.equal(expired.waiting[0].waited, true);
  assert.equal(expired.waiting[0].windowNonPublic, 1);
  assert.equal(expired.waiting[0].windowPublicMaker, 1);
  assert.equal(approved.length, 1, "expiring wait must never silently submit tradeNow");

  // 3a. Owner chooses "wait": extends wait timer with ZERO spend/network call.
  setWaitChoice("wait");
  await ledger.decideWaitingFlow(first.id);
  assert.equal(askedWait.length, 1);
  assert.deepEqual(askedWait[0], { nonPublic: 1, publicMaker: 1, needed: LEAST_PRIVATE_ORDERS, expired: false });
  assert.equal(approved.length, 1, "choosing wait must not sign a new order");
  const afterWait = await ledger.overview();
  assert.equal(afterWait.waiting[0].waited, undefined);
  assert.ok(lists.get("activity")[0].offer.waitUntilMs > Date.now() + FLOW_WAIT_ASK_MS - 5_000);

  // 3b. Expire wait again; owner chooses "trade_now": signs replacement order on the SAME note with strictly later until and tradeNow=true.
  lists.get("activity")[0].offer.waitUntilMs = Date.now() - 1_000;
  setWaitChoice("trade_now");
  const replaced = await ledger.decideWaitingFlow(first.id);
  assert.equal(replaced.status, "done");
  assert.equal(approved.length, 2);
  const req2 = approved[1].submitFlowOrder;
  assert.equal(req2.tradeNow, true, "owner-chosen trade_now must be passed to wallet signing");
  assert.ok(BigInt(req2.until) > BigInt(first.offer.until), "replacement must have strictly later until");
  assert.ok(!req2.avoid.includes(first.offer.nullifier), "replacement must reuse the same note, not avoid it");
  assert.equal(lists.get("activity").find(e => e.id === first.id).offer.gone, true, "old resting offer is marked superseded");

  // 3c. Owner chooses "take_back" on a waiting order: calls POST /renew cleanly.
  const freshWait = await ledger.swap(false, 1_000_000n, 100n);
  state.window.push({ intent: freshWait.offer.intent, until: freshWait.offer.until });
  setWaitChoice("take_back");
  await ledger.decideWaitingFlow(freshWait.id);
  assert.equal(posted.length, 1);
  assert.equal(posted[0].path, "/renew");
  assert.deepEqual([posted[0].body.kept, posted[0].body.rest], [{ commitment: h(32, "e2") }, { commitment: h(32, "e3") }]);
});
