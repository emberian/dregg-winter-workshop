// SPDX-License-Identifier: AGPL-3.0-or-later
// Exercise the signer even when a localnet cannot admit deferred orders.
// Only the transport is played. An accepted POST and a purported clearing
// are deliberately insufficient to produce a collection or claim payment.
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { join } from "node:path";
import { locks } from "node:worker_threads";
import { memoryBucketStore } from "../wallet-ext/src/bucket-history.ts";
import { Core } from "../wallet-ext/src/core.ts";
import { Ledger } from "../wallet-ext/src/ledger.ts";
import { prover } from "../wallet-ext/src/prover.ts";
import { backupOf } from "../wallet-ext/src/vault.ts";
import { Wallet } from "../wallet-ext/src/wallet.ts";
import { unhex } from "../wallet-ext/src/wire.ts";
import { checkReview } from "./flow-owner-receipt.mjs";

if (!navigator.locks) Object.defineProperty(navigator, "locks", { value: locks });
const modules = process.argv[2] ?? "src/wasm";
const bytes = await readFile(join(modules, "wallet.wasm"));
const load = () => readFile(join(modules, "prover.wasm"));
const fixture = async name => JSON.parse(await readFile(new URL("../wallet-ext/fixtures/" + name + ".json", import.meta.url), "utf8"));
const light = await fixture("light"), market = await fixture("flow");
const fill = (n, x) => Buffer.alloc(n, x).toString("hex");
const url = "http://127.0.0.1:1", net = {
  name: "Order journal", rpc: "http://127.0.0.1:2", sequencer: url, vault: light.anchor.slice(16, 80),
  bridge: fill(32, 97), chain: fill(50, 11), instance: fill(32, 10), anchor: light.anchor,
  oneTime: true, notes: true, flow: { ...market, keeper: "sequencer" },
};

async function exercise(sell) {
  const id = crypto.randomUUID(), pass = "order journal test", db = new Map(), buckets = memoryBucketStore();
  const store = { get: async k => db.get(k), set: async (k, v) => { db.set(k, v); } };
  let approvals = 0, jobs = 0, posts = 0, packet, failed;
  const open = async () => {
    const prove = prover(load, load, load, true);
    const wallet = new Wallet(await Core.load(bytes), store, async (kind, q) => {
      if (kind === "network") return true;
      assert.equal(kind, "intent");
      assert.equal(++approvals, 1);
      checkReview(q.review, sell, false);
      return q.review.shown;
    }, Object.assign(async job => {
      assert.equal(++jobs, 1);
      assert.equal(Buffer.from(job.subarray(0, 8)).toString(), "SSQFLOW2");
      return prove(job);
    }, { close: () => prove.close() }), undefined, true, undefined, undefined, buckets);
    if (db.has("vault")) await wallet.unlock(pass);
    else {
      await wallet.create(await backupOf(crypto.getRandomValues(new Uint8Array(32))), pass);
      await wallet.setNetwork(net);
    }
    return wallet;
  };
  const wallet = await open(), address = await wallet.receive(1n);
  const record = wallet.core.call({ pay: { address, note: { asset: sell ? "7" : "0", amount: sell ? "4096" : "3000000000" }, random: fill(32, 7) } });
  const of = { account: fill(32, 0xc5), asset: "7", pool: fill(32, 0xb0) + fill(18, 0), slack: ["4096", "4096"],
    floor: "1000", epochSlots: "16", exit: { verifier: fill(32, 0xe5), key: fill(32, 0xe6), tier: "1", legs: false },
    profile: "everyday80", leaves: [fill(32, 1), record.commitment], spent: [], records: [record], recordsWhole: true };
  const header = wallet.core.call({ verifyLight: { anchor: light.anchor } }, unhex(light.package));
  const state = { of, window: [], slot: "42", light: light.package, commitment: header.postState, batches: String(BigInt(header.seq) + 1n) };
  const units = 7n * 256n, terms = sell ? { sell, amount: units, least: units * 10046n }
    : { sell, amount: units * 10085n + 35001n, least: units };
  const submit = w => w.approve({ submitFlowOrder: { of, ...terms, until: 99n, receiptId: id } });
  const real = globalThis.fetch;
  globalThis.fetch = async (input, init) => {
    const u = new URL(input);
    try {
      assert.equal(u.origin, url);
      if (u.pathname === "/relays") return Response.json({ ok: { relays: 0 } });
      if (u.pathname === "/state") return Response.json({ ok: state });
      if (u.pathname === "/pool/buckets") return Response.json({ ok: { account: null, buckets: [] } });
      assert.equal(u.pathname, "/swap");
      assert.equal(++posts, 1);
      packet = JSON.parse(init.body);
      assert.ok(packet.flowAdmit && packet.flowCiphertext && !("keeperCap" in packet));
      assert.equal(packet.epochKey, market.epochKey);
      assert.equal(packet.spend.slice(192, 256), packet.payout.commitment);
      state.window.push({ intent: packet.payout.commitment, until: packet.until });
    } catch (e) { failed ??= e; throw e; }
    if (sell) throw new Error("lost seller reply");
    return Response.json({ ok: { waits: true, until: packet.until } });
  };
  try {
    const result = await submit(wallet);
    if (failed) throw failed;
    assert.ok(sell ? result.settled.unanswered : result.settled.waits);
    await wallet.lock();
    const reopened = await open();
    const receipt = await reopened.approve({ flowReceipt: { id } });
    assert.equal(receipt.intent, packet.payout.commitment);
    assert.equal(receipt.nullifier, packet.spend.slice(64, 128));
    assert.equal(receipt.until, packet.until);
    assert.deepEqual(await reopened.approve({ flowReceipt: { id: crypto.randomUUID() } }), {});
    if (sell) {
      const again = await submit(reopened);
      assert.ok(again.settled.waits);
      assert.equal(again.spend, packet.spend);
    }
    const draft = { sell, amount: String(terms.amount), least: String(terms.least) };
    await reopened.lists().set("activity", [{ id, status: "working", draft, at: Date.now(), title: "Private swap" }]);
    const ledger = new Ledger(reopened, {});
    assert.equal(await ledger.collectOrders(), 0);
    const [saved] = await ledger.activity();
    assert.equal(saved.offer.intent, receipt.intent);
    assert.equal(saved.offer.nullifier, receipt.nullifier);
    assert.equal(saved.draft, undefined);
    assert.equal(saved.status, "unconfirmed");
    state.pendingFlowSettles = [{ escrowCm: receipt.intent, tick: 50, price: "10050", size: "1", kBuy: "256", kSell: "256" }];
    state.flowPendingBase = fill(50, 1);
    assert.equal(await ledger.collectOrders(), 0);
    const rejected = (await ledger.activity()).find(e => e.title === "Collect a private swap");
    assert.equal(rejected?.status, "failed");
    assert.match(rejected.detail, /certified account opening/);
    assert.deepEqual([approvals, jobs, posts], [1, 1, 1]);
    await reopened.lock();
  } finally {
    globalThis.fetch = real;
    if (failed) throw failed;
  }
}
await exercise(false);
await exercise(true);
console.log("Both reopened wallets recovered their approved private order without another proof or POST and refused an uncertified payout.");
