// SPDX-License-Identifier: AGPL-3.0-or-later
// Worker-hosted history access across worker restarts (idle expiry, prover stop, or reload).
import assert from "node:assert/strict";
import { test } from "node:test";
import { remember, tracked } from "../../src/lib/note_box_receipt.ts";
import { ClerkRpc } from "../src/clerk-rpc.ts";
import { serveClerk } from "../src/clerk-host.ts";
import { Core } from "../src/core.ts";
import { PAGE_RECORDS } from "../src/page-records.ts";

const ADDR = "3amxK1k7F7X6J7v8w9y1z2A3B4C5D6E7F8G9H1J2thUp";
const VAULT = "4e101a5e7481e1ea38fae3c51040827ceedc36eb01e411dd356b8ed6f42c59b4";
const PREFIX = `solana2/${VAULT.slice(0, 16)}/${ADDR}/`;
const STORE_KEY = "07".repeat(32);

function fakeIndexedDb() {
  const tables = new Map();
  return {
    open: () => {
      const req = {};
      queueMicrotask(() => {
        const db = {
          createObjectStore: name => { if (!tables.has(name)) tables.set(name, new Map()); },
          close: () => {},
          transaction: name => {
            if (!tables.has(name)) tables.set(name, new Map());
            const map = tables.get(name);
            const tx = {
              oncomplete: null, onerror: null, onabort: null,
              objectStore: () => ({
                get: k => {
                  const r = {};
                  queueMicrotask(() => {
                    r.result = map.get(k);
                    r.onsuccess?.();
                    queueMicrotask(() => tx.oncomplete?.());
                  });
                  return r;
                },
                put: (v, k) => { map.set(k, v); },
              }),
            };
            return tx;
          },
        };
        req.result = db;
        req.onupgradeneeded?.();
        req.onsuccess?.();
      });
      return req;
    },
  };
}

function fakeCore() {
  let open = false;
  return {
    open() { open = true; },
    lock() { open = false; },
    call(r) {
      if (!open) throw new Error("The wallet is locked.");
      if (r === "account") return { address: ADDR, publicKey: "22".repeat(32), pqPublicKey: "33".repeat(32), pqDevice: "44".repeat(32) };
      if (r === "storeKey") return STORE_KEY;
      throw new Error("unexpected core call: " + JSON.stringify(r));
    },
  };
}

function startHost(store, historyStore) {
  const { port1, port2 } = new MessageChannel();
  serveClerk({ port: port2, wasm: new ArrayBuffer(0), stopped: "test-stopped" });
  const rpc = new ClerkRpc(port1, async (method, [arg, val]) => {
    switch (method) {
      case "get": return store.get(String(arg));
      case "set": store.set(String(arg), val); return;
      case "historyGet": return historyStore.get(String(arg));
      case "historySet": historyStore.set(String(arg), val); return;
      case "expired": return;
      default: throw new Error("unexpected callback: " + method);
    }
  });
  return { rpc, close: () => { rpc.close(); port2.close(); } };
}

test("historyRead/Write reopens a browser-kept wallet after worker restart instead of throwing Unknown wallet history record", async t => {
  const origLoad = Core.load, origIdb = globalThis.indexedDB, origSetTimeout = globalThis.setTimeout;
  const timers = [];
  globalThis.setTimeout = (...args) => {
    const id = origSetTimeout(...args);
    id?.unref?.();
    timers.push(id);
    return id;
  };
  globalThis.indexedDB = fakeIndexedDb();
  Core.load = async () => fakeCore();
  t.after(() => {
    for (const id of timers) clearTimeout(id);
    globalThis.setTimeout = origSetTimeout;
    if (origIdb === undefined) delete globalThis.indexedDB; else globalThis.indexedDB = origIdb;
    Core.load = origLoad;
  });

  const store = new Map(), history = new Map();
  const seed = new Uint8Array(32).fill(9);

  // Worker 1 opens a browser-kept (v === 2) wallet and writes an in-progress swap activity record.
  const first = startHost(store, history);
  t.after(() => first.close());
  await first.rpc.call("keep", [seed]);
  const working = [{ id: "swap-1", at: 1, title: "Private swap", status: "working", detail: "" }];
  await first.rpc.call("historyWrite", [PREFIX, { name: "activity", value: working }]);
  assert.deepEqual(await first.rpc.call("historyRead", [PREFIX, { name: "activity" }]), working);
  // Exercise the recipient page's actual store calls through the worker,
  // including the exact key it chooses. A direct wallet.lists() test misses this boundary.
  const page = (worker, prefix = PREFIX) => ({
    get: name => worker.rpc.call("historyRead", [prefix, { name }]),
    set: (name, value) => worker.rpc.call("historyWrite", [prefix, { name, value }]),
  });
  const invoice = { message: "11".repeat(32), request: { name: "@orchard", nullifier: "12".repeat(32) },
    record: { commitment: "13".repeat(32) } };
  await remember(page(first), invoice);
  const sealed = history.get(PREFIX + "note-box-receipts-v1");
  assert.ok(sealed.ciphertext && !JSON.stringify(sealed).includes("@orchard"));
  first.close();

  // Worker 2 starts fresh on the same browser storage (e.g. after prover thread stop or idle expiry)
  // before any serve("connect") call. Updating "activity" must reopen the kept wallet transparently.
  const second = startHost(store, history);
  t.after(() => second.close());
  assert.deepEqual(await second.rpc.call("historyRead", [PREFIX, { name: "activity" }]), working);
  assert.deepEqual(await tracked(page(second)), [invoice]);
  await assert.rejects(remember(page(second), invoice), /Already saved/);
  await assert.rejects(tracked(page(second, PREFIX.replace(ADDR, "1".repeat(32)))), /Unknown wallet history record/);
  await assert.rejects(page(second).set("note-box-receipts-v2", []), /Unknown wallet history record/);
  const failed = [{ id: "swap-1", at: 1, title: "Private swap", status: "failed", detail: "The wallet worker has closed." }];
  await second.rpc.call("historyWrite", [PREFIX, { name: "activity", value: failed }]);
  assert.deepEqual(await second.rpc.call("historyRead", [PREFIX, { name: "activity" }]), failed);

  // Whatever the page keeps, the worker seals and opens: three-device wallets and tabs were refused here, and Frozen exit hung on it.
  for (const name of PAGE_RECORDS) {
    const value = [{ name, kept: "for " + name }];
    await page(second).set(name, value);
    assert.deepEqual(await page(second).get(name), value, name);
    const kept = history.get(PREFIX + name);
    assert.ok(kept.ciphertext && !JSON.stringify(kept).includes("for " + name), name + " is sealed");
  }
  // The book of contacts is the naming worker's, which holds it against its witness.
  await assert.rejects(page(second).get("people"), /Unknown wallet history record/);

  // Security boundary: invalid record name or wrong address still refuses with Unknown wallet history record.
  await assert.rejects(second.rpc.call("historyRead", [PREFIX, { name: "bogus" }]), /Unknown wallet history record/);
  await assert.rejects(second.rpc.call("historyRead", [`solana2/${VAULT.slice(0, 16)}/11111111111111111111111111111111/`, { name: "activity" }]), /Unknown wallet history record/);

  // A passkey-locked (v === 3) wallet on a fresh worker does not auto-open and reports locked, not unknown record.
  const lockedStore = new Map([["vault", { v: 3, kdf: "passkey", passkey: { id: "AA==", salt: "BB==" } }]]);
  const locked = startHost(lockedStore, new Map());
  t.after(() => locked.close());
  await assert.rejects(tracked(page(locked)), /The wallet is locked/);
  await assert.rejects(locked.rpc.call("historyRead", [PREFIX, { name: "activity" }]), /The wallet is locked/);
});

test("a lost reply closes both ends, rejects every pending call and never replays approval", { timeout: 3000 }, async t => {
  for (const workerFailed of [true, false]) {
    const { port1, port2 } = new MessageChannel();
    let release, entered, closed, approves = 0, resets = 0;
    const pair = new Promise(done => { closed = done; });
    const blocked = new Promise(done => { release = done; });
    const ready = new Promise(done => { entered = done; });
    const first = new ClerkRpc(port1, assert.fail, () => { resets++; });
    const second = new ClerkRpc(port2, async method => {
      if (method === "approve") { approves++; entered(); }
      return blocked;
    }, () => closed());
    t.after(() => { first.close(); second.close(); release(); });
    const pending = Promise.all([first.call("approve"), first.call("overview")].map(job =>
      assert.rejects(job, e => /could not read a message/.test(e.message) && !e.message.includes("private"))));
    await ready;
    const failed = workerFailed ? port2 : port1;
    failed.dispatchEvent(new MessageEvent("messageerror", { data: "private" }));
    await Promise.all([pending, pair]);
    release();
    await assert.rejects(first.call("approve"), /could not read a message/);
    await assert.rejects(second.call("ask"), /could not read a message/);
    assert.deepEqual([approves, resets], [1, 1]);
  }
});

test("worker, proof, and idle shutdowns preserve the first cause for the interrupted request", async () => {
  for (const [cause, reason] of [["proof", /proof worker/], ["worker", /unexpectedly/], ["idle", /inactivity/]]) {
    const { port1, port2 } = new MessageChannel();
    const rpc = new ClerkRpc(port1, assert.fail);
    const pending = assert.rejects(rpc.call("serve"), reason);
    rpc.close(cause);
    rpc.close();
    port2.close();
    await pending;
    await assert.rejects(rpc.call("ready"), reason);
  }
});
