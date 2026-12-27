// SPDX-License-Identifier: AGPL-3.0-or-later
// A wallet whose node is reached through relays asks nobody but the gateway: Solana's RPC would see this machine's address beside the wallet's.
import assert from "node:assert/strict";
import { createServer } from "node:http";
import test from "node:test";
import { Node, Solana, Unanswered, behindRelays, privateNodeUrl, resetRelayCache, transportStatus } from "../src/node.ts";

/** A server that answers `says(path, body)` with a status and a body, and what it was asked. */
async function serving(t, says) {
  const asked = [], s = createServer(async (q, r) => {
    const body = Buffer.concat(await Array.fromAsync(q)).toString();
    asked.push(q.url + (body && " " + JSON.parse(body).method));
    const [status, v] = says(q.url, body);
    r.writeHead(status).end(JSON.stringify(v));
  });
  await new Promise(r => s.listen(0, "127.0.0.1", r));
  const close = () => { s.close(); s.closeAllConnections(); };
  t.after(close);
  return { url: "http://127.0.0.1:" + s.address().port, asked, close };
}
const rpc = t => serving(t, () => [200, { result: { value: 1 } }]);

test("behind a gateway every call of Solana goes by it", async t => {
  const open = await rpc(t), gateway = await serving(t, path => path === "/relays" ? [200, { ok: { relays: 2 } }] : [200, { result: { value: 7 } }]);
  const l = new Solana(open.url, gateway.url);
  assert.equal(await l.balance("me"), 7n);
  assert.deepEqual(await l.genesis(true), { value: 7 });
  assert.deepEqual(gateway.asked, ["/relays", "/solana getBalance", "/solana getGenesisHash"]);
  assert.deepEqual(open.asked, [], "the public server is asked nothing");
});

test("a node on this machine that is no gateway changes nothing", async t => {
  const open = await rpc(t), node = await serving(t, () => [404, { error: "no such thing here" }]);
  assert.equal(await new Solana(open.url, node.url).balance("me"), 1n);
  assert.deepEqual([open.asked, node.asked], [["/ getBalance"], ["/relays"]]);
});

test("a gateway that does not answer is not gone around", async t => {
  const open = await rpc(t), gateway = await serving(t, () => [200, {}]);
  gateway.close();
  await assert.rejects(new Solana(open.url, gateway.url).balance("me"), /does not answer/);
  assert.deepEqual(open.asked, []);
});

test("a node elsewhere is no gateway, and is not asked", async () => { assert.equal(await behindRelays("https://net.example/node"), false); });

test("transportStatus honestly distinguishes 2-hop onion, remote advertised relays, and local dev without relays", async t => {
  resetRelayCache();
  t.after(resetRelayCache);
  const vault = "22".repeat(32), anchor = "55".repeat(156);
  const direct = await serving(t, path => {
    if (path === "/relays") return [404, { error: "no such thing here" }];
    if (path === "/network") return [200, { ok: { vault, anchor } }];
    return [404, { error: "no such thing here" }];
  });
  const gw = await serving(t, path => {
    if (path === "/relays") return [200, { ok: { relays: 2, healthy: true, worker: "ab".repeat(32) } }];
    if (path === "/network") return [200, { ok: { vault, anchor } }];
    if (path.startsWith("/pool/buckets")) return [200, { ok: { first_epoch: "0", from: "0", epoch: "2", notes_hex: "00", buckets: [[], ["aa".repeat(32)], ["bb".repeat(32)]], account: null } }];
    if (path === "/state") return [200, { ok: { batches: "1", slot: "1", commitment: "00".repeat(32), light: "", of: null, pool: null, window: [], cleared: null } }];
    return [404, { error: "no such thing here" }];
  });
  const advertised = {
    hops: 2,
    first: { seat: 1, addr: "127.0.0.1:7001", key: "aa".repeat(64) },
    second: { seat: 2, addr: "127.0.0.1:7002", key: "bb".repeat(64) },
    door: { addr: "127.0.0.1:7003", key: "cc".repeat(64) },
    gateway: gw.url,
  };

  // Single-node local dev instance with no relays must report direct, never onion!
  assert.deepEqual(await transportStatus(direct.url, null, undefined, { vault, anchor }), { mode: "direct", advertisedHops: 0, local: true });
  // Remote HTTPS node advertising 2 relays without a local gateway must report direct with advertisedHops: 2!
  assert.deepEqual(await transportStatus("https://net.example/node", advertised), { mode: "direct", advertisedHops: 2, local: false });
  // Local node with verified loopback 2-hop gateway matching vault/anchor auto-routes through 2-hop onion!
  const active = await transportStatus(direct.url, advertised, undefined, { vault, anchor });
  assert.equal(active.mode, "onion");
  assert.equal(active.hops, 2);
  assert.equal(active.gateway, gw.url);
  assert.equal(await privateNodeUrl({ sequencer: direct.url, vault, anchor, relays: advertised }), gw.url);

  // Behind relays, Node.buckets("1") requests uniform from=0 (zero cursor leak) and slices locally to from="1"!
  const gwNode = new Node(gw.url);
  const b = await gwNode.buckets("1");
  assert.equal(b.from, "1");
  assert.equal(b.buckets.length, 2);
  await gwNode.state();
  await gwNode.state();
  assert.ok(gw.asked.includes("/pool/buckets?from=0&to=18446744073709551615"), "must query uniform from=0 behind relays");
  assert.equal(gw.asked.some(p => p.includes("from=1") || p.includes("leaves=")), false, "must never leak user cursors behind relays");
});

/** As much of IndexedDB as one store of answers takes. */
function store() {
  const kept = new Map(), later = result => { const r = { result }; queueMicrotask(() => { r.onupgradeneeded?.(); r.onsuccess?.(); }); return r; };
  const names = { put: (v, k) => later(void kept.set(k, v)), get: k => later(kept.get(k)) };
  return { open: () => later({ createObjectStore() {}, close() {}, transaction: () => ({ objectStore: () => names }) }) };
}

test("a silent node on this machine is gone around only where it said that it is no gateway", async t => {
  const had = globalThis.indexedDB, fetches = globalThis.fetch;
  t.after(() => { globalThis.indexedDB = had; globalThis.fetch = fetches; resetRelayCache(); });
  globalThis.indexedDB = store();
  let says;
  globalThis.fetch = async () => { if (!says) throw new TypeError("fetch failed"); return new Response(JSON.stringify(says)); };
  const [plain, gateway, unwell, stranger] = [1, 2, 3, 4].map(n => `http://127.0.0.1:1${n}000/node`);
  says = { error: "no such thing here" };
  assert.equal(await behindRelays(plain), false);
  says = { ok: { relays: 2 } };
  assert.equal(await behindRelays(gateway), true);
  // It was a plain node once, and a gateway that is unwell answers there now.
  says = { error: "no such thing here" };
  assert.equal(await behindRelays(unwell), false);
  resetRelayCache();
  says = { ok: { relays: 2, healthy: false } };
  await assert.rejects(behindRelays(unwell), Unanswered);
  says = undefined;
  resetRelayCache();
  assert.equal(await behindRelays(plain), false, "it may be left alone");
  for (const node of [gateway, unwell, stranger]) await assert.rejects(behindRelays(node), Unanswered, node);
});
