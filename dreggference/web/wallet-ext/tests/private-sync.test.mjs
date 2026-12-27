// SPDX-License-Identifier: AGPL-3.0-or-later
import test from "node:test";
import assert from "node:assert/strict";
import { Wallet } from "../src/wallet.ts";

test("the certified epoch selects receiving keys and a rejected private reply never reaches holdings", async t => {
  const url = n => "http://127.0.0.1:" + (13000 + n);
  const net = { name: "mirrors", sequencer: url(0), rpc: url(0), bridge: "11".repeat(32), vault: "22".repeat(32),
    instance: "33".repeat(32), chain: "44".repeat(50), anchor: "55".repeat(156), syncMirrors: [url(1),url(2),url(3)] };
  const of = { recordsWhole: true, records: [{}], leaves: [], spent: [], account: "88".repeat(32) };
  let valid = false, opened = false, reads = 0, addresses = 0;
  const core = { call(req) {
    if (req.mirrorKey) {
      assert.equal(req.mirrorKey.epoch, "37");
      if (!valid) throw new Error("unsigned epoch");
      return true;
    }
    if (req.address) {
      addresses++;
      return { address: "ab" };
    }
    opened = true;
    throw new Error("unexpected call");
  }, takeJob: () => Uint8Array.of(37) };
  const reader = async () => ({ call(req, bytes) {
    if (req.mirror) {
      assert.deepEqual(req.mirror.plan.replies, ["01","02","03"]);
      assert.deepEqual([...bytes],[37]);
      return { ok: { indices: [], suffix: "cd" }, blob: new Uint8Array(1689) };
    }
    if (req === "noteFinish") { assert.deepEqual([...bytes], [15]); throw new Error("rejected before decrypt"); }
    assert.deepEqual(req.noteRead.picks, Array(16).fill(0));
    assert.equal(bytes.length, 1689);
    return { blob: new Uint8Array([42]) };
  } });
  const wallet = new Wallet(core, { get: async key => key === "network" ? net : undefined },
    async () => undefined, async () => undefined, undefined, false, undefined, reader);
  t.mock.method(globalThis, "fetch", async (raw, init) => {
    const u = new URL(raw), i = Number(u.port) - 13000;
    if (u.pathname === "/relays") return Response.json({ok:{relays:3,worker:String(i).repeat(64)}});
    if (u.pathname === "/state") return Response.json({ok:{of}});
    if (u.pathname === "/sync/root") return Response.json({ok:{pin:"77".repeat(32),epoch:"37",seq:"41",certificate:"aa"}});
    if (i && u.pathname === `/sync/fmd/${i-1}/37`) return new Response(Uint8Array.of(i));
    if (!i && u.pathname === "/sync/vpir/37") {
      assert.equal(init.method,"POST");
      assert.deepEqual([...init.body],[42]);
      reads++;
      return new Response(Uint8Array.of(15));
    }
    throw new Error("unexpected endpoint " + raw);
  });
  await assert.rejects(wallet.receive(8n), /unsigned epoch/);
  assert.equal(addresses, 0);
  valid = true;
  assert.equal(await wallet.receive(8n), "abcd");
  await assert.rejects(wallet.holdings(of), /rejected before decrypt/);
  assert.equal(reads,1);
  assert.equal(opened,false);
});

test("two-hop onion mirrors sync notes and nullifier buckets via active vPIR with zero cleartext bucket or note queries", async t => {
  const { resetRelayCache } = await import("../src/node.ts");
  const { turboshake256 } = await import("@noble/hashes/sha3-addons.js");
  const { concat, hex, unhex } = await import("../src/wire.ts");
  const { BUCKET_ROW_BYTES } = await import("../src/bucket-history.ts");
  resetRelayCache();
  const url = n => "http://127.0.0.1:" + (14000 + n);
  const net = {
    name: "two-hop-mirrors", sequencer: url(0), rpc: url(0),
    bridge: "11".repeat(32), vault: "22".repeat(32), instance: "33".repeat(32),
    chain: "44".repeat(50), anchor: "55".repeat(156), syncMirrors: [url(1), url(2), url(3)],
  };
  const of = {
    recordsWhole: true,
    records: [{ commitment: "aa".repeat(32), leafIndex: "0", ciphertext: "11".repeat(1584), body: "22".repeat(40), sealed: null }],
    leaves: ["aa".repeat(32)], spent: [], account: "88".repeat(32),
  };
  // Build a genuine SSQBK001 row for epoch 37 with 1 spent nullifier and compute its real TurboSHAKE256 SSQBKPIN!
  const nf = "ee".repeat(32);
  const bucketRow = new Uint8Array(BUCKET_ROW_BYTES);
  bucketRow.set(new TextEncoder().encode("SSQBK001"), 0);
  const view = new DataView(bucketRow.buffer);
  view.setBigUint64(8, 37n, true);
  view.setUint32(16, 1, true);
  view.setUint32(20, 0, true);
  view.setUint16(24, 1, true);
  bucketRow.set(unhex(nf), 26);
  const le64 = n => { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, n, true); return b; };
  const pin0 = turboshake256(concat([new TextEncoder().encode("SSQBKPIN"), unhex(net.vault), le64(37n), le64(37n), le64(41n), unhex("00"), le64(1n)]), { D: 0x1f, dkLen: 32 });
  const bucketPin = hex(turboshake256(concat([new TextEncoder().encode("SSQBKROW"), pin0, bucketRow]), { D: 0x1f, dkLen: 32 }));

  let noteVpirCalls = 0, bucketVpirCalls = 0, syncBucketsCalled = 0;
  const seenPaths = [];
  const core = {
    call(req) {
      if (req.mirrorKey) return true;
      if (req.holdingsWithScope) return [[{ commitment: "aa".repeat(32), leafIndex: "0", asset: "0", amount: "100", spent: false }], "99".repeat(32)];
      if (req.bucketCursor) return "0";
      if (req.syncBuckets) {
        syncBucketsCalled++;
        assert.deepEqual(req.syncBuckets.batch.buckets, [[nf]]);
        return req.syncBuckets.holdings;
      }
      throw new Error("unexpected core call " + JSON.stringify(req));
    },
    takeJob: () => Uint8Array.of(37),
  };
  const reader = async () => {
    let pendingWidth = 0, pendingPicks = [], pendingTable = null;
    return {
      call(req, bytes) {
        if (req.mirror?.capability) {
          return { ok: null, blob: Uint8Array.of(req.mirror.capability.index, 0xee) };
        }
        if (req.mirror?.plan) {
          assert.deepEqual(req.mirror.plan.replies, ["01", "02", "03"]);
          const row = new Uint8Array(1689);
          row.fill(0x33);
          row[1689 - 25] = 0;
          return { ok: { indices: [0], suffix: "cd" }, blob: row };
        }
        if (req.noteRead) {
          pendingWidth = req.noteRead.width;
          pendingPicks = req.noteRead.picks;
          pendingTable = bytes;
          return { ok: null, blob: Uint8Array.of(pendingWidth === BUCKET_ROW_BYTES ? 0xbb : 0xaa) };
        }
        if (req === "noteFinish") {
          if (bytes[0] === 0xff) throw new Error("active bucket sketch rejected before decrypt");
          const out = new Uint8Array(pendingWidth * pendingPicks.length);
          for (let i = 0; i < pendingPicks.length; i++) {
            out.set(pendingTable.subarray(pendingPicks[i] * pendingWidth, (pendingPicks[i] + 1) * pendingWidth), i * pendingWidth);
          }
          return { ok: null, blob: out };
        }
        throw new Error("unexpected reader call " + JSON.stringify(req));
      },
    };
  };
  const wallet = new Wallet(core, { get: async key => key === "network" ? net : undefined },
    async () => undefined, async () => undefined, undefined, false, undefined, reader);
  let tamperBucket = false;
  t.mock.method(globalThis, "fetch", async (raw, init) => {
    const u = new URL(raw), i = Number(u.port) - 14000;
    seenPaths.push(u.pathname);
    if (u.pathname === "/light/notes" || u.pathname.startsWith("/pool/buckets")) {
      throw new Error("forbidden cleartext sync endpoint " + u.pathname);
    }
    if (u.pathname === "/relays") return Response.json({ ok: { relays: 2, healthy: true, worker: String(i).repeat(64) } });
    if (u.pathname === "/sync/root") return Response.json({ ok: { pin: "77".repeat(32), epoch: "37", seq: "41", certificate: "aa" } });
    if (i && u.pathname === `/sync/fmd/${i - 1}/37`) return new Response(Uint8Array.of(i));
    if (!i && u.pathname === "/sync/vpir/37") {
      assert.equal(init.method, "POST");
      noteVpirCalls++;
      return new Response(Uint8Array.of(0x11));
    }
    if (!i && u.pathname === "/sync/buckets/root") {
      return Response.json({ ok: {
        first_epoch: "37", epoch: "37", seq: "41", pin: bucketPin,
        row_width: BUCKET_ROW_BYTES, row_count: 1, offsets: [0, 1], notes_hex: "00",
        account: { escape: { self: "cc".repeat(32) }, package_hex: "dd" },
      } });
    }
    if (!i && u.pathname === "/sync/buckets/table/37") return new Response(bucketRow);
    if (!i && u.pathname === "/sync/buckets/vpir/37") {
      assert.equal(init.method, "POST");
      bucketVpirCalls++;
      return new Response(Uint8Array.of(tamperBucket ? 0xff : 0x22));
    }
    throw new Error("unexpected endpoint " + raw);
  });

  // Provision independent subkeys for 3 mirrors without leaking view/spend keys.
  const caps = await wallet.provisionMirrorKeys(3);
  assert.equal(caps.epoch, "37");
  assert.deepEqual(caps.capabilities.map(c => [...c.bytes]), [[0, 0xee], [1, 0xee], [2, 0xee]]);

  // Fake IndexedDB isn't present in bare Node test runtime; mock globalThis.indexedDB cleanly for bucket-history.
  const storeData = new Map();
  globalThis.indexedDB = {
    open: () => {
      const req = {};
      queueMicrotask(() => {
        req.result = {
          onversionchange: null,
          transaction: (_names, _mode) => {
            const tx = {
              oncomplete: null, onabort: null,
              objectStore: name => ({
                get: k => {
                  const r = {};
                  queueMicrotask(() => { r.result = storeData.get(name + ":" + JSON.stringify(k)); r.onsuccess?.(); });
                  return r;
                },
                add: (v, k) => { storeData.set(name + ":" + JSON.stringify(k), v); },
                put: (v, k) => { storeData.set(name + ":" + JSON.stringify(k), v); queueMicrotask(() => tx.oncomplete?.()); },
                getAll: () => { const r = {}; queueMicrotask(() => { r.result = []; r.onsuccess?.(); }); return r; },
              }),
              abort: () => queueMicrotask(() => tx.onabort?.()),
            };
            return tx;
          },
        };
        req.onsuccess?.();
      });
      return req;
    },
  };
  t.after(() => { delete globalThis.indexedDB; resetRelayCache(); });

  const held = await wallet.holdings(of);
  assert.equal(held.length, 1);
  assert.equal(noteVpirCalls, 1);
  assert.equal(bucketVpirCalls, 1);
  assert.equal(syncBucketsCalled, 1);
  assert.equal(seenPaths.some(p => p.startsWith("/light/notes") || p.startsWith("/pool/buckets")), false);

  // Tampered bucket vPIR reply must be rejected BEFORE reaching wallet-wasm syncBuckets!
  tamperBucket = true;
  await assert.rejects(wallet.holdings(of), /active bucket sketch rejected before decrypt/);
  assert.equal(syncBucketsCalled, 1);
});
