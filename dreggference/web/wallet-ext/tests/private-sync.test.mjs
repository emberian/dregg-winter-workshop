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
