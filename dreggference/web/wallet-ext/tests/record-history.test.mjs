// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { test } from "node:test";
import { Node } from "../src/node.ts";
import { createWallet } from "../src/provider.ts";
import { Ledger } from "../src/ledger.ts";

test("worker carries the two boundary records and new records only, and replays on restart or divergence", async () => {
  const requests = [], reads = [];
  const wallet = createWallet({ request: async r => {
    requests.push(structuredClone(r));
    if (requests.length === 3) return null; // Worker lost the cursor.
    return ["ab".repeat(32), []];
  } });
  const records = Array.from({ length: 500 }, (_, i) => ({ commitment: String(i), body: String(i) }));
  const node = new Node("https://history.example");
  let branch = "A";
  globalThis.fetch = async url => {
    const q = new URL(url).searchParams, from = Number(q.get("records"));
    reads.push(from);
    const of = { account: "a", recordsWhole: true, leaves: records.slice(Number(q.get("leaves"))).map(r => r.commitment),
      spent: [], records: records.slice(from) };
    return Response.json({ ok: { of, recordPrefix: { skipped: branch + from, next: branch + (records.length - 2), count: records.length } } });
  };
  const sync = wallet.features["solanasquared:shielded"].syncedNotes;
  const first = (await node.state()).of;
  await sync(first);
  records.push({ commitment: "500", body: "500" });
  await sync((await node.state()).of);
  assert.equal(first.records.length, 500);
  assert.throws(() => { first.records[0].body = "edit"; });
  assert.deepEqual(requests[1].sync.from, [498, 0, 498]);
  assert.equal(requests[1].sync.prefix, "ab".repeat(32));
  await sync((await node.state()).of);
  assert.deepEqual(requests.map(r => r.of.records.length), [500, 3, 2, 501]);
  records[499].body = "other"; // First of two overlapping records, last row unchanged.
  await sync((await node.state()).of);
  assert.deepEqual(reads.slice(-2), [499, 0]);
  assert.equal(requests.at(-1).sync.prefix, null);
  branch = "B"; records[1].body = "earlier"; // Outside the overlap.
  const rebased = (await node.state()).of;
  await sync(rebased);
  assert.deepEqual(reads.slice(-2), [499, 0]);
  assert.equal(requests.at(-1).of.records[1].body, "earlier");
  await sync(structuredClone(rebased));
  assert.equal(requests.at(-1).sync, undefined, "an arbitrary caller's snapshot gets a full read");
});

test("an older worker gets a complete snapshot if it replaces a worker with a cursor", async () => {
  const calls = [];
  const wallet = createWallet({ request: async r => {
    calls.push(r.of.records.length);
    return calls.length === 1 ? ["ab".repeat(32), []] : r.of.records;
  } });
  const of = { account: "a", leaves: [], spent: [], records: [1, 2, 3, 4] };
  globalThis.fetch = async () => Response.json({ ok: { of } });
  const frame = (await new Node("https://restart.example").state()).of;
  const sync = wallet.features["solanasquared:shielded"].syncedNotes;
  await sync(frame);
  assert.deepEqual(await sync(frame), of.records);
  assert.deepEqual(calls, [4, 2, 4]);
});

test("one public standings request verifies each account and keeps results in market order", async () => {
  const calls = [], addresses = ["01", "02", "03"].map(h => h.repeat(32));
  const wallet = {
    network: async () => ({ rpc: "https://rpc.example", sequencer: "https://positions.example", anchor: "a" }),
    lists: () => ({}), account: { publicKey: "me" },
    core: { call: r => {
      if (r.signerKey || r.accountAt) return "key";
      if (r.claimsKey) { assert.deepEqual(r.claimsKey.of.records, []); return r.claimsKey.of.address; }
      if (r.verifyAccount) return { under: r.verifyAccount.account.opening };
      assert.fail("unexpected call");
    } },
    claims: async of => of.records,
  };
  globalThis.fetch = async (url, init) => {
    calls.push([new URL(url).pathname, JSON.parse(init.body)]);
    const ok = addresses.map((address, i) => ({ address, notes: { leaves: [], spent: [], records: [i] },
      account: { escape: { self: i === 1 ? "different key" : address }, owner_hex: null, package_hex: "00" } }));
    return Response.json({ ok });
  };
  const result = await new Ledger(wallet, {}).claimsInMany(addresses.map(address => ({ address })));
  assert.deepEqual(calls, [["/markets/quote", { venue: "standings", addresses }]]);
  assert.deepEqual(result.map(r => r.status), ["fulfilled", "rejected", "fulfilled"]);
  assert.deepEqual(result[2].value, [2]);
  assert.match(result[1].reason.message, /another market/);
});

test("a node without standings still serves individual market notes and openings", async () => {
  const node = new Node("https://legacy.example");
  globalThis.fetch = async (url, init) => {
    if (!init.body) return Response.json({ ok: { address: url.split("/").at(-1) } });
    const q = JSON.parse(init.body);
    return q.venue === "standings" ? Response.json({ error: "unknown variant standings" }) : Response.json({ ok: { records: [q.address] } });
  };
  assert.deepEqual(await node.standings(["a", "b"]), ["a", "b"].map(address => ({ address, account: { address }, notes: { records: [address] } })));
});
