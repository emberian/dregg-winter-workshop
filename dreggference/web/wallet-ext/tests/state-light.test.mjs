// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { test } from "node:test";
import { Node, probeRelays, resetRelayCache } from "../src/node.ts";
import { unhex } from "../src/wire.ts";

test("state returns the exact light verifier input from a large snapshot or legacy hex", async t => {
  const bytes = Buffer.alloc(1_158_480);
  for (let i = 0; i < bytes.length; i++) bytes[i] = i;
  const node = new Node("https://light.example");
  let light = "base64:" + bytes.toString("base64");
  t.mock.method(globalThis, "fetch", async () => Response.json({ ok: { light, batches: "1", of: null } }));
  const snapshot = await node.state();
  assert.ok(bytes.equals(unhex(snapshot.light)));
  assert.deepEqual(snapshot, { light: bytes.toString("hex"), batches: "1", of: null });
  for (light of ["00ff", ""]) assert.equal((await node.state()).light, light);
});

test("malformed tagged evidence cannot advance the history cursor", async t => {
  const node = new Node("https://bad-light.example"), reads = [];
  const of = { account: "a", leaves: [], spent: [], records: [1, 2, 3] };
  let light;
  t.mock.method(globalThis, "fetch", async url => {
    reads.push(new URL(url).search);
    return Response.json({ ok: { light, of } });
  });
  for (light of [null, "0", "AP8=", "b64:AP8=", "base64:", "base64:AP8", "base64:AP9=", "base64:AP8==", "base64:AP8=\n", "base64:_w=="]) {
    await assert.rejects(node.state());
  }
  light = "base64:AP8=";
  assert.equal((await node.state()).light, "00ff");
  assert.ok(reads.every(query => query === ""));
  light = "00ff";
  assert.equal((await node.state()).light, "00ff");
  assert.equal(reads.at(-2), "?leaves=0&spent=0&records=2");
  assert.equal(reads.at(-1), ""); // The mismatched prefix forced a full read.
});

test("relay reads normalize the same evidence without requesting cursors", async t => {
  const node = new Node("http://127.0.0.1:9132"), reads = [];
  t.after(resetRelayCache);
  t.mock.method(globalThis, "fetch", async url => {
    const path = new URL(url).pathname;
    reads.push(path + new URL(url).search);
    return Response.json({ ok: path === "/relays" ? { relays: 2 } : {
      light: "base64:AP8=", of: { account: "a", leaves: [], spent: [], records: [] },
    } });
  });
  await probeRelays(node.url);
  for (let i = 0; i < 2; i++) assert.equal((await node.state()).light, "00ff");
  assert.deepEqual(reads, ["/relays", "/state", "/state"]);
});

test("fetch only the pinned local batch and reject any mismatch before caching", async t => {
  const node = new Node("https://pinned.example/node"), reads = [];
  const batch = {
    seq: "12", handoffs_hex: "00", header_hex: "11".repeat(442), cert_hex: "00".repeat(12),
    availability_hex: "22".repeat(51) + "02000000abcd", data_hex: "",
  };
  const original = "00" + batch.header_hex + "000000" + "22".repeat(51) + "abcd";
  const hash = createHash("sha256").update(Buffer.from(original, "hex")).digest("hex");
  const state = { batches: "13", light: "batch:12:" + hash, of: { leaves: [], spent: [], records: [1, 2, 3] } };
  let reply;
  t.mock.method(globalThis, "fetch", async url => {
    reads.push(url);
    return Response.json({ ok: url.endsWith("/state") ? state : reply });
  });
  for (reply of [null, { ...batch, seq: "11" }, { ...batch, header_hex: "ff" }]) {
    await assert.rejects(node.state());
    assert.deepEqual(reads.splice(0), [node.url + "/state", node.url + "/light/batch/12?package=1"]);
  }
  const { availability_hex, data_hex, ...header } = batch;
  const projected = { ...header, availability_base64: Buffer.from(availability_hex, "hex").toString("base64") };
  for (reply of [header, { ...batch, ...projected }, { ...projected, seq: "11" },
      { ...projected, availability_base64: null }, { ...projected, availability_base64: projected.availability_base64 + " " },
      { ...projected, availability_base64: Buffer.from(availability_hex + "00", "hex").toString("base64") },
      { ...projected, header_hex: "ff" }, { ...projected, availability_base64: "AP8=" }]) {
    await assert.rejects(node.state());
    assert.deepEqual(reads.splice(0), [node.url + "/state", node.url + "/light/batch/12?package=1"]);
  }
  reply = batch;
  for (state.light of ["batch:11:" + hash, "batch:../elsewhere:" + hash, "batch:12:bad"]) {
    await assert.rejects(node.state());
    assert.deepEqual(reads.splice(0), [node.url + "/state"]);
  }
  state.light = "batch:12:" + hash;
  assert.equal((await node.state()).light, original);
  assert.deepEqual(reads.splice(0), [node.url + "/state", node.url + "/light/batch/12?package=1"]);
  reply = projected;
  const second = new Node("https://projected.example/node");
  assert.equal((await second.state()).light, original);
  assert.deepEqual(reads.splice(0), [second.url + "/state", second.url + "/light/batch/12?package=1"]);
  reply = batch;
  assert.deepEqual(await node.batch(12n), batch);
  assert.deepEqual(reads, [node.url + "/light/batch/12"]);
});
