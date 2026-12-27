// SPDX-License-Identifier: AGPL-3.0-or-later
// Zero-round-trip offline Lattice TIBE (`SSQTIBE1`) wallet tests (`0 B` added to `wallet.wasm`).
import assert from "node:assert/strict";
import { test } from "node:test";
import {
  TIBE_SEAL_JOB_TAG,
  buildTibeSealJob,
  encodeSealedPayload,
  readTibeMasterPk,
  sealOfflineOrderWithTibe,
  tibeBatchIdBytes,
  tibeBatchIdFromLane,
  tibeOrderAad,
  tibeOrderBinding,
  tibeSlotTicket,
} from "../src/tibe.ts";
import { backupOf } from "../src/vault.ts";
import { Wallet, networkOf, readNetwork } from "../src/wallet.ts";
import { hex, unhex } from "../src/wire.ts";

const h = (b, n) => b.repeat(n);
const baseNet = {
  name: "tibe-net",
  rpc: "https://rpc.example",
  sequencer: "https://node.example",
  bridge: h("11", 32),
  vault: h("22", 32),
  chain: h("33", 50),
  instance: h("44", 32),
  anchor: h("55", 156),
  solana: null,
  programs: [],
  oneTime: true,
  notes: true,
  sealers: null,
  tickets: null,
};
const sampleTibe = {
  profile: "p-r4096-n4",
  mpkHex: "01" + h("ab", 64),
  mpkDigest: h("cd", 32),
  seats: 4,
  threshold: 3,
  overheadBytes: 74_448,
  keySetBytes: 48_000,
  unbounded: true,
};

test("readNetwork and networkOf validate and preserve tibeMasterPk from /network and /manifest", () => {
  // Omitted on legacy pins: exact shape unchanged.
  const legacy = readNetwork(baseNet);
  assert.equal("tibeMasterPk" in legacy, false);

  // /network camelCase format
  const fromNet = networkOf({ ...baseNet, tibeMasterPk: sampleTibe });
  assert.deepEqual(fromNet.tibeMasterPk, sampleTibe);

  // /manifest snake_case format with seating weights
  const fromManifest = readNetwork({
    ...baseNet,
    tibe_master_pk: {
      profile: "p-r4096-n7",
      mpk_hex: "02" + h("ef", 64),
      mpk_digest_hex: h("99", 32),
      seating: { seats: [2, 1, 1, 1], threshold: 3 },
    },
  });
  assert.deepEqual(fromManifest.tibeMasterPk, {
    profile: "p-r4096-n7",
    mpkHex: "02" + h("ef", 64),
    mpkDigest: h("99", 32),
    seats: 5,
    threshold: 3,
  });

  // Invalid descriptors are strictly refused.
  for (const bad of [
    { ...sampleTibe, profile: "" },
    { ...sampleTibe, mpkHex: "abc" },
    { ...sampleTibe, mpkHex: "" },
    { ...sampleTibe, mpkDigest: h("cd", 31) },
    { ...sampleTibe, seats: 0 },
    { ...sampleTibe, threshold: 5 },
    { ...sampleTibe, threshold: 0 },
    { ...sampleTibe, unbounded: "yes" },
  ]) {
    assert.throws(() => readTibeMasterPk(bad), JSON.stringify(bad));
  }
});

test("buildTibeSealJob encodes canonical SSQTIBE1 wire framing and rejects zero seed", () => {
  const laneHex = h("31", 32) + "0000000000000000" + "0004000000000000" + "00"; // epoch=0, seq=1024, round=0
  const anchorHex = h("55", 50);
  const payerHex = h("88", 32);
  const { epoch, seq, round, idBytes } = tibeBatchIdFromLane(laneHex, anchorHex);
  assert.equal(epoch, 0n);
  assert.equal(seq, 1024n);
  assert.equal(round, 0);
  assert.equal(idBytes.length, 92);
  assert.equal(new TextDecoder().decode(idBytes.subarray(0, 12)), "ssq/c1v2/id:");

  const ticket = tibeSlotTicket(laneHex, anchorHex, payerHex);
  assert.ok((ticket & 0x8000_0000) !== 0, "slotted ticket must set SLOT_TICKETS high bit");
  const aad = tibeOrderAad(ticket, unhex(payerHex));
  assert.equal(aad.length, 36);
  const binding = tibeOrderBinding(idBytes, ticket, unhex(payerHex));
  assert.equal(binding.length, 32);

  const seed = unhex(h("77", 32));
  const pt = new TextEncoder().encode("offline order");
  const job = buildTibeSealJob({ mpk: sampleTibe, idBytes, aad, plaintext: pt, seed });
  assert.equal(new TextDecoder().decode(job.subarray(0, 8)), TIBE_SEAL_JOB_TAG);
  assert.equal(hex(job.subarray(8, 40)), sampleTibe.mpkDigest);
  assert.equal(hex(job.subarray(40, 72)), h("77", 32));

  // Verify length-prefixed framing matches TibeSealJob::from_payload.
  const view = new DataView(job.buffer, job.byteOffset, job.byteLength);
  let pos = 72;
  const fields = [];
  for (let i = 0; i < 4; i++) {
    const n = view.getUint32(pos, true);
    pos += 4;
    fields.push(job.subarray(pos, pos + n));
    pos += n;
  }
  assert.equal(pos, job.length);
  assert.equal(hex(fields[0]), sampleTibe.mpkHex);
  assert.deepEqual(fields[1], idBytes);
  assert.deepEqual(fields[2], aad);
  assert.deepEqual(fields[3], pt);

  // Zero seed refused.
  assert.throws(() => buildTibeSealJob({ mpk: sampleTibe, idBytes, aad, plaintext: pt, seed: new Uint8Array(32) }), /Zero or malformed/);

  // Canonical SSQPLD01 payload framing for sealed holds.
  const namePl = encodeSealedPayload({ name: { transaction: "deadbeef" } });
  assert.equal(new TextDecoder().decode(namePl.subarray(0, 8)), "SSQPLD01");
  assert.equal(namePl[8], 4);
  assert.equal(hex(namePl.subarray(namePl.length - 4)), "deadbeef");
});

test("Wallet prefers tibeMasterPk offline via SSQTIBE1 in 0 network round-trips and falls back cleanly on legacy manifests", async t => {
  const kept = new Map();
  let fetchCalls = 0;
  t.mock.method(globalThis, "fetch", async url => {
    fetchCalls++;
    if (String(url).includes("/ggm/ticket")) {
      return Response.json({
        ok: {
          ticket: 7,
          lease: { owner: h("ab", 32) },
          columns: [],
          slab: { epoch: "0", slab: 0 },
        },
      });
    }
    throw new Error("unexpected fetch: " + url);
  });

  const provedJobs = [];
  let coreCalls = 0;
  const core = {
    open() {},
    takeJob: () => undefined,
    call(r) {
      if (r === "account") return { address: "me", publicKey: h("88", 32) };
      coreCalls++;
      if (r.ticketOwner) return h("ab", 32);
      if (r.review) return { title: "", effects: [], shown: "legacy-shown", refused: null };
      if (r.authorize) return { envelope: "cafe01" };
      throw new Error("unexpected core call: " + JSON.stringify(r));
    },
  };
  const prove = async job => {
    // Capture a copy before Wallet wipes the job buffer.
    provedJobs.push(new Uint8Array(job));
    return unhex(h("be", 48));
  };

  let lastReview = null;
  const wallet = new Wallet(
    core,
    { get: async k => structuredClone(kept.get(k)), set: async (k, v) => { kept.set(k, structuredClone(v)); } },
    async (kind, details) => {
      if (kind === "intent") {
        lastReview = details.review;
        return details.review.shown;
      }
      return true;
    },
    prove,
  );
  await wallet.create(await backupOf(new Uint8Array(32).fill(1)), "correct horse battery");

  // 1. Network with tibeMasterPk (and no legacy tickets): 0 fetch() calls, 0 wallet.wasm calls, SSQTIBE1 job to prover!
  kept.set("network", { ...baseNet, tibeMasterPk: sampleTibe });
  const tibeRes = await wallet.approve({ submitSealedEnvelope: { holds: { name: { transaction: "deadbeef" } } } });
  assert.equal(fetchCalls, 0, "Lattice TIBE sealing must make 0 network round-trips");
  assert.equal(coreCalls, 0, "Lattice TIBE sealing must require 0 wallet.wasm ticket calls");
  assert.equal(tibeRes.mode, "lattice_tibe");
  assert.equal(tibeRes.envelope, h("be", 48));
  assert.equal(tibeRes.mpkDigest, sampleTibe.mpkDigest);
  assert.equal(provedJobs.length, 1);
  assert.equal(new TextDecoder().decode(provedJobs[0].subarray(0, 8)), TIBE_SEAL_JOB_TAG);
  assert.equal(hex(provedJobs[0].subarray(8, 40)), sampleTibe.mpkDigest);
  assert.match(lastReview.title, /Lattice TIBE/);

  // 2. Direct offline order sealing (`sealTibe`) works even when legacy tickets are also present: 0 fetch() calls!
  kept.set("network", { ...baseNet, tibeMasterPk: sampleTibe, tickets: h("66", 32) });
  const laneHex = h("22", 32) + "0000000000000000" + "0100000000000000" + "00";
  const orderRes = await wallet.approve({
    sealTibe: { lane: laneHex, anchor: h("55", 50), plaintext: "01020304" },
  });
  assert.equal(fetchCalls, 0, "sealTibe must make 0 GetSlotColumns / ticket round-trips");
  assert.equal(orderRes.mode, "lattice_tibe");
  assert.equal(orderRes.ciphertext, h("be", 48));
  assert.equal(orderRes.mpkDigest, sampleTibe.mpkDigest);
  assert.equal(provedJobs.length, 2);
  assert.equal(new TextDecoder().decode(provedJobs[1].subarray(0, 8)), TIBE_SEAL_JOB_TAG);

  // 3. Direct helper sealOfflineOrderWithTibe produces deterministic binding & wipes buffer.
  const helperRes = await sealOfflineOrderWithTibe(prove, sampleTibe, {
    laneHex,
    anchorHex: h("55", 50),
    payerHex: h("88", 32),
    plaintext: unhex("01020304"),
    seed: unhex(h("42", 32)),
  });
  assert.equal(hex(helperRes.ciphertext), h("be", 48));
  assert.equal(helperRes.idBytes.length, 92);
  assert.equal(helperRes.aad.length, 36);

  // 4. Legacy manifest WITHOUT tibeMasterPk falls back cleanly to /ggm/ticket + wallet.wasm.
  kept.set("network", { ...baseNet, tickets: h("66", 32) });
  const legacyRes = await wallet.approve({ submitSealedEnvelope: { holds: { name: { transaction: "deadbeef" } } } });
  assert.equal(fetchCalls, 1, "legacy manifest must fall back to /ggm/ticket");
  assert.equal(legacyRes.envelope, "cafe01");
  assert.ok(coreCalls > 0);
});

test("Wallet.connect preserves tibeMasterPk advertised by /network", async t => {
  const kept = new Map();
  const core = { open() {}, takeJob: () => undefined, call: r => r.anchor ? { instance: baseNet.vault } : { address: "me" } };
  const wallet = new Wallet(
    core,
    { get: async k => structuredClone(kept.get(k)), set: async (k, v) => { kept.set(k, structuredClone(v)); } },
    async () => true,
    async () => new Uint8Array(),
  );
  t.mock.method(globalThis, "fetch", async url => {
    if (String(url).endsWith("/network")) return Response.json({ ok: { ...baseNet, settledBy: "proof", tibeMasterPk: sampleTibe } });
    if (String(url).endsWith("/status")) return Response.json({ ok: { settled_by: "proof", l1Proved: true } });
    return new Response("not found", { status: 404 });
  });
  assert.equal(await wallet.connect("https://node.example"), true);
  const pinned = await wallet.network();
  assert.deepEqual(pinned.tibeMasterPk, sampleTibe);
  assert.equal(tibeBatchIdBytes(baseNet.vault, 0n, 42n, h("aa", 32)).length, 92);
});
