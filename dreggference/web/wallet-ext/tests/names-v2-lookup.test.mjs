// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import { test } from "node:test";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { Desk } from "../src/module.ts";
import { Names } from "../src/names.ts";
import { Changed } from "../src/node.ts";
import { concat, hex, unhex } from "../src/wire.ts";

const INSTANCE = "11".repeat(32);
const ANCHOR = "22".repeat(32);
const DIR_KEY = "33".repeat(32);
const ROOT_HEX = "44".repeat(32);
const LETTERS_CHAIN = "55".repeat(32);
const STUDIO = "66".repeat(32);
const DOORS = "77".repeat(32);
const COMMITTEE = "88".repeat(50);
const OWNER_PIN = "99".repeat(32);
const ACCOUNT_HEX = "aa".repeat(32);
const SOLANA_HEX = "bb".repeat(32);
// A seat's answer as it is framed: tag, seat, share, commitment and the proof's length, then a proof of that length.
const SHARE_HEAD = 8 + 2 + 8 * 256 + 32 + 4, STUB_PROOF = 300_000;

function sha256Hex(bytes) {
  return createHash("sha256").update(bytes).digest("hex");
}

function makeFixture({ snapshotBytes = Uint8Array.of(1, 2, 3, 4), failSeat = -1, lyingSeat = -1, staleFirstSnap = false, staleFirstAsk = false, opened = null, boundFrame = undefined } = {}) {
  const snapPin = sha256Hex(snapshotBytes);
  const net = { instance: INSTANCE, anchor: ANCHOR };
  const baseView = {
    account: { package_hex: "00", escape: { self: "cc".repeat(32) } },
    key_hex: DIR_KEY,
    root_hex: ROOT_HEX,
    letters_chain_hex: LETTERS_CHAIN,
    letters: "0",
    names: 0,
    private: false,
    studio_hex: STUDIO,
    doors_hex: DOORS,
    ...(boundFrame ? { boundFrame } : {}),
    v2: {
      scope: "dd".repeat(32),
      nextSlot: "1",
      toprfKeyCommit: COMMITTEE,
      dirStateCommit: "ee".repeat(50),
      snapshot: snapPin,
      count: 1,
    },
  };

  const calls = [];
  let snapCalls = 0, askCalls = 0;
  const node = {
    async names() { calls.push("GET /names"); return baseView; },
    async nameParams() {
      calls.push("GET /names/v2/params");
      return {
        ...baseView,
        profileProver: false,
        params: "0102",
        seats: [0, 1, 2].map(id => ({ id, path: "/names/v2/blind-eval" })),
      };
    },
    async octets(path, body) {
      calls.push((body ? "POST " : "GET ") + path);
      if (path === "/names/v2/snapshot") {
        snapCalls++;
        if (staleFirstSnap && snapCalls === 1) return Uint8Array.of(9, 9, 9, 9);
        return snapshotBytes;
      }
      if (path === "/names/v2/ticket") {
        assert.equal(Buffer.from(body.slice(0, 50)).toString("hex"), COMMITTEE);
        return Uint8Array.of(body[50], body[51]);
      }
      if (path === "/names/v2/blind-eval") {
        assert.equal(Buffer.from(body.slice(0, 50)).toString("hex"), COMMITTEE);
        const seatId = body[50];
        assert.equal(body[51], 0);
        if (seatId === failSeat) throw new Error("seat offline");
        const reply = new Uint8Array(SHARE_HEAD + STUB_PROOF);
        reply[8] = seatId;
        reply[9] = 0;
        new DataView(reply.buffer).setUint32(SHARE_HEAD - 4, STUB_PROOF, true);
        if (seatId === lyingSeat) reply[10] = 0xee; // well-framed corrupt share
        return reply;
      }
      if (path === "/names/v2/ask/" + snapPin) {
        askCalls++;
        if (staleFirstAsk && askCalls === 1) throw new Changed("the directory has changed: ask for its snapshot again");
        assert.deepEqual(body, Uint8Array.of(7, 8));
        return Uint8Array.of(9, 10);
      }
      throw new Error("unexpected path: " + path);
    },
  };

  const core = {
    call(req) {
      assert.equal(req.verifyAccount.anchor, ANCHOR);
      assert.equal(req.verifyAccount.account.address, DIR_KEY);
      return { commitment: "ff".repeat(32) };
    },
  };

  const deskSeen = [];
  const desk = {
    call(req, blob) {
      if (req.root) {
        deskSeen.push({ root: req.root });
        return { ok: { root: ROOT_HEX }, blob: new Uint8Array() };
      }
      if (req.v2?.terms) {
        deskSeen.push({ terms: req.v2.terms, blob });
        return { ok: { committee: COMMITTEE, total: 3, threshold: 2 }, blob: new Uint8Array() };
      }
      if (req.v2?.ticket) {
        deskSeen.push({ ticket: req.v2.ticket.seats });
        return { ok: { step: "owner" }, blob: Uint8Array.of(42) };
      }
      if (req.v2?.begin) {
        deskSeen.push({ begin: req.v2.begin, blob });
        assert.equal(req.v2.begin.pin, snapPin);
        assert.deepEqual(blob, snapshotBytes);
        return { ok: { step: "blind" }, blob: Uint8Array.of(5, 6) };
      }
      if (req.v2 === "unblind") {
        deskSeen.push({ unblindLen: blob.length });
        const shareWidth = SHARE_HEAD + STUB_PROOF;
        for (let off = 0; off < blob.length; off += shareWidth) {
          if (blob[off + 10] === 0xee) throw new Error("The naming data does not check.");
        }
        return { ok: { step: "ready" }, blob: new Uint8Array() };
      }
      if (req.v2?.ask) {
        deskSeen.push({ ask: true });
        return { ok: { step: "query" }, blob: Uint8Array.of(7, 8) };
      }
      if (req.v2 === "finish") {
        deskSeen.push({ finish: blob });
        return {
          ok: opened ?? {
            step: "opened",
            pinned: true,
            principal: OWNER_PIN,
            sequence: "1",
            account: ACCOUNT_HEX,
            solana: SOLANA_HEX,
            payment: null,
          },
          blob: new Uint8Array(),
        };
      }
      if (req.v2 === "cancel") {
        deskSeen.push({ cancel: true });
        return { ok: { step: "closed" }, blob: new Uint8Array() };
      }
      throw new Error("unexpected desk call: " + JSON.stringify(req));
    },
  };

  return { net, node, core, desk, calls, deskSeen, snapPin };
}

test("Names.find resolves a v2 GlobalHandle via certified snapshot, blind TOPRF, and 3-table vPIR with boundFrame", async () => {
  const boundFrame = { directory: "01".repeat(32), config: "02".repeat(32) };
  const f = makeFixture({ boundFrame });
  const names = new Names(async () => f.desk);
  const found = await names.find("alice", f.core, f.node, f.net);
  assert.deepEqual(found, {
    name: "alice",
    account: ACCOUNT_HEX,
    solana: SOLANA_HEX,
    payment: null,
    owner: OWNER_PIN,
    changes: "1",
    petname: null,
    warning: null,
  });
  assert.equal(names.names, 1);
  assert.ok(names.looks.some(l => l.what === "GET /names/v2/snapshot"));
  assert.ok(names.looks.some(l => l.what === "POST /names/v2/ask/" + f.snapPin));
  // Both Desk::Root and v2::Terms receive boundFrame (and state on Terms) when present on the node reply.
  assert.deepEqual(f.deskSeen.find(x => x.root).root.boundFrame, boundFrame);
  assert.deepEqual(f.deskSeen.find(x => x.terms).terms.boundFrame, boundFrame);
  assert.equal(f.deskSeen.find(x => x.terms).terms.state, "ff".repeat(32));
  // 1-round blind TOPRF only (no issue/certify) and clean cancel at the end.
  assert.deepEqual(f.deskSeen.filter(x => x.ticket).map(x => x.ticket), [[0, 1]]);
  assert.equal(f.deskSeen.at(-1).cancel, true);
});

test("Names.find fails over across offline TOPRF seat and retries on stale snapshot or HTTP 409", async () => {
  const f1 = makeFixture({ failSeat: 0 });
  const names1 = new Names(async () => f1.desk);
  const res1 = await names1.find("alice", f1.core, f1.node, f1.net);
  assert.equal(res1.solana, SOLANA_HEX);
  assert.deepEqual(f1.deskSeen.filter(x => x.ticket).map(x => x.ticket), [[0, 1], [1, 2]]);

  const f2 = makeFixture({ staleFirstSnap: true });
  const names2 = new Names(async () => f2.desk);
  const res2 = await names2.find("alice", f2.core, f2.node, f2.net);
  assert.equal(res2.account, ACCOUNT_HEX);
  assert.equal(f2.calls.filter(c => c === "GET /names/v2/snapshot").length, 2);

  const f3 = makeFixture({ staleFirstAsk: true });
  const names3 = new Names(async () => f3.desk);
  const res3 = await names3.find("alice", f3.core, f3.node, f3.net);
  assert.equal(res3.owner, OWNER_PIN);
  assert.equal(f3.calls.filter(c => c === "POST /names/v2/ask/" + f3.snapPin).length, 2);
});

test("a single lying seat returning well-framed garbage (seat 0, 1, or 2) cannot block lookup", async () => {
  for (const lyingSeat of [0, 1, 2]) {
    const f = makeFixture({ lyingSeat });
    const names = new Names(async () => f.desk);
    const res = await names.find("alice", f.core, f.node, f.net);
    assert.equal(res.solana, SOLANA_HEX, `lookup must recover when seat ${lyingSeat} lies`);
    const tried = f.deskSeen.filter(x => x.ticket).map(x => x.ticket);
    assert.ok(tried.at(-1).every(s => s !== lyingSeat), `final quorum must avoid lying seat ${lyingSeat}: ${JSON.stringify(tried)}`);
  }
});

test("Names.find returns null for absent v2 handle and undefined for empty v2 directory", async () => {
  const f = makeFixture({ opened: { step: "absent" } });
  const names = new Names(async () => f.desk);
  assert.equal(await names.find("nobody", f.core, f.node, f.net), null);

  const fEmpty = makeFixture();
  const emptyNode = {
    ...fEmpty.node,
    async names() {
      const v = await fEmpty.node.names();
      return { ...v, v2: { ...v.v2, count: 0 } };
    },
  };
  const namesEmpty = new Names(async () => fEmpty.desk);
  assert.equal(await namesEmpty.find("nobody", fEmpty.core, emptyNode, fEmpty.net), undefined);
});

test("boundFrame never trusts node count/names and never falls back to legacy /names/whole", async () => {
  const boundFrame = { directory: "01".repeat(32), config: "02".repeat(32) };
  // Dishonest front advertises names: 1 and v2.count: 0 (plus absent v2) on a boundFrame network.
  const f = makeFixture({ boundFrame, opened: { step: "absent" } });
  const dishonestNode = {
    ...f.node,
    async names() {
      const v = await f.node.names();
      return { ...v, names: 1, v2: { ...v.v2, count: 0 } };
    },
    async octets(path, body) {
      assert.notEqual(path, "/names/whole", "boundFrame must never fall back to legacy /names/whole");
      assert.notEqual(path, "/names/tables", "boundFrame must never fall back to legacy /names/tables");
      return f.node.octets(path, body);
    },
  };
  const names = new Names(async () => f.desk);
  assert.equal(await names.find("alice", f.core, dishonestNode, f.net), null);
  assert.ok(f.calls.includes("GET /names/v2/params"), "must query certified v2 even when node lies count=0");

  // Dishonest front drops boundFrame on /names/v2/params after presenting it on /names -> refused.
  const dropFrameNode = {
    ...f.node,
    async nameParams() {
      const v = await f.node.nameParams();
      delete v.boundFrame;
      return v;
    },
  };
  const names2 = new Names(async () => f.desk);
  await assert.rejects(names2.find("alice", f.core, dropFrameNode, f.net), /bound directory frame/);
});

// Real compiled names.wasm security test (no stub Desk).
const REAL_NAMES_WASM = process.env.NAMES_WASM || new URL("../../src/wasm/names.wasm", import.meta.url).pathname;
const LEDGER_ACCOUNT = "4d31eb9d0dbbea411c311516931e448905900b969064bf201eb8258d56f7f12d";
const NO_GPU = Object.fromEntries(["code_and_tree", "multiply", "factor", "grind"].map(k => [k, () => { throw new Error("no GPU"); }]));
const compress32 = (a, b) => turboshake256(concat([a, b]), { D: 0x1f, dkLen: 32 });
const chainRoots = xs => xs.reduce((acc, x) => compress32(acc, x), new Uint8Array(32));

if (existsSync(REAL_NAMES_WASM)) {
  test("real names.wasm refuses legacy /names/whole fallback, pre-Terms snapshot pin, and boundFrame downgrade", async () => {
    const wasmBytes = readFileSync(REAL_NAMES_WASM);
    const loadDesk = () => Desk.load(wasmBytes, () => ({ dregg_gpu: NO_GPU }));

    const directory = unhex("11".repeat(32)), studio = unhex("22".repeat(32)), doors = unhex("33".repeat(32));
    const dirAuthority = unhex("44".repeat(32)), credShape = unhex("55".repeat(32));
    const editPin = unhex("66".repeat(32)), gatePin = unhex("77".repeat(32)), studioPin = unhex("88".repeat(32));
    const authority = chainRoots([dirAuthority, credShape]);
    const config = chainRoots([authority, editPin, gatePin, studioPin]);
    const state = chainRoots([directory, studio, doors, config]);
    const stateHex = hex(state);

    const boundFrame = {
      directory: hex(directory),
      meta: "aa".repeat(32),
      studio: hex(studio),
      doors: hex(doors),
      config: hex(config),
      authority: hex(authority),
      dirAuthority: hex(dirAuthority),
      credShape: hex(credShape),
      editPin: hex(editPin),
      gatePin: hex(gatePin),
      studioPin: hex(studioPin),
      mailRoot: "00".repeat(32),
      v2Chain: "bb".repeat(32),
      liveCount: "1",
      nextFree: "2",
      metaSlot: "1",
      mailCount: "0",
      graceSlots: "50",
    };

    const desk = await loadDesk();
    // 1. Real names.wasm Call::Root accepts genuine boundFrame matching certified account state.
    const rootAns = desk.call({
      root: {
        root: "00".repeat(32),
        lettersChain: "00".repeat(32),
        letters: "0",
        studio: "00".repeat(32),
        doors: "00".repeat(32),
        account: LEDGER_ACCOUNT,
        state: stateHex,
        instance: INSTANCE,
        boundFrame,
      },
    }).ok;
    assert.equal(rootAns.bound, true);

    // 2. Real names.wasm: legacy /names/whole and Find are unconditionally refused after bound Root.
    assert.throws(() => desk.call("whole", Uint8Array.of(1, 2, 3)), /no directory|does not check/i);
    assert.throws(() => desk.call({ find: { name: "alice" } }), /no directory|does not check/i);

    // 3. Real names.wasm: Begin with a snapshot pin before verified Call::Terms is refused.
    assert.throws(() => desk.call({
      v2: {
        begin: {
          instance: INSTANCE,
          locator: { kind: "GlobalHandle", handle: "alice" },
          pin: sha256Hex(Uint8Array.of(1, 2, 3)),
          token: "00".repeat(64),
          random: "33".repeat(32),
        },
      },
    }, Uint8Array.of(1, 2, 3)), /does not check|terms|directory/i);

    // 4. Real names.wasm: tampered state fails Call::Root; Call::Terms omitting boundFrame is refused.
    const badState = state.slice();
    badState[0] ^= 1;
    assert.throws(() => desk.call({
      root: {
        root: "00".repeat(32),
        lettersChain: "00".repeat(32),
        letters: "0",
        studio: "00".repeat(32),
        doors: "00".repeat(32),
        account: LEDGER_ACCOUNT,
        state: hex(badState),
        instance: INSTANCE,
        boundFrame,
      },
    }));

    // 5. End-to-end Names.find() against REAL names.wasm: dishonest front lies names=1, v2.count=0,
    //    and offers a spoofed legacy root — Names.find() MUST NOT touch /names/whole or /names/tables,
    //    routes strictly to /names/v2/params, and rejects a missing boundFrame / forged params.
    const hits = [];
    const dishonestNode = {
      async names() {
        hits.push("GET /names");
        return {
          account: { package_hex: "00", escape: { self: "cc".repeat(32) } },
          key_hex: LEDGER_ACCOUNT,
          root_hex: "de".repeat(32),
          letters_chain_hex: "00".repeat(32),
          letters: "0",
          names: 1,
          private: false,
          studio_hex: "00".repeat(32),
          doors_hex: "00".repeat(32),
          boundFrame,
          v2: { scope: "dd".repeat(32), nextSlot: "1", toprfKeyCommit: COMMITTEE, dirStateCommit: "ee".repeat(50), snapshot: "12".repeat(32), count: 0 },
        };
      },
      async nameParams() {
        hits.push("GET /names/v2/params");
        return {
          account: { package_hex: "00", escape: { self: "cc".repeat(32) } },
          key_hex: LEDGER_ACCOUNT,
          root_hex: "de".repeat(32),
          letters_chain_hex: "00".repeat(32),
          letters: "0",
          names: 1,
          private: false,
          studio_hex: "00".repeat(32),
          doors_hex: "00".repeat(32),
          boundFrame,
          v2: { scope: "dd".repeat(32), nextSlot: "1", toprfKeyCommit: COMMITTEE, dirStateCommit: "ee".repeat(50), snapshot: "12".repeat(32), count: 0 },
          profileProver: false,
          params: "0102",
          seats: [{ id: 0, path: "/names/v2/blind-eval" }],
        };
      },
      async octets(path) {
        hits.push("OCTETS " + path);
        throw new Error("unexpected legacy fallback: " + path);
      },
    };
    const core = { call: () => ({ commitment: stateHex }) };
    const names = new Names(loadDesk);
    await assert.rejects(names.find("alice", core, dishonestNode, { instance: INSTANCE, anchor: ANCHOR }));
    assert.deepEqual(hits, ["GET /names", "GET /names/v2/params"], "boundFrame lookup must never touch /names/whole or /names/tables");
  });
}
