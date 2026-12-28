// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import { test } from "node:test";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { Desk } from "../src/module.ts";
import { Names } from "../src/names.ts";
import { Changed, Unanswered } from "../src/node.ts";
import { concat, hex, unhex } from "../src/wire.ts";

const INSTANCE = "11".repeat(32);
const ANCHOR = "22".repeat(32);
const DIR_KEY = "33".repeat(32);
const FRAME = { directory: "01".repeat(32), config: "02".repeat(32) };
const COMMITTEE = "88".repeat(50);
const OWNER_PIN = "99".repeat(32);
const ACCOUNT_HEX = "aa".repeat(32);
const SOLANA_HEX = "bb".repeat(32);
const RECEIPT = Uint8Array.of(4, 5, 6);
const OPENED = { step: "opened", pinned: true, principal: OWNER_PIN, sequence: "1", account: ACCOUNT_HEX, solana: SOLANA_HEX, payment: null };
/** What was found, without the record as the snapshot has it and the receipt. */
const said = ({ place, end, receipt, root, ...found }) => found;
// A seat's answer as it is framed: tag, seat, share, commitment and the proof's length, then a proof of that length.
const SHARE_HEAD = 8 + 2 + 8 * 256 + 32 + 4, STUB_PROOF = 300_000;

function sha256Hex(bytes) {
  return createHash("sha256").update(bytes).digest("hex");
}

function makeFixture({ badPadding = false, snapshotBytes = Uint8Array.of(1, 2, 3, 4), failSeat = -1, lyingSeat = -1, staleFirstSnap = false, staleFirstAsk = false, opened = null, walked = null } = {}) {
  const snapPin = sha256Hex(snapshotBytes);
  const net = { instance: INSTANCE, anchor: ANCHOR };
  const baseView = {
    account: { seq: 3, package_hex: "00", escape: { self: "cc".repeat(32) } },
    key_hex: DIR_KEY,
    boundFrame: FRAME,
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
        assert.equal(body[51], 2);
        assert.equal(body.length, 52 + 512 * 1024);
        assert.equal(new DataView(body.buffer, body.byteOffset).getUint32(52, true), 10);
        assert.equal(new TextDecoder().decode(body.subarray(56, 66)), "DRGBLD04ab");
        assert.ok(body.subarray(66).every(b => b === 0));
        if (seatId === failSeat) throw new Error("seat offline");
        const reply = new Uint8Array(SHARE_HEAD + STUB_PROOF);
        reply[8] = seatId;
        reply[9] = 0;
        new DataView(reply.buffer).setUint32(SHARE_HEAD - 4, STUB_PROOF, true);
        if (seatId === lyingSeat) reply[10] = 0xee; // well-framed corrupt share
        const frame = new Uint8Array(400 * 1024);
        new DataView(frame.buffer).setUint32(0, reply.length, true);
        frame.set(reply, 4);
        if (badPadding) frame[frame.length - 1] = 1;
        return frame;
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
        return { ok: null, blob: new Uint8Array() };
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
        return { ok: { step: "blind" }, blob: new TextEncoder().encode("DRGBLD04ab") };
      }
      if (req.v2 === "unblind") {
        deskSeen.push({ unblindLen: blob.length });
        const shareWidth = SHARE_HEAD + STUB_PROOF;
        for (let off = 0; off < blob.length; off += shareWidth) {
          if (blob[off + 10] === 0xee) throw new Error("The naming data does not check.");
        }
        return { ok: { step: "ready" }, blob: new Uint8Array() };
      }
      if (req.v2?.walk) {
        deskSeen.push({ walk: req.v2.walk });
        const o = opened ?? OPENED, { principal: owner, sequence, account, solana, payment } = o;
        const ok = walked ?? (o.step === "absent" ? { ended: { at: 0, why: "absent" } } : { root: owner, place: { owner, sequence, account, solana, payment }, end: null });
        return { ok: { step: "walked", ...ok }, blob: RECEIPT };
      }
      if (req.v2?.ask) {
        deskSeen.push({ ask: true });
        return { ok: { step: "query" }, blob: Uint8Array.of(7, 8) };
      }
      if (req.v2 === "finish") {
        deskSeen.push({ finish: blob });
        return {
          ok: opened ?? OPENED,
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

test("Names.find resolves a v2 GlobalHandle by a certified snapshot, one blind evaluation and one private query", async () => {
  const f = makeFixture();
  const names = new Names(async () => f.desk);
  const found = await names.find("alice", f.core, f.node, f.net);
  assert.deepEqual(said(found), {
    name: "alice",
    account: ACCOUNT_HEX,
    solana: SOLANA_HEX,
    payment: null,
    owner: OWNER_PIN,
    changes: "1",
    petname: null,
    warning: null,
  });
  assert.deepEqual([found.receipt, found.root], [{ batch: "3", bytes: RECEIPT }, OWNER_PIN]);
  assert.equal(names.names, 1);
  assert.deepEqual(f.calls.slice(0, 2), ["GET /names/v2/params", "GET /names/v2/snapshot"]);
  assert.ok(!f.calls.includes("GET /names"));
  assert.ok(names.looks.some(l => l.what === "GET /names/v2/snapshot"));
  assert.ok(names.looks.some(l => l.what === "POST /names/v2/ask/" + f.snapPin));
  // The desk has the state that the wallet's module read, and what the node says that it opens to, before it is given the snapshot.
  assert.deepEqual(f.deskSeen[0], { root: { account: DIR_KEY, state: "ff".repeat(32), instance: INSTANCE, boundFrame: FRAME } });
  assert.deepEqual([Object.keys(f.deskSeen[1].terms), f.deskSeen[1].terms.boundFrame, f.deskSeen[1].terms.v2.snapshot, [...f.deskSeen[1].blob]], [["v2", "boundFrame"], FRAME, f.snapPin, [1, 2]]);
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
  assert.equal(f2.calls.filter(c => c === "GET /names/v2/params").length, 2);
  assert.equal(f2.deskSeen.filter(x => x.root).length, 2);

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

test("a name that nobody has is null, and a network without a directory or a certified batch is undefined", async () => {
  const f = makeFixture({ opened: { step: "absent" } });
  assert.equal(await new Names(async () => f.desk).find("nobody", f.core, f.node, f.net), null);
  // The node cannot tell it from a name that somebody has, whose lease is over, or whose record does not read.
  const there = makeFixture();
  await new Names(async () => there.desk).find("alice", there.core, there.node, there.net);
  assert.deepEqual(f.calls, there.calls);
  for (const [why, says] of [["lapsed", /lease/], ["unreadable", /does not read/]]) {
    const g = makeFixture({ walked: { ended: { at: 0, why } } });
    await assert.rejects(new Names(async () => g.desk).find("alice", g.core, g.node, g.net), says);
    assert.deepEqual(g.calls, there.calls, why);
  }
  for (const gone of ["v2", "account"]) {
    const g = makeFixture(), node = { ...g.node,
      async nameParams() { g.calls.push("GET /names/v2/params"); throw new Error("no such directory service"); },
      names: async () => ({ ...await g.node.names(), [gone]: null }) };
    assert.equal(await new Names(async () => g.desk).find("nobody", g.core, node, g.net), undefined);
    assert.deepEqual(g.calls, ["GET /names/v2/params", "GET /names"]);
    assert.deepEqual(g.deskSeen, []);
  }
});

test("the setup diagnostic cannot replace unavailable or invalid certified params", async () => {
  for (const error of [new Error("no such directory service"), new Unanswered("offline")]) {
    const f = makeFixture(), node = { ...f.node, async nameParams() { throw error; } };
    await assert.rejects(new Names(async () => f.desk).find("alice", f.core, node, f.net), e => e === error);
    assert.deepEqual(f.calls, error instanceof Unanswered ? [] : ["GET /names"]);
    assert.deepEqual(f.deskSeen, []);
  }
  const f = makeFixture(), node = { ...f.node, nameParams: async () => ({ ...await f.node.nameParams(), account: null }) };
  await assert.rejects(new Names(async () => f.desk).find("alice", f.core, node, f.net), /no certified directory/);
  assert.deepEqual(f.calls, ["GET /names/v2/params"]);
});

test("a node that says the directory is empty is asked all the same", async () => {
  const f = makeFixture();
  const node = { ...f.node, async nameParams() { const v = await f.node.nameParams(); return { ...v, v2: { ...v.v2, count: 0 } }; } };
  assert.equal((await new Names(async () => f.desk).find("alice", f.core, node, f.net)).owner, OWNER_PIN);
  assert.ok(f.calls.includes("GET /names/v2/snapshot"));
});

test("what the desk says of a record reaches whoever looked: the payment address, the edge label, the petname and the warning", async () => {
  const opened = { step: "opened", pinned: true, principal: OWNER_PIN, sequence: "4", account: null, solana: null, payment: "0a".repeat(1584), edgeLabel: "Al", petname: null, warning: "This name has another owner than when you saved it as “Mum”." };
  const f = makeFixture({ opened }), found = await new Names(async () => f.desk).find("alice", f.core, f.node, f.net);
  assert.deepEqual(said(found), { name: "alice", account: null, solana: null, payment: opened.payment, owner: OWNER_PIN, changes: "4", petname: null, warning: opened.warning, edge_label: "Al" });
  // A record that the desk opened outside of the directory is no answer.
  const loose = makeFixture({ opened: { ...opened, pinned: false } });
  await assert.rejects(new Names(async () => loose.desk).find("alice", loose.core, loose.node, loose.net), /did not verify/);
});

test("a path is walked in the snapshot: the node hears of no record, and the answer has only what the slot is of", async () => {
  const place = { owner: "77".repeat(32), sequence: "2", account: ACCOUNT_HEX, solana: SOLANA_HEX, payment: "0a" }, f = makeFixture({ walked: { root: OWNER_PIN, place, end: null } });
  const found = await new Names(async () => f.desk).find("org/team/sol", f.core, f.node, f.net);
  assert.deepEqual([found.name, found.owner, found.root, found.solana, found.account, found.payment], ["org/team", place.owner, OWNER_PIN, SOLANA_HEX, null, null]);
  assert.deepEqual(f.deskSeen.find(x => x.walk).walk, { path: ["team"], slot: "sol", batch: "3", opening: "cc".repeat(31) });
  assert.ok(!f.calls.some(c => c.includes("/ask/")), String(f.calls));
  const gone = makeFixture({ walked: { ended: { at: 1, why: "noMount" } } });
  await assert.rejects(new Names(async () => gone.desk).find("org/team", gone.core, gone.node, gone.net), /@org has nobody at “team”/);
});

test("the reply for one name has to be the record that the snapshot has", async () => {
  for (const other of [{ owner: "77".repeat(32) }, { sequence: "2" }]) {
    const place = { owner: OWNER_PIN, sequence: "1", account: null, solana: null, payment: null, ...other }, f = makeFixture({ walked: { root: OWNER_PIN, place, end: null } });
    await assert.rejects(new Names(async () => f.desk).find("alice", f.core, f.node, f.net), /did not verify/);
  }
});

// The same against the module itself, where it is built.
const REAL_NAMES_WASM = process.env.NAMES_WASM || new URL("../../src/wasm/names.wasm", import.meta.url).pathname;
const LEDGER_ACCOUNT = "4d31eb9d0dbbea411c311516931e448905900b969064bf201eb8258d56f7f12d";
const NO_GPU = Object.fromEntries(["code_and_tree", "multiply", "factor", "grind"].map(k => [k, () => { throw new Error("no GPU"); }]));
const compress32 = (a, b) => turboshake256(concat([a, b]), { D: 0x1f, dkLen: 32 });
const chainRoots = xs => xs.reduce((acc, x) => compress32(acc, x), new Uint8Array(32));

test("names.wasm takes a directory only under the account's state, and a snapshot only after its terms", { skip: !existsSync(REAL_NAMES_WASM) && "names.wasm is not built" }, async () => {
  const wasmBytes = readFileSync(REAL_NAMES_WASM);
  const loadDesk = () => Desk.load(wasmBytes, () => ({ dregg_gpu: NO_GPU }));
  const at = Object.fromEntries(["directory", "studio", "doors", "dirAuthority", "credShape", "editPin", "gatePin", "studioPin"].map((k, i) => [k, String(i + 1).repeat(64)]));
  const authority = chainRoots([at.dirAuthority, at.credShape].map(unhex));
  const config = chainRoots([authority, ...[at.editPin, at.gatePin, at.studioPin].map(unhex)]);
  const state = hex(chainRoots([...[at.directory, at.studio, at.doors].map(unhex), config]));
  const boundFrame = { ...at, authority: hex(authority), config: hex(config), meta: "aa".repeat(32), mailRoot: "00".repeat(32), v2Chain: "bb".repeat(32), roster: "cc".repeat(32),
    liveCount: "1", nextFree: "2", metaSlot: "1", mailCount: "0", graceSlots: "50", treasury: "47".repeat(32), lamports: "1000", slots: "100" };
  const root = { account: LEDGER_ACCOUNT, state, instance: INSTANCE, boundFrame }, snapshot = Uint8Array.of(1, 2, 3);
  const begin = { v2: { begin: { instance: INSTANCE, locator: { kind: "GlobalHandle", handle: "alice" }, pin: sha256Hex(snapshot), token: "00".repeat(64), random: "33".repeat(32) } } };

  const desk = await loadDesk();
  desk.call({ root });
  assert.throws(() => desk.call(begin, snapshot), /does not check/);
  for (const other of [{ state: "00".repeat(32) }, { account: DIR_KEY }, ...["directory", "studio", "doors", "config", "authority", "dirAuthority"].map(k => ({ boundFrame: { ...boundFrame, [k]: "09".repeat(32) } }))])
    assert.throws(() => desk.call({ root: { ...root, ...other } }), /is not the ledger's/, JSON.stringify(Object.keys(other)));

  // A node whose terms are not the account's is asked for nothing more.
  const hits = [], view = { account: { package_hex: "00", escape: { self: "cc".repeat(32) } }, key_hex: LEDGER_ACCOUNT, boundFrame,
    v2: { scope: "dd".repeat(32), nextSlot: "1", toprfKeyCommit: COMMITTEE, dirStateCommit: "ee".repeat(50), snapshot: "12".repeat(32), count: 0, preimage: "00".repeat(397) } };
  const node = {
    async names() { hits.push("names"); return view; },
    async nameParams() { hits.push("params"); return { ...view, profileProver: false, params: "0102", seats: [{ id: 0, path: "/names/v2/blind-eval" }] }; },
    async octets(path) { hits.push(path); return new Uint8Array(); },
  };
  await assert.rejects(new Names(loadDesk).find("alice", { call: () => ({ commitment: state }) }, node, { instance: INSTANCE, anchor: ANCHOR }), /does not check/);
  assert.deepEqual(hits, ["params"]);
});

test("a padded lookup rejects nonzero trailing bytes before unblinding", async () => {
  const f = makeFixture({ badPadding: true });
  const names = new Names(async () => f.desk);
  await assert.rejects(names.find("alice", f.core, f.node, f.net));
  assert.ok(f.calls.includes("POST /names/v2/blind-eval"));
  assert.ok(!f.deskSeen.some(x => x.unblindLen));
});
