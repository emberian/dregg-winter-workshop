// SPDX-License-Identifier: AGPL-3.0-or-later
// What the wallet can still name after an answer was lost or a page was closed. A node and Solana are played. `node --test wallet-ext/tests/`
import assert from "node:assert/strict";
import { test } from "node:test";
import { Ledger, assertVenueProofMode, kept, latestOrder, stillIn, inItsBatch, atItsNonce, named, namedV2, venueMode } from "../src/ledger.ts";
import { venueBatch } from "./venue-batch.mjs";
import { journalBook } from "./shared-book.mjs";
import { Wallet } from "../src/wallet.ts";
import { backupOf } from "../src/vault.ts";
import { polytopeClosedCommitment, polytopeEscrow, polytopeHalfCommitment } from "../src/polytope.ts";
import { Names } from "../src/names.ts";
import { registrationUpload } from "../src/custody.ts";
import { Pieces } from "../src/pieces.ts";
import { Node, Solana } from "../src/node.ts";
import { base58 as address58 } from "../src/wire.ts";

const h = n => "11".repeat(n), ME = "22".repeat(32), HERE = "33".repeat(32), PAID = "05".repeat(32);
const network = { name: "Test", rpc: "http://127.0.0.1:1", sequencer: "http://127.0.0.1:2", bridge: h(32), vault: h(32), chain: h(50), instance: h(32), anchor: h(156), solana: h(50), programs: [], oneTime: true, notes: false };
const base58 = "LbUiWL3xVV8hTFYBVdbTNrpDo41NKS6o3LHHuDzjfcY";      // PAID, as people write it

/** A wallet with a list of its own, before a node of `net.batches` batches, each with the exits of `net.exits`. While `net.down`, the node answers nothing. */
function played(net, list = []) {
  const store = new Map([["activity", list]]);
  const core = { call(r, proof) {
    if (r.verifyBatch && net.venueFill) return { seq: String(proof[0]) };
    if (r.signerKey) return h(50);
    if (r.accountAt) return HERE;
    if (r.verifyLight) return { seq: String(net.batches - 1), postState: "s", signers: 3, soundnessBits: 80 };
    if (r.verifyAccount) return { mine: true, held: null, plain: false, nonce: "1", commitment: h(50), lamports: "9000000" };
    if (r.exits) return r.exits.of.exits.flatMap((x, index) => x.to === r.exits.to ? [index] : []);
    if (r.places) return { vault: base58, records: [base58] };
    throw new Error("not played: " + JSON.stringify(r).slice(0, 200));
  } };
  const wallet = { core, account: { address: base58, publicKey: ME }, network: async () => network, pins: async () => ({}), lists: () => ({ get: async k => structuredClone(store.get(k)), set: async (k, v) => { store.set(k, structuredClone(v)); } }),
    approve: async () => ({ signature: "aa" }), holdings: async () => [], claims: async () => [], oneTimeKey: async () => h(32) };
  globalThis.fetch = async (url, init) => {
    const { pathname, port } = new URL(url), say = ok => new Response(JSON.stringify({ ok }));
    if (port === "1") {
      const { method } = JSON.parse(init.body);
      return new Response(JSON.stringify({ jsonrpc: "2.0", id: 1, result: method.startsWith("getMinimum") ? 890880 : { context: {}, value: method === "getBalance" ? 5000000 : null } }));
    }
    if (net.down) throw new TypeError("fetch failed");
    if (pathname === "/status") return say({ settled_by: "proof", batches: net.batches });
    if (pathname === "/state") return say({ batches: String(net.batches), slot: "9", commitment: "s", light: "00", of: null, pool: null, window: [], ...net.state });
    if (pathname === "/next") return say({ seq: String(net.batches), slot: String(net.batches + 6) });
    if (pathname === "/flow-settle") return say(net.settle(JSON.parse(init.body)));
    if (pathname.startsWith("/light/account/")) return say({ package_hex: "00", owner_hex: null, data_hex: null, number: "0", escape: { signer: "00" } });
    if (pathname.startsWith("/light/batch/") && net.venueFill) {
      const seq = Number(pathname.split("/").pop());
      return say(venueBatch(seq, net.venueFill(seq)));
    }
    if (pathname.startsWith("/light/batch/")) return say({ header_hex: "00", exits: net.exits[Number(pathname.split("/").pop())] ?? [] });
    if (net.refuses?.length && init?.body) { net.batches++; return new Response(JSON.stringify({ error: net.refuses.shift() }), { status: 400 }); }
    if (init?.method === "POST" || init?.body) { net.taken = JSON.parse(init.body); net.onTaken?.(); return say({ seq: String(net.batches - 1) }); }
    return new Response(JSON.stringify({ error: "no such thing here" }), { status: 404 });
  };
  return { wallet, ledger: new Ledger(wallet, new Names(async () => { throw new Error("no names"); })), store };
}
const pays = lamports => ({ recipient_hex: PAID, lamports: String(lamports), kind: 0, what_hex: "" });

test("a refused faucet does not erase or retry account creation", async () => {
  const { wallet, ledger } = played({ batches: 4 });
  wallet.madeOneTime = async () => {};
  const normal = fetch, posts = [];
  globalThis.fetch = async (url, init) => {
    const path = new URL(url).pathname;
    if (path === "/next") return Response.json({ ok: { slot: "9", seq: "3" } });
    if (init.method === "POST") posts.push(path);
    if (path === "/faucet") return Response.json({ error: "daily limit" });
    return normal(url, init);
  };
  let opened = false;
  await assert.rejects(ledger.openAndFund(() => { opened = true; }), /daily limit/);
  assert.equal(opened, true);
  assert.deepEqual(posts.sort(), ["/faucet", "/submit"]);
  assert.deepEqual((await ledger.activity()).map(e => e.status).sort(), ["done", "failed"]);
});

test("the SOL faucet waits for a verified keyed account", async () => {
  const { wallet, ledger } = played({ batches: 4 });
  wallet.network = async () => ({ ...network, oneTime: true });
  wallet.madeOneTime = async () => {};
  let opened = false, funded = false;
  const normal = fetch;
  globalThis.fetch = async (url, init) => {
    const path = new URL(url).pathname;
    if (path === "/next") return Response.json({ ok: { slot: "9", seq: "3" } });
    if (path === "/faucet") {
      assert.ok(opened);
      assert.deepEqual(JSON.parse(init.body), { address: HERE, to: ME });
      funded = true;
      return Response.json({ ok: { signature: "tx", lamports: "1", above: "0" } });
    }
    return normal(url, init);
  };
  const call = wallet.core.call;
  wallet.core.call = r => r.verifyAccount && funded ? { ...call(r), lamports: "9000001", seq: "4" } : call(r);
  assert.equal((await ledger.openAndFund(() => { opened = true; })).signature, "tx");
});

test("one that the node never took is let go after the batches that could have it", async () => {
  const entry = { id: "a", at: 0, title: "Sent to Solana", status: "working", detail: "", leaving: { to: PAID, lamports: "5", from: "2", until: "66", ofNote: false } };
  const net = { batches: 9, exits: { 3: [pays(6)] } }, { ledger, store } = played(net, [entry]);
  await ledger.overview();
  assert.equal(store.get("activity")[0].leaving.from, "9", "it goes on from there");
  net.batches = 80;
  net.exits[70] = [pays(5)];
  assert.deepEqual((await ledger.overview()).exits, []);
  assert.equal(store.get("activity")[0].leaving, undefined);
});

test("two exits alike are two payouts", async () => {
  const of = id => ({ id, at: 0, title: "Sent to Solana", status: "failed", detail: "", leaving: { to: PAID, lamports: "5", from: "2", until: "66", ofNote: true } });
  const { ledger } = played({ batches: 9, exits: { 3: [pays(5)], 6: [pays(5)] } }, [of("a"), of("b")]);
  assert.deepEqual((await ledger.overview()).exits.map(e => [e.id, e.seq, e.ofNote]), [["a", "3", true], ["b", "6", true]]);
});

/** What a batch publishes: past the header's cells, each transaction's item, some other items, and the end. */
const word = n => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(n)); return b.toString("hex"); }, item = (tag, words) => word(tag) + word(0).repeat(3) + words;
const tape = txs => word(0).repeat(20) + txs.map(t => item(6, t + word(0).repeat(8)) + item(8, word(0).repeat(36)) + item(10, word(0).repeat(4))).join("") + item(3, "");

/** A ledger under one-time keys, whose batches are made when an action comes or `net.others` says so: `net.accounts` by address, and `net.batches`, each a list of the transactions that it did.
 *  `wallet(name)` is a wallet with one account there, at an address of its own. Nobody checks a signature here: `net.takes` says what becomes of an action. */
function network1(vault = h(32)) {
  const net = { batches: [["00".repeat(32)]], accounts: new Map(), sent: [], takes: () => ({}) }, LINK = seed => (seed + vault).slice(0, 32) + seed.slice(0, 32);
  const make = txs => { net.batches.push(txs); return String(net.batches.length - 1); };
  globalThis.fetch = async (url, init) => {
    const { pathname, port } = new URL(url), say = (ok, status = 200) => new Response(JSON.stringify(status === 200 ? { ok } : { error: ok }), { status });
    if (port === "1") return new Response(JSON.stringify({ jsonrpc: "2.0", id: 1, result: JSON.parse(init.body).method.startsWith("getMinimum") ? 890880 : { context: {}, value: net.balance ?? 0 } }));
    if (pathname === "/state") return say({ batches: String(net.batches.length), slot: String(net.batches.length), commitment: "s", light: "00", of: null, pool: null, window: [], ...net.state });
    if (pathname === "/next") return say({ seq: String(net.batches.length), slot: String(net.batches.length + 1) });
    if (pathname === "/flow-settle") return say(net.settle(JSON.parse(init.body)));
    if (pathname.startsWith("/light/account/")) { const a = net.accounts.get(pathname.split("/").pop()); return say(a ? { package_hex: "00", owner_hex: null, data_hex: null, number: null, escape: { one_time: "00" } } : null); }
    if (pathname.startsWith("/light/batch/")) { const seq = Number(pathname.split("/").pop()); return say({ seq: String(seq), handoffs_hex: "", header_hex: "", cert_hex: "00".repeat(12), availability_hex: "00".repeat(55), exits: net.exits?.[seq] ?? [], data_hex: tape(net.batches[seq]) }); }
    if (pathname === "/submit") { const a = JSON.parse(init.body); net.sent.push(a); const r = net.takes(a, net.sent.length); if (r.dies) throw new TypeError("fetch failed"); return r.refuses ? say(r.refuses, 400) : say({ seq: Number(r.seq) }); }
    return say("no such thing here", 404);
  };
  const wallet = (name, at) => {
    const store = new Map(), n = { ...network, vault, oneTime: true }, reads = []; let made = false;
    const core = { call(r) {
      if (r.accountAt) return at;
      if (r.link) return { address: LINK(r.link.seed), key: h(32) };
      if (r.verifyLight) return { seq: String(net.batches.length - 1), postState: "s", signers: 3, soundnessBits: 80 };
      if (r.verifyAccount) { const a = net.accounts.get(r.verifyAccount.account.address); return { seq: String(net.batches.length - 1), mine: !a.under, held: null, plain: false, under: a.under ?? h(32), commitment: h(50), nonce: String(a.nonce), asset: a.asset ?? "0", tokens: a.tokens ?? "0", lamports: String(a.lamports) }; }
      if (r.verifyBatch) return { seq: reads.shift() };
      if (r.exits) return r.exits.of.exits.flatMap((x, index) => x.to === r.exits.to ? [index] : []);
      if (r.places) return { vault: base58, records: [base58] };
      throw new Error("not played: " + JSON.stringify(r).slice(0, 200));
    } };
    const party = { core, account: { address: base58, publicKey: ME }, network: async () => n, pins: async () => ({}), lists: () => ({ get: async k => structuredClone(store.get(k)), set: async (k, v) => { store.set(k, structuredClone(v)); } }),
      // A transaction is of what it moves and of its salt, whichever slot it is good up to.
      approve: async ({ update: u }) => { const [kind, x] = Object.entries(u.what)[0], from = kind === "take" ? LINK(x.link.seed) : at, to = kind === "take" ? at : x.link ? LINK(x.link.seed) : null;
        const tx = Buffer.from(await crypto.subtle.digest("SHA-256", Buffer.from(name + kind + u.salt))).toString("hex");
        net.signed = { tx, from, to, nonce: BigInt(u.nonce) }; net.signings = (net.signings ?? 0) + 1;
        return { auth: ["aa" + net.signings], change: null, from, to, tx, until: String(net.batches.length + 1 + (net.lasts ?? 64)), paid: null }; },
      holdings: async () => [], claims: async () => [], oneTimeKey: async () => h(32), madeOneTime: async () => { made = true; } };
    // The played module says of a batch what the node said it was.
    const ledger = new Ledger(party, new Names(async () => { throw new Error("no names"); })), fetched = globalThis.fetch;
    globalThis.fetch = async (url, init) => { const m = /batch\/(\d+)$/.exec(String(url)); if (m) reads.push(m[1]); return fetched(url, init); };
    return { ledger, store, party, made: () => made };
  };
  /** Do `s`, whose accounts go on by it. */
  const done = (s, lamports) => { for (const [a, by] of [[s.from, -lamports], [s.to, lamports]]) if (a) { const was = net.accounts.get(a) ?? { nonce: 0, lamports: 0 }; net.accounts.set(a, { ...was, nonce: was.nonce + 1, lamports: was.lamports + by }); } return make([s.tx]); };
  return { net, wallet, make, done, LINK };
}
const SEED = "77".repeat(32), ANA = "a1".repeat(32), BEN = "b2".repeat(32);

test("rebalancer funding and observation use the approved account, amount and words", async () => {
  const { net, wallet, done } = network1(), ana = wallet("ana", ANA);
  net.accounts.set(ANA, { nonce: 3, lamports: 1e9 });
  const approved = [], sign = ana.party.approve;
  ana.party.approve = req => { approved.push(req.update); return sign(req); };
  net.takes = a => ({ seq: done(net.signed, a.what.lamports ?? a.what.fee) });
  await assert.rejects(ana.ledger.fundAgent(BEN, 0n), /positive/);
  await assert.rejects(ana.ledger.fundAgent(BEN, 1n << 62n), /account limit/);
  assert.equal(approved.length, 0);
  const fetch = globalThis.fetch;
  let mode = "committee";
  globalThis.fetch = (url, init) => new URL(url).pathname === "/status"
    ? Promise.resolve(new Response(JSON.stringify({ ok: { settled_by: mode } }), { headers: { "content-type": "application/json" } }))
    : fetch(url, init);
  const row = { venue: "agent", address: BEN, l1Proved: true, proofMode: "l1_proof" };
  net.state = { l1Proved: true, venueProofs: [row] };
  await assert.rejects(ana.ledger.fundAgent(BEN, 2_000_000n), /proof support/);
  mode = "proof";
  net.state.venueProofs = [{ ...row, address: ANA }];
  await assert.rejects(ana.ledger.fundAgent(BEN, 2_000_000n), /proof support/);
  net.state.venueProofs = [row, row];
  await assert.rejects(ana.ledger.fundAgent(BEN, 2_000_000n), /proof support/);
  assert.equal(approved.length, 0);
  net.state.venueProofs = [row];
  const funded = await ana.ledger.fundAgent(BEN, 2_000_000n);
  assert.equal(funded.moved, "-2000000");
  await ana.ledger.mail(BEN, [1n, 187_420_000n, 100_000n], 5000n);
  assert.deepEqual(approved.map(u => u.what.agent), [
    { agent: BEN, deed: "fund" },
    { agent: BEN, deed: { mail: { words: ["1", "187420000", "100000"] } } },
  ]);
  assert.deepEqual(approved.map(u => [u.lamports, u.fee]), [[2_000_000n, 0n], [5000n, 0n]]);
  assert.deepEqual(net.sent.map(a => a.what), [
    { move: "fund", lamports: 2_000_000 },
    { move: "mail", words: [1, 187_420_000, 100_000], fee: 5000 },
  ]);
  assert.ok(net.sent.every(a => a.kind === "agent_move" && a.address_hex === BEN && a.with.auth_hex));
});

test("a token link waits when the recipient holds a different asset", async () => {
  const { net, wallet, LINK } = network1(), ben = wallet("ben", BEN);
  net.accounts.set(BEN, { nonce: 3, lamports: 9000, tokens: "1", asset: "23" });
  const link = { nonce: 1, lamports: 5000, tokens: "300001", asset: "24" };
  net.accounts.set(LINK(SEED), { ...link });
  await assert.rejects(ben.ledger.take(SEED), /Move the other token out/);
  assert.equal(net.signings ?? 0, 0);
  assert.deepEqual(net.sent, []);
  assert.deepEqual(net.accounts.get(LINK(SEED)), link);
});

test("of two who open one link at once, one is told that the other has it", async () => {
  const { net, wallet, make, done, LINK } = network1(), ben = wallet("ben", BEN);
  net.accounts.set(BEN, { nonce: 3, lamports: 9 }); net.accounts.set(LINK(SEED), { nonce: 1, lamports: 500 });
  // Ana's is in the batch, and the node refuses Ben's.
  net.takes = () => { net.accounts.set(LINK(SEED), { nonce: 2, lamports: 0 }); make(["99".repeat(32)]); return { refuses: "Refused: the account has gone on" }; };
  await assert.rejects(ben.ledger.take(SEED), /Somebody else was faster/);
  const [entry] = ben.store.get("activity");
  assert.deepEqual([entry.status, entry.moved], ["failed", undefined]);

  // The same with nobody else there.
  net.accounts.set(LINK(SEED), { nonce: 1, lamports: 500 });
  net.takes = () => ({ seq: done(net.signed, 500) });
  assert.deepEqual([(await ben.ledger.take(SEED)).seq, net.accounts.get(BEN).lamports], [String(net.batches.length - 1), 509]);
});

test("who has no account and opens a link gets one first, and signs for no account that is not there", async () => {
  const { net, wallet, make, done, LINK } = network1(), ben = wallet("ben", BEN), did = [];
  net.accounts.set(LINK(SEED), { nonce: 1, lamports: 500 });
  net.takes = a => {
    did.push(a.kind);
    if (a.kind === "create_account") { net.accounts.set(BEN, { nonce: 0, lamports: 0 }); return { seq: make([]) }; }
    // What was signed is of an account that the ledger has, and brings no key for it.
    assert(ben.made() && net.accounts.has(BEN) && a.to_new_vk === null);
    return { seq: done(net.signed, 500) };
  };
  await ben.ledger.take(SEED);
  assert.deepEqual([did, net.accounts.get(BEN).lamports], [["create_account", "transfer_or_exit"], 500]);

  // For an empty link nothing is made.
  const eva = wallet("eva", "e5".repeat(32)); did.length = 0;
  await assert.rejects(eva.ledger.take(SEED), /Nothing is in this link/);
  assert.deepEqual(did, []);
});

test("a payment whose answer was lost is found by its transaction, and in the batch that has it", async () => {
  const { net, wallet, make, done } = network1(), ana = wallet("ana", ANA);
  net.accounts.set(ANA, { nonce: 3, lamports: 1e9 });
  net.takes = () => { make(["98".repeat(32)]); done(net.signed, 1000); return { dies: true }; };
  const e = await ana.ledger.give(1000n);
  assert.deepEqual([e.seq, net.sent.length], ["2", 1]);
});

test("a payment that batches go without is sent again as it is, and signed once", async () => {
  const { net, wallet, make, done } = network1(), ana = wallet("ana", ANA);
  net.accounts.set(ANA, { nonce: 3, lamports: 1e9 });
  // Three batches are made without it, others' come meanwhile, and one answer is that the door is busy.
  net.takes = (_, times) => { if (times < 4) { make([]); return { seq: make(["96".repeat(32)]) }; } if (times === 4) { make([]); return { refuses: "no room left in this batch" }; } return { seq: done(net.signed, 1000) }; };
  const e = await ana.ledger.give(1000n);
  assert.deepEqual([net.signings, net.sent.length, e.seq], [1, 5, String(net.batches.length - 1)]);
  assert.equal(new Set(net.sent.map(a => JSON.stringify(a))).size, 1, "the same action each time");
});

test("the account goes on elsewhere while a first copy may still be taken, and both copies are one payment", async () => {
  const { net, wallet, make, done } = network1(), ana = wallet("ana", ANA), txs = [];
  net.accounts.set(ANA, { nonce: 3, lamports: 1e9 });
  net.takes = (_, times) => {
    txs.push(net.signed.tx);
    if (times === 1) { net.accounts.set(ANA, { nonce: 4, lamports: 1e9 }); return { seq: make([]) }; }
    if (times === 2) return { refuses: "Refused: a nonce that the account has gone past" };
    return { seq: done(net.signed, 1000) };
  };
  const e = await ana.ledger.give(1000n);
  // The ledger does a transaction once, so the second may be signed while the first is about.
  assert.deepEqual([net.signings, txs.length, new Set(txs).size, net.signed.nonce, e.status], [2, 3, 1, 4n, "done"]);
});

const USED = "another has the place of this key or of the change to it: sign the change to your next choice";
/** Run `f` with every wait cut to 5 ms. */
const hurried = async f => { const real = globalThis.setTimeout; globalThis.setTimeout = (g, ms, ...x) => real(g, Math.min(ms, 5), ...x); try { return await f(); } finally { globalThis.setTimeout = real; } };

test("where another device went first in this batch, the next one is waited for after the first refusal", async () => {
  const { net, wallet, make, done } = network1(), ana = wallet("ana", ANA);
  net.accounts.set(ANA, { nonce: 3, lamports: 1e9 });
  let closed = false; const nonces = [];
  // The other device's payment is in the open batch: after the first refusal wait for the next batch and sign anew.
  net.takes = (_, times) => {
    nonces.push(net.signed.nonce);
    if (closed) return { seq: done(net.signed, 1000) };
    if (times === 1) setTimeout(() => { net.accounts.set(ANA, { nonce: 4, lamports: 1e9 - 7 }); make(["97".repeat(32)]); closed = true; }, 5);
    return { refuses: USED };
  };
  const e = await ana.ledger.give(1000n);
  assert.deepEqual([e.status, net.sent.length, nonces, net.accounts.get(ANA).lamports], ["done", 2, [3n, 4n], 1e9 - 7 - 1000]);
});

test("where the other device's batch is over already and nobody makes another, the payment goes on by itself", { timeout: 20_000 }, async () => {
  const { net, wallet, make, done } = network1(), ana = wallet("ana", ANA);
  net.accounts.set(ANA, { nonce: 3, lamports: 1e9 });
  // The refusal comes just after the batch, and the node shows the account a moment later. No batch comes but by a payment.
  net.takes = (_, times) => {
    if (net.signed.nonce === 4n) return { seq: done(net.signed, 1000) };
    if (times === 1) { make(["97".repeat(32)]); setTimeout(() => net.accounts.set(ANA, { nonce: 4, lamports: 1e9 - 7 }), 1500); }
    return { refuses: USED };
  };
  const e = await ana.ledger.give(1000n);
  assert.deepEqual([e.status, net.sent.length, net.accounts.get(ANA).lamports], ["done", 3, 1e9 - 7 - 1000]);
});

test("when the next batch arrives without moving the account, the next choice is used on retry", async () => {
  const { net, wallet, make, done } = network1(), ana = wallet("ana", ANA), choices = [];
  const origApprove = ana.party.approve;
  ana.party.approve = async req => { if (req.update) choices.push(req.update.choice); return origApprove(req); };
  net.accounts.set(ANA, { nonce: 3, lamports: 1e9 });
  net.takes = (_, times) => {
    if (times === 1) { setTimeout(() => make([]), 5); return { refuses: USED }; }
    return { seq: done(net.signed, 1000) };
  };
  const e = await hurried(() => ana.ledger.give(1000n));
  assert.deepEqual([e.status, net.sent.length, choices], ["done", 2, ["0", "1"]]);
});

test("a copy that may have run and is refused here is found in the next batch, and not paid again", async () => {
  const { net, wallet, done } = network1(), ana = wallet("ana", ANA);
  net.accounts.set(ANA, { nonce: 3, lamports: 1e9 });
  net.takes = (_, times) => {
    if (times === 1) setTimeout(() => done(net.signed, 1000), 5);
    return { refuses: times === 1 ? "it may have run: the other producers have it as well. Here it is refused: " + USED : "sent after it was in a batch" };
  };
  const e = await ana.ledger.give(1000n);
  assert.deepEqual([e.status, net.sent.length, net.accounts.get(ANA).lamports], ["done", 1, 1e9 - 1000]);
});

test("where another device moved the nonce and the light client lags behind, the wallet waits for the new nonce instead of throwing a raw nonce error", { timeout: 20_000 }, async () => {
  const { net, wallet, make, done } = network1(), ana = wallet("ana", ANA), nonces = [];
  net.accounts.set(ANA, { nonce: 3, lamports: 1e9 });
  net.takes = (_, times) => {
    nonces.push(net.signed.nonce);
    if (net.signed.nonce === 4n) return { seq: done(net.signed, 1000) };
    if (times === 1) { make(["97".repeat(32)]); setTimeout(() => net.accounts.set(ANA, { nonce: 4, lamports: 1e9 - 7 }), 2500); }
    return { refuses: "a nonce that the account has gone past, or one that its key does not have." };
  };
  const e = await ana.ledger.give(1000n);
  assert.deepEqual([e.status, net.sent.length, nonces, net.accounts.get(ANA).lamports], ["done", 2, [3n, 4n], 1e9 - 7 - 1000]);
});

test("whoever gives up behind another device says so, and never fires sixteen tries", async () => {
  for (const [refuses, says, status] of [
    [USED, /^Error: This wallet is paying from another device\. Try again in a moment\.$/, "failed"],
    ["it may have run: ask again. Here it is refused: " + USED, /^Error: Submission unconfirmed\..*This wallet is paying from another device\. Try again in a moment\.$/, "unconfirmed"],
  ]) {
    const { net, wallet, make } = network1(), ana = wallet("ana", ANA);
    net.accounts.set(ANA, { nonce: 3, lamports: 1e9 });
    net.takes = () => { setTimeout(() => make([]), 2); return { refuses }; };
    const date = Date.now, began = date(); let ahead = 0; Date.now = () => began + (ahead += 50);
    try { await hurried(() => assert.rejects(ana.ledger.give(1000n), says)); } finally { Date.now = date; }
    assert.equal(ana.store.get("activity")[0].status, status);
    assert(net.sent.length <= 7, `expected <= 7 sends, got ${net.sent.length}`);
  }
});

test("whoever gives up while a copy may still be taken does not say that nothing was done", async () => {
  const { net, wallet, make } = network1(), ana = wallet("ana", ANA);
  net.accounts.set(ANA, { nonce: 3, lamports: 1e9 });
  // One batch goes without it, and from then on the node wants none of it.
  const real = globalThis.setTimeout; globalThis.setTimeout = (f, ms, ...x) => real(f, Math.min(ms, 5), ...x);
  try {
    net.takes = (_, times) => times === 1 ? { seq: make([]) } : { refuses: "more than the account has" };
    await assert.rejects(ana.ledger.give(1000n), /^Error: Submission unconfirmed\./);
  } finally { globalThis.setTimeout = real; }
  assert.equal(net.signings, 1);
  assert.equal(ana.store.get("activity")[0].status, "unconfirmed");
});

test("a payment is signed once more when its last slot is over, and no third time", async () => {
  const { net, wallet, make, done } = network1(), ana = wallet("ana", ANA);
  net.accounts.set(ANA, { nonce: 3, lamports: 1e9 }); net.lasts = 3;
  net.takes = () => ({ seq: make([]) });
  await assert.rejects(ana.ledger.give(1000n), /before its last slot, so nothing was done/);
  assert.equal(net.signings, 2);
  assert.equal(new Set(net.sent.map(a => a.auth_hex)).size, 2);
  // The second one arrives.
  net.takes = a => ({ seq: a.auth_hex === "aa4" ? done(net.signed, 1000) : make([]) });
  await ana.ledger.give(1000n);
  assert.equal(net.accounts.get(ANA).lamports, 1e9 - 1000);
});

test("an account that has gone on to its next key is the wallet's when the wallet says so, and nobody says no for a wallet that does not answer", async () => {
  const { net, wallet, done } = network1(), ana = wallet("ana", ANA), asked = [], NEXT = "ab".repeat(32);
  net.accounts.set(ANA, { nonce: 1030, lamports: 1e9, under: NEXT });
  net.takes = () => ({ seq: done(net.signed, 1000) });
  let says = async () => { throw new Error("The wallet is locked."); };
  ana.party.holdsKey = (key, nonce) => { asked.push([key, nonce]); return says(); };
  await assert.rejects(ana.ledger.give(1000n), /The wallet is locked/);
  says = async () => true;
  assert.equal((await ana.ledger.give(1000n)).status, "done");
  assert.deepEqual(asked, [[NEXT, "1030"], [NEXT, "1030"]], "asked again after no answer, and once for each key");
  // Another's key at that address is another's.
  const ben = wallet("ben", BEN);
  net.accounts.set(BEN, { nonce: 1, lamports: 1e9, under: "cd".repeat(32) }); ben.party.holdsKey = async () => false;
  await assert.rejects(ben.ledger.give(1000n), /another key now/);
});

test("that the wallet did something else elsewhere is no sign that this was done", async () => {
  const { net, wallet, make, done } = network1(), ana = wallet("ana", ANA);
  net.accounts.set(ANA, { nonce: 3, lamports: 1e9 });
  net.takes = (_, times) => { if (times > 1) return { seq: done(net.signed, 1000) }; net.accounts.set(ANA, { nonce: 4, lamports: 1e9 }); make(["97".repeat(32)]); return { refuses: "Refused: the signature is of another slot" }; };
  const e = await ana.ledger.give(1000n);
  assert.deepEqual([net.sent.length, net.signed.nonce, e.seq, net.accounts.get(ANA).lamports], [2, 4n, "2", 1e9 - 1000]);
});

test("two networks where the account stands at the same nonce get links of two seeds", async () => {
  const seeds = [], lists = [];
  for (const vault of [h(32), "12".repeat(32)]) {
    const { net, wallet, done } = network1(vault), ana = wallet("ana", ANA);
    net.accounts.set(ANA, { nonce: 0, lamports: 1e9 });
    // The extension has one list for all networks.
    if (lists.length) ana.store.set("link", lists[0]);
    net.takes = () => ({ seq: done(net.signed, 1000) });
    await ana.ledger.give(1000n);
    lists.push(ana.store.get("link")); seeds.push(ana.store.get("activity")[0].link.seed);
  }
  assert.notEqual(seeds[0], seeds[1]);
});

test("a withdrawal whose answer was lost is found, and its payout can be claimed", async () => {
  const { net, wallet, done } = network1(), ana = wallet("ana", ANA);
  net.accounts.set(ANA, { nonce: 3, lamports: 1e9 }); net.balance = 5_000_000;
  net.takes = () => { const seq = done(net.signed, 1_000_000); net.exits = { [seq]: [pays(7), pays(1_000_000)] }; return { dies: true }; };
  assert.deepEqual((({ to, lamports, index, claimed }) => [to, lamports, index, claimed])((await ana.ledger.withdraw(1_000_000n, base58)).exit), [PAID, "1000000", 1, false]);
  assert.equal(net.sent.length, 1, "it is not sent a second time");
  const [found] = ana.store.get("activity");
  assert.deepEqual([found.status, found.exit.index, found.leaving], ["done", 1, undefined]);
});

test("a small withdrawal goes to an address that has SOL, and to no empty one", async () => {
  const { net, wallet, done } = network1(), ana = wallet("ana", ANA);
  net.accounts.set(ANA, { nonce: 3, lamports: 1e9 });
  await assert.rejects(ana.ledger.withdraw(1000n, base58), /this one has 0/);
  assert.equal(net.sent.length, 0);
  net.balance = 5_000_000;
  net.takes = () => { const seq = done(net.signed, 1000); net.exits = { [seq]: [pays(1000)] }; return { seq }; };
  assert.equal((await ana.ledger.withdraw(1000n, base58)).exit.lamports, "1000");
});

test("a link counts until somebody says that it is empty, whatever its list says of it", async () => {
  const link = { seed: SEED, lamports: "500", taken: false }, says = x => async () => x;
  assert.deepEqual([await stillIn(link, says("500")), await stillIn(link, says("0")), await stillIn(link, says(null)), await stillIn({ ...link, taken: true }, says("500"))], [500n, 0n, null, 0n]);
  assert.equal(await stillIn(link, async () => { throw new Error("The node does not answer."); }), 500n);
});

test("the list keeps what the wallet has to find again", () => {
  const old = x => ({ id: JSON.stringify(x), at: 0, title: "", status: "done", detail: "", ...x });
  const offer = { intent: "i", nullifier: "n", sell: true, amount: "1", least: "1", until: "9" }, link = { seed: "s", lamports: "1", taken: false }, exit = { to: PAID, lamports: "1", index: 0, claimed: false };
  const leaving = { to: PAID, lamports: "1", from: "0", until: "9", ofNote: false }, hall = { deposit: "d", batch: "1", taken: false };
  const recent = Array.from({ length: 30 }, (_, i) => old({ seq: String(i) }));
  const stay = [{ offer }, { link }, { exit }, { leaving }, { hall }].map(old), go = [{}, { offer: { ...offer, gone: true } }, { link: { ...link, taken: true } }, { exit: { ...exit, claimed: true } }, { hall: { ...hall, taken: true } }].map(old);
  assert.deepEqual(kept([...recent, ...go, ...stay]), [...recent, ...stay]);
  const order = old({ publicOrder: { amount: "100" } }), earlier = old({ publicOrder: { amount: "50" } });
  assert.deepEqual(kept([...recent, order, earlier]), [...recent, order]);
  assert.deepEqual(kept([order, ...recent, earlier]), [order, ...recent.slice(0, 29)]);
});

test("a wallet asks a node for the notes since its last look, and has all of them", async () => {
  const asked = [], at = i => String(i).padStart(64, "0");
  let of = { account: "a", leaves: [], spent: [], records: [] };
  const grow = n => { for (let i = 0; i < n; i++) { of.leaves.push(at(of.leaves.length)); of.records.push({ commitment: of.leaves.at(-1), leafIndex: String(of.leaves.length - 1) }); } of.spent.push(at(900 + of.spent.length)); };
  globalThis.fetch = async url => {
    const u = new URL(url), k = l => Number(u.searchParams.get(l) ?? 0);
    asked.push(u.search);
    return new Response(JSON.stringify({ ok: { batches: "1", of: { ...of, leaves: of.leaves.slice(k("leaves")), spent: of.spent.slice(k("spent")), records: of.records.slice(k("records")) } } }));
  };
  const look = async () => assert.deepEqual((await new Node("http://127.0.0.1:77").state()).of, of);
  await look();
  grow(3); await look();
  await look();
  grow(2); await look();
  assert.deepEqual(asked, ["", "?leaves=0&spent=0&records=0", "?leaves=2&spent=0&records=2", "?leaves=2&spent=0&records=2"]);
  // Another ledger at the same address: what was kept is of no use, and all of it is asked for.
  of = { account: "a", leaves: [], spent: [], records: [] }; grow(1); of.leaves[0] = at(77); of.records[0].commitment = at(77);
  await look();
  assert.equal(asked.at(-1), "");
});

test("what is signed for a batch is made again while others close batches first, and is refused once when nobody did", async () => {
  // A network whose batches others close, one while each of the first `late` tries is made.
  const network = late => { const n = { slot: 5, made: 0 }; return { n, next: async () => String(n.slot), after: async () => { n.slot++; },
    act: async () => { const of = n.slot; if (n.made++ < late) n.slot++; if (of !== n.slot) throw new Error("The node: claim 0: the key's signature"); return of; } }; };
  const none = async () => {};
  for (const late of [0, 1, 4, 11]) { const { n, next, after, act } = network(late); assert.equal(await inItsBatch(next, after, act, none), 5 + late); assert.equal(n.made, late + 1); }
  const busy = network(99); await assert.rejects(inItsBatch(busy.next, busy.after, busy.act, none), /nothing was done/); assert.equal(busy.n.made, 12);
  // Nobody else is there: what is wrong with the action is said, at once where a batch cannot change it.
  let made = 0; const wrong = async () => { made++; throw new Error("The node: more than the account has"); };
  await assert.rejects(inItsBatch(async () => "5", none, wrong, none), /more than the account has/); assert.equal(made, 1);
  made = 0; const forged = async () => { made++; throw new Error("The node: claim 0: the key's signature"); };
  await assert.rejects(inItsBatch(async () => "5", none, forged, none), /the key's signature/); assert.equal(made, 4);
});

test("what another producer may have is signed again at the nonce that it was signed with first, and at no other", async () => {
  const { Unanswered } = await import("../src/node.ts"), none = async () => {};
  const may = why => new Unanswered("The node: it may have run: the other producers have it as well. Look at the account before it is signed again. Here it is refused: " + why);
  // The ledger runs a signature whose nonce is the account's. `on(n, act)` is what becomes of each that is sent.
  const run = async (on, n = { slot: 5, nonce: 7, ran: [], signed: [] }) => {
    const got = await atItsNonce(async () => String(n.slot), async () => { n.slot++; }, async () => String(n.nonce), async () => { n.signed.push(n.nonce); return { nonce: n.nonce }; }, async act => on(n, act), none).catch(e => e);
    return { n, got };
  };
  const take = (n, act) => { assert.equal(act.nonce, n.nonce); n.ran.push(act.nonce); n.nonce++; return "done"; };
  // It ran nowhere: another batch closed first, and the next try is taken.
  const missed = await run((n, act) => { if (n.signed.length < 3) { n.slot++; throw may("claim 1: the key's signature"); } return take(n, act); });
  assert.equal(missed.got, "done"); assert.deepEqual(missed.n.signed, [7, 7, 7]); assert.deepEqual(missed.n.ran, [7]);
  // Another producer ran the first: nothing is sent at the nonce after it.
  const ran = await run((n, act) => { take(n, act); n.slot++; throw may("claim 1: the key's signature"); });
  assert.ok(ran.got instanceof Unanswered); assert.deepEqual(ran.n.ran, [7]);
  // The same, while the second is on its way.
  const race = await run((n, act) => { if (n.signed.length === 2) take(n, { nonce: 7 }); n.slot++; throw may("claim 1: the key's signature"); });
  assert.ok(race.got instanceof Unanswered); assert.deepEqual(race.n.ran, [7]); assert.equal(race.n.signed.filter(x => x === 7).length, 2);
  // Never taken and never ruled out: it does not say that nothing was done. What did not answer at all, or was refused for something else, is not signed again.
  const never = await run(n => { n.slot++; throw may("claim 1: the key's signature"); });
  assert.ok(never.got instanceof Unanswered); assert.deepEqual(never.n.ran, []);
  for (const e of [new Unanswered("The node does not answer."), may("more than the account has")]) { const { n, got } = await run(() => { throw e; }); assert.equal(got, e); assert.equal(n.signed.length, 1); }
});

test("Activity checks an old keeper approval through rotation and refuses stale or mismatched outcomes", async () => {
  const order = { sell: false, amount: "9000", least: "512", until: "2", useKeeper: true, tradeNow: false, collectForMe: false };
  const offer = { ...order, intent: HERE, nullifier: ME, secondNullifier: PAID };
  const keeperPin = h(32);
  const { wallet, ledger } = played({ batches: 42, exits: {} }, [{ id: "old", keeperPin, status: "unconfirmed", offer }]);
  const outcome = { intent: HERE, settlements: "6", certifiedNext: "42", consumed: "3", root: h(50), asset: "7",
    state: "credited", debit: "9012", fee: "10", change: { amount: "12" }, money: { amount: "0" }, goods: { amount: "512" } };
  const answer = { order, keeperPin, nullifier: ME, secondNullifier: PAID, outcome };
  let reply = answer;
  wallet.approve = async request => {
    assert.deepEqual(request, { flowReceipt: { id: "old", inspect: true } });
    return reply;
  };
  for (const bad of [{ keeperPin: PAID }, { secondNullifier: ME }, { order: { ...order, tradeNow: true } },
    { order: { ...order, amount: "8999" } }, { outcome: { ...outcome, intent: PAID } }]) {
    reply = { ...answer, ...bad };
    await assert.rejects(ledger.checkOrder("old"), /mismatched/);
  }
  assert.equal((await ledger.activity())[0].status, "unconfirmed");
  reply = answer;
  const view = await ledger.overview();
  assert.deepEqual(view.waiting, []);
  assert.match(view.activity[0].detail, /Credited 0 lamports and 512/);
  assert.equal(view.activity[0].seq, undefined);
  for (const bad of [{ root: "33".repeat(50) }, { settlements: "5" }, { state: "ambiguous" }]) {
    reply = { ...answer, outcome: { ...outcome, ...bad } };
    await assert.rejects(ledger.checkOrder("old"), /stale/);
  }
  reply = {};
  await assert.rejects(ledger.checkOrder("old"), /Missing/);
  assert.deepEqual((await ledger.activity())[0].flowOutcome, outcome);
});

test("a cleared escrow outlives expiry and both spent inputs, and can be collected from sealed activity", async () => {
  const escrowCm = h(32), nullifier = ME, secondNullifier = HERE, money = PAID, goods = "ab".repeat(32);
  const clear = { escrowCm, tick: 4, price: "14", size: "1", kBuy: "256", kSell: "256" };
  const offer = { intent: escrowCm, sell: false, amount: "9000", least: "512", until: "2", nullifier, secondNullifier, to: "97" };
  const of = { spent: [nullifier, secondNullifier], leaves: [], records: [], asset: "7" };
  const net = { batches: 4, exits: {}, state: { of, pendingFlowSettles: [clear] } };
  const { wallet, ledger } = played(net, [{ id: "order", status: "done", offer }]);
  assert.equal((await ledger.overview()).waiting[0].cleared, true);
  const packet = { escrowCm, moneyRecord: { commitment: money }, goodsRecord: { commitment: goods }, proof: "cafe" };
  wallet.approve = async ({ settleFlowOrder: r }) => {
    assert.deepEqual([r.nullifier, r.secondNullifier, r.until, r.tick, r.price, r.to], [nullifier, secondNullifier, "2", "4", "14", "97"]);
    return packet;
  };
  net.settle = body => {
    assert.deepEqual(body, packet);
    net.state.pendingFlowSettles = [];
    of.leaves.push(money, goods);
    return { money, goods };
  };
  const ack = await ledger.settleFlow("order");
  assert.equal(ack.seq, undefined, "both commitments in the tip do not identify the collecting batch");
  assert.match(ack.detail, /Collection submitted/);
  assert.deepEqual((await ledger.overview()).waiting, []);
  await assert.rejects(ledger.settleFlow("order"), /no pending payout/);
  assert.equal(await ledger.collectOrders(), 0);
});

test("cleared orders are collected without being asked for, and one that fails waits for the next time", async () => {
  const orders = [1, 2].map(i => ({ id: "order" + i, status: "done", offer: { intent: h(32 + i), sell: false, amount: "9000", least: "512", until: "2", nullifier: h(40 + i) } }));
  const of = { spent: orders.map(o => o.offer.nullifier), leaves: [], records: [], asset: "7" };
  const net = { batches: 4, exits: {}, state: { of, pendingFlowSettles: orders.map(o => ({ escrowCm: o.offer.intent, tick: 4, price: "14", size: "1", kBuy: "256", kSell: "256" })) } };
  const { wallet, ledger } = played(net, orders);
  let away = orders[0].offer.nullifier;
  wallet.approve = async ({ settleFlowOrder: r }) => {
    if (r.nullifier === away) throw new Error("The prover stopped.");
    const escrowCm = orders.find(o => o.offer.nullifier === r.nullifier).offer.intent;
    return { escrowCm, moneyRecord: { commitment: "aa" + escrowCm.slice(2) }, goodsRecord: { commitment: "bb" + escrowCm.slice(2) }, proof: "cafe" };
  };
  net.settle = body => {
    net.state.pendingFlowSettles = net.state.pendingFlowSettles.filter(c => c.escrowCm !== body.escrowCm);
    const [money, goods] = [body.moneyRecord.commitment, body.goodsRecord.commitment];
    of.leaves.push(money, goods);
    return { money, goods };
  };
  assert.deepEqual([await ledger.collectOrders(), net.state.pendingFlowSettles.length], [1, 1]);
  away = "";
  assert.deepEqual([await ledger.collectOrders(), await ledger.collectOrders(), net.state.pendingFlowSettles.length], [1, 0, 0]);
});

test("an offer whose sum was opened and paid nobody stays listed until its note is taken back", async () => {
  const offer = { intent: "a", sell: false, amount: "5", least: "2", until: "33", nullifier: "n" };
  // Out of the window and long past its last slot. Another offer that ended so is not listed.
  const state = { of: { spent: [], leaves: [], records: [] }, window: [], openedNotes: ["x", "n"], slot: "90000" };
  const other = { ...offer, intent: "b", nullifier: "m" };
  const { ledger } = played({ batches: 2, exits: {}, state }, [{ id: "order", status: "done", offer }, { id: "other", status: "done", offer: other }]);
  const view = await ledger.overview();
  assert.deepEqual(view.waiting.map(w => [w.id, w.over, w.opened]), [["order", true, true]]);
  assert.match(view.activity.find(a => a.id === "order").detail, /^Your order was summed with others in a batch, and the sum paid none of them\. Nothing was spent\. Take the note back/);
  state.of.spent = ["n"];
  state.openedNotes = [];
  assert.deepEqual((await ledger.overview()).waiting, []);
});

test("a shut window ends an offer without a new batch, but an escrow still pays", async () => {
  const offer = { intent: "a", sell: false, amount: "5", least: "2", until: "33", nullifier: "n" };
  const state = { of: { spent: [], leaves: [], records: [] }, window: [{ intent: "a", until: "33" }] };
  const { ledger } = played({ batches: 2, exits: {}, state }, [{ id: "order", status: "done", offer }]);
  assert.equal((await ledger.overview()).waiting[0].over, false);
  state.window[0].shut = "no batch pays this one";
  const view = await ledger.overview();
  assert.equal(view.waiting[0].over, true);
  assert.match(view.activity[0].detail, /^The window has closed. Check the settled notes/);
  state.pendingFlowSettles = [{ escrowCm: "a" }];
  assert.equal((await ledger.overview()).waiting[0].cleared, true);
});

test("a closed page preserves uncertainty and a failed read alone is not a submission", async () => {
  const { ledger, wallet } = played({ batches: 2 }, [{ id: "lost", status: "working" }]);
  assert.equal((await ledger.activity())[0].status, "unconfirmed");
  wallet.network = async () => { throw new Error("no pinned network"); };
  await assert.rejects(ledger.take(SEED), /no pinned network/);
  assert.equal((await ledger.activity())[0].status, "failed");
});

test("a public order records a miss, a refusal or an uncertain payout, never a fresh quote", async t => {
  const net = { batches: 2, state: { slot: "9" } }, pool = "44".repeat(32);
  const { ledger, wallet } = played(net);
  wallet.network = async () => ({ ...network, proved: true });
  const read = globalThis.fetch;
  t.after(() => { globalThis.fetch = read; });
  const send = () => ledger.trade(null, false, 100n, 50n);
  const last = async () => (await new Ledger(wallet, {}).activity()).find(e => e.publicOrder);
  let posts = 0;
  wallet.approve = async ({ update }) => ({ auth: ["aa".repeat(16)], change: null, until: String(update.until) });
  globalThis.fetch = async (url, init) => {
    const path = new URL(url).pathname;
    if (path === "/markets") return Response.json({ ok: { ...net.state, asset: "1", books: [], clmm: { address: pool, proofMode: "l1_proof" } } });
    if (path !== "/market") return read(url, init);
    posts++;
    if (posts === 2) return Response.json({ error: "venue is closed" }, { status: 400 });
    net.state.slot = String(Number(net.state.slot) + 1);
    net.batches++;
    if (posts === 4) net.state.commitment = "not the signed state";
    return Response.json({ ok: posts === 1 ? { paid: "0", filled: false } : { paid: posts === 3 ? "1" : "70", filled: true } });
  };
  const miss = await send();
  assert.match(miss.detail, /^Not filled.*minimum/);
  assert.deepEqual(await last(), miss);
  await assert.rejects(send(), /venue is closed/);
  assert.equal((await last()).status, "failed");
  assert.match((await last()).detail, /venue is closed/);
  await assert.rejects(send(), /unconfirmed.*payout/);
  assert.equal((await last()).status, "unconfirmed");
  await assert.rejects(send(), /unconfirmed.*state/);
  const uncertain = await last();
  assert.equal(uncertain.status, "unconfirmed");
  net.state.commitment = "s";
  wallet.approve = async () => { throw Error("cancelled"); };
  await assert.rejects(send(), /cancelled/);
  assert.deepEqual(await last(), uncertain);
  assert.equal(posts, 4);
});

// What a front or a light client says of an action that a node had before it went away (`lost` in solana-squared-node/src/upstream.rs), and where the next node was given the same bytes and refuses them.
const WENT = "it may have run: a node had it, and it went away before it answered. Look at the account before it is signed again.", THEN = " Here it is refused: claim 0: the key's signature";

test("a payment that ran while its answer was lost is made once, whatever is heard of it", async () => {
  const real = globalThis.setTimeout; globalThis.setTimeout = (f, ms, ...x) => real(f, Math.min(ms, 5), ...x);
  try {
    for (const heard of [{ dies: true }, { refuses: WENT }, { refuses: WENT + THEN }, { refuses: "Refused: a nonce that the account has gone past" }]) {
      for (const act of [l => l.give(1000n), l => l.withdraw(1000000n)]) {
        const { net, wallet, make, done } = network1(), ana = wallet("ana", ANA);
        net.balance = 5000000; net.accounts.set(ANA, { nonce: 3, lamports: 1e9 });
        // Every copy that comes is run, as if nothing but the wallet stood between it and a second payment.
        let ran = 0; net.takes = () => { ran++; make(["95".repeat(32)]); const seq = done(net.signed, 1000); net.exits = { [seq]: [{ recipient_hex: ME, lamports: "1000000", kind: 0, what_hex: "" }] }; return ran === 1 ? heard : { seq }; };
        const e = await act(ana.ledger);
        assert.deepEqual([ran, net.signings, e.status, e.seq], [1, 1, "done", "2"], JSON.stringify(heard));
      }
    }
  } finally { globalThis.setTimeout = real; }
});

test("what is signed for one batch is signed again at its first nonce when a front has asked a second node, and not at all when nobody answered", async () => {
  const { Unanswered } = await import("../src/node.ts"), none = async () => {};
  const run = async (heard, ranFirst) => {
    const n = { slot: 5, nonce: 7, ran: [] };
    const got = await atItsNonce(async () => String(n.slot), none, async () => String(n.nonce), async () => ({ nonce: n.nonce }), async act => {
      if (act.nonce === n.nonce && (n.ran.length || ranFirst || n.slot > 5)) { n.ran.push(act.nonce); n.nonce++; }
      if (n.slot++ === 5) throw new Unanswered("The node: " + heard);
      return "done";
    }, none).catch(e => e);
    return { ran: n.ran, got };
  };
  const [paid, missed, silent] = [await run(WENT + THEN, true), await run(WENT + THEN, false), await run(WENT, true)];
  assert.deepEqual([paid.ran, missed.ran, silent.ran], [[7], [7], [7]]);
  assert.ok(paid.got instanceof Unanswered && silent.got instanceof Unanswered && missed.got === "done");
});

test("an act on a venue with rights is sent only where the wallet signed what the node reads", async () => {
  const VENUE = "44".repeat(32), CELL = "66".repeat(32), venueProofs = [{ venue: "scoringDealer", address: VENUE, proofMode: "l1_proof" }], net = { batches: 4, exits: {}, state: { venueProofs } }, { wallet, ledger } = played(net), sent = [], asked = [];
  const quote = { home: VENUE, slot: "5", message_hex: h(50), tx: h(32), holder: HERE, keys: [HERE, VENUE, CELL], lamports: "-108750", asset: "7", amount: "0", rights: [{ kind: "3", asset: "9", change: "2", balance: "0" }] };
  const node = globalThis.fetch;
  globalThis.fetch = async (url, init) => {
    const { pathname } = new URL(url), say = ok => new Response(JSON.stringify({ ok }));
    if (pathname === "/markets/quote") { asked.push(JSON.parse(init.body)); return say(quote); }
    if (pathname === "/market") { sent.push(JSON.parse(init.body)); net.state = { slot: "10", venueProofs }; return say({ home: VENUE }); }
    if (pathname === "/next") return say({ seq: "4", slot: "9" });
    return node(url, init);
  };
  let signs = h(50), leg;
  wallet.approve = async r => { leg = r.leg; return { signature: "aa", signedDigest: signs }; };
  const act = () => ledger.bearer("Bought", { do: "dealer_trade" }, q => q);
  await act();
  assert.deepEqual(leg.rights, [{ home: VENUE, kind: "3", delta: "2" }]);
  assert.deepEqual(leg.deltas.map(d => [d.asset, String(d.delta)]), [["0", "-108750"]], "what does not move is not in it");
  assert.deepEqual([leg.slot, leg.nonce, leg.tx.step.keys], ["5", "1", quote.keys]);
  assert.equal(asked[0].of.payer.account.signature_hex, ""); assert.equal(sent[0].of.payer.account.signature_hex, "aa"); assert.deepEqual(sent[0].of.salt, asked[0].of.salt);
  // The node means another transaction than the one that was signed; or quotes one that costs more than there is, or for somebody else.
  signs = "ee".repeat(50); await assert.rejects(act(), /nothing was sent/); signs = h(50);
  quote.lamports = "-9000001"; await assert.rejects(act(), /not enough SOL/); quote.lamports = "-108750";
  quote.holder = PAID; await assert.rejects(act(), /another account/);
  assert.equal(sent.length, 1);
  // Nor is it signed for a venue that no proof covers, whether the node says so or says nothing.
  quote.holder = HERE; leg = undefined;
  for (const says of [[{ ...venueProofs[0], proofMode: "circuit_checked" }], undefined]) { net.state = { venueProofs: says }; await assert.rejects(act(), /Refusing to submit to bearer/); }
  assert.deepEqual([leg, sent.length], [undefined, 1]);
});

test("on a proof-settled network, Ledger refuses value-moving acts to unproved or legacy indicative_only venues before signing", async () => {
  // Pure policy checks
  assertVenueProofMode("cpmm", "l1_proof");
  // What a proof-settled network with custody reports of its private notes, whose spends its node refuses.
  assert.throws(() => assertVenueProofMode("flowCurve", "circuit_checked"), /Refusing to submit to flowCurve/);
  assert.throws(() => assertVenueProofMode("clmm", undefined), /does not report how it settles/);
  assertVenueProofMode("hall", "unproved", { allowUnprovedVenues: true });
  assert.throws(() => assertVenueProofMode("hall", "unproved"), /Refusing to submit to hall/);
  assert.throws(() => assertVenueProofMode("hall", "committee_checked"), /Refusing to submit to hall/);
  assert.throws(() => assertVenueProofMode("rootBook", "indicative_only"), /Refusing to submit to rootBook/);

  const hallAddr = h(32), clmmAddr = "44".repeat(32), bookAddr = "55".repeat(32), ladderAddr = "66".repeat(32), contractAddr = "77".repeat(32), poolAddr = "88".repeat(32);
  const baseMarkets = (modes) => ({
    slot: "9", asset: "1", house: h(32), feeParts: "30", gives: { lamports: "0", tokens: "0", to: [] },
    clmm: { proofMode: modes.clmm, address: clmmAddr, reserves: { lamports: "100", tokens: "100" }, sqrtPrice: "1", liquidity: "1", tick: 0, ticks: [], ranges: [] },
    books: [{ proofMode: modes.book, address: bookAddr, house: true, makers: [], slots: [] }],
    claims: [],
    darkLadder: { proofMode: modes.ladder, address: ladderAddr, asset: "1", lotSize: "1", cursor: 0, totalLots: 4, baseLots: "4", quoteLamports: "0", backed: true, boundaryPrice: "1", bins: [], lastClear: null },
    hall: { proofMode: modes.hall, address: hallAddr, stores: [], market: { goods: [{ asset: "1", name: "A" }], level: "1", levels: 2, most: "10", start: "0", open: "10", clear: "2" }, batch: "0", closes: "10", quotes: [], waiting: [], ended: [], resolved: [] },
  });

  const setup = (proved, modes, opts) => {
    const { wallet, store } = played({
      batches: 2,
      state: {
        of: { proofMode: modes.pool, account: h(32), asset: "1", pool: poolAddr + "00".repeat(18), leaves: [], records: [], spent: [] },
        pool: { proofMode: modes.pool, lamports: "100", tokens: "100" },
        contracts: [{ proofMode: modes.contract, address: contractAddr, owner: h(32), unit: "1", count: "1", reward: "1", genesis: h(32), circuit: "", rows: "1", cost: "10", steps: "1", reads: "1", released: "0", principal: "0", bounty: "100" }],
      },
    });
    wallet.network = async () => ({ ...network, proved });
    let approvals = 0;
    wallet.approve = async () => { approvals++; throw new Error("STOP_AFTER_APPROVE"); };
    const prevFetch = globalThis.fetch;
    globalThis.fetch = async (url, init) => {
      if (new URL(url).pathname === "/markets") return Response.json({ ok: baseMarkets(modes) });
      return prevFetch(url, init);
    };
    const ledger = new Ledger(wallet, new Names(async () => { throw new Error("no names"); }), opts);
    return { ledger, approvals: () => approvals, store };
  };

  // Every unproved venue is rejected BEFORE wallet.approve is ever called on proved: true.
  const blocked = setup(true, { pool: "unproved", clmm: "unproved", book: "unproved", ladder: "unproved", hall: "unproved", contract: "unproved" });
  await assert.rejects(blocked.ledger.trade(null, false, 100n, 1n), /Refusing to submit to clmm/);
  await assert.rejects(blocked.ledger.trade(bookAddr, false, 100n, 1n), /Refusing to submit to orderbook/);
  await assert.rejects(blocked.ledger.sweep(1n, 10n), /Refusing to submit to darkLadder/);
  await assert.rejects(blocked.ledger.basket(false, [0, 0], 1n, 1n), /Refusing to submit to hall/);
  await assert.rejects(blocked.ledger.fund(contractAddr, 100n, 50n), /Refusing to submit to bounty/);
  await assert.rejects(blocked.ledger.openClaims({ q: 1n, watch: { every: 1n, count: 1, asks: {} } }, 3n, () => {}), /do not cover markets of claims yet/);
  assert.equal(blocked.approvals(), 0, "refused venues must never reach wallet.approve");
  for (const mode of ["circuit_checked", undefined]) {
    const beside = setup(true, { pool: mode, clmm: mode, book: mode, ladder: mode, hall: mode, contract: mode });
    await assert.rejects(beside.ledger.trade(null, false, 100n, 1n), /Refusing to submit to clmm/);
    await assert.rejects(beside.ledger.trade(bookAddr, false, 100n, 1n), /Refusing to submit to orderbook/);
    await assert.rejects(beside.ledger.sweep(1n, 10n), /Refusing to submit to darkLadder/);
    await assert.rejects(beside.ledger.basket(false, [0, 0], 1n, 1n), /Refusing to submit to hall/);
    await assert.rejects(beside.ledger.fund(contractAddr, 100n, 50n), /Refusing to submit to bounty/);
    assert.equal(beside.approvals(), 0, "a venue that L1 is not shown must never reach wallet.approve");
  }

  // An unmatched venue address must never inherit another instance's l1_proof from venueProofs by venue name alone.
  {
    const otherBook = "99".repeat(32);
    const mixed = setup(true, { pool: "l1_proof", clmm: "l1_proof", book: "l1_proof", ladder: "l1_proof", hall: "l1_proof", contract: "l1_proof" });
    const prevMixedFetch = globalThis.fetch;
    globalThis.fetch = async (url, init) => {
      if (new URL(url).pathname === "/markets") {
        const m = baseMarkets({ pool: "l1_proof", clmm: "l1_proof", book: "l1_proof", ladder: "l1_proof", hall: "l1_proof", contract: "l1_proof" });
        m.books.push({ address: otherBook, house: false, makers: [], slots: [] });
        m.venueProofs = [{ venue: "orderbook", address: bookAddr, proofMode: "l1_proof" }];
        return Response.json({ ok: m });
      }
      return prevMixedFetch(url, init);
    };
    await assert.rejects(mixed.ledger.trade(otherBook, false, 100n, 1n), /Refusing to submit to orderbook/);
    assert.equal(mixed.approvals(), 0, "unmatched book address must not inherit another book's l1_proof");
  }

  // The pool is fetched afresh even for a reviewed order. Matching proceeds, every mismatch stops before approval.
  {
    const pinned = setup(true, { clmm: "l1_proof", book: "l1_proof" });
    const quote = { anchor: network.anchor, commitment: "s", slot: "9", asset: "1", feeParts: "30", address: clmmAddr, pays: 50n };
    for (const changed of [{ anchor: "elsewhere" }, { commitment: "t" }, { slot: "8" }, { asset: "2" }, { feeParts: "31" }, { address: bookAddr }]) {
      await assert.rejects(pinned.ledger.trade(null, false, 100n, 49n, undefined, { ...quote, ...changed }), /snapshot changed/);
    }
    await assert.rejects(pinned.ledger.trade(bookAddr, false, 100n, 49n, undefined, quote), /snapshot changed/);
    assert.equal(pinned.approvals(), 0);
    await assert.rejects(pinned.ledger.trade(null, false, 100n, 49n, undefined, quote), /STOP_AFTER_APPROVE/);
    assert.equal(pinned.approvals(), 1);

    const original = globalThis.fetch;
    globalThis.fetch = async (url, init) => {
      const path = new URL(url).pathname;
      if (path === "/markets/quote") return Response.json({ ok: { pays: "51" } });
      if (path === "/markets") {
        const m = baseMarkets({ book: "l1_proof" });
        m.books[0].house = false;
        return Response.json({ ok: m });
      }
      return original(url, init);
    };
    await assert.rejects(pinned.ledger.trade(bookAddr, false, 100n, 49n, 10n, { ...quote, address: bookAddr }), /book quote changed/);
    assert.equal(pinned.approvals(), 1, "even a better listing payout must be reviewed");
    globalThis.fetch = original;
  }

  // The real signing path must refuse these even with a positive direct mode.
  {
    const row = { venue: "clmm", address: clmmAddr, proofMode: "l1_proof" };
    for (const [status, market] of [
      [{ settled_by: "committee" }, {}],
      [{ settled_by: "proof", vault: { frozen: true } }, {}],
      [{ settled_by: "proof", batches: 3 }, {}],
      [{ settled_by: "proof" }, { slot: "8" }],
      [{ settled_by: "proof" }, { venueProofs: [{ ...row, venue: "orderbook" }] }],
      [{ settled_by: "proof" }, { venueProofs: [row, { ...row, proofMode: "unproved" }] }],
    ]) {
      const stale = setup(true, { clmm: "l1_proof" }), delegate = globalThis.fetch;
      globalThis.fetch = async (url, init) => {
        const path = new URL(url).pathname;
        if (path === "/status") return Response.json({ ok: status });
        if (path === "/markets") return Response.json({ ok: { ...baseMarkets({ clmm: "l1_proof" }), ...market } });
        return delegate(url, init);
      };
      await assert.rejects(stale.ledger.trade(null, false, 100n, 1n), /Refusing to submit to clmm/);
      assert.equal(stale.approvals(), 0);
    }
    const legacy = setup(undefined, { clmm: "l1_proof" });
    await assert.rejects(legacy.ledger.trade(null, false, 100n, 1n), /STOP_AFTER_APPROVE/);
    assert.equal(legacy.approvals(), 1);
  }

  // An l1_proof venue proceeds to wallet.approve on proved: true (and unproved proceeds when dev override is set).
  const allowed = setup(true, { pool: "l1_proof", clmm: "l1_proof", book: "circuit_checked", ladder: "l1_proof", hall: "unproved", contract: "unproved" });
  await allowed.ledger.trade(null, false, 100n, 1n).catch(() => {});
  assert.ok(allowed.approvals() >= 1, "l1_proof clmm should reach wallet.approve");

  const overridden = setup(true, { pool: "unproved", clmm: "unproved", book: "unproved", ladder: "unproved", hall: "unproved", contract: "unproved" }, { allowUnprovedVenues: true });
  await overridden.ledger.trade(null, false, 100n, 1n).catch(() => {});
  assert.ok(overridden.approvals() >= 1, "dev override should allow unproved venue in tests");

  // Taker-only proof-settled CLMM/orderbook venues refuse oversized price limits and maker/range acts before wallet.approve,
  // and sign taker orders via `update.what.order` with one-time keys (including optional key rotation).
  const takerOnly = setup(true, { pool: "l1_proof", clmm: "l1_proof", book: "l1_proof", ladder: "l1_proof", hall: "l1_proof", contract: "l1_proof" });
  const prevTakerFetch = globalThis.fetch;
  globalThis.fetch = async (url, init) => {
    if (new URL(url).pathname === "/markets") {
      const m = baseMarkets({ pool: "l1_proof", clmm: "l1_proof", book: "l1_proof", ladder: "l1_proof", hall: "l1_proof", contract: "l1_proof" });
      m.clmm.takersOnly = true;
      m.books[0].takersOnly = true;
      return Response.json({ ok: m });
    }
    return prevTakerFetch(url, init);
  };
  await assert.rejects(takerOnly.ledger.trade(null, false, 100n, 1n, 1n << 128n), /outside the venue/);
  await assert.rejects(takerOnly.ledger.trade(bookAddr, false, 100n, 1n, 1n << 64n), /outside the venue/);
  await assert.rejects(takerOnly.ledger.rest(false, 10n, 5n), /taker-only/);
  assert.equal(takerOnly.approvals(), 0, "oversized limits and maker requests on takersOnly venues must refuse before wallet.approve");

  // The first offer opens a personal book even when the house accepts only takers.
  {
    const net = { batches: 2, state: { slot: "9" } };
    const { wallet } = played(net);
    wallet.network = async () => ({ ...network, proved: true, oneTime: true });
    const submitted = [], approved = [];
    const sample = journalBook(), read = wallet.core.call;
    wallet.core.call = r => r.verifyAccount?.account.address === sample.address
      ? { ...sample.shown, seq: String(net.batches - 1) } : r.verifyAccount ? { ...read(r), under: h(32) } : read(r);
    wallet.approve = async req => {
      approved.push(req);
      return { auth: ["aa".repeat(16)], uses: [{ account: HERE, nonce: String(req.update.nonce), digest: h(32) }],
        tx: h(32), from: HERE, to: (req.update.what.sharedListing ?? req.update.what.listing).market, change: null, until: String(req.update.until) };
    };
    const baseFetch = globalThis.fetch;
    const address = "99".repeat(32);
    let enabled = false, firstShared = false;
    globalThis.fetch = async (url, init) => {
      const p = new URL(url).pathname;
      if (p === "/light/account/" + sample.address) return Response.json({ ok: sample.account(net.state.slot) });
      if (p === "/markets") {
        const m = baseMarkets({ book: "l1_proof" });
        Object.assign(m, sample.terms);
        m.slot = net.state.slot;
        m.books[0].takersOnly = true;
        if (firstShared) {
          m.ownBookProofMode = "circuit_checked";
          m.openSharedBook = { address: sample.address, proofMode: "l1_proof" };
        } else if (enabled) {
          m.ownBookProofMode = "l1_proof";
          m.books.push(sample.row);
        }
        return Response.json({ ok: m });
      }
      if (p === "/markets/quote") {
        assert.equal(JSON.parse(init.body).venue, "own_book");
        return Response.json({ ok: { address } });
      }
      if (p === "/market") {
        submitted.push(JSON.parse(init.body));
        net.batches++;
        net.state.slot = String(Number(net.state.slot) + 1);
        return Response.json({ ok: { gained: ["0", "-100"], filled: true } });
      }
      return baseFetch(url, init);
    };
    try {
      const ledger = new Ledger(wallet, new Names(async () => { throw new Error("no names"); }));
      await assert.rejects(ledger.rest(true, 1_000_000n, 100n), /taker-only/);
      assert.equal(approved.length, 0);
      enabled = true;
      const pending = await ledger.rest(true, 1_000_000n, 100n);
      assert.deepEqual([pending.status, pending.seq, pending.venuePayment.venue], ["unconfirmed", undefined, address]);
      assert.equal(approved.length, 1);
      const listing = approved[0].update.what.listing;
      assert.equal(listing.market, address);
      assert.deepEqual(listing.slip, [7n, 1_000_000n, 100n, 0n, 1n, 0n, (1n << 64n) - 100n, 0n]);
      assert.equal(submitted.length, 1);
      assert.equal(submitted[0].act, "quote");
      assert.equal(submitted[0].once, 1);
      assert.equal(submitted[0].signer_pubkey_hex, "");
      assert.equal(submitted[0].signature_hex, "aa".repeat(16));
      // A listing signed without a recorded leg use must be refused rather than falling back to a pre-rotation nonce.
      const prevApprove = wallet.approve;
      wallet.approve = async req => ({ auth: ["aa".repeat(16)], change: null, until: String(req.update.until) });
      await assert.rejects(ledger.rest(true, 1_000_000n, 100n), /did not record the nonce/);
      // With a key change + leg use, `once` carries the leg's post-rotation nonce (`uses.at(-1)`).
      wallet.approve = async req => ({
        auth: ["aa".repeat(16)],
        from: HERE, to: address, tx: "77".repeat(32),
        uses: [{ account: HERE, nonce: "1022", digest: h(32) }, { account: HERE, nonce: "1024", digest: h(32) }],
        change: null, until: String(req.update.until),
      });
      const rotated = await ledger.rest(true, 1_000_000n, 100n);
      assert.equal(rotated.venuePayment.nonce, "1024");
      assert.equal(submitted[1].once, 1024);
      wallet.approve = prevApprove;
      const shared = { address: sample.address, review: sample.review(network.anchor, net.state.slot) };
      await assert.rejects(ledger.rest(true, 1_000_000n, 99_999n, undefined, shared), /minimum/);
      await ledger.rest(true, 1_000_000n, 100_000_000n, undefined, shared);
      assert.equal(submitted[2].slot, 259);
      assert.equal(submitted[2].once, 1);
      assert.deepEqual(approved.at(-1).update.what.sharedListing.slip.slice(3, 5), [0n, 259n]);
      await assert.rejects(ledger.rest(true, 0n, 0n, 0, { ...shared, orderId: "1" }), /no longer yours/);
      firstShared = true;
      shared.review = sample.review(network.anchor, net.state.slot, true);
      await ledger.rest(false, 1_000_000n, 100_000_000n, undefined, shared);
      assert.equal(submitted[3].slot, 1);
      assert.equal(approved.at(-1).update.what.sharedListing.market, shared.address);
    } finally { globalThis.fetch = baseFetch; }
  }

  // Direct one-time order (no key rotation) and rotated one-time order (change_key before /market).
  for (const withChange of [false, true]) {
    const net = { batches: 2, state: { slot: "9" } };
    const { wallet } = played(net);
    wallet.network = async () => ({ ...network, proved: true, oneTime: true });
    const submitted = [], approved = [], seen = [];
    const publicOrder = { venue: withChange ? "book" : "clmm", address: withChange ? bookAddr : clmmAddr, sell: false, amount: "100", asset: "1" };
    const reopen = () => new Ledger(wallet, new Names(async () => { throw new Error("no names"); }));
    wallet.approve = async req => {
      approved.push(req);
      return {
        auth: ["aa".repeat(16)],
        change: withChange ? { account: h(32), next: "bb".repeat(32), auth: "cc".repeat(16) } : null,
        until: String(req.update.until),
      };
    };
    const baseFetch = globalThis.fetch;
    globalThis.fetch = async (url, init) => {
      const p = new URL(url).pathname;
      if (p === "/markets") {
        const m = baseMarkets({ pool: "l1_proof", clmm: "l1_proof", book: "l1_proof", ladder: "l1_proof", hall: "l1_proof", contract: "l1_proof" });
        m.clmm.takersOnly = true;
        m.books[0].takersOnly = true;
        return Response.json({ ok: m });
      }
      if (p === "/submit") {
        submitted.push({ path: p, body: JSON.parse(init.body) });
        net.batches++;
        net.state.slot = String(Number(net.state.slot) + 1);
        return Response.json({ ok: { seq: net.batches - 1, promised: true } });
      }
      if (p === "/market") {
        const [interrupted] = await reopen().activity();
        assert.deepEqual(interrupted.publicOrder, publicOrder);
        assert.equal(interrupted.status, "unconfirmed");
        assert.match(interrupted.detail, /Check the account/);
        submitted.push({ path: p, body: JSON.parse(init.body) });
        net.batches++;
        net.state.slot = String(Number(net.state.slot) + 1);
        return Response.json({ ok: { paid: "250", proofMode: "l1_proof" } });
      }
      return baseFetch(url, init);
    };
    const ledger = new Ledger(wallet, new Names(async () => { throw new Error("no names"); }), {
      onPublicOrder: e => seen.push([e.id, e.status]),
    });
    const limit = withChange ? 999n : (21n << 64n) + 13n;
    const entry = await ledger.trade(withChange ? bookAddr : null, false, 100n, 50n, limit);
    assert.deepEqual(entry.publicOrder, publicOrder);
    assert.deepEqual(seen, [[entry.id, "working"], [entry.id, "done"]]);
    assert.deepEqual((await reopen().activity())[0], entry);
    assert.deepEqual(approved[0].update.what.order.limit, withChange ? [999n, 0n] : [13n, 21n]);
    assert.equal(entry.detail, "Filled: 250 units of asset 1.");
    assert.equal(approved.length, 1);
    assert.equal(approved[0].update.what.order.market, withChange ? bookAddr : clmmAddr);
    assert.equal(approved[0].update.lamports, 0n);
    if (withChange) {
      assert.equal(submitted.length, 2);
      assert.equal(submitted[0].path, "/submit");
      assert.equal(submitted[0].body.kind, "change_key");
      assert.equal(submitted[0].body.then, null);
      assert.equal(submitted[1].path, "/market");
      assert.equal(submitted[1].body.signer_pubkey_hex, "");
      assert.equal(submitted[1].body.limit, String(limit));
      assert.equal(submitted[1].body.signature_hex, "aa".repeat(16));
    } else {
      assert.equal(submitted.length, 1);
      assert.equal(submitted[0].path, "/market");
      assert.equal(submitted[0].body.signer_pubkey_hex, "");
      assert.equal(submitted[0].body.limit, String(limit));
      assert.equal(submitted[0].body.signature_hex, "aa".repeat(16));
    }
  }

  // Restored wallet sends ChangeKey alone (`auth: []`), then signs the order once the key lands;
  // an unanswered /market submission surfaces Unconfirmed naming the order's expiry slot.
  {
    const net = { batches: 2, state: { slot: "9" } };
    const { wallet } = played(net);
    wallet.network = async () => ({ ...network, proved: true, oneTime: true });
    let calls = 0;
    wallet.approve = async req => {
      calls++;
      if (calls === 1) return { auth: [], change: { account: h(32), next: "bb".repeat(32), auth: "cc".repeat(16) }, until: String(req.update.until) };
      return { auth: ["dd".repeat(16)], change: null, until: String(req.update.until) };
    };
    const baseFetch = globalThis.fetch;
    globalThis.fetch = async (url, init) => {
      const p = new URL(url).pathname;
      if (p === "/markets") {
        const m = baseMarkets({ pool: "l1_proof", clmm: "l1_proof", book: "l1_proof", ladder: "l1_proof", hall: "l1_proof", contract: "l1_proof" });
        m.clmm.takersOnly = true;
        return Response.json({ ok: m });
      }
      if (p === "/submit") {
        net.batches++;
        net.state.slot = String(Number(net.state.slot) + 1);
        return Response.json({ ok: { seq: net.batches - 1, promised: true } });
      }
      if (p === "/market") return new Response("upstream timeout", { status: 504 });
      return baseFetch(url, init);
    };
    const ledger = new Ledger(wallet, new Names(async () => { throw new Error("no names"); }));
    await assert.rejects(ledger.trade(null, false, 100n, 50n), /Submission unconfirmed\..*up to slot \d+/);
    const [lost] = await new Ledger(wallet, new Names(async () => { throw new Error("no names"); })).activity();
    assert.equal(lost.publicOrder.address, clmmAddr);
    assert.equal(lost.status, "unconfirmed");
    assert.match(lost.detail, /up to slot \d+/);
    assert.equal(calls, 2, "restored wallet rotates key first, then approves order at the new nonce");
  }

  // Two restored-wallet key rotations after TAKEN collisions on the first rotation do not exhaust
  // the rotation budget, and `choice` resets to 0 once a key change lands.
  {
    const net = { batches: 2, state: { slot: "9" } };
    const { wallet } = played(net);
    wallet.network = async () => ({ ...network, proved: true, oneTime: true });
    const choices = [];
    let submitCalls = 0, landedChanges = 0;
    wallet.approve = async req => {
      choices.push(req.update.choice);
      if (landedChanges < 2) {
        return { auth: [], change: { account: h(32), next: "bb".repeat(32), auth: "cc".repeat(16) }, until: String(req.update.until) };
      }
      return { auth: ["ee".repeat(16)], change: null, until: String(req.update.until) };
    };
    const baseFetch = globalThis.fetch;
    globalThis.fetch = async (url, init) => {
      const p = new URL(url).pathname;
      if (p === "/markets") {
        const m = baseMarkets({ pool: "l1_proof", clmm: "l1_proof", book: "l1_proof", ladder: "l1_proof", hall: "l1_proof", contract: "l1_proof" });
        m.clmm.takersOnly = true;
        return Response.json({ ok: m });
      }
      if (p === "/submit") {
        submitCalls++;
        if (submitCalls <= 2) {
          setTimeout(() => { net.batches++; net.state.slot = String(Number(net.state.slot) + 1); }, 5);
          return Response.json({ error: "another has the place of this key" }, { status: 400 });
        }
        landedChanges++;
        net.batches++;
        net.state.slot = String(Number(net.state.slot) + 1);
        return Response.json({ ok: { seq: net.batches - 1, promised: true } });
      }
      if (p === "/market") {
        net.batches++;
        net.state.slot = String(Number(net.state.slot) + 1);
        return Response.json({ ok: { paid: "123", proofMode: "l1_proof" } });
      }
      return baseFetch(url, init);
    };
    const ledger = new Ledger(wallet, new Names(async () => { throw new Error("no names"); }));
    const entry = await hurried(() => ledger.trade(null, false, 100n, 50n));
    assert.equal(entry.detail, "Filled: 123 units of asset 1.");
    assert.deepEqual(choices, ["0", "1", "2", "0", "0"], "TAKEN waits for next batch and advances choice 0->1->2, then resets to 0 after each landed rotation");
  }

  // Proof-settled DarkLadder sweeps (`oneTime: true`) sign via `update.what.sweep` with empty
  // `signer_pubkey_hex`, supporting buy, rotated buy, sell, and pre-approval balance/quote checks.
  for (const scenario of [
    { name: "other transaction", lots: 1n, net: 4_222_221n, baseOut: "1", lotSize: "1000000", other: true },
    { name: "wrong amount", lots: 1n, net: 4_222_221n, baseOut: "1", lotSize: "1000000", wrong: true },
    { name: "buy direct", lots: 1n, net: 4_222_221n, baseOut: "1", lotSize: "1000000", withChange: false, wantDetail: "Got 1000000 units of asset 1." },
    { name: "buy with key rotation", lots: 2n, net: 8_444_442n, baseOut: "2", lotSize: "1000000", withChange: true, wantDetail: "Got 2000000 units of asset 1." },
    { name: "sell direct", lots: -1n, net: -4_222_221n, baseOut: "-1", lotSize: "1000000", withChange: false, wantDetail: "Gave 1000000 units of asset 1." },
  ]) {
    const net = { batches: 2, state: { slot: "9" } };
    const { wallet } = played(net);
    const prevCall = wallet.core.call;
    wallet.core.call = (r, proof) => r.verifyAccount
      ? { mine: true, held: null, plain: false, nonce: "1", commitment: h(50), under: h(32), lamports: "9000000", asset: "1", tokens: "1000000" }
      : prevCall(r, proof);
    wallet.network = async () => ({ ...network, proved: true, oneTime: true });
    const submitted = [], approved = [];
    const tx = "98".repeat(32);
    net.venueFill = seq => ({ tx: scenario.other || seq !== net.batches - 1 ? h(32) : tx,
      venue: ladderAddr, owner: HERE, cash: -scenario.net - 5000n, asset: "1",
      tokens: scenario.wrong ? 1n : BigInt(scenario.baseOut) * BigInt(scenario.lotSize) });
    wallet.approve = async req => {
      approved.push(req);
      return {
        auth: ["ab".repeat(32)], tx, from: HERE, uses: [{ account: HERE, nonce: "1" }],
        change: scenario.withChange ? { account: h(32), next: "bb".repeat(32), auth: "cc".repeat(16) } : null,
        until: String(req.update.until),
      };
    };
    const baseFetch = globalThis.fetch;
    globalThis.fetch = async (url, init) => {
      const p = new URL(url).pathname;
      if (p === "/markets") {
        const m = baseMarkets({ pool: "l1_proof", clmm: "l1_proof", book: "l1_proof", ladder: "l1_proof", hall: "l1_proof", contract: "l1_proof" });
        m.darkLadder.lotSize = scenario.lotSize;
        return Response.json({ ok: m });
      }
      if (p === "/markets/quote") {
        const q = JSON.parse(init.body);
        assert.equal(q.venue, "dark_ladder");
        assert.equal(q.delta_lots, Number(scenario.lots));
        return Response.json({
          ok: {
            cursorBefore: 0, cursorAfter: Number(scenario.lots),
            netBaseOut: scenario.baseOut, netQuoteIntoVault: String(scenario.net),
            certValid: true, proofMode: "l1_proof",
            current: { address: ladderAddr, backed: true },
          },
        });
      }
      if (p === "/submit") {
        submitted.push({ path: p, body: JSON.parse(init.body) });
        net.batches++;
        net.state.slot = String(Number(net.state.slot) + 1);
        return Response.json({ ok: { seq: net.batches - 1, promised: true } });
      }
      if (p === "/market") {
        submitted.push({ path: p, body: JSON.parse(init.body) });
        net.batches++;
        net.state.slot = String(Number(net.state.slot) + 1);
        return Response.json({ ok: { cursorBefore: 0, cursorAfter: Number(scenario.lots), netBaseOut: scenario.baseOut, netQuoteIntoVault: String(scenario.net), certValid: true, proofMode: "l1_proof" } });
      }
      return baseFetch(url, init);
    };
    try {
      const ledger = new Ledger(wallet, new Names(async () => { throw new Error("no names"); }));
      if (scenario.other || scenario.wrong) {
        await assert.rejects(ledger.sweep(scenario.lots, scenario.net), scenario.other ? /No checked batch/ : /approved venue payment/);
        assert.equal((await ledger.activity())[0].status, "unconfirmed");
        assert.equal(submitted.length, 1);
        continue;
      }
      const entry = await ledger.sweep(scenario.lots, scenario.net);
      assert.equal(entry.seq, String(net.batches - 1));
      assert.equal(entry.detail, scenario.wantDetail, scenario.name);
      assert.equal(approved.length, 1, scenario.name);
      const u = approved[0].update;
      const buy = scenario.lots > 0n;
      assert.equal(u.lamports, buy ? scenario.net : -scenario.net, scenario.name);
      assert.deepEqual(u.what, {
        sweep: {
          ladder: ladderAddr,
          asset: "1",
          buy,
          tokens: BigInt(Math.abs(Number(scenario.baseOut))) * BigInt(scenario.lotSize),
        },
      }, scenario.name);
      const marketCall = scenario.withChange ? submitted[1] : submitted[0];
      if (scenario.withChange) {
        assert.equal(submitted.length, 2, scenario.name);
        assert.equal(submitted[0].path, "/submit");
        assert.equal(submitted[0].body.kind, "change_key");
        assert.equal(submitted[0].body.then, null);
      } else {
        assert.equal(submitted.length, 1, scenario.name);
      }
      assert.equal(marketCall.path, "/market");
      assert.equal(marketCall.body.act, "dark_ladder_sweep");
      assert.equal(marketCall.body.signer_pubkey_hex, "");
      assert.equal(marketCall.body.delta_lots, Number(scenario.lots));
      assert.equal(marketCall.body.max_quote, buy ? Number(scenario.net) : null);
      assert.equal(marketCall.body.min_quote, buy ? null : Number(-scenario.net));
      assert.equal("until" in marketCall.body, false, "dark_ladder_sweep carries salt and auth_until, not an until field");
      assert.equal(marketCall.body.signature_hex, "ab".repeat(32));
    } finally { globalThis.fetch = baseFetch; }
  }

  // Moved ladder quote and insufficient balance fail before wallet.approve on one-time sweep.
  {
    const net = { batches: 2, state: { slot: "9" } };
    const { wallet } = played(net);
    wallet.network = async () => ({ ...network, proved: true, oneTime: true });
    let approvals = 0;
    wallet.approve = async () => { approvals++; throw new Error("must not approve"); };
    const baseFetch = globalThis.fetch;
    globalThis.fetch = async (url, init) => {
      const p = new URL(url).pathname;
      if (p === "/markets") {
        const m = baseMarkets({ pool: "l1_proof", clmm: "l1_proof", book: "l1_proof", ladder: "l1_proof", hall: "l1_proof", contract: "l1_proof" });
        m.darkLadder.lotSize = "1000000";
        return Response.json({ ok: m });
      }
      if (p === "/markets/quote") {
        const q = JSON.parse(init.body);
        return Response.json({
          ok: {
            cursorBefore: 0, cursorAfter: q.delta_lots,
            netBaseOut: String(q.delta_lots), netQuoteIntoVault: q.delta_lots > 0 ? "9000000" : "-100",
            certValid: true, proofMode: "l1_proof",
            current: { address: ladderAddr, backed: true },
          },
        });
      }
      return baseFetch(url, init);
    };
    try {
      const ledger = new Ledger(wallet, new Names(async () => { throw new Error("no names"); }));
      await assert.rejects(ledger.sweep(1n, 8_000_000n), /Quote it again/);
      await assert.rejects(ledger.sweep(1n, 9_000_000n), /not enough SOL/);
      await assert.rejects(ledger.sweep(-1n, -100n), /not enough of the token/);
      assert.equal(approvals, 0);
    } finally { globalThis.fetch = baseFetch; }
  }
});

const FRAME = Object.fromEntries(["directory", "meta", "studio", "doors", "config", "authority", "dirAuthority", "credShape", "editPin", "gatePin", "studioPin", "mailRoot", "v2Chain", "roster"].map((k, i) => [k, (i + 1).toString(16).padStart(2, "0").repeat(32)]));
/** What a node says of the directory at `key`, whose lease costs `lamports`. */
const directoryAt = (key, lamports, toprfKeyCommit = "55".repeat(50)) => ({
  account: null, key_hex: key,
  boundFrame: { ...FRAME, liveCount: "0", nextFree: "1", metaSlot: "9", mailCount: "0", treasury: "47".repeat(32), lamports, slots: "1000", graceSlots: "24" },
  v2: { scope: "44".repeat(32), nextSlot: "7", toprfKeyCommit, dirStateCommit: "66".repeat(50), snapshot: "77".repeat(32),
    lease: { treasury: Array(32).fill(0x47), lamports, slots: "1000", graceSlots: "24" } },
});
/** The operation that an upload is of, put together again from its parts. */
const uploaded = u => Buffer.concat(u.parts.slice(1).map(p => Buffer.from(p, "hex").subarray(42))).toString();

test("takeName asks for the proof of the directory and submits the signed registration", async () => {
  const dirKey = "ab".repeat(32);
  let submitted = null, approvedReq = null, mode = "unproved";
  const net = {
    batches: 2,
    state: { venueProofs: [{ venue: "directoryV2", address: dirKey, proofMode: mode }] },
  };
  const { wallet } = played(net);
  wallet.network = async () => ({ ...network, proved: true });
  wallet.approve = async r => {
    approvedReq = r;
    return {
      name: r.name.name,
      v2: { record: "deadbeef", signature: "cafebabe", principalPin: "11".repeat(32), nameKey: "22".repeat(50), webChallenge: "33".repeat(32) },
    };
  };
  const baseFetch = globalThis.fetch;
  globalThis.fetch = async (url, init) => {
    const p = new URL(url).pathname;
    if (p === "/state") {
      net.state.venueProofs[0].proofMode = mode;
      return baseFetch(url, init);
    }
    if (p === "/names/v2") return Response.json({ ok: directoryAt(dirKey, "101") });
    if (p === "/names/v2/submit") {
      submitted = JSON.parse(init.body);
      net.batches = 3;
      return Response.json({ ok: { seq: 2, promised: true } });
    }
    return baseFetch(url, init);
  };
  const ledger = new Ledger(wallet, { find: async () => null });

  // Refused on proved: true while directoryV2 reports unproved (before wallet.approve!).
  await assert.rejects(ledger.takeName("alice", { mode: "scoped_public" }), /Refusing to submit to directoryV2/);
  assert.equal(approvedReq, null);

  // Allowed when directoryV2 reports l1_proof; submits exact Op::Register wire JSON.
  mode = "l1_proof";
  net.state.venueProofs.push({ venue: "directoryV2", address: dirKey, proofMode: "unproved" });
  await assert.rejects(ledger.takeName("alice", { expiry: 900n }), /Refusing to submit to directoryV2/);
  assert.equal(approvedReq, null);
  net.state.venueProofs.pop();
  const entry = await ledger.takeName("alice", { expiry: 900n });
  assert.equal(entry.seq, "2");
  assert.equal(approvedReq.name.v2.slot, "7");
  assert.equal(approvedReq.name.v2.expiry, "900");
  assert.equal(approvedReq.name.v2.toprfKeyCommit, "55".repeat(50));
  assert.deepEqual(submitted, { op: "register", record: "deadbeef", signature: "cafebabe", attestation: null });
  assert.match(entry.detail, /@1{64}\/alice/);
  submitted = null;
  await assert.rejects(ledger.takeName("alice", { mode: "scoped_secret", salt: "42".repeat(32), proof: "aa" }), /own proof/);
  await assert.rejects(ledger.takeName("alice", { mode: "global_handle" }), /blind committee evaluation/);
  assert.equal(submitted, null);
  await ledger.takeName("alice", { mode: "web_attested", recordSeq: 2n, proveWeb: async (challenge, record) => {
    assert.equal(challenge, "33".repeat(32));
    assert.equal(record, "deadbeef");
    return "profile proof";
  } });
  assert.equal(submitted.attestation, "profile proof");
  assert.equal(approvedReq.name.v2.toprfKeyCommit, "55".repeat(50));

  // A scoped name that nobody answered for can go in by Solana's inbox, as it was signed. A change of a record is not offered, nor what the node refuses.
  const offered = [], opts = { mode: "scoped_public", offerInbox: u => offered.push(u) };
  for (const [status, error, more, count] of [[503, "busy", {}, 1], [503, "busy", { recordSeq: 2n }, 0], [400, "registration refused: KeyTaken", {}, 0]]) {
    offered.length = 0;
    const answers = globalThis.fetch;
    globalThis.fetch = async (url, init) => url.endsWith("/names/v2/submit") ? (submitted = init.body, Response.json({ error }, { status })) : answers(url, init);
    await assert.rejects(ledger.takeName("alice", { ...opts, ...more }));
    globalThis.fetch = answers;
    assert.deepEqual(offered.map(uploaded), Array(count).fill("DRGNAM02" + submitted));
  }
});

test("a registration goes through Solana's inbox in its parts, for fees and rent alone, and a cut one goes on where it was", async () => {
  const vault = "77".repeat(32), other = "47".repeat(32), upload = registrationUpload(JSON.stringify({ op: "register", record: "ab".repeat(1400), signature: "02", attestation: null }));
  assert.equal(upload.parts.length, 3);
  const { wallet, ledger } = played({ batches: 2 });
  wallet.network = async () => ({ ...network, vault, proved: true });
  const played1 = wallet.core.call, inboxAt = n => (0x90 + n).toString(16).repeat(32), sent = [];
  wallet.core.call = r => r.vaultV3 ? { inboxSeq: String(sent.length), inbox: inboxAt(Number(r.vaultV3.seq ?? sent.length)) } : played1(r);
  const payer = { publicKey: ME, sign: async tx => tx.slice(0, -128) + "ab".repeat(64) }, going = { assertCurrent() {} };
  const original = { account: Solana.prototype.account, blockhash: Solana.prototype.blockhash, send: Solana.prototype.send };
  try {
    Solana.prototype.account = async () => ({ owner: address58(network.bridge), data: new Uint8Array(1) });
    Solana.prototype.blockhash = async () => base58;
    Solana.prototype.send = async tx => {
      const b = Buffer.from(tx), data = b.subarray(218, -64);
      assert.deepEqual([[...b.subarray(0, 4)], b[210], [...b.subarray(214, 218)]], [[129, 1, 0, 2], 4, [0, 1, 2, 3]]);
      assert.deepEqual([data.length, data[0], data.readUInt32LE(105)], [b.readUInt16LE(212), 2, 3]);
      // No lamports go in, and the rent comes back to whoever paid it.
      assert.equal(data.readBigUInt64LE(33), 0n);
      assert.equal(data.subarray(41, 73).toString("hex"), ME);
      assert.equal(data.subarray(113).toString("hex"), upload.parts[sent.length]);
      sent.push(data);
      return "confirmed";
    };
    const custody = await ledger.custody();
    // What changes while the payer signs stops it before anything is sent.
    let open = true;
    const during = change => custody.enqueueRegistration(upload, { ...payer, async sign(tx) { change(this); return payer.sign(tx); } }, { assertCurrent() { if (!open) throw new Error("page closed"); } });
    await assert.rejects(during(() => { open = false; }), /page closed/);
    open = true;
    await assert.rejects(during(p => { p.publicKey = other; }), /Changed vault or payer/);
    const pinned = wallet.network;
    await assert.rejects(during(() => { wallet.network = async () => ({ ...network, vault: other, proved: true }); }), /Changed vault or payer/);
    wallet.network = pinned;
    // A payer that signs all at once, and changes one.
    let alter = true;
    const grouped = { ...payer, signAll: async txs => { const all = await Promise.all(txs.map(payer.sign)); if (alter) all[1] = "00" + all[1].slice(2); return all; } };
    await assert.rejects(custody.enqueueRegistration(upload, grouped, going), /signed upload changed/);
    assert.equal(sent.length, 0);
    alter = false;
    assert.equal((await custody.enqueueRegistration(upload, grouped, going)).inboxSeq, "2");
    assert.equal(sent.length, 3);

    // The page closes when the first part is there. Where it was is told, and the others go in later.
    sent.length = 0;
    const send = Solana.prototype.send, told = [];
    Solana.prototype.send = async tx => { const s = await send(tx); open = false; return s; };
    await assert.rejects(custody.enqueueRegistration(upload, payer, { assertCurrent() { if (!open) throw new Error("page closed"); },
      async beforeFirst(seq) { told.push("from " + seq); }, async confirmed(next) { told.push(next); } }), /Reconcile upload/);
    Solana.prototype.send = send;
    assert.deepEqual([told, sent.length], [["from 0", 1], 1]);
    await assert.rejects(custody.resumeUpload(upload, 0, payer, () => {}, async () => {}), /No part is left/);
    await custody.resumeUpload(upload, 1, payer, () => {}, async (next, entry) => { told.push([next, entry.inboxSeq]); });
    assert.deepEqual([told.slice(2), sent.length], [[[2, "1"], [3, "2"]], 3]);

    // How far an upload is, by what is in the inbox.
    const entry = payload => Buffer.concat([Buffer.from("SSQINBOX"), Buffer.alloc(192), Buffer.from(payload, "hex")]), there = new Map();
    let count = 0, taken = 0;
    wallet.core.call = r => r.vaultV3 ? { inboxSeq: String(count), consumedSeq: String(taken), inbox: inboxAt(Math.min(Number(r.vaultV3.seq ?? count), 9)) } : played1(r);
    Solana.prototype.account = async a => a === address58(vault) ? { owner: address58(network.bridge), data: new Uint8Array(1) } : there.has(a) ? { owner: address58(network.bridge), data: there.get(a) } : null;
    const put = (n, payload) => there.set(address58(inboxAt(n)), entry(payload)), at = from => custody.uploadProgress(upload, from);
    assert.deepEqual(await at(), { next: 0 });
    count = 1; put(0, upload.parts[0]);
    assert.deepEqual(await at(), { next: 1, manifestSeq: "0" });
    // Behind five hundred entries of others only the place that was kept finds it.
    count = 500; put(2, "00".repeat(40));
    assert.deepEqual([await at(), await at(0n), await at(2n), await at(3n), await at(500n)], [{ next: 0 }, { next: 1, manifestSeq: "0" }, { next: 0, absent: true }, { next: 0 }, { next: 0 }]);
    // An entry that a batch took in is closed, and is not one that never came.
    there.delete(address58(inboxAt(0))); taken = 1;
    assert.deepEqual(await at(0n), { next: 1, manifestSeq: "0", consumed: true });
    taken = 0; put(0, upload.parts[0]); put(1, upload.parts[1]); put(2, upload.parts[2]);
    assert.deepEqual(await at(0n), { next: 3, manifestSeq: "0" });

    // An upload that is not what it goes by is not signed for.
    let signed = 0;
    const counting = { ...payer, sign: async tx => { signed++; return payer.sign(tx); } };
    for (const parts of [upload.parts.with(1, upload.parts[1] + "00"), [upload.parts[0], upload.parts[2], upload.parts[1]], upload.parts.slice(0, 2)])
      await assert.rejects(custody.enqueueRegistration({ id: upload.id, parts }, counting, going), /Invalid directory upload/);
    await assert.rejects(custody.enqueueRegistration({ ...upload, id: "00".repeat(32) }, counting, going), /Invalid directory upload/);
    // Nor one whose parts all agree on a name that is not of its manifest.
    const lie = "00".repeat(32);
    await assert.rejects(custody.enqueueRegistration({ id: lie, parts: upload.parts.map(p => p.replace(upload.id, lie)) }, counting, going), /Invalid directory upload/);
    assert.equal(signed, 0);
  } finally { Object.assign(Solana.prototype, original); }
});

test("takeName reads scoped paths and web handles by their own rules, and a bare handle by the strictest", async () => {
  assert.throws(() => named("org/pay"), /3 to 63/);
  assert.throws(() => named("alice.bsky.social"), /3 to 63/);
  assert.deepEqual(namedV2("@org/pay", { mode: "scoped_public" }), { name: "org/pay" });
  assert.deepEqual(namedV2("@org/agent", { mode: "scoped_secret" }), { name: "org/agent" });
  assert.deepEqual(namedV2("alice.bsky.social", { mode: "web_attested" }), { name: "alice.bsky.social", origin: "bsky.network" });
  assert.deepEqual(namedV2("ember.software", { mode: "web_attested" }), { name: "ember.software", origin: "ember.software" });
  assert.deepEqual(namedV2("github:alice", { mode: "web_attested" }), { name: "alice", origin: "github.com" });
  assert.deepEqual(namedV2("web:ember.software/ember_arlynx", { mode: "web_attested" }), { name: "ember_arlynx", origin: "ember.software" });
  assert.throws(() => namedV2("github:alice", { mode: "web_attested", evaluation: { origin: "bsky.network" } }), /does not match/);
  assert.throws(() => namedV2("org//pay", { mode: "scoped_public" }), /scoped path/);
  assert.throws(() => namedV2("org/pay", { mode: "global_handle" }), /3 to 63/);

  const dirKey = "ab".repeat(32);
  const approved = [];
  const net = {
    batches: 2,
    state: { venueProofs: [{ venue: "directoryV2", address: dirKey, proofMode: "l1_proof" }] },
  };
  const { wallet } = played(net);
  wallet.network = async () => ({ ...network, proved: true });
  wallet.approve = async r => {
    approved.push(r.name);
    return {
      name: r.name.name,
      v2: { record: "deadbeef", signature: "cafebabe", principalPin: "11".repeat(32), nameKey: "22".repeat(50), webChallenge: "33".repeat(32) },
    };
  };
  wallet.approveEvaluatedName = async (r, ev) => {
    approved.push({ ...r.name, evaluatedOrigin: ev.origin });
    return {
      name: r.name.name,
      v2: { record: "deadbeef", signature: "cafebabe", principalPin: "11".repeat(32), nameKey: "22".repeat(50), webChallenge: "33".repeat(32), webTag: "44".repeat(50) },
    };
  };
  const baseFetch = globalThis.fetch;
  globalThis.fetch = async (url, init) => {
    const p = new URL(url).pathname;
    if (p === "/names/v2") return Response.json({ ok: directoryAt(dirKey, "101") });
    if (p === "/names/v2/submit") {
      net.batches++;
      return Response.json({ ok: { seq: net.batches - 1, promised: true } });
    }
    return baseFetch(url, init);
  };
  const ledger = new Ledger(wallet, { find: async () => null });
  await assert.rejects(async () => ledger.takeName("@org/pay", { mode: "global_handle" }), /3 to 63/);
  const scoped = await ledger.takeName("@org/pay", { mode: "scoped_public" });
  assert.match(scoped.detail, /@1{64}\/org\/pay/);
  await ledger.takeName("@org/agent", { mode: "scoped_secret", salt: "42".repeat(32) });
  await ledger.takeName("alice.bsky.social", {
    mode: "web_attested",
    evaluation: { committee: "55".repeat(50), params: new Uint8Array(), ticket: "ff", evaluate: async () => new Uint8Array() },
    proveWeb: async () => "proof-bsky",
  });
  await ledger.takeName("github:alice", {
    mode: "web_attested",
    evaluation: { committee: "55".repeat(50), params: new Uint8Array(), ticket: "ff", evaluate: async () => new Uint8Array() },
    proveWeb: async () => "proof-gh",
  });
  await ledger.takeName("ember.software", {
    mode: "web_attested",
    evaluation: { committee: "55".repeat(50), params: new Uint8Array(), ticket: "ff", evaluate: async () => new Uint8Array() },
    proveWeb: async () => "proof-domain",
  });
  assert.equal(approved[0].name, "org/pay");
  assert.equal(approved[1].name, "org/agent");
  assert.equal(approved[2].name, "alice.bsky.social");
  assert.equal(approved[2].origin, "bsky.network");
  assert.equal(approved[2].evaluatedOrigin, "bsky.network");
  assert.equal(approved[3].name, "alice");
  assert.equal(approved[3].origin, "github.com");
  assert.equal(approved[3].evaluatedOrigin, "github.com");
  assert.equal(approved[4].name, "ember.software");
  assert.equal(approved[4].origin, "ember.software");
  assert.equal(approved[4].evaluatedOrigin, "ember.software");
});

test("mergeNotes waits past cached /state, stops cleanly on cutoff, and cascades exit and swap (including around open-order notes)", async () => {
  let holdings = [
    { commitment: "aa".repeat(32), leafIndex: "0", asset: "0", amount: "4000000", spent: false },
    { commitment: "bb".repeat(32), leafIndex: "1", asset: "0", amount: "3000000", spent: false },
    { commitment: "cc".repeat(32), leafIndex: "2", asset: "0", amount: "5000000", spent: false },
  ];
  const openOffer = { id: "o1", at: 1, title: "Private swap", status: "done", detail: "", offer: { sell: false, amount: "5000000", least: "1", intent: "dd".repeat(32), nullifier: "ee".repeat(32), until: "99" } };
  const leaves = ["aa".repeat(32), "bb".repeat(32), "cc".repeat(32)];
  const spent = [];
  let pendingLeaves = [], pendingSpent = [], staleReads = 0, seqCounter = 0;
  const net = { batches: 2, exits: { 2: [pays(10000000)] }, state: { of: { account: h(32), asset: "7", pool: h(50), leaves, spent, records: [], exit: { legs: true }, proofMode: "l1_proof" } } };
  const { wallet, ledger } = played(net, [openOffer]);
  wallet.network = async () => ({ ...network, flow: { keeper: "http://keeper.test" } });
  const baseFetch = globalThis.fetch;
  const renews = [], exits = [];
  globalThis.fetch = async (url, init) => {
    const p = new URL(url).pathname;
    if (p === "/state") {
      if (staleReads > 0) {
        staleReads--;
      } else if (pendingLeaves.length || pendingSpent.length) {
        leaves.push(...pendingLeaves); spent.push(...pendingSpent);
        pendingLeaves = []; pendingSpent = [];
      }
      return baseFetch(url, init);
    }
    if (p === "/renew") {
      const body = JSON.parse(init.body);
      renews.push(body);
      net.batches++;
      if (body.kept?.commitment) pendingLeaves.push(body.kept.commitment);
      pendingSpent.push(body.spend);
      staleReads = 1; // simulate 1 s /state cache returning pre-renew state once
      return Response.json({ ok: { seq: String(net.batches - 1), commitment: body.kept?.commitment } });
    }
    if (p === "/exit") { exits.push(JSON.parse(init.body)); net.batches++; return Response.json({ ok: { seq: String(net.batches - 1) } }); }
    return baseFetch(url, init);
  };
  wallet.holdings = async of => holdings.filter(x => !of.spent.includes(x.nullifier ?? ""));
  const approved = [];
  let failOnStep = -1, renewStep = 0;
  wallet.approve = async req => {
    approved.push(req);
    if (req.shieldedRenew) {
      if (renewStep === failOnStep) { renewStep++; throw new Error("cut off mid-merge"); }
      renewStep++;
      const avail = holdings.filter(x => !x.spent && x.asset === req.shieldedRenew.asset && !req.shieldedRenew.avoid?.includes(x.nullifier));
      if (avail.length < 2) throw new Error("need at least 2 unspent notes of this asset to merge");
      avail.sort((a, b) => (BigInt(a.amount) < BigInt(b.amount) ? -1 : 1));
      const [n0, n1] = avail;
      seqCounter++;
      const nf = String(seqCounter).padStart(2, "0").repeat(32);
      const cm = ("f" + String(seqCounter).padStart(1, "0")).repeat(32);
      n0.spent = true; n1.spent = true;
      holdings = [
        ...holdings.filter(x => !x.spent),
        { commitment: cm, leafIndex: String(10 + seqCounter), asset: n0.asset, amount: String(BigInt(n0.amount) + BigInt(n1.amount)), spent: false },
      ];
      return { spend: nf, nullifier: nf, payout: { commitment: cm }, change: { commitment: "0a".repeat(32) } };
    }
    if (req.shieldedExit) {
      const avail = holdings.filter(x => !x.spent && x.asset === "0" && !req.shieldedExit.avoid?.includes(x.nullifier)).sort((a, b) => (BigInt(a.amount) < BigInt(b.amount) ? 1 : -1));
      const topTwo = BigInt(avail[0]?.amount ?? "0") + BigInt(avail[1]?.amount ?? "0");
      const need = BigInt(req.shieldedExit.lamports) + BigInt(req.shieldedExit.fee);
      if (topTwo < need && avail.reduce((s, x) => s + BigInt(x.amount), 0n) >= need) {
        throw new Error("your wallet holds enough across unspent notes, but no 1 or 2 notes cover it; merge notes first");
      }
      assert.ok(topTwo >= need, "exit must be coverable by <= 2 free notes");
      return { spend: "02", change: { commitment: "00".repeat(32) } };
    }
    if (req.submitFlowOrder) {
      const avail = holdings.filter(x => !x.spent && x.asset === "0" && !req.submitFlowOrder.avoid?.includes(x.nullifier)).sort((a, b) => (BigInt(a.amount) < BigInt(b.amount) ? 1 : -1));
      const topTwo = BigInt(avail[0]?.amount ?? "0") + BigInt(avail[1]?.amount ?? "0");
      const need = BigInt(req.submitFlowOrder.amount);
      if (topTwo < need && avail.reduce((s, x) => s + BigInt(x.amount), 0n) >= need) {
        throw new Error("your wallet holds enough across unspent notes, but no 1 or 2 notes cover it; merge notes first");
      }
      assert.ok(topTwo >= need, "swap must be coverable by <= 2 free notes");
      return { spend: "00".repeat(160), nullifier: "77".repeat(32), until: "99", settled: { waits: true } };
    }
    throw new Error("unexpected request");
  };

  // N1 + N2: mergeNotes waits past stale /state, and stops cleanly around open-offer note.
  holdings[2].nullifier = "ee".repeat(32);
  const merged = await ledger.mergeNotes("0", 1);
  assert.equal(merged.status, "done");
  assert.equal(renews.length, 1);
  assert.deepEqual([renews[0].kept.commitment, renews[0].rest.commitment], ["f1".repeat(32), "0a".repeat(32)], "the merged note, and a second record as every renewal has");
  assert.deepEqual(approved[0].shieldedRenew.avoid, ["ee".repeat(32)]);

  // Open-order note [5 (in open order), 3, 1, 1] with swap for 4.5: topTwo(all)=8 >= 4.5 so #ensureCoverable
  // does not pre-merge, submitFlowOrder refuses with "merge notes first", and swap() auto-merges 1+1 -> 2 avoiding 5.
  holdings = [
    { commitment: "e1".repeat(32), leafIndex: "0", asset: "0", amount: "5000000", spent: false, nullifier: "ee".repeat(32) },
    { commitment: "e2".repeat(32), leafIndex: "1", asset: "0", amount: "3000000", spent: false },
    { commitment: "e3".repeat(32), leafIndex: "2", asset: "0", amount: "1000000", spent: false },
    { commitment: "e4".repeat(32), leafIndex: "3", asset: "0", amount: "1000000", spent: false },
  ];
  const beforeAvoidSwap = renews.length;
  const avoidSwapped = await ledger.swap(false, 4_500_000n, 1n, undefined, true);
  assert.equal(avoidSwapped.status, "done");
  assert.equal(renews.length - beforeAvoidSwap, 1, "merged free 1+1 -> 2 around open-order note 5");
  assert.ok(holdings.some(h => h.nullifier === "ee".repeat(32) && !h.spent), "open-order note 5 was untouched");

  // Five unequal notes cut off half-way: first merge commits, second fails -> total value conserved -> retry exits all.
  holdings = [
    { commitment: "11".repeat(32), leafIndex: "0", asset: "0", amount: "1000000", spent: false },
    { commitment: "22".repeat(32), leafIndex: "1", asset: "0", amount: "2000000", spent: false },
    { commitment: "33".repeat(32), leafIndex: "2", asset: "0", amount: "3500000", spent: false },
    { commitment: "44".repeat(32), leafIndex: "3", asset: "0", amount: "5000000", spent: false },
    { commitment: "55".repeat(32), leafIndex: "4", asset: "0", amount: "8500000", spent: false },
  ]; // sum = 20_000_000 lamports
  failOnStep = renewStep + 1;
  await assert.rejects(() => ledger.exit(base58, 19_995_000n), /cut off mid-merge/);
  const midSum = holdings.reduce((s, x) => s + BigInt(x.amount), 0n);
  assert.equal(midSum, 20_000_000n, "mid-merge interruption loses zero lamports");
  assert.equal(holdings.length, 4, "first merge succeeded cleanly");

  // Retry finishes the remaining merges and exits the full 19_995_000 lamports (+ 5,000 fee).
  failOnStep = -1;
  net.exits[net.batches + 2] = [pays(19_995_000)];
  const exited = await ledger.exit(base58, 19_995_000n);
  assert.equal(exited.status, "done");
  assert.equal(exits.length, 1);

  // Four unequal notes traded in one swap call: cascades 2 merges then submits flow order for full sum.
  holdings = [
    { commitment: "a1".repeat(32), leafIndex: "0", asset: "0", amount: "1200000", spent: false },
    { commitment: "a2".repeat(32), leafIndex: "1", asset: "0", amount: "2300000", spent: false },
    { commitment: "a3".repeat(32), leafIndex: "2", asset: "0", amount: "3400000", spent: false },
    { commitment: "a4".repeat(32), leafIndex: "3", asset: "0", amount: "4100000", spent: false },
  ]; // sum = 11_000_000 lamports
  const beforeSwapRenews = renews.length;
  const swapped = await ledger.swap(false, 11_000_000n, 1n, undefined, true);
  assert.equal(swapped.status, "done");
  assert.equal(renews.length - beforeSwapRenews, 2, "4-note full-sum swap cascades 2 merges before submitFlowOrder");
});

test("opening an account retries automatically on node restart, waits on 400 Place, and never resends after a receipt", async () => {
  // Case 1: first send meets 503 'the node is stopping', then next() meets 503, then succeeds on retry.
  {
    const net = { batches: 4 };
    const { wallet, ledger } = played(net);
    wallet.madeOneTime = async () => {};
    const baseFetch = globalThis.fetch;
    let submits = 0, nexts = 0;
    globalThis.fetch = async (url, init) => {
      const p = new URL(url).pathname;
      if (p === "/next" && ++nexts === 2) return new Response(JSON.stringify({ error: "the node is stopping" }), { status: 503 });
      if (p === "/submit" && ++submits === 1) return new Response(JSON.stringify({ error: "the node is stopping" }), { status: 503 });
      if (p === "/light/account/" + HERE && submits < 2) return new Response(JSON.stringify({ error: "the node is stopping" }), { status: 503 });
      return baseFetch(url, init);
    };
    const e = await hurried(() => ledger.open());
    assert.equal(e.status, "done");
    assert.equal(submits, 2);
  }
  // Case 2: first send ran in the open batch, answer was lost (503), second send gets 400 'Place',
  // and the account only becomes readable two batches / several polls later -> must wait and succeed.
  {
    const net = { batches: 4 };
    const { wallet, ledger } = played(net);
    wallet.madeOneTime = async () => {};
    const baseFetch = globalThis.fetch;
    let submits = 0, accountPolls = 0;
    globalThis.fetch = async (url, init) => {
      const p = new URL(url).pathname;
      if (p === "/submit") {
        submits++;
        if (submits === 1) return new Response(JSON.stringify({ error: "the node is stopping" }), { status: 503 });
        return new Response(JSON.stringify({ error: "Place" }), { status: 400 });
      }
      if (p === "/light/account/" + HERE) {
        accountPolls++;
        if (accountPolls < 5) return Response.json({ ok: null });
        net.batches = 6;
      }
      return baseFetch(url, init);
    };
    const e = await hurried(() => ledger.open());
    assert.equal(e.status, "done");
    assert.equal(submits, 2);
    assert.ok(accountPolls >= 5, `waited across polls until account appeared (${accountPolls})`);
  }
  // Case 3: submit returns a receipt { seq }, then #until sees 503 during node restart -> must NEVER send create_account a second time.
  {
    const net = { batches: 4 };
    const { wallet, ledger } = played(net);
    wallet.madeOneTime = async () => {};
    const baseFetch = globalThis.fetch;
    let submits = 0, stateReads = 0;
    globalThis.fetch = async (url, init) => {
      const p = new URL(url).pathname;
      if (p === "/submit") {
        submits++;
        return Response.json({ ok: { seq: 4 } });
      }
      if (p === "/state") {
        stateReads++;
        if (stateReads <= 2) return new Response(JSON.stringify({ error: "the node is stopping" }), { status: 503 });
        net.batches = 5;
      }
      return baseFetch(url, init);
    };
    const e = await hurried(() => ledger.open());
    assert.equal(e.status, "done");
    assert.equal(submits, 1, "must never resend create_account after receiving a receipt");
  }
  // Case 4: 400 'Place' where the account belongs to another key (mine: false) -> must refuse, not accept.
  {
    const net = { batches: 4 };
    const { wallet, ledger } = played(net);
    wallet.madeOneTime = async () => {};
    const origCall = wallet.core.call;
    wallet.core.call = r => r.verifyAccount
      ? { seq: "4", lamports: "0", asset: "0", tokens: "0", nonce: "0", commitment: h(50), mine: false, under: "ee".repeat(32), plain: false, held: null }
      : origCall(r);
    wallet.holdsKey = async () => false;
    const baseFetch = globalThis.fetch;
    globalThis.fetch = async (url, init) => {
      if (new URL(url).pathname === "/submit") return new Response(JSON.stringify({ error: "Place" }), { status: 400 });
      return baseFetch(url, init);
    };
    await assert.rejects(hurried(() => ledger.open()), /another key now/);
  }
});

test("a note not found while recordsWhole is false tells the user to wait instead of not found", async () => {
  const state = {
    of: { account: h(32), asset: "1", pool: "00".repeat(50), slack: ["0", "0"], floor: "0", epochSlots: "100", profile: "everyday80",
      exit: { verifier: h(32), key: h(32), tier: "1", legs: false }, proofMode: "l1_proof",
      recordsWhole: false, leaves: [], spent: [], records: [] },
    window: [], slot: "10",
  };
  const { wallet, ledger } = played({ batches: 4, state }, [
    { id: "o1", status: "done", offer: { intent: h(32), nullifier: h(32), sell: false, amount: "1000000", least: "1", until: "100" } },
  ]);
  wallet.holdings = async () => [];
  wallet.approve = async () => { throw new Error("no unspent note of this wallet has 0.005 SOL"); };
  await assert.rejects(ledger.exit(base58, 5_000_000n), /Wait a moment and try again/);
  await assert.rejects(ledger.renew("o1"), /Wait a moment and try again/);
  await assert.rejects(ledger.mergeNotes("0"), /Wait a moment and try again/);
  wallet.holdings = async () => { throw new Error("Incomplete payment history."); };
  const ov = await ledger.overview();
  assert.equal(ov.recordsWhole, false);
  assert.deepEqual(ov.notes, []);
  state.of.recordsWhole = true;
  wallet.holdings = async () => [];
  await assert.rejects(ledger.exit(base58, 5_000_000n), /no unspent note/);
  assert.equal((await ledger.overview()).recordsWhole, true);
});

test("overview checks only shown open links, not dozens of links at every refresh", async () => {
  const entries = Array.from({ length: 30 }, (_, i) => ({
    id: `link-${i}`, at: 1000 - i, title: "Sent by link", status: "done", seq: String(i + 1), detail: "",
    link: { seed: i.toString(16).padStart(64, "0"), lamports: "100000", taken: false },
  }));
  const { wallet, ledger } = played({ batches: 40 }, entries);
  const origCall = wallet.core.call;
  wallet.core.call = r => r.link ? { address: r.link.seed } : origCall(r);
  const baseFetch = globalThis.fetch;
  let linkAccountCalls = 0;
  globalThis.fetch = async (url, init) => {
    const p = new URL(url).pathname;
    if (p.startsWith("/light/account/") && !p.endsWith("/" + HERE)) linkAccountCalls++;
    return baseFetch(url, init);
  };
  const def = await ledger.overview();
  assert.equal(def.links.length, 30, "all 30 open links remain listed");
  assert.equal(linkAccountCalls, 5, "default overview checks only SHOWN_LINKS (5), not 30");
  linkAccountCalls = 0;
  const none = await ledger.overview({ checkLinks: 0 });
  assert.equal(none.links.length, 30);
  assert.equal(linkAccountCalls, 0, "checkLinks: 0 checks no open links when none are shown");
  linkAccountCalls = 0;
  const subset = await ledger.overview({ checkLinks: ["link-1", "link-4"] });
  assert.equal(subset.links.length, 30);
  assert.equal(linkAccountCalls, 2, "explicit link id list checks only those links");
  linkAccountCalls = 0;
  const all = await ledger.overview({ checkLinks: "all" });
  assert.equal(all.links.length, 30);
  assert.equal(linkAccountCalls, 30, "checkLinks: 'all' checks every open link when requested");
});

test("overview does not let failed link attempts spend the SHOWN_LINKS budget", async () => {
  const failed = Array.from({ length: 6 }, (_, i) => ({
    id: `failed-${i}`, at: 2000 - i, title: "Sent by link", status: "failed", detail: "not enough SOL",
    link: { seed: (0xf0 + i).toString(16).padStart(64, "0"), lamports: "100000", taken: false },
  }));
  const open = Array.from({ length: 5 }, (_, i) => ({
    id: `open-${i}`, at: 1000 - i, title: "Sent by link", status: "done", seq: String(i + 1), detail: "",
    link: { seed: (i + 1).toString(16).padStart(64, "0"), lamports: "100000", taken: false },
  }));
  const { wallet, ledger } = played({ batches: 40 }, [...failed, ...open]);
  const origCall = wallet.core.call;
  const claimedAddr = open[0].link.seed;
  wallet.core.call = r => {
    if (r.link) return { address: r.link.seed };
    if (r.verifyAccount?.account?.address === claimedAddr) {
      return { mine: false, held: null, plain: false, nonce: "1", commitment: h(50), lamports: "0" };
    }
    return origCall(r);
  };
  const baseFetch = globalThis.fetch;
  const checked = [];
  globalThis.fetch = async (url, init) => {
    const p = new URL(url).pathname;
    if (p.startsWith("/light/account/") && !p.endsWith("/" + HERE)) {
      const addr = p.split("/").pop();
      checked.push(addr);
      if (addr.startsWith("00000000000000000000000000000000000000000000000000000000000000f")) {
        return new Response(JSON.stringify({ ok: null }), { status: 200, headers: { "content-type": "application/json" } });
      }
    }
    return baseFetch(url, init);
  };
  const ov = await ledger.overview();
  assert.equal(checked.length, 5, "all 5 check slots go to real open links");
  assert.ok(checked.every(a => !a.endsWith("f0") && !a.endsWith("f5")), "failed pre-chain attempts are not queried");
  assert.equal(ov.links.find(l => l.id === "open-0")?.taken, true, "claimed first real link is detected despite prior failed attempts");
  assert.equal(ov.links.length, 5, "failed pre-chain attempts are not listed");
});

test("Ledger.#do preserves the action error when recording failure in activity throws", async () => {
  const { wallet, ledger } = played({
    batches: 4,
    state: {
      of: { account: h(32), asset: "1", pool: "00".repeat(50), slack: ["0", "0"], floor: "0", epochSlots: "100", profile: "everyday80",
        exit: { verifier: h(32), key: h(32), tier: "1", legs: false }, proofMode: "l1_proof",
        recordsWhole: true, leaves: [], spent: [], records: [] },
      window: [], slot: "10",
    },
  });
  wallet.network = async () => ({ ...network, flow: { keeper: "http://127.0.0.1:2", epochKey: h(32) } });
  const baseLists = wallet.lists();
  let failHistory = false;
  wallet.lists = () => ({
    get: async k => {
      if (failHistory) throw new Error("The wallet is locked.");
      return baseLists.get(k);
    },
    set: async (k, v) => {
      if (failHistory) throw new Error("The wallet is locked.");
      return baseLists.set(k, v);
    },
  });
  wallet.approve = async () => {
    failHistory = true;
    throw new Error("The wallet worker has closed.");
  };
  await assert.rejects(ledger.swap(false, 5_000_000n, 1_000_000n), /The wallet worker has closed/);
});

test("a bridged deposit verifies the token account's owner, mint, amount and authority before reporting credit", async () => {
  const { wallet, ledger } = played({ batches: 4 });
  const mint = "ab".repeat(32), ata = "cd".repeat(32), amount = 13_000_000n, program = "ef".repeat(32);
  let direct = false, solana = null, programs = [];
  wallet.network = async () => ({ ...network, solana, programs, oneTime: true, escape: { direct }, bridgedMints: [{ mint, decimals: 6, asset: "7" }] });
  const read = wallet.core.call, source = { mint, ata, amount, program };
  let held, sent = 0;
  const prior = [];
  wallet.core.call = r => r.verifyAccount?.account.address === ata
    ? { ...read(r), held, seq: prior.shift() ?? "4" }
    : r.verifyAccount ? { ...read(r), seq: "3" } : read(r);
  const send = async (n, payer, id, sign, expected) => {
    assert.deepEqual([n.vault, payer, id, expected], [network.vault, ME, mint, amount]);
    assert.equal(typeof sign, "function");
    sent++;
    return "paid";
  };
  const record = (owner = program, asset = mint, who = ME, n = amount) => {
    const data = Buffer.alloc(165);
    data.write(asset + who, "hex");
    data.writeBigUInt64LE(n, 64);
    data[108] = 1;
    return { data: data.toString("hex"), owner, number: "7" };
  };
  await assert.rejects(ledger.depositToken(mint, source, send), /registered/);
  direct = true;
  await assert.rejects(ledger.depositToken(PAID, source, send), /registered/);
  // Registering a mint alone cannot make the recipient ledger accept accounts.
  await assert.rejects(ledger.depositToken(mint, source, send), /returns incoming token accounts/);
  solana = network.solana;
  await assert.rejects(ledger.depositToken(mint, source, send), /returns incoming token accounts/);
  assert.equal(sent, 0);
  programs = [program];
  await assert.rejects(ledger.depositToken(mint, { ...source, amount: 0n }, send), /empty/);
  assert.equal(sent, 0);
  // Independent ledger replies for the same fixture, each starting at seq 3.
  for (held of [record(PAID), record(program, PAID), record(program, mint, PAID), record(program, mint, ME, amount - 1n)]) {
    await assert.rejects(ledger.depositToken(mint, source, send), /The token account on Solana² differs/);
    const [last] = await ledger.activity();
    assert.deepEqual([last.signature, last.status], ["paid", "unconfirmed"]);
  }
  held = record();
  prior.push("3"); // An old opening with identical contents cannot confirm a new deposit.
  const entry = await ledger.depositToken(mint, source, send);
  assert.deepEqual([sent, entry.seq, entry.signature, entry.status], [5, "4", "paid", "done"]);
});

test("a confirmed SOL deposit without verified credit retains its signature and stays unconfirmed", async t => {
  const { wallet, ledger } = played({ batches: 4 });
  wallet.network = async () => ({ ...network, oneTime: true });
  const read = wallet.core.call;
  wallet.core.call = r => r === "vault" ? { settled: "3" } : r.deposit ? "01" : read(r);
  t.mock.method(Solana.prototype, "account", async () => ({ owner: address58(network.bridge), data: Uint8Array.of(1) }));
  t.mock.method(Solana.prototype, "blockhash", async () => base58);
  let sends = 0, elapsed = 0;
  t.mock.method(Solana.prototype, "send", async () => { sends++; return "deposited"; });
  t.mock.method(Date, "now", () => sends ? elapsed += 100_000 : 0);
  await assert.rejects(ledger.deposit(1n, { publicKey: ME, sign: async tx => tx }), /Solana confirmed/);
  const [last] = await ledger.activity();
  assert.deepEqual([sends, last.signature, last.status], [1, "deposited", "unconfirmed"]);
});

test("a handle is leased from the Solana² balance, in the transaction that registers it", async t => {
  const original = globalThis.fetch;
  t.after(() => { globalThis.fetch = original; });
  const dirKey = "ab".repeat(32), treasury = "47".repeat(32), committee = "55".repeat(50), statement = "ef".repeat(50), ownerPin = "11".repeat(32);
  const net = {
    batches: 2,
    state: { venueProofs: [{ venue: "directoryV2", address: dirKey, proofMode: "l1_proof" }] },
  };
  const { wallet, store } = played(net);
  const tx = "cc".repeat(32), key = "42".repeat(50), digest = n => n.toString(16).padStart(64, "0");
  const place = { key, mode: 2, owner: ownerPin, account: HERE, solana: ME, sequence: "1", expiry: "1009" };
  let mismatch = {}, override = {}, readFailure = false, truncated = false, checked = 0, blind = 0, atSubmit, replay;
  let wire = {}, pins = {}, batchesRead = 0, openings = 0, afterCheck;
  const leg = (who, amount, nonce, signed) => {
    const data = Buffer.alloc(36 * 8);
    Buffer.from(who, "hex").copy(data);
    Buffer.from(wire.key ?? changeObj?.next ?? h(32), "hex").copy(data, 32);
    data.writeBigUInt64LE(nonce, 9 * 8);
    data.writeBigInt64LE(amount, 28 * 8);
    data.writeBigUInt64LE(signed ? 1n + ((wire.until ?? 73n) << 11n) : 0n, 31 * 8);
    return item(8, data.toString("hex"));
  };
  const body = () => word(0).repeat(20) + item(6, (wire.tx ?? tx) + word(0).repeat(8)) +
    leg(HERE, -1000000n, wire.nonce ?? 5n, true) + leg(dirKey, 0n, 0n, false) +
    item(9, (wire.treasury ?? treasury) + word(0).repeat(8) + word(1000000) + word(0).repeat(3)) +
    item(10, word(0).repeat(4)) + item(3, "");
  let balance = "9000000", quoteLamports = "1000000", submitError = null, changeObj = null;
  let foundResult = { name: "alice", account: HERE, solana: ME, owner: ownerPin, changes: "1", petname: null, warning: null };
  const updateCalls = [], submitted = [], offered = [];
  let last;
  wallet.network = async () => ({ ...network, oneTime: true, proved: true, ...pins });
  wallet.directoryQuote = async () => ({
    committee, total: 3, threshold: 2, nextSlot: "7", slot: "9",
    web: false, treasury, lamports: quoteLamports, slots: "1000", graceSlots: "24",
  });
  const baseCall = wallet.core.call;
  wallet.core.call = (r, blob) => {
    if (r.verifyLight) return { ...baseCall(r), digest: digest(net.batches - 1), instance: network.instance };
    if (r.verifyBatch) {
      if (truncated) throw new Error("No verified batch");
      checked++;
      return { seq: String(blob[0]), digest: digest(blob[0]), instance: network.instance };
    }
    return r.verifyAccount ? { mine: true, held: null, plain: false, nonce: "3", commitment: h(50), under: h(32), lamports: balance } : baseCall(r);
  };
  const header = Buffer.alloc(340);
  header[0] = 1; header[1] = 2; header.writeBigUInt64LE(7n, 4); header.writeBigUInt64LE(1n, 62); header.writeBigUInt64LE(1009n, 70);
  header.fill(0x42, 12, 62); header.fill(0x11, 78, 110);
  const record = header.toString("hex"), signature = "02", attestation = "aa".repeat(16);
  wallet.approveEvaluatedName = async (request, ev) => {
    blind++;
    assert.equal(ev.committee, committee);
    assert.equal(request.name.v2.expiry, "1009");
    assert.equal(request.name.v2.toprfKeyCommit, committee);
    return {
      v2: {
        record, signature, attestation, statement,
        nameKey: key, principalPin: ownerPin,
      },
    };
  };
  wallet.approve = async req => {
    assert.ok(req.update, "direct lease must approve an update request");
    updateCalls.push(req.update);
    return {
      from: HERE,
      auth: ["bb".repeat(32)],
      change: changeObj,
      until: "73",
      tx, uses: [{ account: HERE, nonce: "5" }],
    };
  };
  const baseFetch = globalThis.fetch;
  globalThis.fetch = async (url, init) => {
    const p = new URL(url).pathname;
    if (p === "/names/v2") return Response.json({ ok: directoryAt(dirKey, "1000000", committee) });
    if (p === "/names/v2/submit") {
      const parsed = JSON.parse(init.body);
      submitted.push(parsed); last = init.body;
      atSubmit = structuredClone(store);
      if (submitError) return submitError();
      net.batches++;
      return Response.json({ ok: { seq: net.batches - 1, promised: true } });
    }
    if (p.startsWith("/light/batch/")) {
      batchesRead++;
      const seq = Number(p.split("/").pop());
      return Response.json({ ok: { handoffs_hex: "", header_hex: seq.toString(16).padStart(2, "0"), cert_hex: "00".repeat(12),
        availability_hex: "00".repeat(55), data_hex: body(), exits: [] } });
    }
    return baseFetch(url, init);
  };

  // The first certified snapshot returned after the batch still lacks the lease.
  let reads = 0;
  let query;
  const reader = {
    async find(name) {
      query = name;
      if (++reads === 1 || !foundResult) return null;
      if (readFailure) { readFailure = false; throw new Error("snapshot refreshing"); }
      return { ...foundResult, name, receipt: { batch: String(replay ?? net.batches - 1), bytes: Uint8Array.of(1) } };
    },
    async check(header) {
      const seq = parseInt(header, 16);
      openings++;
      const answer = { instance: network.instance, header: digest(seq), batch: String(seq), name: { handle: query },
        path: [], slot: "", place: { ...place, owner: foundResult.owner, ...mismatch }, ...override };
      afterCheck?.();
      return answer;
    },
  };
  const ledger = new Ledger(wallet, reader);
  const evaluation = { automatic: true, committee };

  // 1. Happy path: signs What::DirectoryLease with fee=0, submits atomic lease_payment, verifies resolved.owner === principalPin, remembers @alice.
  const entry = await ledger.takeName("alice", { mode: "global_handle", evaluation, offerInbox: u => offered.push(u) });
  assert.equal(entry.status, "done");
  assert.equal(entry.moved, "-1000000");
  assert.equal(entry.detail, "Registered @alice.");
  assert.equal(reads, 2, "read the certified record again without another payment");
  assert.deepEqual([batchesRead, openings], [1, 1], "reuse only the payment header across the transient miss");
  assert.equal(updateCalls.length, 1);
  assert.equal(updateCalls[0].lamports, 1_000_000n);
  assert.equal(updateCalls[0].fee, 0n);
  assert.equal(updateCalls[0].maxFee, 0n);
  assert.deepEqual(updateCalls[0].what, { directoryLease: { directory: dirKey, treasury, statement } });
  assert.equal(submitted.length, 1);
  assert.equal(submitted[0].op, "register");
  assert.equal(submitted[0].attestation, attestation);
  assert.equal(submitted[0].lease_payment.payer, HERE);
  assert.equal(submitted[0].lease_payment.pay_salt_seed, updateCalls[0].salt);
  assert.deepEqual(submitted[0].lease_payment.auth, ["bb".repeat(32)]);
  assert.equal(submitted[0].lease_payment.change, undefined);
  assert.equal(submitted[0].lease_payment.until, 73);
  const remembered = () => store.get("names").map(x => x.name);
  assert.deepEqual(remembered(), ["alice"]);
  assert.equal(entry.seq, "2");
  assert.ok(checked > 0);
  assert.equal(atSubmit.get("activity")[0].lease.tx, tx);
  assert.equal(atSubmit.get("activity")[0].lease.nonce, "5", "the actual signed nonce may skip keys");
  assert.equal(atSubmit.get("activity")[0].lease.principalPin, ownerPin);
  assert.equal(atSubmit.get("name-registrations")[0].operation, last);
  assert.deepEqual(store.get("name-registrations"), []);
  assert.doesNotMatch(JSON.stringify(store.get("activity")), /pay_salt_seed|signature|auth|attestation|operation/);
  assert.equal(offered.length, 0);

  // 2. Key rollover: forwards change: { next, auth } inside lease_payment.
  changeObj = { account: HERE, next: "dd".repeat(32), auth: "ee".repeat(32) };
  await ledger.takeName("bob", { mode: "global_handle", evaluation });
  assert.deepEqual([batchesRead, reads, openings], [2, 3, 2], "one batch fetch, one lookup and one independent opening per ordinary lease");
  assert.deepEqual(submitted.at(-1).lease_payment.change, { next: "dd".repeat(32), auth: "ee".repeat(32) });
  changeObj = null;

  // 3. P1 refusal (KeyTaken): rejects cleanly, never remembers handle, and offers no other way.
  submitError = () => Response.json({ error: "registration refused: KeyTaken" }, { status: 400 });
  await assert.rejects(ledger.takeName("taken", { mode: "global_handle", evaluation, offerInbox: u => offered.push(u) }), /KeyTaken/);
  assert.ok(!remembered().includes("taken"));
  assert.equal(offered.length, 0);

  assert.equal((await ledger.activity())[0].status, "failed");
  assert.deepEqual(store.get("name-registrations"), []);
  const sign = wallet.approve;
  wallet.approve = async () => { throw new Error("Declined"); };
  await assert.rejects(ledger.takeName("decline", { mode: "global_handle", evaluation }), /Declined/);
  wallet.approve = sign;
  assert.equal(submitted.length, 3);

  const take = name => ledger.takeName(name, { mode: "global_handle", evaluation, offerInbox: u => offered.push(u) });
  // 4. Both overload and a lost request keep the original operation, never a new signature.
  for (const [name, lost] of [["carol", () => Response.json({ error: "sequencer overloaded" }, { status: 503 })],
    ["dawn", () => { throw new TypeError("fetch failed"); }]]) {
    submitError = lost; offered.length = 0;
    const before = submitted.length, result = await take(name);
    assert.equal(result.status, "unconfirmed");
    assert.equal(result.moved, undefined);
    assert.deepEqual(offered.map(uploaded), ["DRGNAM02" + last]);
    assert.equal(JSON.parse(last).lease_payment.payer, HERE);
    assert.equal(uploaded(await new Ledger(wallet, reader).nameInbox(result.id)), "DRGNAM02" + last);
    const signs = [blind, updateCalls.length];
    await assert.rejects(take(name), /saved registration/);
    assert.deepEqual([blind, updateCalls.length], signs);
    assert.equal(submitted.length, before + 1);
    assert.ok(kept([...Array(40).fill({}), result]).includes(result));
  }
  submitError = null;
  offered.length = 0;

  // 5. An acknowledgement, an owner or an advance of the nonce alone is insufficient.
  const alice = foundResult;
  foundResult = null;
  const unseen = await take("unseen");
  assert.equal(unseen.status, "unconfirmed");
  assert.equal(unseen.moved, "-1000000");
  assert.ok(!remembered().includes("unseen"));
  foundResult = { ...alice, owner: "99".repeat(32) };
  const stolen = await take("stolen");
  assert.equal(stolen.status, "unconfirmed");
  assert.match(stolen.detail, /another owner/);
  assert.ok(!remembered().includes("stolen"));
  assert.equal(offered.length, 0);
  foundResult = alice;
  // The lease ran in the first batch. Its genuine opening is stale after a transfer.
  replay = net.batches;
  submitError = () => { net.batches += 2; throw new TypeError("connection closed"); };
  const stale = await take("transfer");
  assert.deepEqual([stale.status, stale.seq, stale.moved], ["unconfirmed", String(replay), "-1000000"]);
  assert.ok(!remembered().includes("transfer"));
  replay = undefined;
  submitError = null;
  foundResult = { ...alice, owner: "99".repeat(32) };
  const counts = [submitted.length, blind, updateCalls.length];
  const changed = await ledger.checkName(stale.id);
  assert.equal(changed.status, "unconfirmed");
  assert.match(changed.detail, /another owner/);
  assert.equal(changed.seq, stale.seq);
  assert.deepEqual([submitted.length, blind, updateCalls.length], counts);
  assert.ok(!remembered().includes("transfer"));
  await assert.rejects(ledger.nameInbox(stale.id), /Check the registration/);
  foundResult = alice;
  // An owner can change while the private check is running. Read the new head afresh.
  const prior = [batchesRead, reads, openings, submitted.length];
  afterCheck = () => {
    afterCheck = undefined;
    net.batches++;
    foundResult = { ...alice, owner: "99".repeat(32) };
  };
  const turnover = await take("turnover");
  assert.deepEqual([turnover.status, turnover.moved], ["unconfirmed", "-1000000"]);
  assert.match(turnover.detail, /another owner/);
  assert.ok(!remembered().includes("turnover"));
  assert.deepEqual([batchesRead, reads, openings, submitted.length], prior.map((n, i) => n + (i === 3 ? 1 : 2)));
  foundResult = alice;
  for (wire of [{ tx: ME }, { nonce: 3n }, { treasury: PAID }, { key: ME }, { until: 99n }]) {
    const name = "other" + net.batches, other = await take(name);
    assert.match(other.detail, /belongs to this wallet.*payment is unconfirmed/);
    assert.deepEqual([other.status, other.seq, other.moved], ["unconfirmed", undefined, undefined]);
    assert.ok(!remembered().includes(name));
  }
  wire = {};
  // A checked receipt for the wrong instance, header, key, expiry or destination cannot prove ownership.
  const verify = async () => {
    const name = "wrong" + net.batches, wrong = await take(name);
    assert.equal(wrong.status, "unconfirmed");
    assert.ok(!remembered().includes(name));
  };
  for (override of [{ instance: ME }, { header: ME }, { name: { handle: "alice" } }]) await verify();
  override = {};
  for (mismatch of [{ key: h(50) }, { expiry: "999" }, { account: PAID }, { sequence: "2" }]) await verify();
  mismatch = {};
  truncated = true;
  const missing = await take("truncated");
  assert.equal(missing.moved, undefined);
  assert.equal(missing.status, "unconfirmed");
  truncated = false;

  // 6. Pre-flight controls: insufficient balance refuses before TOPRF; mismatched certified quote refuses before signing.
  balance = "500000";
  const beforeUpdates = updateCalls.length;
  await assert.rejects(ledger.takeName("broke", { mode: "global_handle", evaluation }), /at least 1000000 lamports/);
  assert.equal(updateCalls.length, beforeUpdates);
  balance = "9000000";
  quoteLamports = "2000000";
  await assert.rejects(ledger.takeName("drift", { mode: "global_handle", evaluation }), /certified directory terms changed/);
  quoteLamports = "1000000";

  // Run the real Node POST and wallet sealing. The server applies it before losing its answer.
  store.clear();
  const reopen = db => {
    const disk = { get: async k => structuredClone(db.get(k)), set: async (k, v) => db.set(k, structuredClone(v)) };
    const core = { open() {}, lock() {}, call(r, bytes) {
      if (r === "account") return wallet.account;
      if (r === "storeKey") return h(32);
      return wallet.core.call(r, bytes);
    } };
    const w = new Wallet(core, disk, assert.fail, assert.fail);
    Object.assign(w, { network: wallet.network, pins: wallet.pins, oneTimeKey: wallet.oneTimeKey,
      approve: wallet.approve, approveEvaluatedName: wallet.approveEvaluatedName, directoryQuote: wallet.directoryQuote });
    return w;
  };
  const first = reopen(store), password = "temporary wallet passphrase";
  await first.create(await backupOf(new Uint8Array(32).fill(9)), password);
  const before = [blind, updateCalls.length, submitted.length];
  submitError = () => { net.batches++; throw new TypeError("accepted but connection lost"); };
  readFailure = true;
  offered.length = 0;
  const lost = await new Ledger(first, reader).takeName("recover", { mode: "global_handle", evaluation, offerInbox: u => offered.push(u) });
  await first.lock();
  assert.deepEqual([lost.status, lost.seq, lost.moved, lost.detail], ["done", String(net.batches - 1), "-1000000", "Registered @recover."]);
  assert.equal(offered.length, 0);
  assert.deepEqual([blind, updateCalls.length, submitted.length], before.map(n => n + 1));
  assert.doesNotMatch(JSON.stringify([...atSubmit]), /recover|pay_salt_seed|principalPin/);
  assert.ok(atSubmit.get("activity").ciphertext && atSubmit.get("name-registrations").ciphertext);

  // Start from precisely what was on disk inside fetch, before any reply or cleanup.
  const second = reopen(structuredClone(atSubmit)), fresh = () => new Ledger(second, reader);
  await second.unlock(password);
  const [pending] = await fresh().activity();
  assert.equal(pending.status, "unconfirmed");
  const seen = [blind, updateCalls.length, submitted.length, reads];
  for (pins of [{ instance: ME }, { anchor: ME }, { chain: ME }, { vault: ME }, { bridge: ME }]) {
    const other = fresh();
    assert.deepEqual((await other.overview()).names, []);
    await assert.rejects(other.nameInbox(pending.id), /original wallet/);
    await assert.rejects(other.checkName(pending.id), /original wallet/);
  }
  assert.deepEqual([blind, updateCalls.length, submitted.length, reads], seen);
  pins = {};
  const recovered = await fresh().overview();
  assert.deepEqual(recovered.names, ["recover"]);
  assert.equal(recovered.activity.length, 1);
  assert.deepEqual([recovered.activity[0].id, recovered.activity[0].status, recovered.activity[0].moved], [pending.id, "done", "-1000000"]);
  assert.deepEqual(await second.lists().get("name-registrations"), []);
  assert.deepEqual((await fresh().overview()).names, ["recover"]);
  pins = { instance: ME };
  assert.deepEqual((await fresh().overview()).names, []);
  assert.deepEqual([blind, updateCalls.length, submitted.length], seen.slice(0, 3));
  assert.equal(reads, seen[3] + 1, "only the pending registration triggers a fresh read on reload");
  await second.lock();
});

test("a payment to a name is a private note: the payee's record is kept and the payer's change is the rest", async () => {
  const PAYMENT = "a7".repeat(1584), OWNER = "11".repeat(32), POOL = h(32), alice = { name: "alice", account: HERE, solana: ME, payment: PAYMENT, owner: OWNER, changes: "1", petname: null, warning: null };
  /** A payer with one private note of each of `sol` and a public account, who finds `now` under the name. */
  const setting = (sol, now = alice) => {
    const { net, wallet, make, done } = network1(), { party, store } = wallet("ana", ANA), did = [], sent = [];
    const note = (cm, amount) => ({ commitment: cm.repeat(32), leafIndex: "0", asset: "0", amount: String(amount), spent: false }), notes = sol.map((n, i) => note("d" + i, n));
    const leaves = notes.map(x => x.commitment), spent = [];
    net.accounts.set(ANA, { nonce: 3, lamports: 1e9 });
    net.state = { of: { account: POOL, asset: "7", leaves, spent, records: [] } };
    party.holdings = async () => structuredClone(notes);
    const signs = party.approve;
    party.approve = async req => {
      const [kind, x] = Object.entries(req)[0];
      did.push([kind, x]);
      if (kind === "update") return { ...await signs(req), paid: { amount: String(x.lamports), owner: h(32), salt: h(24), record: { commitment: "50".repeat(32), ciphertext: "00", body: "00" } } };
      assert.equal(kind, "shieldedPay");
      return { spend: "ab", nullifier: "e1".repeat(32), payout: { commitment: "b1".repeat(32) }, change: { commitment: "b2".repeat(32) } };
    };
    net.takes = a => {
      sent.push([a.kind, a]);
      const amount = Number(a.notes[0].amount);
      notes.push(note("50", amount)); leaves.push("50".repeat(32));
      return { seq: done(net.signed, amount) };
    };
    const node = globalThis.fetch;
    globalThis.fetch = async (url, init) => {
      if (!url.endsWith("/renew")) return node(url, init);
      const body = JSON.parse(init.body);
      sent.push(["renew", body]); make([]);
      spent.push("e1".repeat(32)); leaves.push(body.kept.commitment, body.rest.commitment);
      return Response.json({ ok: {} });
    };
    return { ledger: new Ledger(party, { find: async () => structuredClone(now) }), did, sent, store };
  };

  // Enough private notes: one spend, and nothing of the public account moves.
  let s = setting([3_000_000]);
  const e = await s.ledger.pay(alice, 2_000_000n);
  assert.deepEqual([e.status, e.title, e.moved], ["done", "Sent to @alice", undefined]);
  assert.deepEqual(s.did.map(([k]) => k), ["shieldedPay"]);
  const asked = s.did[0][1];
  assert.deepEqual([asked.to, asked.name, asked.lamports, asked.avoid, asked.of.account], [PAYMENT, "alice", 2_000_000n, [], POOL]);
  assert.deepEqual(s.sent, [["renew", { spend: "ab", kept: { commitment: "b1".repeat(32) }, rest: { commitment: "b2".repeat(32) } }]]);
  assert.ok(!JSON.stringify(s.sent).includes(PAYMENT) && !JSON.stringify(s.sent).includes("alice"), "the node is not told whom");

  // What the private balance lacks goes in first, and no more than that.
  s = setting([500_000]);
  const more = await s.ledger.pay(alice, 2_000_000n);
  assert.deepEqual(s.did.map(([k, x]) => [k, String(x.lamports)]), [["update", "1500000"], ["shieldedPay", "2000000"]]);
  assert.deepEqual(s.did[0][1].what, { shield: { account: POOL } });
  assert.deepEqual(s.sent.map(([k]) => k), ["shield", "renew"]);
  assert.equal(more.moved, String(-(1_500_000n + BigInt(s.did[0][1].fee))));

  // Whoever has the name now is not who was shown, or is paid elsewhere, or not at all: nothing is approved, and nothing is sent.
  for (const now of [{ ...alice, owner: "99".repeat(32) }, { ...alice, payment: "a8".repeat(1584) }, { ...alice, payment: null }, null, { ...alice, warning: "This name has another owner." }]) {
    s = setting([3_000_000], now);
    await assert.rejects(s.ledger.pay(alice, 2_000_000n), now?.warning ? /another owner/ : /has changed since you looked/);
    assert.deepEqual([s.did, s.sent], [[], []]);
  }
  s = setting([3_000_000]);
  await assert.rejects(s.ledger.pay(alice, 0n), /Enter an amount/);
  assert.deepEqual(s.did, []);
});

test("overview and checkLinks ask for open links without waiting for a slow Solana RPC", async () => {
  const entries = Array.from({ length: 10 }, (_, i) => ({
    id: `link-${i}`, at: 1000 - i, title: "Sent by link", status: "done", seq: String(i + 1), detail: "",
    link: { seed: (i + 1).toString(16).padStart(64, "0"), lamports: "100000", taken: false },
  }));
  const { wallet, ledger } = played({ batches: 40 }, entries);
  const claimedAddr = entries[7].link.seed;
  const origCall = wallet.core.call;
  wallet.core.call = r => {
    if (r.link) return { address: r.link.seed };
    if (r.verifyAccount?.account?.address === claimedAddr) {
      return { mine: false, held: null, plain: false, nonce: "1", commitment: h(50), lamports: "0" };
    }
    return origCall(r);
  };
  const baseFetch = globalThis.fetch;
  let solanaCalls = 0, solanaResolvedAt = 0, firstLinkAt = 0, linkCalls = 0;
  globalThis.fetch = async (url, init) => {
    const { pathname, port } = new URL(url);
    if (port === "1") {
      solanaCalls++;
      await new Promise(r => setTimeout(r, 350));
      solanaResolvedAt = performance.now();
      return baseFetch(url, init);
    }
    if (pathname.startsWith("/light/account/") && !pathname.endsWith("/" + HERE)) {
      if (!firstLinkAt) firstLinkAt = performance.now();
      linkCalls++;
    }
    return baseFetch(url, init);
  };
  const ov = await ledger.overview({ checkLinks: "all" });
  assert.equal(linkCalls, 10);
  assert.ok(solanaCalls > 0 && solanaResolvedAt > 0, "Solana RPC ran during overview");
  assert.ok(firstLinkAt > 0 && firstLinkAt < solanaResolvedAt,
    `link checks started at ${firstLinkAt.toFixed(1)} ms, must precede slow Solana RPC at ${solanaResolvedAt.toFixed(1)} ms`);
  assert.equal(ov.links.find(l => l.id === "link-7")?.taken, true);

  // checkLinks checks every open link directly with zero Solana RPC calls.
  solanaCalls = 0; linkCalls = 0;
  const t0 = performance.now();
  const checked = await ledger.checkLinks("all");
  const elapsed = performance.now() - t0;
  assert.equal(solanaCalls, 0, "checkLinks must not wait on or call Solana RPC");
  assert.equal(linkCalls, 9, "already-taken link-7 is not queried again");
  assert.equal(checked.find(l => l.id === "link-7")?.taken, true);
  assert.ok(elapsed < 250, `checkLinks took ${elapsed.toFixed(1)} ms without waiting on Solana`);
});

test("a missing Studio account cannot clear a previously verified wall on this network", async () => {
  const core = { call: () => ({ seq: "4", commitment: "22".repeat(50) }) };
  const account = { seq: "4", escape: { self: "holder" }, package_hex: "00" };
  const populated = { account, key_hex: "11".repeat(32), pieces: 1 };
  let current = populated, reads = 0;
  const node = { studio: async () => current, octets: async () => new Uint8Array([1]) };
  const pieces = new Pieces({ ask: async () => { reads++; return { ok: [{ number: 0 }] }; } });
  const n = { instance: "network", anchor: "anchor" };
  const wall = await pieces.all(core, node, n);
  current = { account: null, pieces: 0 };
  await assert.rejects(pieces.all(core, node, n), /omitted the certified Studio account/);
  current = populated;
  assert.equal(await pieces.all(core, node, n), wall);
  assert.equal(reads, 1);
  current = { account: null, pieces: 0 };
  assert.deepEqual(await pieces.all(core, node, { ...n, instance: "other" }), []);
  await assert.rejects(pieces.all(core, node, n), /omitted the certified Studio account/);
  current = populated;
  await pieces.all(core, node, { ...n, instance: "other" });
  current = { account: null, pieces: 0 };
  await assert.rejects(pieces.all(core, node, n), /omitted the certified Studio account/);
});

test("LP redemption checks the epoch and signed debit, then the exact payout in the right batch", async t => {
  const original = globalThis.fetch;
  t.after(() => { globalThis.fetch = original; });
  const venue = "e1".repeat(32), tx = "ab".repeat(32), digest = "bc".repeat(32);
  const row = { venue: "autopoieticVenue", address: venue, proofMode: "l1_proof", l1Proved: true };
  const net = { batches: 3, state: { slot: "9", venueProofs: [row] } };
  const { ledger, wallet } = played(net);
  const baseFetch = globalThis.fetch, approved = [], sent = [];
  // The two-asset payout in the native venues journey, after the 5,000 fee.
  const payout = { cash: 3_316_920n, asset: "7777", tokens: 6_300_050n };
  const right = { kind: String((1n << 62n) + 3n), change: "-32", balance: "64", asset: "42" };
  let rights = [right], quote = payout, fill = payout;
  net.venueFill = seq => ({
    venue, owner: HERE, nonce: 1n, issue: true, tx: seq === net.batches - 2 ? tx : h(32), ...fill,
  });
  wallet.approve = async ({ update }) => {
    approved.push(update.what.venue);
    return { auth: ["cd".repeat(64)], tx, uses: [{ nonce: "1", digest }], change: null, until: String(update.until) };
  };
  globalThis.fetch = async (url, init) => {
    const path = new URL(url).pathname;
    if (path === "/markets") return Response.json({ ok: {
      ...net.state, autopoieticVenues: [{ ...row, base: "7777" }],
    } });
    if (path === "/markets/quote") {
      const { order } = JSON.parse(init.body);
      return Response.json({ ok: {
        proofMode: "l1_proof", tx, holder: HERE, home: venue, message_hex: digest, nonce: "1",
        slot: String(Number(net.state.slot) + 1), until: String(order.until), rights,
        lamports: String(quote.cash), asset: quote.asset, amount: String(quote.tokens),
      } });
    }
    if (path === "/market") {
      sent.push(JSON.parse(init.body));
      net.batches += 2; // an unrelated batch follows before the wallet reads
      net.state.slot = String(Number(net.state.slot) + 2);
      return Response.json({ ok: { address: venue, tx, proofMode: "l1_proof" } });
    }
    return baseFetch(url, init);
  };
  const burn = (shares = 32n) => ledger.venueOrder("Exit these shares", venue, "autopoieticVenue", { do: "burn", epoch: 3n, shares });
  for (const invalid of [[], [right, right], [{ ...right, kind: String((1n << 62n) + 4n) }], [{ ...right, change: "-31" }]]) {
    rights = invalid;
    await assert.rejects(burn(), /quoted rights/);
  }
  rights = [{ ...right, balance: "0" }];
  await assert.rejects(burn(), /enough LP shares/);
  rights = [right];
  for (const invalid of [{ cash: -5001n }, { asset: "8" }]) {
    quote = { ...payout, ...invalid };
    await assert.rejects(burn(), /quoted payout/);
  }
  assert.equal(approved.length, 0);
  assert.equal(sent.length, 0);

  quote = payout;
  const entry = await burn();
  assert.deepEqual(approved[0].rights, [[(1n << 62n) + 3n, -32n]]);
  assert.deepEqual(sent[0].order.action, { do: "burn", epoch: 3, shares: 32 });
  assert.deepEqual([entry.status, entry.seq, entry.moved], ["done", "3", "3316920"]);
  assert.equal(entry.detail, "Redeemed 32 LP shares from epoch 3. Net change of 3316920 lamports after a 5000-lamport fee. Received 6300050 units of asset 7777.");
  for (const different of [{ cash: payout.cash - 1n }, { tokens: payout.tokens - 1n }, { fee: 4999n },
    { asset: "8" }, { nonce: 2n }, { owner: ME }, { tx: h(32) }]) {
    fill = { ...payout, ...different };
    const count = sent.length;
    await assert.rejects(burn(), different.tx ? /No checked batch/ : /approved venue payment/);
    assert.equal((await ledger.activity())[0].status, "unconfirmed");
    assert.equal(sent.length, count + 1, "never resubmit on a missing or different receipt");
  }
  rights = [{ ...right, change: "-1" }];
  quote = fill = { cash: 355000n, asset: "0", tokens: 0n };
  const single = await burn(1n);
  assert.equal(single.detail, "Redeemed 1 LP share from epoch 3. Net change of 355000 lamports after a 5000-lamport fee.");
});

test("venueMode, polytopeCover proof-network refusal, polytopeSettle preview check, and H1a venueOrder", async () => {
  const m1 = "a1".repeat(32), m2 = "a2".repeat(32), salt = "b1".repeat(32), certHex = "c1c2c3c4", posHex = "d1".repeat(32);
  const venueAddr = "e1".repeat(32), otherVenue = "e2".repeat(32);
  const mixedRows = [
    { venue: "scoringDealer", address: m1, proofMode: "l1_proof" },
    { venue: "autopoieticVenue", address: m2, proofMode: "unproved" },
  ];
  assert.equal(venueMode(undefined, mixedRows, m2, "scoringDealer"), undefined, "must not inherit l1_proof from another address");
  assert.equal(venueMode("l1_proof", mixedRows, m2, "autopoieticVenue"), "unproved", "weaker row wins over stale direct l1_proof");

  const escrow = polytopeEscrow({
    owner: HERE, markets: [m1, m2], posted: 100_000n, separableCollateral: 200_000n,
    bandsSets: 4n, certHex, positionHex: posHex,
  });
  const otherEscrow = "f9".repeat(32);
  const certDigest = Buffer.from((await import("@noble/hashes/blake3.js")).blake3(Buffer.from(certHex, "hex"))).toString("hex");
  const coverObj = {
    owner: HERE, escrow: escrow.address, markets: [m1, m2], posted: "100000", lockedLamports: "100000",
    separableCollateral: "200000", savings: "100000", bandsSets: "4", bands4Proven: true,
    certDigest, positionHex: posHex, settled: false, needsOpening: false, paidAlone: null,
    proofMode: "l1_proof", l1Proved: true,
  };
  let venueProofs = [
    { venue: "claims", address: m1, proofMode: "l1_proof" },
    { venue: "claims", address: m2, proofMode: "l1_proof" },
    { venue: "polytopeMargin", address: escrow.address, proofMode: "l1_proof" },
    { venue: "autopoieticVenue", address: venueAddr, proofMode: "l1_proof" },
  ];
  let coverMode = "l1_proof";
  let settleReply = half => ({
    escrow: escrow.address, slot: "10", txHex: "12".repeat(32),
    liabilityOwed: "40000", excessCollateralRefund: "60000", extraLamportsReturned: "0",
    notes: [], closes: !half,
    accounts: [{ address: HERE, lamports: half ? "40000" : "100000", nonce: "1", messageHex: expectedMsg }],
  });
  const net = { batches: 3, exits: {}, state: { slot: "9", venueProofs } };
  const { wallet, ledger } = played(net);
  const baseFetch = globalThis.fetch;
  const sent = [];
  const expectedMsg = "ee".repeat(50);
  const venueTx = "33".repeat(32), venueDigest = "44".repeat(32);
  let settledBy = "proof";
  const origNet = wallet.network.bind(wallet);
  wallet.network = async () => ({ ...(await origNet()), settledBy, oneTime: settledBy === "proof" });
  globalThis.fetch = async (url, init) => {
    const p = new URL(url).pathname;
    if (p === "/markets") {
      return Response.json({
        ok: {
          slot: net.state.slot, asset: "1", house: h(32), feeParts: "10", gives: { lamports: "0", tokens: "0", to: [] },
          venueProofs,
          clmm: { address: h(32), reserves: { lamports: "1", tokens: "1" }, sqrtPrice: "1", liquidity: "1", tick: 0, ticks: [], ranges: [] },
          books: [],
          hall: { address: h(32), stores: [], market: { goods: [], level: "1", levels: 2, most: "1", start: "0", open: "1", clear: "1" }, batch: "0", closes: "1", quotes: [], waiting: [], ended: [], resolved: [] },
          autopoieticVenues: [{
            proofMode: venueProofs.find(v => v.address === venueAddr)?.proofMode ?? "unproved",
            l1Proved: true, address: venueAddr, base: "7", lotSize: "1", quote: "0", reward: "7",
            lockedReward: "100", dreggAsset: "7", lockedDregg: "100", totalShares: "10", lastSlot: "9",
            feePerShareQ62: "0", rewardPerShareQ62: "0", reward_per_share_x64: "0",
          }],
          claims: [
            { proofMode: "l1_proof", name: "M1", reads: "rule", sets: "0", now: null, watch: {}, notes: 0, outcome: { number: "1", pays: ["100000", "0"] }, of: { address: m1, shape: { ranges: { cuts: ["1"] } }, legs: ["No", "Yes"], q: "100000", opens: "1", deadline: "10", epochSlots: "1", rule: "", profile: "everyday80", hall: null }, hall: null },
            { proofMode: "l1_proof", name: "M2", reads: "rule", sets: "0", now: null, watch: {}, notes: 0, outcome: { number: "0", pays: ["0", "100000"] }, of: { address: m2, shape: { ranges: { cuts: ["1"] } }, legs: ["No", "Yes"], q: "100000", opens: "1", deadline: "10", epochSlots: "1", rule: "", profile: "everyday80", hall: null }, hall: null },
          ],
          polytopeCovers: [{ ...coverObj, proofMode: coverMode }],
        },
      });
    }
    if (p === "/markets/quote") {
      const q = JSON.parse(init.body);
      if (q.venue === "polytope_settle") {
        return Response.json({ ok: settleReply(q.only === "claim") });
      }
      if (q.venue === "venue_order") {
        const isLock = q.order.action.do === "lock";
        return Response.json({
          ok: {
            tx: venueTx, holder: HERE, home: q.order.address, message_hex: venueDigest,
            nonce: "1", slot: "10", until: String(q.order.until),
            keys: isLock ? [q.order.address, HERE] : [HERE, q.order.address],
            lamports: "-5000", asset: "7", amount: "0",
            rights: isLock ? [{ kind: String((1n << 62n) + 3n), asset: "42", balance: "0", change: otherUnits ? "3" : String(q.order.action.shares) }] : [],
            proofMode: "l1_proof",
          },
        });
      }
    }
    if (p === "/market") {
      sent.push(JSON.parse(init.body));
      net.batches++;
      net.state = { slot: String(Number(net.state.slot) + 1), venueProofs };
      return Response.json({ ok: coverObj });
    }
    return baseFetch(url, init);
  };
  const signedReqs = [];
  let digestReply = expectedMsg;
  let venueTxReply = venueTx, venueDigestReply = venueDigest, otherUnits = false;
  wallet.approve = async req => {
    signedReqs.push(req);
    if (req.update?.what?.venue) {
      return { auth: ["cd".repeat(64)], tx: venueTxReply, uses: [{ nonce: "1", digest: venueDigestReply }], change: null, until: String(req.update.until) };
    }
    return { signature: "ab".repeat(64), signedDigest: digestReply };
  };
  const portfolio = { markets: [m1, m2], coef: [[1n, -1n], [-1n, 1n]], prompt: true, salt };
  const marginQuote = { posted: "100000", separableCollateral: "200000", savings: "100000", certHex, positionHex: posHex, bandsSets: "4", bands4Proven: true, bandsProofHex: "ff".repeat(8) };

  // Must-change #1: on ANY proof-enforcing Ledger, polytopeCover must be refused (with zero margin rows AND with another escrow's l1_proof row).
  venueProofs = [
    { venue: "claims", address: m1, proofMode: "l1_proof" },
    { venue: "claims", address: m2, proofMode: "l1_proof" },
  ];
  await assert.rejects(ledger.polytopeCover(portfolio, marginQuote), /Refusing to submit to polytopeMargin/);
  venueProofs = [
    { venue: "claims", address: m1, proofMode: "l1_proof" },
    { venue: "claims", address: m2, proofMode: "l1_proof" },
    { venue: "polytopeMargin", address: otherEscrow, proofMode: "l1_proof" },
  ];
  await assert.rejects(ledger.polytopeCover(portfolio, marginQuote), /Refusing to submit to polytopeMargin/);
  assert.equal(signedReqs.length, 0, "must never sign polytopeCover on a proof network");

  // With explicit non-proof opt-in (committee fixture), polytopeCover still signs the verified leg.
  const committeeLedger = new Ledger(wallet, new Names(async () => { throw new Error("no names"); }), { allowUnprovedVenues: true });
  const funded = await committeeLedger.polytopeCover(portfolio, marginQuote);
  assert.equal(funded.status, "done");
  assert.deepEqual(signedReqs[0].leg.tx.step.keys, [HERE, escrow.address]);
  assert.equal(signedReqs[0].leg.deltas[0].delta, -105_000n);
  assert.equal(sent[0].act, "claims");
  assert.equal(sent[0].of.do, "polytope_cover");
  assert.equal(sent[0].of.bands_sets, 4);

  // Proof-enforcing ledger for settlement & venueOrder checks.
  venueProofs = [
    { venue: "claims", address: m1, proofMode: "l1_proof" },
    { venue: "claims", address: m2, proofMode: "l1_proof" },
    { venue: "polytopeMargin", address: escrow.address, proofMode: "l1_proof" },
    { venue: "autopoieticVenue", address: venueAddr, proofMode: "l1_proof" },
  ];

  const halfPreview = { liabilityOwed: "40000", excessCollateralRefund: "60000", extraLamportsReturned: "0", accounts: [{ address: HERE, lamports: "40000" }] };
  const fullPreview = { liabilityOwed: "40000", excessCollateralRefund: "60000", extraLamportsReturned: "0", accounts: [{ address: HERE, lamports: "100000" }] };

  // /state still has the other escrow. A newer /markets index alone must not enable a signature.
  await assert.rejects(ledger.polytopeSettle(escrow.address, halfPreview, "claim"), /Refusing to submit to polytopeMargin/);
  assert.equal(signedReqs.length, 1);
  assert.equal(sent.length, 1);
  net.state.venueProofs = venueProofs;
  const settledHalf = await ledger.polytopeSettle(escrow.address, halfPreview, "claim");
  assert.equal(settledHalf.status, "done");
  assert.equal(signedReqs[1].leg.tx.step.salt, polytopeHalfCommitment(escrow.commitment, 40_000n, 60_000n, "claim"));
  assert.deepEqual(signedReqs[1].leg.tx.step.keys, [escrow.address, m1, m2, HERE]);
  assert.equal(sent[1].of.do, "polytope_settle");
  assert.equal(sent[1].of.only, "claim");

  const settledFull = await ledger.polytopeSettle(escrow.address, fullPreview);
  assert.equal(settledFull.status, "done");
  assert.equal(signedReqs[2].leg.tx.step.salt, polytopeClosedCommitment(escrow.commitment, 40_000n, 60_000n, 0n));
  assert.equal(sent[2].of.only, undefined);

  // Must-change #2: refuse if fresh quote differs from preview or exceeds posted + extraReturned.
  await assert.rejects(ledger.polytopeSettle(escrow.address, { ...halfPreview, liabilityOwed: "41000" }, "claim"), /changed since preview/);
  await assert.rejects(ledger.polytopeSettle(escrow.address, { ...halfPreview, accounts: [{ address: HERE, lamports: "39999" }] }, "claim"), /changed since preview/);
  const origSettleReply = settleReply;
  settleReply = () => ({
    escrow: escrow.address, slot: "10", txHex: "12".repeat(32),
    liabilityOwed: "40000", excessCollateralRefund: "60000", extraLamportsReturned: "0",
    notes: [], closes: true,
    accounts: [{ address: HERE, lamports: "100001", nonce: "1", messageHex: expectedMsg }],
  });
  await assert.rejects(ledger.polytopeSettle(escrow.address, { ...fullPreview, accounts: [{ address: HERE, lamports: "100001" }] }), /exceed the escrow's posted collateral/);
  settleReply = origSettleReply;

  digestReply = "00".repeat(50);
  await assert.rejects(ledger.polytopeSettle(escrow.address, halfPreview, "claim"), /digest changed/);
  assert.equal(sent.length, 3);

  digestReply = expectedMsg;
  coverMode = "unproved";
  venueProofs = [
    { venue: "claims", address: m1, proofMode: "l1_proof" },
    { venue: "claims", address: m2, proofMode: "l1_proof" },
    { venue: "polytopeMargin", address: escrow.address, proofMode: "unproved" },
    { venue: "autopoieticVenue", address: venueAddr, proofMode: "l1_proof" },
  ];
  const beforeReqs = signedReqs.length;
  await assert.rejects(ledger.polytopeSettle(escrow.address, fullPreview), /Refusing to submit to polytopeMargin/);
  assert.equal(signedReqs.length, beforeReqs);

  // H1a venueOrder: Lock (with rights) & Tick (pair, empty rights) + digest mismatch + unproved address refusal.
  net.venueFill = () => ({ tx: venueTx, venue: venueAddr, nonce: 1n, owner: HERE, cash: -5000n, asset: "7", tokens: 0n, issue: true });
  const locked = await ledger.venueOrder("Locked LP shares", venueAddr, "autopoieticVenue", { do: "lock", shares: 2n, open_at: 1 });
  assert.equal(locked.status, "done");
  assert.equal(locked.detail, "Bought 2 LP shares in epoch 3.");
  assert.equal(locked.seq, String(net.batches - 1));
  assert.equal(sent[3].act, "venue_order");
  assert.equal(sent[3].order.address, venueAddr);
  assert.equal(sent[3].order.action.do, "lock");
  assert.equal(sent[3].order.action.shares, 2);
  assert.equal(sent[3].order.action.open_at, 1);
  assert.equal(sent[3].signature_hex, "cd".repeat(64));
  assert.deepEqual(signedReqs.at(-1).update.what.venue.rights, [[(1n << 62n) + 3n, 2n]]);

  const ticked = await ledger.venueOrder("Ticked gauge", venueAddr, "autopoieticVenue", { do: "tick" });
  assert.equal(ticked.status, "done");
  assert.equal(sent[4].act, "venue_order");
  assert.equal(sent[4].order.action.do, "tick");
  assert.deepEqual(signedReqs.at(-1).update.what.venue.rights, []);

  // Refuse when wallet digest does not match quoted message_hex.
  venueDigestReply = "99".repeat(32);
  await assert.rejects(ledger.venueOrder("Bad digest", venueAddr, "autopoieticVenue", { do: "tick" }), /Wallet digest did not match/);
  assert.equal(sent.length, 5);
  venueDigestReply = venueDigest;

  // Refuse unproved autopoieticVenue address even though venueAddr has l1_proof.
  await assert.rejects(ledger.venueOrder("Unproved venue", otherVenue, "autopoieticVenue", { do: "tick" }), /Refusing to submit to autopoieticVenue/);

  const lock = () => ledger.venueOrder("Lock again", venueAddr, "autopoieticVenue", { do: "lock", shares: 2n, open_at: 1 });
  const approvals = signedReqs.length;
  otherUnits = true;
  await assert.rejects(lock(), /quoted rights/);
  assert.equal(signedReqs.length, approvals);
  assert.equal(sent.length, 5);
  otherUnits = false;
  net.venueFill = () => ({ tx: venueTx, venue: venueAddr, nonce: 1n, owner: ME, cash: -5000n, asset: "7", tokens: 0n, issue: true });
  await assert.rejects(lock(), /approved venue payment/);
  assert.equal((await ledger.activity())[0].status, "unconfirmed");
  assert.equal(sent.length, 6, "an unrelated holder never triggers resubmission");
});


// These test doubles exercise only the journal. The Chromium tests use the real signer, verifier and Solana vault.
const collection3 = { owner: HERE, fee: 5000n, ask: false, price: "5000000", qty: "12499999", owed: "12500001", asset: "9007199254740993" };
function venueHistory(t, bid, book) {
  const original = globalThis.fetch;
  t.after(() => { globalThis.fetch = original; });
  const net = { batches: 3, bad: false, lost: false, skip: false, cash: 10_000n, nonce: 1n, final: false,
    wrong: false, wrongNetwork: false, signs: 0, posts: 0, has: true, checked: [] };
  const sample = book && journalBook(book.paid && !book.sell ? "purchase" : book.collect || book.paid ? "partial" : "unused");
  const asset = book?.asset ?? "9007199254740993", nonce = String(book?.nonce ?? 1n);
  net.nonce = BigInt(nonce);
  if (book) Object.assign(net, { cash: book.cost, amount: book.amount, asset: BigInt(asset) });
  const { ledger, store, wallet } = played(net), delegated = globalThis.fetch, read = wallet.core.call;
  const market = "d1".repeat(32), venue = sample?.address ?? "d2".repeat(32), tx = "d3".repeat(32), digest = "d4".repeat(32);
  const mode = "l1_proof";
  const header = n => n.toString(16).padStart(64, "0");
  const leg = (account, amount) => {
    const w = Array(36).fill(word(0));
    const body = Buffer.from(w.join(""), "hex");
    const mine = account === HERE;
    Buffer.from(mine ? net.owner ?? account : account, "hex").copy(body);
    Buffer.from(mine ? net.key ?? h(32) : venue, "hex").copy(body, 32);
    body.writeBigUInt64LE(mine ? net.nonce : book?.position ?? net.nonce, 9 * 8);
    body.writeBigInt64LE(amount, 28 * 8);
    body.writeBigUInt64LE((mine ? net.mineAsset : net.bookAsset) ?? net.asset ?? 0n, 29 * 8);
    body.writeBigInt64LE(mine ? net.mineAmount ?? -(net.amount ?? 0n) : net.amount ?? 0n, 30 * 8);
    body.writeBigUInt64LE(mine ? net.how ?? (bid || book ? 1n + (19n << 11n) : 0n) : 0n, 31 * 8);
    return item(8, body.toString("hex"));
  };
  wallet.network = async () => ({ ...network, proved: true, ...net.transport, vault: net.wrongNetwork ? "aa".repeat(32) : network.vault });
  wallet.approve = async ({ update }) => {
    net.signs++;
    net.update = update;
    return { auth: ["ab"], from: HERE, to: venue, change: null, tx, until: String(update.until), uses: [{ account: HERE, nonce, digest }] };
  };
  wallet.core.call = (r, blob) => {
    if (sample && r.verifyLight && blob[0] === 0x99) return { ...read(r), postState: net.bookState ?? "s" };
    if (sample && r.verifyAccount?.account.address === venue) {
      assert.equal(blob[0], 0x99);
      return { ...sample.shown, seq: String(net.batches - 1), ...net.shown };
    }
    if (r.verifyAccount) return { ...read(r), nonce, under: h(32) };
    if (r.verifyBatch) {
      if (net.bad) throw new Error("unverified batch");
      const seq = blob[0];
      net.checked.push(seq);
      return { seq: String(seq), digest: header(seq) };
    }
    if (r === "vault") return { settled: String(net.batches) };
    if (r.settledDigest) return net.final && net.gap !== r.settledDigest.seq ? (net.wrong && r.settledDigest.seq === "4" ? h(32) : header(Number(r.settledDigest.seq))) : null;
    return read(r);
  };
  const ok = value => Response.json({ ok: value });
  globalThis.fetch = async (url, init) => {
    const { port, pathname } = new URL(url);
    if (port === "1" && JSON.parse(init.body).method === "getAccountInfo") {
      if (JSON.parse(init.body).params[1].commitment === "finalized") net.finalReads = (net.finalReads ?? 0) + 1;
      return Response.json({ result: { value: { owner: address58(network.bridge), lamports: 1, data: ["AA==", "base64"] } } });
    }
    if (book && pathname === "/light/account/" + venue) return ok(sample.account(net.bookSlot));
    if (pathname === "/markets" && book) {
      const row = { address: venue, proofMode: net.mode ?? mode };
      const m = { slot: "9", ...sample.terms, openSharedBook: book.open ? row : null,
        books: book.open ? [] : [{ ...structuredClone(sample.row), ...row }],
        venueProofs: book.open ? [] : [{ ...row, venue: "orderbook" }] };
      net.editBook?.(m);
      return ok(m);
    }
    if (pathname === "/markets") return ok({
      slot: "9", claims: [{ of: { address: market }, dealer: { address: venue, inventory: ["0","0"], proofMode: mode } }],
      bearerPartitions: [{ proofMode: mode, hall: { address: venue, proofMode: mode, orders: [], closes: "100", maxOrders: 8, cleared: false } }],
      venueProofs: [{ venue: bid ? "hall" : "scoringDealer", address: venue, proofMode: mode }],
    });
    if (pathname === "/markets/quote") {
      if (book && JSON.parse(init.body).venue === "own_book") return ok({ address: venue });
      if (book) return ok({ pays: String(net.quote ?? book.paid), crosses: 1, proofSteps: 1 });
      const { order } = JSON.parse(init.body);
      return ok({ holder: HERE, home: venue, tx, nonce: "1", until: String(order.until), message_hex: digest,
        lamports: "-15000", amount: "0", rights: [], proofMode: mode });
    }
    if (pathname === "/market") {
      net.posts++;
      net.post = JSON.parse(init.body);
      const [entry] = await wallet.lists().get("activity");
      assert.equal(entry.venuePayment.tx, tx, "persist the locally signed digest before POST");
      assert.equal(entry.venuePayment.nonce, nonce);
      net.beforePost = entry.venuePayment;
      net.batches = 6;
      if (net.lost) throw new TypeError("response lost");
      if (book) return ok({ paid: "77", gained: ["88", "99"], seq: "5", proof: true, proofMode: mode });
      return ok({ dealer: venue, netLamportsIntoDealer: "10000", address: venue, proofMode: mode, seq: "5" });
    }
    if (pathname.startsWith("/light/batch/")) {
      const seq = Number(pathname.split("/").pop()), match = net.has && (seq === 4 || (net.later && seq === 5));
      const prefix = word(0).repeat(15) + word(net.skip && (match || !net.has) ? 100 : 9) + word(0).repeat(4);
      return ok({ seq: String(seq), handoffs_hex: "", header_hex: seq.toString(16).padStart(2, "0"),
        cert_hex: "00".repeat(12), availability_hex: "00".repeat(55), exits: [],
        data_hex: prefix + item(4, "") + (match && book?.open ? item(15, word(0).repeat(8)) + item(14, word(0).repeat(20)) : "") +
          item(6, (match ? tx : h(32)) + word(0).repeat(8)) + leg(net.home ?? venue, net.cash) +
          leg(HERE, net.mineCash ?? -net.cash - 5000n) +
          (!bid && !book && !net.noRights ? leg("a1".repeat(32), 0n) + leg("a2".repeat(32), 0n) + leg("a3".repeat(32), net.rightsCash ?? 0n) : "") +
          (net.extra ? leg(venue, 0n) : "") +
          item(10, word(net.fee ?? 5000) + word(0).repeat(3)) + item(3, "") });
    }
    return delegated(url, init);
  };
  const reopen = () => new Ledger(wallet, new Names(async () => { throw Error("no names"); }));
  if (book) return { ledger, net, store, wallet, reopen, asset, venue, run: () => book.paid
    ? ledger.trade(venue, book.sell, book.give, 1n, 5000000n, { anchor: network.anchor, commitment: "s", slot: "9",
        asset, feeParts: "10", address: venue, kind: "shared", sell: book.sell, give: book.give, pays: book.paid })
    : ledger.rest(book.ask, book.collect ? 0n : 4000001n, book.collect ? 0n : 25000001n, undefined,
        { address: venue, review: sample.review(network.anchor, "9", !!book.open), ...(book.collect && { orderId: "3", collect: collection3 }) }) };
  return { net, store, reopen, run: () => bid ? ledger.hallBid(venue, 2n, 1n, 10_000n) : ledger.dealerFill("Buy", venue, 1n, 4n, 10_000n) };
}

for (const bid of [false, true]) {
  const name = bid ? "public bid" : "dealer fill";
  test(name + " names the exact signed batch between unrelated ones, then matches its vault history", async t => {
    const { run, net, reopen } = venueHistory(t, bid);
    const first = await run();
    assert.deepEqual([first.status, first.seq, first.moved], ["done", "4", "-15000"]);
    assert.equal(first.venuePayment.settled, false);
    net.final = true;
    net.wrong = true;
    const view = async () => (await reopen().overview()).activity[0];
    const replaced = await view();
    assert.deepEqual([replaced.status, replaced.seq, replaced.moved], ["unconfirmed", undefined, undefined]);
    assert.equal((await view()).seq, undefined, "a different final digest cannot settle the cached certificate");
    net.later = true;
    const accepted = await view();
    assert.deepEqual([accepted.seq, accepted.venuePayment.settled], ["5", true]);
    assert.ok(net.finalReads > 0);
    assert.deepEqual([net.posts, net.signs], [1, 1]);
  });

  test(name + " recovers a lost response after restart without signing or submitting again", async t => {
    const { run, net, reopen, store } = venueHistory(t, bid);
    net.lost = true;
    await assert.rejects(run(), /unconfirmed/);
    const pending = store.get("activity")[0];
    assert.equal(pending.seq, undefined);
    assert.ok(kept([...Array(31).fill({}), pending]).includes(pending));
    net.final = true;
    const view = async () => (await reopen().overview()).activity[0];
    net.wrongNetwork = true;
    assert.equal((await view()).seq, undefined);
    net.wrongNetwork = false;
    net.bad = true;
    assert.equal((await view()).seq, undefined);
    net.bad = false;
    net.nonce = 2n;
    assert.equal((await view()).seq, undefined);
    net.nonce = 1n;
    net.cash = 9999n;
    assert.equal((await view()).seq, undefined);
    net.cash = 10_000n;
    net.asset = 1n;
    assert.equal((await view()).seq, undefined, "even a zero token movement must name the native asset");
    net.asset = 0n;
    net.amount = 1n;
    assert.equal((await view()).seq, undefined, "cash receipts cannot carry tokens");
    net.amount = 0n;
    assert.deepEqual(net.beforePost.cash, { kind: bid ? "hall" : "dealer", key: h(32) });
    const wrong = { key: "e1".repeat(32), extra: true, how: bid ? 0n : 1n };
    if (!bid) Object.assign(wrong, { noRights: true, rightsCash: 1n, skip: true });
    for (const [field, value] of Object.entries(wrong)) {
      const saved = net[field];
      net[field] = value;
      assert.equal((await view()).seq, undefined, "reject " + field);
      net[field] = saved;
    }
    if (bid) {
      net.how = 1n + (18n << 11n);
      assert.equal((await view()).seq, undefined, "the bid must name the exact expiry");
      delete net.how;
    }
    const recovered = await view();
    assert.deepEqual([recovered.status, recovered.seq, recovered.moved, recovered.venuePayment.settled], ["done", "4", "-15000", true]);
    assert.deepEqual([net.posts, net.signs], [1, 1]);
  });
}

test("an acknowledged but absent bid waits for verified expiry instead of taking the latest batch", async t => {
  const { run, net, reopen } = venueHistory(t, true);
  net.has = false;
  net.skip = true;
  const filed = await run();
  assert.deepEqual([filed.status, filed.seq], ["unconfirmed", undefined]);
  const view = async () => (await reopen().overview()).activity[0];
  assert.equal((await view()).status, "unconfirmed");
  net.final = true;
  const closed = await view();
  assert.deepEqual([closed.status, closed.seq, closed.venuePayment], ["failed", undefined, undefined]);
  assert.deepEqual([net.posts, net.signs], [1, 1]);
});

const partial = { collect: true, ask: true, cost: -62_499_995n, amount: -12_500_001n };
const sale = { sell: true, give: 1_000_000n, paid: 4_995_000n, cost: -4_995_000n, amount: 1_000_000n };

for (const book of [sale, partial]) {
  test("shared book " + (book.paid ? "sale" : "collection") + " reads both snapshots together and refuses a mismatch", async t => {
    const { run, net } = venueHistory(t, false, book);
    const read = globalThis.fetch, starts = [];
    let concurrent;
    globalThis.fetch = async (url, init) => {
      const path = new URL(url).pathname;
      if (path === "/markets" || path === "/state") {
        starts.push(path);
        if (starts.length === 1) {
          await new Promise(resolve => setImmediate(resolve));
          concurrent = starts.slice();
        }
      }
      return read(url, init);
    };
    net.state = { commitment: "another header" };
    await assert.rejects(run(), /snapshot changed/);
    assert.deepEqual(concurrent.sort(), ["/markets", "/state"]);
    assert.deepEqual([net.signs, net.posts], [0, 0]);
  });
}

test("shared book records the signed sale and visible order in one write before POST", async t => {
  const { run, wallet, net, venue, asset } = venueHistory(t, false, sale);
  const lists = wallet.lists(), signed = [];
  wallet.lists = () => ({ ...lists, async set(k, v) {
    if (k === "activity" && v[0]?.status === "working" && v[0].venuePayment)
      signed.push({ entry: structuredClone(v[0]), posts: net.posts });
    await lists.set(k, v);
  } });
  net.lost = true;
  await assert.rejects(run(), /unconfirmed/);
  assert.equal(signed.length, 1);
  assert.equal(signed[0].posts, 0);
  assert.deepEqual(signed[0].entry.venuePayment, net.beforePost);
  assert.deepEqual(signed[0].entry.publicOrder, { venue: "book", address: venue, asset, sell: true, amount: String(sale.give) });
  assert.deepEqual([net.signs, net.posts], [1, 1]);
});

test("shared book waits for durable order storage before sending", async t => {
  const { run, wallet, net } = venueHistory(t, false, sale);
  const lists = wallet.lists();
  wallet.lists = () => ({ ...lists, async set(k, v) {
    if (k === "activity" && v[0]?.venuePayment) throw Error("journal full");
    await lists.set(k, v);
  } });
  await assert.rejects(run(), /journal full/);
  assert.deepEqual([net.signs, net.posts], [1, 0]);
  assert.equal((await lists.get("activity"))[0].publicOrder, undefined);
});

test("shared book skips an unusable finality read during POST and checks the exact digest after restart", async t => {
  const { run, ledger, net, reopen } = venueHistory(t, false, sale);
  const read = globalThis.fetch;
  let during;
  globalThis.fetch = async (url, init) => {
    if (new URL(url).pathname === "/market") {
      const [entry] = (await ledger.overview()).activity;
      during = [entry.status, entry.venuePayment.tx, net.finalReads ?? 0];
    }
    return read(url, init);
  };
  net.lost = true;
  await assert.rejects(run(), /unconfirmed/);
  assert.deepEqual(during, ["working", net.beforePost.tx, 0]);
  net.final = true;
  net.gap = "4";
  const view = async () => (await reopen().overview()).activity[0];
  assert.equal((await view()).venuePayment.settled, false);
  delete net.gap;
  const settled = await view();
  assert.deepEqual([settled.seq, settled.venuePayment.settled, net.finalReads], ["4", true, 2]);
  await view();
  assert.deepEqual([net.finalReads, net.signs, net.posts], [2, 1, 1]);
});

for (const book of [
  { open: true, ask: false, cost: 100_000_030n, amount: 0n },
  { ask: true, cost: 0n, amount: 25_000_001n },
  partial, sale, { sell: false, give: 5_000_000n, paid: 999_000n, cost: 5_000_000n, amount: -999_000n },
]) {
  const name = book.paid ? book.sell ? "sale" : "purchase" : book.collect ? "partial collection" : book.ask ? "ask" : "opening bid";
  test("shared book " + name + " recovers the signed movements after a lost POST and restart", async t => {
    const { run, net, store, reopen, asset, venue } = venueHistory(t, false, book);
    net.lost = true;
    await assert.rejects(run(), /unconfirmed/);
    const p = net.beforePost;
    assert.deepEqual([p.account, p.venue, p.asset, p.amount, p.cost, p.fee, p.nonce, p.until, p.from],
      [HERE, venue, asset, String(book.amount), String(book.cost), "5000", "1", "29", "3"]);
    assert.equal(net.post.once, 1);
    assert.equal(net.post.signer_pubkey_hex, "");
    assert.equal(net.update.lamports, 0n);
    const slip = net.update.what[book.paid ? "listing" : "sharedListing"].slip;
    const id = book.collect ? 3n : book.open ? 1n : 259n;
    assert.deepEqual(slip, book.paid ? [book.sell ? 3n : 2n, book.give, 1n, book.paid, 5000000n, 0n, 0n, 0n]
      : [book.ask ? 7n : 6n, book.collect ? 0n : 4000001n, book.collect ? 0n : 25000001n, 0n, id,
          BigInt.asUintN(64, -book.cost), BigInt.asUintN(64, -book.amount), 0n]);
    const pending = store.get("activity")[0];
    assert.ok(kept([...Array(31).fill({}), pending]).includes(pending));
    net.final = true;
    const [done] = (await reopen().overview()).activity;
    assert.deepEqual([done.status, done.seq, done.moved, done.venuePayment.settled], ["done", "4", String(-book.cost - 5000n), true]);
    assert.deepEqual(done.publicOrder, book.paid ? { venue: "book", address: venue, asset, amount: String(book.give), sell: book.sell } : undefined);
    assert.ok(done.detail.includes(`${-book.cost} lamports and ${-book.amount} units of asset ${asset}`));
    assert.ok(done.detail.includes("5000 lamports"));
    if (!book.paid) assert.ok(done.detail.includes("#" + id));
    assert.deepEqual((await reopen().activity())[0], done);
    assert.deepEqual([net.posts, net.signs], [1, 1]);
  });
}

test("shared book refuses a changed fill before approval and substituted legs after signing", async t => {
  const { run, net, reopen } = venueHistory(t, false, sale);
  net.quote = 3_996_000n;
  await assert.rejects(run(), /book quote changed/);
  assert.equal(net.signs, 0);
  delete net.quote;
  net.lost = true;
  await assert.rejects(run(), /unconfirmed/);
  const view = async () => (await reopen().overview()).activity[0];
  net.final = true;
  for (const [field, other] of Object.entries({
    asset: 0n, bookAsset: 7n, mineAsset: 7n, amount: -sale.amount, mineAmount: 0n, cash: -3_996_000n, mineCash: sale.paid,
    fee: 4999n, nonce: 2n, key: HERE, home: HERE, how: 19n << 11n, skip: true, extra: true, wrongNetwork: true, bad: true,
  })) {
    const was = net[field];
    net[field] = other;
    const a = await view();
    assert.deepEqual([a.status, a.seq, a.moved], ["unconfirmed", undefined, undefined], field);
    net[field] = was;
  }
  assert.equal((await view()).venuePayment.settled, true);
  assert.deepEqual([net.posts, net.signs], [1, 1]);
});

test("shared book collection uses its signed batch, never POST proof flags or a settlement counter", async t => {
  const { run, net, reopen } = venueHistory(t, false, partial);
  net.mode = "circuit_checked";
  await assert.rejects(run(), /settlement is unavailable/);
  assert.equal(net.signs, 0);
  delete net.mode;
  const a = await run();
  assert.deepEqual([a.seq, a.moved, a.proof, a.venuePayment.settled], ["4", "62494995", undefined, false]);
  const view = async () => (await reopen().overview()).activity[0];
  net.final = true;
  net.gap = "4";
  assert.equal((await view()).venuePayment.settled, false);
  net.wrong = true;
  delete net.gap;
  const changed = await view();
  assert.deepEqual([changed.status, changed.seq, changed.moved], ["unconfirmed", undefined, undefined]);
  net.later = true;
  const correct = await view();
  assert.deepEqual([correct.seq, correct.venuePayment.settled], ["5", true]);
  assert.deepEqual([net.posts, net.signs], [1, 1]);
});

test("shared book cannot expire across missing history or accept a cash-only opening bid", async t => {
  const { run, net, reopen } = venueHistory(t, false, { open: true, ask: false, cost: 100_000_030n, amount: 0n });
  net.asset = 0n;
  const a = await run();
  assert.deepEqual([a.status, a.seq], ["unconfirmed", undefined]);
  net.has = false;
  net.final = net.skip = true;
  net.gap = "3";
  const view = async () => (await reopen().overview()).activity[0];
  assert.equal((await view()).status, "unconfirmed");
  delete net.gap;
  const expired = await view();
  assert.deepEqual([expired.status, expired.seq, expired.venuePayment], ["failed", undefined, undefined]);
  assert.deepEqual([net.posts, net.signs], [1, 1]);
});

// The personal book from the public walk. An ask for 2 tokens was partly
// taken for 4,000,000 lamports. The maker is owed the price less the book
// fee, and separately pays the network fee on collection.
const opened = { open: true, cost: 0n, amount: 2_000_000n, nonce: 2n, position: 0n };
const taken = { give: 4_000_000n, paid: 890_198n, sell: false, cost: 4_000_000n, amount: -890_198n, nonce: 0n, position: 1n };
const collected = { collect: true, cost: -3_996_000n, amount: -1_109_802n, nonce: 3n, position: 2n };

function personalHistory(t, order) {
  const play = venueHistory(t, false, { ...order, asset: "7777" });
  const { net, venue, asset, ledger } = play;
  net.editBook = m => {
    m.asset = asset;
    m.openSharedBook = null;
    m.ownBookProofMode = "l1_proof";
    if (order.open) return;
    const slots = Array.from({ length: 8 }, () => ({ maker: 0, ask: false, price: "0", qty: "0", owed: "0", seq: "0" }));
    Object.assign(slots[2], { maker: 1, ask: !order.sell, price: order.sell ? "5000000" : "4488887",
      qty: order.collect ? "1109802" : "2000000", owed: order.collect ? "3996000" : "0" });
    m.books = [{ address: venue, proofMode: net.mode ?? "l1_proof", house: false, makers: [order.paid ? PAID : HERE], slots }];
  };
  const review = { anchor: network.anchor, commitment: "s", slot: "9", asset, feeParts: "10", address: venue,
    kind: "personal", sell: order.sell, give: order.give, pays: order.paid };
  const trade = (overrides = {}) => ledger.trade(venue, order.sell, order.give, 1n, 5000000n, { ...review, ...overrides });
  return { ...play, trade };
}

test("personal book opens with a signed ask before the wallet sees the final digest", async t => {
  const post = personalHistory(t, opened);
  const entry = await post.ledger.rest(true, 4_488_887n, 2_000_000n);
  assert.deepEqual(post.net.update.what.listing.slip, [7n, 4488887n, 2000000n, 0n, 1n, 0n, (1n << 64n) - 2000000n, 0n]);
  assert.deepEqual([entry.seq, entry.moved, entry.proof, entry.venuePayment.settled], ["4", "-5000", undefined, false]);
  assert.match(entry.detail, /0 lamports and -2000000 units of asset 7777/);
  assert.equal(post.net.post.once, 2);
  post.net.final = true;
  assert.equal((await post.reopen().overview()).activity[0].venuePayment.settled, true);
});

test("personal book opening bid checks the asset even when only cash moves", async t => {
  const { net, ledger, reopen } = personalHistory(t, { ...opened, cost: 8_977_779n, amount: 0n });
  net.bookAsset = 0n;
  const pending = await ledger.rest(false, 4_488_887n, 2_000_001n);
  assert.equal(pending.status, "unconfirmed");
  assert.deepEqual(net.update.what.listing.slip, [6n, 4488887n, 2000001n, 0n, 1n, (1n << 64n) - 8977779n, 0n, 0n]);
  delete net.bookAsset;
  net.final = true;
  const [done] = (await reopen().overview()).activity;
  assert.deepEqual([done.seq, done.moved, done.venuePayment.settled], ["4", "-8982779", true]);
  assert.deepEqual([net.posts, net.signs], [1, 1]);
});

test("personal book collects both remainders of a partly filled ask after reopening", async t => {
  const { reopen, net } = personalHistory(t, collected);
  const collect = () => reopen().rest(true, 0n, 0n, 2);
  net.mode = "circuit_checked";
  await assert.rejects(collect(), /Refusing to submit/);
  delete net.mode;
  await assert.rejects(reopen().rest(true, 0n, 0n, 1), /no longer available/);
  assert.equal(net.signs, 0);
  const receipt = await collect();
  assert.deepEqual(net.update.what.listing.slip, [7n, 0n, 0n, 2n, 1n, 3996000n, 1109802n, 0n]);
  assert.deepEqual([net.post.slot, net.post.once, receipt.seq, receipt.moved], [2, 3, "4", "3991000"]);
  assert.match(receipt.detail, /3996000 lamports and 1109802 units of asset 7777. Fee of 5000 lamports/);
  assert.deepEqual([net.posts, net.signs], [1, 1]);
});

for (const order of [taken, sale]) test("personal book " + (order.sell ? "sale" : "purchase") + " keeps the exact last order on reload", async t => {
  const { trade, net, reopen, venue, asset } = personalHistory(t, order);
  const e = await trade();
  assert.deepEqual(net.update.what.listing.slip, [order.sell ? 3n : 2n, order.give, 1n, order.paid, 5000000n, 0n, 0n, 0n]);
  assert.deepEqual(e.publicOrder, { venue: "book", address: venue, sell: order.sell, amount: String(order.give), asset });
  assert.equal(e.detail, order.sell ? "Filled: 4995000 lamports." : "Filled: 890198 units of asset 7777.");
  assert.deepEqual([e.seq, e.moved, e.proof, e.venuePayment.fee], ["4", String(-order.cost - 5000n), undefined, "5000"]);
  net.final = true;
  const saved = latestOrder((await reopen().overview()).activity);
  assert.equal(saved.venuePayment.settled, true);
  assert.equal(saved.detail, e.detail);
  assert.deepEqual(latestOrder(await reopen().activity()), saved);
  assert.equal(latestOrder(kept([...Array(31).fill({}), saved])), saved);
  assert.deepEqual([net.posts, net.signs], [1, 1]);
});

test("personal book recovers a lost taker response without its old listing or a second signature", async t => {
  const { trade, net, reopen } = personalHistory(t, taken);
  net.lost = true;
  await assert.rejects(trade(), /unconfirmed/);
  net.editBook = m => { m.books = []; };
  net.final = true;
  const saved = latestOrder((await reopen().overview()).activity);
  assert.deepEqual([saved.seq, saved.detail, saved.venuePayment.settled], ["4", "Filled: 890198 units of asset 7777.", true]);
  assert.deepEqual([net.posts, net.signs], [1, 1]);
});

test("personal book ignores a reported fill, unrelated progress and substituted owner or book legs", async t => {
  const { trade, net, reopen } = personalHistory(t, taken);
  await assert.rejects(trade({ sell: true }), /snapshot changed/);
  await assert.rejects(trade({ kind: "house" }), /snapshot changed/);
  await assert.rejects(trade({ pays: 890197n }), /quote changed/);
  assert.equal(net.signs, 0);
  net.has = false;
  const pending = await trade();
  assert.deepEqual([pending.status, pending.seq, pending.moved], ["unconfirmed", undefined, undefined]);
  assert.doesNotMatch(pending.detail, /Filled/);
  // Leave a hole in finalized history so a later correct reading may replace these replies.
  net.gap = "3";
  net.final = net.has = true;
  const last = async () => latestOrder((await reopen().overview()).activity);
  for (const [field, wrong] of Object.entries({
    nonce: 1n, owner: PAID, home: PAID, how: 1n, key: PAID, bookAsset: 0n, mineAsset: 0n, cash: 3996000n,
    mineCash: -4000000n, amount: -890197n, mineAmount: 890199n, fee: 4999n, extra: true, bad: true, wrongNetwork: true,
  })) {
    const prior = net[field];
    net[field] = wrong;
    const a = await last();
    assert.deepEqual([a.status, a.seq, a.moved], ["unconfirmed", undefined, undefined], field);
    net[field] = prior;
  }
  delete net.gap;
  assert.equal((await last()).venuePayment.settled, true);
  assert.deepEqual([net.posts, net.signs], [1, 1]);
});

for (const found of [true, false]) test("personal book preserves the signed order after a late write failure with " + (found ? "a match" : "no match"), async t => {
  const { wallet, trade, reopen, net } = personalHistory(t, taken);
  const lists = wallet.lists();
  let fail = true;
  net.has = found;
  wallet.lists = () => ({ ...lists, async set(k, v) {
    if (fail && k === "activity" && net.posts) { fail = false; throw Error("journal full"); }
    await lists.set(k, v);
  } });
  await assert.rejects(trade(), /unconfirmed.*journal full/);
  const pending = latestOrder(await reopen().activity());
  assert.deepEqual([pending.status, pending.seq, pending.venuePayment], ["unconfirmed", undefined, net.beforePost]);
  net.final = net.has = true;
  const e = latestOrder((await reopen().overview()).activity);
  assert.deepEqual([e.seq, e.detail, e.venuePayment.settled], ["4", "Filled: 890198 units of asset 7777.", true]);
  assert.deepEqual([net.posts, net.signs], [1, 1]);
});

for (const kind of ["shared", "personal"]) test(kind + " book survives a wallet lock and fresh unlock with only the sealed journal", async t => {
  const personal = kind === "personal";
  const { wallet, store, net, venue } = personal ? personalHistory(t, collected) : venueHistory(t, false, partial);
  const disk = wallet.lists();
  // Use the production wallet vault and encrypted Activity store, with the
  // same test key and played network as the plain journal cases above.
  const fresh = () => {
    const core = { open() {}, lock() {}, call(r, bytes) {
      if (r === "account") return wallet.account;
      if (r === "storeKey") return h(32);
      return wallet.core.call(r, bytes);
    } };
    const w = new Wallet(core, disk, assert.fail, assert.fail);
    w.network = wallet.network;
    w.pins = wallet.pins;
    w.oneTimeKey = wallet.oneTimeKey;
    w.approve = wallet.approve;
    return w;
  };
  const first = fresh(), password = "test wallet passphrase";
  await first.create(await backupOf(new Uint8Array(32).fill(7)), password);
  wallet.lists = () => first.lists();
  net.lost = true;
  const ledger = new Ledger(first, {});
  await assert.rejects(personal ? ledger.rest(true, 0n, 0n, 2)
    : ledger.rest(true, 0n, 0n, undefined, { address: venue, review: journalBook().review(network.anchor), orderId: "3", collect: collection3 }), /unconfirmed/);
  await first.lock();
  assert.deepEqual(Object.keys(store.get("activity")).sort(), ["ciphertext", "iv"]);
  net.final = true;
  const second = fresh();
  await second.unlock(password);
  const [a] = (await new Ledger(second, {}).overview()).activity;
  assert.deepEqual([a.seq, a.venuePayment.settled, a.moved, a.venuePayment.amount],
    personal ? ["4", true, "3991000", "-1109802"] : ["4", true, "62494995", "-12500001"]);
  assert.deepEqual([net.posts, net.signs], [1, 1]);
  await second.lock();
});

test("shared book protects the alternative price, then records the excess only on the signed fill", async t => {
  const { net, reopen, asset, venue } = venueHistory(t, false, sale);
  const house = "a5".repeat(32), mode = "l1_proof", floor = {
    address: house, kind: "house", give: sale.give, sell: true, tolerance: 300n, slot: "9", asset,
    fee: 5000n, pays: 4_895_100n,
  };
  const quote = { anchor: network.anchor, commitment: "s", slot: "9", asset, address: venue, kind: "shared",
    feeParts: "10", sell: true, give: sale.give, pays: sale.paid, floor };
  const call = (least = floor.pays, pin = quote) => reopen().trade(venue, true, sale.give, least, 5_000_000n, pin);
  const delegated = globalThis.fetch;
  let contradicted = false, unproved = false, advanced = false, duplicate = false, seen = 0;
  globalThis.fetch = async (url, init) => {
    const path = new URL(url).pathname;
    if (path === "/markets/quote") {
      const ask = JSON.parse(init.body);
      assert.equal(ask.amount, "1000000");
      assert.equal(ask.sell, true);
      assert.equal(ask.venue, "book");
      seen++;
      return Response.json({ ok: { pays: ask.address === venue ? String(sale.paid) : contradicted ? "4895101" : "4895100",
        proofSteps: 1, crosses: 1 } });
    }
    if (path === "/state" && advanced && seen) {
      const { ok } = await (await delegated(url, init)).json();
      return Response.json({ ok: { ...ok, commitment: "after" } });
    }
    if (path !== "/markets") return delegated(url, init);
    const { ok: m } = await (await delegated(url, init)).json();
    m.clmm = { address: "a6".repeat(32), proofMode: "unproved" };
    const bid = price => ({ maker: 1, ask: false, price, qty: "5000000", seq: "0", owed: "0" });
    m.books.push({ address: house, house: true, proofMode: unproved ? "unproved" : mode, slots: [bid("4900000")] });
    m.venueProofs.push({ address: house, venue: "orderbook", proofMode: mode });
    if (duplicate) m.books.push({ ...m.books[0], shared: false });
    return Response.json({ ok: m });
  };
  await assert.rejects(call(floor.pays - 1n), /comparison changed/);
  await assert.rejects(call(undefined, { ...quote, kind: "personal" }), /snapshot changed/);
  for (const change of [{ address: venue }, { sell: false }, { give: 1n }, { fee: 0n }, { asset: "1" }, { slot: "8" },
    { kind: "shared" }, { pays: floor.pays - 1n }, { tolerance: 0n }])
    await assert.rejects(call(undefined, { ...quote, floor: { ...floor, ...change } }), /comparison changed/);
  duplicate = true;
  await assert.rejects(call(), /snapshot changed/);
  duplicate = false;
  unproved = true;
  await assert.rejects(call(), /comparison changed/);
  unproved = false;
  assert.equal(seen, 0);
  contradicted = true;
  await assert.rejects(call(), /comparison changed/);
  contradicted = false;
  advanced = true; seen = 0;
  await assert.rejects(call(), /comparison changed/);
  advanced = false;
  assert.deepEqual([net.signs, net.posts], [0, 0]);
  net.lost = true;
  await assert.rejects(call(), /unconfirmed/);
  assert.equal(net.update.what.listing.slip[2], floor.pays);
  assert.equal(net.post.least, Number(floor.pays));
  net.final = true;
  const [receipt] = (await reopen().overview()).activity;
  assert.equal(receipt.venuePayment.settled, true);
  assert.match(receipt.detail, /quoted 4895100 lamports at slot 9/);
  assert.match(receipt.detail, /Received 99900 lamports more than that quote/);
  assert.deepEqual([net.signs, net.posts], [1, 1]);
});

test("shared book collection cannot sign a partial fill that arrived after the review", async t => {
  const { reopen, net, venue } = venueHistory(t, false, partial);
  for (const collect of [undefined, { ...collection3, owner: PAID }, { ...collection3, fee: 0n },
    { ...collection3, qty: "12500000", owed: "12500000" }, { ...collection3, asset: "2" }]) {
    await assert.rejects(reopen().rest(true, 0n, 0n, undefined, { address: venue, review: journalBook().review(network.anchor), orderId: "3", collect }), /offer changed/);
  }
  assert.deepEqual([net.signs, net.posts], [0, 0]);
});

test("a roster without a gateway preserves direct settlement, private transport makes no extra direct lookup", async t => {
  const { run, net, reopen } = venueHistory(t, true);
  const relays = { hops: 2, first: { seat: 1 }, second: { seat: 2 }, door: { key: h(32) } };
  net.transport = { relays };
  const receipt = await run();
  assert.equal(receipt.venuePayment.settled, false);
  net.final = true;
  for (const transport of [
    { relays: { ...relays, gateway: "http://127.0.0.1:2" } },
    { onionGateway: "http://127.0.0.1:2" }, { syncMirrors: ["http://127.0.0.1:2"] },
  ]) {
    net.transport = transport;
    assert.equal((await reopen().overview()).activity[0].venuePayment.settled, false);
    assert.equal(net.finalReads ?? 0, 0);
  }
  net.transport = { relays };
  assert.equal((await reopen().overview()).activity[0].venuePayment.settled, true);
  assert.equal(net.finalReads, 1);
});

test("shared book sale checks the reviewed side, exact payout and account even when the quote agrees", async t => {
  const { net, reopen, venue, asset, run } = venueHistory(t, false, sale);
  const review = { anchor: network.anchor, commitment: "s", slot: "9", asset, address: venue,
    kind: "shared", feeParts: "10", sell: true, give: sale.give, pays: sale.paid };
  const sell = patch => reopen().trade(venue, true, sale.give, 1n, 5000000n, { ...review, ...patch });
  for (const patch of [{ sell: false }, { sell: undefined }, { give: sale.give - 1n }, { asset: "1" }])
    await assert.rejects(sell(patch), /Review|snapshot/);
  net.quote = sale.paid - 1n;
  await assert.rejects(sell({ pays: net.quote }), /quote changed/);
  delete net.quote;
  for (const patch of [{ bookState: "different" }, { bookSlot: "10" }, { shown: { tokens: "12500000" } },
    { shown: { under: h(32) } }, { editBook: m => m.books[0].slots[0].postingNonce = "7" },
    { editBook: m => delete m.books[0].reserves }, { editBook: m => delete m.books[0].slots[0].postingNonce }]) {
    Object.assign(net, patch);
    await assert.rejects(run(), /shared book/);
    for (const k in patch) delete net[k];
  }
  const before = globalThis.fetch;
  let reviewed = false;
  globalThis.fetch = async (url, init) => {
    const path = new URL(url).pathname;
    if (path === "/markets/quote") reviewed = true;
    if (path === "/state" && reviewed) net.state = { slot: "10" };
    return before(url, init);
  };
  await assert.rejects(run(), /snapshot changed/);
  assert.deepEqual([net.signs, net.posts], [0, 0]);
});

test("a shared book used only as a minimum opens before the other venue can ask for approval", async t => {
  const { net, reopen, venue, asset, wallet } = venueHistory(t, false, sale);
  const house = "a5".repeat(32);
  net.editBook = m => {
    m.clmm = { address: "a6".repeat(32), proofMode: "unproved" };
    m.books.push({ address: house, house: true, proofMode: "l1_proof", slots: [
      { maker: 1, ask: false, price: "5000000", qty: "5000000", seq: "0", owed: "0" }] });
    m.venueProofs.push({ address: house, venue: "orderbook", proofMode: "l1_proof" });
  };
  const floor = { address: venue, kind: "shared", give: sale.give, sell: true, tolerance: 300n, slot: "9", asset,
    fee: 5000n, pays: sale.paid };
  const quote = { anchor: network.anchor, commitment: "s", slot: "9", asset, address: house, kind: "house",
    feeParts: "10", sell: true, give: sale.give, pays: sale.paid, floor };
  const run = (r = quote) => reopen().trade(house, true, sale.give, sale.paid, undefined, r);
  wallet.approve = async ({ update }) => {
    net.signs++;
    assert.equal(update.what.order.market, house);
    assert.equal(update.what.order.least, sale.paid);
    throw Error("reached house approval");
  };
  for (const patch of [{ sell: false }, { asset: "1" }, { give: 1n }])
    await assert.rejects(run({ ...quote, floor: { ...floor, ...patch } }), /comparison changed/);
  net.bookState = "different";
  await assert.rejects(run(), /shared book/);
  delete net.bookState;
  net.shown = { commitment: h(50) };
  await assert.rejects(run(), /shared book/);
  delete net.shown;
  assert.deepEqual([net.signs, net.posts], [0, 0]);
  await assert.rejects(run(), /reached house approval/);
  assert.deepEqual([net.signs, net.posts], [1, 0]);
});

test("shared maker refuses an old review and missing or changed posting terms before approval", async t => {
  const { run, net, reopen, venue } = venueHistory(t, false, partial);
  const review = journalBook().review(network.anchor);
  for (const patch of [{ slot: "10" }, { commitment: "other" }, { address: HERE }, { opening: true }])
    await assert.rejects(reopen().rest(true, 0n, 0n, undefined, { address: venue, review: { ...review, ...patch },
      orderId: "3", collect: collection3 }), /snapshot changed/);
  await assert.rejects(reopen().rest(true, 5000000n, 25000000n, undefined, { address: venue, review }), /cross the book/);
  net.editBook = m => delete m.books[0].slots[0].postingNonce;
  await assert.rejects(run(), /posting nonces/);
  net.editBook = m => m.books[0].slots[0].postingNonce = "19";
  await assert.rejects(run(), /shared book/);
  assert.deepEqual([net.signs, net.posts], [0, 0]);
});
