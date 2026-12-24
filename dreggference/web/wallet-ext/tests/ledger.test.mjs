// SPDX-License-Identifier: AGPL-3.0-or-later
// What the wallet can still name after an answer was lost or a page was closed. A node and Solana are played. `node --test wallet-ext/tests/`
import assert from "node:assert/strict";
import { test } from "node:test";
import { Ledger, kept } from "../src/ledger.ts";
import { Names } from "../src/names.ts";
import { Node } from "../src/node.ts";

const h = n => "11".repeat(n), ME = "22".repeat(32), HERE = "33".repeat(32), PAID = "05".repeat(32);
const network = { name: "Test", rpc: "http://127.0.0.1:1", sequencer: "http://127.0.0.1:2", bridge: h(32), vault: h(32), chain: h(50), instance: h(32), anchor: h(156), solana: h(50), programs: [], oneTime: false, notes: false };
const base58 = "LbUiWL3xVV8hTFYBVdbTNrpDo41NKS6o3LHHuDzjfcY";      // PAID, as people write it

/** A wallet with a list of its own, before a node of `net.batches` batches, each with the exits of `net.exits`. While `net.down`, the node answers nothing. */
function played(net, list = []) {
  const store = new Map([["activity", list]]);
  const core = { call(r) {
    if (r.signerKey) return h(50);
    if (r.accountAt) return HERE;
    if (r.verifyLight) return { seq: String(net.batches - 1), postState: "s", signers: 3, soundnessBits: 80 };
    if (r.verifyAccount) return { mine: true, held: null, plain: false, nonce: "1", commitment: h(50), lamports: "9000000" };
    if (r.exits) return r.exits.of.exits.flatMap((x, index) => x.to === r.exits.to ? [index] : []);
    if (r.places) return { vault: base58, records: [base58] };
    throw new Error("not played: " + JSON.stringify(r).slice(0, 200));
  } };
  const wallet = { core, account: { address: base58, publicKey: ME }, network: async () => network, pins: async () => ({}), lists: () => ({ get: async k => structuredClone(store.get(k)), set: async (k, v) => { store.set(k, structuredClone(v)); } }),
    approve: async () => ({ signature: "aa" }), holdings: async () => [], claims: async () => [], oneTimeKey: async () => h(32), madeOneTime: async () => {}, readsLetters: () => false, letters: async () => [] };
  globalThis.fetch = async (url, init) => {
    const { pathname, port } = new URL(url), say = ok => new Response(JSON.stringify({ ok }));
    if (port === "1") {
      const { method } = JSON.parse(init.body);
      return new Response(JSON.stringify({ jsonrpc: "2.0", id: 1, result: method.startsWith("getMinimum") ? 890880 : { context: {}, value: method === "getBalance" ? 5000000 : null } }));
    }
    if (net.down) throw new TypeError("fetch failed");
    if (pathname === "/state") return say({ batches: String(net.batches), slot: "9", commitment: "s", light: "00", of: null, pool: null, window: [] });
    if (pathname.startsWith("/light/account/")) return say({ package_hex: "00", owner_hex: null, data_hex: null, number: "0", escape: { signer: "00" } });
    if (pathname.startsWith("/light/batch/")) return say({ header_hex: "00", exits: net.exits[Number(pathname.split("/").pop())] ?? [] });
    if (init?.method === "POST" || init?.body) { net.taken = JSON.parse(init.body); net.onTaken?.(); return say({ seq: String(net.batches - 1) }); }
    return new Response(JSON.stringify({ error: "no such thing here" }), { status: 404 });
  };
  return { ledger: new Ledger(wallet, new Names(async () => { throw new Error("no names"); })), store };
}
const pays = lamports => ({ recipient_hex: PAID, lamports: String(lamports), kind: 0, what_hex: "" });

test("a withdrawal whose answer was lost is found, and its payout can be claimed", async () => {
  const net = { batches: 4, exits: {} };
  net.onTaken = () => { net.down = true; net.exits[4] = [pays(7), pays(1_000_000)]; };
  const { ledger, store } = played(net);
  await assert.rejects(ledger.withdraw(1_000_000n, base58));
  assert.ok(net.taken, "the node had it");
  const [lost] = store.get("activity");
  assert.deepEqual([lost.status, lost.leaving.to, lost.leaving.lamports, lost.leaving.from], ["failed", PAID, "1000000", "4"]);

  net.down = false; net.batches = 6;
  const { exits } = await ledger.overview();
  assert.deepEqual(exits.map(e => [e.seq, e.to, e.lamports, e.claimed]), [["4", PAID, "1000000", false]]);
  const [found] = store.get("activity");
  assert.deepEqual([found.status, found.exit.index, "leaving" in found && found.leaving !== undefined], ["done", 1, false]);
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

test("the list keeps what the wallet has to find again", () => {
  const old = x => ({ id: JSON.stringify(x), at: 0, title: "", status: "done", detail: "", ...x });
  const offer = { intent: "i", nullifier: "n", sell: true, amount: "1", least: "1", until: "9" }, link = { seed: "s", lamports: "1", taken: false }, exit = { to: PAID, lamports: "1", index: 0, claimed: false };
  const leaving = { to: PAID, lamports: "1", from: "0", until: "9", ofNote: false }, hall = { deposit: "d", batch: "1", taken: false };
  const recent = Array.from({ length: 30 }, (_, i) => old({ seq: String(i) }));
  const stay = [{ offer }, { link }, { exit }, { leaving }, { hall }].map(old), go = [{}, { offer: { ...offer, gone: true } }, { link: { ...link, taken: true } }, { exit: { ...exit, claimed: true } }, { hall: { ...hall, taken: true } }].map(old);
  assert.deepEqual(kept([...recent, ...go, ...stay]), [...recent, ...stay]);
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
