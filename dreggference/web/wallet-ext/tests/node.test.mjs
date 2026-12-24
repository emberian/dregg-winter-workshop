// SPDX-License-Identifier: AGPL-3.0-or-later
// Numbers, addresses and pins as the wallet hands them to a node. `node --test wallet-ext/tests/`
import assert from "node:assert/strict";
import { test } from "node:test";
import { U64, actionJson, baseUrl, words } from "../src/node.ts";
import { backupOf } from "../src/vault.ts";
import { Wallet, readNetwork } from "../src/wallet.ts";
import { address32, units } from "../src/wire.ts";

test("an action keeps every digit of its numbers", () => {
  const key = "ffffffffffffffff" + "0100000000000000" + "00".repeat(15) + "80";
  assert.equal(actionJson({ kind: "x", key: words(key), to: null, sell: false, amount: new U64((1n << 64n) - 1n) }),
    '{"kind":"x","key":[18446744073709551615,1,0,9223372036854775808],"to":null,"sell":false,"amount":18446744073709551615}');
});

test("an amount has a point or a comma, and is refused where the two readings differ", () => {
  for (const [text, n] of [["0.5", 500n], ["0,5", 500n], [" 12,25 ", 12250n], ["0,125", 125n], ["1.500", 1500n], ["7", 7000n]]) assert.equal(units(text, 3), n, text);
  for (const bad of ["1,500", "1,500.5", "1.2,3", ",5", "5,", "-1", "0.0005", ""]) assert.equal(units(bad, 3), undefined, bad);
});

test("an address has one spelling", () => {
  assert.equal(address32("11111111111111111111111111111111"), "00".repeat(32));
  assert.equal(address32("LbUiWL3xVV8hTFYBVdbTNrpDo41NKS6o3LHHuDzjfcY"), "05".repeat(32));
  for (const bad of ["1" + "LbUiWL3xVV8hTFYBVdbTNrpDo41NKS6o3LHHuDzjfcY", "0".repeat(32), "", "z".repeat(44)]) assert.throws(() => address32(bad), /Not a Solana address/);
});

test("a node is on https or this machine", () => {
  assert.equal(baseUrl("http://127.0.0.1:18990/", "node"), "http://127.0.0.1:18990");
  for (const bad of ["http://node.example", "https://a:b@node.example", "ftp://127.0.0.1", "", 5]) assert.throws(() => baseUrl(bad, "node"), /not an https URL/);
});

test("a pin has the ledger's programs, or was made before there were any", () => {
  const h = n => "11".repeat(n), old = { name: "n", rpc: "https://rpc.example", sequencer: "https://node.example", bridge: h(32), vault: h(32), chain: h(50), instance: h(32), anchor: h(156) };
  assert.deepEqual([readNetwork(old).solana, readNetwork(old).programs], [null, []]);
  assert.deepEqual(readNetwork({ ...old, solana: h(50), programs: [h(32)], more: 1 }), { ...old, solana: h(50), programs: [h(32)], oneTime: false, notes: true, sealers: null });
  assert.equal(readNetwork({ ...old, sealers: h(32) }).sealers, h(32));
  // A network of one-time keys has private notes only where its pin says so.
  assert.deepEqual([{}, { notes: true }].map(x => readNetwork({ ...old, oneTime: true, ...x })).map(n => [n.oneTime, n.notes]), [[true, false], [true, true]]);
  for (const bad of [{ programs: [h(32)] }, { solana: h(50), programs: [h(31)] }, { solana: h(32) }, { solana: h(50), programs: {} }, { oneTime: "yes" }, { sealers: h(50) }, { sealers: true }]) assert.throws(() => readNetwork({ ...old, ...bad }));
});

test("a one-time key signs one update, and a second only where no batch took the first", async () => {
  const h = n => "11".repeat(n), kept = new Map([["network", { name: "n", rpc: "https://rpc.example", sequencer: "https://node.example", bridge: h(32), vault: h(32), chain: h(50), instance: h(32), anchor: h(156), oneTime: true }]]);
  let slot = "7", signs = "";
  const seen = [], core = { open() {}, takeJob: () => undefined, call(r) {
    if (r === "account") return { address: "me" };
    if (r.review) return { title: "", effects: [], shown: "s", refused: null };
    if (r.authorize) { const u = r.authorize.request.update; seen.push(u.slot); return { auth: ["00"], uses: [{ account: "a", nonce: u.nonce, digest: signs + u.slot + u.salt }] }; }
  } };
  const wallet = new Wallet(core, { get: async k => structuredClone(kept.get(k)), set: async (k, v) => { kept.set(k, structuredClone(v)); } }, async kind => kind === "intent" ? "s" : true, async () => new Uint8Array());
  await wallet.create(await backupOf(new Uint8Array(32).fill(1)), "correct horse battery");
  const fetched = globalThis.fetch;
  globalThis.fetch = async () => new Response(JSON.stringify({ ok: { seq: "1", slot } }));
  try {
    const sign = (nonce, salt) => wallet.approve({ update: { nonce, salt, slot: "0" } });
    await sign("3", "x"); await sign("3", "x");
    assert.deepEqual(seen, ["7", "7"], "the slot is the node's when the user has said yes");
    slot = "8"; await sign("3", "x");
    slot = "9"; await assert.rejects(sign("3", "x"), /signs no other/);
    slot = "8"; await sign("3", "x");
    slot = "9"; await sign("4", "y");
    await assert.rejects(sign("3", "z"), /older state/);
  } finally { globalThis.fetch = fetched; }
});

test("a transaction is signed for a test network that the site names, and for no other", async () => {
  const h = n => "11".repeat(n), kept = new Map([["network", { name: "n", rpc: "https://rpc.example", sequencer: "https://node.example", bridge: h(32), vault: h(32), chain: h(50), instance: h(32), anchor: h(156) }]]);
  const core = { open() {}, takeJob: () => undefined, call: r => r === "account" ? { address: "me" } : r.review ? { title: "", effects: [], shown: "s", refused: null } : { signedTransaction: "00" } };
  const wallet = new Wallet(core, { get: async k => structuredClone(kept.get(k)), set: async (k, v) => { kept.set(k, structuredClone(v)); } }, async kind => kind === "intent" ? "s" : true, async () => new Uint8Array());
  await wallet.create(await backupOf(new Uint8Array(32).fill(1)), "correct horse battery");
  await wallet.serve("https://site.example", { method: "connect" });
  const sign = chain => wallet.serve("https://site.example", { method: "sign", account: "me", request: { transaction: { transaction: "00" } }, ...(chain ? { chain } : {}) });
  await assert.rejects(sign(), /does not say which network/);
  await assert.rejects(sign("solana:mainnet"), /test networks only/);
  assert.deepEqual(await sign("solana:devnet"), { signedTransaction: "00" });
});
