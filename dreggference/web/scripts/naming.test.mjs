// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import test from "node:test";
import { base58 } from "../wallet-ext/src/wire.ts";
import { sealText, storeKey } from "../wallet-ext/src/vault.ts";
import { Names } from "../wallet-ext/src/names.ts";
import { asciiSkeleton, parseNameLocator as parse, resolveZooko, shadow } from "../src/lib/zooko_resolver.ts";
import { NamingBook, decryptBook, encryptBook } from "../src/lib/naming_book.ts";
import { legacyKey, storedTurn } from "../src/lib/naming_storage.ts";

const alice = "aa".repeat(32), bob = "bb".repeat(32);
const pin = { petname: "Molly", name: "alice", owner: alice };
const edge = { label: "Friend", name: "robert", principal_pin: bob, changes: "7" };
const book = { digest: "cc".repeat(32), snapshot: "4d6f6c6c79" };
const custody = async (byte = 1) => ({ key: await storeKey(new Uint8Array(32).fill(byte)), scope: "vault/address" });
const empty = { previous: null, legacy: null, sealed: null };

test("Local, global, scoped, web and direct locators have distinct canonical forms", () => {
  assert.deepEqual(parse("~Ana K"), { kind: "LocalPetname", label: "Ana K", explicit: true });
  assert.deepEqual(parse("alice"), { kind: "LocalPetname", label: "alice", explicit: false });
  assert.deepEqual(parse("@Alice"), { kind: "GlobalHandle", handle: "alice" });
  for (const slot of ["pay", "custody", "evm", "sol", "agent", "guard"])
    assert.deepEqual(parse("@Org/Team/" + slot), { kind: "ScopedPublic", owner: "org", path: ["team", slot], slot });
  assert.equal(parse("@" + alice + "/mount").owner, alice);
  assert.deepEqual(parse("secret:" + alice + "/Team/a"), { kind: "ScopedSecret", salt: alice, path: ["team", "a"] });
  assert.deepEqual(parse("github:Bob"), parse("web:github.com/bob"));
  assert.deepEqual(parse("@Bob.bsky.social"), parse("web:bsky.network/bob.bsky.social"));
  assert.deepEqual(parse("web:https://Example.org/test"), { kind: "WebAttested", origin: "example.org", handle: "test" });
  for (const s of [alice, "0x" + alice, base58(alice)]) assert.deepEqual(parse(s), { kind: "Direct", hex: alice });
  for (const s of ["", "~", "@a", "@-abc", "@abc-", "@a.b", "@аlice", "@org//pay", "@org/..", "@org/%2f",
    "web:foo@bar.org/a", "web:http://example.org/bob", "github:a/b", "secret:abcd/test", "secret:" + alice + "/",
    "secret:" + alice + "/a/../b", "x\u202ey", "~a\u200bb", "fake:bob"])
    assert.throws(() => parse(s), e => !e.message.includes(alice), s);
});

test("ASCII UTS #39 lookalikes and the wallet's stricter folds only block, never select", () => {
  for (const [a, b] of [["molly", "rn0l1y"], ["Alice", "Ａ｜ісе"], ["Alice", "аlісе"], ["Alice", "a-Iice"], ["www", "vvvvvv"]])
    assert.equal(asciiSkeleton(a), asciiSkeleton(b));
  for (const source of ["DirectoryName", "EdgeName"]) {
    for (const [label, match] of [["molly", "exact"], ["rn0l1y", "confusable"]]) {
      assert.deepEqual(shadow([pin], source, label, bob), { kind: "PhishingShadowRefusal", source, match });
      assert.equal(shadow([pin], source, label, alice), undefined);
    }
  }
  assert.equal(resolveZooko("rn0l1y", [pin], []).kind, "DirectoryName");
  assert.throws(() => resolveZooko("~rn0l1y", [pin], []));
});

test("Local pins, edges, directory and addresses resolve in priority order", () => {
  const same = { ...edge, label: "Molly", principal_pin: alice };
  assert.equal(resolveZooko("molly", [pin], [same]).kind, "LocalPetname");
  assert.equal(resolveZooko("Friend", [pin], [edge]).kind, "EdgeName");
  assert.equal(resolveZooko("bob", [pin], [edge]).kind, "DirectoryName");
  assert.equal(resolveZooko(alice, [], []).kind, "Direct");
  assert.equal(resolveZooko(alice, [{ ...pin, petname: alice }], []).kind, "LocalPetname");
  assert.equal(resolveZooko(alice, [], [{ ...edge, label: alice }]).kind, "EdgeName");
  assert.equal(resolveZooko("molly", [pin], [{ ...edge, label: "Molly" }]).kind, "PhishingShadowRefusal");
  assert.equal(resolveZooko("rn0l1y", [pin], [{ ...edge, label: "rn0l1y" }]).kind, "PhishingShadowRefusal");
  assert.throws(() => resolveZooko("~unknown", [pin], []));
});

test("AES-256-GCM authenticates the book, edge cache, wallet and network", async () => {
  const c = await custody(), saved = { book, edges: [edge] };
  assert.equal(c.key.algorithm.length, 256);
  assert.equal(c.key.extractable, false);
  const sealed = await encryptBook(c, saved);
  for (const secret of [book.snapshot, book.digest, edge.label, edge.name, edge.principal_pin]) assert.ok(!sealed.includes(secret));
  assert.deepEqual(await decryptBook(c, sealed), saved);
  const value = JSON.parse(sealed);
  assert.equal(atob(value.iv).length, 12);
  assert.notEqual(JSON.parse(await encryptBook(c, saved)).iv, value.iv);
  await assert.rejects(decryptBook(await custody(2), sealed));
  await assert.rejects(decryptBook({ ...c, scope: "elsewhere/address" }, sealed));
  value.ciphertext = (value.ciphertext.startsWith("A") ? "B" : "A") + value.ciphertext.slice(1);
  await assert.rejects(decryptBook(c, JSON.stringify(value)));
});

function storage() {
  const entries = new Map();
  return { getItem: k => entries.get(k) ?? null, setItem: (k, v) => entries.set(k, v), removeItem: k => entries.delete(k) };
}

function reader(c, found = {}) {
  const reads = [];
  const desk = {
    looks: [], names: 1, open: async b => {
      if (b && b.digest !== book.digest) throw new Error(pin.petname);
      return { pins: b ? [pin] : [] };
    },
    pins: async () => ({ pins: [pin], book }),
    pin: async () => { throw new Error(pin.petname); },
  };
  const worker = new NamingBook(desk, async name => {
    reads.push(name);
    return { name, owner: bob, changes: "7", account: alice, payment: "pay", solana: bob, warning: null, petname: null, ...found };
  }, c);
  return { reads, worker, lookup: (text, sealed) => worker.handle({ op: { kind: "lookup", text }, storage: { ...empty, sealed } }) };
}

test("Global plaintext and scoped wallet history migrate once, only after durable write", async () => {
  const c = await custody();
  for (const [key, old] of [[legacyKey, book], ["p/people", book], ["p/people", await sealText(c.key, "people", JSON.stringify(book))]]) {
    const store = storage(), { worker } = reader(c);
    store.setItem(key, JSON.stringify(old));
    const turn = () => storedTurn(store, "p/", () => true, storage => worker.handle({ op: { kind: "contacts" }, storage }));
    const set = store.setItem;
    store.setItem = () => { throw new Error("quota"); };
    await assert.rejects(turn(), /quota/);
    assert.equal(store.getItem(key), JSON.stringify(old));
    store.setItem = set;
    const first = await turn(), sealed = store.getItem("p/naming.v2");
    assert.equal(store.getItem(key), null);
    assert.equal((await decryptBook(c, sealed)).book.digest, book.digest);
    assert.deepEqual(first.contacts, [{ name: "alice", owner: alice }]);
    assert.deepEqual(await turn(), first);
    assert.equal(store.getItem("p/naming.v2"), sealed);
  }
  const store = storage(), { worker } = reader(c);
  store.setItem(legacyKey, JSON.stringify({ ...book, digest: bob }));
  await assert.rejects(storedTurn(store, "p/", () => true, storage => worker.handle({ op: { kind: "contacts" }, storage })),
    e => !e.message.includes(pin.petname));
  assert.ok(store.getItem(legacyKey));
  assert.equal(store.getItem("p/naming.v2"), null);
});

test("Worker refuses before exposing endpoints, hides labels and revalidates cached edge owners", async () => {
  const c = await custody(), sealed = await encryptBook(c, { book, edges: [edge] });
  const other = reader(c);
  for (const label of ["@molly", "@rn0l1y", "~Molly", "@alice", "@molly/pay"]) {
    const { result } = await other.lookup(label, sealed);
    assert.equal(result.kind, "PhishingShadowRefusal");
    assert.equal("of" in result, false);
  }
  const same = reader(c, { owner: alice, petname: pin.petname });
  const local = await same.lookup("~Molly", sealed);
  assert.deepEqual(same.reads, ["alice"]);
  assert.equal(local.result.of.saved, true);
  assert.ok(!JSON.stringify(local).includes(pin.petname));
  assert.equal((await same.lookup("Friend", sealed)).result.kind, "PhishingShadowRefusal");
  const live = reader(c, { edge_label: "Friend" });
  const cached = await live.lookup("@robert", await encryptBook(c, { book, edges: [] }));
  assert.deepEqual((await decryptBook(c, cached.write)).edges, [edge]);
  assert.equal((await live.lookup("Friend", cached.write)).result.of.via, "EdgeName");
  assert.equal((await reader(c, { edge_label: "rn0l1y" }).lookup("@robert", sealed)).result.kind, "PhishingShadowRefusal");
  await assert.rejects(live.worker.handle({ op: { kind: "save", label: "X", reviewed: { name: "robert", owner: alice, changes: "7" } },
    storage: { ...empty, sealed } }), /again/);
});

test("Preview never queries the owner for unknown slots or sends the rendezvous secret", async () => {
  const c = await custody(), r = reader(c);
  for (const text of ["github:alice", "@alice/guard", "@alice/sub/pay", "secret:" + alice + "/guard"]) {
    const preview = await r.lookup(text, null);
    assert.ok(!JSON.stringify(preview).includes(alice));
    assert.equal("of" in preview.result, false);
  }
  assert.deepEqual(r.reads, []);
  assert.equal((await r.lookup("@robert/pay", null)).result.of.solana, null);
  assert.equal((await r.lookup("@robert/sol", null)).result.of.payment, null);
});

test("The private lookup keeps both binary PIR rounds in Names and checks the pinned account", async () => {
  const calls = [], ok = (ok, byte = 1) => ({ ok, blob: Uint8Array.of(byte) });
  const names = new Names(async () => ({ call(request) {
    if (request.root) return ok({ root: "root" });
    if (request.ask) { assert.equal(request.ask.name, "alice"); return ok(null, 3); }
    if (request === "record") return ok(null, 4);
    if (request === "finish") return ok(null);
    return ok(true);
  } }));
  const node = { names: async () => ({ account: { escape: { self: {} }, package_hex: "00" }, names: 1, private: true }),
    octets: async (path, body) => { calls.push([path, [...(body ?? [])]]); return Uint8Array.of(2); } };
  const core = { call: req => { assert.equal(req.verifyAccount.anchor, "pin"); return { commitment: alice }; } };
  assert.equal(await names.find("alice", core, node, { anchor: "pin" }), null);
  assert.deepEqual(calls, [["/names/tables", []], ["/names/key", [1]], ["/names/ask", [2, 0, 3]], ["/names/ask", [2, 1, 4]]]);
});
