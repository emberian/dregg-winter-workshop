// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import test from "node:test";
import { existsSync } from "node:fs";
import { createHash } from "node:crypto";
import { MessageChannel, Worker } from "node:worker_threads";
import { once } from "node:events";
import { base58 } from "../wallet-ext/src/wire.ts";
import { openText, sealText, storeKey } from "../wallet-ext/src/vault.ts";
import { checkPetname, asciiSkeleton, uts39AsciiSkeleton, parseNameLocator as parse, resolveZooko, shadow } from "../src/lib/zooko_resolver.ts";
import { NamingBook } from "../src/lib/naming_book.ts";
import { contactRoots, forgetContacts, storedTurn } from "../src/lib/naming_storage.ts";

const alice = "aa".repeat(32), bob = "bb".repeat(32);
const pin = { petname: "Molly", name: "alice", owner: alice };
const edge = { label: "Friend", name: "robert", principal_pin: bob, changes: "7" };
const book = { digest: "cc".repeat(32), snapshot: "4d6f6c6c79" };
const custody = async (byte = 1) => ({ key: await storeKey(new Uint8Array(32).fill(byte)), scope: "vault/address" });
const empty = { previous: null, sealed: null, witness: null };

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
  assert.equal(uts39AsciiSkeleton("0I1|m"), "Olllrn");
  assert.deepEqual(parse("bsky:bob"), parse("@bob.bsky.social"));
  for (const [a, b] of [["molly", "rn0l1y"], ["Alice", "Ａ｜ісе"], ["Alice", "аlісе"], ["Alice", "a-Iice"], ["www", "vvvvvv"]])
    assert.equal(asciiSkeleton(a), asciiSkeleton(b));
  for (const source of ["DirectoryName", "EdgeName"]) {
    for (const [label, match] of [["molly", "exact"], ["rn0l1y", "confusable"], ["alice", "exact"], ["a1ice", "confusable"]]) {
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
  for (const address of [alice, "0x" + alice, "0x" + alice.slice(0, 40), base58(alice), "1".repeat(32)]) {
    assert.throws(() => checkPetname(" " + address + " "));
    assert.throws(() => parse("~" + address));
    assert.equal(resolveZooko(address, [{ ...pin, petname: address }], [{ ...edge, label: address }]).kind, "Direct");
  }
  assert.equal(resolveZooko("molly", [pin], [{ ...edge, label: "Molly" }]).kind, "PhishingShadowRefusal");
  assert.equal(resolveZooko("@molly", [pin], [{ ...edge, label: "Molly" }]).kind, "DirectoryName");
  assert.equal(resolveZooko("rn0l1y", [pin], [{ ...edge, label: "rn0l1y" }]).kind, "PhishingShadowRefusal");
  assert.throws(() => resolveZooko("~unknown", [pin], []));
});

async function encryptBook(c, saved) {
  return JSON.stringify(await sealText(c.key, "names/v2/" + c.scope, JSON.stringify(saved)));
}

function roots() {
  return {
    value: undefined,
    async read() { return this.value; },
    async commit(_, expected, next) {
      if (this.value !== expected) throw new Error("changed");
      this.value = next;
    },
  };
}

async function opened(c, value) {
  const [head, body] = JSON.parse(value);
  const anchor = JSON.parse(await openText(c.key, "names/anchor/v3/" + c.scope, head));
  const saved = JSON.parse(await openText(c.key, "names/book/v3/" + c.scope + "/" + anchor.book_epoch, body));
  return { ...anchor, saved };
}

test("The root authenticates the book, edge cache, epoch, wallet and network", async () => {
  const c = await custody(), saved = { book, edges: [edge] };
  const r = reader(c);
  await r.lookup("@alice", await encryptBook(c, saved));
  const sealed = r.roots.value;
  for (const secret of [book.snapshot, book.digest, edge.label, edge.name, edge.principal_pin]) assert.ok(!sealed.includes(secret));
  const root = await opened(c, sealed);
  assert.deepEqual(root.saved, saved);
  assert.equal(root.book_epoch, 1);
  assert.equal(root.book_digest, createHash("sha256").update(JSON.stringify(saved)).digest("hex"));
  for (const other of [await custody(2), { ...c, scope: "different/address" }])
    await assert.rejects(reader(other, {}, r.roots).lookup("@alice", null), /could not be opened/);
  const [head, body] = JSON.parse(sealed);
  const damage = x => ({ ...x, ciphertext: x.ciphertext.slice(2) });
  for (const changed of [[damage(head), body], [head, damage(body)], [body, head]]) {
    r.roots.value = JSON.stringify(changed);
    await assert.rejects(r.lookup("@alice", null), /could not be opened/);
  }
});

function storage() {
  const entries = new Map();
  return { getItem: k => entries.get(k) ?? null, setItem: (k, v) => entries.set(k, v), removeItem: k => entries.delete(k) };
}

function reader(c, found = {}, state = roots(), saved = pin) {
  const reads = [], walks = [];
  const desk = {
    looks: [], names: 1, open: async b => {
      if (b && b.digest !== book.digest) throw new Error(pin.petname);
      return { pins: b ? [saved] : [] };
    },
    pins: async () => ({ pins: [saved], book }),
    unpin: async petname => { assert.equal(petname, saved.petname); return { pins: [] }; },
    pin: async () => { throw new Error(pin.petname); },
  };
  const worker = new NamingBook(desk, async name => {
    reads.push(name);
    return found && { name, owner: bob, changes: "7", account: alice, payment: "pay", solana: bob, warning: null, petname: null, ...found };
  }, c, undefined, state, async what => {
    walks.push(what);
    const receipt = { batch: "3", bytes: new Uint8Array() };
    if (found?.ended) return { ended: found.ended, receipt };
    return { name: "", owner: bob, root: bob, changes: "7", account: null, payment: null, solana: bob, warning: null, petname: null, receipt, ...found };
  });
  return { roots: state, reads, walks, worker, lookup: (text, sealed = null, witness = null, seen = undefined) =>
    worker.handle({ op: { kind: "lookup", text }, storage: { ...empty, sealed, witness }, seen }) };
}

// Node workers lack IndexedDB. Keep the request order and transactional
// commit boundary, including an aborted compare-and-swap.
function memoryDatabase(rows) {
  return { open() {
    const request = { result: { close() {}, transaction() {
      let aborted = false, pending = 0;
      const writes = new Map();
      const read = result => {
        pending++;
        const row = { result };
        queueMicrotask(() => {
          row.onsuccess?.();
          if (!--pending && !aborted) {
            for (const [key, value] of writes) if (value === undefined) rows.delete(key); else rows.set(key, value);
            tx.oncomplete();
          }
        });
        return row;
      };
      const tx = { abort() { aborted = true; tx.onabort(); }, objectStore() { return {
        get: k => read(rows.get(k)), getAllKeys: () => read([...rows.keys()]),
        put(v, k) { writes.set(k, v); }, delete(k) { writes.set(k, undefined); }
      }; } };
      return tx;
    } } };
    queueMicrotask(() => request.onsuccess());
    return request;
  } };
}

function installDatabase(t, value) {
  const previous = Object.getOwnPropertyDescriptor(globalThis, "indexedDB");
  t.after(() => {
    if (previous) Object.defineProperty(globalThis, "indexedDB", previous);
    else delete globalThis.indexedDB;
  });
  Object.defineProperty(globalThis, "indexedDB", { configurable: true, value });
}

test("A wallet checkpoint refuses a missing, stale or substituted book across restarts", async t => {
  const rows = new Map();
  installDatabase(t, memoryDatabase(rows));
  const c = await custody(), found = { owner: alice, petname: pin.petname };
  const fresh = () => reader(c, found, contactRoots);
  const key = "names/book/v3/" + c.scope, anchor = "names/anchor/v3/" + c.scope;
  const old = await encryptBook(c, { book, edges: [] });
  await fresh().lookup("@alice", old);
  const first = rows.get(key), token = await contactRoots.read(c.scope);
  await fresh().lookup("@alice");
  const current = rows.get(key), checkpoint = rows.get(anchor);
  await assert.rejects(contactRoots.commit(c.scope, token, token), /changed/);
  rows.delete(key);
  await assert.rejects(fresh().lookup("@alice", old), /could not be opened/);
  rows.set(key, first);
  await assert.rejects(fresh().lookup("@alice"), /could not be opened/);
  const other = reader(c, found);
  await other.lookup("@alice", await encryptBook(c, { book, edges: [edge] }));
  await other.lookup("@alice");
  rows.set(key, JSON.parse(other.roots.value)[1]); // same epoch and key, different digest
  await assert.rejects(fresh().lookup("@alice"), /could not be opened/);
  assert.deepEqual(rows.get(anchor), checkpoint);
  rows.set(key, current);
  rows.delete(anchor);
  await assert.rejects(fresh().lookup("@alice"), /could not be opened/);
  rows.set(anchor, checkpoint);
  assert.equal((await fresh().lookup("@alice")).result.of.saved, true);
});

test("A sealed witness refuses a contact store that was emptied or restored whole", async t => {
  const rows = new Map(), store = storage(), c = await custody(), floor = "p/naming.witness";
  installDatabase(t, memoryDatabase(rows));
  // Every turn is a restarted worker with no memory of the last one.
  const turn = (custody = c) => storedTurn(store, "p/", () => true, storage =>
    reader(custody, { owner: alice, petname: pin.petname }, contactRoots).worker.handle({ op: { kind: "lookup", text: "@alice" }, storage }));
  store.setItem("p/naming.v2", await encryptBook(c, { book, edges: [] }));
  await turn();
  const first = new Map(rows), early = store.getItem(floor);
  await turn();
  const second = new Map(rows), late = store.getItem(floor);
  assert.notEqual(early, late);
  for (const secret of [pin.petname, alice, "book_digest"]) assert.ok(!late.includes(secret));
  const lay = from => { rows.clear(); for (const [k, v] of from) rows.set(k, v); };
  for (const stale of [new Map(), first]) {
    lay(stale);
    await assert.rejects(turn(), /ContactsRolledBack/);
    assert.deepEqual(rows, stale);
    assert.equal(store.getItem(floor), late);
  }
  // A crash between the root and its witness, or a lost witness, is made good.
  for (const behind of [early, null]) {
    lay(second);
    if (behind === null) store.removeItem(floor); else store.setItem(floor, behind);
    await turn();
    assert.equal(JSON.parse(await openText(c.key, "names/witness/v3/" + c.scope, JSON.parse(store.getItem(floor)))).book_epoch, 3);
  }
  for (const other of [await custody(2), { ...c, scope: "different/address" }]) {
    lay(new Map());
    await reader(other, {}, contactRoots).lookup("@robert");
    await assert.rejects(turn(other), /could not be opened/);
  }
});

test("A restarted naming worker refuses a root below the Cipherclerk worker's witness", async () => {
  const c = await custody(), r = reader(c, { owner: alice, petname: pin.petname });
  await r.lookup("@alice", await encryptBook(c, { book, edges: [] }));
  const first = r.roots.value, { witness } = await r.lookup("@alice");
  const again = state => reader(c, {}, Object.assign(roots(), { value: state })).lookup("@robert", null, null, witness);
  for (const stale of [undefined, first]) await assert.rejects(again(stale), /ContactsRolledBack/);
  assert.equal((await again(r.roots.value)).witness.length > 0, true);
});

test("A wallet that never kept anybody lists nobody without opening a book, and a lost book is still refused", async () => {
  const c = await custody(), never = new Proxy({}, { get() { throw new Error("the module was asked for"); } }), kept = roots();
  const worker = new NamingBook(never, async () => { throw new Error("a lookup"); }, c, undefined, kept), ask = (storage = empty, seen) => worker.handle({ op: { kind: "contacts" }, storage, ...(seen ? { seen } : {}) });
  assert.deepEqual(await ask(), { result: { kind: "contacts", contacts: [] } });
  assert.equal(kept.value, undefined);
  const r = reader(c), { witness } = await r.lookup("@robert");
  for (const lost of [ask({ ...empty, witness }), ask(empty, witness)]) await assert.rejects(lost, /ContactsRolledBack/);
  // With a book there the module is asked for.
  await assert.rejects(new NamingBook(never, async () => null, c, undefined, r.roots).handle({ op: { kind: "contacts" }, storage: { ...empty, witness } }), /could not be opened/);
});

test("Signing out takes the wallet's contacts on every network and nothing else", async t => {
  const rows = new Map([["seed", "key"]]);
  installDatabase(t, memoryDatabase(rows));
  const names = (scope, value) => { for (const kind of ["anchor", "book"]) rows.set("names/" + kind + "/v3/" + scope, value); };
  for (const scope of ["one/mine", "two/mine", "beside/one/mine", "one/other"]) names(scope, scope);
  await forgetContacts("mine");
  assert.deepEqual([...rows.keys()], ["seed", "names/anchor/v3/one/other", "names/book/v3/one/other"]);
});

test("A label saved under an older rule still guards its owner and can be removed", async () => {
  const c = await custody();
  for (const petname of ["Bob @ work", "a/b", alice]) {
    const saved = { ...pin, petname }, sealed = await encryptBook(c, { book, edges: [{ ...edge, label: petname }, edge] });
    const r = reader(c, {}, roots(), saved);
    assert.equal((await r.lookup("@alice", sealed)).result.kind, "PhishingShadowRefusal");
    assert.deepEqual((await opened(c, r.roots.value)).saved.edges, [edge]);
    assert.throws(() => resolveZooko("~" + petname, [saved], []));
    const { result } = await r.worker.handle({ op: { kind: "remove", owner: alice }, storage: empty });
    assert.deepEqual(result.contacts, []);
  }
});

test("A record that went back, changed its label or owner, or is gone yields no endpoint", async () => {
  const c = await custody(), cached = await encryptBook(c, { book, edges: [edge] }), plain = await encryptBook(c, { book, edges: [] });
  const held = { edge_label: "Friend" };
  assert.equal((await reader(c, held).lookup("@robert", cached)).result.kind, "Lookup");
  for (const [found, sealed] of [[{ ...held, changes: "6" }, cached], [{ edge_label: "Other" }, cached],
    [{ ...held, owner: "dd".repeat(32) }, cached], [{ warning: "x" }, plain]]) {
    const { result } = await reader(c, found).lookup("@robert", sealed);
    assert.deepEqual([result.kind, "of" in result], ["PhishingShadowRefusal", false]);
  }
  await assert.rejects(reader(c, null).lookup("@alice", plain), /missing from this directory/);
  assert.equal((await reader(c, null).lookup("@robert", plain)).result.of, null);
});

test("A blocked request cannot commit after reporting failure", async t => {
  const events = [];
  const request = { result: { close() { events.push("closed"); }, transaction() { events.push("opened"); } } };
  installDatabase(t, { open: () => request });
  const attempt = contactRoots.commit("scope", undefined, "new");
  request.onblocked();
  await assert.rejects(attempt, /contact store/);
  request.onsuccess();
  assert.deepEqual(events, ["closed"]);
});

test("Only authenticated books migrate, and only after a durable worker commit", async () => {
  const c = await custody();
  for (const key of ["p/people", "p/naming.v2"]) {
    const store = storage(), { worker, roots } = reader(c);
    const turn = () => storedTurn(store, "p/", () => true, storage => worker.handle({ op: { kind: "contacts" }, storage }));
    store.setItem(key, JSON.stringify(book));
    await assert.rejects(turn(), /could not be opened/);
    assert.equal(roots.value, undefined);
    const old = key.endsWith("v2") ? await encryptBook(c, { book, edges: [] }) : JSON.stringify(await sealText(c.key, "people", JSON.stringify(book)));
    store.setItem(key, old);
    const save = roots.commit;
    roots.commit = async () => { throw new Error("quota"); };
    await assert.rejects(turn(), /commit/);
    assert.equal(store.getItem(key), old);
    roots.commit = save;
    const first = await turn();
    assert.equal(store.getItem(key), null);
    assert.deepEqual(first.contacts, [{ name: "alice", owner: alice }]);
    assert.equal((await opened(c, roots.value)).saved.book.digest, book.digest);
    const committed = roots.value;
    store.setItem(key, old); // crash after the transactional commit but before cleanup
    assert.deepEqual(await turn(), first);
    assert.equal(store.getItem(key), null);
    assert.equal(roots.value, committed);
  }
});

test("Page deletion, replacement and replay cannot reset pins, even across worker restart", async () => {
  const c = await custody(), r = reader(c, { edge_label: "Friend" });
  const old = await encryptBook(c, { book, edges: [] });
  await r.lookup("@robert", old);
  const committed = r.roots.value;
  const restarted = reader(c, { edge_label: "Friend" }, r.roots);
  for (const sealed of [null, old]) {
    assert.equal((await restarted.lookup("@alice", sealed)).result.kind, "PhishingShadowRefusal");
    assert.equal((await restarted.lookup("Friend", sealed)).result.of.via, "EdgeName");
  }
  for (const change of [{ sealed: await encryptBook(c, { book, edges: [] }) },
    { previous: JSON.stringify(book) }]) {
    const reads = restarted.reads.length;
    await assert.rejects(restarted.worker.handle({ op: { kind: "lookup", text: "@alice" }, storage: { ...empty, ...change } }), /ContactsRolledBack/);
    assert.equal(restarted.reads.length, reads);
  }
  assert.equal(r.roots.value, committed);
});

test("A live worker refuses lost, older and conflicting roots, and stale concurrent turns", async () => {
  const c = await custody(), r = reader(c, { owner: alice, petname: pin.petname });
  await r.lookup("@alice", await encryptBook(c, { book, edges: [] }));
  const first = r.roots.value;
  await r.lookup("@alice");
  const second = r.roots.value;
  assert.equal((await opened(c, second)).book_epoch, 2);
  const other = reader(c, { owner: alice, petname: pin.petname });
  await other.lookup("@alice", await encryptBook(c, { book, edges: [edge] }));
  await other.lookup("@alice");
  for (const stale of [first, undefined, other.roots.value]) {
    r.roots.value = stale;
    await assert.rejects(r.lookup("@alice"), /ContactsRolledBack/);
  }
  r.roots.value = second;
  const oldCommit = r.roots.commit;
  r.roots.commit = async function (...args) { this.value = other.roots.value; return oldCommit.apply(this, args); };
  await assert.rejects(r.lookup("@alice"), /commit/);
  assert.equal(r.roots.value, other.roots.value);
});

test("Address labels and a lookalike of a saved handle cannot populate the edge cache", async () => {
  const c = await custody(), sealed = await encryptBook(c, { book, edges: [] });
  for (const edge_label of [alice, "0x" + alice, base58(alice), "a1ice"]) {
    const r = reader(c, { edge_label });
    const hit = await r.lookup("@robert", sealed);
    assert.equal(hit.result.kind, "PhishingShadowRefusal");
    assert.deepEqual((await opened(c, r.roots.value)).saved.edges, []);
  }
  assert.equal((await reader(c).lookup("@a1ice", sealed)).result.kind, "PhishingShadowRefusal");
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
  await live.lookup("@robert", await encryptBook(c, { book, edges: [] }));
  assert.deepEqual((await opened(c, live.roots.value)).saved.edges, [edge]);
  assert.equal((await live.lookup("Friend")).result.of.via, "EdgeName");
  assert.equal((await reader(c, { edge_label: "rn0l1y" }).lookup("@robert", sealed)).result.kind, "PhishingShadowRefusal");
  await assert.rejects(live.worker.handle({ op: { kind: "save", label: "X", reviewed: { name: "robert", owner: alice, changes: "7" } },
    storage: empty }), /again/);
});

test("Preview never queries the owner for unknown slots or sends the rendezvous secret", async () => {
  const c = await custody(), r = reader(c);
  for (const text of ["github:alice", "secret:" + alice + "/guard"]) {
    const preview = await r.lookup(text, null);
    assert.ok(!JSON.stringify(preview).includes(alice));
    assert.equal("of" in preview.result, false);
  }
  assert.deepEqual([r.reads, r.walks], [[], []]);
});

test("Editing a scoped registration reads its entire path, including a final slot label", async () => {
  const c = await custody(), r = reader(c);
  const registered = bob + "/team/hq/agent";
  const { result } = await r.lookup({ registered });
  assert.equal(result.of.name, registered);
  assert.deepEqual(r.walks, [{ root: { owner: bob, path: "team/hq/agent" }, path: [], slot: "" }]);
  // The same spelling in a payment or search still goes through the mount.
  await r.lookup("@" + registered);
  assert.deepEqual(r.walks[1], { root: { owner: bob, path: "team" }, path: ["hq"], slot: "agent" });
  await assert.rejects(r.lookup({ registered: "alice/team" }), /owner path/);
  assert.equal(r.walks.length, 2);
  const sealed = await encryptBook(c, { book, edges: [] });
  const pinned = reader(c, {}, roots(), { ...pin, name: registered });
  assert.equal((await pinned.lookup({ registered }, sealed)).result.kind, "PhishingShadowRefusal");
});

test("A path is walked from its front, and a saved contact holds for the front and for the end", async () => {
  const c = await custody(), sealed = await encryptBook(c, { book, edges: [] });
  const r = reader(c);
  const { result } = await r.lookup("@robert/team/x/sol", null);
  assert.deepEqual([result.of.name, result.of.slot, result.of.saved], ["robert/team/x", "sol", false]);
  await r.lookup("@" + bob + "/desk/x", null);
  assert.deepEqual(r.walks, [{ root: { handle: "robert" }, path: ["team", "x"], slot: "sol" }, { root: { owner: bob, path: "desk" }, path: ["x"], slot: "" }]);
  // Alice is saved with her owner. Whoever has her handle now, or one like it, leads nowhere, whatever is at the end of the path.
  for (const text of ["@alice/team/x", "@a1ice/team"]) {
    assert.equal((await reader(c, { root: bob }).lookup(text, sealed)).result.kind, "PhishingShadowRefusal");
    assert.equal((await reader(c, { root: alice, owner: "cc".repeat(32) }).lookup(text, sealed)).result.kind, "Lookup");
  }
  // An answer that does not say who is at the front is none.
  assert.equal((await reader(c, { root: undefined }).lookup("@robert/team", sealed)).result.kind, "PhishingShadowRefusal");
  const gone = (await reader(c, { ended: { at: 1, why: "noMount" } }).lookup("@robert/team/x", null)).result;
  assert.deepEqual([gone.kind, gone.names, "of" in gone], ["Ended", ["robert", "team", "x"], false]);
});

test("Failed or superseded turns cannot export labels, replay a save or overwrite another tab", async () => {
  const c = await custody(), bad = async () => { throw new Error(pin.petname); };
  const safe = e => !e.message.includes(pin.petname);
  let first = true;
  const worker = new NamingBook({ open: async () => ({ pins: [] }), pins: async () => { if (!first) return bad(); first = false; return { book }; }, pin: async () => ({ pins: [pin] }) },
    async () => ({ name: "alice", owner: alice, changes: "1", warning: null, petname: null }), c, undefined, roots());
  const reviewed = (await worker.handle({ op: { kind: "lookup", text: "@alice" }, storage: empty })).result.of;
  const save = () => worker.handle({ op: { kind: "save", reviewed, label: pin.petname }, storage: empty });
  await assert.rejects(save(), safe);
  await assert.rejects(save(), /again/);
  const store = storage();
  await assert.rejects(storedTurn(store, "p/", () => true, async () => {
    store.setItem("p/naming.v2", "other");
    return { migrated: true };
  }), /changed/);
  assert.equal(store.getItem("p/naming.v2"), "other");
});

// A clean source tree can exercise the pure checks above. With the emitted module
// present, exercise real worker messages and Rust snapshot validation as well.
const wasm = new URL("../src/wasm/names.wasm", import.meta.url);
async function namingWorker(t, options) {
  const { build } = await import("esbuild");
  const { outputFiles } = await build({
    entryPoints: [new URL("../src/lib/naming_worker.ts", import.meta.url).pathname],
    bundle: true, write: false, format: "esm",
    plugins: [{ name: "worker-assets", setup(b) {
      b.onResolve({ filter: /\?(worker&)?url$/ }, args => ({ path: args.path, namespace: "asset" }));
      b.onLoad({ filter: /.*/, namespace: "asset" }, args => ({ contents: `export default ${JSON.stringify(args.path)}` }));
    } }],
  });
  const bootstrap = `
    import { parentPort } from "node:worker_threads";
    import { readFile } from "node:fs/promises";
    globalThis.self = globalThis;
    globalThis.indexedDB = (${memoryDatabase.toString()})(new Map());
    globalThis.fetch = async url => {
      if (!url.endsWith("/names.wasm?url")) throw new Error("Unexpected network request.");
      return new Response(await readFile(new URL(${JSON.stringify(wasm.href)})), { headers: { "Content-Type": "application/wasm" } });
    };
    parentPort.once("message", data => self.onmessage({ data }));
  `;
  const worker = new Worker(new URL("data:text/javascript;base64," + Buffer.from(bootstrap + outputFiles[0].text).toString("base64")));
  const { port1, port2 } = new MessageChannel();
  t.after(() => { port1.close(); return worker.terminate(); });
  worker.postMessage({ ...options, port: port2 }, [port2]);
  return port1;
}

if (existsSync(wasm)) test("The naming worker migrates and removes a real names.wasm pin over a private port", { timeout: 30_000 }, async t => {
  const key = await custody();
  const port1 = await namingWorker(t, { network: { sequencer: "https://example.invalid" }, custody: key });
  let id = 0;
  async function call(op, storage) {
    port1.postMessage({ id: ++id, method: "directory", args: [{ op, storage }] });
    const [frame] = await once(port1, "message");
    assert.equal(frame.reply, id);
    assert.ok(!JSON.stringify(frame).includes(pin.petname));
    assert.equal(frame.error, undefined);
    return frame.value;
  }
  // One DRGPNB01 record, layout defined in oblivious-naming/src/persistence.rs.
  const data = Buffer.concat([Buffer.from("DRGPNB01"), Buffer.from([1, 0, 0, 0, 5, 0, 5, 0]),
    Buffer.from(alice, "hex"), Buffer.alloc(50, 7), Buffer.alloc(16), Buffer.from("Mollyalice")]);
  const previous = JSON.stringify(await sealText(key.key, "people", JSON.stringify({
    digest: createHash("sha256").update(data).digest("hex"), snapshot: data.toString("hex")
  })));
  const { migrated, result } = await call({ kind: "contacts" }, { ...empty, previous });
  assert.deepEqual(result.contacts, [{ name: "alice", owner: alice }]);
  assert.equal(migrated, true);
  assert.deepEqual((await call({ kind: "contacts" }, empty)).result.contacts, result.contacts);
  await call({ kind: "remove", owner: alice }, empty);
  assert.deepEqual((await call({ kind: "contacts" }, { ...empty, previous })).result.contacts, []);
});

if (existsSync(wasm)) test("A transferred registration job comes back as the owner's signed record, and is wiped", { timeout: 90_000 }, async t => {
  const { ml_kem1024 } = await import("@noble/post-quantum/ml-kem.js");
  const { publicKey } = ml_kem1024.keygen(new Uint8Array(64).fill(6));
  const port = await namingWorker(t, { stopped: "names-test" });
  // DRGNJOB1 in oblivious-naming/src/job.rs. All keys here are disposable test inputs.
  const meta = Buffer.from(JSON.stringify({ slot: "3", expiry: "500", mode: "scoped_public" })), length = Buffer.alloc(4);
  length.writeUInt32LE(meta.length);
  const job = new Uint8Array(Buffer.concat([Buffer.from("DRGNV2J1"), length, meta, Buffer.from("DRGNJOB1"), Buffer.alloc(32, 1), Buffer.alloc(32, 2),
    Buffer.alloc(32, 3), Buffer.alloc(40), Buffer.alloc(32, 4), Buffer.alloc(32, 5), Buffer.alloc(16),
    publicKey, Buffer.from("alice")]));
  port.postMessage({ id: 1, method: "prove", args: [job] }, [job.buffer]);
  assert.equal(job.byteLength, 0);
  const [frame] = await once(port, "message");
  assert.equal(frame.error, undefined);
  const made = JSON.parse(new TextDecoder().decode(frame.value.made)), record = Buffer.from(made.record, "hex");
  // The header of the record: a public path of this owner, at the slot and until the expiry that were asked for, under the key that the answer names.
  assert.deepEqual([record[1], record.readBigUInt64LE(4), record.subarray(12, 62).toString("hex"), record.readBigUInt64LE(62), record.readBigUInt64LE(70), record.subarray(78, 110).toString("hex")],
    [1, 3n, made.nameKey, 1n, 500n, made.principalPin]);
  assert.ok(!JSON.stringify(made).includes("01".repeat(32)), "the owner's secret is not in it");
  assert.equal(frame.value.ran.threads, 1);
});

test("The v2 worker keeps its blind state, uses exact voucher selectors and rejects stale replies", async () => {
  const { LivingReader } = await import("../src/lib/naming_v2.ts");
  const calls = [];
  const reader = new LivingReader(async () => ({ call({ v2 }, blob) {
    calls.push(v2);
    const step = v2 === "cancel" ? "closed" : v2.begin ? "blind" : v2 === "unblind" ? "ready" : "opened";
    if (v2 === "unblind" || v2 === "open") assert.deepEqual([...blob], [4]);
    return { ok: { step, principal: alice }, blob: Uint8Array.of(5) };
  } }), alice);
  const open = await reader.exchange({ action: "begin", text: "@alice/sol", chain: "501", scheme: "2",
    pin: "cc".repeat(50), token: "00", goal: "open", descriptor: Uint8Array.of(1) }, []);
  assert.equal(open.data.step, "blind");
  assert.equal(calls[1].begin.route, "chain:501:2");
  assert.deepEqual(calls[1].begin.locator, { kind: "GlobalHandle", handle: "alice" });
  assert.equal(calls[1].begin.random.length, 64);
  // A record is opened under a committee, and never in a directory that the ledger did not show.
  assert.deepEqual([calls[1].begin.committee, "pin" in calls[1].begin], ["cc".repeat(50), false]);
  const reply = { action: "reply", id: open.id, bytes: Uint8Array.of(4) };
  await assert.rejects(reader.exchange({ ...reply, id: "other" }, []));
  assert.equal((await reader.exchange(reply, [])).data.step, "ready");
  assert.equal((await reader.exchange({ ...reply, action: "open" }, [])).data.step, "opened");
  await assert.rejects(reader.exchange(reply, []));
});

test("A v2 slot cannot expose the endpoint of a lookalike saved handle with a different owner", async () => {
  const { LivingReader } = await import("../src/lib/naming_v2.ts");
  const reader = new LivingReader(async () => ({ call({ v2 }) {
    const step = v2 === "cancel" ? "closed" : v2.begin ? "blind" : v2 === "unblind" ? "ready" : "opened";
    return { ok: { step, principal: bob }, blob: new Uint8Array() };
  } }), alice);
  for (const owner of [alice, bob]) {
    const pins = [{ ...pin, owner }];
    const { id } = await reader.exchange({ action: "begin", goal: "open", text: "@a1ice/guard",
      pin: "cc".repeat(50), token: "00", descriptor: new Uint8Array() }, pins);
    await reader.exchange({ action: "reply", id, bytes: Uint8Array.of(1) }, pins);
    const result = reader.exchange({ action: "open", id, bytes: Uint8Array.of(2) }, pins);
    if (owner === bob) assert.equal((await result).data.principal, bob);
    else await assert.rejects(result, /Cannot verify/);
  }
});

if (existsSync(wasm)) test("A secret record seals and opens in names.wasm without returning its salt, keys or labels", async t => {
  const port = await namingWorker(t, { network: { instance: bob, sequencer: "https://example.invalid" } });
  let id = 0;
  const send = async input => {
    port.postMessage({ id: ++id, method: "directory", args: [{ op: { kind: "v2", input } }] });
    const [frame] = await once(port, "message");
    assert.equal(frame.reply, id);
    assert.equal(frame.error, undefined);
    assert.ok(!JSON.stringify(frame).includes(alice));
    return frame.value.result;
  };
  const begin = { action: "begin", text: "secret:" + alice + "/private", pin: "", token: "", descriptor: new Uint8Array() };
  const start = await send({ ...begin, goal: "seal" });
  assert.equal(start.data.step, "ready");
  const record = Buffer.concat([Buffer.from("DRGLPR04"), Buffer.from([1,0,0,0,0,0,0,0]), Buffer.alloc(32, 9),
    Buffer.from([5]), Buffer.from("Molly"), Buffer.from([0,0])]);
  const sealed = await send({ action: "seal", id: start.id, slot: "0", expiry: "99", bytes: new Uint8Array(record) });
  assert.equal(sealed.bytes.length, 340);
  const next = await send({ ...begin, goal: "open" });
  const opened = await send({ action: "open", id: next.id, bytes: sealed.bytes });
  assert.equal(opened.data.principal, "09".repeat(32));
  assert.equal(opened.data.pinned, false);
  assert.ok(!JSON.stringify(opened).includes("Molly"));
  assert.equal(opened.bytes.length, 0);
});
