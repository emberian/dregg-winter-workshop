// SPDX-License-Identifier: AGPL-3.0-or-later
// Numbers, addresses and pins as the wallet hands them to a node. `node --test wallet-ext/tests/`
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { test } from "node:test";
import { Node, NotTaken, RetryTicket, U64, Unconfirmed, actionJson, baseUrl, unconfirmed, words } from "../src/node.ts";
import { backupOf } from "../src/vault.ts";
import { partsOf } from "../src/parts.ts";
import { Wallet, networkOf, readNetwork } from "../src/wallet.ts";
import { address32, base58, eitherWay, units } from "../src/wire.ts";

test("an action keeps every digit of its numbers", () => {
  const key = "ffffffffffffffff" + "0100000000000000" + "00".repeat(15) + "80";
  assert.equal(actionJson({ kind: "x", key: words(key), to: null, sell: false, amount: new U64((1n << 64n) - 1n) }),
    '{"kind":"x","key":[18446744073709551615,1,0,9223372036854775808],"to":null,"sell":false,"amount":18446744073709551615}');
});

test("an amount has a point or a comma, and is refused where the two readings differ", () => {
  for (const [text, n] of [["0.5", 500n], ["0,5", 500n], [" 12,25 ", 12250n], ["0,125", 125n], ["1.500", 1500n], ["7", 7000n]]) assert.equal(units(text, 3), n, text);
  for (const bad of ["1,500", "1,500.5", "1.2,3", ",5", "5,", "-1", "0.0005", ""]) assert.equal(units(bad, 3), undefined, bad);
  // Whoever typed it is told why, and nobody else.
  assert.match(eitherWay("1,500"), /1500 or 1\.5:/);
  for (const plain of ["1.500", "0,125", "1,50", "1500", ""]) assert.equal(eitherWay(plain), undefined, plain);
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
  assert.deepEqual(readNetwork({ ...old, solana: h(50), programs: [h(32)], more: 1 }), { ...old, solana: h(50), programs: [h(32)], oneTime: false, notes: true, sealers: null, tickets: null });
  assert.deepEqual(["sealers", "tickets"].map(k => readNetwork({ ...old, [k]: h(32) })[k]), [h(32), h(32)]);
  // A network of one-time keys has private notes only where its pin says so.
  assert.deepEqual([{}, { notes: true }].map(x => readNetwork({ ...old, oneTime: true, ...x })).map(n => [n.oneTime, n.notes]), [[true, false], [true, true]]);
  for (const bad of [{ programs: [h(32)] }, { solana: h(50), programs: [h(31)] }, { solana: h(32) }, { solana: h(50), programs: {} }, { oneTime: "yes" }, { sealers: h(50) }, { sealers: true }, { tickets: h(50) }]) assert.throws(() => readNetwork({ ...old, ...bad }));
});

test("the toolbar's page shows private notes on a network that has them", () => {
  const has = n => [...partsOf(n)].sort().join(" ");
  assert.equal(has({ notes: true }), "claims exit faucet give grab links notes swap");
  assert.equal(has({ notes: false }), "faucet give grab links");
});

test("a node may say more of its network than the wallet knows, and may not leave out what the wallet would guess", () => {
  const h = n => "11".repeat(n), said = { name: "n", rpc: "https://rpc.example", sequencer: "https://node.example", bridge: h(32), vault: h(32), chain: h(50), instance: h(32), anchor: h(156), solana: null, programs: [], sealers: null, tickets: null,
    oneTime: true, notes: false };
  assert.deepEqual(networkOf({ ...said, aWordOfTomorrow: { rate: -0.25 } }), networkOf(said));
  for (const k of ["oneTime", "notes"]) { const { [k]: _, ...rest } = said; assert.throws(() => networkOf(rest), new RegExp(`does not say ${k}`)); }
});

test("readNetwork and Wallet.connect preserve L1 proof settlement status and reject contradictions", async t => {
  const h = n => "11".repeat(n), base = { name: "n", rpc: "https://rpc.example", sequencer: "https://node.example", bridge: h(32), vault: h(32), chain: h(50), instance: h(32), anchor: h(156), solana: null, programs: [], sealers: null, tickets: null, oneTime: true, notes: true };
  const provedNet = networkOf({ ...base, settledBy: "proof", l1Proved: true, l1_proofs: { room: "venues", target: "Standard128", log_inv_rate: 2, venues: [{ venue: "DarkLadder", vk: h(32) }] } });
  assert.equal(provedNet.proved, true);
  assert.deepEqual(provedNet.l1Proofs, { room: "venues", target: "Standard128", log_inv_rate: 2, venues: [{ venue: "DarkLadder", vk: h(32) }] });
  for (const bad of [
    { proved: "yes" },
    { l1Proved: 1 },
    { settledBy: "magic" },
    { settledBy: "committee" },
    { l1Proved: false },
    { l1Proved: false, settledBy: "proof" },
    { settled_by: "proof", settledBy: "committee" },
    { proved: false, l1_proofs: { room: "venues" } },
    { l1Proofs: { room: "" } },
    { l1Proofs: { room: "venues", venues: [{ venue: "DarkLadder", vk: "deadbeef" }] } },
  ]) {
    assert.throws(() => readNetwork({ ...base, ...bad }), JSON.stringify(bad));
  }

  // Wallet.connect merges /status l1_proofs and l1Proved when /network omits l1Proofs.
  const kept = new Map();
  const core = { open() {}, takeJob: () => undefined, call: r => r.anchor ? { instance: base.vault } : { address: "me" } };
  const wallet = new Wallet(core, { get: async k => structuredClone(kept.get(k)), set: async (k, v) => { kept.set(k, structuredClone(v)); } }, async () => true, async () => new Uint8Array());
  t.mock.method(globalThis, "fetch", async url => {
    if (String(url).endsWith("/network")) return Response.json({ ok: { ...base, settledBy: "proof" } });
    if (String(url).endsWith("/status")) return Response.json({ ok: { settled_by: "proof", l1Proved: true, l1_proofs: { room: "venues", venues: [{ venue: "ScoringDealer", vk: h(32) }] } } });
    return new Response("not found", { status: 404 });
  });
  assert.equal(await wallet.connect("https://node.example"), true);
  const pinned = await wallet.network();
  assert.equal(pinned.proved, true);
  assert.deepEqual(pinned.l1Proofs, { room: "venues", venues: [{ venue: "ScoringDealer", vk: h(32) }] });
});

test("the wallet keeps which one-time keys signed, in each vault, before it gives a signature", async () => {
  const h = (x, n) => x.repeat(n), net = vault => ({ name: "n", rpc: "https://rpc.example", sequencer: "https://node.example", bridge: h("11", 32), vault, chain: h("11", 50), instance: h("11", 32), anchor: h("11", 156), oneTime: true });
  const kept = new Map([["network", net(h("aa", 32))]]), told = [], signed = [];
  let slot = "7", fails = false;
  // A module that takes the first nonce from the account's on that it is not told of, as `plan` does.
  const next = (now, l = []) => l.reduce((n, x) => BigInt(x) >= n ? BigInt(x) + 1n : n, BigInt(now)).toString();
  const core = { open() {}, takeJob: () => undefined, call(r) {
    if (r === "account") return { address: "me" };
    if (r.oneTimeKeyIn) return "key of " + r.oneTimeKeyIn.vault;
    if (r.accountAt) return "at " + r.accountAt.key;
    if (r.link) return { address: "link " + r.link.seed + r.link.vault };
    if (r.review) return { title: "", effects: [], shown: "s", refused: null };
    if (r.authorize) {
      const u = r.authorize.request.update, link = u.what.give?.link, vault = r.authorize.pins.vault;
      told.push([u.until, u.signed && [...u.signed], link && [...link.signed ?? []]]);
      const uses = [{ account: "at key of " + vault, nonce: next(u.nonce, u.signed), digest: "d" + u.until + u.salt }];
      if (link) uses.push({ account: "link " + link.seed + vault, nonce: next(link.nonce, link.signed), digest: "l" + u.until });
      signed.push(...uses);
      return { auth: ["00"], uses };
    }
  } };
  const wallet = new Wallet(core, { get: async k => structuredClone(kept.get(k)), set: async (k, v) => { if (fails && k === "signed") throw new Error("The disk is full."); kept.set(k, structuredClone(v)); } }, async kind => kind === "intent" ? "s" : true, async () => new Uint8Array());
  await wallet.create(await backupOf(new Uint8Array(32).fill(1)), "correct horse battery");
  const fetched = globalThis.fetch;
  globalThis.fetch = async () => new Response(JSON.stringify({ ok: { seq: "1", slot } }));
  try {
    const sign = (nonce, salt, what = { leave: { to: "x" } }) => wallet.approve({ update: { nonce, salt, what, until: "0" } }), give = { give: { link: { seed: "5e", nonce: "0" } } };
    await wallet.madeOneTime();
    await sign("3", "x"); slot = "8"; await sign("3", "x"); slot = "9"; await sign("3", "x", give); slot = "10"; await sign("3", "x", give);
    assert.deepEqual(told, [["71", [], undefined], ["72", ["3"], undefined], ["73", ["3", "4"], []], ["74", ["3", "4", "5"], ["0"]]], "the last slot is counted from the node's when the user has said yes");
    // Two at once, and another network at the same nonce.
    await Promise.all([sign("3", "y"), sign("3", "z")]);
    kept.set("network", net(h("bb", 32))); await sign("3", "x");
    assert.deepEqual(told.at(-1), ["74", undefined, undefined], "of an account in another vault, which it did not make, the wallet does not say that nothing was signed");
    const keys = signed.map(u => u.account + "/" + u.nonce);
    assert.equal(new Set(keys).size, keys.length, "no one-time key has signed twice");
    // What cannot be kept is not given.
    fails = true; await assert.rejects(sign("3", "w"), /disk is full/);
  } finally { globalThis.fetch = fetched; }
});

test("a transaction is signed for the pinned network's own Solana, and never for mainnet", async () => {
  const h = n => "11".repeat(n), DEVNET = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG", MAINNET = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d";
  const network = rpc => ({ name: "n", rpc, sequencer: "https://node.example", bridge: h(32), vault: h(32), chain: h(50), instance: h(32), anchor: h(156) }), kept = new Map();
  let blockhash = h(32);
  const core = { open() {}, takeJob: () => undefined, call: r => r === "account" ? { address: "me" } : r.review ? { title: "", effects: [], shown: "s", refused: null, blockhash } : { signedTransaction: "00" } };
  const wallet = new Wallet(core, { get: async k => structuredClone(kept.get(k)), set: async (k, v) => { kept.set(k, structuredClone(v)); } }, async kind => kind === "intent" ? "s" : true, async () => new Uint8Array());
  const fetched = globalThis.fetch, genesis = { "devnet.example": MAINNET, "rpc.example": DEVNET };
  globalThis.fetch = async (url, init) => {
    const { method, params } = JSON.parse(init.body), { hostname, pathname } = new URL(url), say = v => new Response(JSON.stringify(v));
    // A runtime beside a node has no first block that anybody knows.
    if (pathname === "/solana" && method === "getGenesisHash") return say({ error: "not a call that this network makes for wallets" });
    return say({ jsonrpc: "2.0", id: 1, result: method === "getGenesisHash" ? genesis[hostname] : { context: {}, value: params[0] === base58(h(32)) } });
  };
  try {
    await wallet.create(await backupOf(new Uint8Array(32).fill(1)), "correct horse battery");
    const sign = async (rpc, chain) => { kept.set("network", network(rpc)); await wallet.serve("https://site.example", { method: "connect" }); return wallet.serve("https://site.example", { method: "sign", account: "me", request: { transaction: { transaction: "00" } }, ...(chain ? { chain } : {}) }); };
    await assert.rejects(sign("https://rpc.example"), /does not say which network/);
    await assert.rejects(sign("https://rpc.example", "solana:mainnet"), /test networks only/);
    assert.deepEqual(await sign("https://rpc.example", "solana:devnet"), { signedTransaction: "00" });
    await assert.rejects(sign("https://rpc.example", "solana:localnet"), /is on solana:devnet/);
    // Whatever its address is called, and whatever the site says of it.
    for (const chain of ["solana:devnet", "solana:localnet"]) await assert.rejects(sign("https://devnet.example", chain), /on Solana's mainnet/);
    assert.deepEqual(await sign("https://node.example/solana", "solana:localnet"), { signedTransaction: "00" });
    // One that another cluster would take, named as the pinned one.
    blockhash = h(31) + "12";
    await assert.rejects(sign("https://rpc.example", "solana:devnet"), /not for the Solana of the pinned network/);
  } finally { globalThis.fetch = fetched; }
});

test("an action that may have run is not one that was refused", async () => {
  const { Node, Unanswered } = await import("../src/node.ts"), real = globalThis.fetch;
  const says = async error => {
    globalThis.fetch = async () => new Response(JSON.stringify({ error }), { status: 400, headers: { "content-type": "application/json" } });
    return new Node("https://node.example").submit({ kind: "x" }).then(() => undefined, e => e);
  };
  try {
    // Whoever takes this for a refusal signs another, and pays twice.
    const open = await says("it may have run: the other producers have it as well. Look at the account before it is signed again. Here it is refused: signature");
    assert.ok(open instanceof Unanswered); assert.match(open.message, /it may have run/);
    const no = await says("the signature is of another slot"); assert.ok(no instanceof Error && !(no instanceof Unanswered));
  } finally { globalThis.fetch = real; }
});

test("swap arrival is unconfirmed even when its envelope also looks final", async t => {
  const node = new Node("https://node.example/node");
  const vault = "ab".repeat(32);
  const order = { until: 7n, memo: "snow 雪" };
  const text = '{"until":"7","memo":"snow 雪"}';
  const id = (path, body) => createHash("sha256").update("SSQSWAP1").update(vault, "hex")
    .update(path).update(Buffer.from([0])).update(body).digest("hex");
  let response;
  const calls = [];
  t.mock.method(globalThis, "fetch", async (url, init) => {
    calls.push([new URL(url).pathname, init.method, init.body]);
    return response;
  });
  for (const path of ["/swap", "/swap/keeper"]) {
    const receipt = id(path, text);
    const pending = { receipt, state: "received" };
    const included = { receipt, state: "included", seq: "11", ok: { waits: true } };
    for (const [status, value] of [
      [202, { pending }], [202, { pending: { receipt, state: "unknown" } }],
      [202, { ok: { waits: true } }], [202, { error: "refused" }],
      [202, { pending, ok: { money: "01", goods: "02" } }],
      [200, { pending, ok: { waits: false } }], [502, { error: "it may have run" }],
      ...[null, {}, [], { goods: "ac".repeat(32) }, { waits: false }, { waits: true, pendingSelfSettle: true },
        { money: vault, goods: vault }, { waits: true, pending: {} }, { pendingSelfSettle: true, taken: true }]
        .flatMap(ok => [[200, { ok }], [200, { ...included, ok }]]),
      [200, { ...included, receipt: id(path, text + " ") }],
      [200, { ...included, receipt: id(path === "/swap" ? "/swap/keeper" : "/swap", text) }],
      [200, { ...included, seq: "18446744073709551616" }],
      [200, { ...included, state: "received" }], [200, { ok: {}, state: "included" }],
      [400, { error: "declined", state: "rejected", receipt: "00".repeat(32) }],
    ]) {
      response = Response.json(value, { status });
      await assert.rejects(node.desk(path, order, vault), Unconfirmed);
      assert.deepEqual(calls.splice(0), [["/node" + path, "POST", text]]);
    }
    for (const flag of ["rolledBack", "withdrawn"]) {
      const ok = { waits: false, met: false, [flag]: true };
      for (const bad of [
        { ok }, { ...included, ok, receipt: id(path, text + " ") },
        ...[{ ...ok, waits: true }, { ...ok, met: true }, { ...ok, [flag]: "true" },
          { ...ok, rolledBack: true, withdrawn: true }, { ...ok, pendingSelfSettle: true },
          { ...ok, money: vault, goods: "bc".repeat(32) }].map(ok => ({ ...included, ok })),
      ]) {
        response = Response.json(bad);
        await assert.rejects(node.desk(path, order, vault), Unconfirmed);
        assert.deepEqual(calls.splice(0), [["/node" + path, "POST", text]]);
      }
      response = Response.json({ ...included, ok });
      assert.deepEqual(await node.desk(path, order, vault), ok);
      assert.deepEqual(calls.splice(0), [["/node" + path, "POST", text]]);
    }
    response = Response.json(included);
    await assert.rejects(node.desk(path, order, "ac".repeat(32)), Unconfirmed);
    assert.deepEqual(calls.splice(0), [["/node" + path, "POST", text]]);
    response = Response.json({ error: "declined", state: "rejected", receipt }, { status: 400 });
    await assert.rejects(node.desk(path, order, vault), /^Error: The node: declined$/);
    assert.deepEqual(calls.splice(0), [["/node" + path, "POST", text]]);
    for (const ok of [
      { waits: true, until: "99", met: false }, { waits: false, met: false, again: "already opened" },
      { pendingSelfSettle: true, escrowCm: "aa".repeat(32) },
      { money: "ab".repeat(32), goods: "bc".repeat(32) },
    ]) for (const body of [{ ok }, { ok, state: "included", seq: "11", receipt }]) {
      response = Response.json(body);
      assert.deepEqual(await node.desk(path, order, vault), ok);
      assert.deepEqual(calls.splice(0), [["/node" + path, "POST", text]]);
    }
  }
});

test("an ambiguous submission never becomes a refusal or an automatic retry", async t => {
  let calls = 0, reply;
  t.mock.method(globalThis, "fetch", async () => { calls++; return Response.json(reply); });
  const node = new Node("https://node.example");
  reply = { error: "it may have run: here it is refused" };
  await assert.rejects(node.reviewed("/submit", "{}"), Unconfirmed);
  assert.equal(calls, 1);
  reply = { ok: { seq: -1, promised: false } };
  await assert.rejects(node.reviewed("/improve", "{}"), Unconfirmed);
  for (const error of ["Nothing in it ran: seal it to another ticket", "It is in no batch: send it again"]) {
    reply = { error };
    await assert.rejects(node.submit({}), RetryTicket);
  }
  reply = { error: "If none did before, seal it to another ticket" };
  await assert.rejects(node.submit({}), Unconfirmed);
  reply = { error: "refused" };
  await assert.rejects(node.submit({}), /^Error: The node: refused$/);
  reply = { ok: { seq: 0, promised: false } };
  assert.deepEqual(await node.reviewed("/improve", "{}"), reply.ok);
  assert.equal(calls, 7);
});

test("the unlocked wallet leases each ticket to its own fresh key before review", async t => {
  const h = n => "11".repeat(n), network = { name: "n", rpc: "https://rpc.example", sequencer: "https://node.example",
    bridge: h(32), vault: h(32), chain: h(50), instance: h(32), anchor: h(156), tickets: h(32) };
  const kept = new Map([["network", network]]), nonces = [], holds = { name: { transaction: "01" } };
  let leased = true, approved = 0;
  const core = { open() {}, takeJob: () => undefined, call(r) {
    if (r === "account") return { address: "me" };
    if (r.ticketOwner) { nonces.push(r.ticketOwner.nonce); return "ab".repeat(32); }
    const envelope = (r.review ?? r.authorize).request.submitSealedEnvelope;
    assert.equal(envelope.nonce, nonces.at(-1));
    assert.deepEqual(envelope.holds, holds);
    assert.equal(envelope.ticket, 7);
    assert.equal(envelope.lease.owner, "ab".repeat(32));
    if (r.review) return { title: "", effects: [], shown: "s", refused: null };
    approved++;
    return { envelope: "abcd" };
  } };
  const wallet = new Wallet(core, { get: async k => kept.get(k), set: async (k, v) => { kept.set(k, v); } },
    async kind => kind === "intent" ? "s" : true, async () => new Uint8Array());
  await wallet.create(await backupOf(new Uint8Array(32).fill(1)), "correct horse battery");
  t.mock.method(globalThis, "fetch", async url => {
    assert.equal(url, network.sequencer + "/ggm/ticket?owner=" + "ab".repeat(32));
    return Response.json({ ok: { ticket: 7, lease: { owner: leased ? "ab".repeat(32) : h(32) }, columns: [], slab: {} } });
  });
  const ask = () => wallet.approve({ submitSealedEnvelope: { holds } });
  assert.equal((await ask()).envelope, "abcd");
  leased = false;
  await assert.rejects(ask(), /did not lease/);
  // Replaying an already-used ticket from the node or passing caller-supplied lease/nonce is refused.
  leased = true;
  await assert.rejects(ask(), /already used/);
  await assert.rejects(wallet.approve({ submitSealedEnvelope: { holds, ticket: 8, nonce: "00".repeat(32), lease: { owner: "ab".repeat(32) } } }), /must not supply a ticket lease or nonce/);
  assert.equal(approved, 1);
  assert.equal(new Set(nonces).size, 3);
});

test("what the front turns away for now has not run, and what the node may have run is unconfirmed", async t => {
  const real = globalThis.fetch;
  t.after(() => { globalThis.fetch = real; });
  const said = async (status, error) => {
    globalThis.fetch = async () => Response.json({ error }, { status });
    return new Node("https://a.example").submit({ kind: "name" }).then(() => undefined, e => e);
  };
  const away = await said(429, "this address is sending too much at once");
  assert.ok(away instanceof NotTaken && !unconfirmed(away));
  for (const [status, error] of [[429, "it may have run: ask again"], [502, "the node does not answer"], [400, "it may have run: look at your account"]])
    assert.ok(unconfirmed(await said(status, error)), status + " " + error);
});

test("the wallet waits for a sequencer that does not say yet which batch is next, and for no other silence", async t => {
  const real = globalThis.fetch;
  t.after(() => { globalThis.fetch = real; });
  let asks = 0;
  globalThis.fetch = async () => ++asks <= 5 ? Response.json({ error: "the sequencer does not say which batch is next" }, { status: 503 }) : Response.json({ ok: { seq: "7", slot: "9" } });
  assert.deepEqual(await new Node("https://a.example").next(), { seq: "7", slot: "9" });
  assert.equal(asks, 6);
  asks = 0;
  globalThis.fetch = async () => { asks++; return Response.json({ error: "the node is stopping" }, { status: 503 }); };
  await assert.rejects(new Node("https://a.example").next(), /is stopping/);
  assert.equal(asks, 4);
});

test("readNetwork validates advertised relays and loopback onionGateway strictly", () => {
  const h = n => "11".repeat(n), base = {
    name: "n", rpc: "https://rpc.example", sequencer: "https://node.example",
    bridge: h(32), vault: h(32), chain: h(50), instance: h(32), anchor: h(156),
    solana: null, programs: [], sealers: null, tickets: null, oneTime: true, notes: true,
  };
  const relays = {
    hops: 2,
    first: { seat: 1, addr: "r1.example:7001", key: h(64) },
    second: { seat: 2, addr: "r2.example:7002", key: h(64) },
    door: { addr: "door.example:7003", key: h(64) },
  };
  const ok = readNetwork({ ...base, relays, onionGateway: "http://127.0.0.1:18990" });
  assert.deepEqual(ok.relays, relays);
  assert.equal(ok.onionGateway, "http://127.0.0.1:18990");
  assert.equal(readNetwork({ ...base, relays: null }).relays, null);
  for (const bad of [
    { onionGateway: "https://remote.example" },
    { relays: { ...relays, hops: 1 } },
    { relays: { ...relays, gateway: "https://remote.example" } },
    { relays: { ...relays, first: { seat: -1, addr: "a:1", key: h(64) } } },
  ]) {
    assert.throws(() => readNetwork({ ...base, ...bad }), JSON.stringify(bad));
  }
});

test("directory jobs use the same reader after a blind exchange and tolerate a transferred prover job", async () => {
  const committee = "55".repeat(50), keys = new Map();
  const storage = { get: async k => keys.get(k), set: async (k, v) => { keys.set(k, v); } };
  const seen = [], reviewed = [];
  let consumed, expectedHandle = "alice";
  const core = { open() {}, call(r) {
    if (r === "account") return { address: "me" };
    if (r.review) {
      assert.equal(r.review.request.name.v2, undefined);
      reviewed.push(r.review.request.name);
      return { shown: "approved", refused: null };
    }
    if (r.authorize) return { name: r.authorize.request.name.name };
    throw new Error("Unexpected wallet request");
  }, takeJob: () => Uint8Array.of(42) };
  const encode = value => new TextEncoder().encode(JSON.stringify(value));
  const reader = { call({ v2 }, bytes) {
    seen.push(v2.begin ? "begin" : v2);
    if (v2.begin) {
      assert.equal(v2.begin.locator.handle, expectedHandle);
      assert.equal(v2.begin.committee, committee);
      assert.deepEqual(bytes, Uint8Array.of(1));
      return { ok: { step: "blind" }, blob: Uint8Array.of(2) };
    }
    if (v2 === "unblind") { assert.deepEqual(bytes, Uint8Array.of(3)); return { ok: { step: "ready" } }; }
    if (v2 === "register") {
      assert.equal(new TextDecoder().decode(bytes.slice(0, 8)), "DRGNV2J1");
      assert.equal(bytes.at(-1), 42);
      consumed = bytes;
      return { blob: encode({ record: "global" }) };
    }
    assert.equal(v2, "cancel");
  }, close() { seen.push("closed"); } };
  const prove = async job => {
    const copy = structuredClone(job, { transfer: [job.buffer] });
    assert.equal(copy.at(-1), 42);
    copy.fill(0);
    return encode({ record: "scoped" });
  };
  const wallet = new Wallet(core, storage, async () => "approved", prove, () => {}, true, undefined, async () => reader);
  wallet.network = async () => ({ name: "test", vault: "22".repeat(32), instance: "11".repeat(32) });
  await wallet.create(await backupOf(new Uint8Array(32).fill(1)), "correct horse battery");
  const request = { name: { name: "alice", v2: { mode: "global_handle", toprfKeyCommit: committee } } };
  const exchange = { committee, params: Uint8Array.of(1), ticket: "ff", evaluate: async b => {
    assert.deepEqual(b, Uint8Array.of(2)); return Uint8Array.of(3);
  } };
  await assert.rejects(wallet.approveEvaluatedName(request, { ...exchange, committee: "00".repeat(50) }), /Wrong committee/);
  const signed = await wallet.approveEvaluatedName(request, { ...exchange, async evaluate(b) {
    await assert.rejects(wallet.approveEvaluatedName(request, exchange), /already evaluating/);
    return exchange.evaluate(b);
  } });
  assert.deepEqual(seen, ["begin", "unblind", "register", "cancel", "closed"]);
  assert.equal(signed.v2.record, "global");
  assert.ok(consumed.every(x => !x));
  const scoped = await wallet.approve({ name: { name: "org/pay", v2: { mode: "scoped_public" } } });
  assert.equal(scoped.v2.record, "scoped");
  expectedHandle = "alice.bsky.social";
  const webSigned = await wallet.approveEvaluatedName(
    { name: { name: "alice.bsky.social", v2: { mode: "web_attested", toprfKeyCommit: committee } } },
    { ...exchange, origin: "bsky.network" },
  );
  assert.equal(webSigned.v2.record, "global");
  assert.equal(reviewed[0].mode, "global_handle");
  assert.equal(reviewed[1].name, "org/pay");
  assert.equal(reviewed[1].mode, "scoped_public");
  assert.equal(reviewed[2].name, "alice.bsky.social");
  assert.equal(reviewed[2].mode, "web_attested");
  assert.equal(reviewed[2].origin, "bsky.network");
});

// A seat's answer to a request as it is framed: 2,094 bytes of tag, seat, share, commitment and the proof's length, then the proof.
const share = (id, proof) => {
  const r = new Uint8Array(2094 + proof);
  r[8] = id;
  new DataView(r.buffer).setUint32(2090, proof, true);
  return r;
};

test("a seat's answer is a share by its own length, and one of the width before is not", async () => {
  const { framedShare } = await import("../src/name-registration.ts");
  assert.equal(framedShare(share(2, 301_792), 2), true);
  assert.equal(framedShare(share(2, 0), 2), true);
  assert.equal(framedShare(share(2, 301_792), 1), false, "another seat's");
  assert.equal(framedShare(share(2, 301_792).subarray(0, 300_000), 2), false, "cut short");
  assert.equal(framedShare(new Uint8Array([...share(2, 301_792), 0]), 2), false, "a byte after it");
  assert.equal(framedShare(share(2, 400_001), 2), false, "a proof longer than a reader takes");
  const before = new Uint8Array(53514);
  before[8] = 2;
  assert.equal(framedShare(before, 2), false, "the width of a share with the proof before");
});

test("a failed seat requires a fresh owner, grant, blind and quorum on the same gateway", async () => {
  const { evaluateName } = await import("../src/name-registration.ts");
  const committee = "55".repeat(50), name = "alice";
  const masks = [], owners = [], rounds = [];
  let inFlight = 0, parallel = 0, ready = false;
  const node = { async octets(path,body) {
    assert.equal(Buffer.from(body).includes(name),false);
    assert.equal(Buffer.from(body.slice(0,50)).toString("hex"),committee);
    if (path === "/names/v2/ticket") {
      masks.push(body[50]);
      return Uint8Array.of(body[50]);
    }
    assert.equal(path,"/names/v2/blind-eval");
    assert.equal(body[51],0);
    const id = body[50];
    ++inFlight; parallel = Math.max(parallel,inFlight);
    await new Promise(resolve => setTimeout(resolve,1));
    --inFlight;
    rounds.push([id,body[52]]);
    if (id === 0) throw new Error("offline");
    if (body[52] !== 9) return share(id, 300_000 + id);
    const r = new Uint8Array(2420);
    r[8] = id;
    return r;
  } };
  const desk = { call({v2},wire) {
    if (v2.ticket) { owners.push(v2.ticket.random); return {blob:Uint8Array.of(1)}; }
    if (v2.begin) {
      assert.equal(v2.begin.locator.handle,name);
      assert.equal(v2.begin.grant,"0" + masks.at(-1));
      return {blob:Uint8Array.of(masks.length)};
    }
    if (v2 === "cancel") return;
    if (v2.issue) {
      assert.equal(wire.length,2 * 2094 + 300_001 + 300_002);
      assert.equal(wire[8],1);
      assert.equal(wire[2094 + 300_001 + 8],2);
      return {ok:{step:"certify"},blob:Uint8Array.of(9)};
    }
    assert.equal(v2,"certified");
    assert.equal(wire.length,4840);
    ready = true;
    return {ok:{step:"ready"}};
  } };
  await evaluateName(desk,{ instance: "11".repeat(32) },{node,params:new Uint8Array(),quote:{committee,total:3,threshold:2}},
    {kind:"GlobalHandle",handle:name});
  assert.equal(parallel,2);
  assert.deepEqual(masks,[3,6]);
  assert.equal(new Set(owners).size,2);
  assert.equal(ready,true);
  assert.deepEqual(rounds,[[0,1],[1,1],[1,2],[2,2],[1,9],[2,9]]);
});

test("the terms of the directory are opened from the account's own state, and a registration carries its payment as the node reads it", async t => {
  const { directoryTerms } = await import("../src/name-registration.ts");
  const committee = "55".repeat(50), state = "ab".repeat(32);
  const boundFrame = {
    directory: "01".repeat(32), meta: "02".repeat(32), studio: "03".repeat(32), doors: "04".repeat(32),
    config: "05".repeat(32), authority: "06".repeat(32), dirAuthority: "07".repeat(32), credShape: "08".repeat(32),
    editPin: "09".repeat(32), gatePin: "0a".repeat(32), studioPin: "0b".repeat(32), mailRoot: "00".repeat(32),
    v2Chain: "0c".repeat(32), liveCount: "0", nextFree: "1", metaSlot: "12", mailCount: "0",
    treasury: "47".repeat(32), lamports: "1000000", slots: "1000", graceSlots: "24", roster: "0d".repeat(32),
  }, v2 = { scope: "55".repeat(32) };
  const calls = [];
  const core = { call: r => { assert.ok(r.verifyAccount); return { commitment: state + "00".repeat(18) }; } };
  const desk = { call: (req, blob) => {
    calls.push({ req, blobLen: blob?.length ?? 0 });
    if (req.root) return { ok: null, blob: new Uint8Array() };
    return {
      ok: { committee, total: 3, threshold: 2, nextSlot: "0", slot: "12", web: false, treasury: "47".repeat(32), lamports: "1000000", slots: "1000", graceSlots: "24" },
      blob: new Uint8Array(),
    };
  } };
  const posted = [];
  t.mock.method(globalThis, "fetch", async (url, init) => {
    const p = new URL(url).pathname;
    if (p === "/names/v2/params") {
      return Response.json({
        ok: {
          account: { package_hex: "00", owner_hex: null, data_hex: null, number: null, escape: { self: "00" } },
          key_hex: "aa".repeat(32),
          v2, boundFrame,
          profileProver: false,
          params: "deadbeef",
          seats: [{ id: 0, path: "/names/v2/blind-eval" }, { id: 1, path: "/names/v2/blind-eval" }, { id: 2, path: "/names/v2/blind-eval" }],
        },
      });
    }
    if (p === "/names/v2/submit") {
      posted.push(init.body);
      return Response.json({ ok: { seq: 5, promised: true } });
    }
    return Response.json({ error: "no such thing here" }, { status: 404 });
  });
  const res = await directoryTerms(core, desk, { sequencer: "https://node.example", anchor: "11".repeat(156), instance: "99".repeat(32) });
  assert.equal(res.quote.graceSlots, "24");
  // The state is what the wallet's module read under the header, and none that the node says.
  assert.deepEqual(calls, [
    { req: { root: { account: "aa".repeat(32), instance: "99".repeat(32), state, boundFrame } }, blobLen: 0 },
    { req: { v2: { terms: { v2, boundFrame } } }, blobLen: 4 },
  ]);

  const node = new Node("https://node.example");
  await node.submitNameV2({
    op: "register", record: "aa", signature: "bb", attestation: "cc",
    lease_payment: { payer: "11".repeat(32), pay_salt_seed: "22".repeat(32), auth: ["33"], change: { next: "44".repeat(32), auth: "55" }, until: new U64(99n) },
  });
  assert.deepEqual(JSON.parse(posted[0]), {
    op: "register", record: "aa", signature: "bb", attestation: "cc",
    lease_payment: { payer: "11".repeat(32), pay_salt_seed: "22".repeat(32), auth: ["33"], change: { next: "44".repeat(32), auth: "55" }, until: 99 },
  });
});
