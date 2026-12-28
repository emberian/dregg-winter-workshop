// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { test } from "node:test";
import { base58, hex } from "../wallet-ext/src/wire.ts";
import { sealedIn, storeKey } from "../wallet-ext/src/vault.ts";
import { invoiceHolding } from "../src/lib/invoice_note.ts";
import { firstLanding, namedInvoice } from "../src/lib/named_invoice.ts";
import { checkBox, checkCredit, checkLanding, checkRoot, recentLanding, owned, published, remember, reopen, track, tracked } from "../src/lib/note_box_receipt.ts";

const h = (n, len = 32) => n.toString(16).padStart(2, "0").repeat(len);
const network = { instance: h(1), vault: h(2), bridge: h(3), anchor: h(4, 156), chain: h(5, 50), proved: true,
  rpc: "https://rpc.invalid", sequencer: "https://ledger.invalid" };
const holder = base58(h(6)), payment = h(7, 1584), notes = h(8);
const place = { key: h(9, 50), mode: 2, owner: h(10), sequence: "45", expiry: "700", payment,
  slots: [{ slot: "pay", allowed: "1", address: payment, pool: notes }] };
const person = { place, name: "orchard", owner: place.owner, changes: place.sequence, payment, receipt: { batch: "9" } };
const receipt = { place, name: { handle: person.name }, instance: network.instance, batch: "9", header: h(11), slot: "", path: [] };
const route = { vault: network.vault, program: network.bridge, genesis: h(12), notes, gate: h(13, 20), escrow: h(14, 20), chainId: 8453, token: h(15, 20) };
const request = { route, name: "@orchard", owner: person.owner, principalPin: h(16), minRecordSeq: 45n, maker: h(17, 20),
  amount: 9007199254740993n, lamports: 8000001n, fee: 5000n, expiry: 1900000000n, nullifier: h(18), back: h(19) };
const record = { commitment: h(20), ciphertext: h(21, 1584), body: h(22, 40) };
const bill = namedInvoice(request, payment, record, 1800000000n);
const saved = track(network, holder, request, record, bill, person);
const expected = firstLanding(bill, network.instance);
const leg = { is: "leg", signed: false, asset: "0", amount: 0n, floor: null };
const tx = { digest: expected.tx, salt: expected.salt, items: [
  { ...leg, account: expected.box, key: expected.vk, nonce: 0n, lamports: -8005001n },
  { ...leg, account: notes, nonce: 13n, lamports: 8000001n }, { is: "fee", lamports: 5000n },
] };
const box = { nonce: "1", under: expected.vk, commitment: expected.state.padEnd(100, "0"), lamports: "0" };
const row = { ...record, leafIndex: "1", sealed: null };
const of = { account: notes, records: [row], leaves: [h(23), record.commitment] };
const opened = { commitment: record.commitment, ownerRoot: payment.slice(-64), amount: "8000001", asset: h(0), leafIndex: "1" };

test("reopen a recipient request from a fresh encrypted store, preserving exact token units and deadline", async () => {
  const data = new Map(), storage = { get: async k => data.get(k), set: async (k, v) => data.set(k, v) };
  const unlock = n => sealedIn(storage, storeKey(new Uint8Array(32).fill(n)));
  await remember(unlock(7), saved);
  assert.ok(!JSON.stringify([...data]).includes("orchard"));
  await assert.rejects(tracked(unlock(8)));
  const [t] = await tracked(unlock(7));
  await assert.rejects(remember(unlock(7), t), /Already saved/);
  assert.deepEqual(reopen(t, network, holder, person, receipt, h(11)).plan, bill.plan);
  assert.equal(t.request.amount, "9007199254740993");
  const check = (s = t, n = network, who = holder, p = person, r = receipt) => reopen(s, n, who, p, r, h(11));
  for (const patch of [{ fee: "5001" }, { lamports: "8000002" }, { amount: "9007199254740992" },
    { route: { ...route, token: h(31, 20) } }, { expiry: "1900000001" }, { nullifier: h(32) }])
    assert.throws(() => check({ ...t, request: { ...t.request, ...patch } }));
  for (const patch of [{ proved: false }, { anchor: h(41) }, { instance: h(41) }, { vault: h(41) }, { rpc: "other" }])
    assert.throws(() => check(t, { ...network, ...patch }));
  assert.throws(() => check(t, network, "another"));
  for (const patch of [{ name: "other" }, { payment: h(30, 1584) }, { warning: "shadow" }, { owner: h(29) }])
    assert.throws(() => check(t, network, holder, { ...person, ...patch }));
  for (const patch of [{ name: { handle: "other" } }, { batch: "8" }, { header: h(12) }, { path: ["other"] },
    ...[{ owner: h(41) }, { key: h(44, 50) }, { expiry: "701" }, { sequence: "46" }, { payment: h(99, 1584) },
      { slots: [{ ...place.slots[0], pool: h(22) }] }].map(p => ({ place: { ...place, ...p } }))])
    assert.throws(() => check(t, network, holder, person, { ...receipt, ...patch }));
});

test("a replay, substituted leg, different fee or unrelated same-size credit cannot attest to a landing", () => {
  checkLanding([{ digest: null, items: [] }, tx], expected, bill);
  assert.equal(expected.box, hex(bill.plan.account));
  assert.throws(() => checkLanding([tx, tx], expected, bill));
  for (const field of ["digest", "salt"]) assert.throws(() => checkLanding([{ ...tx, [field]: h(32) }], expected, bill));
  for (const [i, patch] of [[0, { nonce: 1n }], [0, { key: h(7) }], [0, { signed: true }], [0, { lamports: -8000001n }],
    [1, { account: h(32) }], [1, { lamports: -8000001n }], [1, { asset: "1" }], [1, { amount: 1n }], [2, { lamports: 4999n }]]) {
    const changed = structuredClone(tx);
    Object.assign(changed.items[i], patch);
    assert.throws(() => checkLanding([changed], expected, bill));
  }
  checkBox(expected, box);
  for (const patch of [{ nonce: "0" }, { nonce: "2" }, { under: h(99) }, { lamports: "1" }, { commitment: h(33, 50) }])
    assert.throws(() => checkBox(expected, { ...box, ...patch }));
});

test("require one unsealed record and the matching recipient opening", async () => {
  assert.deepEqual(published(of, expected, record), row);
  for (const patch of [{ records: [] }, { records: [row, row] }, { leaves: [...of.leaves, record.commitment] },
    ...[{ sealed: "" }, { body: h(55, 40) }, { ciphertext: h(55, 1584) }, { leafIndex: "0" }].map(r => ({ records: [{ ...row, ...r }] }))])
    assert.throws(() => published({ ...of, ...patch }, expected, record));
  const verify = found => owned({ scanNotes: async () => found }, payment, saved, expected.scope, "1");
  await verify([opened]);
  await assert.rejects(verify([]));
  for (const patch of [{ leafIndex: "2" }, { ownerRoot: h(1) }, { asset: h(1) }, { amount: "8000000" }, { commitment: h(1) }])
    await assert.rejects(verify([{ ...opened, ...patch }]));
});

test("the wallet needs the finalized vault opening at the directory head, even with a matching tape and record", async t => {
  const header = { instance: network.vault, postState: h(37, 50), inbox: 8n };
  const tip = { seq: 10, digest: h(11), raw: { header_hex: "00" }, header, steps: [tx] };
  const personNow = { ...person, receipt: { batch: "10" } };
  let direct = false;
  const retained = new Map();
  const v = { stateRoot: h(37), consumedSeq: "8" };
  checkRoot(header, v);
  assert.throws(() => checkRoot(header, { ...v, consumedSeq: "9" }));
  const core = { call(r) {
    if (r.verifyLight) return { digest: tip.digest };
    if (r.verifyAccount) { assert.equal(r.verifyAccount.account.address, expected.box); return box; }
    if (r.settledDigest) return retained.get(r.settledDigest.seq);
    if (r.vaultV3) return v;
    throw new Error("unexpected call");
  } };
  const ledger = { wallet: { core, network: async () => network, pins: async () => ({}) } };
  const session = { me: () => ({ address: holder }), elsewhere: () => false, ledger: () => ledger, find: async () => personNow,
    checkReceipt: async () => ({ ...receipt, batch: "10" }), scanNotes: async () => [opened] };
  const chain = { status: () => ({ settled_by: "proof", batches: 11 }), network: () => network, url: () => network.sequencer, batch: async () => tip,
    node: () => ({ state: async () => ({ of, batches: "11", commitment: header.postState }),
      account: async () => ({ escape: { self: "00" }, package_hex: "00" }) }) };
  t.mock.method(globalThis, "fetch", async (url, opts) => {
    assert.equal(new URL(url).origin, network.rpc);
    const { method, params } = JSON.parse(opts.body);
    assert.equal(method, "getAccountInfo");
    assert.deepEqual(params, [base58(network.vault), { encoding: "base64", commitment: "finalized" }]);
    const value = { lamports: 10000000, owner: base58(network.bridge), data: [Buffer.alloc(direct ? 600 : 424).toString("base64"), "base64"] };
    return Response.json({ result: { value } });
  });
  const verified = { ...expected, seq: tip.seq, digest: tip.digest };
  assert.deepEqual(await checkCredit(session, chain, saved, 10, network.rpc), verified);
  assert.deepEqual(await checkCredit(session, chain, saved, undefined, network.rpc), verified);
  const prior = { ...tip, digest: h(19), seq: 10, header: { ...header, postState: h(23, 50) } };
  const newer = { ...tip, seq: 11, header: { ...header, prevState: prior.header.postState }, steps: [] };
  const laterSession = { ...session, find: async () => ({ ...personNow, receipt: { batch: "11" } }),
    checkReceipt: async () => ({ ...receipt, batch: "11" }) };
  const later = { ...chain, status: () => ({ settled_by: "proof", batches: 12 }), batch: async i => i === 11 ? newer : prior,
    node: () => ({ ...chain.node(), state: async () => ({ of, batches: "12", commitment: header.postState }) }) };
  const hit = await checkCredit(laterSession, later, saved, undefined, network.rpc);
  assert.deepEqual(hit, { ...expected, seq: prior.seq, digest: prior.digest });
  await assert.rejects(checkCredit(laterSession, later, saved, 11, network.rpc), /does not show/);
  await assert.rejects(checkCredit(laterSession, later, saved, 12, network.rpc), /Wrong landing header/);
  direct = true;
  retained.set("11", newer.digest);
  await assert.rejects(checkCredit(laterSession, later, saved, undefined, network.rpc), /exact headers/);
  retained.set("10", h(60));
  await assert.rejects(checkCredit(laterSession, later, saved, undefined, network.rpc), /exact headers/);
  retained.set("10", prior.digest);
  assert.deepEqual(await checkCredit(laterSession, later, saved, undefined, network.rpc), hit);
  assert.deepEqual(await checkCredit(laterSession, later, saved, 10, network.rpc), hit);
  retained.delete("11");
  await assert.rejects(checkCredit(laterSession, later, saved, undefined, network.rpc), /exact headers/);
  // Both modes verify the current receipt. Custody needs the
  // intermediate headers, so stop before reading a distant batch.
  const far = { ...newer, seq: 139 };
  const farSession = { ...session, find: async () => ({ ...personNow, receipt: { batch: "139" } }),
    checkReceipt: async () => ({ ...receipt, batch: "139" }) };
  const reads = [];
  const farChain = { ...later, status: () => ({ settled_by: "proof", batches: 140 }),
    batch: async i => { reads.push(i); return i === 139 ? far : prior; },
    node: () => ({ ...chain.node(), state: async () => ({ of, batches: "140", commitment: header.postState }) }) };
  retained.set("139", far.digest);
  assert.deepEqual(await checkCredit(farSession, farChain, saved, 10, network.rpc), hit);
  assert.deepEqual(reads, [139, 10]);
  direct = false;
  reads.length = 0;
  await assert.rejects(checkCredit({ ...farSession, scanNotes: () => assert.fail("opened notes before history check") },
    farChain, saved, 10, network.rpc), /outside that range/);
  assert.deepEqual(reads, [139]);
  let changed = false;
  await assert.rejects(checkCredit({ ...laterSession, me: () => ({ address: changed ? "other" : holder }) },
    { ...later, batch: async i => { if (i === 10) changed = true; return later.batch(i); } },
    saved, undefined, network.rpc), /Wallet or network changed/);
  newer.header.prevState = h(40, 50);
  for (const i of [undefined, 10])
    await assert.rejects(checkCredit(laterSession, later, saved, i, network.rpc), /different histories/);
  await assert.rejects(checkCredit(session, chain, saved, undefined, network.rpc, () => false), /request changed/);
  await assert.rejects(checkCredit(session, { ...chain, batch: async () => ({ ...tip, steps: [tx, tx] }) },
    saved, undefined, network.rpc), /does not show/);
  await assert.rejects(checkCredit(session, chain, saved, 10, "https://wrong.invalid"), /independent/);
  await assert.rejects(checkCredit(session, { ...chain, status: () => ({ settled_by: "committee" }) }, saved, 10, network.rpc), /proof network/);
  v.stateRoot = h(50);
  await assert.rejects(checkCredit({ ...session, scanNotes: () => assert.fail("opened notes before finality") },
    chain, saved, undefined, network.rpc), /finalized vault/);
  await assert.rejects(checkCredit(session, chain, saved, 10, network.rpc), /finalized vault/);
});

test("discovery stays inside the request and search window and refuses incomplete history", async () => {
  const b = seq => ({ seq, steps: [], header: { instance: network.vault, prevState: seq - 1, postState: seq } });
  const last = b(200), ids = [];
  const read = async seq => { ids.push(seq); return b(seq); };
  const seek = (after, get = read, check = () => {}) => recentLanding(last, after, expected, get, check);
  await assert.rejects(seek(200n), /No newer/);
  await assert.rejects(seek(198n), /199–200/);
  assert.deepEqual(ids, [199]);
  ids.length = 0;
  await assert.rejects(seek(0n), /73–200/);
  assert.deepEqual(ids, Array.from({ length: 127 }, (_, n) => 199 - n));
  const hit = await seek(0n, async i => i === 73 ? { ...b(i), steps: [tx] } : b(i));
  assert.equal(hit.seq, 73);
  await assert.rejects(seek(0n, async () => b(198)), /different histories/);
  await assert.rejects(seek(0n, async i => ({ ...b(i), header: { ...b(i).header, instance: h(55) } })), /different histories/);
  await assert.rejects(seek(0n, async () => { throw Error("missing history"); }), /missing history/);
  let current = true;
  await assert.rejects(seek(0n, async i => {
    current = false;
    return { ...b(i), steps: [tx] };
  }, () => assert.ok(current, "recipient changed")), /recipient changed/);
});

test("invoice selection follows only the same wallet, commitment, value and current checked batch after consent", () => {
  const target = { holder, vault: network.vault, anchor: network.anchor, commitment: record.commitment, amount: "8000001", landing: 10 };
  const here = { ...target, commitment: h(39), batches: "12", showing: true };
  const batch = { seq: "11", postState: here.commitment };
  const note = { commitment: record.commitment, asset: "0", amount: target.amount, leafIndex: "4", spent: false };
  const other = { ...note, commitment: h(44) };
  const view = { batch, notes: [other, note] };
  const read = (changes, state) => invoiceHolding(target, { ...view, ...changes }, { ...here, ...state });
  for (const change of [{ holder: h(41) }, { vault: h(42) }, { anchor: h(43) }, { showing: false }])
    assert.equal(read({}, change), undefined);
  assert.equal(read().note, note);
  assert.match(read().text, /Note 4 .*unspent.*batch 11/);
  assert.match(read({ notes: [{ ...note, spent: true }] }).text, /as spent/);
  for (const notes of [[other], [note, note], [{ ...note, asset: "7777" }], [{ ...note, amount: "8000000" }]])
    assert.equal(read({ notes }).note, undefined);
  assert.equal(read({ batch: { error: "not verified" } }).note, undefined);
  assert.equal(read({}, { batches: "13" }).note, undefined);
  assert.equal(read({}, { commitment: h(56) }).note, undefined);
  assert.equal(read({ batch: { ...batch, seq: "9" } }, { batches: "10" }).note, undefined);
  assert.match(read({ notes: [], recordsWhole: false }).text, /missing part/);
});
