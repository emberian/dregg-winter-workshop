// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";
import { ed25519 } from "@noble/curves/ed25519.js";
import { sha256 } from "@noble/hashes/sha2.js";
import { keccak_256, shake256 } from "@noble/hashes/sha3.js";
import { Core } from "../src/core.ts";
import { CLEAN_VAULT_BYTES, CleanVault, inParts, locateTokenExit, nativeExitProof, valueExitProof, windowAfter } from "../src/custody.ts";
import { Solana, U64, Unanswered, actionJson, words } from "../src/node.ts";
import { base58, hex, unhex } from "../src/wire.ts";
import { readNetwork } from "../src/wallet.ts";

const bytes = (n, x) => Buffer.alloc(n, x);
const key = x => bytes(32, x);
const le = x => { const b = bytes(8); b.writeBigUInt64LE(BigInt(x)); return b; };
const le32 = x => { const b = bytes(4); b.writeUInt32LE(x >>> 0); return b; };
const hash = (...parts) => keccak_256(Buffer.concat(parts));
const program = key(69);
function pda(...seeds) {
  for (let bump = 255; bump >= 0; bump--) {
    const b = sha256(Buffer.concat([...seeds, Buffer.of(bump), program, Buffer.from("ProgramDerivedAddress")]));
    if (!ed25519.utils.isValidPublicKey(b)) return [b, bump];
  }
}
const [vault, bump] = pda(Buffer.from("SSQVAULT"), key(1), key(2));
const windowNum = 100n;
// The owner has a hundred slots to approve in before the window begins.
const first = Number(windowNum) * 64, before = first - 100;
const uBytes = bytes(3200);
function windowKey(window, epoch) {
  const slabId = (0x80000000 | Number(window)) >>> 0;
  const roots = [0, 1, 2, 3].map(member =>
    Buffer.from(shake256(Buffer.concat([Buffer.from("ssq/ggm-ticket/u-leaf/v1"), le(epoch), le32(member), le32(slabId), le32(0), uBytes]), { dkLen: 32 }))
  );
  return Buffer.concat([Buffer.from("SSQWKEY1"), le(epoch), le(3), le(4), Buffer.of(0, 0), le(window), key(4), ...roots]);
}
const pk = windowKey(windowNum, 7n);
const columns = [0, 1, 2, 3].map(member => ({ member, key: hex(uBytes), path: "" }));
const n = readNetwork({ name: "Test", rpc: "https://rpc.example", sequencer: "https://desk.example", vault: hex(vault),
  bridge: hex(program), instance: hex(key(2)), chain: hex(bytes(50, 3)), anchor: hex(bytes(156, 4)), members: [0, 1, 2, 3].map(i => `https://m${i}.example`) });
const seq = 2n ** 55n + 1n;
const order = { kind: "fission_order", owner_key: words(hex(key(255))), signer_pubkey_hex: hex(key(5)), sell: false,
  amount: new U64(2n ** 57n + 5n), least: new U64(1), fee: new U64(5000), until: new U64(39), signature_hex: hex(bytes(64, 6)) };
function state() {
  const b = bytes(CLEAN_VAULT_BYTES);
  b.write("SSQVAULT"); b.set(key(1), 8); b.set(key(2), 40); b[408] = bump;
  b.set(hash(pk), 232); b.set(le(7), 296); b.set(le(seq), 312);
  return b;
}

test("an action's long hex goes as bytes, and every other character as it is", () => {
  const json = JSON.stringify({ a: "ab".repeat(24), b: "ab".repeat(23), c: [1, 2], d: "é" + "0f".repeat(2_220) });
  const raw = Buffer.from(inParts(json));
  assert.equal(raw.subarray(0, 8).toString(), "SSQPARTS");
  assert.ok(raw.length < 2_400);
  let out = Buffer.alloc(0);
  for (let i = 8; i < raw.length;) {
    const kind = raw[i], end = i + 3 + raw.readUInt16LE(i + 1), part = raw.subarray(i + 3, end);
    out = Buffer.concat([out, kind ? Buffer.from(part.toString("hex")) : part]);
    i = end;
  }
  assert.equal(out.toString(), json);
});

function rpc(t, data, behavior) {
  const sent = [], original = globalThis.fetch;
  sent.slot = before;
  sent.window = windowNum;
  sent.epoch = 7n;
  t.after(() => { globalThis.fetch = original; });
  globalThis.fetch = async (url, { body }) => {
    if (url.endsWith("/forced-windows?window=" + sent.window)) {
      const pk = windowKey(sent.window, sent.epoch);
      const at = n.members.findIndex(m => url.startsWith(m + "/"));
      assert.ok(at >= 0, "the sequencer's word is not asked for");
      // One accepts and never answers.
      if (at === 1) return new Promise(() => {});
      // The first leaves a member out, and the last shows other keys than the vault has.
      const shown = columns.filter(c => at || c.member !== 2), other = Buffer.from(pk);
      other[42] ^= 1;
      return Response.json({ ok: { epoch: String(sent.epoch), slot: String(sent.slot), window: String(sent.window), key: hex(at === 3 ? other : pk), columns: shown } });
    }
    assert.equal(url, n.rpc);
    const { method, params } = JSON.parse(body);
    const ok = result => Response.json({ result });
    if (method === "getAccountInfo") {
      assert.equal(params[0], base58(n.vault));
      return ok({ value: { owner: base58(n.bridge), lamports: 1, data: [data.toString("base64"), "base64"] } });
    }
    if (method === "getSlot") return ok(sent.slot);
    if (method === "getLatestBlockhash") return ok({ value: { blockhash: base58(hex(key(9))) } });
    if (method === "sendTransaction") {
      sent.push(Buffer.from(params[0], "base64"));
      data.set(le(data.readBigUInt64LE(312) + 1n), 312);
      const opens = Number(sent.window) * 64;
      assert.ok(sent.slot >= opens && sent.slot < opens + 64, "it is sent in its window and not before");
      if (behavior !== "long" || sent.length === 2) sent.slot = opens - 100;
      if (behavior === "race" && sent.length === 1) return Response.json({ error: { code: -32002, message: "simulation failed" } });
      return ok("signature");
    }
    if (method === "getSignatureStatuses") return ok({ value: [{ confirmationStatus: "confirmed", err: null }] });
    assert.fail(method);
  };
  return sent;
}

for (const error of [new Unanswered("lost"), new Error("Solana: refused")]) test("one send when the inbox is unchanged and the RPC says " + error.message, async t => {
  const sent = rpc(t, state(), "lost");
  const wallet = { account: { publicKey: hex(key(8)) }, network: async () => n,
    core: { call(r) {
      if (r.vaultV3) return { inboxSeq: String(seq) };
      if (r.vaultTransaction) return "01" + "00".repeat(64);
      throw new Error("unexpected call");
    } }, approve: async () => ({ signedTransaction: "01" + "11".repeat(64) }) };
  const client = new CleanVault(wallet, n);
  t.mock.method(Solana.prototype, "send", async () => { sent.push(1); throw error; });
  await assert.rejects(client.deposit(hex(key(1)), 3n), error);
  assert.equal(sent.length, 1);
});

// Set WALLET_WASM to the release image for the browser ABI and Ed25519 checks.
for (const behavior of ["short", "long", "race", "late"]) test("a sealed message of the queue: " + behavior, { skip: !process.env.WALLET_WASM }, async t => {
  const data = state(), sent = rpc(t, data, behavior);
  let approvals = 0;
  const core = await Core.load(await readFile(process.env.WALLET_WASM));
  core.open(key(5));
  const pins = { bridge: n.bridge, vault: n.vault }, account = core.call("account");
  const wallet = { account, core, network: async () => n, approve: async request => {
    const review = core.call({ review: { request, pins } });
    assert.equal(review.refused, null);
    assert.equal(review.blockhash, hex(key(9)));
    approvals++;
    if (behavior === "late" && approvals === 1) {
      // Expire the approved window. The next read sees a new epoch whose
      // published keys cover window 103, selected at slot 6460.
      sent.slot = first + 60;
      sent.window = 103n;
      sent.epoch = 8n;
      data.set(hash(windowKey(sent.window, sent.epoch)), 232);
      data.set(le(sent.epoch), 296);
    } else {
      sent.slot = Number(sent.window) * 64 + 1;
    }
    return core.call({ authorize: { request, pins, shown: review.shown, random: key(5) } });
  } };
  const message = behavior === "long" ? bytes(3_000, 7) : Buffer.from(actionJson(order));
  const result = await new CleanVault(wallet, n).force(message);
  const at = behavior === "race" || behavior === "long" ? seq + 1n : seq, sends = at === seq ? 1 : 2;
  const [inbox] = pda(Buffer.from("SSQINBOX"), vault, le(at));
  assert.deepEqual(result, { signature: "signature", inboxSeq: String(at), inbox: hex(inbox) });
  assert.equal(sent.length, sends);
  const b = sent.at(-1), end = b.length - 64;
  assert.ok(ed25519.verify(b.subarray(end), b.subarray(0, end), unhex(account.publicKey)));
  assert.deepEqual([...b.subarray(0, 8)], [129, 1, 0, 2, 12, 0, 0, 0]);
  assert.equal(hex(b.subarray(106, 138)), hex(inbox));
  assert.equal(b.readUInt32LE(202), 1_400_000);
  assert.equal(b.readUInt32LE(206), 64 << 20);
  assert.equal(b.readUInt16LE(212), end - 218);
  assert.equal(b[218], 2);
  assert.equal(b.readUInt32LE(218 + 105), 3);
  const env = b.subarray(218 + 113, end);
  // Of a long one the last entry has what the first, which is full, does not hold.
  assert.equal(env.length, behavior === "long" ? 1920 + 42 + 3_000 - 1_622 : 1920 + message.length);
  if (behavior === "late") assert.equal(approvals, 2, "a later window needs a new approval");
  assert.equal(env.readBigUInt64LE(0), behavior === "late" ? 103n : windowNum);
  assert.equal(env.readBigUInt64LE(8), behavior === "late" ? 8n : 7n);
  assert.equal(env.includes(Buffer.from("fission_order")), false);
  // Two entries of one action are sealed apart.
  if (sends === 2) assert.notDeepEqual(sent[0].subarray(331, -64), env);
  data[232] ^= 1;
  await assert.rejects(new CleanVault(wallet, n).force(key(17)), /No member shows/);
  data.fill(0, 232, 264);
  await assert.rejects(new CleanVault(wallet, n).force(key(17)), /names no keys/);
  assert.equal(sent.length, sends);
});

test("a window begins while a transaction of now lives, and outlasts it", () => {
  let waits = 0;
  for (let slot = 6400n; slot < 6464n; slot++) {
    const at = windowAfter(slot);
    if (at === undefined) { waits++; continue; }
    assert.equal(at % 64n, 0n);
    assert.ok(at >= slot + 86n && at + 12n <= slot + 150n && slot + 150n <= at + 64n);
    const four = windowAfter(slot, 4);
    assert.ok(four === undefined || four === at && at + 36n <= slot + 150n);
  }
  assert.equal(waits, 11);
});

test("each bridged mint names exactly one non-native ledger asset", () => {
  const b = { mint: hex(key(31)), decimals: 6, asset: String((0x351dn << 48n) + 40n) };
  const read = (...bridgedMints) => readNetwork({ ...n, bridgedMints }).bridgedMints;
  assert.deepEqual(read(b), [b]);
  for (const bad of [{ asset: "0" }, { mint: hex(key(0)) }, { decimals: 256 }, { decimals: -1 }])
    assert.throws(() => read({ ...b, ...bad }), /bridged mint/);
  assert.throws(() => read(b, { ...b, mint: hex(key(32)) }), /bridged mint/);
  assert.throws(() => read(b, { ...b, asset: String(BigInt(b.asset) + 1n) }), /bridged mint/);
});

test("the published batch includes call siblings and the settler sentinel in the native path", () => {
  const exits = [{ kind: 0, recipient_hex: hex(Buffer.from("SSQ exit to whoever settled this")), lamports: "5" },
    { kind: 1, recipient_hex: hex(key(2)), what_hex: hex(key(4)), lamports: "7" },
    { kind: 0, recipient_hex: hex(key(3)), lamports: "17" }];
  const proof = nativeExitProof(n.vault, 6n, exits, 2);
  assert.equal(proof.siblings.length, 11);
  const leaf = (i, amount, to, call) => hash(Buffer.from("SSQEXIT3"), vault, le(i), key(0), le(amount), le(0), key(to), key(call));
  assert.equal(proof.siblings[0], hex(key(0)));
  assert.equal(proof.siblings[1], hex(hash(Buffer.from("SSQENOD3"), leaf(0, 5, 255, 0), leaf(1, 7, 2, 4))));
  assert.throws(() => nativeExitProof(n.vault, 6n, exits, 1), /native value/);
  const returned = { kind: 3, recipient_hex: hex(key(20)), lamports: "11", what_hex: hex(key(99)) };
  const crossing = { kind: 2, recipient_hex: hex(key(21)), lamports: "13", what_hex: hex(key(99)) };
  const mixed = nativeExitProof(n.vault, 6n, [returned, crossing, ...exits], 0);
  assert.equal(mixed.recipient, returned.recipient_hex);
  assert.equal(mixed.siblings[0], hex(leaf(1, 13, 21, 0)));
  // Tokens beside it are a leaf of their mint, with its decimals, and no lamports. Whoever they go back to has them whole, the settler's name included.
  const tokens = { kind: 5 + 256 * 6, recipient_hex: exits[0].recipient_hex, lamports: "0", tokens: "70000", what_hex: hex(key(77)) };
  const beside = nativeExitProof(n.vault, 6n, [returned, tokens], 0);
  assert.equal(beside.siblings[0], hex(hash(Buffer.from("SSQEXIT3"), vault, le(1), key(77), le(70000), le(6), Buffer.from("SSQ exit to whoever settled this"), key(0))));
  assert.throws(() => nativeExitProof(n.vault, 6n, [returned, tokens], 1), /native value/);
  const tokenProof = valueExitProof(n.vault, 6n, [returned, tokens], 1, tokens.what_hex);
  assert.equal(tokenProof.index, 1n);
  assert.equal(tokenProof.mint, tokens.what_hex);
  assert.equal(tokenProof.amount, 70000n);
  assert.equal(tokenProof.recipient, tokens.recipient_hex);
  assert.equal(tokenProof.siblings[0], hex(leaf(0, 11, 20, 0)));
  assert.throws(() => valueExitProof(n.vault, 6n, [returned, tokens], 1, hex(key(78))), /matching token/);
  assert.throws(() => valueExitProof(n.vault, 6n, [returned, tokens], 0, tokens.what_hex), /matching token/);
});

test("SOL and token payouts sign only the pinned vault, outbox, refund or checked receipt", { skip: !process.env.WALLET_WASM }, async t => {
  const core = await Core.load(await readFile(process.env.WALLET_WASM));
  core.open(key(5));
  const pins = { bridge: n.bridge, vault: n.vault }, account = core.call("account"), sent = [];
  const client = new CleanVault({ account, core, network: async () => n, approve: async request => {
    const review = core.call({ review: { request, pins } });
    assert.equal(review.refused, null);
    return core.call({ authorize: { request, pins, shown: review.shown, random: key(5) } });
  } }, n);
  const data = state(), accounts = new Map();
  const set = (id, data, owner = base58(n.bridge)) => accounts.set(base58(hex(id)), { data, owner });
  const circuit = key(12), decider = key(13), recipient = key(14), receipt = key(15);
  data.set(decider, 72); data.set(hash(Buffer.from("SSQEVK01"), decider, circuit, vault), 168);
  data.set(le(7), 304); data.set(le(10), 352); data.set(le(100), 400);
  set(vault, data);
  t.mock.method(Solana.prototype, "account", async address => accounts.get(address));
  t.mock.method(Solana.prototype, "blockhash", async () => base58(hex(key(9))));
  t.mock.method(Solana.prototype, "send", async wire => {
    assert.ok(ed25519.verify(wire.subarray(1,65), wire.subarray(65), unhex(account.publicKey)));
    const keys = Array.from({ length: wire[68] }, (_, i) => wire.slice(69 + 32*i, 101 + 32*i));
    const ix = wire.subarray(69 + 32*keys.length + 32 + 9);
    assert.equal(hex(keys[ix[0]]), n.bridge);
    const metas = [...ix.slice(2, 2 + ix[1])].map(i => hex(keys[i]));
    const dataAt = 2 + ix[1];
    sent.push({ metas, op: ix[dataAt + (ix[dataAt] < 128 ? 1 : 2)] });
    return "signature";
  });
  const record = bytes(200), rcpt = bytes(448), outbox = bytes(344);
  record.write("SSQINBOX"); record.set(le(17),56); record.set(recipient,64); record.set(hash(Buffer.from("SSQPLD01")),136);
  rcpt.set(le(2)); rcpt.set(circuit,8); rcpt.set(vault,136); rcpt.set(key(8),200); rcpt.set(recipient,264); rcpt.set(le(17),304);
  set(receipt,rcpt,base58(hex(decider)));
  outbox.write("SSQOUTBX"); outbox.set(key(7),40); outbox.set(le(1),72);
  set(pda(Buffer.from("SSQOUTBX"),vault,le(6))[0],outbox);
  for (const isToken of [false,true]) {
    const mint = key(isToken ? 21 : 0), decimals = isToken ? 6 : 0;
    if (isToken) {
      const token = bytes(82);
      token[44] = decimals; token[45] = 1;
      set(mint,token,"TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
    }
    const reserve = hex(pda(Buffer.from("SSQRESRV"), vault, mint)[0]);
    data[409] = 0;
    await client.deposit(hex(recipient),17n,hex(mint));
    assert.equal(sent.at(-1).op, 2);
    if (isToken) assert.equal(sent.at(-1).metas[6], reserve);
    let root = hash(Buffer.from("SSQEXIT3"), vault, le(0), mint, le(17), le(decimals), recipient, key(0)), empty = key(0);
    const siblings = [];
    for (let i=0; i<11; i++) {
      siblings.push(hex(empty));
      root = hash(Buffer.from("SSQENOD3"), root, empty);
      empty = hash(Buffer.from("SSQENOD3"), empty, empty);
    }
    outbox.set(root,8);
    const proof = { batch:6n,index:0n,amount:17n,recipient:hex(recipient),mint:hex(mint),siblings };
    assert.equal(await client.claimed(6n,0),false);
    await client.claimExit(proof);
    assert.equal(sent.at(-1).op,4);
    if (isToken) assert.equal(sent.at(-1).metas[4],reserve);
    outbox[88] = 1;
    assert.equal(await client.claimed(6n,0),true);
    await assert.rejects(client.claimExit(proof),/outstanding exit/);
    outbox[88] = 0;
    data[409] = 1;
    record.set(mint,24); record[132] = decimals;
    record.set(le(9),8); set(pda(Buffer.from("SSQINBOX"),vault,le(9))[0],record);
    await client.closeConsumedInbox(9n);
    assert.equal(sent.at(-1).op,5);
    assert.equal(sent.at(-1).metas[3],account.publicKey);
    record.set(le(10),8); set(pda(Buffer.from("SSQINBOX"),vault,le(10))[0],record);
    await client.reclaimUnconsumedInbox(10n);
    assert.equal(sent.at(-1).op,6);
    assert.equal(sent.at(-1).metas[2],hex(recipient));
    if (isToken) assert.equal(sent.at(-1).metas[3],reserve);
    rcpt.set(mint,232); rcpt[296] = decimals;
    await client.escapeFrozen(hex(receipt));
    assert.equal(sent.at(-1).op,7);
    assert.equal(sent.at(-1).metas[3],hex(pda(Buffer.from("SSQESCAP"),vault,key(8))[0]));
    if (isToken) assert.equal(sent.at(-1).metas[6],reserve);
  }
  set(receipt,rcpt);
  await assert.rejects(client.escapeFrozen(hex(receipt)),/wrong owner/);
  assert.equal(sent.length,10);
});

test("a token in header one can be leaf one of outbox zero", async () => {
  const mint = hex(key(77)), recipient = hex(key(5));
  const token = { kind: 5 + 6 * 256, recipient_hex: recipient, lamports: "0", tokens: "7", what_hex: mint };
  const sol = { kind: 0, recipient_hex: hex(key(3)), lamports: "11" };
  const data = bytes(344);
  data.write("SSQOUTBX");
  const leaf = (i, m, amount, d, to) => hash(Buffer.from("SSQEXIT3"), vault, le(i), key(m), le(amount), le(d), key(to), key(0));
  const parent = (l, r) => hash(Buffer.from("SSQENOD3"), l, r);
  const set = (leaves) => {
    data.set(le(leaves.length), 72);
    let empty = key(0);
    for (let depth = 0; depth < 11; depth++) {
      leaves = [parent(leaves[0], leaves[1] ?? empty)];
      empty = parent(empty, empty);
    }
    data.set(leaves[0], 8);
  };
  const read = async i => ({ prevState: hex(key(Number(i))), postState: hex(key(Number(i + 1n))), epoch: "0",
    inbox: String(i + 1n), exits: i === 0n ? [sol] : [token] });
  const head = { batchSeq: "1", stateRoot: hex(key(2)), consumedSeq: "2" };
  const get = (load = read, record = async () => data) => locateTokenExit(hex(vault), head, 1n, 0, mint, load, record);
  set([leaf(0,0,11,0,3), leaf(1,77,7,6,5)]);
  const result = await get();
  assert.deepEqual(result.proof, valueExitProof(hex(vault), 0n, [sol, token], 1, mint));
  assert.equal(result.claimed, false);
  for (const n of [3n, 5n, 63n, 64n]) {
    const tip = { batchSeq: "1", stateRoot: hex(key(Number(n))), consumedSeq: String(n) };
    const load = async i => ({ ...await read(i), exits: i === 0n ? [sol] : i === n - 1n ? [token] : [] });
    const paid = await locateTokenExit(hex(vault), tip, n - 1n, 0, mint, load, async () => data);
    assert.deepEqual(paid, result, `one proof of ${n} headers`);
  }
  data[88] = 2;
  assert.equal((await get()).claimed, true);
  assert.equal(await get(read, async () => undefined), undefined, "absence cannot prove payment");
  assert.equal(await get(async i => ({ ...await read(i), prevState: hex(key(44)) })), undefined);
  assert.equal(await get(async i => ({ ...await read(i), epoch: String(i) })), undefined);
  set([leaf(0,77,7,6,5), leaf(1,0,11,0,3)]);
  assert.equal(await get(), undefined, "wrong exit order");
  // Four headers and three proofs. Record one could cover [1] or [2].
  // Repeated leaves in different placements must not authorize the wrong bit.
  const other = async i => ({ ...await read(i), exits: i === 0n ? [] : [token] });
  const next = { batchSeq: "3", stateRoot: hex(key(4)), consumedSeq: "4" };
  set([leaf(0,77,7,6,5)]);
  assert.equal(await locateTokenExit(hex(vault), next, 1n, 0, mint, other, async i => i === 1n ? data : undefined), undefined);
});
