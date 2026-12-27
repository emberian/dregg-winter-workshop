// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";
import { ed25519 } from "@noble/curves/ed25519.js";
import { sha256 } from "@noble/hashes/sha2.js";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { Core } from "../src/core.ts";
import { CLEAN_VAULT_BYTES, CleanVault, nativeExitProof, submitOrEnqueue } from "../src/custody.ts";
import { Node, Solana, U64, Unanswered, actionJson, words } from "../src/node.ts";
import { base58, hex, unhex } from "../src/wire.ts";
import { readNetwork } from "../src/wallet.ts";

const bytes = (n, x) => Buffer.alloc(n, x);
const key = x => bytes(32, x);
const le = x => { const b = bytes(8); b.writeBigUInt64LE(BigInt(x)); return b; };
const hash = (...parts) => keccak_256(Buffer.concat(parts));
const program = key(69);
function pda(...seeds) {
  for (let bump = 255; bump >= 0; bump--) {
    const b = sha256(Buffer.concat([...seeds, Buffer.of(bump), program, Buffer.from("ProgramDerivedAddress")]));
    if (!ed25519.utils.isValidPublicKey(b)) return [b, bump];
  }
}
const [vault, bump] = pda(Buffer.from("SSQVAULT"), key(1), key(2));
const pk = Buffer.concat([Buffer.from("SSQEKEY1"), le(7), le(2), le(3), le(1), le(1), le(1), key(4), bytes(5120)]);
const n = readNetwork({ name: "Test", rpc: "https://rpc.example", sequencer: "https://desk.example", vault: hex(vault),
  bridge: hex(program), instance: hex(key(2)), chain: hex(bytes(50, 3)), anchor: hex(bytes(156, 4)), l1EpochKey: hex(pk) });
const seq = 2n ** 55n + 1n;
const order = { kind: "fission_order", owner_key: words(hex(key(255))), signer_pubkey_hex: hex(key(5)), sell: false,
  amount: new U64(2n ** 57n + 5n), least: new U64(1), fee: new U64(5000), until: new U64(39), signature_hex: hex(bytes(64, 6)) };
function state() {
  const b = bytes(CLEAN_VAULT_BYTES);
  b.write("SSQVAULT"); b.set(key(1), 8); b.set(key(2), 40); b[408] = bump;
  b.set(hash(pk), 232); b.set(le(7), 296); b.set(le(seq), 312);
  return b;
}

test("an unpromised sequencing receipt is still a receipt, and unsupported actions never pay rent", async () => {
  const receipt = { promised: false, seq: 3 };
  assert.equal(await submitOrEnqueue({}, n, { submit: async () => receipt }, order), receipt);
  const down = { submit: async () => { throw new Unanswered("offline"); } };
  await assert.rejects(submitOrEnqueue({}, n, down, { ...order, kind: "flow_curve_order" }), /FlowCurve/);
  await assert.rejects(submitOrEnqueue({}, n, down, { ...order, extra: "a".repeat(569) }), /568/);
  await assert.rejects(submitOrEnqueue({}, { ...n, l1EpochKey: undefined }, down, order), /offline/);
  for (const why of ["declined", "The node: invalid action", "The node: an order past its last slot"]) {
    await assert.rejects(submitOrEnqueue({}, n, { submit: async () => { throw new Error(why); } }, order), { message: why });
  }
});

function rpc(t, data, behavior) {
  const sent = [], original = globalThis.fetch;
  t.after(() => { globalThis.fetch = original; });
  globalThis.fetch = async (url, { body }) => {
    if (url === n.sequencer + "/submit") {
      assert.equal(body, actionJson(order));
      if (behavior === "refuse") return Response.json({ error: "no room left" }, { status: 403 });
      throw new TypeError("offline");
    }
    assert.equal(url, n.rpc);
    const { method, params } = JSON.parse(body);
    const ok = result => Response.json({ result });
    if (method === "getAccountInfo") {
      assert.equal(params[0], base58(n.vault));
      return ok({ value: { owner: base58(n.bridge), lamports: 1, data: [data.toString("base64"), "base64"] } });
    }
    if (method === "getLatestBlockhash") return ok({ value: { blockhash: base58(hex(key(9))) } });
    if (method === "sendTransaction") {
      sent.push(Buffer.from(params[0], "base64"));
      data.set(le(seq + BigInt(sent.length)), 312);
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
for (const behavior of ["down", "refuse", "race"]) test("signed V1 fallback on " + behavior, { skip: !process.env.WALLET_WASM }, async t => {
  const data = state(), sent = rpc(t, data, behavior);
  const core = await Core.load(await readFile(process.env.WALLET_WASM));
  core.open(key(5));
  const pins = { bridge: n.bridge, vault: n.vault }, account = core.call("account");
  const wallet = { account, core, network: async () => n, approve: async request => {
    const review = core.call({ review: { request, pins } });
    assert.equal(review.refused, null);
    assert.equal(review.blockhash, hex(key(9)));
    return core.call({ authorize: { request, pins, shown: review.shown, random: key(5) } });
  } };
  const result = await submitOrEnqueue(wallet, n, new Node(n.sequencer), order);
  const at = behavior === "race" ? seq + 1n : seq;
  const [inbox] = pda(Buffer.from("SSQINBOX"), vault, le(at));
  assert.deepEqual(result, { signature: "signature", inboxSeq: String(at), inbox: hex(inbox) });
  assert.equal(sent.length, behavior === "race" ? 2 : 1);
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
  assert.equal(env.length, 1992 + Buffer.byteLength(actionJson(order)));
  assert.equal(env.readBigUInt64LE(), 7n);
  assert.equal(hex(env.subarray(8, 40)), hex(hash(pk)));
  assert.equal(env.includes(Buffer.from("fission_order")), false);
  if (behavior === "race") assert.deepEqual(sent[0].subarray(331, -64), env);
  data[423] = 8;
  await assert.rejects(new CleanVault(wallet, n).force(key(17)), /window/);
  data[423] = 0;
  data[232] ^= 1;
  await assert.rejects(new CleanVault(wallet, n).force(key(17)), /epoch key/);
  assert.equal(sent.length, behavior === "race" ? 2 : 1);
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

test("one-time actions retain all chain values, path, deadline and 64-bit words", async () => {
  const { oneTimeAction } = await import("../src/custody.ts");
  const sig = Buffer.concat([le(3), le(4), Buffer.of(128, 0, 0, 0), bytes(4096, 17), Buffer.of(10, 0, 0, 0), bytes(320, 19)]);
  const trade = { ...order, signer_pubkey_hex: "", signature_hex: hex(sig) };
  assert.deepEqual(Buffer.from(oneTimeAction(trade)), Buffer.concat([
    Buffer.of(1, 1), key(255), Buffer.of(0), le(2n ** 57n + 5n), le(1), le(5000), le(39), sig,
  ]));
  // Paired with turn_sys_one_time_action_matches_wallet_words.
  assert.equal(hex(hash(oneTimeAction(trade))), "325f762a8f3c345fafae04bfae40ebcd4c845081a42419dd174ef6a9afa36f56");
  assert.equal(oneTimeAction(order), undefined);
  for (const i of [16, 4116]) {
    const bad = Buffer.from(sig);
    bad[i] ^= 1;
    assert.throws(() => oneTimeAction({ ...trade, signature_hex: hex(bad) }));
  }
  assert.throws(() => oneTimeAction({ ...trade, amount: 2 ** 60 }));
  assert.throws(() => oneTimeAction({ ...trade, signature_hex: hex(sig.subarray(1)) }));
  for (const deadline of [Buffer.alloc(0), le(seq)]) {
    const exit = { kind: "transfer_or_exit", salt: words(hex(key(1))), from: words(hex(key(2))),
      from_new_commitment: words(hex(key(3))), exit_recipient_hex: hex(key(4)), lamports: new U64(9),
      asset: 0, token_amount: 0, fee: 11, auth_hex: hex(Buffer.concat([sig, deadline])) };
    assert.deepEqual(Buffer.from(oneTimeAction(exit)), Buffer.concat([Buffer.of(1, deadline.length ? 3 : 2),
      key(1), key(2), key(3), key(4), le(9), le(0), le(0), le(11), sig, deadline]));
    assert.equal(hex(hash(oneTimeAction(exit))), deadline.length ?
      "70e5a1f31b45d5bb2b0628344a8884245be0a1d79ce9866892f7d50f65dac898" :
      "277d97ff215bb560b48eccf99e84abfde1a2842aab5c493aa5a5b24bf52bd84a");
    assert.equal(oneTimeAction({ ...exit, to: trade.owner_key }), undefined);
  }
});

test("offline fallback posts both encrypted parts before the one-time order capsule", { skip: !process.env.WALLET_WASM }, async t => {
  const data = state(), sent = rpc(t, data, "down");
  const core = await Core.load(await readFile(process.env.WALLET_WASM));
  core.open(key(5));
  const pins = { bridge: n.bridge, vault: n.vault };
  const wallet = { account: core.call("account"), core, network: async () => n, approve: async request => {
    const review = core.call({ review: { request, pins } });
    assert.equal(review.refused, null);
    return core.call({ authorize: { request, pins, shown: review.shown, random: key(5) } });
  } };
  const sig = Buffer.concat([le(3), le(4), Buffer.of(128, 0, 0, 0), bytes(4096, 17), Buffer.of(10, 0, 0, 0), bytes(320, 19)]);
  const trade = { ...order, signer_pubkey_hex: "", signature_hex: hex(sig) };
  const down = { submit: async () => { throw new Unanswered("offline"); } };
  const result = await submitOrEnqueue(wallet, n, down, trade);
  assert.deepEqual(result.parts.map(p => p.inboxSeq), [String(seq), String(seq + 1n)]);
  assert.equal(result.inboxSeq, String(seq + 2n));
  assert.deepEqual(sent.map(b => b.length - 331 - 64), [2328, 2328, 2089]);
  for (const b of sent.slice(0, 2)) assert.equal(b.subarray(331, 339).toString(), "SSQACTP1");
  assert.ok(sent.every(b => !b.includes(key(17))));
});

test("resuming a partial force reuses the sealed bytes and checks the last PDA on a retry", async t => {
  const data = state(), sent = rpc(t, data, "down");
  let seals = 0, approvals = 0;
  const wallet = { account: { publicKey: hex(key(8)) }, network: async () => n,
    core: { call(r) {
      if (r.vaultV3) return { inboxSeq: String(data.readBigUInt64LE(312)), epoch: "7", epochEncKeyHash: hex(hash(pk)) };
      if (r.sealL1) { seals++; return "ab".repeat(2328) + "cd".repeat(2328) + "ef".repeat(2089); }
      if (r.vaultTransaction) return "01" + "00".repeat(64);
      throw new Error("unexpected call");
    } }, approve: async ({ custody }) => {
      approvals++;
      if (approvals === 2) throw new Error("declined");
      assert.equal(custody.operation.force.envelope.slice(0, 2), ["ab", "", "cd", "ef"][approvals - 1]);
      return { signedTransaction: "01" + "11".repeat(64) };
    } };
  const client = new CleanVault(wallet, n);
  const bytes = new Uint8Array(4507);
  bytes.set([1, 1]);
  let interrupted;
  await assert.rejects(client.force(bytes), e => { interrupted = e; return e.confirmed?.length === 1; });
  assert.equal(sent.length, 1);
  t.mock.method(Solana.prototype, "send", async () => {
    data.set(le(seq + (approvals === 3 ? 2048n : 2049n)), 312);
    if (approvals === 4) throw new Error("Solana: competing entry");
    return "signature";
  });
  await assert.rejects(interrupted.resume(), /expired/);
  assert.equal(seals, 1);
  assert.equal(approvals, 4);
});
