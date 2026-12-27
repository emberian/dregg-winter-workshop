// SPDX-License-Identifier: AGPL-3.0-or-later
// What `src/evm_onboarding.ts` promises, checked: `node scripts/onboarding-check.mjs` (Node 23.6 or later reads the TypeScript as it is).
// `node scripts/onboarding-check.mjs --write` writes the bytes that the Rust test `evm_onboarding_vectors` is held to.
import { readFileSync, writeFileSync } from "node:fs";
import assert from "node:assert/strict";
import * as o from "../src/evm_onboarding.ts";
import { hex } from "../wallet-ext/src/wire.ts";

const AT = new URL("../../../panzk/crates/panzk-zkvm/tests/data/evm_onboarding.json", import.meta.url), of = (n, b) => new Uint8Array(n).fill(b);
const program = of(32, 0x11), escrow = { chainId: 1n, address: of(20, 0xe5), origin: of(32, 0x77) }, record = { ciphertext: of(1568, 0x99), body: of(40, 0xaa) };
const p = { origin: escrow.origin, maker: of(20, 0xa1), wei: 25_000_000_000_000_000n, scope: o.scope(program, of(32, 0x22), of(32, 0x33)), lamports: 500_005_000n, account: of(32, 0x44), back: of(32, 0x55),
  expiry: 1_800_000_000n, nullifier: of(32, 0x66), note: of(32, 0x88), memo: o.memoDigest(record.ciphertext, record.body) };

const made = { terms: o.terms(p), invoice: o.invoice(p), memo: p.memo, id: o.orderId(p), fundCall: o.fundCall(p), onchainOrder: o.onchainOrder(p), gaslessOrder: o.gaslessOrder(p, escrow), typedDigest: o.typedDigest(p, escrow) };
const text = JSON.stringify(Object.fromEntries(Object.entries(made).map(([k, v]) => [k, hex(v)])), null, 1) + "\n";
if (process.argv.includes("--write")) writeFileSync(AT, text);
assert.equal(readFileSync(AT, "utf8"), text, "the bytes that Rust is held to");

assert.deepEqual([made.terms.length, made.invoice.length, made.fundCall.length], [376, 130, 394]);
assert.deepEqual(o.read(made.terms, made.invoice, p.memo), p);
assert.deepEqual(o.readOnchain(made.onchainOrder), p);
assert.deepEqual(o.readGasless(made.gaslessOrder), { plan: p, escrow });
for (let i = 296; i < 376; i++) { const t = made.terms.slice(); t[i] ^= 1; assert.throws(() => o.read(t, made.invoice, p.memo), undefined, `byte ${i} of the terms`); }
for (let i = 0; i < 130; i++) { const v = made.invoice.slice(); v[i] ^= 1; assert.throws(() => o.read(made.terms, v, p.memo), undefined, `byte ${i} of the invoice`); }
for (const b of [made.onchainOrder, made.gaslessOrder]) { const more = Uint8Array.of(...b, 0), last = b.slice(); last[b.length - 1] = 1; for (const bad of [more, last]) for (const f of [o.readOnchain, o.readGasless]) assert.throws(() => f(bad)); }

// A record is this order's, of its kind and in its time.
const outcome = (kind, at, payee, id = made.id) => { const d = new Uint8Array(101); d.set(new TextEncoder().encode("JSP2REV1")); d.set(id, 8); d[40] = kind; new DataView(d.buffer).setBigUint64(41, at); d.fill(3, 49, 81); d.fill(payee, 81); return { owner: program, data: d }; };
assert.equal(o.record(p, program, null), null);
assert.equal(o.record(p, program, outcome(1, p.expiry, 4)).kind, "filled");
assert.equal(o.record(p, program, outcome(2, p.expiry + 1n, 0)).kind, "expired");
for (const bad of [outcome(1, p.expiry + 1n, 4), outcome(1, p.expiry, 0), outcome(2, p.expiry, 0), outcome(2, p.expiry + 1n, 4), outcome(3, 1n, 4), outcome(1, 1n, 4, of(32, 1)), { ...outcome(1, 1n, 4), owner: of(32, 9) }]) assert.throws(() => o.record(p, program, bad));

// The maker's wallet: one transaction, of the order's bytes and ether, on the escrow's chain and from the maker's address.
const asked = [], answers = { eth_requestAccounts: ["0x" + "A1".repeat(20)], eth_chainId: "0x1", eth_sendTransaction: "0x" + "cd".repeat(32) }, wallet = { request: async c => { asked.push(c); return answers[c.method]; } };
await o.fund(wallet, escrow, p);
assert.deepEqual(asked.at(-1), { method: "eth_sendTransaction", params: [{ from: "0x" + "a1".repeat(20), to: "0x" + "e5".repeat(20), value: "0x" + p.wei.toString(16), data: "0x" + hex(made.fundCall) }] });
assert.equal(asked.filter(c => c.method.startsWith("eth_send") || c.method.startsWith("eth_sign")).length, 1);
await assert.rejects(o.fund({ request: async c => c.method === "eth_requestAccounts" ? ["0x" + "bb".repeat(20)] : answers[c.method] }, escrow, p));
await assert.rejects(o.fund({ request: async c => c.method === "eth_chainId" ? "0x5" : answers[c.method] }, escrow, p));
await assert.rejects(o.fund(wallet, { ...escrow, address: of(20, 0) }, p), /escrow's address is zero/);
// offer() enforces the same escrow origin, non-zero address, chain and maker checks before requesting eth_signTypedData_v4.
const sigAnswers = { ...answers, eth_signTypedData_v4: "0x" + "12".repeat(65) };
const sigWallet = { request: async c => sigAnswers[c.method] };
assert.equal((await o.offer(sigWallet, escrow, p)).signature.length, 65);
await assert.rejects(o.offer(sigWallet, { ...escrow, origin: of(32, 0x88) }, p), /another escrow/);
await assert.rejects(o.offer(sigWallet, { ...escrow, address: of(20, 0) }, p), /escrow's address is zero/);
await assert.rejects(o.offer({ request: async c => c.method === "eth_requestAccounts" ? ["0x" + "bb".repeat(20)] : sigAnswers[c.method] }, escrow, p), /another address/);
await assert.rejects(o.offer({ request: async c => c.method === "eth_chainId" ? "0x5" : sigAnswers[c.method] }, escrow, p), /another chain/);

// From the draft to the note: the wallet pays into the note that the order names, and into no other.
const notes = (nullifier, lamports) => { const c = o.memoDigest(nullifier, new Uint8Array(40)); c[0] ^= Number(lamports & 0xffn); return { commitment: c, ...record }; };
const me = { account: async () => p.account, address: () => p.back, note: notes, shield: async (n, l) => { me.paid = l; me.of = n; } };
const plan = await o.draft(me, escrow, p, { maker: p.maker, wei: 1n, lamports: 7n, now: 100n, seconds: 60n });
assert.deepEqual([plan.lamports, plan.expiry], [7n + o.SHIELD_FEE, 160n]);
await assert.rejects(o.draft(me, escrow, p, { maker: p.maker, wei: 1n, lamports: 0n, now: 100n, seconds: 60n }), /nothing/);
await assert.rejects(o.draft(me, escrow, p, { maker: p.maker, wei: 1n, lamports: -100n, now: 100n, seconds: 60n }), /nothing/);
await o.finish(me, plan, o.record(plan, program, outcome(1, 160n, 4, o.orderId(plan))));
assert.deepEqual([me.paid, me.of], [7n, plan.nullifier]);
await assert.rejects(o.finish(me, { ...plan, lamports: o.SHIELD_FEE }, { kind: "filled" }), /shield fee/);
await assert.rejects(o.finish(me, plan, o.record(plan, program, outcome(2, 161n, 0, o.orderId(plan)))));
await assert.rejects(o.finish({ ...me, note: () => notes(p.nullifier, 9n) }, plan, { kind: "filled" }));
console.log("ok: orders for private notes");

// A positive epoch window, its gate and code identities are known before funding.
const { keccak_256 } = await import("@noble/hashes/sha3.js");
const { concat, unhex } = await import("../wallet-ext/src/wire.ts");
const gate = of(20, 0x33);
const chainWord = of(32, 0);
chainWord[31] = 1;
const origin = keccak_256(concat([new TextEncoder().encode("DRGXC/ORIGIN/v1"), chainWord, of(12, 0), gate]));
const codeHash = keccak_256(unhex("1234"));
const epoch = { gate, refundDelay: 3600n, expiresAt: p.expiry + 7200n, escrowCodeHash: codeHash, gateCodeHash: codeHash };
const timed = { ...escrow, origin, epoch };
const order = { ...p, origin };
const due = o.refundDeadline(timed, order);
assert.equal(due, p.expiry + 3600n);
assert.throws(() => o.refundDeadline(escrow, p));
assert.throws(() => o.refundDeadline(timed, { ...order, expiry: p.expiry + 3600n }));
const uint = n => n.toString(16).padStart(64, "0");
const windowAnswers = { ...answers, eth_getCode: "0x1234", eth_call: "0x" + uint(epoch.refundDelay) + uint(epoch.expiresAt),
  eth_getBlockByNumber: { timestamp: "0x" + due.toString(16) } };
const epochWallet = { request: async c => { asked.push(c); return windowAnswers[c.method]; } };
await o.fund(epochWallet, timed, order);
await assert.rejects(o.fund(epochWallet, { ...timed, epoch: { ...epoch, refundDelay: 1n } }, order));
await assert.rejects(o.refund(epochWallet, timed, order));
windowAnswers.eth_getBlockByNumber.timestamp = "0x" + (due + 1n).toString(16);
await o.refund(epochWallet, timed, order);
assert.equal(asked.at(-1).params[0].data, "0x590e1ae3" + hex(o.fundCall(order).slice(4)));
console.log("ok: epoch gate, settlement period and clock refund");
