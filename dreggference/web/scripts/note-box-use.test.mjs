// SPDX-License-Identifier: AGPL-3.0-or-later
// Public linkage and wallet dispatch controls only. The browser walk supplies the verified headers,
// synchronized private balances, real spend bytes and finalized vault.
import assert from "node:assert/strict";
import test from "node:test";
import { Wallet } from "../wallet-ext/src/wallet.ts";
import { approved, createWallet } from "../wallet-ext/src/provider.ts";
import { backupOf } from "../wallet-ext/src/vault.ts";
import { checkPool, checkRenewal, root } from "./note-box-use.mjs";
import { compressStep, stepChain, stepWord } from "../wallet-ext/src/polytope.ts";
import { hex, unhex } from "../wallet-ext/src/wire.ts";

const word = n => n.toString(16).padStart(2, "0").repeat(32);
const [account, under, cm, first, second, paid, change, pad] = Array.from({ length: 8 }, (_, i) => word(i + 1));
const salt = stepWord(1n, Buffer.from("ssq-renw").readBigUInt64LE());
const tx = hex(stepChain(compressStep(salt, stepWord()), unhex(account)));
const pool = { under, nonce: "1", lamports: "2000001", tokens: "0" };
const record = (commitment, leafIndex) => ({ commitment, leafIndex, body: "ab".repeat(40), sealed: null });
const before = { head: { postState: word(10) }, pool, of: { account, leaves: [cm], spent: [], records: [record(cm, "0")] } };
const after = {
  head: { prevState: before.head.postState }, pool: { ...pool, nonce: "2" },
  of: { account, leaves: [cm, paid, change, pad], spent: [first, second], records: [record(cm, "0"), record(paid, "1"), record(change, "2")] },
  tape: [{ digest: tx, salt: hex(salt), items: [
    { is: "leg", account, key: under, nonce: 1n, signed: false, lamports: 0n, asset: "0", amount: 0n },
    { is: "fee", lamports: 0n },
  ] }],
};
const body = { spend: root([cm]) + first + second + paid + change + pad + "534c414200", kept: record(paid, "0"), rest: record(change, "0") };

test("the renewal links the signed input root, both consumed nullifiers and the exact outputs", () => {
  assert.deepEqual(checkRenewal(before, after, body), { tx, paid, change });
  for (const mutate of [
    x => x.head.prevState = word(11), x => x.pool.nonce = "3", x => x.pool.under = word(13),
    x => x.pool.lamports = "2000000", x => x.tape.push(x.tape[0]), x => x.tape[0].salt = word(9),
    x => x.tape[0].items[0].account = word(11), x => x.tape[0].items[1].lamports = 1n,
    x => x.of.spent.pop(), x => x.of.spent.push(first), x => x.of.spent[0] = word(12),
    x => x.of.leaves[2] = word(8), x => x.of.records[1].body = "ac".repeat(40),
    x => x.of.records[2].leafIndex = "1", x => x.of.records.push(x.of.records[0]),
  ]) {
    const changed = structuredClone(after);
    mutate(changed);
    assert.throws(() => checkRenewal(before, changed, body), assert.AssertionError, String(mutate));
  }
  for (const spend of [body.spend.slice(0, 384), word(19) + body.spend.slice(64), body.spend.replace(first, second)]) {
    assert.throws(() => checkRenewal(before, after, { ...body, spend }), assert.AssertionError);
  }
  assert.throws(() => root([cm, cm, change, pad]), assert.AssertionError);
});

test("a proof network alone does not establish support for ordinary payments", () => {
  const exit = { legs: true, key: "79950138635919513c656faa470b91ff52be1c9fdeba1b11b9b7acd1fb142ec9" };
  const of = { account, l1Proved: true, proofMode: "l1_proof", exit };
  for (const patch of [{ exit: { ...exit, key: word(17) } }, { exit: { ...exit, legs: false } },
    { exit: null }, { proofMode: "circuit_checked" }, { l1Proved: false }]) {
    const state = { l1Proved: true, batches: "7", of: { ...of, ...patch } };
    assert.throws(() => checkPool(null, { settledBy: "proof" }, account, state, { batches: 7 }), /ordinary note spend/);
  }
});

test("a shielded payment asks for the exact review before the wallet authorizes a proof", async () => {
  const store = new Map(), calls = [];
  const direct = { asset: "0", to: "12".repeat(1584), lamports: "750000", avoid: [] };
  let expected;
  const core = {
    open() {},
    call(r) {
      if (r === "account") return { address: "local", publicKey: word(41) };
      if (r.review) {
        assert.deepEqual(r.review.request, expected);
        return { shown: "the review", refused: null };
      }
      assert.deepEqual(r.authorize.request, expected);
      assert.equal(r.authorize.shown, "the review");
      calls.push("authorize");
      return {};
    },
    takeJob: () => new Uint8Array([1]),
  };
  const answers = [];
  const wallet = new Wallet(core, { get: async k => store.get(k), set: async (k, v) => store.set(k, v) },
    async (kind, details) => {
      if (kind === "permission") return true;
      assert.equal(kind, "intent");
      assert.equal(details.paysNotes, true);
      assert.equal(details.proves, true);
      calls.push("review");
      return answers.shift();
    },
    async () => { calls.push("prove"); return new Uint8Array([2]); });
  await wallet.create(await backupOf(new Uint8Array(32).fill(7)), "a local test wallet");
  const local = "http://localhost:8080";
  const portal = createWallet({ request: r => wallet.serve(local, r) });
  await portal.features["standard:connect"].connect();
  for (const payment of [direct, { ...direct, name: "alice" }]) {
    expected = { shieldedPay: payment };
    for (const sign of [() => approved(portal, expected), () => wallet.approve(expected)]) {
      calls.length = 0;
      answers.push(undefined, "different", "the review");
      await assert.rejects(sign(), /declined/);
      await assert.rejects(sign(), /declined/);
      assert.deepEqual(calls, ["review", "review"]);
      assert.equal((await sign()).spend, "02");
      assert.deepEqual(calls, ["review", "review", "review", "authorize", "prove"]);
    }
  }
});
