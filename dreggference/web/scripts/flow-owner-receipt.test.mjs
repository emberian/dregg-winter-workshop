// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { test } from "node:test";
import { base58 } from "../wallet-ext/src/wire.ts";
import { checkCredit, settlementInstruction } from "./flow-owner-receipt.mjs";

const key = n => base58(Buffer.alloc(32, n).toString("hex"));
test("a custody settlement must be the successful finalized transaction for the pinned program, vault and proof outbox", () => {
  const pins = { vault: key(1), bridge: key(2), outbox: key(3) };
  const row = { confirmationStatus: "finalized", err: null, signature: base58("ab".repeat(64)), slot: 13 };
  const message = { accountKeys: [key(4), pins.vault, key(5), pins.outbox, key(0), pins.bridge],
    instructions: [{ programIdIndex: 5, accounts: [0, 1, 2, 3, 4, 1, 1], data: base58("03") }] };
  const tx = { transaction: { message, signatures: [row.signature] }, meta: { err: null }, slot: 13 };
  const check = (r, t) => assert.ok(settlementInstruction(r, t, pins));
  check(row, tx);
  for (const change of [{ confirmationStatus: "confirmed" }, { err: "failed" }, { signature: base58("ac".repeat(64)) }, { slot: 14 }]) {
    assert.throws(() => check({ ...row, ...change }, tx));
  }
  for (const mutate of [
    t => t.meta.err = "failed",
    t => t.transaction.message.instructions[0].data = base58("04"),
    t => t.transaction.message.instructions.push(message.instructions[0]),
    ...[1, 3, 5].map(i => t => t.transaction.message.accountKeys[i] = key(6)),
  ]) {
    const t = structuredClone(tx);
    mutate(t);
    assert.throws(() => check(row, t));
  }
});

test("neither a pending entitlement nor another payment or state can stand for this swap", () => {
  const order = { payout: { commitment: "escrow" }, change: { commitment: "change" } };
  const pair = { budget: 90000n, money: { commitment: "refund", amount: "4", spent: false },
    goods: { commitment: "goods", amount: "512", spent: false } };
  const good = { state: "credited", intent: "escrow", asset: "7", fee: "35000", debit: "90003",
    change: { commitment: "change", amount: "3", spent: false }, money: pair.money, goods: pair.goods,
    root: "root", certifiedNext: "11", consumed: "5", settlements: "6" };
  const check = credit => checkCredit(credit, order, pair, { of: { asset: "7" }, batches: "11" }, { postState: "root", inbox: "5" }, { batchSeq: "6" });
  check(good);
  for (const change of [{ state: "entitled" }, { intent: "another" }, { asset: "8" }, { fee: "0" }, { debit: "90004" },
    { money: pair.goods }, { goods: { ...pair.goods, amount: "511" } }, { change: { ...good.change, spent: true } },
    { root: "other" }, { settlements: "11" }, { certifiedNext: "6" }, { consumed: "6" }]) {
    assert.throws(() => check({ ...good, ...change }));
  }
});
