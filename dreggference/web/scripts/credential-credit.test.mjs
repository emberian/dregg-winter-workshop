// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import test from "node:test";
import { base58 } from "./l1-fault.mjs";
import { checkDeposit, creditIn } from "./credential-credit.mjs";

test("the faucet must actually send a vault deposit to the right account for the expected amount", () => {
  const bridge = Buffer.alloc(32, 1), vault = Buffer.alloc(32, 2), owner = Buffer.alloc(32, 3);
  const net = { bridge: bridge.toString("hex"), vault: vault.toString("hex") }, to = owner.toString("hex");
  const data = Buffer.alloc(91);
  data[0] = 33;
  data.writeBigUInt64LE(9007199254740993n, 1);
  owner.copy(data, 9);
  const amount = data.readBigUInt64LE(1);
  const ix = { programIdIndex: 0, accounts: [2, 1, 3, 4], data: base58(data) };
  const tx = { meta: { err: null }, transaction: { signatures: ["sig"], message: {
    accountKeys: [base58(bridge), base58(vault), base58(owner)], instructions: [ix],
  } } };
  checkDeposit(tx, net, "sig", to, amount);
  for (const change of [t => t.meta.err = {}, t => t.transaction.signatures[0] = "other",
    t => t.transaction.message.instructions[0].accounts[1] = 2,
    t => t.transaction.message.instructions[0].programIdIndex = 2,
    t => t.transaction.message.instructions.push(ix)]) {
    const wrong = structuredClone(tx);
    change(wrong);
    assert.throws(() => checkDeposit(wrong, net, "sig", to, amount));
  }
  assert.throws(() => checkDeposit(tx, net, "sig", to, amount - 1n));
  assert.throws(() => checkDeposit(tx, net, "sig", net.vault, amount));
  const credit = { is: "deposit", lamports: amount, to };
  const other = [{ ...credit, to: net.vault }, { ...credit, lamports: amount - 1n }, { ...credit, is: "returned" }];
  assert.equal(creditIn([{ items: other }], to, amount), 0);
  assert.equal(creditIn([{ items: [credit, ...other] }], to, amount), 1);
  assert.equal(creditIn([{ items: [credit] }, { items: [credit] }], to, amount), 2);
});
