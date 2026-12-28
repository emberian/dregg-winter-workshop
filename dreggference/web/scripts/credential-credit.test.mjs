// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import test from "node:test";
import { base58 } from "./l1-fault.mjs";
import { pda } from "./queue-junk.mjs";
import { checkDeposit, checkCredit, claimDesk, creditIn } from "./credential-credit.mjs";

test("the faucet must actually send a vault deposit to the right account for the expected amount", () => {
  const bridge = Buffer.alloc(32, 1), vault = Buffer.alloc(32, 2), owner = Buffer.alloc(32, 3);
  const net = { bridge: bridge.toString("hex"), vault: vault.toString("hex") }, to = owner.toString("hex");
  const data = Buffer.alloc(91);
  data[0] = 33;
  data.writeBigUInt64LE(9007199254740993n, 1);
  owner.copy(data, 9);
  const amount = data.readBigUInt64LE(1);
  owner.copy(data, 59);
  const ix = { programIdIndex: 2, accounts: [0, 1, 3, 4], data: base58(data) };
  const record = base58(pda(bridge, Buffer.from("SSQDEPST"), vault, Buffer.from("0900000000000000", "hex")));
  const tx = { meta: { err: null, preBalances: [0, 1n], postBalances: [0, 1n + amount] }, transaction: { signatures: ["sig"], message: {
    accountKeys: [base58(owner), base58(vault), base58(bridge), record, "1".repeat(32)], instructions: [ix],
  } } };
  assert.equal(checkDeposit(tx, net, "sig", to, amount), record);
  for (const change of [t => t.meta.err = {}, t => t.transaction.signatures[0] = "other",
    t => t.transaction.message.instructions[0].accounts[1] = 2,
    t => t.transaction.message.instructions[0].programIdIndex = 0,
    t => t.meta.postBalances[1]--,
    t => t.transaction.message.instructions[0].accounts[0] = 1,
    t => t.transaction.message.instructions[0].accounts[3] = 2,
    t => t.transaction.message.accountKeys[0] = base58(vault),
    t => t.transaction.message.instructions.push(ix)]) {
    const wrong = structuredClone(tx);
    change(wrong);
    assert.throws(() => checkDeposit(wrong, net, "sig", to, amount));
  }
  assert.throws(() => checkDeposit(tx, net, "sig", to, amount - 1n));
  assert.throws(() => checkDeposit(tx, net, "sig", net.vault, amount));
  const credit = { is: "deposit", lamports: amount, to };
  const match = (a, b, items) => checkCredit(net, record, { inbox: a }, { inbox: b }, [{ items }], to, amount);
  assert.equal(match(9, 10, [credit]), 9n);
  for (const is of ["arrival", "returned", "call", "tokens", "brought"])
    assert.equal(match(8, 10, [{ is }, credit]), 9n);
  assert.throws(() => match(8, 10, [credit, { is: "arrival" }]), /another Solana deposit/);
  assert.throws(() => match(9, 11, [credit]), /unaccounted/);
  assert.throws(() => match(9, 11, [credit, credit]), /one matching/);
  const other = [{ ...credit, to: net.vault }, { ...credit, lamports: amount - 1n }, { ...credit, is: "returned" }];
  assert.equal(creditIn([{ items: other }], to, amount), 0);
  assert.equal(creditIn([{ items: [credit, ...other] }], to, amount), 1);
  assert.equal(creditIn([{ items: [credit] }, { items: [credit] }], to, amount), 2);
});

test("only the local harness asks its own matched light client about a tag", async t => {
  const net = { vault: "a".repeat(64), bridge: "b".repeat(64), anchor: "c".repeat(192) };
  const front = "http://localhost:25890/node";
  let other = net, reads = 0;
  t.mock.method(globalThis, "fetch", async (url, options) => {
    reads++;
    assert.equal(url, "http://127.0.0.1:25802/network");
    assert.equal(options.redirect, "error");
    return Response.json({ ok: other });
  });
  assert.equal(await claimDesk("https://example.invalid/node", net, undefined, ""), undefined);
  await assert.rejects(claimDesk("https://example.invalid/node", net, undefined, "25800"));
  await assert.rejects(claimDesk(front, net, undefined, "25801"));
  assert.equal(await claimDesk("http://127.0.0.1:25802", net, undefined, ""), "http://127.0.0.1:25802");
  await assert.rejects(claimDesk(front, net, "http://127.0.0.1:25802@example.invalid", ""));
  await assert.rejects(claimDesk("https://example.invalid/node", net, "http://127.0.0.1:25802", ""));
  assert.equal(reads, 0);
  assert.equal(await claimDesk(front, net, "http://127.0.0.1:25802", ""), "http://127.0.0.1:25802");
  assert.equal(await claimDesk(front, net, undefined, "25800"), "http://127.0.0.1:25802");
  for (const key of ["anchor", "bridge", "vault"]) {
    other = { ...net, [key]: "d".repeat(64) };
    await assert.rejects(claimDesk(front, net, undefined, "25800"), /different credential network/);
  }
});
