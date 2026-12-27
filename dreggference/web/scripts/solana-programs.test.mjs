// SPDX-License-Identifier: AGPL-3.0-or-later
// What the page makes of a call of a program on the ledger, held against bytes that another implementation of the same rules made.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { addressOf, callMessage, programPrice, readAccounts, readData } from "../wallet-ext/src/programs.ts";
import { hex, unhex } from "../wallet-ext/src/wire.ts";

const v = JSON.parse(readFileSync(new URL("../wallet-ext/fixtures/program-call.json", import.meta.url), "utf8"));

test("a call's message is the ledger's", () => {
  assert.equal(hex(callMessage(v.chain, unhex(v.nonce), v.payer, v.program, v.accounts, unhex(v.data))), v.message);
});

test("accounts are read in the instruction's order", () => {
  const me = "07".repeat(32), other = "09".repeat(32);
  assert.deepEqual(readAccounts(`${other}:w\npayer:ws\nsystem`, me), [
    { address: other, signer: false, writable: true }, { address: me, signer: true, writable: true }, { address: "00".repeat(32), signer: false, writable: false },
  ]);
  assert.throws(() => readAccounts(`${other}:s`, me), /Only your own address signs/);
  assert.throws(() => readAccounts("payer:x", me), /after the address/);
  assert.equal(addressOf("11111111111111111111111111111111"), "00".repeat(32));
});

test("data is hex or text", () => {
  assert.equal(hex(readData("0x04 05")), "0405");
  assert.equal(hex(readData('"counter"')), "636f756e746572");
  assert.equal(readData("").length, 0);
  assert.throws(() => readData("040"), /whole bytes/);
});

test("the price is the ledger's", () => assert.equal(programPrice(1000), 1128n * 6960n));
