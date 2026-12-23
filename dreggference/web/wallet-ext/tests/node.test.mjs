// SPDX-License-Identifier: AGPL-3.0-or-later
// Numbers, addresses and pins as the wallet hands them to a node. `node --test wallet-ext/tests/`
import assert from "node:assert/strict";
import { test } from "node:test";
import { U64, actionJson, baseUrl, words } from "../src/node.ts";
import { readNetwork } from "../src/wallet.ts";
import { address32 } from "../src/wire.ts";

test("an action keeps every digit of its numbers", () => {
  const key = "ffffffffffffffff" + "0100000000000000" + "00".repeat(15) + "80";
  assert.equal(actionJson({ kind: "x", key: words(key), to: null, sell: false, amount: new U64((1n << 64n) - 1n) }),
    '{"kind":"x","key":[18446744073709551615,1,0,9223372036854775808],"to":null,"sell":false,"amount":18446744073709551615}');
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
  assert.deepEqual(readNetwork({ ...old, solana: h(50), programs: [h(32)], more: 1 }), { ...old, solana: h(50), programs: [h(32)] });
  for (const bad of [{ programs: [h(32)] }, { solana: h(50), programs: [h(31)] }, { solana: h(32) }, { solana: h(50), programs: {} }]) assert.throws(() => readNetwork({ ...old, ...bad }));
});
