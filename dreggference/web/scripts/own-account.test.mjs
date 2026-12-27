// SPDX-License-Identifier: AGPL-3.0-or-later
// What a stranger met on 2026-12-27: an old account called new after a reload, a balance that cannot be withdrawn whole, a swap told in raw units.
import assert from "node:assert/strict";
import test from "node:test";
import { plainly } from "../src/format.ts";
import { PAYMENT_FEE, addressGate, mostOut } from "../src/lib/own_account.ts";
import { settledSwap } from "../wallet-ext/src/ledger.ts";

const storage = () => { const m = new Map(); return { getItem: k => m.get(k) ?? null, setItem: (k, v) => { m.set(k, v); } }; };
const V = { vault: "v", instance: "i" };
const vaultAt = settled => seq => ({ done: settled > seq, seconds: settled > seq ? 0 : 10 });

test("an address that was settled once stays given out after a reload into an unsettled batch", () => {
  const kept = storage();
  assert.equal(addressGate(kept, V, "a", 97, vaultAt(97)).done, false);
  assert.equal(addressGate(kept, V, "a", 97, vaultAt(98)).done, true);
  // The reload reads the account at the newest batch, which Solana has not settled.
  assert.equal(addressGate(kept, V, "a", 107, vaultAt(106)).done, true);
  // Another wallet and another vault are not that account.
  assert.equal(addressGate(kept, V, "b", 107, vaultAt(106)).done, false);
  assert.equal(addressGate(kept, { ...V, vault: "w" }, "a", 107, vaultAt(106)).done, false);
  assert.equal(addressGate(kept, V, "b", undefined, vaultAt(200)).done, false);
  assert.equal(addressGate(kept, { ...V, instance: "j" }, "a", 107, vaultAt(106)).done, false);
  assert.equal(addressGate(kept, undefined, "a", 1, vaultAt(200)).done, false);
});

test("a browser that keeps nothing still learns that the address is settled", () => {
  const none = { getItem() { throw new Error("denied"); }, setItem() { throw new Error("full"); } };
  assert.equal(addressGate(none, V, "a", 97, vaultAt(98)).done, true);
  assert.equal(addressGate(none, V, "a", 97, vaultAt(97)).done, false);
});

test("what can be withdrawn leaves the fee, and never less than nothing", () => {
  assert.equal(mostOut(139_940_017n), 139_935_017n);
  assert.equal(mostOut(PAYMENT_FEE), 0n);
  assert.equal(mostOut(0n), 0n);
});

test("a settled swap is told in SOL and in the token, with what came back", () => {
  const buy = plainly(settledSwap(false, "7777", 50_000_000n, 10_485_760n, 26_007_680n), "7777");
  assert.match(buy, /^You got 10\.48576 tUSD for 0\.02399232 SOL\. 0\.02600768 SOL were not traded/);
  const sell = plainly(settledSwap(true, "7777", 10_485_760n, 12_027_400n, 7_331_840n), "7777");
  assert.match(sell, /^You got 0\.0120274 SOL for 3\.15392 tUSD\. 7\.33184 tUSD were not traded/);
  assert.doesNotMatch(plainly(settledSwap(true, "7777", 1_048_576n, 4_000_000n, 0n), "7777"), /came back/);
  assert.match(plainly(settledSwap(false, "7777", 5n, 0n, 5n), "7777"), /^Nothing was traded/);
});
