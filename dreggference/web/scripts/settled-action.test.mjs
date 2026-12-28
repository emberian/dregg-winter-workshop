// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import test from "node:test";
import { steps } from "../src/batch.ts";
import { checkDirectDigest, signedAction, treasuryTransfers } from "./settled-action.mjs";

function update(tag, nonce, skip, far) {
  // Twenty header words, four tag words and 36 words of leg or upgrade.
  const end = 20 + 4 + 36, tape = Buffer.alloc((end + 4) * 8);
  tape.writeBigUInt64LE(tag, 20 * 8);
  tape.writeBigUInt64LE(nonce, (24 + 9) * 8);
  tape.writeBigUInt64LE((far << 11n) | (skip << 1n) | 1n, (24 + 31) * 8);
  tape.writeBigUInt64LE(3n, end * 8);
  return steps(tape.toString("hex"), () => "")[0].items[0];
}

test("the expiry of a leg adds no nonces, including at the end of a key generation", () => {
  for (const lifetime of [0n, 20n, 64n, (1n << 53n) - 1n]) {
    assert.equal(update(8n, 1020n, 3n, lifetime).nonce, 1023n);
    assert.equal(update(8n, 1024n, 0n, lifetime).nonce, 1024n);
  }
  assert.throws(() => update(8n, 1023n, 1n, 0n), /generation/);
  assert.equal(update(11n, 100n, 2n, 0n).nonce, 102n);
  assert.throws(() => update(11n, 100n, 2n, 1n), /generation/);
});

test("read the wire nonce and all four owner words losslessly, refusing a truncated signature", () => {
  const signature = Buffer.alloc(24 + 32 * (128 + 10));
  signature.writeBigUInt64LE(55n);
  signature.writeUInt32LE(128, 16);
  signature.writeUInt32LE(10, 20 + 128 * 32);
  const read = bytes => signedAction({ request: () => ({
    postData: () => '{"owner_key":[18446744073709551615,1,0,0],"signature_hex":"' + bytes.toString("hex") + '"}',
  }) });
  const { owner, nonce } = read(signature);
  assert.equal(owner, "ff".repeat(8) + "01" + "00".repeat(23));
  assert.equal(nonce, 55n);
  assert.throws(() => read(signature.subarray(0, -1)));
});

test("treasury receipts require the signed counterparty in the same zero-fee transaction", () => {
  const leg = { is: "leg", asset: "0", amount: 0n };
  const treasury = { ...leg, account: "floor", nonce: 1n, lamports: -9000n, signed: false };
  const finder = { ...leg, account: "finder", nonce: 0n, lamports: 9000n, signed: true };
  const fee = { is: "fee", lamports: 0n };
  const tx = (...items) => ({ digest: "tx", items });
  const read = (...items) => treasuryTransfers([tx(...items)], "floor");
  const paid = [{ nonce: 1n, account: "finder", lamports: 9000n, tx: "tx" }];
  assert.deepEqual(read(treasury, finder, fee), paid);
  assert.deepEqual(read(finder, treasury, fee), paid);
  assert.deepEqual(read(finder, fee), []);
  assert.throws(() => treasuryTransfers([tx(treasury, fee), tx(finder, fee)], "floor"));
  for (const change of [{ signed: false }, { lamports: 9001n }, { asset: "1" }, { amount: 1n }, { account: "floor" }])
    assert.throws(() => read(treasury, { ...finder, ...change }, fee));
  assert.throws(() => read({ ...treasury, signed: true }, finder, fee));
  assert.throws(() => read(treasury, finder, { ...fee, lamports: 1n }));
  assert.throws(() => read(treasury, finder, finder, fee));
});

test("each direct receipt must match Solana's retained digest at its own sequence", () => {
  const raw = Buffer.from("vault"), seq = "9007199254740993", digest = "ab".repeat(32);
  const checker = { call({ settledDigest }, vault) {
    assert.equal(vault, raw);
    return settledDigest.seq === seq ? digest : null;
  } };
  checkDirectDigest(checker, raw, { seq, digest });
  assert.throws(() => checkDirectDigest(checker, raw, { seq, digest: "cd".repeat(32) }), /another header/);
  assert.throws(() => checkDirectDigest(checker, raw, { seq: "9007199254740992", digest }), /no retained settlement/);
});
