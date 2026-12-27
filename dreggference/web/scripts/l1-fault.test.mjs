// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { createPublicKey, sign, verify } from "node:crypto";
import { createServer } from "node:http";
import { test } from "node:test";
import { base58, damage, faultyL1, keyOf, parts, unbase58 } from "./l1-fault.mjs";

const payer = keyOf(Buffer.alloc(32, 7)), vault = Buffer.alloc(32, 9), other = Buffer.alloc(32, 5), keys = new Map([[payer.address, payer.key]]);
const u16 = n => { const b = Buffer.alloc(2); b.writeUInt16LE(n); return b; };
const make = (version, calls) => {
  const all = [unbase58(payer.address), vault, other], hash = Buffer.alloc(32, 3), of = p => all.findIndex(k => k.equals(p));
  if (version === 1) {
    const message = Buffer.concat([Buffer.from([0x81, 1, 0, 2]), Buffer.from([5, 0, 0, 0]), hash, Buffer.from([calls.length, 3]), ...all, Buffer.alloc(8),
      ...calls.map(c => Buffer.concat([Buffer.from([of(c.program), 1]), u16(c.data.length)])), ...calls.map(c => Buffer.concat([Buffer.from([0]), c.data]))]);
    return Buffer.concat([message, sign(null, message, payer.key)]);
  }
  const compact = n => n < 128 ? Buffer.from([n]) : Buffer.from([n & 127 | 128, n >> 7]);
  const message = Buffer.concat([Buffer.from(version === 0 ? [0x80, 1, 0, 2, 3] : [1, 0, 2, 3]), ...all, hash, compact(calls.length),
    ...calls.map(c => Buffer.concat([Buffer.from([of(c.program), 1, 0]), compact(c.data.length), c.data])), ...(version === 0 ? [Buffer.from([0])] : [])]);
  return Buffer.concat([Buffer.from([1]), sign(null, message, payer.key), message]);
};
const signed = tx => { const p = parts(tx); return verify(null, p.message, createPublicKey(payer.key), p.signatures[0]); };

for (const version of ["legacy", 0, 1]) test(`a piece of a proof in a ${version} transaction is damaged in one bit, and signed`, () => {
  const piece = Buffer.concat([Buffer.from([46]), Buffer.alloc(300, 0xaa)]), settle = Buffer.from([34, 1, 2, 3]);
  const tx = make(version, [{ program: vault, data: piece }, { program: vault, data: settle }]), was = Buffer.from(tx);
  assert.ok(signed(tx));
  assert.ok(damage(tx, base58(vault), keys));
  assert.ok(signed(tx), "the vault, and not Solana, has to refuse it");
  const [a, b] = [parts(was), parts(tx)];
  assert.equal(b.instructions[0].data.length, a.instructions[0].data.length);
  assert.deepEqual([...b.instructions[0].data].flatMap((x, i) => x === a.instructions[0].data[i] ? [] : [[i, x ^ a.instructions[0].data[i]]]), [[300, 1]]);
  assert.ok(b.instructions[1].data.equals(settle), "the settlement itself is not touched");
});
test("what has no piece of a proof, or another's signature, is left as it is", () => {
  for (const [program, data] of [[vault, Buffer.from([34, 1])], [other, Buffer.from([46, 1])]]) {
    const tx = make(1, [{ program, data }]), was = Buffer.from(tx);
    assert.equal(damage(tx, base58(vault), keys), false);
    assert.ok(tx.equals(was));
  }
  const tx = make(1, [{ program: vault, data: Buffer.from([46, 1]) }]), was = Buffer.from(tx);
  assert.equal(damage(tx, base58(vault), new Map()), false);
  assert.ok(tx.equals(was));
});
test("the pieces alone are kept back, and it is said only that they were sent; nothing is touched once it stops", async () => {
  const got = [], back = createServer(async (q, r) => { const c = []; for await (const x of q) c.push(x); got.push(JSON.parse(Buffer.concat(c))); r.end(JSON.stringify({ result: "there" })); });
  await new Promise(done => back.listen(0, "127.0.0.1", done));
  const seeds = [Buffer.alloc(32, 7)], front = await faultyL1({ port: 0, rpc: "http://127.0.0.1:" + back.address().port, program: base58(vault), seeds }), at = "http://127.0.0.1:" + front.address().port;
  const send = async tx => (await (await fetch(at, { method: "POST", body: JSON.stringify({ id: 1, method: "sendTransaction", params: [tx.toString("base64"), { encoding: "base64" }] }) })).json()).result;
  const piece = make(1, [{ program: vault, data: Buffer.from([46, 1]) }]), settle = make(1, [{ program: vault, data: Buffer.from([34, 1]) }]), named = tx => base58(parts(tx).signatures[0]);
  try {
    await fetch(at + "/fault/withhold", { method: "PUT" });
    assert.deepEqual([await send(piece), await send(settle)], [named(piece), "there"]);
    assert.deepEqual(got.map(c => c.params[0]), [settle.toString("base64")]);
    assert.equal((await (await fetch(at + "/fault")).json()).touched, 1);
    await fetch(at + "/fault", { method: "DELETE" });
    assert.equal(await send(piece), "there");
    assert.equal(got.at(-1).params[0], piece.toString("base64"));
  } finally { for (const s of [front, back]) { s.close(); s.closeAllConnections(); } }
});
