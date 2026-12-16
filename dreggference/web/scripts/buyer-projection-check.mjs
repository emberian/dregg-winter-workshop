// Synthetic key and stream with real Ed448 signatures. The ML-DSA section
// is opaque here. Its bytes are protected by the saved hash in the viewer.
import assert from "node:assert/strict";
import { ed448 } from "@noble/curves/ed448.js";
import { sha256 } from "@noble/hashes/sha2.js";
import { createServer } from "vite";

const web = await createServer({ server: { middlewareMode: true, hmr: false }, optimizeDeps: { noDiscovery: true } });
try {
  const { projectionObject } = await web.ssrLoadModule("/src/buyer/projection-object.ts");
  const { inspectProjection } = await web.ssrLoadModule("/src/buyer/session.ts");
  const { encodeObjects } = await web.ssrLoadModule("/src/image.ts");
  const key = ed448.utils.randomSecretKey();
  const pk = ed448.getPublicKey(key);
  const bytes = new Uint8Array(4450);
  const stream = bytes.subarray(315);
  const header = new DataView(stream.buffer, stream.byteOffset);
  const tagged = (tag, body) => Buffer.concat([Buffer.from(tag), body]);
  const hex = value => Buffer.from(value).toString("hex");
  const keys = {
    worker_ed448_pk: hex(pk), worker_mldsa44_hash: hex(sha256(stream.subarray(403, 403 + 1312))),
  };
  bytes.set(pk, 144);
  bytes.set(ed448.sign(tagged("DPW/RECEIPT/v1", bytes.subarray(0, 144)), key), 201);
  stream.set(pk, 32);
  header.setBigUint64(89, 1n, true);
  header.setUint32(101, 1, true);
  header.setBigUint64(105, 2n, true);
  header.setBigUint64(113, 12345n, true);
  stream.set(Buffer.from(keys.worker_mldsa44_hash, "hex"), 257);
  const digest = sha256(tagged("DRGCHN/SRCPT/v2", stream.subarray(0, 289)));
  stream.set(ed448.sign(tagged("DRGCHN/SATTS/v1", digest), key), 289);
  key.fill(0);
  const receipt = inspectProjection(bytes, "00".repeat(32), 2, keys);
  const original = projectionObject(receipt, keys, 2, "test/lease");
  assert.equal(original.fields.slot, 12345n);
  assert.equal(original.fields.queryRoot, receipt.queryRoot);
  const layout = original.layout();
  assert.equal(layout[0].start, 0);
  layout.forEach((part, i) => assert.equal(part.end, layout[i + 1]?.start ?? bytes.length));
  const check = item => item.actions[0].run();
  const saved = encodeObjects([original]);
  assert.equal(check(original).state, "accepted");
  for (const i of [10, 150, 250, 400, 436, 610, 1000, 4449]) {
    const copy = projectionObject({ ...receipt, bytes: bytes.slice() }, keys, 2, "test/lease");
    copy.bytes[i] ^= 1;
    assert.equal(check(copy).state, "rejected");
    if (i !== 4449) assert.throws(() => inspectProjection(copy.bytes, receipt.channel, 2, keys));
  }
  assert.equal(encodeObjects([original]), saved);
  console.log("Projection viewer, Ed448 replay, edits, saved hash and original preservation passed");
} finally {
  await web.close();
}
