// Receiver derives a synthetic public request independently of the Rust fixture.
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { keccak_256 } from "@noble/hashes/sha3.js";

const { chromium } = createRequire(import.meta.url)("playwright");
const dir = process.argv[2];
function word(n) {
  const data = Buffer.alloc(8);
  data.writeBigUInt64LE(BigInt(n));
  return data;
}
const hash = (...pieces) => Buffer.from(keccak_256(Buffer.concat(pieces)));
const sample = n => hash(Buffer.from("EXIT/KAT"), word(n));
const key = sample(1), salt = sample(2), scope = sample(3), asset = sample(4);
const amount = Buffer.concat([word(739), word(1)]);
const index = 0xe41b36c9;
const owner = hash(Buffer.from("EXIT/OWN"), key);
const note = hash(Buffer.from("EXIT/CMT"), asset, amount, owner, salt);
const nullifier = hash(Buffer.from("EXIT/NUL"), scope, key, note, word(index));
let root = note;
for (let i = 0; i < 16; i++) {
  const children = Array.from({length: 4}, (_, j) => sample(5 + 4*i + j));
  children[(index >>> (2*i)) & 3] = root;
  root = hash(...children);
}
const request = Buffer.concat([scope, root, nullifier, asset, amount, word(17), word(18), word(19)]);
assert.deepEqual(request, readFileSync(join(dir, "request")));
writeFileSync(join(dir, "browser", "request"), request, {flag: "wx"});
const browser = await chromium.launch({channel:process.env.CHROME_CHANNEL || "chrome"});
try {
  const page = await browser.newPage({offline:true});
  const result = await page.evaluate(async wasm => {
    const {instance} = await WebAssembly.instantiate(Uint8Array.fromBase64(wasm), {});
    const prover = instance.exports;
    const entropy = crypto.getRandomValues(new Uint8Array(32));
    new Uint8Array(prover.memory.buffer, prover.entropy_ptr(), 32).set(entropy);
    entropy.fill(0);
    const start = performance.now();
    const length = prover.issue();
    const ms = performance.now() - start;
    const proof = new Uint8Array(prover.memory.buffer, prover.proof_ptr(), length);
    return {ms, memory:prover.memory.buffer.byteLength, data:proof.toBase64()};
  }, readFileSync(join(dir, "exit.wasm")).toString("base64"));
  const proof = Buffer.from(result.data, "base64");
  assert.notDeepEqual(proof.subarray(0,32),readFileSync(join(dir,"proof")).subarray(0,32));
  writeFileSync(join(dir, "browser", "proof"), proof, {flag:"wx"});
  console.log("Chrome", proof.length, "bytes,", Math.round(result.ms), "ms,", result.memory, "bytes Wasm");
} finally {
  await browser.close();
}
