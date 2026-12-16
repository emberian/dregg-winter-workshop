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
const key = sample(1), salt = sample(2);
const vault = Buffer.from("5fbdb2315678afecb367f032d93f642f64180aa3", "hex");
const scope = hash(Buffer.from("EXIT/EVM"), word(31337), vault);
const asset = Buffer.alloc(32);
const amount = Buffer.concat([word(739), word(0)]);
const index = 5;
const owner = hash(Buffer.from("EXIT/OWN"), key);
const commitment = (value, noteSalt) => hash(Buffer.from("EXIT/CMT"), asset, value, owner, noteSalt);
const note = commitment(amount, salt);
const nullifier = hash(Buffer.from("EXIT/NUL"), scope, key, note, word(index));
const priorSalts = Array.from({length: 5}, (_, i) => sample(5 + i));
const priorLeaves = priorSalts.map(noteSalt => commitment(Buffer.concat([word(1), word(0)]), noteSalt));
writeFileSync(join(dir, "browser", "deposits.bin"),
  Buffer.concat([...priorSalts, salt].flatMap(noteSalt => [owner, noteSalt])), {flag:"wx"});
let root = note, empty = Buffer.alloc(32);
for (let i = 0; i < 16; i++) {
  const children = i === 0 ? [priorLeaves[4], root, empty, empty]
    : i === 1 ? [hash(...priorLeaves.slice(0,4)), root, empty, empty]
    : [root, empty, empty, empty];
  root = hash(...children);
  empty = hash(empty, empty, empty, empty);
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
    const call = new Uint8Array(prover.memory.buffer, prover.call_ptr(), prover.call_size());
    return {ms, memory:prover.memory.buffer.byteLength, data:proof.toBase64(), call:call.toBase64()};
  }, readFileSync(join(dir, "exit.wasm")).toString("base64"));
  const proof = Buffer.from(result.data, "base64");
  assert.notDeepEqual(proof.subarray(0,32),readFileSync(join(dir,"proof")).subarray(0,32));
  writeFileSync(join(dir, "browser", "proof"), proof, {flag:"wx"});
  const call = Buffer.from(result.call, "base64");
  assert.deepEqual(call.subarray(0, request.length), request);
  writeFileSync(join(dir, "browser", "calldata.bin"), call, {flag:"wx"});
  console.log("Chrome", proof.length, "bytes,", Math.round(result.ms), "ms,", result.memory, "bytes Wasm");
} finally {
  await browser.close();
}
