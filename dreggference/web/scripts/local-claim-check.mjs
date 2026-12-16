// Run after build-explorer.sh, passing individual market-node claim files.
// No directory scanning, transaction lookup or serialization of private data.
import assert from "node:assert/strict";
import { readFileSync, statSync } from "node:fs";
import { gunzipSync } from "node:zlib";
import { keccak_256 } from "@noble/hashes/sha3.js";

const files = process.argv.slice(2);
assert(files.length, "Pass one or more claim.bin or timeout-claim.bin files");
const read = path => readFileSync(new URL(path, import.meta.url));
const wasm = read("../public/dregg_explorer.wasm");
const circuit = gunzipSync(read("../../crates/dreggference-wire/artifacts/pool5_payword_d12_s16.wprg.gz"));
const vk = Buffer.alloc(circuit.length + 8);
vk.writeUInt32LE(circuit.length);
circuit.copy(vk, 4);
const { instance: { exports: api } } = await WebAssembly.instantiate(wasm);
function put(...parts) {
  const bytes = Buffer.concat(parts);
  const ptr = api.reserve(bytes.length);
  assert(ptr);
  new Uint8Array(api.memory.buffer, ptr, bytes.length).set(bytes);
}
function verify(b, key = vk) {
  put(b, key);
  return api.verify_market_claim(b.length);
}
function flip(bytes, offset) {
  const copy = Buffer.from(bytes);
  copy[offset] ^= 1;
  return copy;
}
for (const path of files) {
  assert(statSync(path).size <= 655360 + 4559);
  const b = readFileSync(path);
  assert.equal(verify(b), 0);
  const end = 279 + b.readUInt32LE(275);
  for (const offset of [0, 64, 96, 168, 176, 208, 240, 272, 274, 275, end, b.length-1]) {
    assert(verify(flip(b, offset)) < 0, "Accepted changed claim framing or delivery");
  }
  assert(verify(flip(b, 400)) > 0, "Changed proof must reach and fail the verifier");
  assert.equal(verify(b, flip(vk, 80)), -5);
  const oversized = Buffer.from(b);
  oversized.writeUInt32LE(0xffffffff, 275);
  assert.equal(verify(oversized), -1);
  assert(verify(b.subarray(0, -1)) < 0);
  assert(verify(Buffer.concat([b, Buffer.alloc(1)])) < 0);
  // Even a self-consistent new statement must not inherit the old proof.
  const other = flip(b, 0);
  const io = Buffer.alloc(262);
  io[0] = 26;
  for (let i = 0; i < 26; i++) {
    io[2 + i * 10] = i;
    other.copy(io, 4 + i * 10, i * 8, i * 8 + 8);
  }
  other.set(keccak_256(Buffer.concat([Buffer.from([1, 0]), keccak_256(io)])), 240);
  assert(verify(other) > 0, "Proof did not bind the supplied statement");
  // Native whole-payload key digest must still fail the SBF entry point.
  put(Buffer.from("PQVERF02"), b.subarray(208, 275), Buffer.alloc(1), b.subarray(275, 279), vk, b.subarray(279, end));
  assert.equal(api.verify(), -3);
  console.log("Verified local D12", b[168] ? "timeout" : "payment", b.length - end === 2130 ? "single" : "paired");
}
