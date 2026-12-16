// Offline browser, a fresh synthetic owner, and a public path built from
// the Funded logs. The local Python driver alone can talk to Anvil.
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { createInterface } from "node:readline";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { keccak_256 } from "@noble/hashes/sha3.js";

const { chromium } = createRequire(import.meta.url)("playwright");
const [file, dir] = process.argv.slice(2);
const input = createInterface({input:process.stdin});
const browser = await chromium.launch({channel:process.env.CHROME_CHANNEL || "chrome"});
const hash = (...parts) => Buffer.from(keccak_256(Buffer.concat(parts)));
const hex = s => Buffer.from(s.slice(2),"hex");
try {
  const page = await browser.newPage({offline:true});
  const owner = await page.evaluate(async encoded => {
    const {instance} = await WebAssembly.instantiate(Uint8Array.fromBase64(encoded), {});
    const wallet = window.wallet = instance.exports;
    crypto.getRandomValues(new Uint8Array(wallet.memory.buffer, wallet.entropy_ptr(), 32));
    wallet.new_owner();
    return new Uint8Array(wallet.memory.buffer, wallet.input_ptr(), 32).toHex();
  },readFileSync(file).toString("base64"));
  console.log(JSON.stringify({owner}));
  for await (const line of input) {
    const {leaves, salt, amount, destination, vault, root} = JSON.parse(line);
    const value = Buffer.alloc(16);
    value.writeBigUInt64LE(BigInt(amount));
    const asset = Buffer.alloc(32);
    const commitment = hash(Buffer.from("EXIT/CMT"), asset, value, Buffer.from(owner,"hex"), hex(salt));
    let layer = leaves.map(hex);
    const index = layer.findIndex(leaf => leaf.equals(commitment));
    assert.ok(index >= 0);
    const path = [];
    let position = index, empty = Buffer.alloc(32);
    for (let level = 0; level < 16; level++) {
      while (layer.length % 4) layer.push(empty);
      const next = [];
      for (let i=0; i<layer.length; i+=4) {
        const children = layer.slice(i,i+4);
        if (position >= i && position < i+4) path.push(...children);
        next.push(hash(...children));
      }
      empty = hash(empty,empty,empty,empty);
      layer = next;
      position = Math.floor(position/4);
    }
    assert.equal(layer.length,1);
    assert.deepEqual(layer[0],hex(root));
    const chain = Buffer.alloc(8);
    chain.writeBigUInt64LE(31337n);
    const scope = hash(Buffer.from("EXIT/EVM"), chain, hex(vault));
    const request = Buffer.concat([scope, layer[0], Buffer.alloc(32), asset, value, hex(destination), Buffer.alloc(4)]);
    const slot = Buffer.alloc(4);
    slot.writeUInt32LE(index);
    const payload = Buffer.concat([request,hex(salt),slot,...path]);
    assert.equal(payload.length,2252);
    const result = await page.evaluate(encoded => {
      const w = window.wallet;
      new Uint8Array(w.memory.buffer,w.input_ptr(),2252).set(Uint8Array.fromBase64(encoded));
      crypto.getRandomValues(new Uint8Array(w.memory.buffer,w.entropy_ptr(),32));
      const start = performance.now();
      const size = w.withdraw();
      const elapsed = performance.now()-start;
      return {elapsed, memory:w.memory.buffer.byteLength,
        calldata:new Uint8Array(w.memory.buffer,w.call_ptr(),w.call_size()).toBase64(),
        proof:new Uint8Array(w.memory.buffer,w.proof_ptr(),size).toBase64()};
    },payload.toString("base64"));
    const calldata = Buffer.from(result.calldata,"base64");
    calldata.copy(request,64,64,96);
    assert.deepEqual(calldata.subarray(0,168),request);
    writeFileSync(join(dir,"calldata.bin"),calldata,{flag:"wx"});
    const proof = Buffer.from(result.proof,"base64");
    writeFileSync(join(dir,"proof"),proof,{flag:"wx"});
    writeFileSync(join(dir,"request"),request,{flag:"wx"});
    console.log(JSON.stringify({browserMs:result.elapsed, wasmBytes:result.memory, proofBytes:proof.length}));
    break;
  }
} finally {
  input.close();
  await browser.close();
}
