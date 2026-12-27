// SPDX-License-Identifier: AGPL-3.0-or-later
// Put similar functions near one another for Brotli. Give Binaryen temporary
// names in the desired order. It renumbers all references and drops the names.
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";

const [input, output] = process.argv.slice(2);
const wasm = readFileSync(input);
const module = new WebAssembly.Module(wasm);
// With no imports, entry i of both sections describes function i.
assert.deepEqual(WebAssembly.Module.imports(module), [], "wallet must have no imports");
assert.equal(WebAssembly.Module.customSections(module, "name").length, 0, "expected a stripped module");

// The module was validated above. Read only section lengths, the function
// section's type indices and the code section's length-prefixed bodies.
let pos = 8;
function u32() {
  let n = 0, shift = 0, byte;
  do {
    byte = wasm.readUInt8(pos++);
    n |= (byte & 127) << shift;
    shift += 7;
  } while (byte & 128);
  return n >>> 0;
}

let types, bodies;
while (pos < wasm.length) {
  const id = wasm[pos++], size = u32(), end = pos + size;
  if (id === 3) types = Array.from({ length: u32() }, u32);
  if (id === 10) {
    bodies = Array.from({ length: u32() }, (_, index) => {
      const length = u32(), start = pos;
      pos += length;
      return { index, bytes: wasm.subarray(start, pos) };
    });
  }
  pos = end;
}
assert.equal(types.length, bodies.length);

// Keep large routines from separating short, repeated sequences. Within
// each group, compare signatures first and then the actual body bytes.
const large = body => body.bytes.length >= 1024;
bodies.sort((a, b) => large(a) - large(b) || types[a.index] - types[b.index] || a.bytes.compare(b.bytes));
const ranks = [];
bodies.forEach(({ index }, rank) => { ranks[index] = rank; });

// Append one custom name section with just the function name map (subsection 1).
function leb(n) {
  return n < 128 ? [n] : [(n & 127) | 128, ...leb(n >>> 7)];
}
function sized(bytes) {
  return [...leb(bytes.length), ...bytes];
}
const names = leb(ranks.length);
for (const [index, rank] of ranks.entries()) {
  const name = Buffer.from("f" + rank.toString(16).padStart(8, "0"));
  names.push(...leb(index), ...sized(name));
}
const section = [...sized(Buffer.from("name")), 1, ...sized(names)];
writeFileSync(output, Buffer.concat([wasm, Buffer.from([0, ...sized(section)])]));
