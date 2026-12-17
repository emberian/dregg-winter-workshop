// Run from dreggference/web with node scripts/proof-layout-check.mjs. It reads the proofs
// recorded on the site's deployment (VITE_DREGG_NETWORK, default devnet).
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { createServer } from "vite";

const file = name => readFileSync(new URL("../public/" + name, import.meta.url));
const server = await createServer({ server: { middlewareMode: true, hmr: false }, optimizeDeps: { noDiscovery: true } });
const { proofLayout, statementLayout } = await server.ssrLoadModule("/src/proof-layout.ts");
const { SITE } = await server.ssrLoadModule("/src/site.ts");
await server.close();
assert.ok(SITE.captures, "No captures are recorded for " + SITE.network + "; run scripts/rebuild-proof-history.mjs");
const dir = "captures/" + SITE.network + "/";
// Every recorded proof, with the receipt its stage closed with.
const recorded = Object.values(SITE.captures.captures).flatMap(record => {
  const { stages } = JSON.parse(file(dir + record.file));
  return record.proofs.map((p, i) => ({ kind: p.kind, proof: file(dir + p.file), receipt: Buffer.from(stages[i].receipt, "hex") }));
});

function partition(parts, length, start = 0) {
  let at = start;
  for (const p of parts) {
    assert.equal(p.start, at, p.label);
    assert(p.end > p.start && p.label && p.detail);
    if (p.children) partition(p.children, p.end - p.start, p.start);
    at = p.end;
  }
  assert.equal(at, start + length);
}

// Recompute the first commitment from the displayed leaf and sibling
// indices, independently of the transcript. A size-only parser cannot
// distinguish different queries that happen to need the same path lengths.
function tree0(proof, opening) {
  const dig = (...v) => Buffer.from(keccak_256(Buffer.concat(v)));
  const bytes = p => proof.subarray(p.start, p.end);
  const index = p => p.index;
  const [leaves, ...levels] = opening.children;
  let layer = new Map(leaves.children.map(p => [index(p), dig(Buffer.of(0), bytes(p))]));
  for (let level = 0; level < proof[6] + 4; level++) {
    const nodes = levels.find(p => index(p) === level);
    for (const sibling of nodes?.children ?? []) layer.set(index(sibling), bytes(sibling));
    const parents = new Map();
    for (const [i, left] of layer) {
      if (i % 2) continue;
      const header = Buffer.alloc(6);
      header.set([2, level]);
      header.writeUInt32LE(i / 2, 2);
      parents.set(i / 2, dig(header, left, layer.get(i + 1)));
    }
    assert.equal(2 * parents.size, layer.size);
    layer = parents;
  }
  return layer.get(0);
}

function check(proof, receipt) {
  const parts = proofLayout(proof, receipt);
  partition(parts, proof.length);
  const count = proof.readUInt16LE(44);
  const packed = Buffer.concat(Array.from({length: count}, (_, i) => proof.subarray(48 + 10*i, 56 + 10*i)));
  const statement = statementLayout(packed);
  partition(statement, packed.length);
  assert.deepEqual(statement.map(x => x.label), parts[1].children.slice(1).map(x => x.label));
  assert.equal(statement[0].detail, packed.subarray(0, 32).toString("hex"));
  const [label, word] = {26:["Expiry slot",20], 37:["Public output",32],
    42:["Public withdrawal",28], 50:["Delivered",33]}[count];
  assert.equal(statement.find(p => p.label === label).start, 8 * word);
  assert.equal(parts[1].children.find(p => p.label === label).start, 46 + 10 * word);
  assert.equal(parts[4].children.length, 64);
  assert.equal(parts[5].children.filter(p => p.label.startsWith("Fold ")).length, 13);
  assert.equal(parts[7].label, "Tree 0 openings");
  assert.deepEqual(tree0(proof, parts[7]), proof.subarray(12, 44));
  let queries = parts[7].children[0].children.map(p => Number(p.label.split(" ")[1]));
  for (const tree of parts.slice(7)) {
    assert.deepEqual(tree.queries, queries);
    queries = [...new Set(queries.map(q => Math.floor(q / 4)))];
  }
  assert.equal(parts.at(-1).label, "Tree 6 openings");
  console.log(count, "public words,", proof.length, "bytes,", parts[7].children[0].children[0].label, "→ Tree 0 root matched");
  return parts;
}

for (const { proof, receipt } of recorded.filter((r, i) => recorded.findIndex(x => x.kind === r.kind) === i)) {
  const parts = check(proof, receipt);
  for (const [index, message] of [[0,/SLAB v2/],[5,/SLAB v2/],[6,/dimensions/],[8,/SLAB v2/],[9,/SLAB v2/],
    [10,/input size/],[44,/input size/],[46,/index/],[48,/public inputs/],[12,/proof-of-work/],
    [parts[2].start,/proof-of-work/],[parts[6].start,/proof-of-work/]]) {
    const edit = Buffer.from(proof);
    edit[index] ^= 1;
    assert.throws(() => proofLayout(edit, receipt), message);
  }
  for (const [index, message] of [[0,/PQVERF02/],[8,/proof-of-work/],[40,/public inputs/],[72,/PQVERF02/],
    [74,/PQVERF02/],[75,/PQVERF02/],[76,/lengths/]]) {
    const edit = Buffer.from(receipt);
    edit[index] ^= 1;
    assert.throws(() => proofLayout(proof, edit), message);
  }
  for (const [input, message] of [[proof.subarray(0, -1), /Truncated/], [Buffer.concat([proof, Buffer.of(0)]), /trailing/]]) {
    const edit = Buffer.from(receipt);
    edit.writeUInt32LE(input.length, 76);
    assert.throws(() => proofLayout(input, edit), message);
  }
  // Opening content needs authentication even if the layout is valid.
  const forged = Buffer.from(proof);
  forged[parts[7].start] ^= 1;
  const parsed = proofLayout(forged, receipt.toString("hex"));
  assert.notDeepEqual(tree0(forged, parsed[7]), proof.subarray(12, 44));
}

const kinds = new Set();
for (const { kind, proof, receipt } of recorded) {
  kinds.add(kind);
  assert.equal(proof.readUInt16LE(44), {funding:37, fill:50, transfer:42, payword:26}[kind]);
  check(proof, receipt);
}
console.log("Laid out", recorded.length, "recorded proofs of kinds", [...kinds].join(", "));
