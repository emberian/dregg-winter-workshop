// Run from dreggference/web with node scripts/proof-layout-check.mjs. It lays out every Pool5 proof
// that dsig-solana-wire's evm_fixtures wrote to ../evm/test/fixtures, whose .json and .kat.json hold
// the Rust parameters and the Rust verifier's proof cursor after each step, and the proofs recorded
// on the site's deployment (VITE_DREGG_NETWORK, default devnet) when it has captures.
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { createServer } from "vite";

const file = name => readFileSync(new URL("../public/" + name, import.meta.url));
const server = await createServer({ server: { middlewareMode: true, hmr: false }, optimizeDeps: { noDiscovery: true } });
const { proofLayout, proofShape, statementLayout } = await server.ssrLoadModule("/src/proof-layout.ts");
const { SITE } = await server.ssrLoadModule("/src/site.ts");
await server.close();
const fixtures = new URL("../../evm/test/fixtures/", import.meta.url);
const json = name => JSON.parse(readFileSync(new URL(name, fixtures)));
const emitted = readdirSync(fixtures).filter(name => name.endsWith(".proof.hex")).map(name => {
  const base = name.slice(0, -".proof.hex".length), info = json(base + ".json");
  const proof = Buffer.from(readFileSync(new URL(name, fixtures), "utf8").trim().replace(/^0x/, ""), "hex");
  const receipt = Buffer.alloc(80);
  receipt.write("PQVERF02");
  receipt.write(info.vk_digest, 8, "hex");
  receipt.write(info.statements_root, 40, "hex");
  receipt.writeUInt16LE(info.batch_count ?? 1, 72);
  receipt[74] = info.tier_tag;
  receipt.writeUInt32LE(info.proof_bytes, 76);
  return { kind: base, info, proof, receipt };
});
assert.ok(emitted.length, "No proofs in dreggference/evm/test/fixtures; write them with evm_fixtures (dsig-solana-wire)");
const dir = "captures/" + SITE.network + "/";
// Every recorded proof, with the receipt its stage closed with.
const recorded = Object.values(SITE.captures?.captures ?? {}).flatMap(record => {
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
  for (let level = 0; level < proofShape(proof[5], proof[6]).height; level++) {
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
  const parts = proofLayout(proof, receipt), shape = proofShape(proof[5], proof[6]);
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
  assert.equal(parts[5].children.filter(p => p.label.startsWith("Fold ")).length, shape.folds);
  assert.equal(parts[7].label, "Tree 0 openings");
  assert.deepEqual(tree0(proof, parts[7]), proof.subarray(12, 44));
  let queries = parts[7].children[0].children.map(p => Number(p.label.split(" ")[1]));
  for (const tree of parts.slice(7)) {
    assert.deepEqual(tree.queries, queries);
    queries = [...new Set(queries.map(q => Math.floor(q / 4)))];
  }
  assert.equal(parts.at(-1).label, `Tree ${shape.trees - 1} openings`);
  console.log(shape.tier + ",", count, "public words,", proof.length, "bytes,", parts[7].children[0].children[0].label, "→ Tree 0 root matched");
  return parts;
}

// The Rust verifier's cursor after each step is the end of a part.
function checkpoints(kind, parts) {
  const [, , outer, inner, ring, fold, work, tree0] = parts;
  const ends = { STEP_OUTER: outer, STEP_PUB_AND_INNER: inner, STEP_RING_SWITCH: ring,
    STEP_BF_SUMCHECK: fold, STEP_BF_WFINAL: work, STEP_TREE0_LEAVES: tree0, STEP_INNER_TREES: parts.at(-1) };
  const cursors = Object.fromEntries(json(kind + ".kat.json").checkpoints.map(c => [c.after, c.proof_cursor]));
  for (const [step, part] of Object.entries(ends)) assert.equal(cursors[step], part.end, kind + " after " + step);
}

for (const { info, proof } of emitted) {
  const shape = proofShape(proof[5], proof[6]), p = info.params;
  if (!p) continue; // the vault spends (evm_vault_fixture) record no parameters
  assert.equal(shape.tier, info.tier);
  assert.equal(Buffer.from(shape.descriptor).toString("hex"), p.descriptor);
  assert.deepEqual([shape.codeVars, shape.finalVars, shape.trees, shape.draws, shape.pow, 2 ** shape.height],
    [p.code_word_vars, p.final_vars, p.num_trees, p.queries, p.pow_bits, p.stage0_leaves]);
}
// The smoke circuit's one public word is not a Pool5 statement, so its proofs only check the shape.
const pool5 = emitted.filter(x => x.kind.startsWith("pool5_"));
assert.deepEqual([...new Set(pool5.map(x => x.info.tier))].sort(), ["Everyday80", "EvmJohnson106", "EvmJohnson128", "EvmUnique80"]);
const kats = new Set(readdirSync(fixtures).filter(name => name.endsWith(".kat.json")));
let stepped = 0;
for (const { kind, proof, receipt } of pool5) {
  const parts = check(proof, receipt);
  if (kats.has(kind + ".kat.json")) { checkpoints(kind, parts); stepped++; }
}
assert.ok(stepped);
console.log("Laid out", pool5.length, "emitted proofs;", stepped, "end each part at the Rust verifier's cursor");

const samples = [...pool5, ...recorded];
const sort = x => x.info?.tier ?? x.kind;
for (const { proof, receipt } of samples.filter((r, i) => samples.findIndex(x => sort(x) === sort(r)) === i)) {
  const parts = check(proof, receipt);
  for (const [index, message] of [[0,/SLAB format 3/],[4,/SLAB format 3/],[5,/tiers differ/],[6,/dimensions|proof-of-work/],[8,/SLAB format 3/],[9,/SLAB format 3/],
    [10,/input size/],[44,/input size/],[46,/index/],[48,/public inputs/],[12,/proof-of-work/],
    [parts[2].start,/proof-of-work/],[parts[6].start,/proof-of-work/]]) {
    const edit = Buffer.from(proof);
    edit[index] ^= 1;
    assert.throws(() => proofLayout(edit, receipt), message);
  }
  for (const [index, message] of [[0,/PQVERF02/],[8,/proof-of-work/],[40,/public inputs/],[72,/PQVERF02/],
    [74,/PQVERF02|tiers differ/],[75,/PQVERF02/],[76,/lengths/]]) {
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
