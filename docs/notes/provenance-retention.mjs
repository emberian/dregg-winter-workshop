// node docs/notes/provenance-retention.mjs [--prove]
// Use the checked-out browser serializers. Synthetic paths measure bytes, never validity.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createRequire } from "node:module";
import { fileURLToPath, pathToFileURL } from "node:url";
import { readFileSync } from "node:fs";

const root = fileURLToPath(new URL("../../dreggference/web/", import.meta.url));
const require = createRequire(root + "package.json");
const daemon = readFileSync(new URL("../../dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs", import.meta.url), "utf8");
const depthOf = name => Number(daemon.match(new RegExp("const " + name + ": usize = ([0-9]+);"))[1]);

// Intercept at the last boundary before Wasm. No private API is changed.
async function capture(method, request, target) {
  const stop = new Error("captured");
  let fields;
  await assert.rejects(method.call({ call(name, args) {
    assert.equal(name, target);
    fields = args;
    throw stop;
  } }, request), e => e === stop);
  return fields;
}
const bytes = (...fields) => fields.reduce((sum, x) => sum + x.length, 0);
const word = i => new Uint8Array(32).fill(i);
const quad = depth => Array.from({ length: depth }, (_, i) => ({
  position: i ? 0 : 2, siblings: [word(3), word(4), word(5)],
}));

const { createServer } = await import(pathToFileURL(require.resolve("vite")));
const server = await createServer({
  root, configFile: false,
  optimizeDeps: { noDiscovery: true, include: [] },
  server: { middlewareMode: true, hmr: false, watch: null },
});
try {
  const { VaultWasm, makeStandardNote, parseNote } = await server.ssrLoadModule("/src/vault.ts");
  const { bytesToHex, u64le } = await server.ssrLoadModule("/src/encoding.ts");
  const { associationWitness } = await server.ssrLoadModule("/src/sync.ts");
  const note = makeStandardNote(word(7), 19n, word(8));
  const parsed = parseNote(note);
  // Fixed standard tag, owner, asset and pool. The salt and amount determine
  // the rest of the preimage. Test exact reconstruction, including the salt.
  const restored = makeStandardNote(word(7), parsed.amount, word(8));
  restored.set(parsed.salt, restored.length - parsed.salt.length);
  assert.deepEqual(restored, note);

  async function measure(pool, poi) {
    const input = { note, isDummy: false, leafIndex: 2n, path: quad(pool) };
    const spend = await capture(VaultWasm.prototype.proveJoinSplit, {
      depth: pool, tier: 2, poolRoot: word(0), poolScope: word(1), assetId: word(7),
      inputs: [input, input], busSalts: [word(10), word(11)], outNotes: [note, note],
      recipient: word(0), relayer: word(2), relayerFee: 1n, publicWithdrawAmount: 0n,
      targetChainScope: word(1), memos: [], entropy: word(12),
    }, "dw_prove_joinsplit");
    const path = quad(poi).map(s => ({ position: s.position, siblings: s.siblings.map(bytesToHex) }));
    const record = {
      deposit_leaf_idx: "2", note_cm: bytesToHex(word(9)), assoc_leaf_idx: "2",
      clean_path: path, bad_gap_lo: "1", bad_gap_hi: "8", gap_slot_idx: "2", gap_path: path,
    };
    const current = { commitment: word(9), leafIndex: 2n };
    const witness = r => associationWitness(r, current, false, word(10), poi);
    assert.throws(() => witness([]), /No association witness/);
    assert.throws(() => witness([{ ...record, deposit_leaf_idx: "1" }]), /No association witness/);
    assert.throws(() => witness([{ ...record, gap_path: undefined }]), /requires both/);
    const fields = await capture(VaultWasm.prototype.provePoi, {
      depth: poi, mode: "Both", poolScope: word(1), cleanAssociationRoot: word(2),
      badGapRoot: word(3), witnesses: [witness([record]), witness([record])], entropy: [word(4), word(5)],
    }, "dw_prove_poi");
    assert.equal(spend.length, 24);
    assert.equal(fields.length, 27);
    assert.deepEqual(spend[5], note);
    assert.deepEqual(spend[7], u64le(2n));
    assert.deepEqual(fields[7], spend[7]);
    assert.deepEqual(fields[8], spend[9]);
    const noteIndex = bytes(spend[5], spend[7]);
    const poolPath = spend[8].length;
    const clean = bytes(fields[9], fields[10]);
    const gap = bytes(...fields.slice(11, 15));
    const origin = bytes(fields[6], fields[7]);
    assert.deepEqual([noteIndex, poolPath, clean, gap, origin], [143, 97 * pool, 8 + 97 * poi, 24 + 97 * poi, 40]);
    const spendBytes = noteIndex + poolPath;
    const both = spendBytes + clean + gap;
    console.log({ pool, poi, noteIndex, poolPath, spendBytes, clean, gap, both,
      associationJsonFixture: Buffer.byteLength(JSON.stringify(record)) });
    return { origin, clean, gap, both };
  }

  await measure(2, 2);
  const { origin, clean, gap, both } = await measure(depthOf("POOL_DEPTH"), depthOf("POI_DEPTH"));
  // All origins in one namespace, fixed universe and equal public side information.
  const merge = (...sets) => new Set(sets.flatMap(s => [...s]));
  const allowed = (s, excluded) => ![...s].some(o => excluded.has(o));
  const sets = Array.from({ length: 256 }, (_, mask) =>
    new Set(Array.from({ length: 8 }, (_, i) => i).filter(i => mask & (1 << i))));
  const answers = sets.map(s => Array.from({ length: 8 }, (_, i) => +allowed(s, new Set([i]))).join(""));
  assert.equal(new Set(answers).size, 256);
  const joined = merge(sets[3], sets[6]); // {0,1} union {1,2}
  assert.deepEqual(merge(joined, joined), new Set([0, 1, 2]));
  assert.equal(allowed(joined, new Set()), true);
  assert.equal(allowed(joined, new Set([1])), false);
  assert.equal(allowed(new Set([7]), new Set([1])), true); // current leaf alone
  console.table([1, 2, 3, 8, 32, 256].map(k => ({
    origins: k, currentLeaf: both, indices: 8 * k, handles: origin * k,
    withIndependentPaths: (origin + clean + gap) * k,
    withOneSharedGap: (origin + clean) * k + gap,
  })));
} finally {
  await server.close();
}
if (process.argv.includes("--prove")) {
  execFileSync(process.execPath, ["scripts/discovery-check.mjs", "--prove", "--standard128"],
    { cwd: root, stdio: "inherit" });
}
