// Offline checks of the captures recorded on the site's deployment (VITE_DREGG_NETWORK,
// default devnet; public/captures/<network>/). Supply the RPC cache rebuild-proof-history.mjs
// filled to also recover every signed upload again and refuse a missing upload.
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { join } from "node:path";
import { gunzipSync } from "node:zlib";
import { createServer } from "vite";

const server = await createServer({server:{middlewareMode:true,hmr:false,ws:false},optimizeDeps:{noDiscovery:true}});
const { loadEvidence, readStatement, verifyProof } = await server.ssrLoadModule("/src/evidence.ts");
const { capturedProofs, recoverProofs, liveProofs, proofKey } = await server.ssrLoadModule("/src/proof-history.ts");
const { SITE, solanaDeployment } = await server.ssrLoadModule("/src/site.ts");
const { checkSignatures } = await server.ssrLoadModule("/src/transaction-signature.ts");
await server.close();

const manifest = SITE.captures;
assert.ok(manifest, "No captures are recorded for " + SITE.network + "; run scripts/rebuild-proof-history.mjs");
const dir = "captures/" + SITE.network + "/";
const cache = process.argv[2];
const json = key => JSON.parse(readFileSync(join(cache, key + ".json")));
const fromCache = {events: stage => json("events-" + stage), transaction: json};
const files = Object.fromEntries([...readdirSync("public/" + dir).map(f => dir + f), "dregg_explorer.wasm"]
  .map(f => [f, readFileSync("public/" + f).toString("base64")]));
globalThis.window = {DREGG_FILES:files};

let stagesSeen = 0;
assert.equal(await capturedProofs("toString"), undefined);
for (const [role, record] of Object.entries(manifest.captures)) {
  const sig = record.signature;
  const {data, proofs} = await loadEvidence(sig);
  const {transaction: tx, pool, active} = data;
  const f = readStatement(data, sig);
  // What the loader recovered is what the recorder pinned.
  assert.deepEqual(proofs.map(p => [p.kind, p.history.length, p.proof.length]),
    record.proofs.map(p => [p.kind, p.transactions, p.bytes]));
  assert.equal(tx.slot, record.slot);
  assert.equal(f.pool.address, active.address);
  for (const p of proofs) {
    stagesSeen++;
    assert.equal(p.archive.rows.at(-1).stage, 0);
    assert.equal(await verifyProof(p), 0);
    const proof = p.proof.slice();
    proof[400] ^= 1;
    assert.ok(await verifyProof({ ...p, proof }) > 0);
  }
  const altered = structuredClone(tx);
  const message = altered.transaction.message;
  if (altered.version === 1) message.transactionConfig.computeUnitLimit--;
  else message.recentBlockhash = "11111111111111111111111111111111";
  assert.throws(() => checkSignatures(altered), /signature/);

  if ("mode" in f) {
    assert.equal(f.words.length, 26 * 8);
    assert.equal(f.rootForEdit(false), f.expected);
    assert.notEqual(f.rootForEdit(true), f.expected);
    const rows = proofs[0].archive.rows;
    assert.equal(rows.find(r => r.phase === "verify").end, 8192);
    const bad = structuredClone(data);
    const last = bad.transaction.transaction.message;
    last.instructions.at(-1).accounts[3] = last.instructions.at(-1).accounts[4];
    assert.throws(() => readStatement(bad, sig), /nullifier marker/);
  }
  if ("buy" in f && proofs.length === 2) {
    const bad = structuredClone(data);
    bad.transaction.meta.logMessages.reverse();
    assert.throws(() => readStatement(bad, sig), /registered key/);
    assert.equal(await verifyProof({...proofs[0], vk:proofs[1].vk}), -3);
  }
  if (cache) {
    let progress = 0;
    const stages = await recoverProofs(tx, pool, active, fromCache, (done, total) => {
      assert.equal(done, progress++);
      assert.equal(total, proofs.reduce((n,p) => n + p.history.length - 1, 0));
    });
    for (const [i, p] of proofs.entries()) {
      assert.deepEqual(stages[i].proof, p.proof);
      assert.deepEqual(stages[i].history, p.history);
      assert.deepEqual(stages[i].archive, p.archive);
    }
    // Leave out one upload that another signed write follows. No change to fees,
    // balances or the settlement signature can stand in for the missing bytes.
    const upload = proofs[0].archive.rows.findIndex((r, i) => r.phase === "upload" && proofs[0].archive.rows[i + 1]?.phase === "upload");
    assert.ok(upload > 0, role + " has two consecutive uploads");
    const events = stage => json("events-" + stage).filter(e => e.signature !== proofs[0].history[upload].signature);
    await assert.rejects(recoverProofs(tx,pool,active,{...fromCache,events}), /overlapping proof bytes/);
    const transaction = s => {
      const t = json(s);
      t.transaction.message.instructions[0].data = "8";
      return t;
    };
    await assert.rejects(recoverProofs(tx,pool,active,{...fromCache,transaction}), /signature/);
  }
  console.log(role, sig.slice(0, 8) + "…", "verified", proofs.map(p => p.kind).join(" + "));
}

// Vite adds Content-Encoding: gzip. The standalone pack and static gateway
// leave gzip decompression to the key loader.
for (const [kind, key] of Object.entries(manifest.keys)) {
  const name = dir + key.file;
  const packed = files[name], expected = await proofKey(kind);
  files[name] = gunzipSync(Buffer.from(packed,"base64")).toString("base64");
  assert.deepEqual(await proofKey(kind), expected);
  files[name] = packed;
}

// A pinned capture is the commitment to ordering and cost attribution.
const [first] = Object.values(manifest.captures);
for (const [name, pattern] of [
  [dir + first.file, /history checksum/],
  [dir + first.proofs[0].file, /Proof length or checksum/],
  [dir + manifest.keys[first.proofs[0].kind].file, /key file checksum/],
]) {
  const original = files[name];
  files[name] = original.slice(4);
  await assert.rejects(capturedProofs(first.signature), pattern);
  files[name] = original;
}

const {transaction:tx, pool, active, stages} = await capturedProofs(first.signature);
const events = stages[0].history.map(e => ({...e, err:null, confirmationStatus:"finalized"})).reverse();
for (const bad of [events.slice(1), [...events,events.at(-1)], events.map(e => ({...e,confirmationStatus:"confirmed"}))]) {
  await assert.rejects(recoverProofs(tx,pool,active,{events:()=>bad}), /history/);
}
const controller = new AbortController();
const fetch = globalThis.fetch;
try {
  let calls = 0;
  globalThis.fetch = async (url, opts) => {
    assert.equal(url, solanaDeployment().rpc);
    assert.equal(opts.credentials, "omit");
    const request = JSON.parse(opts.body);
    assert.equal(request.method, "getSignaturesForAddress");
    assert.equal(request.params[1].commitment, "finalized");
    calls++;
    setTimeout(() => controller.abort(), 0);
    return new Response("", {status:429, headers:{"retry-after":"10"}});
  };
  await assert.rejects(liveProofs(tx,pool,active,undefined,controller.signal), {name:"AbortError"});
  assert.equal(calls,1);
} finally {
  globalThis.fetch = fetch;
}
console.log("All " + stagesSeen + " recorded proofs, altered proofs, stage metadata, signatures and cancellation checked on " +
  SITE.network + "." + (cache ? " Recovered every stage again from the cache and refused a missing upload." : ""));
