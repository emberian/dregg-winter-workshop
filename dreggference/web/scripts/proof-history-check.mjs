// Offline. Supply the public cache from rebuild-proof-history.mjs to also
// replay every signed upload and the negative controls on actual stage gaps.
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { join } from "node:path";
import { gunzipSync } from "node:zlib";
import { createServer } from "vite";

const server = await createServer({server:{middlewareMode:true,hmr:false,ws:false},optimizeDeps:{noDiscovery:true}});
const { loadEvidence, readStatement, verifyProof } = await server.ssrLoadModule("/src/evidence.ts");
const { capturedProofs, recoverProofs, FUNDED_SWAP, liveProofs, proofKey } = await server.ssrLoadModule("/src/proof-history.ts");
const { PAYWORD, BROWSER_PAYWORD } = await server.ssrLoadModule("/src/payword-statement.ts");
const { checkSignatures } = await server.ssrLoadModule("/src/transaction-signature.ts");
await server.close();

const pins = JSON.parse(readFileSync("src/proof-captures.json"));
const cache = process.argv[2];
const json = key => JSON.parse(readFileSync(join(cache, key + ".json")));
const fromCache = {events: json, transaction: json};
const files = Object.fromEntries([...readdirSync("public/proofs").map(f => "proofs/" + f),
  "transfer-vk.bin", "coreceipt-vk.bin", "dregg_explorer.wasm"
].map(f => [f, readFileSync("public/" + f).toString("base64")]));
globalThis.window = {DREGG_FILES:files};
const sizes = {
  send: [["transfer",159,260034]], return: [["transfer",160,266026]],
  swap: [["funding",157,265728],["fill",124,228770]],
  "payword-1": [["payword",102,265818]], "payword-2": [["payword",101,261250]],
  "payword-browser": [["payword",102,265698]],
};
const all = new Set();
assert.equal(await capturedProofs("toString"), undefined);
for (const [sig, {name}] of Object.entries(pins)) {
  const {data, proofs} = await loadEvidence(sig);
  const {transaction: tx, pool, active} = data;
  const f = readStatement(data, sig);
  assert.deepEqual(proofs.map(p => [p.kind,p.history.length,p.proof.length]), sizes[name]);
  assert.equal(f.pool.address, "BYu5TXc1CJLw1Z5GjFmAauyXVNuQ7CrpGx6PH4HY5Bwc");
  for (const p of proofs) {
    p.history.forEach(e => all.add(e.signature));
    assert.equal(p.archive.rows.at(-1).stage, 0);
    assert.equal(await verifyProof(p), 0);
    const proof = p.proof.slice();
    proof[400] ^= 1;
    assert.ok(await verifyProof({ ...p, proof }) > 0);
  }
  const forged = structuredClone(tx);
  const message = forged.transaction.message;
  if (forged.version === 1) message.transactionConfig.computeUnitLimit--;
  else message.recentBlockhash = "11111111111111111111111111111111";
  assert.throws(() => checkSignatures(forged), /signature/);

  if (name.startsWith("payword")) {
    if (name === "payword-browser") {
      assert.equal(sig, BROWSER_PAYWORD);
      assert.equal(tx.slot, 533583929);
    }
    assert.equal(f.mode, "ticks");
    assert.equal(f.words.length, 26 * 8);
    assert.equal(f.rootForEdit(false), f.expected);
    assert.notEqual(f.rootForEdit(true), f.expected);
    const rows = proofs[0].archive.rows;
    assert.equal(rows.find(r => r.phase === "verify").end, 8192);
    assert.ok(rows.some((r, i) => i > 4 && r.phase === "verify" && r.end > rows[i-1].end));
    const bad = structuredClone(data);
    const last = bad.transaction.transaction.message;
    last.instructions.at(-1).accounts[3] = last.instructions.at(-1).accounts[4];
    assert.throws(() => readStatement(bad, sig), /nullifier marker/);
  }
  if (name === "swap") {
    const bad = structuredClone(data);
    bad.transaction.meta.logMessages.reverse();
    assert.throws(() => readStatement(bad, sig), /registered key/);
    assert.equal(new Set(proofs.flatMap(p => p.history.map(e => e.signature))).size, 280);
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
    // This upload is followed by another signed write. No change to fees,
    // balances or the settlement signature can conceal the missing bytes.
    const remove = name.startsWith("payword") ? 40 : 10;
    const events = stage => json(stage).filter(e => e.signature !== proofs[0].history[remove].signature);
    await assert.rejects(recoverProofs(tx,pool,active,{...fromCache,events}), /overlapping proof bytes/);
    const transaction = s => {
      const t = json(s);
      t.transaction.message.instructions[0].data = "8";
      return t;
    };
    await assert.rejects(recoverProofs(tx,pool,active,{...fromCache,transaction}), /signature/);
  }
  console.log(name, "verified", proofs.map(p => p.kind).join(" + "));
}
assert.equal(all.size, 904);

// Vite adds Content-Encoding: gzip. The standalone pack and static gateway
// leave gzip decompression to the key loader.
for (const kind of ["funding", "payword"]) {
  const key = "proofs/" + kind + ".wprg.gz";
  const packed = files[key], expected = await proofKey(kind);
  files[key] = gunzipSync(Buffer.from(packed,"base64")).toString("base64");
  assert.deepEqual(await proofKey(kind), expected);
  files[key] = packed;
}

// A pinned snapshot is the commitment to ordering and cost attribution.
for (const [sig, key, pattern] of [
  [FUNDED_SWAP, "proofs/swap.json", /history checksum/],
  [FUNDED_SWAP, "proofs/swap-funding.bin", /Proof length or checksum/],
  [PAYWORD, "proofs/payword.wprg.gz", /key file checksum/],
]) {
  const original = files[key];
  files[key] = original.slice(4);
  await assert.rejects(capturedProofs(sig), pattern);
  files[key] = original;
}

const {transaction:tx, pool, active, stages} = await capturedProofs(PAYWORD);
const events = stages[0].history.map(e => ({...e, err:null, confirmationStatus:"finalized"})).reverse();
for (const bad of [events.slice(1), [...events,events.at(-1)], events.map(e => ({...e,confirmationStatus:"confirmed"}))]) {
  await assert.rejects(recoverProofs(tx,pool,active,{events:()=>bad}), /history/);
}
const controller = new AbortController();
const fetch = globalThis.fetch;
try {
  let calls = 0;
  globalThis.fetch = async (url, opts) => {
    assert.equal(url, "https://api.devnet.solana.com");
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
console.log("All seven proofs, altered proofs, stage metadata, signatures and cancellation checked." +
  (cache ? " Rebuilt 904 distinct transactions and rejected upload gaps." : ""));
