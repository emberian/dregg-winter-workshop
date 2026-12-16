// From dreggference/web:
//   node scripts/rebuild-proof-history.mjs /tmp/fi-public --fetch
// Rerun without --fetch to work entirely from the public RPC cache.
// Rebuild all seven stages together, including the compact PayWord uploads.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { setTimeout as wait } from "node:timers/promises";
import { createServer } from "vite";

const cache = process.argv[2], online = process.argv[3] === "--fetch";
if (!cache || resolve(cache).startsWith(process.cwd())) throw Error("Expected a cache directory outside the web root");
mkdirSync(cache, {recursive: true});
const sha = data => createHash("sha256").update(data).digest("hex");
async function cached(name, read) {
  const file = join(cache, name + ".json");
  if (!existsSync(file) && online) writeFileSync(file, JSON.stringify(await read()), {flag: "wx"});
  return JSON.parse(readFileSync(file));
}
async function rpc(method, ...params) {
  for (let attempt = 0; attempt < 5; attempt++) {
    const r = await fetch("https://api.devnet.solana.com", {
      method: "POST", headers: {"content-type": "application/json"},
      body: JSON.stringify({jsonrpc:"2.0", id:1, method, params}), signal: AbortSignal.timeout(30000),
    });
    if (r.status === 429) { await wait(11000); continue; }
    assert.ok(r.ok, method + " HTTP " + r.status);
    const {id, result} = await r.json();
    assert.ok(id === 1 && result, method + " unavailable");
    return result;
  }
  throw Error("Devnet busy. Rerun to resume from cache.");
}
const finalized = {commitment: "finalized"};
const reader = {
  events: stage => cached(stage, () => rpc("getSignaturesForAddress", stage, {...finalized, limit: 1000})),
  transaction: sig => cached(sig, async () => {
    await wait(1050);
    return rpc("getTransaction", sig, {...finalized, encoding:"json", maxSupportedTransactionVersion:1});
  }),
};
const selectStatus = raw => Object.fromEntries(["network","pool_id","pool5_pda","pool_scope",
  "dreggfi_program_id","dsig_verifier_program_id"].map(k => [k,raw[k]]));
async function api(path) {
  const r = await fetch("https://fi-demo.dregg.pro/v1/" + path, {signal: AbortSignal.timeout(30000)});
  assert.ok(r.ok);
  return r.json();
}
const status = selectStatus(await cached("status", async () => selectStatus(await api("status"))));
async function snapshotAt(suffix) {
  const pool = await cached("pool" + suffix, () => rpc("getAccountInfo", status.pool5_pda, {...finalized, encoding:"base64"}));
  const snapshot = await cached("paths" + suffix, async () => {
    // Never cache or include the sync feed, encrypted memos or association records.
    const {pool_root, pool_scope, paths} = await api("sync?after=0&limit=64");
    return {pool_root, pool_scope, paths};
  });
  return {pool, snapshot};
}
const server = await createServer({server:{middlewareMode:true,hmr:false,ws:false}, optimizeDeps:{noDiscovery:true}});
try {
  const {deployment} = await server.ssrLoadModule("/src/pool5-deployment.ts");
  const {FUNDED_SWAP, proofKey, recoverProofs} = await server.ssrLoadModule("/src/proof-history.ts");
  const {inspectTransfer, inspect, pathRoot} = await server.ssrLoadModule("/src/coreceipt.ts");
  const {inspectPayword, PAYWORD, BROWSER_PAYWORD} = await server.ssrLoadModule("/src/payword-statement.ts");
  const {replay} = await server.ssrLoadModule("/src/replay-proof.ts");
  const active = deployment(status);
  const wasm = readFileSync("public/dregg_explorer.wasm");
  const out = new Map();
  const pins = {};
  // Use the browser's exact key decoder and digests, without contacting a server.
  for (const [kind, file] of [["payword", "pool5_payword_d12_s16"], ["funding","pool5_spend_d12"]]) {
    out.set(kind + ".wprg.gz", readFileSync("../crates/dreggference-wire/artifacts/" + file + ".wprg.gz"));
  }
  const files = Object.fromEntries([...out].map(([name, b]) => ["proofs/" + name, b.toString("base64")]));
  for (const file of ["transfer-vk.bin","coreceipt-vk.bin"]) files[file] = readFileSync("public/" + file).toString("base64");
  globalThis.window = {DREGG_FILES: files};
  for (const [name,sig] of [
    ["send", "2hEhHB9AMTKwcxvtGnuzYRqoQ3MKpkU9Wx6CGqkXB1nfwRCAExTxfscmNMgLKLV7WgvEj4DoLvJ47tXu1LXFESPZ"],
    ["return", "4t2ubxjTxF1d6XEYHQqfUzgp236GnLDfVX3q6hSFFQNFwMsFLbpSpXL2pWHkrwXbsd4c9tnHNxgEzxPtSprXa2E7"],
    ["swap", FUNDED_SWAP],
    ["payword-1", "3yYZwUmLtzaBH766v7CWXPr2P9tVtyL1pfC3W8ekdThrBoSrqoU8pCDnEWJFwHNU4LhH1jJDNSUWATeM3BFuY5qy"],
    ["payword-2", PAYWORD],
    ["payword-browser", BROWSER_PAYWORD],
  ]) {
    // The browser buyer settled after the first five captures were frozen.
    const {pool, snapshot} = await snapshotAt(sig === BROWSER_PAYWORD ? "-browser" : "");
    const transaction = await reader.transaction(sig);
    const f = inspectTransfer(transaction,pool,sig,active) ?? inspectPayword(transaction,pool,sig,active)
      ?? inspect(transaction,pool,sig,active);
    assert.equal(snapshot.pool_root, f.pool.root);
    assert.equal(snapshot.pool_scope, active.scope);
    function path(index) {
      return snapshot.paths[index].map(({position, siblings}) => ({position, siblings}));
    }
    const data = {status, transaction, pool};
    if (f.outputs) {
      data.paths = f.outputs.map((cm, i) => {
        const opening = path(f.first + i);
        assert.equal(pathRoot(cm,f.first + i,opening), f.pool.root);
        return opening;
      });
    } else {
      const indices = Object.keys(snapshot.paths).map(Number).filter(i =>
        i < f.pool.count && pathRoot(f.proceeds, i, path(i)) === f.pool.root);
      assert.equal(indices.length, 1);
      data.leaf = indices[0];
      data.path = path(data.leaf);
    }
    data.stages = [];
    for (const {proof, ...stage} of await recoverProofs(transaction, pool, active, reader)) {
      const vk = await proofKey(stage.kind);
      assert.equal(await replay(wasm, stage.receipt, vk, proof), 0, name + " verifier rejection");
      out.set(name + "-" + stage.kind + ".bin", proof);
      data.stages.push(stage);
      console.log(name, stage.kind, stage.history.length, "transactions,", proof.length, "bytes", stage.archive.sha256);
    }
    const encoded = JSON.stringify(data);
    pins[sig] = {name, sha256:sha(encoded)};
    out.set(name + ".json", encoded);
  }
  // Only replace the published set after all replays and paths have passed.
  mkdirSync("public/proofs", {recursive:true});
  for (const [file,data] of out) writeFileSync(join("public/proofs",file), data);
  writeFileSync("src/proof-captures.json", JSON.stringify(pins,null,2) + "\n");
} finally { await server.close(); }
