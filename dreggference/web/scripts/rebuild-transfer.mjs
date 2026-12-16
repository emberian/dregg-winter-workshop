// Reconstruct one public transfer from finalized transaction records. The
// cache lives outside Git. It contains only ordered public stage transactions,
// pool account, stripped status fields and Merkle paths, never discovery memos.
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { gunzipSync } from "node:zlib";
import { createHash } from "node:crypto";
import { join } from "node:path";
import { createServer } from "vite";

const cache = process.argv[2];
if (!cache) throw new Error("Expected a directory with public RPC snapshots");
const json = name => JSON.parse(readFileSync(join(cache,name+".json")));
const sha = value => createHash("sha256").update(value).digest("hex");
const server = await createServer({server:{middlewareMode:true,hmr:false,ws:false},optimizeDeps:{noDiscovery:true}});
try {
  const { inspectTransfer, TRANSFER, pathRoot } = await server.ssrLoadModule("/src/coreceipt.ts");
  const { deployment } = await server.ssrLoadModule("/src/pool5-deployment.ts");
  const { recoverProofs } = await server.ssrLoadModule("/src/proof-history.ts");
  const { replay } = await server.ssrLoadModule("/src/replay-proof.ts");
  const transaction = json(TRANSFER), pool = json("pool").result;
  const raw = json("status");
  const status = Object.fromEntries(["network","pool_id","pool5_pda","pool_scope",
    "dreggfi_program_id","dsig_verifier_program_id"].map(k=>[k,raw[k]]));
  const active = deployment(status);
  const f = inspectTransfer(transaction,pool,TRANSFER,active);
  const snapshot = json("paths");
  assert.equal(snapshot.pool_root,f.pool.root);
  assert.equal(snapshot.pool_scope,active.scope);
  const paths = f.outputs.map((cm,i)=>{
    const path = snapshot.paths[f.first+i].map(({position,siblings})=>({position,siblings}));
    assert.equal(pathRoot(cm,f.first+i,path),f.pool.root);
    return path;
  });
  const [stage] = await recoverProofs(transaction,pool,active,{
    events: () => json("events").result,
    transaction: json,
  });
  const {proof, archive, key} = stage;
  // Preserve the original pinned capture's JSON field order.
  const history = stage.history.map(({slot,blockTime,signature}) => ({slot,blockTime,signature}));
  const circuit=gunzipSync(readFileSync("../crates/dreggference-wire/artifacts/pool5_joinsplit_d12.wprg.gz"));
  const vk=Buffer.alloc(circuit.length+8);
  vk.writeUInt32LE(circuit.length);
  circuit.copy(vk,4);
  const wasm=readFileSync("public/dregg_explorer.wasm");
  assert.equal(await replay(wasm,f.receipt,vk,proof),0);
  const data=JSON.stringify({transaction,pool,history,paths,status,archive,key});
  writeFileSync("public/transfer-devnet.json",data);
  writeFileSync("public/transfer-vk.bin",vk);
  writeFileSync("public/transfer-proof.bin",proof);
  console.log("Verified",proof.length,"bytes across",history.length,"transactions. Proof",sha(proof),"capture",sha(data));
} finally { await server.close(); }
