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
const server = await createServer({server:{middlewareMode:true,hmr:false},optimizeDeps:{noDiscovery:true}});
try {
  const { inspectTransfer, TRANSFER, pathRoot } = await server.ssrLoadModule("/src/coreceipt.ts");
  const { deployment, VERIFIER } = await server.ssrLoadModule("/src/pool5-deployment.ts");
  const { base58ToBytes } = await server.ssrLoadModule("/src/encoding.ts");
  const { replay } = await server.ssrLoadModule("/src/replay-proof.ts");
  // RPC getSignaturesForAddress on the transaction's stage, newest first.
  const history = json("events").result.filter(row=>row.err===null).reverse()
    .map(({slot,blockTime,signature})=>({slot,blockTime,signature}));
  assert.equal(history.at(-1).signature, TRANSFER);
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
  const proof = Buffer.alloc(f.proofBytes);
  const receipt = Buffer.from(f.receipt,"hex");
  let cursor=0, phase="", key;
  const rows=[];
  for (const {signature,slot,blockTime} of history) {
    assert.match(signature,/^[1-9A-HJ-NP-Za-km-z]{87,88}$/);
    const t=json(signature);
    assert.equal(t.transaction.signatures[0],signature);
    assert.equal(t.slot,slot);
    assert.equal(t.blockTime,blockTime);
    assert.equal(t.meta.err,null);
    const m=t.transaction.message, l=t.meta.loadedAddresses;
    const keys=[...m.accountKeys,...(l?.writable??[]),...(l?.readonly??[])];
    const index=keys.indexOf(f.stage);
    assert.ok(index>=0);
    assert.equal(t.meta.preBalances[index],rows.at(-1)?.stage??0);
    if (signature === TRANSFER) {
      assert.equal(phase,"verify");
      phase="settle";
    } else {
      const calls = m.instructions.filter(ix=>keys[ix.programIdIndex]===VERIFIER);
      assert.ok(calls.length);
      for(const ix of calls) {
        const accounts=ix.accounts.map(i=>keys[i]);
        const data=Buffer.from(base58ToBytes(ix.data));
        switch(data[0]) {
          case 3:
            assert.equal(phase,"");
            key=accounts[1];
            assert.equal(accounts[2],f.stage);
            assert.deepEqual(data.subarray(33,68),receipt.subarray(40,75));
            assert.deepEqual(data.subarray(68),receipt.subarray(76));
            phase="init";
            break;
          case 4:
            assert.ok(["init","upload"].includes(phase));
            assert.equal(accounts[1],f.stage);
            if (data.length===5) break; // account growth
            assert.equal(data.readUInt32LE(1),cursor);
            assert.ok(data.length>5 && cursor+data.length-5<=proof.length);
            cursor+=data.copy(proof,cursor,5);
            phase="upload";
            break;
          case 5:
            assert.equal(phase,"upload");
            assert.equal(cursor,proof.length);
            assert.deepEqual(accounts.slice(1,3),[key,f.stage]);
            phase="freeze";
            break;
          case 6:
            assert.ok(["freeze","verify"].includes(phase));
            assert.deepEqual(accounts.slice(0,2),[key,f.stage]);
            phase="verify";
            break;
          default: throw new Error("Unknown verifier opcode");
        }
      }
    }
    rows.push({stage:t.meta.postBalances[index],phase,cu:t.meta.computeUnitsConsumed,fee:t.meta.fee,end:cursor});
  }
  assert.equal(phase,"settle");
  const circuit=gunzipSync(readFileSync("../crates/dreggference-wire/artifacts/pool5_joinsplit_d12.wprg.gz"));
  const vk=Buffer.alloc(circuit.length+8);
  vk.writeUInt32LE(circuit.length);
  circuit.copy(vk,4);
  const wasm=readFileSync("public/dregg_explorer.wasm");
  assert.equal(await replay(wasm,f.receipt,vk,proof),0);
  const archive={rows,sha256:sha(proof)};
  const data=JSON.stringify({transaction,pool,history,paths,status,archive,key});
  writeFileSync("public/transfer-devnet.json",data);
  writeFileSync("public/transfer-vk.bin",vk);
  writeFileSync("public/transfer-proof.bin",proof);
  console.log("Verified",proof.length,"bytes across",rows.length,"transactions. Proof",sha(proof),"capture",sha(data));
} finally { await server.close(); }
