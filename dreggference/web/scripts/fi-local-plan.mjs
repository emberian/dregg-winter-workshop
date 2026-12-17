// Assemble local CREATE calls identically for the wallet UI and proof-level
// rehearsal. No transaction or network authority in this module.
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {join} from "node:path";
import {keccak_256} from "@noble/hashes/sha3.js";

const names=["ring","transcript","merkle","fold","constraints","pcs","regular","book","ordinary","air"];
const hex = b => "0x"+Buffer.from(b).toString("hex");
export function localModules(plan, exitDir) {
  assert.equal(plan.chainId,31337);
  assert.equal(plan.nonce,0);
  assert.equal(plan.profile,"DWWP3S03");
  assert.equal(plan.rate,8);
  assert.deepEqual(plan.txs.map(t=>t.name),[...names,"router","bootstrap"]);
  const txs=structuredClone(plan.txs);
  if(!exitDir) return txs;
  assert.equal(plan.atomicPublication,true);
  const read=(name,ext)=>readFileSync(join(exitDir,name+"."+ext));
  const program=name=>({data:hex(read(name,"bin")),runtimeHash:hex(keccak_256(read(name,"runtime")))});
  const router=txs[10], bootstrap=txs[11];
  const hashes=()=>txs.slice(0,11).map(t=>t.runtimeHash.slice(2)).join("")+(28*32).toString(16).padStart(64,"0");
  const old=hashes();
  // The constructor also authenticates the router at deployment.
  assert.equal(bootstrap.data.split(old).length,2);
  Object.assign(router,program("router"));
  bootstrap.data=bootstrap.data.replace(old,hashes());
  for(const name of names) txs.push({name:"exit_"+name,...program(name)});
  return txs;
}
