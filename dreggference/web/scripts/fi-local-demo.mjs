// Local integration of the production Fi frontend, Rust gateway and Osaka.
// The only RPC capability comes from the harness's private Anvil instance.
import assert from "node:assert/strict";
import {spawn} from "node:child_process";
import {cpSync,copyFileSync,mkdirSync,readFileSync,writeFileSync} from "node:fs";
import {join} from "node:path";
import {createInterface} from "node:readline";
import {build} from "vite";

export async function installDemo({plan,rpc,mined,digest,bytes,dir}) {
  assert.equal(await rpc("eth_chainId"),"0x7a69");
  assert.match(await rpc("web3_clientVersion"),/anvil/i);
  const [from,alice,bob]=await rpc("eth_accounts");
  assert.equal(plan.deployer,from);
  const contracts=[];
  let deployed;
  assert.equal(plan.exitP,true);
  for(const {name,data,address,runtimeHash} of plan.txs) {
    const r=await mined(await rpc("eth_sendTransaction", {from,data,gas:"0x1000000"}));
    if(address) assert.equal(r.contractAddress,address);
    if(name==="bootstrap") deployed=r;
    contracts.push({name,address:r.contractAddress,runtimeHash});
  }
  contracts.push(plan.contracts.find(c=>c.name==="vault"));
  for (const c of contracts)
    assert.equal(digest(bytes(await rpc("eth_getCode",c.address,"latest"))),c.runtimeHash,c.name);
  const {txs,contracts:_,totalGas,totalGasLimit,...params}=plan;
  const manifest={...params,contracts,
    deploymentBlock:Number(deployed.blockNumber),deploymentHash:deployed.blockHash};
  mkdirSync(dir);
  writeFileSync(join(dir,"ethereum-deployment.json"),JSON.stringify(manifest,null,2)+"\n");
  return {manifest,alice,bob};
}

export async function serveDemo({gateway,tmp,wasmDirectory,pin,lease}) {
  const publicDir=join(tmp,"public"),outDir=join(tmp,"dist");
  cpSync("public",publicDir,{recursive:true});
  for(const name of ["dreggfi_vault.wasm","dreggfi_vault_mt.wasm"])
    copyFileSync(join(wasmDirectory,name),join(publicDir,name));
  copyFileSync(join(tmp,"deployment","ethereum-deployment.json"),join(publicDir,"ethereum-deployment.json"));
  const plugins=[];
  if(lease) {
    writeFileSync(join(tmp,"inference-deployment.json"),JSON.stringify(lease.manifest));
    writeFileSync(join(publicDir,"inference-deployment.json"),JSON.stringify(lease.manifest));
    plugins.push({name:"local-escrow",enforce:"pre",load(id){
      if (id.endsWith("/src/flows/eth-service-pins.json")) return JSON.stringify(lease.pins);
    }});
  }
  // The site talks to this Anvil deployment; the build pins its record (scripts/site-deployment.ts).
  const record=JSON.parse(readFileSync(join(publicDir,"ethereum-deployment.json"),"utf8"));
  const description=join(tmp,"network.json");
  writeFileSync(description,JSON.stringify({schema:"dreggfi-network/1",network:"local-anvil",
    solana:JSON.parse(readFileSync("../fixtures/network/pool5-devnet.json","utf8")).solana,
    ethereum:{chain_id:record.chainId,vault:record.vault,verifier:record.verifier,...(lease&&{inference_escrow:lease.manifest.escrow})}}));
  process.env.VITE_DREGG_NETWORK=description;
  await build({plugins,logLevel:"error",publicDir,cacheDir:join(tmp,"cache"),
    build:{outDir,emptyOutDir:true}});
  if (lease) await (await import("./fi-local-lease.mjs")).localBuyer(lease.pins,outDir,lease.operator);
  const node=spawn(gateway,["--local-wallet",outDir],{stdio:["ignore","pipe","inherit"]});
  try {
    const address=await new Promise((resolve,reject)=>{
      const lines=createInterface({input:node.stdout});
      lines.once("line",resolve);
      node.once("error",reject);
      node.once("exit",code=>reject(new Error("Gateway exited "+code)));
      setTimeout(()=>reject(new Error("Gateway start timeout")),10000).unref();
    });
    assert.match(address,/^http:\/\/127\.0\.0\.1:\d+$/);
    // Use a WebAuthn relying-party hostname mapped to loopback by Chrome.
    const origin=address.replace("127.0.0.1","localhost");
    const served=await fetch(address+"/ethereum-deployment.json",{redirect:"error"});
    assert.deepEqual(Buffer.from(await served.arrayBuffer()),readFileSync(join(publicDir,"ethereum-deployment.json")));
    console.log("Rust gateway serving the production bundle and pinned local manifest",pin);
    return {origin,close:()=>node.kill()};
  } catch(error) {
    node.kill();
    throw error;
  }
}
