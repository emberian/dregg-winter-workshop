// Local test automation only. Wallet Wasm issues all proofs, Lean emits all
// payment verification runtimes. Test credentials only. See pool5-exit-funded.md.
import assert from "node:assert/strict";
import {execFileSync,spawn} from "node:child_process";
import {mkdtempSync,readFileSync,rmSync,writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {resolve,join} from "node:path";
import {createInterface} from "node:readline";
import {randomBytes} from "node:crypto";
import {keccak_256} from "@noble/hashes/sha3.js";

const [planPath,wasm,verifier,modules,reportPath] = process.argv.slice(2);
assert.ok(reportPath,"Expected atomic plan, Wasm, native verifier, Lean module directory and fresh report path");
const plan=JSON.parse(readFileSync(planPath));
assert.ok(plan.atomicPublication && plan.profile==="DWWP3S03" && plan.rate===8);
assert.equal(plan.nonce,0);
assert.equal(plan.chainId,31337);
const {vault,verifier:router,spendVkDigest:vk}=plan;
const names=["ring","transcript","merkle","fold","constraints","pcs","regular","book","ordinary","air","router"];
const hex=b=>"0x"+Buffer.from(b).toString("hex");
const bytes=h=>Buffer.from(h.slice(2),"hex");
const hash=b=>hex(keccak_256(b));
const selector=name=>hash(Buffer.from(name)).slice(0,10);
const word=x=>BigInt(x).toString(16).padStart(64,"0");
const gas=r=>Number(r.gasUsed);
const dest=hex(randomBytes(20));
const tmp=mkdtempSync(join(tmpdir(),"private-fund-"));
const anvil=spawn("anvil",["--host","127.0.0.1","--port","0","--hardfork","osaka","--enable-tx-gas-limit"]);
let port,accounts;
async function rpc(method,...params) {
  const res=await fetch("http://127.0.0.1:"+port,{method:"POST",redirect:"error",
    signal:AbortSignal.timeout(30000),headers:{"Content-Type":"application/json"},
    body:JSON.stringify({jsonrpc:"2.0",id:1,method,params})});
  const {result,error}=await res.json();
  assert.equal(error,undefined,error?.message);
  return result;
}
const call=(to,data)=>rpc("eth_call",{to,data,gas:"0x1000000"},"latest");
const view=(name,arg="")=>call(vault,selector(name)+arg);
const balance=async addr=>BigInt(await rpc("eth_getBalance",addr,"latest"));
async function send(index,data,to,value=0,ok=true) {
  const tx=await rpc("eth_sendTransaction",{from:accounts[index],data,to,
    gas:"0x1000000",value:"0x"+BigInt(value).toString(16)});
  let r;
  for(let i=0;i<100;i++){
    r=await rpc("eth_getTransactionReceipt",tx);
    if(r) break;
    await new Promise(resolve=>setTimeout(resolve,20));
  }
  assert.ok(r,"Unmined local transaction");
  assert.equal(r.status,ok?"0x1":"0x0",tx);
  if(!ok) assert.deepEqual(r.logs,[]);
  return r;
}
const control=(op,deployment)=>JSON.parse(execFileSync(process.execPath,["scripts/p3-exit-private-control.mjs",
  resolve(wasm),op,vault,router,vk,dest,port,...(deployment?[JSON.stringify(deployment)]:[])],{encoding:"utf8",timeout:360000})).result;
const extra={};
const artifact=(name,ext)=>readFileSync(join(modules,name+"."+ext));
async function deploy(dual) {
  const setup={};
  async function create(name,data,address,pin) {
    const r=await send(0,data);
    if(address) assert.equal(r.contractAddress,address);
    const code=bytes(await rpc("eth_getCode",r.contractAddress,"latest"));
    assert.ok(code.length>0 && code.length<=24576);
    assert.equal(hash(code),pin,name);
    setup[name]=gas(r);
    return r.contractAddress;
  }
  const txs=plan.txs;
  assert.deepEqual(txs.map(t=>t.name),[...names,"bootstrap"]);
  for(const {name,data,address,runtimeHash} of txs) {
    if(dual && name==="router") {
      await create(name,hex(artifact(name,"bin")),router,hash(artifact(name,"runtime")));
    } else if(dual && name==="bootstrap") {
      // Pin the new router in the ordinary constructor's dependency list.
      const old=txs.slice(0,11).map(tx=>tx.runtimeHash.slice(2)).join("")+word(28*32);
      const next=txs.slice(0,10).map(tx=>tx.runtimeHash.slice(2)).join("")+
        hash(artifact("router","runtime")).slice(2)+word(28*32);
      assert.equal(data.split(old).length,2);
      await create(name,data.replace(old,next),address,runtimeHash);
    } else await create(name,data,address,runtimeHash);
  }
  if(dual) for(const name of names.slice(0,-1))
    extra[name]=await create("exit_"+name,hex(artifact(name,"bin")),null,hash(artifact(name,"runtime")));
  assert.equal(hash(bytes(await rpc("eth_getCode",vault,"latest"))),plan.contracts.at(-1).runtimeHash);
  assert.equal(await view("poolScope()"),plan.scope);
  assert.equal(await view("proofVerifier()"),"0x"+word(router));
  assert.equal(await view("spendVkDigest()"),vk);
  return setup;
}
async function reserve(n) {
  assert.equal(await balance(vault),BigInt(n));
  assert.equal(BigInt(await view("vaultLiability(bytes32)",word(0))),BigInt(n));
}
const deposit=(owner,salt,value)=>send(1,selector("depositEthAndCommit(bytes32,bytes32,bytes24)")+
  owner.slice(2)+word(0)+salt.toString(16).repeat(24)+"00".repeat(8),vault,value);

async function meter(receipt,data) {
  const labels=new Map(plan.contracts.map(c=>[c.address,c.name]));
  for(const [key,address] of Object.entries(extra)) labels.set(address,"exit_"+key);
  labels.set(router,"callback");
  labels.set(dest,"payout");
  const inclusiveCalls={};
  function visit(frame) {
    for(const child of frame.calls??[]) {
      const name=labels.get(child.to.toLowerCase());
      assert.ok(name);
      inclusiveCalls[name]=(inclusiveCalls[name]??0)+gas(child);
      visit(child);
    }
  }
  visit(await rpc("debug_traceTransaction",receipt.transactionHash,{tracer:"callTracer"}));
  const tx=bytes(data), n=tx.length,z=tx.filter(x=>x===0).length;
  const floor=21000+40*n-30*z;
  assert.ok(gas(receipt)>=floor && gas(receipt)<=2**24 && inclusiveCalls.vault && inclusiveCalls.callback);
  return {gas:gas(receipt),calldataBytes:n,zeroBytes:z,intrinsic:21000+16*n-12*z,floor,inclusiveCalls};
}

function events(r,req) {
  const [spent,memo,delivery]=r.logs;
  assert.equal(r.logs.length,3);
  const compact=bytes(req).fill(0,128,224);
  const encoded=hex(compact).slice(2);
  const field=i=>"0x"+encoded.slice(64*i,64*i+64);
  const digest=hash(Buffer.concat([Buffer.from("DRGPOOL5/EVM/SPEND/v1"),
    compact.subarray(0,256),compact.subarray(272,288),compact.subarray(300)]));
  function event(log,address,signature,topics,data) {
    assert.equal(log.address,address);
    assert.deepEqual(log.topics,[hash(Buffer.from(signature)),...topics]);
    assert.equal(log.data,"0x"+data);
  }
  event(spent,vault,"ShieldedSpend(bytes32,bytes32,bytes32,uint128,address)",
    [field(2),field(3),field(7)],encoded.slice(512,640));
  event(memo,vault,"SpendMemo(bytes32,bytes32)",[field(2)],field(10).slice(2));
  event(delivery,router,"Delivery(bytes32,bytes32,bytes)",[digest,field(10)],word(32)+word(352)+encoded);
}

async function run() {
  assert.equal(await rpc("eth_chainId"),"0x7a69");
  assert.match(await rpc("web3_clientVersion"),/anvil/i);
  accounts=await rpc("eth_accounts");
  assert.equal(accounts[0],plan.deployer);
  const initial=await rpc("evm_snapshot");
  const originalSetup=await deploy(false);
  const {alice,other}=control("owners");
  await deposit(alice,17,1003);
  await reserve(1003);
  console.log("Funding encrypted transfer with S03 Wasm");
  const {data:transfer,timings:sendTiming}=control("send");
  // Recheck the Wasm packet using only the two public ABI arguments.
  const calldata=bytes(transfer);
  const arg=i=>{
    const wordAt=p=>Number(BigInt(hex(calldata.subarray(p,p+32))));
    const start=4+wordAt(4+32*i);
    return calldata.subarray(start+32,start+32+wordAt(start));
  };
  assert.equal(hex(arg(0).subarray(320)),hash(arg(1)));
  writeFileSync(join(tmp,"request"),arg(0));
  writeFileSync(join(tmp,"proof"),arg(2));
  execFileSync(resolve(verifier),["verify-transfer",tmp],{stdio:"inherit"});
  const originalSend=gas(await send(1,transfer,router));
  await reserve(1003);
  console.log("Recovering in a fresh wallet and proving S03 and ExitP withdrawals");
  const {timings:comparison,...packets}=control("withdraw");
  const {ordinary,private:specialized}=packets;
  assert.equal(ordinary.req,specialized.req);
  for(const p of Object.values(packets)) {
    const data=bytes(p.data);
    const offset=p===ordinary?132:100;
    assert.equal(data.readUInt32BE(offset-4),352);
    assert.deepEqual(data.subarray(offset,offset+352),bytes(p.req));
    assert.equal(p.data.slice(0,10),selector(p===ordinary?"spendDelivered(bytes,bytes,bytes)":"exitPrivate(bytes,bytes)"));
  }
  const originalReceipt=await send(2,ordinary.data,router);
  events(originalReceipt,ordinary.req);
  const originalExit=gas(originalReceipt);
  await reserve(264);
  assert.equal(await balance(dest),739n);
  assert.equal(control("spent").spendable,0);
  console.log("Ordinary exit paid",originalExit);
  assert.ok(await rpc("evm_revert",initial));
  const setup=await deploy(true);
  const funding={deposit:gas(await deposit(alice,17,1003)),
    transfer:gas(await send(1,transfer,router))};
  const root=await view("currentRoot()");
  assert.equal(root,hex(bytes(ordinary.req).subarray(32,64)));
  assert.equal(await view("committedLeafCount()"),"0x"+word(4));
  await reserve(1003);
  // Exercise the same full withdrawal action that the opt-in wallet UI uses.
  // It discovers the funded note from scratch and creates a fresh dummy.
  const contracts=plan.contracts.map(c=>c.name==="router"?
    {...c,runtimeHash:hash(artifact("router","runtime"))}:c);
  for (const [name,address] of Object.entries(extra))
    contracts.push({name:"exit_"+name,address,runtimeHash:hash(artifact(name,"runtime"))});
  const deployment={chainId:31337,rate:8,profile:plan.profile,atomicPublication:true,
    vault,verifier:router,scope:plan.scope,spendVkDigest:vk,exitP:true,contracts};
  const resalted=packets.resalted=control("wallet-exit",deployment);
  assert.equal(resalted.req.slice(0,194),ordinary.req.slice(0,194));
  assert.equal(resalted.req.slice(258),ordinary.req.slice(258));
  assert.equal(resalted.data.slice(0,10),selector("exitPrivate(bytes,bytes)"));
  // All spends refer to the preceding root. A third party submits them.
  funding.laterDeposit=gas(await deposit(other,41,7));
  const active=await view("currentRoot()");
  assert.notEqual(root,active);
  assert.equal(await view("knownRoots(bytes32)",root.slice(2)),"0x"+word(1));
  const burns=[ordinary.req.slice(130,194),ordinary.req.slice(194,258),resalted.req.slice(194,258)];
  assert.equal(control("recover").nullifier,"0x"+burns[0]);
  assert.equal(new Set(burns).size,3);
  async function state(name) {
    await reserve(name?271:1010);
    assert.equal(await balance(dest),name?739n:0n);
    assert.equal(await view("currentRoot()"),active);
    assert.equal(await view("committedLeafCount()"),"0x"+word(5));
    assert.equal(await view("nextLeafIndex()"),"0x"+word(5));
    const used=await Promise.all(burns.map(n=>view("nullifiers(bytes32)",n)));
    assert.deepEqual(used.map(Number),!name?[0,0,0]:name==="resalted"?[1,0,1]:[1,1,0]);
  }
  const refuse=async data=>gas(await send(2,data,router,0,false));
  const receipts={};
  await state();
  for(const [name,p] of Object.entries(packets)){
    const snap=await rpc("evm_snapshot");
    const r=await send(2,p.data,router);
    events(r,p.req);
    await state(name);
    const result=await meter(r,p.data);
    console.log(name,"paid 739 wei in",result.gas,"gas");
    assert.equal(control("spent").spendable,0);
    result.replayGas={};
    for(const [k,v] of Object.entries(packets)) result.replayGas[k]=await refuse(v.data);
    await state(name);
    receipts[name]=result;
    assert.ok(await rpc("evm_revert",snap));
    await state();
  }

  const {data}=specialized;
  const last=await send(2,data,router);
  events(last,ordinary.req);
  assert.equal(gas(last),receipts.private.gas);
  await state("private");
  return {chain:"Local Osaka Anvil 31337",profile:"ExitP 528 433 rate 8 / S03 rate 8",
    scope:"Same received note and withdrawal statement. Separate payer. Alternate branches.",
    original:{originalSetup,originalSend,originalExit},setup,funding,historicalRoot:true,
    matchingStatementBytes:352,paymentWei:739,remainingWei:271,
    walletTiming:{...sendTiming,...comparison,...resalted.timings},
    walletRuntime:process.env.POOL5_CHROME==="1"?"Chrome Wasm":"Node Wasm",
    ordinaryMinusPrivate:receipts.ordinary.gas-receipts.private.gas,receipts};
}

try {
  port=await new Promise((resolve,reject)=>{
    const lines=createInterface({input:anvil.stdout});
    lines.on("line",line=>{
      const match=/Listening on 127\.0\.0\.1:(\d+)/.exec(line);
      if(match) resolve(match[1]);
    });
    anvil.on("error",reject);
    anvil.on("exit",()=>reject(new Error("Local Anvil exited")));
    setTimeout(()=>reject(new Error("Timed out waiting for Anvil")),10000).unref();
  });
  const report=await run();
  writeFileSync(reportPath,JSON.stringify(report,null,2)+"\n",{flag:"wx"});
  console.log("Saved",report.ordinaryMinusPrivate,"gas");
} finally {
  anvil.kill();
  rmSync(tmp,{recursive:true,force:true});
}
