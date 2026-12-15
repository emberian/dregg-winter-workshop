// Two groups of independently proved payment packets on local Osaka.
// Each sender closes before the relay sees any packet. Only the recipient's
// retained invoice and a fresh wallet are used for recovery.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";


const gas = r => Number(BigInt(r.gasUsed));
const sum = values => values.reduce((a,b)=>a+b,0);

// Browser code. Only the public statement and proof leave each context.
async function prove({address,invoice,i,schedule,exit}) {
  const { VaultWasm } = await import("/src/vault.ts");
  const { readEvmSnapshot } = await import("/src/evm-snapshot.ts");
  const { randomBytes, bytesToHex, hexToBytes } = await import("/src/encoding.ts");
  const {vault,ownerRoot}=window.fixture;
  if (!(vault instanceof VaultWasm)) throw new Error("wrong wallet");
  const asset=new Uint8Array(32);
  const note=(amount,salt=randomBytes(24))=>({amount,salt,ownerRoot});
  const paid={amount:200n,salt:new Uint8Array(invoice.salt),ownerRoot:hexToBytes(invoice.owner,32)};
  if (exit && bytesToHex(ownerRoot)!==invoice.owner) throw new Error("wrong recipient");
  const cm=await vault.evmCommitment(asset,paid);
  const s=await readEvmSnapshot({ request:window.snapshotRpc },vault,address,0n,
    exit ? {invoice:cm} : [2*i,2*i+1]);
  if (s.state!=="verified") throw new Error("incomplete snapshot");
  if (exit && bytesToHex(cm)!==bytesToHex(s.commitments[0])) throw new Error("missing note");
  const started=performance.now();
  const {statement,proofBytes}=await vault.proveEvm({
    asset,root:s.root,poolScope:s.poolScope,memoHash:randomBytes(32),
    inputs:exit ? [{index:s.indices[0],path:s.paths[0],note:paid},
      {index:0,path:s.paths[1],note:note(0n),dummy:true}]
      :s.paths.map((path,k)=>({index:2*i+k,path,note:note(100n,new Uint8Array(24).fill(k+1))})),
    outputs:[exit?note(0n):paid,note(0n),note(0n)],
    withdrawal:exit?200n:0n,recipient:new Uint8Array(20).fill(exit?0x40+i:0)
  },schedule,true);
  if (!exit && bytesToHex(statement.slice(128,160))!==bytesToHex(cm)) throw new Error("wrong payout");
  return {statement:bytesToHex(statement),proof:bytesToHex(proofBytes),ms:performance.now()-started,
    index:s.indices[0]};
}

// A replacement can reconstruct the openings solely from the public record.
async function recover(rpc,word,transaction,book,indices) {
  const tx=await rpc("eth_getTransactionByHash",transaction);
  assert.equal(tx.to,book);
  const bytes=tx.input.slice(2);
  assert.equal(bytes.length,(indices.length===8 ? 16672 : 30336)*2);
  const rows=indices.map(i=>bytes.slice(3040*i,3040*(i+1)));
  const hash=async raw=>(await rpc("web3_sha3","0x"+raw)).slice(2);
  const paths=indices.map(i=>rows[i].slice(2912)+word(i%8));
  let layer=await Promise.all(rows.map(hash));
  for (let depth=0;depth<3;depth++) {
    for (const i of indices) paths[i]+=layer[(i>>depth)^1];
    const next=[];
    for(let j=0;j<layer.length;j+=2) next.push(await hash(layer[j]+layer[j+1]));
    layer=next;
  }
  return {paths,roots:layer.map(x=>"0x"+x)};
}

export async function runBatch({rpc,transact,rows,reopen,vault,sig,word,schedule}) {
  const {rate,book,encode,wireCost,width}=rows.batch;
  const indices=Array.from({length:width},(_,i)=>i);
  const totalValue=200n*BigInt(width);
  const router=rows.verifier;
  const [issuer,successor]=await rpc("eth_accounts");
  assert.notEqual(issuer,successor);
  const balance=async a=>BigInt(await rpc("eth_getBalance",a,"latest"));
  const destinations=indices.map(i=>"0x"+(0x40+i).toString(16).repeat(20));
  const initial=await Promise.all(destinations.map(balance));
  const publish=async()=>gas(await transact(sig("commitRoot()"),"0x0",vault,successor));
  const count=async()=>Number(BigInt(await rpc("eth_call",{to:vault,data:sig("committedLeafCount()")},"latest")));
  const invoices=[];
  const funding=[];
  for(const i of indices) {
    const buyer=await reopen(100+i);
    const salt=await buyer.page.evaluate(()=>[...crypto.getRandomValues(new Uint8Array(24))]);
    invoices.push({salt,owner:buyer.owner});
    await buyer.page.context().close();
    const wallet=await reopen(30+i);
    for(const k of [1,2]) {
      const data=sig("depositEth(bytes32,bytes32,bytes24)")+wallet.owner+word(0)
        +k.toString(16).padStart(2,"0").repeat(24)+"00".repeat(8);
      funding.push(gas(await transact(data,"0x64",vault)));
    }
    await wallet.page.context().close();
  }
  const depositRoot=await publish();
  assert.equal(await count(),width*2);
  assert.equal(await balance(vault),totalValue);
  const reports=[];
  const refuse=async (to,data)=>assert.rejects(
    ()=>rpc("eth_call",{to,data,gas:"0x1000000"},"latest"),/revert/i);
  const script=fileURLToPath(new URL("../../scripts/p3_joint.py",import.meta.url));
  for(const exit of [false,true]) {
    const packets=[];
    for(const i of indices) {
      const wallet=await reopen((exit?100:30)+i);
      const packet=await wallet.page.evaluate(prove,{address:vault,invoice:invoices[i],i,schedule,exit});
      await wallet.page.context().close();
      if(exit) assert.equal(packet.index,width*2+3*i);
      assert.equal(Buffer.from(packet.proof.slice(0,16),"hex").toString(),"DWWP3N01");
      packets.push(packet);
    }
    const solo=packets.map(p=>encode("spend(bytes,bytes)",p.statement,p.proof));
    const before=await rpc("evm_snapshot");
    const control=[];
    for (const data of solo) control.push(gas(await transact(data,"0x0",router,successor)));
    const ordinaryPublication=await publish();
    assert.equal(await balance(vault),exit?0n:totalValue);
    assert.equal(await rpc("evm_revert",before),true);
    const relayStart=performance.now();
    const candidate="0x"+execFileSync("python3",["-B",script,String(rate),process.env.P3_AXIS_PROVER],
      {input:JSON.stringify(packets.map(p=>[p.statement,p.proof.slice(16,5696)])),encoding:"utf8",
       stdio:["pipe","pipe","inherit"]}).trim();
    const relayMs=Math.round(performance.now()-relayStart);
    const change=(s,pos)=>s.slice(0,pos)+(s[pos]==="0"?"1":"0")+s.slice(pos+1);
    await refuse(book,change(candidate,2+2*1456+63));
    await refuse(book,change(candidate,candidate.length-1));
    const receipt=await transact(candidate,"0x0",book,issuer);
    assert.equal(receipt.logs.length,width/8);
    const {paths,roots}=await recover(rpc,word,receipt.transactionHash,book,indices);
    assert.deepEqual(receipt.logs.map(l=>l.topics[1]),roots);
    assert.equal(await balance(vault),totalValue);
    assert.equal(await count(),width*(exit?5:2));
    const via=(i,path,proof=packets[i].proof)=>encode("spendViaBook(bytes,bytes)",
      packets[i].statement,proof.slice(0,5696)+path+proof.slice(5696));
    const calls=indices.map(i=>via(i,paths[i]));
    await refuse(router,via(0,paths[1]));
    for (const k of [63,127,191,192,383]) await refuse(router,via(0,change(paths[0],k)));
    for (const k of [17,5689,6100,packets[0].proof.length-1])
      await refuse(router,via(0,paths[0],change(packets[0].proof,k)));
    // Same packet can still take the direct path after publication.
    // A stale first row does not lock any other row.
    const race=await rpc("evm_snapshot");
    await transact(solo[0],"0x0",router,successor);
    const stale=await transact(calls[0],"0x0",router,successor,"0x0");
    assert.equal(stale.logs.length,0);
    for (const call of calls.slice(1)) await transact(call,"0x0",router,successor);
    await publish();
    assert.equal(await count(),width*(exit?8:5));
    assert.equal(await balance(vault),exit?0n:totalValue);
    assert.equal(await rpc("evm_revert",race),true);
    const spends=[];
    for (const call of calls) {
      const paid=await transact(call,"0x0",router,successor);
      spends.push(wireCost(call,gas(paid)));
    }
    assert.equal(gas(stale),spends[0].floor);
    await refuse(router,calls[0]);
    await refuse(router,solo[0]);
    const publication=await publish();
    assert.equal(await count(),width*(exit?8:5));
    assert.equal(await balance(vault),exit?0n:totalValue);
    const total=gas(receipt)+sum(spends.map(w=>w.gas))+publication;
    const report={exit,rate,relayMs,scope:"DirectP3Lab",roots,batch:wireCost(candidate,gas(receipt)),
      spends,publication,total,perPayment:total/width,control,ordinaryPublication,
      controlTotal:sum(control)+ordinaryPublication,staleGas:gas(stale),
      proofBytes:packets.map(p=>p.proof.length/2),walletMs:packets.map(p=>Math.round(p.ms))};
    console.log(JSON.stringify(report));
    reports.push(report);

  }
  for(const i of indices) assert.equal(await balance(destinations[i])-initial[i],200n);
  const throughExit=sum(reports.map(r=>r.total));
  console.log(JSON.stringify({batchSettled:true,rate,width,funding,depositRoot,throughExit,
    perPaymentThroughExit:throughExit/width,controlThroughExit:sum(reports.map(r=>r.controlTotal)),
    allPaidWei:Number(totalValue),emptyReserves:true}));
}
