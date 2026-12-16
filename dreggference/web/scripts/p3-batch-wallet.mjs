// Groups of independently proved payment packets on local Osaka.
// Each sender closes before the relay sees any packet. Encrypted delivery
// reopens from chain history and a fresh wallet without a retained invoice.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";


const gas = r => Number(BigInt(r.gasUsed));
const sum = values => values.reduce((a,b)=>a+b,0);

// Browser code. Only the public statement and proof leave each context.
async function prove({address,router,invoice,i,schedule,exit,delivery,salted,amounts,slot,width,paired,cohort,cash}) {
  const { VaultWasm } = await import("/src/vault.ts");
  const { readEvmSnapshot } = await import("/src/evm-snapshot.ts");
  const { randomBytes, bytesToHex, hexToBytes } = await import("/src/encoding.ts");
  const {vault,ownerRoot}=window.fixture;
  if (!(vault instanceof VaultWasm)) throw new Error("wrong wallet");
  const asset=new Uint8Array(32);
  const note=(amount,salt=randomBytes(24))=>({amount,salt,ownerRoot});
  const provider={request:window.snapshotRpc};
  let paid, s, recipient, second;
  const startIndex=2*(i+cohort*width);
  if (delivery && exit) {
    const {discoverUnspentEvmPayments}=await import("/src/evm-discovery.ts");
    const found=await discoverUnspentEvmPayments(provider,vault,address,router);
    if(found.length!==(paired?2:1)) throw new Error("Unexpected spendable payment count");
    ({note:paid,snapshot:s}=found[0]);
    if (paid.asset.some(x=>x!==0)) throw new Error("Unexpected asset");
    if (paired) {
      second=found[1].note;
      const index=found[1].snapshot.indices[0];
      if (index===s.indices[0] || second.asset.some(x=>x!==0) || second.amount!==BigInt(amounts[slot]))
        throw new Error("Unexpected second payment");
      // Both paths come from a single scan. Keep the wallet's choice of
      // indices local instead of requesting the selected pair from RPC.
      const other=found[1].snapshot;
      if(bytesToHex(s.root)!==bytesToHex(other.root) || bytesToHex(s.poolScope)!==bytesToHex(other.poolScope))
        throw new Error("Inconsistent payment snapshots");
      s={...s,indices:[s.indices[0],index],paths:[s.paths[0],other.paths[0]],
        commitments:[s.commitments[0],other.commitments[0]]};
      if(bytesToHex(await vault.evmCommitment(asset,second))!==bytesToHex(s.commitments[1]))
        throw new Error("Missing second commitment");
    }
  } else {
    if (delivery) {
      recipient=await vault.validateDescriptor(hexToBytes(invoice[0],1728));
      paid={amount:BigInt(amounts[0]),salt:randomBytes(24),ownerRoot:recipient.ownerRoot};
    } else {
      paid={amount:200n,salt:new Uint8Array(invoice.salt),ownerRoot:hexToBytes(invoice.owner,32)};
      if (exit && bytesToHex(ownerRoot)!==invoice.owner) throw new Error("wrong recipient");
    }
    s=await readEvmSnapshot(provider,vault,address,0n,
      exit ? {invoice:await vault.evmCommitment(asset,paid)} : [startIndex,startIndex+1]);
  }
  if (s.state!=="verified") throw new Error("incomplete snapshot");
  const cm=await vault.evmCommitment(asset,paid);
  if (exit && bytesToHex(cm)!==bytesToHex(s.commitments[0])) throw new Error("missing note");
  const outputs=[exit?note(0n):paid,note(0n),note(0n)];
  let memo, memoHash;
  if(delivery) {
    const {evmMemoHash}=await import("/src/evm-discovery.ts");
    const self=await vault.descriptor();
    const receivers=[exit?self:recipient,self,self];
    if(exit && paid.amount!==BigInt(amounts[slot])) throw new Error("Unexpected note amount");
    if(!exit) {
      for(let j=1;j<amounts.length;j++) {
        receivers[j]=await vault.validateDescriptor(hexToBytes(invoice[j],1728));
        outputs[j]={...note(BigInt(amounts[j])),ownerRoot:receivers[j].ownerRoot};
      }
    }
    if (cash) {
      for (const out of outputs) {
        out.ownerRoot=new Uint8Array(32);
        out.salt=new Uint8Array(24);
      }
      memo=new Uint8Array();
    } else memo=await vault.sealEvmMemo(s.poolScope,asset,outputs,receivers,exit?3:1);
    memoHash=evmMemoHash(memo);
  } else memoHash=randomBytes(32);
  const spend={
    asset,root:s.root,poolScope:s.poolScope,memoHash,
    inputs:exit ? [{index:s.indices[0],path:s.paths[0],note:paid},
      second?{index:s.indices[1],path:s.paths[1],note:second}:{index:0,path:s.paths[1],note:note(0n),dummy:true}]
      :s.paths.map((path,k)=>({index:startIndex+k,path,note:note(100n,new Uint8Array(24).fill(k+1))})),
    outputs,
    withdrawal:exit?paid.amount+(second?.amount??0n):0n,recipient:new Uint8Array(20).fill(exit?0x40+i+slot*width:0)
  };
  // Keep the note openings, memo and statement fixed. Each call draws new
  // proof entropy in the direct wallet. Only local rank refusals qualify.
  const started=performance.now();
  let attempts=0, result;
  for(;;) {
    attempts++;
    try {
      result=await vault.proveEvm(spend,schedule,true);
      break;
    } catch(error) {
      if(!salted || attempts>=3 || error.message!=="Local disclosure check declined this proof") throw error;
    }
  }
  const ms=performance.now()-started;
  const {statement,proofBytes}=result;
  const stats=await vault.stats();
  if(vault.prover.mode==="mt" && !stats.threadHighWater) throw new Error("No prover worker ran");
  if (!exit && bytesToHex(statement.slice(128,160))!==bytesToHex(cm)) throw new Error("wrong payout");
  return {statement:bytesToHex(statement),proof:bytesToHex(proofBytes),ms,attempts,
    walletMemoryBytes:stats.memoryBytes,threads:vault.prover.threads,workerHighWater:stats.threadHighWater,
    index:s.indices[0],secondIndex:second?s.indices[1]:undefined,memo:memo?bytesToHex(memo):undefined};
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
  const {rate,book,encode,wireCost,width,envelope}=rows.batch;
  const salted=!!rows.salted;
  const indices=Array.from({length:width},(_,i)=>i);
  const cashOut=process.env.P3_CASH_OUT==="1";
  const paired=process.env.P3_PAIR_NOTES==="1";
  const cohorts=paired?2:1;
  const totalValue=200n*BigInt(width*cohorts);
  const router=rows.verifier;
  const delivery=rows.delivery;
  // Local prepaid-attempt model. Funding and deployment have separate budgets.
  const caps={certificate:width===16?15_000_000:10_000_000,solo:rate===8?13_000_000:14_000_000,
    row:rate===8?8_000_000:9_000_000,publication:150_000,feeWei:758_122_594};
  const single=sig("spendDelivered(bytes,bytes,bytes)");
  const shared=sig("spendDeliveredViaBook(bytes,bytes,bytes)");
  const rootCall=sig("commitRoot()");
  const attempt=async (data,value,to,who,status)=>{
    if(!delivery) return transact(data,value,to,who,status);
    assert.equal(value,"0x0");
    const limit=to===book?caps.certificate:to===vault&&data===rootCall?caps.publication
      :to===router&&data.startsWith(single)?caps.solo:to===router&&data.startsWith(shared)?caps.row:0;
    assert.ok(limit);
    const r=await transact(data,value,to,who,status,{gas:"0x"+limit.toString(16),
      maxFeePerGas:"0x"+caps.feeWei.toString(16),maxPriorityFeePerGas:"0x0"});
    const submitted=await rpc("eth_getTransactionByHash",r.transactionHash);
    assert.equal(Number(BigInt(submitted.gas)),limit);
    assert.equal(Number(BigInt(submitted.maxFeePerGas)),caps.feeWei);
    assert.ok(gas(r)<=limit && BigInt(r.effectiveGasPrice)<=BigInt(caps.feeWei));
    return r;
  };
  const [issuer,successor]=await rpc("eth_accounts");
  assert.notEqual(issuer,successor);
  const balance=async a=>BigInt(await rpc("eth_getBalance",a,"latest"));
  const split=process.env.P3_SPLIT==="1";
  const amounts=(split || paired) ? [80,70,50] : [200];
  // Each synthetic wallet has an independent test credential. Slot 2 is
  // change in split mode and a third outside recipient in paired mode.
  const credential=(i,slot)=>100+i+slot*width;
  const destinations=Array.from({length:width*amounts.length},(_,i)=>"0x"+(0x40+i).toString(16).repeat(20));
  const initial=await Promise.all(destinations.map(balance));
  const publish=async()=>gas(await attempt(rootCall,"0x0",vault,successor));
  const count=async()=>Number(BigInt(await rpc("eth_call",{to:vault,data:sig("committedLeafCount()")},"latest")));
  const invoices=[];
  const funding=[];
  for(const i of indices) {
    const descriptors=[];
    for(const slot of amounts.keys()) {
      const buyer=await reopen(credential(i,slot));
      if (delivery) {
        descriptors.push(await buyer.page.evaluate(async()=>{
          const {bytesToHex}=await import("/src/encoding.ts");
          return bytesToHex((await window.fixture.vault.descriptor()).raw);
        }));
      } else {
        const salt=await buyer.page.evaluate(()=>[...crypto.getRandomValues(new Uint8Array(24))]);
        invoices.push({salt,owner:buyer.owner});
      }
      await buyer.page.context().close();
    }
    if(delivery) invoices.push(descriptors);
  }
  for(let i=0;i<width*cohorts;i++) {
    const wallet=await reopen(30+i);
    for(const k of [1,2]) {
      const data=sig("depositEth(bytes32,bytes32,bytes24)")+wallet.owner+word(0)
        +k.toString(16).padStart(2,"0").repeat(24)+"00".repeat(8);
      funding.push(gas(await transact(data,"0x64",vault)));
    }
    await wallet.page.context().close();
  }
  const depositRoot=await publish();
  const deposits=width*cohorts*2;
  assert.equal(await count(),deposits);
  assert.equal(await balance(vault),totalValue);
  const reports=[];
  const refuse=async (to,data)=>assert.rejects(
    ()=>rpc("eth_call",{to,data,gas:"0x1000000"},"latest"),/revert/i);
  const script=fileURLToPath(new URL("../../scripts/p3_joint.py",import.meta.url));
  let remaining=totalValue;
  for(let slot=-cohorts;slot<amounts.length;slot++) {
    const exit=slot>=0;
    const cohort=exit ? 0 : slot+cohorts;
    if(exit) remaining-=BigInt(amounts[slot]*width*cohorts);
    const cash=cashOut && exit;
    const priorCount=deposits+width*3*reports.length;
    const expectedCount=priorCount+(cash?0:width*3);
    const publishPhase=async()=>{
      if(!cash) return publish();
      const next=await rpc("eth_call",{to:vault,data:sig("nextLeafIndex()")},"latest");
      assert.equal(Number(BigInt(next)),priorCount);
      return 0;
    };
    const packets=[];
    for(const i of indices) {
      const wallet=await reopen(exit?credential(i,slot):30+i+cohort*width);
      const packet=await wallet.page.evaluate(prove,{address:vault,router,invoice:exit&&delivery?undefined:invoices[i],i,schedule,exit,delivery,salted,amounts,slot,width,paired,cohort,cash});
      await wallet.page.context().close();
      if(exit) {
        const index=deposits+3*i+slot;
        if(paired) assert.deepEqual([packet.index,packet.secondIndex].sort((a,b)=>a-b),[index,index+3*width]);
        else assert.equal(packet.index,index);
      }
      assert.equal(Buffer.from(packet.proof.slice(0,16),"hex").toString(),envelope);
      packets.push(packet);
    }
    const solo=packets.map(p=>delivery
      ?encode("spendDelivered(bytes,bytes,bytes)",p.statement,p.memo,p.proof)
      :encode("spend(bytes,bytes)",p.statement,p.proof));
    if(delivery) {
      const p=packets[0];
      await refuse(router,encode("spend(bytes,bytes)",p.statement,p.proof));
      await refuse(router,encode("spendDelivered(bytes,bytes,bytes)",p.statement,cash?"00":packets[1].memo,p.proof));
    }
    const before=await rpc("evm_snapshot");
    const control=[];
    for (const data of solo) control.push(gas(await attempt(data,"0x0",router,successor)));
    const ordinaryPublication=await publishPhase();
    assert.equal(await balance(vault),remaining);
    assert.equal(await rpc("evm_revert",before),true);
    const relayStart=performance.now();
    const candidate="0x"+execFileSync("python3",["-B",script,String(rate),process.env.P3_AXIS_PROVER,...(salted?["--salted"]:[])],
      {input:JSON.stringify(packets.map(p=>[p.statement,p.proof.slice(16,5696)])),encoding:"utf8",
       stdio:["pipe","pipe","inherit"]}).trim();
    const relayMs=Math.round(performance.now()-relayStart);
    const change=(s,pos)=>s.slice(0,pos)+(s[pos]==="0"?"1":"0")+s.slice(pos+1);
    await refuse(book,change(candidate,2+2*1456+63));
    await refuse(book,change(candidate,candidate.length-1));
    const receipt=await attempt(candidate,"0x0",book,issuer);
    assert.equal(receipt.logs.length,width/8);
    const {paths,roots}=await recover(rpc,word,receipt.transactionHash,book,indices);
    assert.deepEqual(receipt.logs.map(l=>l.topics[1]),roots);
    assert.equal(await balance(vault),remaining+(exit?BigInt(amounts[slot]*width*cohorts):0n));
    assert.equal(await count(),priorCount);
    const via=(i,path,proof=packets[i].proof,memo=packets[i].memo)=>{
      const body=proof.slice(0,5696)+path+proof.slice(5696);
      return delivery ? encode("spendDeliveredViaBook(bytes,bytes,bytes)",packets[i].statement,memo,body)
        :encode("spendViaBook(bytes,bytes)",packets[i].statement,body);
    };
    if(delivery) {
      await refuse(router,via(0,paths[0],packets[0].proof,cash?"00":packets[1].memo));
      const p=packets[0];
      await refuse(router,encode("spendViaBook(bytes,bytes)",p.statement,p.proof.slice(0,5696)+paths[0]+p.proof.slice(5696)));
    }
    const calls=indices.map(i=>via(i,paths[i]));
    if(salted) {
      const {proof}=packets[0];
      const [a,b,c]=rate===5?[43,31,22]:[27,22,17];
      const salts=2848+3256+3624+128*a+384*(b+c);
      // Insert the book path after changing each tree's original salt bytes.
      for(const offset of [salts,salts+64*a,salts+64*(a+b)]) {
        await refuse(router,via(0,paths[0],change(proof,2*offset)));
      }
      const oldEnvelope=Buffer.from("DWWP3N01").toString("hex")+proof.slice(16);
      await refuse(router,via(0,paths[0],oldEnvelope));
    }
    await refuse(router,via(0,paths[1]));
    for (const k of [63,127,191,192,383]) await refuse(router,via(0,change(paths[0],k)));
    for (const k of [17,5689,6100,packets[0].proof.length-1])
      await refuse(router,via(0,paths[0],change(packets[0].proof,k)));
    // Same packet can still take the direct path after publication.
    // A stale first row does not lock any other row.
    const race=await rpc("evm_snapshot");
    await attempt(solo[0],"0x0",router,successor);
    const stale=await attempt(calls[0],"0x0",router,successor,"0x0");
    assert.equal(stale.logs.length,0);
    for (const call of calls.slice(1)) await attempt(call,"0x0",router,successor);
    await publishPhase();
    assert.equal(await count(),expectedCount);
    assert.equal(await balance(vault),remaining);
    assert.equal(await rpc("evm_revert",race),true);
    const spends=[];
    for (const call of calls) {
      const paid=await attempt(call,"0x0",router,successor);
      spends.push(wireCost(call,gas(paid)));
    }
    assert.equal(gas(stale),spends[0].floor);
    await refuse(router,calls[0]);
    await refuse(router,solo[0]);
    const publication=await publishPhase();
    assert.equal(await count(),expectedCount);
    assert.equal(await balance(vault),remaining);
    const total=gas(receipt)+sum(spends.map(w=>w.gas))+publication;
    const report={exit,cash,slot,rate,salted,relayMs,scope:"DirectP3Lab",roots,batch:wireCost(candidate,gas(receipt)),
      attempts:packets.map(p=>p.attempts),walletMemoryBytes:packets.map(p=>p.walletMemoryBytes),
      threads:packets.map(p=>p.threads),workerHighWater:packets.map(p=>p.workerHighWater),
      spends,publication,total,perPayment:total/width,control,ordinaryPublication,
      controlTotal:sum(control)+ordinaryPublication,staleGas:gas(stale),
      proofBytes:packets.map(p=>p.proof.length/2),walletMs:packets.map(p=>Math.round(p.ms))};
    console.log(JSON.stringify(report));
    reports.push(report);

  }
  for(const i of destinations.keys())
    assert.equal(await balance(destinations[i])-initial[i],BigInt(amounts[Math.floor(i/width)]*cohorts));
  if(delivery) for(const slot of amounts.keys()) {
    for(const i of indices) {
      const wallet=await reopen(credential(i,slot));
      const counts=await wallet.page.evaluate(async({address,router})=>{
        const {discoverEvmPayments,discoverUnspentEvmPayments}=await import("/src/evm-discovery.ts");
        const args=[{request:window.snapshotRpc},window.fixture.vault,address,router];
        return [(await discoverEvmPayments(...args)).length,(await discoverUnspentEvmPayments(...args)).length];
      },{address:vault,router});
      await wallet.page.context().close();
      assert.deepEqual(counts,[cohorts,0]);
    }
  }
  const throughExit=sum(reports.map(r=>r.total));
  console.log(JSON.stringify({batchSettled:true,rate,width,salted,cashOut,split,paired,amounts,funding,depositRoot,throughExit,
    ...(delivery?{encryptedDelivery:true,caps,invoiceRetained:false,coldScans:destinations.length,spentRescans:destinations.length,memoBytes:6386}:{}),
    ...(paired ? {incomingNotes:destinations.length*cohorts,withdrawals:destinations.length}
               : {perPaymentThroughExit:throughExit/width}),
    controlThroughExit:sum(reports.map(r=>r.controlTotal)),
    allPaidWei:Number(totalValue),emptyReserves:true}));
}
