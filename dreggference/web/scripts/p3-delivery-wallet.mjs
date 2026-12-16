// Both wallets close before discovery. Only public descriptors travel from
// recipient to sender. The recipient keeps no note, salt, invoice or proof.
import assert from "node:assert/strict";

export async function runDelivery({rpc,transact,rows,reopen,vault,sig,word,schedule}) {
  const {encode,wireCost,verifier}=rows;
  const gas=r=>Number(BigInt(r.gasUsed));
  const balance=a=>rpc("eth_getBalance",a,"latest").then(BigInt);
  const cash=process.env.P3_CASH_OUT==="1";
  const split=process.env.P3_SPLIT==="1";
  const payments=split ? [[23,80],[24,70],[25,50]] : [[23,150],[17,50]];
  const [sender,relay,...payers]=await rpc("eth_accounts");
  assert.equal(new Set([sender,relay,...payers.slice(0,payments.length)]).size,2+payments.length);
  const descriptors=[];
  for(const [seed] of payments) {
    if(seed===17) continue;
    const receiver=await reopen(seed);
    descriptors.push(await receiver.page.evaluate(async()=>{
      const {bytesToHex}=await import("/src/encoding.ts");
      return bytesToHex((await window.fixture.vault.descriptor()).raw);
    }));
    await receiver.page.context().close();
  }
  let source=await reopen(17);
  for(const k of [1,2]) await transact(sig("depositEth(bytes32,bytes32,bytes24)")+source.owner+word(0)
    +k.toString(16).padStart(2,"0").repeat(24)+"00".repeat(8),"0x64",vault,sender);
  await transact(sig("commitRoot()"),"0x0",vault);
  const packet=await source.page.evaluate(async({address,descriptors,amounts,schedule})=>{
    const {readEvmSnapshot}=await import("/src/evm-snapshot.ts");
    const {bytesToHex,hexToBytes,randomBytes}=await import("/src/encoding.ts");
    const {evmMemoHash:keccak_256}=await import("/src/evm-discovery.ts");
    const {vault,ownerRoot}=window.fixture;
    const receivers=[];
    for(const descriptor of descriptors) receivers.push(await vault.validateDescriptor(hexToBytes(descriptor,1728)));
    while(receivers.length<3) receivers.push(await vault.descriptor());
    const s=await readEvmSnapshot({request:window.snapshotRpc},vault,address,0n,[0,1]);
    if(s.state!=="verified") throw new Error("Missing funding");
    const note=(amount,owner=ownerRoot)=>({amount,ownerRoot:owner,salt:randomBytes(24)});
    const outputs=receivers.map((receiver,i)=>note(BigInt(amounts[i] ?? 0),receiver.ownerRoot));
    const began=performance.now();
    const memo=await vault.sealEvmMemo(s.poolScope,new Uint8Array(32),outputs,receivers);
    const memoMs=performance.now()-began;
    // A new envelope for identical content must be different.
    const again=await vault.sealEvmMemo(s.poolScope,new Uint8Array(32),outputs,receivers);
    if(bytesToHex(memo)===bytesToHex(again)) throw new Error("Repeated encapsulation");
    const start=performance.now();
    const proof=await vault.proveEvm({asset:new Uint8Array(32),poolScope:s.poolScope,root:s.root,
      inputs:s.paths.map((path,i)=>({index:i,path,note:{amount:100n,ownerRoot,salt:new Uint8Array(24).fill(i+1)}})),
      outputs,withdrawal:0n,recipient:new Uint8Array(20),memoHash:keccak_256(memo)},schedule,true);
    const proofMs=performance.now()-start;
    const stats=await vault.stats();
    if (vault.prover.mode === "mt" && !stats.threadHighWater) throw new Error("No prover worker ran");
    return {statement:bytesToHex(proof.statement),proof:bytesToHex(proof.proofBytes),memo:bytesToHex(memo),
      memoMs,proofMs,walletMemoryBytes:stats.memoryBytes,threads:vault.prover.threads,workerHighWater:stats.threadHighWater};
  },{address:vault,descriptors,amounts:payments.map(([,amount])=>amount),schedule});
  await source.page.context().close();
  source=null;
  const action=(p,m=packet.memo)=>encode("spendDelivered(bytes,bytes,bytes)",p.statement,m,p.proof);
  const refuse=async data=>assert.rejects(()=>rpc("eth_call",{to:verifier,data,gas:"0x1000000"},"latest"),/revert/i);
  const change=s=>(s[0]==="0"?"1":"0")+s.slice(1);
  if(rows.salted) {
    assert.equal(Buffer.from(packet.proof.slice(0,16),"hex").toString(),"DWWP3S03");
    const [a,b,d]=rows.rate===5?[43,31,22]:[27,22,17];
    const start=8+2840+3256+3624+128*a+384*(b+d);
    // S03 sends all row salts contiguously before the path frontiers.
    for(const offset of [start,start+64*a,start+64*(a+b),start+64*(a+b+d)-1]) {
      const pos=offset*2;
      await refuse(action({...packet,proof:packet.proof.slice(0,pos)+change(packet.proof.slice(pos))}));
    }
    await refuse(action({...packet,proof:packet.proof.slice(0,start*2)+packet.proof.slice((start+1)*2)}));
    await refuse(action({...packet,proof:packet.proof.slice(0,start*2)+"00"+packet.proof.slice(start*2)}));
    // Isolate the final statement binding from the router's memo check.
    const {air,pcs}=rows.saltedKernels;
    const read=await rpc("eth_call",{to:air,data:"0x"+packet.statement+packet.proof.slice(16,5696)},"latest");
    assert.equal(read.length,2+1216);
    const opening=read+packet.proof.slice(5696);
    assert.equal(await rpc("eth_call",{to:pcs,data:opening+packet.statement},"latest"),"0x"+word(1));
    await assert.rejects(()=>rpc("eth_call",{to:pcs,data:opening+change(packet.statement)},"latest"),/revert/i);
    const n01=Buffer.from("DWWP3N01").toString("hex")+packet.proof.slice(16);
    await refuse(action({...packet,proof:n01}));
  }
  await refuse(action(packet,change(packet.memo)));
  await refuse(action(packet,packet.memo.slice(2)));
  await refuse(action({...packet,proof:packet.proof.slice(0,-2)+change(packet.proof.slice(-2))}));
  await refuse(encode("spend(bytes,bytes)",packet.statement,packet.proof));
  await refuse(encode("prepare(bytes,bytes)",packet.statement,packet.proof.slice(0,5696)));
  const tx=action(packet);
  const receipt=await transact(tx,"0x0",verifier,relay);
  await refuse(tx);
  const pub=await transact(sig("commitRoot()"),"0x0",vault,relay);
  assert.equal(await balance(vault),200n);

  // The payment relay has finished. Only the newly opened wallet can
  // request its two transactions from its separate local gas account.
  const relayNonce=await rpc("eth_getTransactionCount",relay,"latest");
  async function recover(seed,expected,destination,payer) {
    const wallet=await reopen(seed);
    if (payer && !split) {
      if (cash && seed===23) {
        await wallet.page.exposeFunction("checkPartial", async ({statement,proof})=>{
          // The same proof must pass the complete AIR and PCS before the
          // router refuses to discard its nonempty change commitment.
          const {air,pcs}=rows.saltedKernels;
          const reading=await rpc("eth_call",{to:air,data:"0x"+statement+proof.slice(16,5696)},"latest");
          const answer=await rpc("eth_call",{to:pcs,data:reading+proof.slice(5696)+statement},"latest");
          assert.equal(answer,"0x"+word(1));
          await refuse(action({statement,proof},""));
        });
      }
      let sent=0;
      await wallet.page.exposeFunction("exitProvider",async ({method,params})=>{
        if(method==="eth_chainId" || method==="eth_getTransactionReceipt") return rpc(method,...params);
        assert.equal(method,"eth_sendTransaction");
        const [tx]=params;
        assert.equal(tx.from,payer);
        assert.equal(tx.value,"0x0");
        assert.ok(sent<(cash?1:2));
        assert.equal(tx.to,sent===0?verifier:vault);
        if(!sent) assert.equal(tx.data.slice(0,10),sig("spendDelivered(bytes,bytes,bytes)"));
        else assert.equal(tx.data,sig("commitRoot()"));
        const gas=sent++===0?14_000_000:150_000;
        return rpc(method,{from:payer,to:tx.to,data:tx.data,value:"0x0",gas:"0x"+gas.toString(16)});
      });
    }
    const begin=performance.now();
    const result=await wallet.page.evaluate(async({address,router,schedule,expected,destination,payer,split,cash})=>{
      const {discoverEvmPayments}=await import("/src/evm-discovery.ts");
      const {bytesToHex,randomBytes}=await import("/src/encoding.ts");
      const {evmMemoHash:keccak_256}=await import("/src/evm-discovery.ts");
      const {vault,ownerRoot}=window.fixture;
      const provider={request:window.snapshotRpc};
      const found=await discoverEvmPayments(provider,vault,address,router);
      if (found.length!==(expected===0?0:1)) throw new Error("Wrong recovered count");
      if(!expected) return {found:0};
      const {note,snapshot:s}=found[0];
      // Simulate a distinct spend carrying an unreadable envelope. Pair
      // its router and vault logs so this tests memo handling, not replay.
      const {evmSpendDigest}=await import("/src/evm-discovery.ts");
      const {concatBytes,textBytes}=await import("/src/encoding.ts");
      const hex=b=>"0x"+bytesToHex(b);
      const topic=name=>hex(keccak_256(textBytes(name)));
      const nf0=new Uint8Array(32).fill(31), nf1=new Uint8Array(32).fill(32);
      const junk=new Uint8Array(6386), hash=keccak_256(junk);
      const statement=concatBytes(s.poolScope,s.root,nf0,nf1,new Uint8Array(192),hash);
      const frame=new Uint8Array(6816);
      frame[31]=32;
      new DataView(frame.buffer).setUint32(60,352+junk.length);
      frame.set(statement,64);
      const event={transactionHash:topic("invalid memo fixture"), blockNumber:s.block, blockHash:s.hash};
      const spammed={request:async q=>{
        const v=await window.snapshotRpc(q);
        if(q.method!=="eth_getLogs" || BigInt(q.params[0].toBlock)!==BigInt(s.block)) return v;
        if(q.params[0].address===router) v.unshift({...event,address:router,
          topics:[topic("Delivery(bytes32,bytes32,bytes)"),hex(evmSpendDigest(statement)),hex(hash)],data:hex(frame)});
        if(q.params[0].address===address) v.unshift({...event,address,
          topics:[topic("ShieldedSpend(bytes32,bytes32,bytes32,uint128,address)"),hex(nf0),hex(nf1),hex(new Uint8Array(32))],
          data:hex(new Uint8Array(64))},{...event,address,
          topics:[topic("SpendMemo(bytes32,bytes32)"),hex(nf0)],data:hex(hash)});
        return v;
      }};
      const afterSpam=await discoverEvmPayments(spammed,vault,address,router);
      if(afterSpam.length!==1) throw new Error("Malformed memo hid good delivery");
      // All derived notes belong to the current scope and credential.
      const logs=await window.snapshotRpc({method:"eth_getLogs",params:[{address:router,fromBlock:"0x0",toBlock:"latest"}]});
      const entry=logs.find(l=>l.data.length===2+6816*2);
      if(!entry) throw new Error("No encrypted payload");
      const {hexToBytes}=await import("/src/encoding.ts");
      const memoWire=hexToBytes(entry.data).slice(64+352,64+352+6386);
      const wrongScope=s.poolScope.slice();wrongScope[0]^=1;
      if((await vault.discoverEvmNotes(wrongScope,memoWire)).length) throw new Error("Wrong scope opened");
      const bad=memoWire.slice();bad[bad.length-1]^=1;
      const different=await vault.discoverEvmNotes(s.poolScope,bad);
      // Corrupting an unrelated envelope must not invalidate the legitimate one.
      if(different.some(x=>x.ownerRoot.some((v,i)=>v!==ownerRoot[i]))) throw new Error("Wrong owner");
      if(note.amount!==BigInt(expected)) throw new Error("Wrong amount");
      const altered={request:async q=>{
        const v=await window.snapshotRpc(q);
        if(q.method==="eth_getLogs" && q.params[0].address===router && v.length)
          v[0]={...v[0],data:v[0].data.slice(0,160)+(v[0].data[160]==="0"?"1":"0")+v[0].data.slice(161)};
        return v;
      }};
      let refused=false;
      try{await discoverEvmPayments(altered,vault,address,router);}catch{refused=true;}
      if(!refused) throw new Error("Altered log accepted");
      // All discovered outputs are scanned by scope before membership is built.
      const empty=()=>({amount:0n,ownerRoot,salt:randomBytes(24)});
      const outputs=cash ? Array.from({length:3},()=>({amount:0n,ownerRoot:new Uint8Array(32),salt:new Uint8Array(24)}))
        : [empty(),empty(),empty()];
      const self=await vault.descriptor();
      const memo=cash ? new Uint8Array() : await vault.sealEvmMemo(s.poolScope,note.asset,outputs,[self,self,self],3);
      const request={asset:note.asset,poolScope:s.poolScope,root:s.root,
        inputs:[{index:s.indices[0],path:s.paths[0],note},
          {index:0,path:s.paths[1],note:empty(),dummy:true}],
        outputs,withdrawal:note.amount,recipient:new Uint8Array(20).fill(destination),memoHash:keccak_256(memo)};
      if(cash && window.checkPartial) {
        const change={...empty(),amount:1n};
        const partial=await vault.proveEvm({...request,outputs:[outputs[0],change,outputs[2]],
          withdrawal:note.amount-1n},schedule,true);
        await window.checkPartial({statement:bytesToHex(partial.statement),proof:bytesToHex(partial.proofBytes)});
      }
      const start=performance.now();
      const p=await vault.proveEvm(request,schedule,true);
      const proofMs=performance.now()-start;
      const {submitLocalExit,encodeDeliveredSpend}=await import("/src/evm-delivered-exit.ts");
      if (split) {
        const data=encodeDeliveredSpend(p.statement,memo,p.proofBytes);
        return {index:s.indices[0],proofBytes:p.proofBytes.length,proofMs,data,root:"0x"+bytesToHex(s.root)};
      }
      const {discoverUnspentEvmPayments}=await import("/src/evm-discovery.ts");
      const submitted=await submitLocalExit({request:window.exitProvider},payer,router,address,p.statement,memo,p.proofBytes);
      if((await discoverUnspentEvmPayments(provider,vault,address,router)).length) throw new Error("Spent balance remains");
      return {found:found.length,index:s.indices[0],submitted,proofBytes:p.proofBytes.length,proofMs};
    },{address:vault,router:verifier,schedule,expected,destination,payer,split,cash});
    await wallet.page.context().close();
    result.recoveryAndProofMs=performance.now()-begin;
    return result;
  }
  assert.equal((await recover(29,0,0)).found,0);
  // Prepare every exit at the same root. The three browsers have all
  // closed before the first fee payer receives a submission request.
  const currentRoot=()=>rpc("eth_call",{to:vault,data:sig("currentRoot()")},"latest");
  const prepared=[];
  if (split) {
    const root=await currentRoot();
    for(const [slot,[seed,value]] of payments.entries()) {
      const packet=await recover(seed,value,0x56+slot);
      assert.equal(packet.root,root);
      assert.equal(packet.index,2+slot);
      prepared.push(packet);
    }
  }
  const exits=[];
  for(const [slot,[seed,value]] of payments.entries()) {
    const destination=0x56+slot;
    const payer=payers[slot];
    const to="0x"+destination.toString(16).repeat(20);
    const before=await balance(to);
    const beforeRoot=await currentRoot();
    const leafCount=()=>rpc("eth_call",{to:vault,data:sig("nextLeafIndex()")},"latest");
    const beforeCount=await leafCount();
    const p=split ? prepared[slot] : await recover(seed,value,destination,payer);
    if (split) {
      const previous=await currentRoot();
      assert.equal(previous!==p.root,slot>0);
      // The stand-in payer submits only the recipient-authorized bytes.
      const began=performance.now();
      const spend=await transact(p.data,"0x0",verifier,payer);
      const payoutMs=performance.now()-began;
      assert.equal(await balance(to)-before,BigInt(value));
      assert.equal(await currentRoot(),previous);
      await refuse(p.data);
      const publication=await transact(sig("commitRoot()"),"0x0",vault,payer);
      assert.notEqual(await currentRoot(),previous);
      p.submitted={spend:spend.transactionHash,publication:publication.transactionHash};
      p.rapid={payoutMs,rootAdvances:slot,paidBeforePublication:true};
      const cold=await reopen(seed);
      const left=await cold.page.evaluate(async({address,router})=>{
        const {discoverUnspentEvmPayments}=await import("/src/evm-discovery.ts");
        return (await discoverUnspentEvmPayments({request:window.snapshotRpc},window.fixture.vault,address,router)).length;
      },{address:vault,router:verifier});
      await cold.page.context().close();
      assert.equal(left,0);
    }
    assert.equal(p.index,2+slot);
    const paid=await rpc("eth_getTransactionReceipt",p.submitted.spend);
    const call=(await rpc("eth_getTransactionByHash",p.submitted.spend)).input;
    assert.equal(paid.from,payer);
    assert.equal(await balance(to)-before,BigInt(value));
    await refuse(call);
    let publication=0;
    if(cash) {
      assert.equal(p.submitted.publication,null);
      assert.equal(await currentRoot(),beforeRoot);
      assert.equal(await leafCount(),beforeCount);
      assert.equal(paid.logs.filter(log=>log.address===verifier && log.data.length===2+416*2).length,1);
    } else {
      const publish=await rpc("eth_getTransactionReceipt",p.submitted.publication);
      assert.equal(publish.from,payer);
      publication=gas(publish);
    }
    exits.push({rapid:p.rapid,wire:wireCost(call,gas(paid)),publication,
      proofBytes:p.proofBytes,proofMs:p.proofMs,recoveryAndProofMs:p.recoveryAndProofMs,amount:value});
  }
  assert.equal(await rpc("eth_getTransactionCount",relay,"latest"),relayNonce);
  assert.equal(await balance(vault),0n);
  const transfer=wireCost(tx,gas(receipt));
  console.log(JSON.stringify({deliverySettled:true,split,cash,rate:rows.rate,salted:!!rows.salted,proofBytes:packet.proof.length/2,independentGasAccounts:true,invoiceRetained:false,memoBytes:packet.memo.length/2,
    threads:packet.threads,workerHighWater:packet.workerHighWater,memoMs:packet.memoMs,proofMs:packet.proofMs,walletMemoryBytes:packet.walletMemoryBytes,transfer,publication:gas(pub),exits,
    throughRecipientExit:transfer.gas+gas(pub)+exits[0].wire.gas+exits[0].publication,
    throughAllExits:transfer.gas+gas(pub)+exits.reduce((n,e)=>n+e.wire.gas+e.publication,0),emptyReserves:true}));
}
