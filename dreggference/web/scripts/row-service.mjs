// Local opportunity-cost experiment. The customer pays a published fee
// in ETH. No claim that the fee itself proves an independent watch service.
import assert from "node:assert/strict";

export function serviceMeter({rpc,transact,sig,word,verifier,wireCost,encode,relay,build,direct}) {
  return async function spend(vault,result) {
    const [client,operator,watcher,other,backup]=await rpc("eth_accounts");
    const read=(to,data)=>rpc("eth_call",{to,data},"latest");
    const reject=(to,data)=>assert.rejects(()=>read(to,data),/revert/i);
    const hash=async data=>(await rpc("web3_sha3","0x"+data)).slice(2);
    const balance=async a=>BigInt(await rpc("eth_getBalance",a,"latest"));
    const mine=n=>rpc("anvil_mine","0x"+n.toString(16));
    function unpack(raw,offsetSlot=0) {
      const data=raw.slice(2);
      const load=i=>Number(BigInt("0x"+data.slice(i,i+64)));
      const start=2*load(64*offsetSlot);
      return data.slice(start+64,start+64+2*load(start));
    }
    async function snapshot() {
      return Promise.all([read(vault,sig("nextLeafIndex()")),read(vault,sig("currentRoot()")),
        ...[2,3].map(i=>read(vault,sig("nullifiers(bytes32)")+result.statement.slice(64*i,64*i+64))),
        balance(vault)]);
    }
    function summary(wire) {
      return {transactions:wire.length,gas:wire.reduce((n,x)=>n+x.gas,0),
        peak:Math.max(...wire.map(x=>x.gas)),bytes:wire.reduce((n,x)=>n+x.bytes,0)};
    }
    async function send(list,target,data,who,value=0n){
      const receipt=await transact(data,"0x"+value.toString(16),target,who);
      list.push(wireCost(data,Number(BigInt(receipt.gasUsed))));
      return receipt;
    }
    const before=await snapshot();
    const wire=[];
    const unit=10n**15n;
    const packet=result.statement+result.proof;
    const posted=await send(wire,verifier,encode("buyCheck(address,address,bytes)",[packet],word(operator)+word(backup)),client,unit);
    const job="0x"+posted.logs.at(-1).topics[1].slice(-40);
    const claim=encode("applyCheck(address,bytes)",[result.statement],word(job));
    assert.equal(posted.logs.at(-1).topics[2],result.digest);
    assert.deepEqual(await snapshot(),before);
    await reject(verifier,claim);

    // Reconstruct from the order on chain. A preview is a read-only RPC
    // simulation of a normal stage, not a paid on-chain transaction.
    const published=(await rpc("eth_getTransactionByHash",posted.transactionHash)).input;
    const source=unpack("0x"+published.slice(10),2);
    assert.equal(source,packet);
    const proof=source.slice(704);
    const prefix=source.slice(0,704+2*23392);
    const y=proof.slice(26384*2,44624*2);
    const {tree,hint,fs}=relay("expand",Buffer.from(source,"hex"));
    const actions=[],points=[await hash(prefix)];
    const preview=async (data,stage)=>{
      const i=actions.length;
      actions.push(data);
      const call=encode("preview(uint256,bytes32,bytes)",[data.slice(2)],word(i)+points[i]);
      const out=unpack(await read(job,call));
      points.push(stage===0?out:await hash(stage.toString(16).padStart(2,"0")+out));
      return out;
    };
    assert.equal(build.blocks.length,5);
    let state=await preview(encode("prepare(bytes,bytes)",[prefix,build.blocks[0]]),10);
    for(let i=1;i<5;i++)
      state=await preview(encode("step(bytes,bytes)",[state,build.blocks[i]]),i===4?11:10);
    state=await preview(encode("start(bytes,bytes)",[state,proof.slice(0,44624*2)]),2);
    state=await preview(encode("basis(bytes)",[state]),4);
    await preview(encode("project(bytes,bytes)",[state,y]),0);
    const subject=(await read(job,sig("points(uint256)")+word(9))).slice(2);
    await preview(encode("finish(bytes32,bytes,bytes,bytes,bytes,bytes)",
      [tree,fs,y,hint,""],subject),0);
    assert.equal(points[9],subject);
    const trace=points.slice(1,9).join("");
    const cert=sig("certify(bytes32[8])")+trace;
    const ask=i=>sig("contest(uint256)")+word(i);
    const answer=(i,payee=operator)=>encode("answer(uint256,address,bytes)",[actions[i].slice(2)],word(i)+word(payee));
    const refute=i=>encode("refute(uint256,bytes)",[actions[i].slice(2)],word(i));
    const credit=async who=>BigInt(await read(job,sig("credit(address)")+word(who)));
    const branch=async action=>{
      const snap=await rpc("evm_snapshot");
      try { await action([...wire]); }
      finally { assert.equal(await rpc("evm_revert",snap),true); }
      assert.deepEqual(await snapshot(),before);
    };

    // A disputed wrong adjacent state cannot be released, even if all
    // the other transitions can be answered and the customer disappears.
    await branch(async steps=>{
      const bad=cert.slice(0,-2)+(cert.endsWith("00")?"01":"00");
      await send(steps,job,bad,operator,20n*unit);
      await send(steps,job,ask(7),watcher,20n*unit);
      await reject(job,answer(7));
      await send(steps,job,refute(7),watcher);
      assert.equal(BigInt(await read(job,sig("refuted()"))),1n);
      assert.equal(await credit(client),unit);
      assert.equal(await credit(watcher),40n*unit);
      await reject(verifier,claim);
      await send(steps,job,sig("collect()"),client);
      await send(steps,job,sig("collect()"),watcher);
      assert.equal(await balance(job),0n);
      assert.deepEqual(await snapshot(),before);
      console.log(JSON.stringify({serviceRefuted:summary(steps),refutationGas:steps[3].gas,noDebit:true}));
    });
    await send(wire,job,cert,operator,20n*unit);
    await reject(job,sig("close()"));
    await branch(async steps=>{
      await send(steps,job,ask(5),watcher,20n*unit);
      await reject(verifier,claim);
      await send(steps,job,answer(5),operator);
      assert.equal(await credit(operator),20n*unit);
      assert.equal(await credit(other),0n);
      await reject(job,answer(5));
      await mine(13);
      await send(steps,job,sig("close()"),client);
      await send(steps,verifier,claim,client);
      assert.equal(await credit(operator),41n*unit);
      await send(steps,job,sig("collect()"),operator);
      assert.equal(await balance(job),0n);
      assert.ok((await snapshot()).slice(2,4).every(v=>BigInt(v)===1n));
      console.log(JSON.stringify({serviceContested:summary(steps),answerGas:steps[3].gas,operatorCreditWei:String(41n*unit)}));
    });

    await branch(async steps=>{
      await send(steps,job,ask(5),watcher,20n*unit);
      await reject(job,refute(5));
      await mine(77);
      await send(steps,job,sig("close()"),other);
      assert.equal(BigInt(await read(job,sig("refuted()"))),0n);
      assert.equal(await credit(client),21n*unit);
      assert.equal(await credit(watcher),20n*unit);
      await reject(verifier,claim);
      for(const who of [client,watcher]) await send(steps,job,sig("collect()"),who);
      assert.equal(await balance(job),0n);
      assert.deepEqual(await snapshot(),before);
      console.log(JSON.stringify({serviceTimeout:summary(steps),noDebit:true}));
    });
    await branch(async steps=>{
      await send(steps,job,ask(5),watcher,20n*unit);
      await reject(job,answer(5,backup));
      await mine(45);
      await reject(job,answer(5));
      const initial=await balance(backup);
      await send(steps,job,answer(5,backup),backup);
      assert.equal(await credit(backup),20n*unit);
      assert.equal(await credit(operator),0n);
      await send(steps,job,sig("close()"),client);
      await send(steps,verifier,claim,client);
      assert.equal(await credit(operator),21n*unit);
      for(const who of [backup,operator]) await send(steps,job,sig("collect()"),who);
      assert.equal(await balance(job),0n);
      const net=await balance(backup)-initial;
      assert.ok(net>0n);
      assert.ok((await snapshot()).slice(2,4).every(v=>BigInt(v)===1n));
      console.log(JSON.stringify({serviceBackup:summary(steps),backupGas:steps[3].gas+steps[6].gas,anvilNetWei:String(net)}));
    });

    // A completely independent account can fund the ordinary verification
    // from the public bytes, without any service deadline, operator or credit.
    await branch(async steps=>{
      await send(steps,job,ask(5),watcher,20n*unit);
      const sponsor=await balance(other);
      const full=await direct(vault,{statement:source.slice(0,704),proof,digest:result.digest},other);
      assert.ok(await balance(other)<sponsor);
      const applied=await snapshot();
      assert.ok(applied.slice(2,4).every(v=>BigInt(v)===1n));
      assert.equal(BigInt(await read(job,sig("pending()"))),32n);
      assert.equal(await credit(other),0n);

      // Ordinary acceptance consumes the spend. The independent service
      // agreement still requires an answer. Price the two remaining paths
      // from the very same post-acceptance state.
      await branch(async ()=>{
        const remaining=[];
        await mine(77);
        await send(remaining,job,sig("close()"),other);
        await reject(verifier,claim);
        await reject(job,answer(5));
        assert.equal(await credit(operator),0n);
        assert.equal(await credit(other),0n);
        assert.equal(await credit(client),21n*unit);
        assert.equal(await credit(watcher),20n*unit);
        for(const who of [client,watcher]) await send(remaining,job,sig("collect()"),who);
        assert.equal(await balance(job),0n);
        assert.deepEqual(await snapshot(),applied);
        console.log(JSON.stringify({afterSponsorTimeout:summary(remaining),
          indemnityAndRetainerWei:String(21n*unit),requestRefundWei:String(20n*unit)}));
      });

      const remaining=[];
      await send(remaining,job,answer(5),operator);
      assert.equal(await credit(operator),20n*unit);
      await reject(job,answer(5));
      await mine(13);
      await send(remaining,job,sig("close()"),client);
      await reject(verifier,claim);
      assert.equal(await credit(operator),41n*unit);
      assert.equal(await credit(watcher),0n);
      assert.equal(await credit(other),0n);
      await send(remaining,job,sig("collect()"),operator);
      assert.equal(await balance(job),0n);
      assert.deepEqual(await snapshot(),applied);
      console.log(JSON.stringify({sponsoredFull:summary(full.wire),liveDispute:true,duplicateRefused:true,
        serviceThroughChallenge:summary(steps),afterSponsorAnswer:summary(remaining),
        afterSponsorAnswerGas:remaining[0].gas,operatorCreditWei:String(41n*unit)}));
    });

    // Force all nine independent replies. The provider pays its own
    // gas here. No dispute can block a different disputed index.
    await branch(async steps=>{
      for(let i=0;i<9;i++) await send(steps,job,ask(i),watcher,20n*unit);
      assert.equal(BigInt(await read(job,sig("pending()"))),511n);
      const firstAnswer=steps.length;
      for(let i=8;i>=0;i--) {
        await send(steps,job,answer(i),operator);
        assert.equal(await credit(operator),BigInt(9-i)*20n*unit);
      }
      assert.equal(BigInt(await read(job,sig("pending()"))),0n);
      await send(steps,job,sig("close()"),client);
      await send(steps,verifier,claim,client);
      assert.equal(await credit(operator),201n*unit);
      await send(steps,job,sig("collect()"),operator);
      assert.equal(await balance(job),0n);
      assert.ok((await snapshot()).slice(2,4).every(v=>BigInt(v)===1n));
      console.log(JSON.stringify({serviceAll:summary(steps),responses:steps.slice(firstAnswer,firstAnswer+9).map(x=>x.gas)}));
    });
    await mine(13);
    await send(wire,job,sig("close()"),client);
    await reject(verifier,encode("applyCheck(address,bytes)",[result.statement.slice(0,-2)+
      (result.statement.endsWith("00")?"01":"00")],word(job)));
    const settled=await send(wire,verifier,claim,client);
    assert.equal(await credit(operator),21n*unit);
    await send(wire,job,sig("collect()"),operator);
    assert.equal(await balance(job),0n);
    assert.ok((await snapshot()).slice(2,4).every(v=>BigInt(v)===1n));
    await reject(verifier,claim);
    return {conditional:true,service:true,retainerWei:String(unit),bondWei:String(20n*unit),
      ...summary(wire),wire,hash:settled.transactionHash};
  };
}
