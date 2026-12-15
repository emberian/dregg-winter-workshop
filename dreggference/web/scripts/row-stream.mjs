// The relay sees only public proofs and predecessor events. The first
// proof in release order must be the last one appended to the history.
import assert from "node:assert/strict";

export function publicStream({rpc,verifier,transact,wireCost,build,encode,relay,vk}) {
  const prepared = new Map();
  const release = event => encode("release(bytes32,bytes)",[event.tail],event.key);
  const hash = async hex => (await rpc("web3_sha3","0x"+hex)).slice(2);
  async function refuse(data) {
    await assert.rejects(()=>rpc("eth_call",{to:verifier,data},"latest"),/revert/i);
  }
  function field(log,index=0) {
    const data=log.data.slice(2);
    const integer=pos=>Number(BigInt("0x"+data.slice(pos,pos+64)));
    const start=integer(index*64)*2;
    return data.slice(start+64,start+64+integer(start)*2);
  }

  async function stageGroup(legs) {
    assert.ok(legs.length && !prepared.size);
    let carry="",advice;
    const wire=[];
    const payers=await rpc("eth_accounts");
    async function send(data,payer=payers[0]) {
      const r=await transact(data,"0x0",verifier,payer);
      wire.push(wireCost(data,Number(BigInt(r.gasUsed))));
      return r.logs.at(-1);
    }
    for (let i=legs.length-1;i>=0;--i) {
      const leg=legs[i];
      const len=Buffer.alloc(4);
      len.writeUInt32BE(carry.length/2);
      // A fresh helper process for each append. No earlier proof file is
      // passed to the next helper. Both check against the receipt bytes.
      const packet=Buffer.concat([len,Buffer.from(carry+leg.statement+leg.proof,"hex")]);
      const value=relay("expand",packet,vk,build.appendKey,i===0?"last":"more");
      const prefix=leg.statement+leg.proof.slice(0,23392*2);
      const tx=encode("append(bytes,bytes,bytes,bytes,bytes)",
        [carry,prefix,value.answers,value.quotient,build.appendPage]);
      const log=await send(tx,payers[i%payers.length]);
      carry=field(log);
      assert.equal(carry,value.carry);
      const entry={key:await hash(carry),tail:field(log,1),tree:value.tree,hint:value.hint,phi:value.phi};
      assert.equal("0x"+entry.tail.slice(64,128),leg.digest);
      await refuse(release(entry));
      assert.ok(!prepared.has(leg.digest));
      prepared.set(leg.digest,entry);
      advice=value.advice;
    }
    let log=await send(encode("decide(bytes,bytes,bytes)",[carry,build.blocks[0],advice]));
    for (const block of build.blocks.slice(1)) {
      log=await send(encode("step(bytes,bytes)",[field(log),block]));
    }
    assert.equal(log.data.slice(2),await hash(carry));
    return {wire,transactions:wire.length,bytes:wire.reduce((a,r)=>a+r.bytes,0),
      gas:wire.reduce((a,r)=>a+r.gas,0),peak:Math.max(...wire.map(r=>r.gas))};
  }
  async function take(leg) {
    const group=prepared.size?null:await stageGroup([leg]);
    const entry=prepared.get(leg.digest);
    assert.ok(entry);
    prepared.delete(leg.digest);
    return {...entry,release:release(entry),priorWire:group?.wire ?? []};
  }
  return {stageGroup,take};
}
