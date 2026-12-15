// Local-only direct witness proof. No previous proof, fixture, or stage
// contract is an input to this verifier. Only public bytes leave the wallet.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

export async function deployDirect({rpc,sig,word,tail,pool,transact}) {
  assert.equal(await rpc("eth_chainId"),"0x7a69");
  assert.match(await rpc("web3_clientVersion"),/anvil/i);
  const plan=JSON.parse(readFileSync(process.env.P3_NATIVE_INIT,"utf8"));
  const setup=[];
  async function create(code) {
    const receipt=await transact(code,"0x0");
    setup.push(Number(BigInt(receipt.gasUsed)));
    assert.ok(receipt.contractAddress);
    return receipt.contractAddress;
  }
  const addresses=[];
  for (const [i,code] of plan.kernels.entries()) {
    addresses.push(await create(code+(i===1?word(addresses[0]):"")));
  }
  const script=fileURLToPath(new URL("../../scripts/p3_native.py",import.meta.url));
  const init=execFileSync("python3",["-B",script,"--rate",String(plan.rate),
    ...(plan.folded?["--folded"]:[]),"--link",...addresses],
    {encoding:"utf8",stdio:["ignore","pipe","inherit"]}).trim();
  const pcs=await create(init);
  const regular=await create(plan.regular);
  const ordinary=await create(plan.ordinary);
  const relation=await create(plan.air+word(regular)+word(ordinary));
  const verifier=await create(plan.router+word(pool)+word(relation)+word(pcs)+word(plan.key));
  console.log(JSON.stringify({directSetup:setup,gas:setup.reduce((x,y)=>x+y,0),program:plan.key}));
  const encode=(name,...values)=>{
    let cursor=values.length*32;
    let body="",offsets="";
    for (const value of values) {
      offsets+=word(cursor);
      const data=tail(value);
      cursor+=data.length/2;
      body+=data;
    }
    return sig(name)+offsets+body;
  };
  const mutate=(raw,position)=>{
    const data=Buffer.from(raw,"hex");
    assert.ok(position<data.length);
    data[position]^=1;
    return data.toString("hex");
  };
  async function spend(to,result) {
    assert.equal(to,pool);
    const {statement,proof}=result;
    assert.equal(Buffer.from(proof.slice(0,16),"hex").toString(),"DWWP3N01");
    const wire=[];
    let rejected=0;
    const reject=async (target,data)=>{
      await assert.rejects(()=>rpc("eth_call",{to:target,data,gas:"0x1000000"},"latest"),/revert/i);
      rejected++;
    };
    const stage=async data=>{
      const receipt=await transact(data,"0x0",verifier);
      const input=Buffer.from(data.slice(2),"hex");
      const gas=Number(BigInt(receipt.gasUsed));
      const zeros=input.reduce((n,x)=>n+Number(!x),0);
      const floor=21000+40*input.length-30*zeros;
      assert.ok(gas>=floor && gas<=2**24);
      wire.push({bytes:input.length,zeros,floor,gas});
      return receipt;
    };
    const naked="0x5db45e00"+statement.slice(64)+word(352)+word(0);
    await reject(pool,naked);
    const head=proof.slice(0,5696),suffix=proof.slice(5696);
    const prepare=(s,h)=>encode("prepare(bytes,bytes)",s,h);
    const commit=(s,p)=>encode("spend(bytes,bytes)",s,p);
    for(const pos of [0,8,40,1672,1744,2824])
      await reject(verifier,prepare(statement,mutate(head,pos)));
    for(const pos of [0,32,64,128,287,319,351])
      await reject(verifier,prepare(mutate(statement,pos),head));
    let action;
    if (plan.folded) {
      action=commit(statement,proof);
      for(const pos of [2848,2848+3256,proof.length/2-1])
        await reject(verifier,commit(statement,mutate(proof,pos)));
      await reject(verifier,commit(statement,proof+"00"));
    } else {
      // The first message leaves only a typed opening obligation.
      const first=await stage(prepare(statement,head));
      const log=first.logs.at(-1);
      assert.equal(log.address,verifier);
      const pending=log.data.slice(130,130+608*2);
      const finish=(s,r,p)=>encode("finish(bytes,bytes,bytes)",s,r,p);
      await reject(pool,naked);
      await reject(verifier,finish(statement,mutate(pending,32),suffix));
      await reject(verifier,finish(mutate(statement,351),pending,suffix));
      for(const pos of [0,3256,suffix.length/2-1])
        await reject(verifier,finish(statement,pending,mutate(suffix,pos)));
      await reject(verifier,finish(statement,pending,suffix+"00"));
      action=finish(statement,pending,suffix);
    }
    const receipt=await stage(action);
    await reject(verifier,action);
    for(const j of [2,3]) {
      const nf=statement.slice(j*64,(j+1)*64);
      assert.equal(BigInt(await rpc("eth_call",{to:pool,data:sig("nullifiers(bytes32)")+nf},"latest")),1n);
    }
    if(process.env.P3_NATIVE_PUBLIC) {
      // Save only the already-public local test transaction fields. No
      // private note opening, RNG seed or auxiliary proving data.
      const label=BigInt("0x"+statement.slice(512,576))===0n?"transfer":"withdraw";
      const dir=join(process.env.P3_NATIVE_PUBLIC,label);
      mkdirSync(dir,{mode:0o700});
      for(const [key,hex] of [["public",statement],["program",plan.key.slice(2)],["proof",proof.slice(16)]])
        writeFileSync(join(dir,key+".bin"),Buffer.from(hex,"hex"),{flag:"wx",mode:0o600});
    }
    return {directP3:true,rejected,rate:plan.rate,folded:plan.folded,wire,gas:wire.reduce((n,w)=>n+w.gas,0),
      bytes:wire.reduce((n,w)=>n+w.bytes,0),peak:Math.max(...wire.map(w=>w.gas)),
      transactions:wire.length,proofBytes:proof.length/2,proofMs:result.proofMs,hash:receipt.transactionHash};
  }
  return {verifier,vk:plan.key,spend};
}
