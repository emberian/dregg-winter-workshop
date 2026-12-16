// Local-only direct witness proof. No previous proof, fixture, or stage
// contract is an input to this verifier. Only public bytes leave the wallet.
import assert from "node:assert/strict";
import { quoteCalls } from "./quote-calls.mjs";
import { execFileSync } from "node:child_process";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

export async function deployDirect({rpc,sig,word,tail,pool,transact}) {
  assert.equal(await rpc("eth_chainId"),"0x7a69");
  assert.match(await rpc("web3_clientVersion"),/anvil/i);
  const plan=JSON.parse(readFileSync(process.env.P3_NATIVE_INIT,"utf8"));
  const envelope=plan.salted?"DWWP3S03":"DWWP3N01";
  assert.equal(process.env.P3_NATIVE_FORMAT || "DWWP3N01",envelope,"Wallet and verifier profiles differ");
  if(plan.salted) assert.ok(plan.folded && plan.delivery,"S03 requires folded delivery");
  const {checkNativeWalletKey}=await import("./p3-native-browser.mjs");
  checkNativeWalletKey(process.env.P3_NATIVE_WASM,plan.key,!!plan.salted);
  const setup=[];
  async function create(code) {
    const receipt=await transact(code,"0x0");
    setup.push(Number(BigInt(receipt.gasUsed)));
    assert.ok(receipt.contractAddress);
    return receipt.contractAddress;
  }
  // Derive the actual CREATE sequence, including randomized local deployer
  // nonces. A single Lean invocation binds every dependency immutably.
  const [sender]=await rpc("eth_accounts");
  let nonce=BigInt(await rpc("eth_getTransactionCount",sender,"latest"));
  const addresses=[];
  for (const _ of plan.names) {
    let n=nonce.toString(16);
    if(n.length % 2) n="0"+n;
    if(nonce===0n) n="80";
    else if(nonce>=128n) n=(128+n.length/2).toString(16)+n;
    const list=(192+21+n.length/2).toString(16)+"94"+sender.slice(2)+n;
    addresses.push("0x"+(await rpc("web3_sha3","0x"+list)).slice(-40));
    nonce++;
  }
  const script=fileURLToPath(new URL("../../scripts/p3_native.py",import.meta.url));
  const programs=JSON.parse(execFileSync("python3",["-B",script,"--rate",String(plan.rate),
    ...(plan.folded?["--folded"]:[]),...(plan.batch?["--batch","--width",String(plan.width)]:[]),...(plan.delivery?["--delivery"]:[]),...(plan.salted?["--salted"]:[]),...(plan.quote?["--rfq"]:[]),"--link",pool,...addresses],
    {encoding:"utf8",maxBuffer:4*1024*1024,stdio:["ignore","pipe","inherit"]}));
  assert.deepEqual(programs.map(p=>p.name),plan.names);
  for(const [i,p] of programs.entries()) {
    const installed=await create(p.init);
    assert.equal(installed,addresses[i]);
    assert.equal(await rpc("eth_getCode",installed,"latest"),p.runtime);
  }
  const verifier=addresses[plan.names.indexOf("router")];
  console.log(JSON.stringify({directSetup:setup,gas:setup.reduce((x,y)=>x+y,0),program:plan.key,
    compiler:"EvmDsl",runtimes:Object.fromEntries(programs.map(p=>[p.name,(p.runtime.length-2)/2]))}));
  const abi=(name,values,fixed="")=>{
    let cursor=values.length*32+fixed.length/2;
    let body="",offsets="";
    for (const value of values) {
      offsets+=word(cursor);
      const data=tail(value);
      cursor+=data.length/2;
      body+=data;
    }
    return sig(name)+fixed+offsets+body;
  };
  const encode=(name,...values)=>abi(name,values);
  function wireCost(data,gas) {
    const input=Buffer.from(data.slice(2),"hex");
    const zeros=input.reduce((n,x)=>n+Number(!x),0);
    const floor=21000+40*input.length-30*zeros;
    assert.ok(gas>=floor && gas<=2**24);
    return {bytes:input.length,zeros,floor,gas};
  }
  const mutate=(raw,position)=>{
    const data=Buffer.from(raw,"hex");
    assert.ok(position<data.length);
    data[position]^=1;
    return data.toString("hex");
  };
  async function spend(to,result) {
    assert.equal(to,pool);
    const {statement,proof}=result;
    assert.equal(Buffer.from(proof.slice(0,16),"hex").toString(),envelope);
    const wire=[];
    let rejected=0;
    const reject=async (target,data)=>{
      await assert.rejects(()=>rpc("eth_call",{to:target,data,gas:"0x1000000"},"latest"),/revert/i);
      rejected++;
    };
    const stage=async data=>{
      const receipt=await transact(data,"0x0",verifier);
      wire.push(wireCost(data,Number(BigInt(receipt.gasUsed))));
      return receipt;
    };
    const naked="0x5db45e00"+statement.slice(64)+word(352)+word(0);
    await reject(pool,naked);
    if (plan.quote) {
      const cash = (s,p) => encode("spendDelivered(bytes,bytes,bytes)",s,"",p);
      await reject(verifier,cash(statement,mutate(proof,proof.length/2-1)));
      await reject(verifier,cash(mutate(statement,319),proof));
      const action = cash(statement,proof);
      const receipt = await stage(action);
      await reject(verifier,action);
      for (const j of [2,3]) {
        const nf=statement.slice(j*64,(j+1)*64);
        assert.equal(BigInt(await rpc("eth_call",{to:pool,data:sig("nullifiers(bytes32)")+nf},"latest")),1n);
      }
      return {directP3:true,rate:plan.rate,folded:true,salted:true,rejected,wire,gas:wire[0].gas,bytes:wire[0].bytes,peak:wire[0].gas,
        transactions:1,proofBytes:proof.length/2,proofMs:result.proofMs,hash:receipt.transactionHash};
    }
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
  const shared=quoteCalls({rpc,verifier,transact,sig,word,encode:abi,wireCost});
  const {statement,deadline,ready}=shared;

  const stageCall=(expiry,legs,index,proof=legs[index].proof)=>abi(
    "stageQuoteLeg(uint256,bool,bytes,bytes,bytes)",
    [statement(legs[0]),statement(legs[1]),proof],deadline(expiry)+word(index));
  const lastCall=(expiry,legs,index,proof=legs[index].proof)=>abi(
    "settleLast(uint256,bytes,bytes,bytes)",
    [statement(legs[0]),statement(legs[1]),proof],deadline(expiry));
  async function sendQuote(data,who) {
    const receipt=await transact(data,"0x0",verifier,who);
    const cost=wireCost(data,Number(BigInt(receipt.gasUsed)));
    return {wire:[cost],transactions:1,gas:cost.gas,peak:cost.gas,bytes:cost.bytes,hash:receipt.transactionHash};
  }
  const reject=data=>assert.rejects(()=>rpc("eth_call",{to:verifier,data,gas:"0x1000000"},"latest"),/revert/i);
  async function stageLeg(to,leg,expiry,legs,index) {
    assert.equal(to,pool);
    assert.equal(legs[index],leg);
    assert.ok(plan.folded);
    if (plan.quote) {
      assert.equal(Buffer.from(leg.proof.slice(0,16),"hex").toString(),envelope);
      await reject(encode("spendDelivered(bytes,bytes,bytes)",leg.statement,"",leg.proof));
      await reject(stageCall(expiry,legs,index,mutate(leg.proof,7)));
      const naked="0x5db45e00"+leg.statement.slice(64)+word(352)+word(0);
      await assert.rejects(()=>rpc("eth_call",{to:pool,data:naked},"latest"),/revert/i);
    }
    await reject(encode("spend(bytes,bytes)",leg.statement,leg.proof));
    await reject(encode("prepare(bytes,bytes)",leg.statement,leg.proof.slice(0,5696)));
    await reject(stageCall(expiry,legs,index,legs[1-index].proof));
    await reject(stageCall(expiry,legs,index,mutate(leg.proof,leg.proof.length/2-1)));
    assert.equal(await ready(leg),false);
    const accounts=await rpc("eth_accounts");
    const data=stageCall(expiry,legs,index);
    const result=await sendQuote(data,accounts[3+index]);
    assert.equal(await ready(leg),true);
    await reject(data);
    return {...result,directP3:true,proofBytes:leg.proof.length/2,proofMs:leg.proofMs};
  }
  async function settleLast(expiry,legs,index) {
    assert.ok(await ready(legs[1-index]) && !await ready(legs[index]));
    await reject(lastCall(expiry,legs,index,legs[1-index].proof));
    await reject(lastCall(expiry,legs,index,mutate(legs[index].proof,2848)));
    const data=lastCall(expiry,legs,index);
    const result=await sendQuote(data,(await rpc("eth_accounts"))[5]);
    assert.ok(!await ready(legs[0]) && !await ready(legs[1]));
    await reject(data);
    return {...result,directP3:true,proofBytes:legs[index].proof.length/2,proofMs:legs[index].proofMs};
  }
  const batch = plan.batch ? {width:plan.width,rate:plan.rate,envelope,book:addresses[plan.names.indexOf("wiring")],encode,wireCost} : null;
  const saltedKernels=plan.salted?{air:addresses[plan.names.indexOf("air")],
    pcs:addresses[plan.names.indexOf("pcs")]}:undefined;
  return {verifier,vk:plan.key,quoteS03:!!plan.quote,batch,saltedKernels,delivery:plan.delivery,rate:plan.rate,salted:plan.salted,encode,wireCost,spend,stageLeg,settleLast,lastCall,stageCall,...shared};
}
