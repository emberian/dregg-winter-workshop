// Local Osaka rehearsal. Only public proof bytes cross the browser boundary.
import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {fileURLToPath} from "node:url";

// Keep the gas and actual zero/nonzero byte counts together. The same
// proof shape with fresh randomness can have a different multiproof.
function wireCost(data,gas) {
  const input=Buffer.from(data.slice(2),"hex");
  const zeros=input.reduce((total,b)=>total+Number(b===0),0);
  const floor=21000+10*(4*input.length-3*zeros);
  assert.ok(gas>=floor && gas<=2**24);
  return {bytes:input.length,zeros,floor,gas};
}

export async function deployRows({tier,deploy,transact,rpc,sig,word,tail,pool}) {
  const relay = (mode,input) => JSON.parse(execFileSync("python3",[
    "-B",fileURLToPath(new URL("../../scripts/row_relay.py",import.meta.url)),mode,tier
  ],{input,encoding:"utf8",maxBuffer:8*1024*1024,stdio:["pipe","pipe","inherit"]}));
  const build = relay("build");
  const suffix = tier==="Everyday80" ? "Everyday" : "";
  const args = [];
  for (const name of ["RowStatement"+suffix,"RowPrefix"+suffix,"RowBind","RowScalar","RowFunctional"]) {
    args.push(word(await deploy(name)));
  }
  const tree = await deploy("RowTree");
  const fold = await deploy("RowFold");
  const opening = await transact(build.opening+word(tree)+word(fold),"0x0");
  args.push(word(opening.contractAddress),word(await deploy("RowPage")));
  const verifier = (await transact(build.stages+args.join("")+word(pool),"0x0")).contractAddress;
  const vk = await rpc("web3_sha3","0x"+build.blocks[0]);
  const encode = (method,fields,fixed="") => {
    let offset = fixed.length/2+32*fields.length;
    const tails = fields.map(tail);
    const offsets = tails.map(data=>{
      const result=word(offset);
      offset+=data.length/2;
      return result;
    });
    return sig(method)+fixed+offsets.join("")+tails.join("");
  };
  const clean = leg => (typeof leg === "string" ? leg : leg.statement).replace(/^0x/,"");
  const statement = leg => {
    const raw = clean(leg);
    assert.match(raw,/^[0-9a-f]{704}$/i);
    return raw;
  };
  const deadline = expiry => {
    assert.ok(BigInt(expiry) >= 0n && BigInt(expiry) < (1n<<256n));
    return word(expiry);
  };
  // Each side independently checks its receiving commitment, then proves
  // agreement on both ordered statements, excluding their memo words.
  async function capsule(leg) {
    if (/^[0-9a-f]{128}$/i.test(clean(leg))) return clean(leg);
    const s=statement(leg);
    const h=await rpc("web3_sha3","0x"+s.slice(0,640));
    return h.slice(2)+s.slice(256,320);
  }
  async function quote(expiry,left,right) {
    const domain=Buffer.from("DRGPOOL5/EVM/RFQ/v1").toString("hex");
    const data=domain+deadline(expiry)+(await capsule(left))+(await capsule(right));
    const h=await rpc("web3_sha3","0x"+data);
    return "0x52465131"+h.slice(2,58);
  }
  const pairCall=(expiry,left,right)=>encode("settlePair(uint256,bytes,bytes)",
    [statement(left),statement(right)],deadline(expiry));
  const clearCall=(expiry,left,right)=>encode("clearExpired(uint256,bytes,bytes)",
    [statement(left),statement(right)],deadline(expiry));
  const ready=async result=>BigInt(await rpc("eth_call",
    {to:verifier,data:sig("legReady(bytes32)")+result.digest.slice(2)},"latest"))===1n;
  async function settlePair(expiry,left,right) {
    const data=pairCall(expiry,left,right);
    const receipt=await transact(data,"0x0",verifier);
    const gas=Number(BigInt(receipt.gasUsed));
    assert.ok(!await ready(left) && !await ready(right));
    return {wire:[wireCost(data,gas)],transactions:1,gas,peak:gas,bytes:(data.length-2)/2,hash:receipt.transactionHash};
  }
  async function run(vault,result,paired) {
    const prefix = result.statement+result.proof.slice(0,23392*2);
    const y = result.proof.slice(26384*2,44624*2);
    const {tree,hint} = relay("expand",Buffer.from(result.statement+result.proof,"hex"));
    const gas = [];
    const wire = [];
    const send = async (target,data) => {
      const receipt=await transact(data,"0x0",target);
      gas.push(Number(BigInt(receipt.gasUsed)));
      wire.push(wireCost(data,gas.at(-1)));
      return receipt;
    };
    const stage = data=>send(verifier,data);
    const reject = (to,data)=>assert.rejects(()=>rpc("eth_call",{to,data},"latest"),/revert/i);
    const logBytes = log=>log.data.slice(130,130+2*Number(BigInt("0x"+log.data.slice(66,130))));
    const next = receipt=>logBytes(receipt.logs.at(-1));
    const call = sig("spendPrivate((bytes32,bytes32,bytes32,bytes32[3],bytes32,uint128,address,bytes32),bytes)")
      +result.statement.slice(64)+word(352)+word(0);
    await reject(vault,call);
    let state=next(await stage(encode("prepare(bytes,bytes)",[prefix,build.blocks[0]])));
    assert.equal("0x"+state.slice(64,128),result.digest);
    const mutate = (hex,at) => {
      const copy = Buffer.from(hex,"hex");
      copy[at] ^= 1;
      return copy.toString("hex");
    };
    await reject(verifier,encode("step(bytes,bytes)",[state,mutate(build.blocks[1],32)]));
    for (const block of build.blocks.slice(1)) {
      state=next(await stage(encode("step(bytes,bytes)",[state,block])));
    }
    const bound=await stage(encode("start(bytes,bytes)",[state,result.proof.slice(0,44624*2)]));
    state=next(bound);
    const fs=logBytes(bound.logs[0])+result.proof.slice(25960*2,26360*2)+result.proof.slice(-32,-16);
    state=next(await stage(encode("basis(bytes)",[state])));
    await stage(encode("project(bytes,bytes)",[state,y]));
    await reject(vault,call);
    const finish = (treeData,quotient,spendCall=call.slice(2)) => encode("finish(bytes32,bytes,bytes,bytes,bytes,bytes)",
      [treeData,fs,y,quotient,spendCall],result.digest.slice(2));
    await reject(verifier,finish(mutate(tree,112),hint));
    await reject(verifier,finish(tree,mutate(hint,0)));
    const changed = Buffer.from(call.slice(2),"hex");
    changed[292]^=1;
    await reject(verifier,finish(tree,hint,changed.toString("hex")));
    const finishCall=finish(tree,hint);
    let last=finishCall;
    if (paired) {
      // A valid, tagged leg cannot go through the ordinary finish. Nor
      // can a caller change its memo to remove the route restriction.
      await reject(verifier,finishCall);
      const leg=(s,t,q)=>encode("stageLeg(bytes,bytes,bytes,bytes,bytes)",[s,t,fs,y,q]);
      await reject(verifier,leg(mutate(result.statement,128),tree,hint));
      await reject(verifier,leg(result.statement,mutate(tree,112),hint));
      await reject(verifier,leg(result.statement,tree,mutate(hint,0)));
      last=leg(result.statement,tree,hint);
    }
    const receipt=await stage(last);
    await reject(verifier,last);
    await reject(vault,call);
    if (paired) assert.ok(await ready(result));
    return {transactions:gas.length,gas:gas.reduce((a,b)=>a+b),peak:Math.max(...gas),
      wire,bytes:wire.reduce((sum,r)=>sum+r.bytes,0),hash:receipt.transactionHash,
      ...(paired?{openingOnlyGas:gas.at(-1)}:{openingAndVaultGas:gas.at(-1)})};
  }
  const spend=(vault,result)=>run(vault,result,false);
  const stageLeg=(vault,result)=>run(vault,result,true);
  return {verifier,vk,spend,quote,stageLeg,pairCall,settlePair,ready,clearCall,front:"0x"+args[0].slice(-40)};
}
