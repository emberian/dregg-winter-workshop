// Local Osaka rehearsal. Only public proof bytes cross the browser boundary.
import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {fileURLToPath} from "node:url";

export async function deployRows({tier,deploy,transact,rpc,sig,word,tail}) {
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
  const verifier = (await transact(build.stages+args.join(""),"0x0")).contractAddress;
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
  async function spend(vault,result) {
    const prefix = result.statement+result.proof.slice(0,44624*2);
    const y = result.proof.slice(26384*2,44624*2);
    const {tree,hint} = relay("expand",Buffer.from(result.statement+result.proof,"hex"));
    const gas = [];
    const sizes = [];
    const send = async (target,data) => {
      const receipt=await transact(data,"0x0",target);
      gas.push(Number(BigInt(receipt.gasUsed)));
      sizes.push((data.length-2)/2);
      return receipt;
    };
    const stage = data=>send(verifier,data);
    const reject = (to,data)=>assert.rejects(()=>rpc("eth_call",{to,data},"latest"),/revert/i);
    const logBytes = log=>log.data.slice(130,130+2*Number(BigInt("0x"+log.data.slice(66,130))));
    const next = receipt=>logBytes(receipt.logs.at(-1));
    const call = sig("spendPrivate((bytes32,bytes32,bytes32,bytes32[3],bytes32,uint128,address,bytes32),bytes)")
      +result.statement.slice(64)+word(352)+word(0);
    await reject(vault,call);
    let state=next(await stage(encode("prepare(bytes)",[prefix])));
    assert.equal("0x"+state.slice(64,128),result.digest);
    const mutate = (hex,at) => {
      const copy = Buffer.from(hex,"hex");
      copy[at] ^= 1;
      return copy.toString("hex");
    };
    await reject(verifier,encode("step(bytes,bytes)",[state,mutate(build.blocks[0],32)]));
    for (const block of build.blocks) {
      state=next(await stage(encode("step(bytes,bytes)",[state,block])));
    }
    const slots=state.slice(1120*2);
    const bound=await stage(encode("start(bytes,bytes)",[state,prefix]));
    state=next(bound);
    const fs=logBytes(bound.logs[0])+result.proof.slice(25960*2,26360*2)+result.proof.slice(-32,-16);
    state=next(await stage(encode("bank(bytes,bytes,bytes)",[state,slots,y])));
    state=next(await stage(encode("seed(bytes)",[state])));
    state=next(await stage(encode("basis(bytes)",[state])));
    await stage(encode("project(bytes,bytes)",[state,y]));
    await reject(vault,call);
    const finish = (treeData,quotient) => encode("finish(bytes32,bytes,bytes,bytes,bytes)",
      [treeData,fs,y,quotient],result.digest.slice(2));
    await reject(verifier,finish(mutate(tree,112),hint));
    await reject(verifier,finish(tree,mutate(hint,0)));
    await stage(finish(tree,hint));
    const changed = Buffer.from(call.slice(2),"hex");
    changed[292]^=1;
    await reject(vault,"0x"+changed.toString("hex"));
    const receipt=await send(vault,call);
    await reject(vault,call);
    return {transactions:gas.length,gas:gas.reduce((a,b)=>a+b),peak:Math.max(...gas),
      bytes:sizes.reduce((a,b)=>a+b),vaultGas:gas.at(-1),hash:receipt.transactionHash};
  }
  return {verifier,vk,spend,front:"0x"+args[0].slice(-40)};
}
