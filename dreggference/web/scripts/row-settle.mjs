// Local Osaka rehearsal. Only public proof bytes cross the browser boundary.
import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {fileURLToPath} from "node:url";
import {readFileSync} from "node:fs";
import {join} from "node:path";

// Keep the gas and actual zero/nonzero byte counts together. The same
// proof shape with fresh randomness can have a different multiproof.
function wireCost(data,gas) {
  const input=Buffer.from(data.slice(2),"hex");
  const zeros=input.reduce((total,b)=>total+Number(b===0),0);
  const floor=21000+10*(4*input.length-3*zeros);
  assert.ok(gas>=floor && gas<=2**24);
  return {bytes:input.length,zeros,floor,gas};
}

export async function deployRows({tier,deploy,transact,rpc,sig,word,tail,pool,layers=false,stream=false,service=false}) {
  if (layers || stream) {
    if (stream) assert.ok(process.env.ROW_PAIR_PROVER,"Set ROW_PAIR_PROVER to the public map helper");
    assert.equal(await rpc("eth_chainId"),"0x7a69");
    assert.ok(process.env.ROW_LAYER_PROVER,"Set ROW_LAYER_PROVER to the local public layer helper");
  }
  const relay = (mode,input,...params) => JSON.parse(execFileSync("python3",[
    "-B",fileURLToPath(new URL("../../scripts/row_relay.py",import.meta.url)),mode==="solo"?"expand-layers":stream?mode+"-stream":layers?mode+"-layers":mode,tier,
    ...params
  ],{input,encoding:"utf8",maxBuffer:8*1024*1024,stdio:["pipe","pipe","inherit"]}));
  if (service) {
    assert.ok(!stream && !layers);
    assert.equal(await rpc("eth_chainId"),"0x7a69");
    assert.match(await rpc("web3_clientVersion"),/anvil/i);
  }
  const build = relay(service?"build-service":"build");
  const suffix = tier==="Everyday80" ? "Everyday" : "";
  const args = [];
  for (const name of ["RowStatement"+suffix,"RowPrefix"+suffix,"RowBind","RowScalar","RowFunctional"]) {
    args.push(word(await deploy(name)));
  }
  const tree = await deploy("RowTree");
  // The optional byte-table build targets the same ABI and statement.
  // Use only artifacts emitted into a separate local experiment directory.
  const byteDir=process.env.ROW_BYTE_DIR;
  const byteCode=name=>"0x"+readFileSync(join(byteDir,name+".init.bin")).toString("hex");
  const fold = byteDir
    ? (await transact(byteCode("RowFoldByte"),"0x0")).contractAddress
    : await deploy("RowFold");
  const openingCode=byteDir?byteCode("RowOpening-"+tier):build.opening;
  const opening=await transact(openingCode+word(tree)+word(fold),"0x0");
  args.push(word(opening.contractAddress),word(await deploy("RowPage")));
  const tower=process.env.ROW_TOWER
    ? (await transact("0x"+readFileSync(process.env.ROW_TOWER).toString("hex"),"0x0")).contractAddress : null;
  const terminal=build.phi
    ? (await transact(build.phi+args.at(-1),"0x0")).contractAddress : null;
  const implementation=service
    ? (await transact(build.judge+args.join("")+word(0),"0x0")).contractAddress : null;
  const p3=process.env.ROW_P3_BUNDLE;
  let dotArgs="",dotProof;
  if(p3) {
    assert.equal(await rpc("eth_chainId"),"0x7a69");
    assert.match(await rpc("web3_clientVersion"),/anvil/i);
    const init=JSON.parse(readFileSync(p3,"utf8"));
    const deployed=[];
    for(const code of init) deployed.push(code?(await transact(code,"0x0")).contractAddress:"0x0");
    const decision=execFileSync("python3",["-B",
      fileURLToPath(new URL("../../scripts/p3_dot.py",import.meta.url)),
      "--decision",...deployed.slice(0,6)],{encoding:"utf8",stdio:["ignore","pipe","inherit"]}).trim();
    dotProof=(await transact(decision,"0x0")).contractAddress;
    dotArgs=word(dotProof)+word(deployed[6]);
  }
  const verifier = (await transact(build.stages+args.join("")+word(pool)
    +(service?word(implementation):"")+(terminal?word(terminal):"")+(tower?word(tower):"")+dotArgs,"0x0")).contractAddress;
  const vk = await rpc("web3_sha3","0x"+build.blocks[0]);
  if (process.env.ROW_RESIDENT) {
    const deployments=[];
    const publish=async data=>{
      const handles=[];
      for(let i=0;i<data.length;i+=49150) {
        const body="00"+data.slice(i,i+49150);
        // PUSH2 size DUP1 PUSH1 10 PUSH0 CODECOPY PUSH0 RETURN
        const init="0x61"+(body.length/2).toString(16).padStart(4,"0")+"80600a5f395ff3"+body;
        const r=await transact(init,"0x0");
        assert.equal(await rpc("eth_getCode",r.contractAddress,"latest"),"0x"+body);
        handles.push(r.contractAddress.slice(2));
        deployments.push(Number(BigInt(r.gasUsed)));
      }
      return handles.join("");
    };
    for(const pages of [build.blocks,build.soloBlocks].filter(Boolean))
      for(let i=0;i<pages.length;i++) pages[i]=await publish(pages[i]);
    console.log(JSON.stringify({residentDeployments:deployments,gas:deployments.reduce((x,y)=>x+y,0)}));
  }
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
  const batch=stream && (await import("./row-stream.mjs")).publicStream(
    {rpc,verifier,transact,wireCost,build,encode,relay,vk});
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
  async function run(vault,result,paired,payer) {
    const prefix = result.statement+result.proof.slice(0,23392*2);
    const y = result.proof.slice(26384*2,44624*2);
    const grouped=stream && paired;
    const blocks=stream?build.soloBlocks:build.blocks;
    const {tree,hint,phi,dot,swapped,advice,answerNanos,quotientNanos,release,priorWire=[]} = grouped
      ? await batch.take(result)
      : relay(stream?"solo":"expand",Buffer.from(result.statement+result.proof,"hex"),stream?build.soloKey:vk);
    const wire = [...priorWire];
    const gas = wire.map(r=>r.gas);
    const send = async (target,data) => {
      const receipt=await transact(data,"0x0",target,payer);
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
    const preparation = grouped ? release : (layers || stream)
      ? encode("prepareLayers(bytes,bytes,bytes)",[prefix,blocks[0],advice])
      : encode("prepare(bytes,bytes)",[prefix,blocks[0]]);
    let state=next(await stage(preparation));
    assert.equal("0x"+state.slice(64,128),result.digest);
    const mutate = (hex,at) => {
      const copy = Buffer.from(hex,"hex");
      copy[at] ^= 1;
      return copy.toString("hex");
    };
    if (grouped) await reject(verifier,release);
    else await reject(verifier,encode("step(bytes,bytes)",[state,mutate(blocks[1],0)]));
    for (const block of grouped?[]:blocks.slice(1)) {
      state=next(await stage(encode("step(bytes,bytes)",[state,block])));
    }
    const joint=!!terminal && !!process.env.ROW_JOIN_PHI;
    if(terminal) assert.equal(phi.length,13600);
    const openingAdvice=phi?.slice(0,11600);
    const endpoint=joint?phi.slice(11600):"";
    const bind=point=>encode("start(bytes,bytes)",[state,result.proof.slice(0,44624*2)+point]);
    let dotCost;
    if(p3) {
      const prefix=result.proof.slice(0,23392*2);
      const data=cert=>encode("proveDot(bytes,bytes,bytes)",[state,prefix,cert]);
      // The original unproved continuation cannot activate the next step.
      await reject(verifier,bind(endpoint));
      for(const offset of [0,32,968,1328,dot.length/2-1])
        await reject(verifier,data(mutate(dot,offset)));
      if(swapped) {
        // This changes the authenticated operands, but retains all products
        // and the sum. First check that the proof itself is valid.
        assert.equal(swapped.slice(2656,2736),dot.slice(2656,2736));
        const subject=await rpc("web3_sha3","0x"+state.slice(2160)+prefix.slice(0,23344*2)+dot.slice(2656,2736));
        const checked=await rpc("eth_call",{to:dotProof,data:sig("checkedDotPoint()")+subject.slice(2)+swapped},"latest");
        assert.equal(checked.length,2+312*2);
        await assert.rejects(()=>rpc("eth_call",{to:verifier,data:data(swapped)},"latest"),/dot operands/);
      }
      const used=data(dot);
      state=next(await stage(used));
      dotCost=wire.at(-1);
      await reject(verifier,used);
      await reject(vault,call);
    }
    if (joint) await reject(verifier,bind(mutate(endpoint,0)));
    const bound=await stage(bind(endpoint));
    state=next(bound);
    const fs=logBytes(bound.logs[0])+result.proof.slice(25960*2,26360*2)+result.proof.slice(-32,-16);
    if(terminal) {
      const project=proof=>encode("projectPhi(bytes,bytes,bytes)",[state,y,proof]);
      for(const pos of [0,720,760,5799]) await reject(verifier,project(mutate(openingAdvice,pos)));
      if (!joint) {
        await stage(project(openingAdvice));
        await reject(verifier,project(openingAdvice));
      }
    } else {
      state=next(await stage(encode("basis(bytes)",[state])));
      await stage(encode("project(bytes,bytes)",[state,y]));
    }
    await reject(vault,call);
    const close=(t,q,e)=>encode("closePhi(bytes32,bytes,bytes,bytes,bytes,bytes,bytes,bytes)",
      [state,openingAdvice,t,fs,y,q,e],result.digest.slice(2));
    const finish = (treeData,quotient,spendCall=call.slice(2)) => joint?close(treeData,quotient,spendCall):encode("finish(bytes32,bytes,bytes,bytes,bytes,bytes)",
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
      const leg=(s,t,q)=>joint?close(t,q,s):encode("stageLeg(bytes,bytes,bytes,bytes,bytes)",[s,t,fs,y,q]);
      await reject(verifier,leg(mutate(result.statement,128),tree,hint));
      await reject(verifier,leg(result.statement,mutate(tree,112),hint));
      await reject(verifier,leg(result.statement,tree,mutate(hint,0)));
      last=leg(result.statement,tree,hint);
    }
    const receipt=await stage(last);
    await reject(verifier,last);
    await reject(vault,call);
    if (paired) assert.ok(await ready(result));
    return {...(p3?{p3Residual:dotCost,swapRefused:!!swapped}:{}),...(joint?{joined:true,phiBytes:6800}:terminal?{phiGas:gas.at(-2),phiBytes:5800}:{}),...(advice?{layerAdvice:advice.length/2,answerNanos,quotientNanos}:{}),transactions:gas.length,gas:gas.reduce((a,b)=>a+b),peak:Math.max(...gas),
      wire,bytes:wire.reduce((sum,r)=>sum+r.bytes,0),hash:receipt.transactionHash,
      ...(joint?{jointFinalGas:gas.at(-1)}:paired?{openingOnlyGas:gas.at(-1)}:{openingAndVaultGas:gas.at(-1)})};
  }
  const direct=(vault,result,payer)=>run(vault,result,false,payer);
  const spend = service ? (await import("./row-service.mjs")).serviceMeter(
    {rpc,transact,sig,word,verifier,wireCost,encode,relay,build,direct}) : direct;
  const stageLeg=(vault,result)=>run(vault,result,true);
  return {stageGroup:batch?.stageGroup,verifier,vk,spend,quote,stageLeg,pairCall,settlePair,ready,clearCall,front:"0x"+args[0].slice(-40)};
}
