import {sha256} from "@noble/hashes/sha2.js";
import {base64ToBytes,bytesToHex,hexToBytes,concatBytes} from "./encoding";
import {statement,pathRoot, type Step} from "./coreceipt";
import {type EvidenceBundle, type ProofEvidence, loadEvidence, readStatement, verifyProof} from "./evidence";
import {type ProofPart, proofLayout, statementLayout} from "./proof-layout";
import {objects, offerObject, inspectObject, type Inspectable, type Scalar} from "./image";

const hash=(b:Uint8Array)=>bytesToHex(sha256(b));
const names={transfer:"JoinSplit",funding:"Order funding",fill:"CoReceipt",payword:"PayWord"} as const;
const bundles=new Map<string,EvidenceBundle>();
export function bundleFor(id:string){return bundles.get(id);}
export function openEvidence(bundle:EvidenceBundle){
  const root=reflectEvidence(bundle);
  inspectObject(root);
}
const source="Public transaction · Solana Devnet";
const receiptParts:ProofPart[]=[
  {start:0,end:8,label:"Magic",detail:"PQVERF02"},
  {start:8,end:40,label:"Key digest",detail:"Deployed verifier key"},
  {start:40,end:72,label:"Statement root",detail:"Commitment to the indexed public words"},
  {start:72,end:74,label:"Batch size",detail:"Little-endian unsigned integer"},
  {start:74,end:75,label:"Tier",detail:"Proof security profile"},
  {start:75,end:76,label:"Flags",detail:"Reserved"},
  {start:76,end:80,label:"Proof length",detail:"Little-endian byte count"},
];

function result(subject:string,operation:string,ok:boolean,fields:Record<string,Scalar>):Inspectable{
  return {id:"check/"+crypto.randomUUID(),kind:"Decision",title:operation+" · "+(ok?"accepted":"rejected"),
    fields:{accepted:ok,...fields},source:"Local calculation",state:ok?"accepted":"rejected",refs:{subject}};
}

function projectStage(base:string,p:ProofEvidence,root:string,addr:string,add:(o:Inspectable)=>void){
  const receipt=base+"/receipt",proof=base+"/proof",words=base+"/statement",key=base+"/key",stage=base+"/stage";
  const keyHash=p.receipt.slice(16,80),expected=p.receipt.slice(80,144);
  const name=names[p.kind];
  const raw=hexToBytes(p.receipt,80);
  const proofSize=new DataView(raw.buffer,raw.byteOffset,raw.byteLength).getUint32(76,true);
  const refs={transaction:root,proof,statement:words,key,stage};
  const vf=p.receipt.slice(148,150)==="01";
  const actual=statement(p.words);
  const disabled=!p.proof?"Proof bytes have not been retrieved.":!p.vk?"Key bytes unavailable.":!vf?"Local replay requires Everyday80.":undefined;
  const original:Inspectable={id:proof,kind:"Proof",title:name+" proof",source,
    fields:{size:proofSize,profile:vf?"Everyday80":"Other",...(p.proof?{"SHA-256":hash(p.proof)}:{availability:"Not retrieved"})},
    refs:{receipt,statement:words,key,stage},state:"archived",
    ...(p.proof?{bytes:p.proof,layout:()=>proofLayout(p.proof!,raw)}:{}),
    actions:[{name:"Verify proof",...(disabled?{disabled}:{}),run:async()=>{
      if(disabled)throw Error(disabled);
      const code=await verifyProof(p);
      if(code<0)throw Error("Verifier input error ("+code+").");
      return result(proof,"Proof",code===0,{"verifier":"Local Rust · WASM",statement:expected,"proof SHA-256":hash(p.proof!)});
    }}]};
  add(original);
  add({id:words,kind:"Statement",title:name+" inputs",source,bytes:p.words,layout:()=>statementLayout(p.words),
    fields:{words:p.words.length/8,"root matches":actual===expected,computed:actual,expected},
    refs:{receipt},actions:[{name:"Recompute root",run:()=>result(words,"Statement",statement(p.words)===expected,{computed:statement(p.words),expected})}]});
  add({id:key,kind:"Verification key",title:name+" key",source,
    ...(p.vk?{bytes:p.vk}:{}),refs:{proof,receipt},fields:{length:p.vk?.length??"Unavailable","digest in receipt":keyHash,
      ...(p.key?{account:p.key}:{}),...(p.vk?{"file SHA-256":hash(p.vk)}:{}),verifier:addr}});
  const rows=p.archive?.rows??[];
  add({id:stage,kind:"Proof stage",title:"Upload and close",source,refs:{proof,transaction:root},
    fields:{address:p.stage,transactions:p.history?.length??"History unavailable",
      ...(rows.length?{"Total CU":rows.reduce((n,r)=>n+r.cu,0),"Fees (lamports)":rows.reduce((n,r)=>n+r.fee,0)}:{})}});
  add({id:receipt,kind:"Receipt",title:name+" receipt",source,bytes:raw,layout:()=>receiptParts,
    refs,fields:{format:"PQVERF02","proof bytes":proofSize,"statement root":expected,"VK digest":keyHash},
    actions:original.actions!.slice(0,1)});
  return receipt;
}

function output(root:string,index:number|undefined,cm:string,path:Step[]|undefined,pool:string,expected:string,id:string):Inspectable{
  const available=path&&index!==undefined;
  const fields:Record<string,Scalar>={position:index??"Unknown",commitment:cm};
  if(available)fields["path levels"]=path.length;
  return {id,kind:"Output",title:index===undefined?"Output commitment":"Leaf "+index,source,fields,
    bytes:hexToBytes(cm,32),refs:{transaction:root,pool},
    actions:[{name:"Verify path",...(available?{}:{disabled:"No authentication path in this evidence."}),
      run:()=>{
        if(!path||index===undefined)throw Error("No path for this output.");
        const actual=pathRoot(cm,index,path);
        return result(id,"Membership",actual===expected,{position:index,computed:actual,expected,commitment:cm});
      }}]};
}

// The same projection is used for a live RPC result, a packed capture or
// a locally rechecked import. Never identify two snapshots by account alone.
export function reflectEvidence(bundle:EvidenceBundle){
  const {signature:sig,data,proofs}=bundle;
  const f=readStatement(data,sig),t=data.transaction;
  const id="tx/"+sig;
  const pool=id+"/pool", program=id+"/program",act:Record<string,string>={};
  const title="mode" in f?"PayWord close":"outputs" in f?"Private transfer":"Atomic swap";
  const add=(o:Inspectable)=>{offerObject(o);bundles.set(o.id,bundle);};
  for (const p of proofs) {
    const base=id+"/"+p.kind;
    act[names[p.kind]]=projectStage(base,p,id,f.pool.verifier,add);
  }
  const leaves="outputs" in f?f.outputs:[f.proceeds];
  leaves.forEach((cm,i)=>{
    const at="outputs" in f?f.first+i:data.leaf;
    const oid=id+"/output/"+i;
    const steps=data.paths?.[i]??(i===0?data.path:undefined);
    add(output(id,at,cm,steps,pool,f.pool.root,oid));
    act["output "+(i+1)]=oid;
    if(steps){
      const pid=oid+"/path";
      const body=concatBytes(...steps.map(step=>concatBytes(Uint8Array.of(step.position),...step.siblings.map(x=>hexToBytes(x,32)))));
      add({id:pid,kind:"Merkle path",title:"Path · leaf "+at,source,bytes:body,refs:{output:oid,pool},
        layout:()=>steps.map((s,i)=>({label:"Level "+i,start:i*97,end:i*97+97,detail:"Position "+s.position+" · three siblings"})),
        fields:{levels:steps.length,position:at??"Unknown",root:f.pool.root}});
      const node=objects.get(oid)!;
      add({...node,refs:{...node.refs,path:pid}});
    }
  });
  const marker=(s:string,account:string,i:number)=>{
    const mid=id+"/marker/"+i;
    add({id:mid,kind:"Nullifier",title:"Spent input "+i,source,
      refs:{transaction:id,pool},bytes:hexToBytes(s,32),fields:{nullifier:s,address:account}});
    act["nullifier "+i]=mid;
  };
  marker(f.nf,f.marker,1);
  if("nf1" in f)marker(f.nf1,f.marker1,2);
  if("fundingMarkers" in f) f.fundingMarkers.forEach((m,i)=>marker(m.nf,m.marker,i+2));
  const funding=proofs.find(p=>p.kind==="funding");
  if(funding){
    const links=objects.get(id+"/funding/statement")!;
    const outputs:Record<string,string>={};
    for(let i=0;i<3;i++){
      const bytes=funding.words.slice(128+32*i,160+32*i);
      const target=id+"/funding/output/"+i;
      add({id:target,kind:"Commitment",title:"Funding output "+(i+1),source,bytes,
        fields:{index:i,commitment:bytesToHex(bytes),empty:bytes.every(b=>b===0)},
        refs:{statement:links.id,transaction:id}});
      outputs["output "+(i+1)]=target;
    }
    add({...links,refs:{...links.refs,...outputs}});
  }
  add({id:pool,kind:"Pool snapshot",title:"Pool5 · "+f.pool.count+" leaves",source,
    bytes:base64ToBytes(data.pool.value.data[0]),refs:{transaction:id,verifier:program},
    fields:{leaves:f.pool.count,"observed slot":f.pool.slot,root:f.pool.root,account:f.pool.address,scope:bytesToHex(f.pool.scope)}});
  add({id:program,kind:"Program",title:"D12 verifier",source,fields:{address:f.pool.verifier},refs:{pool}});
  const primary=proofs.at(-1)!;
  const action=objects.get(id+"/"+primary.kind+"/proof")!.actions![0]!;
  const item:Inspectable={id,title,kind:"Transaction",source,
    fields:{slot:t.slot,"Proof stages":proofs.length,"Final transaction CU":t.meta.computeUnitsConsumed,
      "Fee (lamports)":t.meta.fee,signature:sig,solver:f.solver,
      ...("buy" in f?{"sold (raw)":f.sold,"received (raw)":f.buy,minimum:f.minimum}:
         "mode" in f?{mode:f.mode,expiry:f.expiry}:{withdrawal:f.withdrawal,fee:f.relayerFee})},
    refs:{...act,pool},
    actions:[{...action,name:proofs.length>1?"Verify fill":"Verify proof"},
      ...(proofs.length>1?[{...objects.get(id+"/funding/proof")!.actions![0]!,name:"Verify funding"}]:[]),
      {name:"Read latest snapshot",run:async()=>reflectEvidence(await loadEvidence(sig,true))}]};
  add(item);
  return item;
}
