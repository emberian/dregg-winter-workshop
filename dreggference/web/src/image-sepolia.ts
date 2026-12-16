// Read only the archived public calls. No provider, vault, or browser storage.
import {sha256} from "@noble/hashes/sha2.js";
import {bytesToHex, utf8} from "./encoding";
import {evmMemoHash, evmSpendDigest} from "./evm-discovery";
import {encodeDeliveredSpend} from "./evm-delivered-exit";
import {offerObject, type Inspectable} from "./image";
import type {ProofPart} from "./proof-layout";
import type {SepoliaTrace, SepoliaSpan} from "./sepolia-trace";

export const journey = ["Deposit", "Transfer", "Publish root", "Bob exits", "Alice exits"];
export const stepId = (i:number) => "sepolia/"+i;
export const statementFields = ["Scope","Pool root","Nullifier 1","Nullifier 2","Output 1","Output 2","Output 3",
  "Asset","Public wei","Recipient","Memo hash"];
const hex=(v:Uint8Array)=>"0x"+bytesToHex(v);
const hash=(v:Uint8Array)=>hex(evmMemoHash(v));
const words=(v:Uint8Array)=>statementFields.map((_,i)=>hex(v.subarray(i*32,i*32+32)));
const source="Archived calldata and receipts · Ethereum Sepolia";

function check(ok:boolean): asserts ok {
  if(!ok)throw Error("Sepolia capture does not match this direct S03 payment.");
}

// p3_native::prove and p3_native_pcs::transcribe, salted log inverse rate 8.
// All byte positions include the 8-byte envelope. Only the sibling tail varies.
export function proofSections(bytes:number):ProofPart[] {
  let at=0;
  const part=(label:string,n:number,detail:string):ProofPart=>({label,detail,start:at,end:at+=n});
  const parts=[
    part("Profile",8,"DWWP3S03 · one direct proof"),
    part("Trace root",32,"Keccak commitment to the shared trace"),
    part("Gates",1632,"22 sumcheck rounds · 5 coefficients then 21 triples over Poly192"),
    part("A, B, C",72,"Three gate evaluations projected into the wiring claim"),
    part("Wiring",1080,"23 rounds · one coefficient then 22 pairs over Poly192"),
    part("Value",24,"Claimed trace value at the derived point"),
    part("Opening",3256,"Tensor, WHIR commitments, out-of-domain answers, sumchecks and final polynomial"),
    part("Ring fold",3624,"Advice for the folded ring-switch check"),
    part("Tree 1",27*16*8,"27 rows of 16 Poly64 elements"),
    part("Tree 2",22*16*24,"22 rows of 16 Poly192 elements"),
    part("Tree 3",17*16*24,"17 rows of 16 Poly192 elements"),
    part("Salts",66*64,"Eight Poly64 salt elements per opened row"),
  ];
  check(bytes>at&&(bytes-at)%32===0);
  parts.push(part("Siblings",bytes-at,(bytes-at)/32+" shared Merkle authentication hashes"));
  return parts;
}

export type PaymentRun={trace:SepoliaTrace;calls:Uint8Array[]};
let loaded:PaymentRun|undefined;
export function paymentRun(){return loaded!;}

async function read(url:string) {
  const target=new URL(url,location.href);
  check(target.origin===location.origin&&target.pathname.startsWith("/proofs/"));
  const result=await fetch(target,{redirect:"error"});
  if(!result.ok)throw Error("Sepolia payment archive unavailable.");
  return result;
}
export async function restoreSepolia() {
  if(loaded)return;
  // Pin all five receipt identities and calldata hashes to the annotated test.
  const manifest=new Uint8Array(await (await read("/proofs/sepolia.json")).arrayBuffer());
  check(bytesToHex(sha256(manifest))==="1ef3f7ffccab477f4aab167fbb8cc3248fe92bab8502ff426235afba47233ab7");
  const trace:SepoliaTrace=JSON.parse(utf8(manifest));
  const {steps,scope,vault,verifier,chainId,profile,spendVkDigest}=trace;
  const calls=await Promise.all(steps.map(async s=>{
    const data=new Uint8Array(await (await read(s.calldataUrl)).arrayBuffer());
    check(s.calldataBytes===data.length&&hash(data)===s.calldataKeccak256);
    return data;
  }));
  // Publish only after all slices, delivery digests and ABI framing agree.
  const graph:Inspectable[]=[];
  const add=(o:Omit<Inspectable,"source">)=>graph.push({source,state:"archived",...o});
  const links=Object.fromEntries(journey.map((name,i)=>[name,stepId(i)]));
  add({id:"sepolia",kind:"Wallet run",title:"200 wei through Pool5",fields:{
    network:"Ethereum Sepolia",chainId:String(chainId),profile,route:"Direct · one proof per spend",
    "Gas used":steps.reduce((n,s)=>n+s.gasUsed,0),"Fees (wei)":steps.reduce((n,s)=>n+BigInt(s.feeWei),0n),
    "Wallet test":"Bob 150 wei · Alice 50 wei change","Public exits":"150 + 50 wei",
    "Capture":"Bytes and digest checks only. Inclusion relies on the archived RPC responses."},
    refs:{...links,vault:"sepolia/vault",router:"sepolia/router"}});
  add({id:"sepolia/vault",kind:"Vault",title:"Pool5 · ETH",fields:{vault,scope,"First root":steps[0]!.root,
    "Published root":steps[2]!.root},refs:{...links,router:"sepolia/router"}});
  add({id:"sepolia/router",kind:"Router",title:"Direct S03",fields:{verifier,profile,spendVkDigest,
    "Shared wiring book":false,"Log inverse rate":8},refs:{vault:"sepolia/vault"}});
  steps.forEach((s,i)=>{
    const id=stepId(i), bytes=calls[i]!, name=journey[i]!;
    const refs:Record<string,string>={vault:"sepolia/vault",run:"sepolia"};
    const fields:Inspectable["fields"]={block:s.block,method:s.method,"Gas used":s.gasUsed,"Fee (wei)":s.feeWei,
      "Value (wei)":s.valueWei,...(s.exitWei?{"Payout (wei)":s.exitWei}:{}),root:s.root,tx:s.tx,from:s.from,to:s.to,
      "Block hash":s.blockHash,"Calldata bytes":bytes.length,Keccak:s.calldataKeccak256};
    if(s.kind==="deposit")fields.commitment=s.commitments[0]!;
    if(s.kind==="transfer"||s.kind==="exit"){
      const exit=s.kind==="exit";
      check(!!s.statement&&!!s.proof&&s.to===verifier&&s.memos.length===(exit?0:1));
      const slice=(p:SepoliaSpan)=>{
        const raw=bytes.subarray(p.offset,p.offset+p.bytes);
        check(raw.length===p.bytes&&hash(raw)===p.keccak256);
        return raw;
      };
      const statement=slice(s.statement), proof=slice(s.proof), memo=exit?new Uint8Array():slice(s.memos[0]!);
      const values=words(statement);
      const delivery=exit?statement.slice().fill(0,128,224):statement;
      check(utf8(proof.slice(0,8))===profile&&encodeDeliveredSpend(statement,memo,proof)===hex(bytes)&&
        values[0]===scope&&values[1]===s.root&&values.slice(2,4).join()===s.nullifiers.join()&&
        (exit||values.slice(4,7).join()===s.commitments.join())&&BigInt(values[8]!)===BigInt(s.exitWei??0)&&
        values[10]===s.memoHash&&hex(evmSpendDigest(delivery))===s.deliveryDigest);
      const parts=proofSections(proof.length);
      const sid=id+"/statement",pid=id+"/proof";
      Object.assign(refs,{statement:sid,proof:pid,router:"sepolia/router"});
      fields["Delivery digest"]=s.deliveryDigest!;
      if(!exit){
        refs.memo=id+"/memo";
        add({id:refs.memo,kind:"Ciphertext",title:"Three discovery envelopes",bytes:memo,
          fields:{"Bytes":memo.length,"Keccak":hash(memo),"Output order":"One encrypted envelope per slot"},
          refs:{statement:sid,transaction:id},layout:()=>[
            {start:0,end:8,label:"Header",detail:"DRGUMEM1"},
            ...[0,1,2].map(n=>({start:8+n*2126,end:8+(n+1)*2126,label:"Output "+(n+1),detail:"DRGDISC2 · ML-KEM-1024 discovery envelope"}))]});
      }
      add({id:pid,kind:"Proof",title:name+" · S03",bytes:proof,layout:()=>parts,refs:{transaction:id,statement:sid,router:"sepolia/router"},
        fields:{profile,"Bytes":proof.length,"Calldata offset":s.proof.offset,Keccak:hash(proof),
          "Trace root":hex(proof.slice(8,40)),"Delivery digest":s.deliveryDigest!}});
      add({id:sid,kind:"Statement",title:name+" · 44 words",bytes:statement,
        fields:{...Object.fromEntries(statementFields.map((key,j)=>[key,values[j]!])),
          "Calldata offset":s.statement.offset,"Spend digest":hex(evmSpendDigest(statement)),
          "Delivery digest":s.deliveryDigest!,...(exit?{"Exit log":"The router zeroes three empty outputs after verification."}:{})},
        refs:{transaction:id,proof:pid,root:stepId(exit?2:0),...(refs.memo?{memo:refs.memo}:{})},
        layout:()=>statementFields.map((label,j)=>({start:j*32,end:j*32+32,label,
          detail:label+" · circuit words "+4*j+"–"+(4*j+3)}))});
    }
    add({id,kind:"Transaction",title:name+" · "+s.block,bytes,fields,refs});
  });
  loaded={trace,calls};
  graph.forEach(offerObject);
}
