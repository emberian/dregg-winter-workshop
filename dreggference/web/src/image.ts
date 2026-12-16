// The in-memory object space. Fields and links carry public values only.
// Action implementations live in the installed app, never in imported JSON.
import { sha256 } from "@noble/hashes/sha2.js";
import { bytesToBase64, bytesToHex, base64ToBytes } from "./encoding";
export type Scalar = string | boolean | number | bigint;
export type Message = {name:string; disabled?:string; run:()=>Inspectable|Promise<Inspectable>};
export type Inspectable = {
  id:string; kind:string; title:string; source:string;
  fields: Record<string, Scalar>;
  refs?: Record<string,string>;
  bytes?: Uint8Array;
  layout?: () => import("./proof-layout").ProofPart[];
  actions?: Message[];
  state?:"live"|"accepted"|"rejected"|"pending"|"edited"|"archived";
};
export const objects = new Map<string, Inspectable>();
export const imageEvents = new EventTarget();
export function offerObject(item:Inspectable):void {
  objects.set(item.id,item);
  imageEvents.dispatchEvent(new CustomEvent("update",{detail:item.id}));
}
export function inspectObject(item:Inspectable):void {
  offerObject(item);
  if(typeof document!=="undefined" && document.getElementById("image-view")){
    const hash="#image/"+encodeURIComponent(item.id);
    if(location.hash===hash) imageEvents.dispatchEvent(new CustomEvent("focus",{detail:item.id}));
    else location.hash=hash;
  }
}
export function reachable(entry:string):Inspectable[]{
  const found:Inspectable[]=[];
  const pending=new Set([entry]);
  for(const id of pending) {
    const object=objects.get(id);
    if(!object)continue;
    found.push(object);
    for(const ref of Object.values(object.refs??{}))pending.add(ref);
  }
  return found;
}
export function encodeObjects(items:Inspectable[]):string {
  return JSON.stringify({format:"dregg.image/1",objects:items.map(({id,kind,title,source,fields,refs,bytes,state})=>({
    id,kind,title,source,state,fields,refs,
    bytes:bytes?{length:bytes.length,sha256:bytesToHex(sha256(bytes)),base64:bytesToBase64(bytes)}:undefined,
  }))},(_,v)=>typeof v==="bigint"?{bigint:String(v)}:v);
}
export function readObjects(text:string):Inspectable[]{
  if(text.length>64*1024*1024) throw Error("The file exceeds the 64 MiB import limit.");
  const {format,objects:items}=JSON.parse(text);
  if(format!=="dregg.image/1"||!Array.isArray(items)||!items.length||items.length>4096)
    throw Error("Expected a Dregg image containing 1–4,096 objects.");
  const ids=new Set<string>();
  const prefix="file/"+crypto.randomUUID()+"/";
  function label(v:unknown,max=1024){
    if(typeof v!=="string"||v.length>max||!v)throw Error("Invalid object label.");
    return v;
  }
  function dictionary(v:unknown) {
    if(!v||typeof v!=="object"||Array.isArray(v)||Object.keys(v).length>4096)
      throw Error("Expected a bounded field or reference table.");
    return Object.entries(v);
  }
  return items.map(it=>{
    const id=prefix+label(it.id);
    if(ids.has(id))throw Error("Duplicate object identity.");
    ids.add(id);
    const refs=Object.fromEntries(dictionary(it.refs??{}).map(([k,v])=>[label(k),prefix+label(v)]));
    const fields=Object.fromEntries(dictionary(it.fields).map(([k,v])=>{
      if(v && typeof v==="object" && "bigint" in v && typeof v.bigint==="string" && /^-?[0-9]{1,200}$/.test(v.bigint))
        return [label(k),BigInt(v.bigint)];
      if(typeof v!=="boolean" && !Number.isFinite(v) && !(typeof v==="string"&&v.length<=65536))
        throw Error("Invalid field value.");
      return [label(k),v];
    }));
    let bytes:Uint8Array|undefined;
    if(it.bytes!==undefined){
      bytes=it.bytes.base64==="" ? new Uint8Array() : base64ToBytes(label(it.bytes.base64,64*1024*1024));
      if(bytes.length!==it.bytes.length ||bytesToHex(sha256(bytes))!==it.bytes.sha256)
        throw Error("Byte length or SHA-256 mismatch.");
    }
    // File claims cannot replace a network object, supply executable code
    // or restore the original verification state.
    return {id,kind:label(it.kind),title:label(it.title),source:"Unverified file · "+label(it.source),
      fields,refs,...(bytes?{bytes}:{}),state:"archived" as const};
  });
}
