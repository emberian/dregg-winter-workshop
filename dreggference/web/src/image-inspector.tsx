import { For, Show, createMemo, createSignal } from "solid-js";
import { Tabs } from "@kobalte/core/tabs";
import { ByteView } from "./image-bytes";
import { codeLinks, repoCode } from "./plates/code-ref";
import { objects, type Inspectable, type Scalar, type Message } from "./image";
import { bundleFor } from "./image-evidence";

const short=(s:string)=>s.length>24?s.slice(0,11)+"…"+s.slice(-8):s;
export const display=(v:Scalar)=>typeof v==="string"?v:typeof v==="boolean"?v?"Yes":"No":v.toLocaleString("en-US");
export const linkTo=(id:string,offset?:number)=>"#image/"+encodeURIComponent(id)+(offset===undefined?"":"/"+offset);
export function save(data:string|Uint8Array,name:string) {
  const a=document.createElement("a");
  const file=typeof data==="string"?new Blob([data],{type:"application/json"}):
    new Blob([data.slice().buffer],{type:"application/octet-stream"});
  a.href=URL.createObjectURL(file);a.download=name;a.click();
  setTimeout(()=>URL.revokeObjectURL(a.href),2000);
}
export function topics(item:Inspectable):string[]{
  if(item.id.startsWith("file/"))return [];
  if(item.id==="sepolia"||item.id.startsWith("sepolia/")){
    if(item.kind==="Proof")return ["ethProof","sepolia"];
    if(item.kind==="Statement"||item.kind==="Ciphertext")return ["ethStatement"];
    if(item.kind==="Vault"||["sepolia/0","sepolia/2"].includes(item.id))return ["ethVault"];
    return ["sepolia","ethStatement","ethProof"];
  }
  const kind=item.kind.toLowerCase(), type=item.id.split("/")[2];
  const stage=type&&["funding","fill","transfer","payword"].includes(type)?type:
    (/\/marker\/[23]$/.test(item.id)&&bundleFor(item.id)?.proofs.some(p=>p.kind==="funding"))?"funding":
    bundleFor(item.id)?.proofs.at(-1)?.kind;
  const primary =
    item.id.startsWith("history/")?["recurrence","paymentBook","paymentStep","paymentGkr","paymentProof"]:
    kind==="receipt"?["receipt","stage"]:
    kind==="statement"?["statement"]:
    kind==="proof"?["proof","wprg","sumcheck","ring","work","slabQueries","folding"]:
    kind==="verification key"?["key","wprg"]:
    kind==="nullifier"?["spent"]:
    kind==="proof stage"?["stage"]:
    kind==="output"||kind==="merkle path"?["tree","opening"]:
    kind.includes("pool")?["pool","tree"]:
    /worker|projection|encrypted|token/.test(kind)?["compute","encrypted","payword"]:
    /semvm|zolean/.test(kind)?["semvm","lab"]:
    /cuckoo|escrowreceipt/.test(kind)?["cuckoo"]:
    /pricing|quote|offer|price/.test(kind)?["pricing"]:
    /recover/.test(kind)?["recovery"]:
    /authority/.test(kind)?["authority"]:
    /research/.test(item.id)?["research","history"]:
    /directory|naming|pir/.test(kind)?["naming","cuckoo"]:stage?[]:["lab"];
  return [...new Set([...primary,...(stage?[stage]:[])])];
}
export type PickObject=(id:string,offset?:number)=>void;
export function ObjectLink(props:{id:string;select:PickObject;label:string;caption?:string;offset?:number}){
  return <a class="im-object-link" href={linkTo(props.id,props.offset)}
    onClick={event=>{if(event.ctrlKey||event.metaKey||event.shiftKey)return;event.preventDefault();props.select(props.id,props.offset)}}>
    <span>{props.label}</span><strong>{props.caption??objects.get(props.id)?.title??short(props.id)}</strong>
  </a>;
}
export function Fields(props:{item:Inspectable;select:PickObject}){
  return <dl class="im-fields">
    <For each={Object.entries(props.item.fields)}>{([name,value])=>{
      const sig=typeof value==="string"&&/^[1-9A-HJ-NP-Za-km-z]{86,88}$/.test(value);
      const pub=typeof value==="string"&&/^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(value)&&/address|verifier|solver|marker|account|AMM|mint|signature/i.test(name);
      const eth=props.item.id.startsWith("sepolia/")&&typeof value==="string"&&
        ((name==="tx"&&/^0x[\da-f]{64}$/.test(value))||/^0x[\da-f]{40}$/.test(value));
      const href=eth?"https://sepolia.etherscan.io/"+(name==="tx"?"tx/":"address/")+value:
        sig?"#activity/"+value:pub?"https://explorer.solana.com/address/"+value+"?cluster=devnet":null;
      const text=display(value);
      return <div classList={{long:text.length>23}}>
        <dt>{name}</dt>
        <dd>{href?<a href={href} target={pub||eth?"_blank":undefined} rel="noopener">{text}</a>:text}</dd>
      </div>;
    }}</For>
  </dl>;
}
export function Inspector(props:{item:Inspectable;onPick:PickObject;at:number;revision:number;
  run:(m:Message)=>void;busy:boolean;changeByte:(pos:number)=>void;pin:()=>void;pinned:boolean}){
  const o=()=>props.item;
  const [tab,setTab]=createSignal(props.at>=0&&o().bytes?"bytes":"info");
  const anchors=createMemo(()=>[...new Map(topics(o()).flatMap(codeLinks).map(a=>[a.path+"#"+a.from,a])).values()]);
  const reverse=createMemo(()=>{
    void props.revision;
    return [...objects.values()].flatMap(owner=>Object.entries(owner.refs??{})
      .filter(([,v])=>v===o().id).map(([name])=>({owner,name}))).filter(({owner})=>owner.id!==o().id);
  });
  return <div class="im-inspector">
    <div class="im-id">
      <div><span>{o().kind}</span><button onClick={()=>props.pin()} aria-pressed={props.pinned}>{props.pinned?"Unpin":"Pin"}</button></div>
      <h2>{o().title}</h2>
      <small>{o().source}</small>
    </div>
    <Show when={o().id.startsWith("file/")}><div class="im-notice">Unverified file. Labels and claims came from this file. No actions or authority imported.</div></Show>
    <Show when={o().actions?.length}>
      <div class="im-actions"><For each={o().actions}>{a=>
        <div><button type="button" disabled={!!a.disabled||props.busy} onClick={()=>props.run(a)}>{a.name}</button>
        <Show when={a.disabled}><small>{a.disabled}</small></Show></div>}</For></div>
    </Show>
    <Tabs value={tab()} onChange={setTab}>
      <Tabs.List class="im-tabs" aria-label="Inspector views">
        <Tabs.Trigger value="info">Fields</Tabs.Trigger>
        <Show when={o().bytes?.length}><Tabs.Trigger value="bytes">Bytes</Tabs.Trigger></Show>
        <Tabs.Trigger value="links">Links</Tabs.Trigger>
        <Show when={anchors().length}><Tabs.Trigger value="source">Code</Tabs.Trigger></Show>
      </Tabs.List>
      <Tabs.Content value="info">
        <Fields item={o()} select={props.onPick}/>
        <div class="im-links">
          <For each={Object.entries(o().refs??{})}>{([name,id])=>
            <ObjectLink id={id} label={name} select={props.onPick}/>}</For>
        </div>
        <Show when={anchors().length}>
          <h3>Implementation & proofs</h3>
          <For each={anchors().slice(0,3)}>{a=>
            <a class="im-src" href={repoCode(a)} target="_blank" rel="noopener"><span>{a.language}</span>{a.name}</a>}
          </For>
          <button class="im-extra" onClick={()=>setTab("source")}>View source and assumptions</button>
        </Show>
      </Tabs.Content>
      <Tabs.Content value="links">
        <h3>References</h3>
        <div class="im-links"><For each={Object.entries(o().refs??{})} fallback={<small>No outgoing links</small>}>
          {([name,id])=><ObjectLink id={id} label={name} select={props.onPick}/>}
        </For></div>
        <h3>Referenced by</h3>
        <div class="im-links"><For each={reverse()} fallback={<small>No incoming links</small>}>
          {({owner,name})=><ObjectLink id={owner.id} label={name} select={props.onPick}/>}
        </For></div>
      </Tabs.Content>
      <Tabs.Content value="bytes">
        <Show when={o().bytes?.length}>
          <ByteView item={o()} initial={Math.max(0,props.at)} highlight={props.changeByte}/>
          <button class="im-extra" onClick={()=>save(o().bytes!,o().kind.replace(/\W+/g,"-")+".bin")}>
            Download {o().bytes!.length.toLocaleString("en-US")} B
          </button>
        </Show>
      </Tabs.Content>
      <Tabs.Content value="source">
        <For each={anchors()}>{a=><section class="im-source">
          <a class="im-src" href={repoCode(a)} target="_blank" rel="noopener"><span>{a.language}</span>{a.name}</a>
          <p>{a.scope}</p><Show when={a.excerpt}><pre>{a.excerpt}</pre></Show>
          <a href={repoCode(a)} target="_blank" rel="noopener">{a.path.split("/").at(-1)} · L{a.from}–{a.to} · {a.revision.slice(0,8)}</a>
        </section>}</For>
      </Tabs.Content>
    </Tabs>
  </div>;
}
