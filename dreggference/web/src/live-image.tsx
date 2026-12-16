import { render } from "solid-js/web";
import { For, Show, batch, createMemo, createSignal, lazy, onCleanup, onMount } from "solid-js";
import { objects, imageEvents, encodeObjects, offerObject, reachable, readObjects, type Message } from "./image";
import { decodeEvidence, encodeEvidence, loadEvidence, prepareVerifier, type EvidenceBundle, type ProofEvidence } from "./evidence";
import { bundleFor, reflectEvidence } from "./image-evidence";
import { Inspector, linkTo, save, display } from "./image-inspector";
import { readPool } from "./image-network";
import { Connections } from "./image-links";
import { PAYWORD } from "./payword-statement";
import { BROWSER_PAYWORD } from "./payword-statement";
import { FUNDED_SWAP } from "./proof-history";
import { TRANSFER } from "./coreceipt";
import { Operation } from "./plates/operation";
import { Compute } from "./plates/compute";
import { Argument } from "./plates/argument";
import { Settlement } from "./plates/settlement";
import { Recursion, counter } from "./plates/recursion";
import { ids, type PlateProps } from "./plates/types";
const Sepolia=lazy(()=>import("./plates/sepolia"));

// Only public objects inhabit this space. Drafts and local application
// credentials remain with their owners. Nothing here can submit a payment.
const entries = [
  ["tx/"+PAYWORD, "Encrypted inference"],
  ["tx/"+BROWSER_PAYWORD, "Browser settlement"],
  ["tx/"+TRANSFER, "Private payment"],
  ["sepolia", "Ethereum Sepolia"],
  ["tx/"+FUNDED_SWAP,"Funded swap"],
  ["history/32","Recursive history"],
  ["pool","Live pool"],
] as const;
const marks=new Set<string>();
const calls:Array<{when:string;name:string;receiver:string;result:string}>=[];
const viewId=(v:string)=>v.startsWith("tx/")?v.split("/").slice(0,2).join("/"):
  v.startsWith("history/32")?"history/32":v.startsWith("sepolia/")?"sepolia":v;
const sepoliaTime=(id:string)=>Number(/^sepolia\/([0-4])(?:\/|$)/.exec(id)?.[1]??0)*5;
const labelFor=(v:string)=>entries.find(([id])=>id===v)?.[1]??objects.get(v)?.title??"Object";
function safeId(value?:string){
  const routes: Record<string,string>={
    history:"history/32", transfer:"tx/"+TRANSFER, swap:"tx/"+FUNDED_SWAP,
    inference:"tx/"+PAYWORD, browser:"tx/"+BROWSER_PAYWORD,
  };
  if(value&&Object.hasOwn(routes,value)) return routes[value]!;
  try {return value&&value.length<2200?decodeURIComponent(value):entries[0][0];}
  catch {return "";}
}
async function restore(id:string) {
  if(objects.has(id))return objects.get(id);
  if(id==="pool" || id.startsWith("live/")){
    offerObject(await readPool());
  }else if(id.startsWith("tx/")){
    const signature=id.split("/")[1]!;
    reflectEvidence(await loadEvidence(signature));
  }else if(viewId(id)==="sepolia")await (await import("./image-sepolia")).restoreSepolia();
  else if(id.startsWith("history/32"))await counter();
  else if(id.startsWith("research/"))await (await import("./research-evidence")).restoreResearchObject(id);
  return objects.get(id);
}
const shorten=(v:string)=>v.length<=35?v:v.slice(0,14)+"…"+v.slice(-12);
const wallTime=()=>new Date().toISOString().slice(11,19);
function ImageDesk(props:{initial:string;position:number}){
  const [version,bump]=createSignal(0);
  const [focus,setFocus]=createSignal(props.initial);
  const [origin,setOrigin]=createSignal(viewId(props.initial));
  const [at,setAt]=createSignal(props.position);
  const [stage,setStage]=createSignal("");
  const [busy,setBusy]=createSignal(false);
  const [failure,setFailure]=createSignal("");
  const [notice,setNotice]=createSignal("");
  const [search,setSearch]=createSignal("");
  const [open,setOpen]=createSignal(false);
  const [clock,setClock]=createSignal(0);
  const [playing,setPlaying]=createSignal(false);
  const [related,setRelated]=createSignal(false);
  const [refresh,setRefresh]=createSignal(false);
  const [generation,remount]=createSignal(0);
  let file!:HTMLInputElement, side!:HTMLDivElement;
  let epoch=0, frame=0, last=0;
  const put=(id:string,pos?:number,replace=false)=>{
    const hash=linkTo(id,pos);
    if(location.hash!==hash)history[replace?"replaceState":"pushState"](null,"",hash);
  };
  const update=()=>bump(n=>n+1);
  const objectCount=createMemo(()=>{version();return objects.size;});
  const pinned=createMemo(()=>{version();return Array.from(marks);});
  const evaluations=createMemo(()=>{version();return calls.slice(0,12);});
  const [fit,setFit]=createSignal(false);
  const item=createMemo(()=>{version();return objects.get(focus());});
  const bundle=createMemo(()=>{version();return bundleFor(origin());});
  const primary=()=>bundle()?.proofs.at(-1);
  const proof=createMemo(()=>bundle()?.proofs.find(p=>p.kind===stage())??primary());
  const isHistory=()=>origin()==="history/32";
  const isSepolia=()=>origin()==="sepolia";
  const isPool=()=>origin()==="pool";
  const compute=()=>bundle()?.signature===PAYWORD;
  const stages=()=>isHistory()?["Payment history"]:isSepolia()?["Wallet run"]:bundle()?[compute()?"Inference":"Operation","Proof","Settlement"]:["Object"];
  const duration=()=>isHistory()?24:compute()?31:25;
  const startAt=(index:number)=>index===0?0:index===1?(compute()?12:6):23-(compute()?0:6);
  const length=(index:number)=>isHistory()||isSepolia()?duration():index===0?(compute()?12:6):index===1?11:8;
  const phase=(n:number)=>Math.max(0,Math.min(1,(clock()-startAt(n))/length(n)));
  const page=()=>Math.max(0,stages().filter((_,i)=>clock()>=startAt(i)).length-1);
  function stop(){setPlaying(false);cancelAnimationFrame(frame);}
  function play(){
    if(playing()){stop();return;}
    if(clock()>=duration())setClock(0);
    setPlaying(true); last=performance.now();
    const advance=(t:number)=>{
      if(!playing())return;
      const dt=t-last;
      if(dt>=32){
        last=t;
        const before=page();
        if(!document.hidden)setClock(x=>Math.min(duration(),x+Math.min(dt,100)/1000));
        if(before!==page()&&!related())scrollScene(page());
      }
      if(clock()<duration())frame=requestAnimationFrame(advance);
      else stop();
    };
    frame=requestAnimationFrame(advance);
  }
  function seek(n:number,t:number){
    stop();
    setClock(startAt(n)+length(n)*Math.max(0,Math.min(1,t)));
  }
  // Selection is a link, including the selected wire offset. Refocusing
  // does not reconstruct a proof or discard the current playback scene.
  const select=(id:string,pos?:number,replace=false)=>{
    const next=objects.get(id);
    if(!next){void load(id,pos);return;}
    stop();
    const fromSearch=open();
    setOpen(false);setFailure("");
    const owner=bundleFor(id);
    const nextStage=owner?.proofs.find(p=>id.startsWith("tx/"+owner.signature+"/"+p.kind+"/"));
    batch(()=>{
      if(owner&&owner!==bundle()){setOrigin("tx/"+owner.signature);setStage("");setClock(0);setRelated(false);}
      if(!owner&&id.startsWith("history/32")&&!isHistory()){
        setOrigin("history/32");setClock(0);setRelated(false);
      }
      if(!owner&&(id==="pool"||id.startsWith("live/"))&&!isPool()){
        setOrigin("pool");setRefresh(true);setRelated(false);
      }
      if(viewId(id)==="sepolia"){
        if(!isSepolia()||fromSearch){setOrigin("sepolia");setRelated(false);}
        setClock(sepoliaTime(id));
      }else if(!owner&&!id.startsWith("history/")&&next.kind!=="Decision"&&!id.startsWith("live/")&&id!=="pool"&&
        (fromSearch||id.startsWith("research/")||id.startsWith("file/")))setOrigin(id);
      if(nextStage)setStage(nextStage.kind);
      setFocus(id);setAt(pos??-1);remount(n=>n+1);
    });
    put(id,pos,replace);
    queueMicrotask(()=>{
      side?.scrollTo(0,0);
      if((pos!==undefined||isSepolia())&&matchMedia("(max-width:950px)").matches)side?.scrollIntoView({block:"start"});
    });
  };
  async function load(id:string,pos?:number,push=true){
    const current=++epoch;
    stop();setBusy(true);setFailure("");setNotice("");setOpen(false);
    try{
      const x=await restore(id);
      if(current!==epoch)return;
      if(!x)throw Error("This object belongs to another session. Import its JSON or open it at the source.");
      batch(()=>{
        setFocus(x.id);setOrigin(viewId(x.id));setAt(pos??-1);setRelated(false);
        setStage(bundleFor(x.id)?.proofs.find(p=>x.id.includes("/"+p.kind+"/"))?.kind??"");
        remount(n=>n+1);setClock(sepoliaTime(id));setRefresh(id==="pool");update();
      });
      const lane = id.endsWith("/stage") || id.includes("/output/") ? 2 :
        id.endsWith("/proof") || id.endsWith("/key") ? 1 : 0;
      if(bundle()&&lane)queueMicrotask(()=>go(lane));
      if(push)put(id,pos);
    }catch(e){if(current===epoch)setFailure(e instanceof Error?e.message:"Could not load this object.");}
    finally{if(current===epoch)setBusy(false);}
  }
  function run(m:Message){
    const receiver=item();
    if(!receiver||m.disabled||busy())return;
    const current=++epoch;
    stop();setBusy(true);setFailure("");setNotice(m.name+"…");
    void Promise.resolve().then(()=>m.run()).then(answer=>{
      offerObject(answer);
      calls.unshift({when:wallTime(),name:m.name,receiver:receiver.id,result:answer.id});
      calls.length=Math.min(80,calls.length);update();
      if(current!==epoch)return;
      setNotice(m.name+" · "+answer.title);
      select(answer.id);
    }).catch(e=>{
      if(current!==epoch)return;
      setNotice("");setFailure(e instanceof Error?e.message:"Could not execute this operation.");
    }).finally(()=>{if(current===epoch)setBusy(false);});
  }
  const importFile=async()=>{
    const f=file.files?.[0]; file.value="";
    if(!f||busy())return;
    stop();setBusy(true);setFailure("");setNotice("Reading file…");
    try{
      if(f.size>64*1024*1024)throw Error("File too large for this browser view.");
      const raw=await f.text();
      const data=JSON.parse(raw);
      if(data?.format==="dregg.image/1"){
        const group=readObjects(raw);
        group.forEach(offerObject);
        await load(group[0]!.id);
        setNotice("Imported "+group.length+" unverified objects. No actions restored.");
      }else{
        const b=await decodeEvidence(raw);
        const x=reflectEvidence(b);await load(x.id);
        setNotice("Replayed signed evidence · "+b.proofs.length+" proof stages");
      }
    }catch(e){setFailure(e instanceof Error?e.message:"Unrecognized file.");setNotice("");}
    finally{setBusy(false);}
  };
  const matching=createMemo(()=>{
    version();
    const term=search().trim().toLowerCase();
    const available=[...objects.values()];
    return available.filter(o=>!term||[o.kind,o.title,o.id,...Object.values(o.fields).map(String)]
      .some(s=>s.toLowerCase().includes(term))).slice(0,80);
  });
  onMount(()=>{
    if(!isSepolia())void prepareVerifier().catch(()=>{ /* show any failure on the actual operation */ });
    imageEvents.addEventListener("update",update);
    const follow=(e:Event)=>void load((e as CustomEvent<string>).detail);
    imageEvents.addEventListener("focus",follow);
    const interval=setInterval(async()=>{
      if(!isPool()||!refresh()||busy()||document.hidden)return;
      try{const current=await readPool();if(isPool()&&refresh())offerObject(current);}
      catch{if(isPool())setFailure("Pool refresh failed. Displaying the last observed state.");}
    },15000);
    onCleanup(()=>{stop();epoch++;clearInterval(interval);
      imageEvents.removeEventListener("update",update);imageEvents.removeEventListener("focus",follow);});
    void load(props.initial,props.position>=0?props.position:undefined,false);
  });
  const plate=(b:EvidenceBundle,p:ProofEvidence,n:number):PlateProps=>({
    bundle:b, proof:p, get selected(){return focus();},get offset(){return at();},
    get progress(){return phase(n);}, get playing(){return playing()&&page()===n;},
    seek:t=>seek(n,t),select,stage:kind=>{setStage(kind);select("tx/"+b.signature+"/"+kind+"/receipt");},
  });
  function scrollScene(n:number){
    document.getElementById("im-scene-"+n)?.scrollIntoView({block:"start",
      behavior:matchMedia("(prefers-reduced-motion: reduce)").matches?"instant":"smooth"});
  }
  function go(n:number){
    seek(n,0);
    scrollScene(n);
  }
  const downloadable=()=>{const b=bundle();return b?.proofs.every(p=>p.proof&&p.vk)?b:undefined;};
  const download=()=>{
    try{
      const b=downloadable();
      if(b)save(encodeEvidence(b),"dregg-"+b.signature.slice(0,10)+".json");
      else save(encodeObjects(reachable(origin())),"dregg-image.json");
    }catch(e){setFailure(e instanceof Error?e.message:"No export for this selection.");}
  };
  const current=()=>{version();return labelFor(origin());};
  return <section class="im-view" aria-label="Computation image" classList={{"is-fit":fit()}}>
    <div class="im-bar">
      <h1>Image</h1>
      <div class="im-selection">
        <select aria-label="Computation" value={origin()} onChange={e=>void load(e.currentTarget.value)}>
          <For each={entries}>{entry=><option value={entry[0]} selected={entry[0]===origin()}>{entry[1]}</option>}</For>
          <Show when={!entries.some(x=>x[0]===origin())}><option selected value={origin()}>{current()}</option></Show>
        </select>
      </div>
      <div class="im-finder">
        <input type="search" aria-label="Find object" placeholder="Find object, ID or value" value={search()}
          onFocus={()=>setOpen(true)} onInput={e=>{setOpen(true);setSearch(e.currentTarget.value)}}
          onKeyDown={e=>{if(e.key==="Escape")setOpen(false);if(e.key==="Enter"&&matching().length)select(matching()[0]!.id)}}/>
        <Show when={open()}>
          <div class="im-shade" onClick={()=>setOpen(false)}/>
          <div class="im-menu">
            <For each={matching()} fallback={<small>No matching objects</small>}>{v=>
              <button onClick={()=>{setSearch("");select(v.id)}}><span>{v.kind}</span>{v.title}</button>}
            </For>
          </div>
        </Show>
      </div>
      <input type="file" ref={file} accept=".json,application/json" hidden onChange={()=>void importFile()}/>
      <button onClick={()=>file.click()} disabled={busy()}>Open JSON</button>
      <button class="im-main" disabled={!item()||busy()} onClick={download}>{downloadable()?"Export evidence":"Export objects"}</button>
    </div>
    <Show when={failure()||notice()||busy()}>
      <div class="im-notice" role="status" classList={{"im-error":!!failure()}}>{failure()||notice()||"Reading public objects…"}</div>
    </Show>
    <Show when={item()}>{_item=><>
      <div class="im-play">
        <Show when={bundle()||isHistory()||isSepolia()}>
          <button aria-label={playing()?"Pause playback":"Play computation"} class="im-transport" onClick={play}>
            <svg viewBox="0 0 18 18" width="16" height="16" fill="currentColor"><path d={playing()?"M3 2h4v14H3zM11 2h4v14h-4z":"M4 2l12 7-12 7Z"}/></svg>
            {playing()?"Pause":"Play"}
          </button>
          <input type="range" aria-label="Computation time" min={0} max={duration()} step="0.02" value={clock()} onInput={e=>{stop();setClock(+e.currentTarget.value)}}/>
          <div class="im-steps"><For each={stages()}>{(name,i)=>
            <button aria-pressed={!related()&&i()===page()} onClick={()=>{setRelated(false);go(i())}}>{name}</button>
          }</For></div>
          <button aria-pressed={related()} onClick={()=>{stop();setRelated(!related());}}>Relations</button>
          <Show when={!isSepolia()}><button class="im-fit" aria-pressed={fit()} onClick={()=>setFit(v=>!v)}>{fit()?"Detail":"Fit"}</button></Show>
        </Show>
        <Show when={isPool()}>
          <button aria-pressed={refresh()} onClick={()=>setRefresh(!refresh())}>{refresh()?"Live · 15 s":"Paused"}</button>
          <a href="#activity">Pool activity</a>
        </Show>
        <span class="im-count">{objectCount()} objects</span>
      </div>
      <div class="im-surface">
        <div class="im-work">
          <Show when={related()||(!bundle()&&!isHistory()&&!isSepolia())}>
            <div class="im-heading"><span>References</span><strong>{item()!.title}</strong></div>
            <Connections item={item()!} select={select} revision={version()}/>
          </Show>
          <Show when={!related()&&isSepolia()}>
            <Sepolia progress={phase(0)} selected={focus()} offset={at()} select={select}/>
          </Show>
          <Show when={!related()&&isHistory()}>
            <div class="im-heading"><span>Sheetpan / endpoint</span><strong>32 calls · 43 transfers</strong></div>
            <div id="im-scene-0" class="im-scene">
              <Recursion progress={phase(0)} playing={playing()} selected={focus()} offset={at()} select={select} seek={t=>seek(0,t)}/>
            </div>
          </Show>
          <Show when={!related()&&proof()} keyed>{p=>{
            const b=bundle()!;
            const ref=ids(b,p);
            return <>
              <div class="im-heading">
                <span>{compute()?"Bonsai 2B  /  Paid execution":labelFor(ref.tx)+"  /  Solana Devnet"}</span>
                <a href={"#explorer/"+b.signature}>Slot {display(b.data.transaction.slot)}</a>
              </div>
              <Show when={b.proofs.length>1}>
                <div class="im-switch"><span>Proof stage</span><For each={b.proofs}>{part=>
                  <button aria-pressed={p===part} onClick={()=>select(ids(b,part).receipt)}>{part.kind==="funding"?"Order funding":"Swap fill"}</button>}
                </For></div>
              </Show>
              <div id="im-scene-0" class="im-scene">
                <Show when={compute()} fallback={<Operation {...plate(b,p,0)}/>}>
                  <Compute {...plate(b,p,0)}/>
                </Show>
              </div>
              <div id="im-scene-1" class="im-scene">
                <Show when={p.proof&&p.vk} fallback={<div class="im-heading">Stage payload unavailable · <a href={"#explorer/"+b.signature}>Recover upload history</a></div>}>
                  <Argument {...plate(b,p,1)}/>
                </Show>
              </div>
              <div id="im-scene-2" class="im-scene"><Settlement {...plate(b,p,2)}/></div>
              <div class="im-heading"><a href={"#activity/"+b.signature}>Transaction detail</a><a href={"#explorer/"+b.signature}>Open inspector</a></div>
            </>;
          }}</Show>
        </div>
        <div ref={side} class="im-side" tabindex="-1" aria-label="Selected object">
          <Show when={String(generation())+focus()} keyed>{_id=> <Inspector item={item()!} onPick={select} at={at()}
            changeByte={n=>{setAt(n);put(focus(),n,true);}} busy={busy()} run={run} revision={version()}
            pinned={pinned().includes(focus())} pin={()=>{if(!marks.delete(focus()))marks.add(focus());update();}}/>
          }</Show>
        </div>
      </div>
      <Show when={pinned().length>0}>
        <div class="im-pins"><h2>Pinned objects</h2>
          <For each={pinned()}>{id=>{
            const obj=()=>{version();return objects.get(id)!};
            return <button onClick={()=>select(id)}><small>{obj().kind}</small><strong>{obj().title}</strong>
              <For each={Object.entries(obj().fields).slice(0,2)}>{([label,value])=>
                <span>{label} · {shorten(display(value))}</span>}</For>
              </button>;
          }}</For>
        </div>
      </Show>
      <Show when={evaluations().length>0}><div class="im-journal">
        <h2>Evaluations</h2>
        <For each={evaluations()}>{rec=><div>
          <time>{rec.when}</time><ObjectButton id={rec.receiver} select={select}/>
          <span>{rec.name}</span><ObjectButton id={rec.result} select={select}/>
        </div>}</For>
      </div></Show>
    </>}</Show>
  </section>;
}
function ObjectButton(props:{id:string;select:(id:string)=>void}){
  return <button onClick={()=>props.select(props.id)}>{objects.get(props.id)?.title??shorten(props.id)}</button>;
}
export function mountImage(root:HTMLElement,route?:string){
  const pos=location.hash.split("/")[2];
  const offset=pos&&/^\d{1,9}$/.test(pos)?Number(pos):-1;
  return render(()=><ImageDesk initial={safeId(route)} position={offset}/>,root);
}
