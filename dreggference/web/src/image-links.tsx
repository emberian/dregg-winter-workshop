import {For,createMemo,createSignal,onCleanup} from "solid-js";
import {objects,type Inspectable} from "./image";
import {display,type PickObject} from "./image-inspector";

export function Connections(props:{item:Inspectable;select:PickObject;revision:number}) {
  const [width,setWidth]=createSignal(900);
  const refs=createMemo(()=>{
    void props.revision;
    return Object.entries(props.item.refs??{}).map(([label,id])=>({label,id,object:objects.get(id)}));
  });
  const incoming=createMemo(()=>{
    void props.revision;
    return [...objects.values()].flatMap(x=>Object.entries(x.refs??{})
      .filter(([,to])=>to===props.item.id).map(([label])=>({label,id:x.id,object:x})));
  });
  const join=createMemo(()=>[...refs(),...incoming()].filter((v,i,list)=>list.findIndex(w=>w.id===v.id)===i));
  const narrow=()=>width()<550;
  function observe(el:HTMLDivElement){
    const watcher=new ResizeObserver(()=>setWidth(el.clientWidth));
    watcher.observe(el);onCleanup(()=>watcher.disconnect());
  }
  return <div class="im-connected" ref={observe}>
    <svg class="im-art" viewBox={"0 0 900 "+(142+Math.ceil(Math.min(12,join().length)/3)*108)} aria-label="Related objects" role="group">
      <g transform="translate(450 66)">
        <rect x="-182" y="-39" width="364" height="78" rx="5" fill="var(--im-pane)" stroke="var(--im-cyan)" />
        <text y="-10" text-anchor="middle" fill="var(--im-cyan)" class="im-label">{props.item.kind.toUpperCase().slice(0,38)}</text>
        <text y="17" text-anchor="middle" class="im-title">{props.item.title.slice(0,38)}</text>
      </g>
      <For each={join().slice(0,12)}>{(edge,i)=>{
        const x=()=>150+300*(i()%3);
        const y=()=>174+108*Math.floor(i()/3);
        const back=()=>!refs().some(r=>r.id===edge.id);
        const summary=()=>edge.object&&Object.entries(edge.object.fields)[0];
        return <g class="im-hot" role="button" tabindex="0" onClick={()=>props.select(edge.id)} onKeyDown={e=>{if(e.key==="Enter")props.select(edge.id)}}>
          <path d={`M450 105 V119 H${x()-135} V${y()} h13`} fill="none" stroke="var(--im-rule)" stroke-dasharray={back()?"3 4":"none"}/>
          <g transform={`translate(${x()-121} ${y()-40})`}>
            <rect width="250" height="80" fill="var(--im-pane)" stroke="var(--im-rule)" rx="3"/>
            <text x="12" y="19" class="im-label" fill={back()?"var(--im-violet)":"var(--im-green)"}>{back()?"← ":"→ "}{edge.label.slice(0,28)}</text>
            <text x="12" y="43">{edge.object?.title.slice(0,29)??"Unavailable"}</text>
            <text x="12" y="64" class="im-label" fill="var(--im-muted)">{summary()?(summary()![0]+"  "+display(summary()![1])).slice(0,31):edge.object?.kind}</text>
          </g>
        </g>
      }}</For>
    </svg>
    <div class="im-all-refs">
      <For each={join().slice(narrow()?0:12)}>{r=><button onClick={()=>props.select(r.id)}>{r.label} · {r.object?.title}</button>}</For>
    </div>
  </div>;
}
