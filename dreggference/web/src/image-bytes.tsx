import {createMemo,createSignal,For,Show} from "solid-js";
import type {Inspectable} from "./image";
import type {ProofPart} from "./proof-layout";

type Props={item:Inspectable; initial:number; highlight:(offset:number)=>void};
const hex=(v:number)=>v.toString(16).padStart(2,"0");
const offset=(v:number)=>v.toLocaleString("en-US");

function ancestors(map:ProofPart[],at:number) {
  const path:ProofPart[]=[];
  for (;;) {
    const part=map.find(p=>p.start<=at&&p.end>at);
    if (!part)break;
    path.push(part);
    if(!part.children?.length)break;
    map=part.children;
  }
  return path;
}

export function ByteView(props:Props) {
  const bytes=()=>props.item.bytes!;
  const [at,setAt]=createSignal(Math.max(0,Math.min(props.initial,props.item.bytes!.length-1)));
  const layout=createMemo(()=>{
    try{return {parts:props.item.layout?.()??[],reason:""};}
    catch(e){return {parts:[],reason:e instanceof Error?e.message:"Unrecognized layout"};}
  });
  const path=createMemo(()=>ancestors(layout().parts,at()));
  const start=createMemo(()=>Math.floor(at()/96)*96);
  const rows=createMemo(()=>Array.from({length:Math.min(12,Math.ceil((bytes().length-start())/8))},(_,i)=>start()+8*i));
  const select=(pos:number)=>{
    setAt(Math.min(Math.max(Math.trunc(pos)||0,0),bytes().length-1));
    props.highlight(at());
  };
  const options=(parts:ProofPart[],current:ProofPart)=>(
    <select aria-label={"Section · "+current.label} value={current.start}
      onChange={e=>select(+e.currentTarget.value)}>
      <For each={parts}>{p=><option value={p.start} selected={current===p}>{p.label} · {offset(p.start)}–{offset(p.end-1)}</option>}</For>
    </select>
  );
  return <div class="im-bytes">
    <Show when={layout().reason}><div class="im-hint">{layout().reason}</div></Show>
    <For each={path()}>{(part,i)=>options(i()===0?layout().parts:path()[i()-1]!.children!,part)}</For>
    <Show when={path().at(-1)}>{part=><p class="im-meaning">{part().detail}</p>}</Show>
    <div class="im-line im-pages">
      <button disabled={start()===0} onClick={()=>select(start()-96)} aria-label="Previous 96 bytes">←</button>
      <label>Byte <input aria-label="Byte offset" type="number" min="0" max={bytes().length-1} value={at()} onChange={e=>select(Number(e.currentTarget.value))}/></label>
      <small>of {offset(bytes().length)}</small>
      <button disabled={start()+96>=bytes().length} onClick={()=>select(start()+96)} aria-label="Next 96 bytes">→</button>
    </div>
    <div class="im-dump" role="group" aria-label="Hexadecimal bytes">
      <For each={rows()}>{row=><div>
        <span>{row.toString(16).padStart(6,"0")}</span>
        <For each={Array.from({length:Math.min(8,bytes().length-row)},(_,j)=>row+j)}>
          {n=><button type="button" aria-pressed={n===at()} data-segment={
            path().some((p,i)=>i===path().length-1 && n>=p.start&&n<p.end)?"yes":undefined}
            onClick={()=>select(n)} title={"Byte "+n}>{hex(bytes()[n]!)}</button>}
        </For>
      </div>}</For>
    </div>
  </div>;
}
