import { Index, Show, createMemo, createSignal, createUniqueId, onCleanup } from "solid-js";
import { objects, type Inspectable } from "./image";
import { display, type PickObject } from "./image-inspector";
import sheet from "./patchbay.css?url";

const colors = ["#69eaff","#ffc460","#81efbf","#ff9174","#c1adff","#ffabbc"];
const pitch = 84;

// One jack per neighbor. Keep every label, even for reciprocal references
// and multiple named fields referring to the same object.
function neighbors(item:Inspectable) {
  const links = new Map<string,{id:string; object:Inspectable|undefined; out:string[]; back:string[]}>();
  function port(id:string) {
    if (!links.has(id)) links.set(id,{id, object:objects.get(id), out:[], back:[]});
    return links.get(id)!;
  }
  for (const [label,id] of Object.entries(item.refs??{})) port(id).out.push(label);
  for (const other of objects.values()) {
    if (other.id===item.id) continue;
    for (const [label,id] of Object.entries(other.refs??{})) {
      if (id===item.id) port(other.id).back.push(label);
    }
  }
  return [...links.values()];
}

function Contact(props:{id:string; x:number; y:number}) {
  return <g transform={`translate(${props.x} ${props.y})`}>
    <circle cy="2" r="17" fill="#051022" opacity=".85"/>
    <circle r="16.5" fill={`url(#${props.id}-metal)`}/>
    <circle r="13" fill="#0e1d30" stroke="#55483d"/>
    <circle r="10" fill="currentColor"/>
    <circle r="7.5" fill="#102035"/>
    <circle r="5.7" fill={`url(#${props.id}-solder)`}/>
  </g>;
}

// Pack the left bank closer than the labels, letting the cords fan out.
function route(w:number, i:number, n:number) {
  const wide=w>215;
  const x=wide ? 36+Math.round(10*Math.cos(i*1.9)) : 21;
  const y=(n*pitch)/2+(i-(n-1)/2)*50;
  const end=w-(wide?32:21), row=(i+.5)*pitch;
  const span=end-x;
  const slack=Math.min(n===1?40:51,span*.19)*(i%2 ? .75 : 1);
  const d=`M${x} ${y} C${x+span*.24} ${y+slack} ${end-span*.26} ${row+slack} ${end} ${row}`;
  return {x,y,end,row,d,span};
}

type Trace = ReturnType<typeof route>;

// Copper on the board sits beneath all the leads. Each pad branches out
// to its own solder points, keeping the selectable cord distinct.
function Etching(props:{trace:Trace;index:number;id:string}) {
  const trace=()=>props.trace;
  const left=()=>trace().span*(.29+.09*Math.sin(props.index*2.1));
  const right=()=>trace().span*(.35+.06*Math.cos(props.index*1.8));
  const pad=`url(#${props.id}-solder)`;
  return <g class="pb-etch" fill={pad}>
    <g transform={`translate(${trace().x} ${trace().y})`}>
      <path d={`M-55 0 H0 C31 0 24 -16 ${left()} -16 h9`}/>
      <circle cx={left()+9} cy="-16" r="4"/>
      <Show when={trace().span>145}>
        <path d={`M-55 -10 H-22 Q-13 -10 -9 -17 T15 -25 H${left()+13} q13 0 13 12 t14 13 h12`}/>
        <circle cx={left()+52} r="3"/>
        <circle cx={left()+13} cy="-25" r="2.5"/>
        <circle cx="21" cy="-16" r="2.5"/>
      </Show>
    </g>
    <g transform={`translate(${trace().end} ${trace().row})`}>
      <path d={`M40 0 H0 C-25 0 -22 -23 -${right()} -23 h-10`}/>
      <circle cx={-right()-10} cy="-23" r="4"/>
      <Show when={trace().span>145}>
        <path d={`M40 -15 H24 C-4 -15 8 -31 -${right()} -31 h-19 q-12 0 -12 12 t-13 12`}/>
        <path d="M6 -31 c-9 0 -17 -5 -17 -11 M-12 2 q-18 -11 -32 -11 h-10"/>
        <circle cx={-right()-44} cy="-7" r="3.5"/>
        <circle cx={-right()+8} cy="-31" r="2.5"/>
        <circle cx="-54" cy="-9" r="3"/>
        <circle cx="6" cy="-31" r="3"/>
      </Show>
    </g>
  </g>;
}

function Lead(props:{id:string; trace:Trace}) {
  const trace=()=>props.trace;
  return <svg class="pb-lead" aria-hidden="true">
    <g class="pb-cord">
      <path d={trace().d} stroke="#000" stroke-width="10" opacity=".32" transform="translate(0 5)"/>
      <path d={trace().d} stroke="#07121e" stroke-width="10"/>
      <path d={trace().d} stroke="currentColor" stroke-width="8"/>
      <path d={trace().d} stroke="#13111e" stroke-width="2.5" opacity=".35" transform="translate(0 2.5)"/>
      <path d={trace().d} stroke="#fff" stroke-width="1.4" opacity=".7" transform="translate(0 -2)"/>
    </g>
    <Contact id={props.id} x={trace().x} y={trace().y}/>
    <Contact id={props.id} x={trace().end} y={trace().row}/>
    <path d={trace().d} fill="none" stroke="transparent" stroke-width="26" pointer-events="stroke"/>
  </svg>;
}

// The back of the same patch bay. Each trace follows a real object link.
// Sampling the bends lets the copper widen at a solder pad without gradients
// or an extra layout pass when the columns resize.
function Copper(props:{trace:Trace; id:string; index:number}) {
  const contact = (x:number,y:number,r:number) => <g transform={`translate(${x} ${y})`}>
    <circle r={r} cy="2" fill="#080b1940"/>
    <circle r={r} fill="var(--copper)" stroke="var(--pad-edge)" stroke-width=".9"/>
    <circle r={r*.64} fill={`url(#${props.id}-solder)`}/>
    <circle r={r*.25} fill="#211f25"/>
  </g>;
  const trace=createMemo(()=>{
    const t=props.trace;
    const {x,y,end,row,span}=t;
    const line=(fraction:number,dy:number)=>[x+fraction*span,y+fraction*(row-y)+dy];
    const bend=Math.min(1,span/195)*((props.index%3)-1)*16;
    const stations=[line(0,0),line(.22,-bend),line(.43,10+bend),line(.66,-7+bend*.5),line(.87,-10-bend),line(1,0)];
    const widths=[6,2,2.5,4,1.5,6];
    const direction=(points:number[][],w:number[])=>points.slice(1).map(([x1,y1],j)=>{
      const [x0,y0]=points[j]!, dx=(x1!-x0!)*.51;
      return `C${x0!+dx} ${y0!+w[j]!} ${x1!-dx} ${y1!+w[j+1]!} ${x1} ${y1!+w[j+1]!}`;
    }).join('');
    const body=`M${x} ${y+6}`+direction(stations,widths)+`V${row-6}`+
      direction([...stations].reverse(),widths.map(v=>-v).reverse())+"Z";
    const mid=`M${x} ${y}`+direction(stations,widths.map(()=>0));
    return {body,mid,x,y,end,row,span,stations};
  });
  return <svg class="pb-lead pb-trace" aria-hidden="true">
    <path d={trace().body} transform="translate(0 2)" fill="#020e1544"/>
    <path class="pb-ribbon" d={trace().body} fill="var(--copper)"/>
    <path class="pb-pulse" d={trace().mid} fill="none" stroke="var(--wire)" stroke-width="3"/>
    <Show when={trace().span>118}>
      <Index each={trace().stations.slice(1,-1)}>{(point,j)=>
        <g transform={`translate(${point()[0]} ${point()[1]})`}>
          {contact(0,0,j===2?9:5)}
          <Show when={j===2}><circle r="2.5" fill="var(--wire)"/></Show>
        </g>}
      </Index>
    </Show>
    <g transform={`translate(${trace().x} ${trace().y})`}>{contact(0,0,12)}</g>
    <g transform={`translate(${trace().end} ${trace().row})`}>{contact(0,0,12)}</g>
    <path d={trace().mid} fill="none" stroke="transparent" stroke-width="28" pointer-events="stroke"/>
  </svg>;
}

export function Connections(props:{item:Inspectable;select:PickObject;revision:number;copper:boolean;flip:()=>void;onDetach:()=>void}) {
  const id=createUniqueId();
  const links=createMemo(()=>{void props.revision; return neighbors(props.item)});
  const [bank,setBank]=createSignal({id:props.item.id, start:0});
  const start=()=>bank().id===props.item.id && bank().start<links().length ? bank().start : 0;
  const shown=createMemo(()=>links().slice(start(),start()+colors.length));
  const [width,setWidth]=createSignal(0);
  const traces=createMemo(()=>shown().map((_,i)=>route(width(),i,shown().length)));
  function measure(el:HTMLDivElement){
    const watcher=new ResizeObserver(()=>setWidth(el.clientWidth));
    watcher.observe(el);
    onCleanup(()=>watcher.disconnect());
  }
  let heading!:HTMLHeadingElement;
  function follow(next:string){
    props.select(next);
    queueMicrotask(()=>heading.isConnected ? heading.focus() : props.onDetach());
  }
  return <div class="im-connected pb" classList={{"pb-copper":props.copper}} role="group" aria-label="Related objects">
    <link rel="stylesheet" href={sheet}/>
    <div class="pb-head">
      <div>
        <span>Patch bay · {props.item.kind}</span>
        <h2 ref={heading} tabindex="-1">{props.item.title}</h2>
      </div>
      <div class="pb-toggle" role="group" aria-label="Wiring view">
        <button aria-pressed={!props.copper} onClick={()=>{if(props.copper)props.flip()}}>Cables</button>
        <button aria-pressed={props.copper} onClick={()=>{if(!props.copper)props.flip()}}>Copper</button>
      </div>
      <Show when={links().length>colors.length}>
        <div class="pb-nav">
          <button type="button" aria-label="Previous connections" disabled={!start()}
            onClick={()=>setBank({id:props.item.id,start:start()-colors.length})}>‹</button>
          <span aria-live="polite">{start()+1}–{start()+shown().length} / {links().length}</span>
          <button type="button" aria-label="Next connections" disabled={start()+shown().length>=links().length}
            onClick={()=>setBank({id:props.item.id,start:start()+colors.length})}>›</button>
        </div>
      </Show>
    </div>
    <Show when={shown().length} fallback={<p>No references to or from this object.</p>}>
      <div class="pb-board" ref={el=>el.style.setProperty("--pitch",pitch+"px")}>
        <div class="pb-screen" ref={measure}>
          <svg width="100%" height="100%" aria-hidden="true">
            <defs>
              <linearGradient id={id+"-metal"} x2=".4" y2="1">
                <stop stop-color="#fffcee"/><stop offset=".28" stop-color="#dcb881"/>
                <stop offset=".6" stop-color="#8f6643"/><stop offset=".92" stop-color="#ffdfa3"/>
                <stop offset="1" stop-color="#b99567"/>
              </linearGradient>
              <radialGradient id={id+"-solder"} cx=".32" cy=".23" r=".83">
                <stop stop-color="white"/><stop offset=".25" stop-color="#fff8e4"/>
                <stop offset=".43" stop-color="#9a988d"/><stop offset=".75" stop-color="#3f3b3a"/>
                <stop offset="1" stop-color="#d0baa2"/>
              </radialGradient>
            </defs>
            <Index each={traces()}>{(trace,i)=><Etching trace={trace()} index={i} id={id}/>}</Index>
          </svg>
        </div>
        <Index each={shown()}>{(link,i)=>{
          const title=()=>link().object?.title??"Unavailable";
          const labels=()=>[...link().out.map(s=>"→ "+s),...link().back.map(s=>"← "+s)].join("  ");
          const summary=()=>{
            const field=Object.entries(link().object?.fields??{})[0];
            return field?field[0]+" · "+display(field[1]):link().object?.kind??link().id;
          };
          return <button type="button" class="pb-port" style={{"--wire":colors[i]}}
              title={[labels(),title(),link().id].join("\n")}
              aria-label={["Inspect "+title(),...link().out.map(s=>"Linked from "+props.item.title+" via "+s),
                ...link().back.map(s=>"Links to "+props.item.title+" via "+s)].join(". ")}
              onClick={()=>follow(link().id)}>
            <Show when={width()}>
              <Show when={props.copper} fallback={<Lead id={id} trace={traces()[i]!}/>}>
                <Copper id={id} index={i} trace={traces()[i]!}/>
              </Show>
            </Show>
            <span class="pb-key">
              <span class="pb-labels">{labels()}</span>
              <strong>{title()}</strong>
              <span class="pb-summary">{summary()}</span>
            </span>
          </button>
        }}</Index>
      </div>
      <div class="pb-caption"><span>→ References</span><span>← Referenced by</span></div>
    </Show>
  </div>;
}
