import {For, createMemo, createSignal, createUniqueId, onCleanup, onMount, type JSX} from "solid-js";
import {readStatement} from "../evidence";
import {bytesToHex} from "../encoding";
import {indexedStatement, statement} from "../coreceipt";
import {statementLayout} from "../proof-layout";
import {ids, type PlateProps} from "./types";
import {CodeRef} from "./code-ref";
import css from "./operation.css?url";

const short=(s:string)=>s.slice(0,7)+"…"+s.slice(-5);
const two=(n:number)=>String(n).padStart(2,"0");
const range=(n:number)=>Array.from({length:n},(_,i)=>i);
const polar=(deg:number,r:number)=>[Math.cos(deg*Math.PI/180)*r,Math.sin(deg*Math.PI/180)*r] as const;
const titles={transfer:"JoinSplit",fill:"CoReceipt",funding:"Order funding",payword:"PayWord"};
const amount=(raw:bigint,d:number)=>{
  const s=raw.toString().padStart(d+1,"0");
  return d?(s.slice(0,-d)+"."+s.slice(-d)).replace(/\.?0+$/,""):s;
};
function button(label:string,run:()=>void): JSX.GSVGAttributes<SVGGElement> {
  return {role:"button",tabindex:0,"aria-label":label,onClick:run,
    onKeyDown:e=>{if(e.key==="Enter"||e.key===" "){e.preventDefault();run();}}};
}

// The graph has one object for the active PayWord output. Both commitment
// slots exist on the wire, so the other jack opens the statement itself.
export function Operation(props:PlateProps){
  // live-image keys this component by proof stage.
  const {bundle,proof}=props, scope=ids(bundle,proof), f=readStatement(bundle.data,bundle.signature);
  const kind=proof.kind, words=proof.words, count=words.length/8;
  const fields=statementLayout(words);
  const view=new DataView(words.buffer,words.byteOffset,words.length);
  const value=(i:number)=>view.getBigUint64(8*i,true);
  const root=statement(words), expected=proof.receipt.slice(80,144);
  const facts=kind==="funding"?["Public output "+value(32),"3 commitment slots"]:
    "buy" in f?["Sold "+amount(f.sold,f.sellDecimals),"Received "+amount(f.buy,f.buyDecimals)]:
    "mode" in f?[f.mode==="ticks"?"Collect earnings":"Refund","Expiry "+f.expiry.toLocaleString("en-US")]:
    ["Withdrawal "+f.withdrawal,"Relay fee "+f.relayerFee];
  const note=kind==="funding"?"Funding and fill have separate statement roots.":
    "buy" in f?"Minimum delivery "+amount(f.minimum,f.buyDecimals)+" · rounded up in base units.":
    "mode" in f?"Tick count and payment amount stay private.":"The payment amount and note openings stay private.";
  const inlets=fields.filter(p=>/nullifier/i.test(p.label));
  const outlets=fields.filter(p=>/^(Output commitment|Proceeds commitment|Payee proceeds|Payer refund)/.test(p.label));
  const lamps=range(count).map(i=>({i,field:fields.find(p=>p.start<=i*8&&p.end>i*8)!,deg:0,wire:""}));
  // Arrange each four-word digest as a bank opposite its socket. Other
  // fields occupy the two free arcs, keeping the original word indices.
  const ports=[inlets,outlets].flatMap((bank,side)=>bank.map((field,k)=>{
    const dir=side?1:-1, i=field.start/8, digest=bytesToHex(words.subarray(field.start,field.end));
    const empty=/^0+$/.test(digest);
    const base=(k-(bank.length-1)/2)*(bank.length===3?37:46);
    const y=(k-(bank.length-1)/2)*(bank.length===3?104:154);
    const wire=empty?"empty":side?"green":"orange";
    const contacts=lamps.slice(i,i+4);
    contacts.forEach((lamp,j)=>{
      lamp.deg=side?base+(j-1.5)*7:180-base-(j-1.5)*7;
      lamp.wire=wire;
    });
    const target=!side?scope.marker(k+(kind==="funding"?2:1)):
      kind==="funding"?scope.tx+"/funding/output/"+k:
      "mode" in f?(k===(f.mode==="ticks"?0:1)?scope.output(0):scope.statement):scope.output(k);
    const leaf="outputs" in f?f.first+k:bundle.data.leaf;
    const name=field.label.replace("Output commitment","Commitment").replace("Proceeds commitment","Proceeds");
    return {name,dir,y,i,target,wire,digest,contacts,
      hint:empty?"Empty slot":short(digest),
      leaf:side&&target.startsWith(scope.tx+"/output/")?leaf:undefined,
      label:"Inspect "+(side?"output ":"nullifier ")+(k+1)};
  }));
  const rest=lamps.filter(l=>!l.wire);
  const bounds=(n:number)=>n===3?55:n===2?41:18;
  const left=bounds(inlets.length),right=bounds(outlets.length);
  rest.forEach((lamp,i)=>{
    const half=Math.ceil(rest.length/2), upper=i<half;
    const sweep=180-left-right;
    lamp.deg=upper?180+left+sweep*(i+.5)/half:180-left-sweep*(i-half+.5)/(rest.length-half);
  });
  // Keep adjacent scalar tick marks, but print just the first index
  // when the two labels would collide on a densely populated arc.
  const printed:number[]=[];
  for(const l of lamps){
    if(l.field.start===l.i*8&&printed.every(i=>Math.cos((lamps[i]!.deg-l.deg)*Math.PI/180)<Math.cos(12*Math.PI/180)))printed.push(l.i);
  }
  // Fan out the first and last banks to test points on the wider panel.
  const taps=[rest.slice(0,4),rest.slice(-4).reverse()];
  const id=createUniqueId(), paint=(s:string)=>"url(#"+id+s+")";
  let board!:HTMLDivElement;
  const [narrow,setNarrow]=createSignal(false);
  onMount(()=>{
    const observer=new ResizeObserver(([box])=>setNarrow(box!.contentRect.width<684));
    observer.observe(board);
    onCleanup(()=>observer.disconnect());
  });
  const turn=()=>narrow()?90:0;
  const [preview,setPreview]=createSignal<number>();
  const current=createMemo(()=>{
    const port=ports.find(p=>p.target===props.selected&&p.target!==scope.statement);
    const at=props.selected===scope.statement?Math.floor(Math.max(0,props.offset)/8):port?.i;
    return preview()??(!props.playing&&at!==undefined&&at<count?at:Math.min(count-1,Math.floor(props.progress*count)));
  });
  const inspect=(i:number)=>{setPreview();props.select(scope.statement,8*i);};
  const active=()=>lamps[current()]!;
  function pointer(e:PointerEvent & {currentTarget:SVGGElement}){
    const matrix=e.currentTarget.getScreenCTM();
    if(!matrix)return;
    const {x,y}=new DOMPoint(e.clientX,e.clientY).matrixTransform(matrix.inverse());
    if(Math.hypot(x,y)<12)return;
    const angle=Math.atan2(y,x);
    const score=(i:number)=>Math.cos(angle-lamps[i]!.deg*Math.PI/180);
    setPreview(lamps.reduce((best,l)=>score(l.i)>score(best)?l.i:best,0));
  }
  function step(e:KeyboardEvent){
    const n=current(),target=({Home:0,End:count-1,ArrowLeft:n-1,ArrowDown:n-1,ArrowRight:n+1,ArrowUp:n+1} as Record<string,number>)[e.key];
    if(typeof target==="number"){e.preventDefault();inspect(Math.max(0,Math.min(count-1,target)));}
  }
  return <section class="im-operation" aria-label="State transition and public inputs">
    <link rel="stylesheet" href={css}/>
    <div class="op-head">
      <button onClick={()=>props.select(scope.tx)}>{titles[kind]} ↗</button>
      <For each={facts}>{fact=><span>{fact}</span>}</For>
      <span class="op-tip">Turn the dial or select a lamp</span>
      <svg class="im-art" width="96" height="24" aria-label="Operation source"><CodeRef x={48} y={12} topic={kind}/></svg>
    </div>
    <div class="op-board" ref={board}>
      <svg class="op-rack" viewBox={narrow()?"-172 -340 344 680":"-480 -172 960 344"} role="group" aria-label={count+" indexed public words"}>
        <defs>
          <linearGradient id={id+"metal"} x2=".3" y2="1">
            <stop stop-color="#fff3c4"/><stop offset=".36" stop-color="#bd7b40"/><stop offset=".55" stop-color="#ffdea2"/><stop offset="1" stop-color="#886039"/>
          </linearGradient>
          <radialGradient id={id+"cap"} cx=".4" cy=".22" r=".8">
            <stop stop-color="#57b8eb"/><stop offset=".42" stop-color="#197dc4"/><stop offset=".8" stop-color="#0e509b"/><stop offset="1" stop-color="#05396a"/>
          </radialGradient>
          <radialGradient id={id+"bulb"} cx=".37" cy=".26" r=".8">
            <stop stop-color="#fffef1"/><stop offset=".35" stop-color="#fffefa" stop-opacity=".16"/><stop offset=".6" stop-color="#ffffff" stop-opacity="0"/><stop offset="1" stop-color="#03142a" stop-opacity=".65"/>
          </radialGradient>
          <g id={id+"jack"}>
            <path d="M-21 0 -11 -18H11L21 0 11 18H-11Z" fill={paint("metal")} stroke="#161e26" stroke-width="2"/>
            <circle r="15" fill="#091426" stroke="#f0c288" stroke-width="2"/>
            <circle r="11" fill="currentColor" stroke="#020911" stroke-width="2"/>
            <circle r="10" fill={paint("bulb")}/>
          </g>
          <g id={id+"via"}><circle r="4.6" fill={paint("metal")}/><circle r="2.3" fill="#030f22"/></g>
        </defs>
        <g transform={"rotate("+turn()+")"}>
          <For each={rest}>{l=><g transform={`rotate(${l.deg})`}>
            <path d="M114 0C132 0 132 7 151 7" fill="none" stroke="#e6b578" stroke-width="2.7"/>
            <use href={"#"+id+"via"} x="151" y="7"/>
          </g>}</For>
          {!narrow()&&<For each={taps}>{(bank,k)=>{
            const sign=k()?1:-1, field=bank[0]!.field;
            const label=field.label;
            return <g class="op-tap" transform={`scale(${sign} ${sign})`}
              {...button("Inspect "+field.label,()=>inspect(field.start/8))}>
              <title>{field.label+" · "+field.detail}</title>
              <For each={bank}>{(lamp,j)=>{
                const a=lamp.deg*Math.PI/180;
                const x=sign*(151*Math.cos(a)-7*Math.sin(a)), y=sign*(151*Math.sin(a)+7*Math.cos(a));
                const tx=321-j()*17,ty=126+j()*11;
                return <g>
                  <path fill="none" stroke={active().field===field?"#ffcb77":"#c4965f"} stroke-width="3"
                    d={`M${x} ${y} C${x+14} ${y} ${x+26} ${ty} ${x+54} ${ty} S${tx-18} ${ty} ${tx} ${ty}`}/>
                  <use href={"#"+id+"via"} x={tx} y={ty}/>
                </g>;
              }}</For>
              <text transform={`scale(${sign} ${sign})`} x={sign*390} y={sign*145+5} text-anchor="middle">{label}</text>
            </g>;
          }}</For>}
          <For each={ports}>{p=>{
            const {dir,y,i,target,digest}=p;
            const outer=()=>narrow()?234:295;
            const jack=Math.abs(y)>95?162:187;
            const bend=y>95?-1:1;
            const cord=()=>`M${dir*jack} ${y}C${dir*(jack+16)} ${y+46*bend} ${dir*outer()} ${y+36*bend} ${dir*outer()} ${y}`;
            return <g class={"op-port op-"+p.wire} classList={{"op-on":active().field.start===i*8}}
              {...button(p.label,()=>props.select(target,target===scope.statement?i*8:undefined))}>
              <title>{p.name+" · "+digest}</title>
              <For each={p.contacts}>{(lamp,j)=>{
                const [x1,y1]=polar(lamp.deg,116), [x2,y2]=polar(lamp.deg,159);
                const end=y+(j()-1.5)*7;
                const route=`M${x1} ${y1} C${x2} ${y2} ${dir*(jack-28)} ${end} ${dir*jack} ${end}`;
                return <g fill="none">
                  <path d={route} stroke="#051c35" stroke-width="6"/>
                  <path d={route} stroke="#efbe79" stroke-width="3.7"/>
                  <path d={route} stroke="#fff1c3" stroke-width="1" transform="translate(0 -1)"/>
                  <path d={route} stroke="currentColor" stroke-width="4" class="op-pulse" opacity={current()===lamp.i?1:0}/>
                </g>;
              }}</For>
              <use href={"#"+id+"jack"} x={dir*jack} y={y}/>
              <use href={"#"+id+"jack"} x={dir*outer()} y={y}/>
              <g fill="none" stroke-linecap="round" class="op-cord">
                <path d={cord()} stroke="#000914" stroke-opacity=".65" stroke-width="15" transform="translate(1 5)"/>
                <path d={cord()} stroke="#061120" stroke-width="13"/>
                <path d={cord()} stroke="currentColor" stroke-width="11"/>
                <path d={cord()} stroke="#fff" stroke-opacity=".44" stroke-width="2" transform="translate(0 -3)"/>
                <path d={cord()} stroke="#000513" stroke-opacity=".33" stroke-width="3" transform="translate(0 4)"/>
              </g>
              <g transform={`translate(${dir*(narrow()?(p.leaf!==undefined&&dir>0?288:300):390)} ${y}) rotate(${-turn()})`} text-anchor="middle">
                <rect x={narrow()?-51:-73} y="-38" width={narrow()?102:146} height="76" fill="transparent"/>
                <text y="-19" class="op-name">{narrow()?p.name.replace("Commitment","Output"):p.name}</text>
                <text y="3" class="op-tag">{p.hint}</text>
                <text y="24" fill="currentColor">W{two(i)}–{two(i+3)}</text>
                {p.leaf!==undefined&&<text y="43" fill="#c9deed">Leaf {p.leaf}</text>}
              </g>
            </g>;
          }}</For>
          <circle r="107" stroke={paint("metal")} stroke-width="2.5" fill="#092140"/>
          <circle r="82" stroke="#81a7be" stroke-width="1" fill="#132e4a"/>
          <For each={lamps}>{l=>{
            const n=l.i, first=l.field.start===n*8;
            return <g transform={`rotate(${l.deg})`} class={"op-lamp op-"+(l.wire||"gold")}
              classList={{"op-on":current()===n,"op-bank":active().field===l.field}}
              onClick={()=>inspect(n)} onPointerEnter={e=>{if(e.pointerType==="mouse")setPreview(n)}}
              onPointerLeave={()=>setPreview()}>
              <title>{l.field.label+" · Word "+n+" · "+value(n)}</title>
              <path d={first?"M74 0H84":"M78 0H82"} stroke={first?"#fff1cc":"#aab9bc"} stroke-width="2"/>
              {printed.includes(n)&&<g transform={`translate(94 0) rotate(${-l.deg-turn()})`}>
                <text text-anchor="middle" y="4.5" fill="currentColor">{two(n)}</text>
              </g>}
              <circle cx="117" r="6.6" fill="#020e1b" stroke="#d1a874" stroke-width="1.4"/>
              <circle cx="117" r="5.2" fill="currentColor" class="op-filament"/>
              <circle cx="117" r="5.2" fill={paint("bulb")}/>
              <path fill="transparent" d="M79 -5L132 -7V7L79 5Z"/>
            </g>;
          }}</For>
          <g class="op-dial" role="slider" tabindex="0" aria-label="Public word" aria-valuemin="0" aria-valuemax={count-1}
            aria-valuenow={current()} aria-valuetext={active().field.label+" · "+value(current())}
            onKeyDown={step} onPointerDown={e=>{e.currentTarget.setPointerCapture(e.pointerId);pointer(e)}}
            onPointerMove={e=>{if(e.currentTarget.hasPointerCapture(e.pointerId))pointer(e)}}
            onPointerUp={()=>inspect(current())} onPointerCancel={()=>setPreview()}>
            <circle r="70" fill="#010c19" stroke={paint("metal")} stroke-width="2"/>
            <circle r="61" fill="#263545" stroke="#4b6170" stroke-width="11" stroke-dasharray="4 5.58"/>
            <circle r="53" fill={paint("cap")} stroke="#051019" stroke-width="4"/>
            <circle r="50" fill="none" stroke="#88c0ec" opacity=".7"/>
            <path d="M44 0H69" stroke-width="6" stroke-linecap="round" stroke="#fff5d8" transform={`rotate(${active().deg})`}/>
            <g transform={`rotate(${-turn()})`} text-anchor="middle" fill="#fffbe3">
              <text y="-19" letter-spacing="1.5">WORD</text>
              <text y="15" font-size="36">{two(current())}</text>
              <text y="32">/ {count}</text>
            </g>
          </g>
        </g>
      </svg>
    </div>
    <div class="op-read">
      <button class="op-word" aria-label="Inspect public words" onClick={()=>inspect(current())}>
        <span>{active().field.label}</span>
        <code>W{two(current())} · {value(current()).toString()}</code>
      </button>
      <div class="op-hash" title="Keccak-256(01 00 ‖ Keccak-256(indexed words))">
        <span>{indexedStatement(words).length} indexed bytes</span>
        <b>Keccak-256 × 2</b>
      </div>
      <button aria-label="Inspect the statement root in this receipt" class="op-root" onClick={()=>props.select(scope.receipt,40)}>
        <span>{root===expected?"Root matches receipt":"Root mismatch"}</span>
        <code>{short(root)}</code>
      </button>
    </div>
    <div class="op-foot">
      <button aria-label="Inspect the pool snapshot" onClick={()=>props.select(scope.pool)}>Pool5 · {short(f.pool.address)}</button>
      <span>{note}</span>
    </div>
  </section>;
}
