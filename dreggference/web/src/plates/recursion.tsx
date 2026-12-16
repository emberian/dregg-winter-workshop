import { createMemo, createSignal, For, mergeProps, Show, untrack } from "solid-js";
import { bytesToHex } from "../encoding";
import { frames } from "../flows/records";
import { CodeRef } from "./code-ref";
import { blockId, callId, columns, fieldAt, fieldBytes, firstField, frameId, groups, historyData,
  roots, rows, treeId, type History } from "./history-data";
import type { PlateProps } from "./types";

export { counter } from "./history-data";

type Props = Pick<PlateProps, "progress" | "playing" | "selected" | "offset" | "seek" | "select">;
type View = { p: Props; data: History };
const cyan = "var(--im-cyan)", violet = "var(--im-violet)", green = "var(--im-green)", orange = "var(--im-orange)";
const edge = "var(--im-rule)", fg = "var(--im-fg)", muted = "var(--im-muted)", pane = "var(--im-pane)";
const inks = [cyan, violet, green, orange];
const fmt = (v:number) => v.toLocaleString("en-US");
const range = (n:number) => Array.from({length:n}, (_,i)=>i);
const clip = (x:number) => Math.min(1,Math.max(0,x));
const short = (hex:string) => hex.slice(0,10) + "…" + hex.slice(-5);
const target = (name:string, open:()=>void) => ({
  role:"button" as const, tabindex:0, "aria-label":name, cursor:"pointer", onClick:open,
  onKeyDown(e:KeyboardEvent) { if(e.key==="Enter" || e.key===" "){e.preventDefault();open();} },
});
const button = (p:Props, label:string, offset:number) => target(label,()=>p.select(frameId,offset));
const callEnd = 0.5, gkrStart = 0.6, treeStart = 0.86;

function currentCall(p:Props) {
  if(!p.playing) {
    const m = /^history\/32\/(call|block)\/(\d+)$/.exec(p.selected);
    if (m) {
      const n = Number(m[2]) * (m[1]==="block"?4:1);
      if(n>0 && n<=32) return n-1;
    }
  }
  return Math.min(31,Math.floor(32*clip(p.progress/callEnd)));
}

function Calls({ p, data }: View) {
  const { steps, tip, received, fees } = data.result;
  const active = createMemo(() => currentCall(p));
  const call = () => steps[active()]!;
  const col = (i:number) => 26 + 116 * (i >> 2) + 24 * (i % 4);
  const first = (i:number) => {
    p.seek((i+.5) * callEnd/32);
    p.select(callId(i));
  };
  const compare = () => p.selected===frameId+"/order";
  return <>
    <text x="18" y="26" class="im-label" fill={cyan}>01 / SEMVM</text>
    <text x="132" y="26" class="im-title">32 calls · {fees} transfers · {received} units paid</text>
    <rect x="493" y="16" width="9" height="9" fill={cyan}/>
    <text x="509" y="26" class="im-sub">First</text>
    <rect x="562" y="16" width="9" height="9" fill={violet}/>
    <text x="578" y="26" class="im-sub">Second transfer</text>
    <g {...target("Payment book",()=>p.select(frameId+"/book"))}>
      <text x="817" y="26" text-anchor="end" fill={cyan}>payment.sembook</text>
    </g>
    <CodeRef x={890} y={21} topic="paymentBook"/>
    <For each={frames}>{(size,index)=>{
      const b = index(), x = 18 + 116*b;
      return <g {...target("Issuer "+(b+1)+" frontier",()=>{p.seek((b+.99)*callEnd/8);p.select(blockId(b));})}>
        <title>Issuer {b+1} · {fmt(size)} proof bytes in the same 616,960-byte frame</title>
        <rect x={x} y="39" width="110" height="99" rx="4" fill={cyan} fill-opacity={(active()>>2)===b ? .083 : 0}/>
        <path d={`M${x+3} 54v-6h18m66 0h18v6M${x+4} 113h102`} stroke={(active()>>2)===b?cyan:edge} fill="none"/>
        <text x={x+54} y="52" text-anchor="middle" class="im-label" fill={(active()>>2)===b?cyan:muted}>Issuer {b+1}</text>
        <text x={x+54} y="131" text-anchor="middle" class="im-label">{fmt(size)} B</text>
      </g>;
    }}</For>
    <For each={steps}>{(s,index)=>{
      const i = index(), x = col(i);
      return <g {...target("Call "+(i+1)+" · pay "+s.a+(s.b?" and "+s.b:""),()=>first(i))}>
        <title>Call {i+1} · {s.a}{s.b?" + "+s.b:""} units · {s.b?2:1} in fees</title>
        <rect x={x-2} width="23" y="58" height="55" fill="transparent"/>
        <g opacity={i<=active()?1:.44}>
          <rect x={x} y={111-s.a} width="18" height={s.a} rx="1" fill={cyan}/>
          <Show when={s.b}><rect x={x} y={109-s.a-s.b} width="18" height={s.b} rx="1" fill={violet}/></Show>
        </g>
      </g>;
    }}</For>
    <path d="M0 0v56h22v-56" stroke={orange} stroke-width="2" fill="none" pointer-events="none"
      transform={`translate(${col(active())-2} 58)`}/>
    <path d={`M${col(active())+9} 138v5H114v10`}
      fill="none" stroke={orange} stroke-opacity=".5" pointer-events="none"/>
    <g {...target("Open active payment command",()=>first(active()))}>
      <rect x="18" y="153" width="213" height="80" rx="5" fill={pane} stroke={edge}/>
      <text x="30" y="174" class="im-label" fill={orange}>CALL {active()+1} / {call().b?"pay_twice":"pay_once"}</text>
      <text x="30" y="199" class="im-title">
        <tspan fill={cyan}>{call().a}</tspan><tspan fill={violet}>{call().b?" + "+call().b:""}</tspan>
        <tspan> + {call().b?2:1} fee{call().b?"s":""}</tspan>
      </text>
      <text x="30" y="221" class="im-sub">Debit {call().a+call().b+(call().b?2:1)} · fuel 2</text>
    </g>
    <g {...target("Open current account and history",()=>p.select(callId(active())))}>
      <path d="M231 190H251M266 164H251V210H266M251 187H266" fill="none" stroke={muted}/>
      <text x="274" y="169" class="im-sub">Payer</text>
      <text x="444" y="169" text-anchor="end" class="im-label">{fmt(call().payer)}</text>
      <text x="274" y="192" class="im-sub">Recipient</text>
      <text x="444" y="192" text-anchor="end" class="im-label" fill={green}>{call().received}</text>
      <text x="274" y="215" class="im-sub">Fees</text>
      <text x="444" y="215" text-anchor="end" class="im-label">{call().fees}</text>
      <path d="M456 164h10v47h-10m10-23h30m-7-5 7 5-7 5" fill="none" stroke={muted}/>
      <text x="507" y="165" class="im-sub">Account</text>
      <text x="507" y="184" class="im-label" fill={green}>{short(bytesToHex(call().account))}</text>
      <text x="507" y="208" class="im-sub">H(prior endpoint, call)</text>
      <text x="507" y="227" class="im-label" fill={violet}>{short(bytesToHex(call().history))}</text>
      <path d="M646 180C686 180 671 195 700 195M646 222C686 222 671 195 700 195M728 195H761m-6-4 6 4-6 4" stroke={muted} fill="none"/>
      <circle cx="714" cy="195" r="14" fill={pane} stroke={cyan}/><text x="714" y="200" text-anchor="middle" fill={cyan}>H</text>
      <text x="772" y="174" class="im-sub">New endpoint</text>
      <text x="772" y="199" class="im-label" fill={cyan}>{short(call().output)}</text>
      <text x="772" y="221" class="im-sub">TurboSHAKE12</text>
    </g>
    <g {...target("Compare call order",()=>p.select(frameId+"/order"))}>
      <path d="M21 248h12l10 10h10m-5-4 5 4-5 4M21 258h10l10-10h12m-5-4 5 4-5 4" fill="none" stroke={violet}/>
      <text x="65" y="258" fill={violet}>Exchange calls 1 and 2</text>
      <text x="266" y="258" class="im-sub">Same final balances, different endpoint</text>
      <text x="593" y="258" class="im-label" fill={compare()?violet:fg}>{short(tip)}  →  {short(data.swapped.tip)}</text>
    </g>
  </>;
}

function Handoff({ p, data }: View) {
  const active = createMemo(() => currentCall(p)>>2);
  const segment = () => clip((p.progress-callEnd)/(gkrStart-callEnd));
  const x = (at:number) => 18+924*at/data.frame.length;
  const parts = data.layout.slice(6);
  const labels = ["Slab opening","SIMD","Keccak","Canopy","Unified","Tree 0","Tree 1","Padding"];
  const colors = [cyan,orange,violet,green,cyan,violet,green,muted];
  return <>
    <path d="M18 277H942" stroke={edge}/>
    <text x="18" y="301" class="im-label" fill={cyan}>02 / SHEETPAN</text>
    <text x="150" y="301" class="im-title">Each step checks four calls and binds its predecessor</text>
    <g {...target("Registration",()=>p.select(frameId+"/registration"))}>
      <text x="803" y="301" text-anchor="end" fill={cyan}>Registration ↗</text>
    </g>
    <CodeRef x={890} y={296} topic="paymentStep"/>
    <g {...target("Previous frontier",()=>p.select(active()?blockId(active()-1):frameId+"/registration"))}>
      <rect x="18" y="319" width="182" height="60" rx="4" stroke={violet} fill={pane}/>
      <text x="109" y="342" text-anchor="middle" class="im-label" fill={violet}>{active()?"PRIOR FRAME "+active():"GENESIS"}</text>
      <text x="109" y="365" text-anchor="middle">{active()?fmt(frames[active()-1]!)+" B proof":"Initial account"}</text>
    </g>
    <path d="M200 349H249M260 349H296M388 349H450M454 349H647M830 349H940" fill="none" stroke={muted}/>
    <g {...button(p,"Transition key",16)}>
      <circle cx="255" cy="349" r="13" fill={pane} stroke={violet}/>
      <path d="M249 349l4 4 8-9" stroke={violet} fill="none"/>
      <text x="255" y="323" text-anchor="middle" class="im-sub">Pin key</text>
    </g>
    <For each={range(4)}>{i=>{
      const y = 318+i*20;
      return <g {...target("Block lane "+(i+1),()=>p.select(callId(active()*4+i)))}>
        <path d={`M294 349Q310 349 310 ${y}H330M363 ${y}H379Q379 349 393 349`} stroke={cyan} fill="none"/>
        <rect x="327" y={y-8} width="39" height="16" rx="2" stroke={cyan} fill={pane}/>
        <text x="346" y={y+4} text-anchor="middle" class="im-label">{active()*4+i+1}</text>
      </g>;
    }}</For>
    <g {...button(p,"SIMD word checks",400616)}>
      <rect x="427" y="321" width="174" height="56" rx="4" stroke={cyan} fill={pane}/>
      <text x="514" y="343" text-anchor="middle">4,096 word slots</text>
      <text x="514" y="364" text-anchor="middle" class="im-sub">36 hash slots</text>
    </g>
    <g {...target("Open issuer frontier",()=>p.select(blockId(active())))}>
      <rect x="647" y="319" width="183" height="60" rx="4" stroke={green} fill={pane}/>
      <text x="738" y="342" text-anchor="middle" class="im-label" fill={green}>NEW FRONTIER {active()+1}</text>
      <text x="738" y="365" text-anchor="middle" class="im-sub">{(active()+1)*4} calls · {(active()+1)*64} slots</text>
    </g>
    <path d="M931 343l9 6-9 6" fill="none" stroke={muted}/>
    <text x="887" y="333" text-anchor="middle" class="im-sub">{active()===7?"Receiver":"Next step"}</text>
    <circle cx={200+740*segment()} cy="349" r="4" fill={orange} opacity={segment()>0&&segment()<1?1:0}/>
    <text x="18" y="411" class="im-label" fill={cyan}>FINAL FRAME</text>
    <text x="152" y="411">{fmt(data.statement.size)} B proof in {fmt(data.frame.length)} B</text>
    <g {...button(p,"Genesis endpoint",66)}>
      <text x="490" y="411" fill={green} class="im-label">GENESIS →</text>
    </g>
    <g {...button(p,"Final endpoint",98)}>
      <text x="563" y="411" fill={green} class="im-label">TIP · {short(data.statement.tip)}</text>
    </g>
    <CodeRef x={890} y={407} topic="paymentProof"/>
    <For each={parts}>{(part,index)=>{
      const i=index(), color=colors[i]!, isSelected=()=>p.selected===frameId&&p.offset>=part.start&&p.offset<part.end;
      const at=[18,185,264,374,483,598,691,790][i]!;
      return <g {...button(p,part.label,part.start)}>
        <title>{part.label} · {fmt(part.end-part.start)} B · offset {part.start}</title>
        <rect x={x(part.start)} y="422" width={x(part.end)-x(part.start)} height="20" fill={color} fill-opacity={isSelected()?1:.6} stroke={pane}/>
        <rect x={at} y="454" width="9" height="9" fill={color}/>
        <text x={at+16} y="463" fill={isSelected()?color:fg}>{labels[i]}</text>
      </g>;
    }}</For>
  </>;
}

function sliderKey(e:KeyboardEvent, i:number, length:number, stride:number, choose:(j:number)=>void) {
  const key:Record<string,number> = {ArrowLeft:i-1, ArrowRight:i+1, ArrowUp:i-stride, ArrowDown:i+stride, Home:0, End:length-1};
  const next = key[e.key];
  if(next!==undefined){ e.preventDefault(); choose(Math.max(0, Math.min(length-1,next))); }
  else if(e.key===" " || e.key==="Enter"){ e.preventDefault(); choose(i); }
}

// Static paths group adjacent SVG marks by ink and intensity. The cursor can
// travel all 1,236 elements without rebuilding a DOM node per field per tick.
function Permutation({ p, data }:View) {
  const width=8.4, x0=65, y0=572, height=14, total=rows*columns;
  const [hover, setHover] = createSignal<number>();
  const n = createMemo(()=>{
    const at = Math.floor((p.offset-firstField)/fieldBytes);
    if(hover()!==undefined) return hover()!;
    if(!p.playing && p.selected===frameId && at>=0 && at<total) return at;
    return Math.min(total-1, Math.floor(total*clip((p.progress-gkrStart)/(treeStart-gkrStart))));
  });
  const row = ()=>Math.floor(n()/columns), col=()=>n()%columns;
  const group = ()=>groups.find(g=>col()>=g.start && col()<g.start+g.count)!;
  const inspect = (i:number)=>{
    setHover(undefined);
    p.seek(gkrStart+(treeStart-gkrStart)*(i+.5)/total);
    p.select(frameId,fieldAt(i));
  };
  const hit = (e:MouseEvent & {currentTarget:SVGRectElement})=>{
    const box=e.currentTarget.getBoundingClientRect();
    const u=Math.min(columns-1,Math.floor(columns*clip((e.clientX-box.left)/box.width)));
    const v=Math.min(rows-1,Math.floor(rows*clip((e.clientY-box.top)/box.height)));
    return columns*v+u;
  };
  const bins=range(4*8).map(()=>"");
  for(let i=0; i<total; i++){
    const j=i%columns, x=(x0+j*width).toFixed(1), y=y0+Math.floor(i/columns)*height;
    const color=groups.findIndex(g=>j<g.start+g.count);
    const bin=color*8+(data.frame[fieldAt(i)]!>>5);
    bins[bin]+=`M${x} ${y}h7.3v12h-7.3Z`;
  }
  return <>
    <path d="M18 482H942" stroke={edge}/>
    <text x="18" y="507" class="im-label" fill={violet}>03 / KECCAK GKR</text>
    <text x="177" y="507" class="im-title">From output to input, one round at a time</text>
    <text x="810" y="507" text-anchor="end" class="im-sub">16,384 permutation slots</text>
    <CodeRef x={890} y={502} topic="paymentGkr"/>
    <text x="18" y="531" class="im-sub">χ(a, b, c) = a + (1 + b)c</text>
    <text x="261" y="531" class="im-sub">16 instances per pack</text>
    <text x="491" y="531" class="im-sub">1,024 packs → 1 evaluation</text>
    <text x="735" y="531" class="im-sub">2,048 positions → 3 values</text>
    <For each={groups}>{(g,i)=>{
      const x=x0+width*g.start, color=inks[i()];
      return <g {...target(g.label+" group",()=>inspect(row()*columns+g.start))}>
        <title>{g.detail}</title>
        <path d={`M${x} 566v-4h${width*g.count-2}v4`} fill="none" stroke={color}/>
        <text x={g.start===100?941:x+4} y="556" text-anchor={g.start===100?"end":"start"} fill={color} class="im-label">
          {[ "PRODUCT · 47 coefficients","PACKS · 10 × 2","POSITIONS · 11 × 3","T₀₁₂" ][i()]}
        </text>
      </g>;
    }}</For>
    <For each={range(rows)}>{i=><text x="18" y={y0+height*i+10} class="im-label" fill={row()===i?fg:muted}>RC {23-i}</text>}</For>
    <For each={bins}>{(d,i)=><path d={d} fill={inks[i()>>3]} fill-opacity={.25+(i()%8)/10}/>}</For>
    <rect x={x0-2} y={y0+row()*height-1} width={width*columns+3} height="14" stroke={fg} stroke-opacity=".6" fill="none"/>
    <rect x={x0+col()*width-1} y={y0+row()*height-1} width={width+1} height="14" stroke={fg} stroke-width="2" fill="none"/>
    <rect x={x0} y={y0} width={width*columns} height={height*rows} fill="transparent" cursor="crosshair"
      tabindex="0" role="slider" aria-label="Keccak field" aria-valuemin="0" aria-valuemax={total-1} aria-valuenow={n()}
      aria-valuetext={`Round ${23-row()} · ${group().label} ${col()-group().start}`}
      onPointerMove={e=>setHover(hit(e))} onPointerLeave={()=>setHover(undefined)}
      onClick={e=>inspect(hit(e))} onKeyDown={e=>sliderKey(e,n(),total,columns,inspect)}/>
    <g {...target("Inspect focused field",()=>inspect(n()))}>
      <text x="18" y="763" class="im-label" fill={fg}>RC {23-row()} · {group().label} {col()-group().start} · @{fieldAt(n())}</text>
      <text x="309" y="763" class="im-label" fill={cyan}>{bytesToHex(data.frame.subarray(fieldAt(n()),fieldAt(n()+1)))}</text>
    </g>
    <text x="18" y="786" class="im-sub">Each cell shades the first byte of one 40-byte field value. Select a cell or use the arrow keys to inspect it.</text>
  </>;
}

function Canopy({ p, data, tree }:View & {tree:number}) {
  const { offset, root, levels } = data.statement.canopies[tree]!;
  const ink = tree? violet : cyan, x0=20+472*tree, w=446, bottom=956, dy=11;
  const x = (level:number, i:number) => x0+w*(i+.5)/(256 >> level);
  const y = (level:number) => bottom-dy*level;
  const [hover,setHover]=createSignal<number>();
  const pick = createMemo(()=>{
    const at=Math.floor((p.offset-offset)/48);
    if(hover()!==undefined) return hover()!;
    if(p.selected===frameId && at>=0 && at<256) return at;
    for(let level=0; level<9; level++) if(p.selected===treeId(tree,level)) {
      const last=(256>>level)-1;
      return Math.min(last,Math.floor(Math.max(0,p.offset)/48))<<level;
    }
    return 0;
  });
  const depth=()=>Math.round(8*clip((p.progress-treeStart)/(1-treeStart)));
  const path=(level:number,i:number)=>`M${x(level,i)} ${y(level)}V${y(level)-dy/2}H${x(level+1,i>>1)}V${y(level+1)}`;
  const choose = (i:number) => { setHover(undefined); p.seek(1); p.select(frameId,offset+48*i); };
  const hit=(e:MouseEvent & {currentTarget:SVGRectElement})=>{
    const box=e.currentTarget.getBoundingClientRect();
    return Math.min(255,Math.floor(256*clip((e.clientX-box.left)/box.width)));
  };
  const focus = () => Math.min(8, Math.max(0, depth()));
  return <>
    <g {...button(p,"Tree "+tree+" commitment",roots[tree]!)}>
      <text x={x0} y="854" class="im-label" fill={ink}>TREE {tree} · HEIGHT {tree?15:19}</text>
      <text x={x0+w} text-anchor="end" y="854" class="im-label">{short(root)}</text>
    </g>
    <For each={range(8)}>{level=>
      <path d={range(256>>level).map(i=>path(level,i)).join("")} stroke={ink} stroke-opacity={depth()>level ? .72 : .25}
        fill="none" stroke-width={level<2 ? .55 : 1.15}/>
    }</For>
    <path d={range(8).map(l=>path(l,pick()>>l)).join("")} fill="none" stroke={orange} stroke-width="1.8"/>
    <For each={levels}>{(bytes,index)=>{
      const level=index(), node=()=>pick()>>level;
      return <g {...target("Tree "+tree+" level "+level,()=>p.select(treeId(tree,level),node()*48))}>
        <title>{bytes.length/48} nodes · {short(bytesToHex(bytes.subarray(48*node(),48*(node()+1))))}</title>
        <circle cx={x(level,node())} cy={y(level)} r={level===focus()?4:2.3} fill={orange}/>
      </g>;
    }}</For>
    <rect x={x0} y={bottom-5} width={w} height="26" fill="transparent" cursor="crosshair"
      tabindex="0" role="slider" aria-label={"Tree "+tree+" canopy node"} aria-valuemin="0" aria-valuemax="255" aria-valuenow={pick()}
      onPointerMove={e=>setHover(hit(e))} onPointerLeave={()=>setHover(undefined)}
      onClick={e=>choose(hit(e))} onKeyDown={e=>sliderKey(e,pick(),256,16,choose)}/>
    <text x={x0} y="979" pointer-events="none" class="im-label" fill={ink}>
      NODE {pick()} · @{offset+48*pick()} · {short(bytesToHex(levels[0]!.subarray(pick()*48,(pick()+1)*48)))}
    </text>
  </>;
}

export function Recursion(props:Props) {
  // A direct object link sets the cursor at rest. Once the user moves the
  // clock the inspector stays pinned without freezing playback or scrubbing.
  const selection = createMemo(() => ({ id:props.selected, offset:props.offset, at:untrack(()=>props.progress) }));
  const view = mergeProps(props, {
    get selected(){ return !props.playing && selection().at===props.progress ? selection().id : ""; },
  });
  return <Show when={historyData()} fallback={<p>Reading the SemVM book and SSP1 frame…</p>}>{data=>
    <svg class="im-art" viewBox="0 0 960 1040" width="100%" fill={fg} aria-label="Recursive Sheetpan payment history">
      <Calls p={view} data={data()}/>
      <Handoff p={view} data={data()}/>
      <Permutation p={view} data={data()}/>
      <path d="M18 802H942" stroke={edge}/>
      <text x="18" y="827" class="im-label" fill={green}>04 / OPENING</text>
      <text x="152" y="827" class="im-title">Recompute both Merkle roots</text>
      <text x="942" y="827" text-anchor="end" class="im-sub">Each canopy folds 256 digests through eight levels</text>
      <Canopy p={view} data={data()} tree={0}/>
      <Canopy p={view} data={data()} tree={1}/>
      <path d="M18 993H942" stroke={edge}/>
      <text x="18" y="1019" class="im-sub">Browser checks the frame fingerprint, endpoints and canopies. Native Sheetpan verified the recursive proof in 20 ms after setup.</text>
    </svg>
  }</Show>;
}
