import { createMemo, createSignal, For, onCleanup, onMount, Show } from "solid-js";
import { bytesToHex, hexToBytes } from "../encoding";
import { modelSize } from "../buyer/model-loader";
import { offerObject } from "../image";
import pins from "../flows/service-pins.json";
import { statementLayout } from "../proof-layout";
import { CodeRef } from "./code-ref";
import { ids, type PlateProps } from "./types";
import { LayerRack } from "./layer-rack";
import { CpuTile } from "./cpu-tile";
import { WebGpuPlate } from "./webgpu";

const cyan = "var(--im-cyan)", violet = "var(--im-violet)", orange = "var(--im-orange)";
const fg = "var(--im-fg)", muted = "var(--im-muted)", green = "var(--im-green)";
const rule = "var(--im-rule)";
const range = (count:number) => Array.from({length:count}, (_,i)=>i);
const fmt = (n:number) => n.toLocaleString("en-US");
const clip = (p:number) => Math.max(0,Math.min(1,p));
const attention = (i:number) => i%4 === 3;

// BonsaiConfig::bonsai_2b + BonsaiLayerWeights::push_weights_into. Fused
// widths include the mixer's gate (GQA doubles Q), then both MLP branches.
const projections = [
  {k:2048,n:8192,name:"QKV · gate"},
  {k:2048,n:2048,name:"Mix out"},
  {k:2048,n:12288,name:"Gate | up"},
  {k:6144,n:2048,name:"Down"},
];
const shape = (layer:number,i:number) => {
  const p = projections[i]!;
  return i===0 && attention(layer) ? {...p,n:5120,name:"Qg · K · V"} : p;
};
const button = (label:string, run:()=>void) => ({
  role:"button" as const,tabindex:0,"aria-label":label,class:"im-hot",style:{cursor:"pointer"},onClick:run,
  onKeyDown:(e:KeyboardEvent) => {
    if(e.key==="Enter" || e.key===" "){e.preventDefault();run();}
  },
});

// A tiled front face with a common oblique axis. One SVG path holds the
// grid even on the enlarged matrix, so playback moves only a column.
function Tensor(p:{x:number;y:number;w:number;h:number;ink:string;cols:number;rows:number;d?:number;hot?:boolean}) {
  const d = () => p.d ?? 5;
  const grid = () => range(p.cols-1).map(i=>"M"+(p.w*(i+1)/p.cols)+" 0v"+p.h).join("") +
    range(p.rows-1).map(i=>"M0 "+(p.h*(i+1)/p.rows)+"h"+p.w).join("");
  return <g transform={`translate(${p.x} ${p.y})`} stroke={p.ink} stroke-width="1" fill={p.ink} stroke-linejoin="round">
    <path d={`M0 0l${d()} -${d()}h${p.w}l-${d()} ${d()}Z`} fill-opacity=".34"/>
    <path d={`M${p.w} 0l${d()} -${d()}v${p.h}l-${d()} ${d()}Z`} fill-opacity=".48"/>
    <rect width={p.w} height={p.h} fill-opacity={p.hot?".32":".1"} stroke-width={p.hot?1.9:1}/>
    <path d={grid()} opacity={p.hot?".8":".52"} fill="none" stroke-width=".72"/>
  </g>;
}

// The scan and packing branches depend on different inputs. The worker
// joins matching columns before release. Only the geometry is public.
function Query(p:{narrow:boolean;layer:number;matrix:number;progress:number;inspect:()=>void}) {
  const dims = createMemo(()=>shape(p.layer,p.matrix));
  const [pin,setPin] = createSignal<number>();
  const phase=()=>clip(p.progress/.34);
  const sweep=()=>clip((phase()-.25)/.41);
  const col=()=>pin()??Math.min(15,Math.floor(16*sweep()));
  const start=()=>col()*dims().n/16;
  const end=()=>start()+dims().n/16;
  const pick = (e:MouseEvent & {currentTarget:SVGRectElement}) => {
    const box=e.currentTarget.getBoundingClientRect();
    setPin(Math.min(15,Math.floor(16*clip((e.clientX-box.left)/box.width))));
  };
  const keys = (e:KeyboardEvent) => {
    if(e.key==="Escape")setPin();
    else if(["ArrowLeft","ArrowRight","Home","End"].includes(e.key)){
      e.preventDefault();
      setPin(e.key==="Home"?0:e.key==="End"?15:Math.max(0,Math.min(15,col()+(e.key==="ArrowLeft"?-1:1))));
    }
  };
  const sky="#71dfff", lime="#89f9c4", gold="#ffce75", lilac="#c9b5fc";
  const chip=(x:number,y:number,w:number,upper:string,lower:()=>string,color:string)=>
    <g transform={`translate(${x} ${y})`}>
      <rect width={w} height="53" y="3" rx="6" fill="#041523"/>
      <rect width={w} height="53" rx="6" fill="#143451" stroke={color}/>
      <text x={w/2} y="21" font-size="14" fill={color} text-anchor="middle">{upper}</text>
      <text x={w/2} y="40" font-size="12" fill="#dce6e1" text-anchor="middle">{lower()}</text>
    </g>;
  const path=(d:string,ink:string,from:number,to:number)=>
    <g stroke-linecap="round" fill="none">
      <path d={d} stroke="#041620" stroke-width="7" transform="translate(0 2)"/>
      <path d={d} stroke={ink} stroke-width="3.5" opacity=".75"/>
      <path d={d} pathLength="100" stroke={ink} stroke-width="4" stroke-dasharray="100 100"
        stroke-dashoffset={100*(1-clip((phase()-from)/(to-from)))}/>
      <path d={d} pathLength="100" stroke="#fff8d1" stroke-width="6" stroke-dasharray="4 96"
        opacity={phase()>from&&phase()<to?1:0} stroke-dashoffset={-96*clip((phase()-from)/(to-from))}/>
    </g>;
  const weightBand=(w:number)=><>
    <Tensor x={0} y={0} w={w} h={48} cols={16} rows={6} ink={gold} d={5}/>
    <rect x={w*col()/16} y="0" width={w/16} height="48" fill={gold} opacity=".83"/>
    <rect x="0" y="0" width={w} height="48" fill="transparent" role="slider" tabindex="0"
      aria-label="Highlight an output band" aria-valuemin={1} aria-valuemax={16} aria-valuenow={col()+1}
      aria-valuetext={`Columns ${start()} to ${end()-1}`} cursor="crosshair" onClick={pick} onKeyDown={keys}>
      <title>Choose an output band · Escape to resume the sweep</title>
    </rect>
  </>;
  const resultBand=(x:number,y:number,ink:string,label:string)=>
    <g transform={`translate(${x} ${y})`}>
      <Show when={p.narrow}><rect x="27" y="-23" width="67" height="17" fill="#0c263b"/></Show>
      <text x="60" y="-11" text-anchor="middle" fill={ink}>{label}</text>
      <Tensor x={0} y={0} w={121} h={14} cols={16} rows={1} ink={ink} d={3}/>
      <rect x={121*col()/16} y="0" width={121/16} height="14" fill={ink}/>
    </g>;
  return <>
    <div class="lr-flow-title">
      <div><small>Worker · Parallel paths</small><h3>One row, two independent jobs</h3></div>
      <a href="https://github.com/emberian/dregg-winter-workshop/blob/0391caf345313c1df6e40c75e67f91f3b5b3f55e/dark-pouw/dark-pouw-worker.cpp#L1791-L1873"
        target="_blank" rel="noopener">Worker loop ↗</a>
    </div>
    <div class="lr-route-scroll">
      <Show when={!p.narrow} fallback={
        <svg viewBox="0 0 294 552" width="100%" class="im-art lr-flow lr-portrait" role="group"
          aria-label="Encrypted row and independent key packing meet at the worker, then two private probes check the signed answer">
          <path d="M147 12V315M8 445H286" stroke="#8fadc0" stroke-opacity=".45" stroke-dasharray="3 5"/>
          <g font-size="13" text-anchor="middle">
            <text x="75" y="24" fill={sky}>PRIVATE ROW</text>
            <text x="219" y="24" fill={lilac}>FRESH KEY</text>
            <text x="75" y="47">{fmt(dims().k)} values</text>
            <text x="219" y="47">Once per token</text>
            <text x="75" y="66">H₅₁₂ · rotate</text>
            <text x="219" y="66">Upload K</text>
          </g>
          {path("M75 73V90",sky,0,.13)}
          {path("M75 135V193",sky,.13,.27)}
          {path("M219 73V193",lilac,0,.24)}
          {path("M75 241V302",gold,.49,.61)}
          {path("M219 241V302",lilac,.44,.67)}
          {path("M75 316V326Q75 347 96 347H130",gold,.61,.71)}
          {path("M219 316V326Q219 347 198 347H164",lilac,.67,.71)}
          {path("M147 364V382",lime,.72,.86)}
          {path("M147 435V453",lime,.87,1)}
          {chip(14,82,122,"Encrypt",()=>"10-bit row B",sky)}
          <text x="65" y="171" text-anchor="end" fill={gold} font-size="13">CPU</text>
          <text x="85" y="171" fill={gold} font-size="13">scan</text>
          <text x="209" y="171" text-anchor="end" fill={lilac} font-size="13">Vulkan</text>
          <text x="229" y="171" fill={lilac} font-size="13">pack</text>
          <g transform="translate(14 193)">
            {weightBand(122)}
          </g>
          {chip(158,190,122,"H′ × K",()=>Math.ceil(dims().n/2048)+" × 2,048",lilac)}
          <g {...button("Inspect the selected projection",p.inspect)}>
            <rect width="138" height="40" x="6" y="244" fill="transparent"/>
            <rect x="9" y="250" width="132" height="24" fill="#0a253b" stroke={gold} rx="4"/>
            <text x="75" y="266" fill={gold} font-size="12" text-anchor="middle">W {dims().k}×{dims().n} ↗</text>
          </g>
          {resultBand(15,302,gold,"B × W")}
          {resultBand(159,302,lilac,"Mask M")}
          <circle cx="147" cy="347" r="17" fill="#0b2337" stroke={lime} stroke-width="2"/>
          <text x="147" y="353" text-anchor="middle" font-size="21" fill={lime}>+</text>
          <text x="120" y="371" text-anchor="end" font-size="13" fill={lime}>b* mod q</text>
          <text x="158" y="371" font-size="13">{start()}–{end()-1}</text>
          {chip(22,382,250,"Check signatures",()=>"Ed448 + ML-DSA-44",lime)}
          <g text-anchor="middle" font-size="13">
            <text x="147" y="470" fill={lime}>BUYER · TWO PRIVATE PROBES</text>
            <text x="147" y="493">⟨ρ,b*⟩ ≟ ⟨Wρ,B⟩ + ⟨c,K⟩ mod q</text>
            <text x="147" y="514">c = (H′)ᵀρ</text>
            <text x="147" y="537" fill={lime}>Both pass → decrypt and rescale</text>
          </g>
        </svg>
      }>
      <svg viewBox="0 0 960 352" width="100%" class="im-art lr-flow" role="group"
        aria-label="Encrypted row and independent key packing meet at the worker, then two private probes check the signed answer">
        <g fill="none" stroke="#8fadc0" stroke-opacity=".37">
          <path d="M319 0V214M0 224H960M787 38V204" stroke-dasharray="3 5"/>
        </g>
        <g font-family="var(--mono)" font-size="12" letter-spacing=".45">
          <text x="21" y="26" fill={sky}>BUYER · PRIVATE INPUT</text>
          <text x="343" y="26" fill={gold}>CPU SCAN · 64 OUTPUTS PER TILE</text>
          <text x="343" y="131" fill={lilac}>VULKAN · MASK PACKING</text>
          <text x="808" y="26" fill={lime}>MERGE MOD q</text>
          <text x="22" y="251" fill={lime}>BUYER · TWO PRIVATE PROBES</text>
        </g>
        {path("M85 69H113M168 69H193",sky,0,.13)}
        {path("M295 69 C332 69 312 56 346 56 S362 69 399 69",sky,.13,.27)}
        {path("M290 177 C330 177 338 161 375 161 H415",lilac,0,.24)}
        {path("M564 69H622",gold,.49,.61)}
        {path("M564 177H622",lilac,.44,.67)}
        {path("M743 69 C797 69 820 69 848 108",gold,.61,.71)}
        {path("M743 177 C797 177 820 177 848 138",lilac,.67,.71)}
        {path("M879 123H913C949 123 945 214 918 214 H856 C815 214 825 277 774 277H658",lime,.72,.86)}
        {path("M473 277H382",lime,.87,1)}
        <text x="22" y="48" font-size="12" fill={sky}>{fmt(dims().k)} values</text>
        <Tensor x={22} y={63} w={63} h={12} ink={sky} cols={8} rows={1} d={3}/>
        <g stroke={sky} stroke-width=".95" fill="none" transform="translate(111 53)">
          <For each={range(8)}>{r=>
            <path d={`M0 ${r*4.5}h57M0 ${r*4.5}L19 ${(r^1)*4.5}M19 ${r*4.5}L38 ${(r^2)*4.5}M38 ${r*4.5}L57 ${(r^4)*4.5}`}/>
          }</For>
        </g>
        <text x="138" y="47" text-anchor="middle" fill={sky}>H₅₁₂</text>
        {chip(193,43,102,"Encrypt",()=>"10-bit row",sky)}
        <text x="21" y="115" font-size="13">Rotate in blocks of 512, then quantize.</text>
        {chip(21,150,269,"Upload fresh key K",()=>"Once for this paid token",lilac)}
        <text x="352" y="87" text-anchor="middle" fill={sky} font-size="13">B</text>
        <g transform="translate(399 47)">{weightBand(165)}</g>
        <g {...button("Inspect the selected projection",p.inspect)}>
          <text x="481" y="111" fill={gold} font-size="12" text-anchor="middle">W · {dims().k} × {dims().n} ↗</text>
        </g>
        {chip(399,150,165,"H′ × K",()=>Math.ceil(dims().n/2048)+" blocks × 2,048",lilac)}
        {resultBand(622,62,gold,"B × W")}
        {resultBand(622,170,lilac,"Mask M")}
        <circle cx="860" cy="123" r="21" fill="#0b2337" stroke={lime} stroke-width="2"/>
        <text x="860" y="130" text-anchor="middle" font-size="23" fill={lime}>+</text>
        <text x="861" y="88" text-anchor="middle" fill={lime} font-size="19">b*</text>
        <text x="859" y="172" text-anchor="middle" font-size="12">{start()}–{end()-1}</text>
        <text x="859" y="189" text-anchor="middle" font-size="12">output columns</text>
        <text x="22" y="283" font-size="18" fill="#ffedc5">⟨ρ, b*⟩ ≟ ⟨Wρ, B⟩ + ⟨c, K⟩  mod q</text>
        {chip(473,251,185,"Check signatures",()=>"Ed448 + ML-DSA-44",lime)}
        <text x="810" y="308" text-anchor="middle" font-size="13">Signed reply · {fmt(dims().n)} residues</text>
        <text x="22" y="317">For each probe ρ, the buyer has Wρ and c = (H′)ᵀρ.</text>
        <text x="22" y="339" fill={lime}>Both checks pass → decrypt and rescale locally.</text>
        <CodeRef topic="encrypted" x={888} y={332}/>
      </svg>
      </Show>
    </div>
    <Show when={p.narrow}>
      <div class="lr-band-control">
        <button aria-label="Previous output band" disabled={col()===0} onClick={()=>setPin(col()-1)}>←</button>
        <span>Band {col()+1} / 16<br/>{start()}–{end()-1}</span>
        <button aria-label="Next output band" disabled={col()===15} onClick={()=>setPin(col()+1)}>→</button>
        <button onClick={()=>setPin(pin()===undefined?col():undefined)}>{pin()===undefined?"Pin":"Resume"}</button>
      </div>
    </Show>
    <div class="lr-guide">
      <Show when={p.narrow}>
        <span>Signed reply · {fmt(dims().n)} residues</span>
        <svg width="97" height="24" class="im-art"><CodeRef topic="encrypted" x={48} y={12}/></svg>
      </Show>
      <b>{dims().n/64} CPU tiles · 64 outputs each</b>
      <Show when={dims().n%2048!==0}><span>Last mask block · {fmt(dims().n%2048)} live outputs, {fmt(2048-dims().n%2048)} padding slots</span></Show>
      <span>Each tile reads {fmt(dims().k)} input values. Choose a band of W to follow the same columns in both branches.</span>
      <Show when={!p.narrow && pin()!==undefined}><button onClick={()=>setPin()}>Resume sweep</button></Show>
      <small>The paths show dependencies in the CPU scan configuration. Their timing is illustrative.</small>
    </div>
  </>;
}

// The transaction contains the PayWord settlement. It cannot establish the
// accompanying buyer's timings, number of requests or values of the vouchers.
// Those measurements are from docs/notes/fi-operations.md, 15 December.
const runSource = "Devnet run report · 15 Dec 2026 · docs/notes/fi-operations.md";
const runReport = "https://github.com/emberian/dregg-winter-workshop/blob/27354be1925c9ca0c1a270ae70bff58bd407b4f1/docs/notes/fi-operations.md#independent-recovery";
const deposit = "9c1hb5P2CB4Z9dKBJoVcFjeWsrQKVWThVLVuPrwYNbcZJC2vaBhseBy92yE63E1XHj9Wju66JQ4XhSarCDJECCY";
const fields = ["Pool root","Pool scope","Nullifier","Worker note","Refund","Expiry","Mode","Binding"];
const colors = [cyan,cyan,orange,green,violet,muted,orange,violet];
const tickAt = (i:number) => .34+i*.07;

// All these items are derivable from the pinned model and the public run
// report. Restore by the same path after refresh, including selections
// inside the patch bay. No saved buyer or local files are consulted.
export function registerRunItem(ref: ReturnType<typeof ids>,key:string) {
  const root=ref.tx+"/buyer-log";
  if(key!==root&&!key.startsWith(root+"/"))return;

  const model = root+"/model";
  const parameters = range(24).reduce((sum,layer)=>sum+projections.reduce((n,_,i)=>{
    const s=shape(layer,i);
    return n+s.k*s.n;
  },0),0);
  offerObject({id:model,kind:"Model",title:pins.model+" · PTQ1_0",source:"Public model pin · service-pins.json",
    bytes:hexToBytes(pins.model_sha256,32),fields:{"GGUF bytes":modelSize,"SHA-256":pins.model_sha256,
      "Gated DeltaNet layers":18,"Grouped-query attention layers":6,"trunk matrices":96,
      "integer weights in the trunk projections":parameters,"hidden width":2048,"MLP width":6144,
      "local vocabulary":248320},refs:{run:root}});
  offerObject({id:root,kind:"Run report",title:"Two assisted tokens",source:runSource,state:"archived",
    fields:{model:pins.model,"GGUF SHA-256":pins.model_sha256,"elapsed seconds":139.76,
      timing:"Prepared sketches · deposit through delivery and local replay",tokens:2,
      "encrypted projections":192,"checks per voucher":24,"cumulative vouchers":8,
      "Devnet lamports per tick":1,"worker revenue (lamports)":8,reservation:deposit,
      evidence:"The public settlement proves the channel claim. The buyer measured the computation separately."},
    refs:{model,collection:ref.tx,statement:ref.statement,worker:ref.output(0)}});

  const suffix=key.slice(root.length);
  if(/^\/matrix\/[1-9]\d?$/.test(suffix)){
    const i=Number(suffix.split("/")[2]);
    if(i>96)return;
    const layer=Math.floor((i-1)/4);
    const s=shape(layer,(i-1)%4);
    offerObject({id:key,kind:"Projection",title:s.name+" · "+s.k+" × "+s.n,
      source:"BonsaiConfig::bonsai_2b · DpwPackedGpuClient · PackedDirectStreamSketch",
      fields:{layer:layer+1,"matrix per token":i,mixer:attention(layer)?"Grouped-query attention":"Gated DeltaNet",
        "integer weights":s.k*s.n,"input row":s.k,"output row":s.n,"quantization":"absmax 10 bits · ColMaxNorm7",
        q:"288230373735792641",equation:"b* = BW + H′K (mod q)",
        authorization:"Ed448 worker receipt + Ed448 and ML-DSA-44 stream receipt",
        "private check":"Two probes ρ with adjoints Wρ and (H′)ᵀρ before decryption",
        values:"The diagram shows the model geometry. The buyer retains the actual activations."},refs:{run:root}});
  }else if(/^\/tick\/[1-8]$/.test(suffix)){
    const i=Number(suffix.at(-1));
    offerObject({id:key,kind:"PayWord",title:"Cumulative voucher "+i+" of 8",source:"Reconstructed schedule · "+runSource,
      fields:{"projections checked":24*i,"tokens replayed and saved":Math.floor(i/4),
        "cumulative lamports":i,"tick frame":"DTIK0001 · 108 bytes","hash chain":"Hᵏ(preimage) = pay root · k = "+i,
        privacy:"The buyer and worker keep the preimage private."},
      refs:{run:root,statement:ref.statement}});
  }
}

export function Compute(props:PlateProps) {
  const id = () => ids(props.bundle,props.proof);
  const log = () => id().tx+"/buyer-log";
  const initial=location.hash.split("/").at(-1);
  const selectedMatrix=Number(props.selected.match(/\/buyer-log\/matrix\/(\d+)$/)?.[1]);
  const [chosen,chooseIndex] = createSignal<number|undefined>(initial==="simd"?0:
    selectedMatrix>=1&&selectedMatrix<=96?selectedMatrix-1:undefined);
  const [detail,setDetail] = createSignal(initial==="simd"?"CPU · SIMD":initial==="gpu"?"WebGPU checks":"Row path");
  const changeMode=(next:string)=>{
    setDetail(next);
    if(next==="CPU · SIMD")chooseIndex(0);
    const root="#image/inference";
    const hash=next==="CPU · SIMD"?root+"/simd":next==="WebGPU checks"?root+"/gpu":root;
    if(location.hash!==hash) history.replaceState(null,"",hash);
  };
  const count = createMemo(()=>Math.floor(192*clip((props.progress-tickAt(0))/(tickAt(8)-tickAt(0)))+1e-6));
  const current=createMemo(()=>chosen()??Math.max(0,count()-1)%96);
  const layer=()=>Math.floor(current()/4),matrix=()=>current()%4;
  const ticks = createMemo(()=>Math.floor(count()/24));
  const rows = () => props.proof.archive?.rows;
  const price = () => rows()?.reduce((n,r)=>n+r.fee,0);
  const statement = createMemo(()=>statementLayout(props.proof.words));
  const selectedWord = createMemo(()=>{
    if(props.selected===id().statement) return Math.floor(props.offset/8);
    if(props.selected===id().proof && props.offset>=46 && props.offset<306) return Math.floor((props.offset-46)/10);
    return -1;
  });

  function showLog() { registerRunItem(id(),log()); }
  function inspect() {
    const key=log()+"/matrix/"+(current()+1);
    registerRunItem(id(),key);
    props.select(key);
  }
  function choose(l:number,m:number) {
    if(detail()==="CPU · SIMD" && (l||m))changeMode("Row path");
    chooseIndex(4*l+m);
  }
  function tick(i:number) {
    props.seek(tickAt(i));
    const key=log()+"/tick/"+i;
    registerRunItem(id(),key);
    props.select(key);
  }
  const panel = () => shape(layer(),matrix());
  let scope!:HTMLDivElement;
  // The inspector may share the viewport. Measure the full-width mode
  // strip so changing the diagram itself never changes the breakpoint.
  const [panelWidth,setPanelWidth]=createSignal(window.innerWidth);
  const narrow=()=>panelWidth()<790;
  onMount(()=>{
    const measure=()=>setPanelWidth(scope.clientWidth);
    const observer=new ResizeObserver(measure);
    observer.observe(scope);
    onCleanup(()=>observer.disconnect());
    measure();
    if(initial==="simd"||initial==="gpu") requestAnimationFrame(()=>scope?.scrollIntoView({block:"start"}));
  });
  return <>
    <LayerRack narrow={panelWidth()<560} layer={layer()} matrix={matrix()} progress={props.progress} shapes={range(4).map(i=>shape(layer(),i))}
      choose={choose} attention={attention} model={()=>{showLog();props.select(log()+"/model");}} inspect={inspect}/>
    <div class="lr-scope" ref={scope}>
      <strong>Inside one projection</strong>
      <div>
        <Show when={chosen()!==undefined}><button onClick={()=>{chooseIndex(undefined);if(detail()==="CPU · SIMD")changeMode("Row path")}}>Follow playback</button></Show>
        <For each={["Row path","CPU · SIMD","WebGPU checks"]}>{mode=>
          <button aria-pressed={detail()===mode} onClick={()=>changeMode(mode)}>{mode}</button>
        }</For>
      </div>
    </div>
    <Show when={detail()==="Row path"}>
      <Query narrow={narrow()} layer={layer()} matrix={matrix()} progress={props.progress} inspect={inspect}/>
    </Show>
    <Show when={detail()==="CPU · SIMD"}><CpuTile/></Show>
    <Show when={detail()==="WebGPU checks"}>
      <WebGpuPlate layer={layer()} matrix={matrix()} shape={panel()}/>
    </Show>
    <Show when={!narrow()} fallback={
      <section class="lr-report" aria-label="PayWord voucher schedule and settlement fields">
        <div class="lr-report-head">
          <button onClick={()=>{showLog();props.select(log());}} aria-label="Open the buyer’s run report">Run report ↗</button>
          <svg width="97" height="24" class="im-art"><CodeRef x={48} y={12} topic="payword"/></svg>
        </div>
        <h3>2 assisted tokens · 139.76 s</h3>
        <a href={runReport} target="_blank" rel="noopener noreferrer">Deposit through replay, with prepared sketches ↗</a>
        <div class="lr-counter">
          <span><b>{count()} / 192</b> checked</span>
          <span><b>{ticks()} / 8</b> ticks</span>
        </div>
        <strong>Reconstructed voucher schedule</strong>
        <For each={[0,4]}>{base=>
          <div class="lr-token">
            <strong>Token {base?2:1}</strong> · {base?"Fresh key, same decoder":"24 layers × 4 projections"}
            <div class="lr-keys">
              <For each={range(4)}>{j=>{
                const i=base+j, n=i+1, done=()=>ticks()>=n;
                return <button onClick={()=>tick(n)} classList={{"lr-done":done()}}
                  aria-label={`Jump to tick ${n}, ${24*n} projections checked`}
                  aria-current={count()===24*n?"step":undefined}>
                  <svg width="100%" viewBox="0 0 96 26" aria-hidden="true">
                    <rect x="0" y="0" width={Math.max(0,Math.min(24,count()-24*i))*4} height="26" fill={green} opacity=".24"/>
                    <path stroke-width="2.5" stroke={done()?green:muted} d={range(24).map(k=>`M${2+k*4} 24v-${k%4===3?22:16}`).join("")}/>
                  </svg>
                  Tick {n}
                </button>;
              }}</For>
            </div>
          </div>
        }</For>
        <p>Every 24 checks, the buyer issues a 108 B voucher for one more lamport. Before ticks 4 and 8, the buyer replays and saves the token locally.</p>
        <p>The worker collects once with the last cumulative voucher.</p>
        <div class="lr-report-head">
          <a href={"#activity/"+deposit}>8 lamports reserved ↗</a><a href="#buy">Open buyer ↗</a>
        </div>
        <div class="lr-settlement">
          <button onClick={()=>props.select(id().tx)} aria-label="Inspect the PayWord close">
            Devnet · PayWord ↗<br/>Slot {fmt(props.bundle.data.transaction.slot)}
          </button>
          <button onClick={()=>props.select(id().stage)} aria-label="Inspect sponsor costs across the proof stage">
            {rows()?`Sponsor · ${rows()!.length} transactions · ${fmt(price()!)} lamports in fees ↗`:"Inspect the proof stage ↗"}
          </button>
        </div>
        <h3>26 public words</h3>
        <p>Each key shows the first two bytes. Tick count, price and model execution stay outside the public inputs.</p>
        <div class="lr-words">
          <For each={statement()}>{(field,index)=>{
            const words=(field.end-field.start)/8;
            return <div style={{"--lr-ink":colors[index()]}} classList={{"lr-single":words===1}}>
              <strong>{field.label}</strong>
              <div class="lr-keys">
                <For each={range(words)}>{j=>{
                  const at=field.start+j*8;
                  return <button onClick={()=>props.select(id().statement,at)}
                    aria-label={`Inspect ${field.label}, word ${at/8}, bytes ${at}–${at+7}`}
                    aria-pressed={selectedWord()===at/8}>
                    {bytesToHex(props.proof.words.subarray(at,at+2))}
                  </button>;
                }}</For>
              </div>
            </div>;
          }}</For>
        </div>
        <button onClick={()=>props.select(id().proof,46)} aria-label="Inspect the 26 indexed public words in the proof">SLAB [46, 306) ↗</button>
      </section>
    }>
    <div class="lr-route-scroll">
    <svg width="100%" viewBox="0 545 960 303" class="im-art im-compute" fill={fg} role="group" aria-label="PayWord voucher schedule and settlement fields">
    <g {...button("Open the buyer’s run report",()=>{showLog();props.select(log());})}>
      <text x="18" y="571" class="im-label" fill={cyan}>RUN REPORT ↗</text>
      <text x="144" y="571" class="im-title">2 assisted tokens · 139.76 s</text>
    </g>
    <a href={runReport} target="_blank" rel="noopener noreferrer">
      <text x="410" y="571" class="im-sub">Deposit through replay, with prepared sketches ↗</text>
    </a>
    <CodeRef x={888} y={566} topic="payword"/>
    <text x="18" y="602" class="im-label" fill={green}>CHECKED</text>
    <text x="18" y="629" class="im-title">{count()} / 192</text>
    <text x="18" y="650" class="im-label" fill={orange}>{ticks()} / 8 TICKS</text>
    <g class="im-label" text-anchor="middle" fill={muted}>
      <text x="335" y="599">TOKEN 1 · 24 LAYERS × 4 PROJECTIONS</text>
      <text x="742" y="599">TOKEN 2 · FRESH KEY, SAME DECODER</text>
    </g>
    <For each={range(8)}>{i=>{
      const x=140+i*100+(i>=4?10:0);
      const done=()=>ticks()>i;
      const bars=range(24).map(j=>`M${x+2+j*3.8} 628v-${j%4===3?21:15}`).join("");
      return <g {...button(`Jump to tick ${i+1}, ${24*(i+1)} projections checked`,()=>tick(i+1))}>
        <title>{(i+1)*24} checked · {i+1} cumulative lamport{i?"s":""}{i%4===3?" · replay complete":""}</title>
        <rect x={x-2} y="604" width="98" height="51" fill="transparent"/>
        <rect x={x} y="607" width={Math.max(0,Math.min(24,count()-24*i))*3.8} height="23" fill={green} opacity=".24"/>
        <path d={bars} stroke={done()?green:muted} stroke-width="2.25"/>
        <path d={`M${x} 631h92`} stroke={done()?orange:rule}/>
        <text x={x+46} y="650" class="im-label" fill={done()?orange:muted} text-anchor="middle">tick {i+1}{i%4===3?" *":""}</text>
      </g>;
    }}</For>
    <text x="18" y="677">24 checks → 108 B voucher · 1 lamport per tick</text>
    <text x="942" y="677" text-anchor="end" class="im-sub">* Replay and save the token locally before releasing ticks 4 and 8.</text>
    <a href={"#activity/"+deposit}><text x="18" y="700" fill={cyan}>8 lamports reserved ↗</text></a>
    <text x="205" y="700" class="im-sub">The last voucher covers all eight ticks. The worker collects once.</text>
    <a href="#buy"><text x="942" y="700" text-anchor="end" fill={cyan}>Open buyer ↗</text></a>
    <path d="M18 715H942" stroke={rule}/>
    <g {...button("Inspect the PayWord close",()=>props.select(id().tx))}>
      <text x="18" y="740" class="im-label" fill={green}>DEVNET · PAYWORD ↗</text>
      <text x="206" y="740" class="im-label">slot {fmt(props.bundle.data.transaction.slot)}</text>
    </g>
    <g {...button("Inspect sponsor costs across the proof stage",()=>props.select(id().stage))}>
      <text x="942" y="740" text-anchor="end" class="im-label" fill={orange}>
        {rows()? `Sponsor · ${rows()!.length} transactions · ${fmt(price()!)} lamports in fees ↗`:"Inspect the proof stage ↗"}</text>
    </g>
    <For each={statement()}>{(field,index)=>{
      const i=index(), x=24+field.start*4+(i>=6?40:0)+(i>=7?40:0);
      const words=(field.end-field.start)/8, step=words===1?72:32, width=step*words;
      const start=field.start/8;
      const show=(j:number)=>props.select(id().statement,field.start+j*8);
      return <g {...button("Inspect "+field.label+" in the public statement",()=>show(0))}>
        <title>{field.label} · bytes {field.start}–{field.end-1} · {field.detail}</title>
        <text x={x+width/2} y="770" text-anchor="middle" fill={colors[i]}>{fields[i]}</text>
        <For each={range(words)}>{j=>
          <g onClick={e=>{e.stopPropagation();show(j);}}>
            <rect x={x+j*step+1} y="778" width={step-3} height="24" stroke={colors[i]} fill={colors[i]}
              fill-opacity={selectedWord()===start+j?".45":props.progress>=.9?".17":".06"}/>
            <text x={x+j*step+step/2-1} y="795" class="im-label" text-anchor="middle">
              {bytesToHex(props.proof.words.subarray(field.start+j*8,field.start+j*8+2))}</text>
          </g>
        }</For>
      </g>;
    }}</For>
    <text x="18" y="830" class="im-sub">First two bytes of each public word. Tick count, price and model execution stay outside the public inputs.</text>
    <g {...button("Inspect the 26 indexed public words in the proof",()=>props.select(id().proof,46))}>
      <text x="942" y="830" text-anchor="end" class="im-label" fill={green}>SLAB [46, 306) ↗</text>
    </g>
  </svg></div>
    </Show>
  </>;
}
