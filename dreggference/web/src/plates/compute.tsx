import { createMemo, createSignal, For, Show } from "solid-js";
import { bytesToHex, hexToBytes } from "../encoding";
import { modelSize } from "../buyer/model-loader";
import { offerObject } from "../image";
import pins from "../flows/service-pins.json";
import { statementLayout } from "../proof-layout";
import { CodeRef } from "./code-ref";
import { ids, type PlateProps } from "./types";

const cyan = "var(--im-cyan)", violet = "var(--im-violet)", orange = "var(--im-orange)";
const fg = "var(--im-fg)", muted = "var(--im-muted)", green = "var(--im-green)";
const rule = "var(--im-rule)", pane = "var(--im-pane)";
const range = (count:number) => Array.from({length:count}, (_,i)=>i);
const fmt = (n:number) => n.toLocaleString("en-US");
const pair = (n:number) => String(n).padStart(2,"0");
const clip = (p:number) => Math.max(0,Math.min(1,p));
const attention = (i:number) => i%4 === 3;

// BonsaiConfig::bonsai_2b + BonsaiLayerWeights::push_weights_into. Fused
// widths include the mixer's gate (GQA doubles Q), then both MLP branches.
const projections = [
  {x:152,w:110,h:36,k:2048,n:8192,name:"Q | K | V | gate"},
  {x:375,w:40,h:36,k:2048,n:2048,name:"Mix out"},
  {x:591,w:144,h:36,k:2048,n:12288,name:"Gate | up"},
  {x:834,w:40,h:66,k:6144,n:2048,name:"Down"},
];
const shape = (layer:number,i:number) => {
  const p = projections[i]!;
  return i===0 && attention(layer) ? {...p,w:80,n:5120,name:"(Q, gate) | K | V"} : p;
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

function Op(p:{x:number;y:number;symbol:string}) {
  return <g transform={`translate(${p.x} ${p.y})`}>
    <circle r="11" fill={pane} stroke={cyan}/>
    <text text-anchor="middle" y="5" fill={cyan}>{p.symbol}</text>
  </g>;
}

function Decoder(p:{layer:number;matrix:number;checked:number;model:()=>void;choose:(layer:number,matrix:number)=>void}) {
  const mixer = () => attention(p.layer) ? "Grouped-query attention" : "Gated DeltaNet";
  const key = (e:KeyboardEvent) => {
    const n = e.key==="Home"?0:e.key==="End"?23:e.key==="ArrowLeft"||e.key==="ArrowDown"?p.layer-1:
      e.key==="ArrowRight"||e.key==="ArrowUp"?p.layer+1:undefined;
    if(n!==undefined){ e.preventDefault(); p.choose(Math.min(23,Math.max(0,n)),p.matrix); }
  };
  return <>
    <text x="18" y="24" class="im-label" fill={cyan}>BUYER · PRIVATE DECODER</text>
    <g {...button("Inspect the public model and its SHA-256 pin",p.model)}>
      <text x="217" y="24" class="im-title">{pins.model} ↗</text>
      <title>PTQ1_0 · {fmt(modelSize)} bytes · inspect the model pin</title>
    </g>
    <text x="477" y="24" class="im-label" fill={cyan}>18 GDN</text>
    <text x="557" y="24" class="im-label" fill={violet}>6 GQA</text>
    <text x="745" y="24" text-anchor="end" class="im-sub">Select a layer</text>
    <CodeRef x={888} y={19} topic="compute"/>
    <text x="18" y="60" class="im-title">Private prompt</text>
    <text x="18" y="82" class="im-sub">Prefill locally</text>
    <text x="18" y="101" class="im-sub">Pick the first token</text>
    <g stroke={muted} fill="none">
      <path d="M150 69H194m-6 -4l6 4 -6 4M755 69H792m-6 -4l6 4 -6 4"/>
    </g>
    <g role="slider" tabindex="0" aria-label="Bonsai layer" aria-valuemin="1" aria-valuemax="24"
      aria-valuenow={p.layer+1} aria-valuetext={`Layer ${p.layer+1}, ${mixer()}`} onKeyDown={key} cursor="pointer">
      <For each={range(24)}>{i=>{
        const x = 202 + i*23;
        const ink = attention(i)?violet:cyan;
        const here = () => p.layer===i;
        return <g onClick={()=>p.choose(i,p.matrix)}>
          <title>Layer {i+1} · {attention(i)?"Grouped-query attention":"Gated DeltaNet"}</title>
          <rect x={x-3} y={37} width={23} height={79} fill="transparent"/>
          <Tensor x={x} y={48} w={13} h={44} cols={1} rows={4} ink={ink} d={4} hot={here()}/>
          <text x={x+8} y={110} text-anchor="middle" class="im-label" fill={here()?fg:muted}>{pair(i+1)}</text>
        </g>;
      }}</For>
      <path d="M0 0h16l-8 6Z" transform={`translate(${202+p.layer*23} 115)`} fill={orange}/>
    </g>
    <Show when={p.checked>0}>
      <path d={`M202 38h${((p.checked-1)%96+1)*5.75}`} fill="none" stroke={green} stroke-width="2"/>
    </Show>
    <text x="806" y="60" class="im-title">Local head</text>
    <text x="806" y="82" class="im-sub">248,320 logits</text>
    <text x="806" y="101" class="im-sub">Pick the next token</text>
    <path d="M18 128H942M18 302H942" stroke={rule}/>
    <text x="18" y="151" class="im-label" fill={cyan}>LAYER {pair(p.layer+1)} / 24</text>
    <text x="160" y="151" class="im-title">{mixer()}</text>
    <text x="449" y="151" class="im-sub">N = RMSNorm</text>
    <text x="942" y="151" class="im-sub" text-anchor="end">Select a matrix to follow one encrypted row ↓</text>

    {/* Two local residual branches and the four remote linear maps. */}
    <g fill="none" stroke={muted} stroke-width="1.25" stroke-linejoin="round">
      <path d="M29 215H257M300 215H355M399 215H518M667 215H686M786 215H814M855 215H929"/>
      <path d="M35 215V174H440V204m-4 -6l4 6 4 -6M457 215V174H891V204m-4 -6l4 6 4 -6"/>
      <path d={`M${attention(p.layer)?107:92} 211l5 4 -5 4M349 211l5 4 -5 4M513 211l5 4 -5 4M808 211l5 4 -5 4M923 211l6 4 -6 4`}/>
      <path d="M686 215V199H704m43 0H775V204M686 215V232H775V226"/>
    </g>
    <g fill={cyan}><circle cx={35} cy={215} r="2.6"/><circle cx={457} cy={215} r="2.6"/></g>
    <g fill={fg} text-anchor="middle"><text x="18" y="220">h</text><text x="940" y="220">h′</text>
      <text x="726" y="203">SiLU</text></g>
    <Op x={62} y={215} symbol="N"/><Op x={440} y={215} symbol="+"/>
    <Op x={486} y={215} symbol="N"/><Op x={775} y={215} symbol="×"/><Op x={891} y={215} symbol="+"/>
    <g transform="translate(278 215)" fill="none" stroke={cyan} stroke-width="1.3">
      <path d="M-22 0a22 22 0 1 1 44 0a22 22 0 0 1 -44 0M6 -27l-6 5 6 5"/>
      <text text-anchor="middle" y="4" stroke="none" fill={cyan} class="im-label">{attention(p.layer)?"GQA":"GDN"}</text>
    </g>
    <g text-anchor="middle" class="im-sub">
      <text x="278" y="265">{attention(p.layer)?"KV cache":"Local state"}</text>
      <text x="727" y="265">SwiGLU</text>
    </g>
    <For each={range(4)}>{i=>{
      const proj = () => shape(p.layer,i);
      const here = () => p.matrix===i;
      const x = projections[i]!.x;
      return <g {...button(`Inspect matrix ${i+1}`,()=>p.choose(p.layer,i))} aria-pressed={here()}>
        <rect x={x-55} y="178" width="110" height="122" fill="transparent"/>
        <rect x={x-proj().w/2} y={215-proj().h/2} width={proj().w} height={proj().h} fill={pane}/>
        <Tensor x={x-proj().w/2} y={215-proj().h/2} w={proj().w} h={proj().h}
          cols={Math.round(proj().w/10)} rows={Math.round(proj().h/9)} ink={here()?orange:violet} hot={here()}/>
        <text text-anchor="middle" x={x} y="265" fill={here()?orange:fg}>{proj().name}</text>
        <text text-anchor="middle" x={x} y="285" class="im-label" fill={here()?orange:muted}>{proj().k} × {proj().n}</text>
      </g>;
    }}</For>
    <path d={`M${projections[p.matrix]!.x-42} 293h84m-48 0l6 6 6 -6`} fill="none" stroke={orange} stroke-width="1.7"/>
  </>;
}

// Detail of a representative query. The moving column is a schematic
// sweep over output bands, never a sample of a buyer's private values.
function Query(p:{layer:number;matrix:number;progress:number;inspect:()=>void}) {
  const dims = createMemo(()=>shape(p.layer,p.matrix));
  const band = createMemo(()=>Math.floor(15*clip((p.progress-.08)/.17)));
  const selected = () => p.layer*4+p.matrix+1;
  const [pin,setPin] = createSignal<number>();
  const col = () => pin()??band();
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
  const query = () => clip((p.progress-.01)/.07);
  const reply = () => clip((p.progress-.25)/.08);
  return <>
    <path d="M366 302V545" stroke={rule} stroke-dasharray="4 5"/>
    <text x="18" y="327" class="im-label" fill={cyan}>BUYER · SINGLE ROW</text>
    <text x="345" y="327" text-anchor="end" class="im-label" fill={muted}>R1</text>
    <text x="389" y="327" class="im-label" fill={orange}>VULKAN WORKER</text>
    <g {...button("Inspect the selected projection",p.inspect)}>
      <text x="531" y="327" class="im-title" fill={orange}>Projection {pair(selected())} / 96 ↗</text>
    </g>
    <CodeRef topic="encrypted" x={888} y={322}/>
    <path d="M84 382H113M173 382H255M323 382H400m-7 -5 7 5 -7 5" fill="none" stroke={cyan} stroke-width="1.35"/>
    <text x="52" y="355" text-anchor="middle" class="im-label">x</text>
    <Tensor x={19} y={376} w={65} h={12} cols={8} rows={1} ink={cyan} d={3}/>
    <g stroke={cyan} stroke-opacity=".85" stroke-width=".9" fill="none" transform="translate(113 366)">
      <For each={range(8)}>{r=>
        <path d={`M0 ${r*4.5}h60M0 ${r*4.5}L20 ${(r^1)*4.5}M20 ${r*4.5}L40 ${(r^2)*4.5}M40 ${r*4.5}L60 ${(r^4)*4.5}`}/>
      }</For>
    </g>
    <text x="143" y="355" text-anchor="middle" class="im-label">H₅₁₂</text>
    <text x="260" y="355" text-anchor="middle" class="im-label">10-bit → encrypt</text>
    <path d="M211 368l14 14 -14 14 -14 -14Z" fill={pane} stroke={cyan}/>
    <text text-anchor="middle" x="211" y="386" class="im-label" fill={cyan}>Q</text>
    <Tensor x={255} y={376} w={68} h={12} cols={8} rows={1} ink={violet} d={3}/>
    <text x="18" y="416" class="im-sub">Rotate {fmt(dims().k)} inputs in blocks of 512.</text>
    <Show when={p.progress>0 && p.progress<.085}>
      <circle cx={30+365*query()} cy="382" r="4" fill={orange}/>
    </Show>

    <g class="im-label" text-anchor="middle" fill={muted}>
      <text x="431" y="358">B</text><text x="589" y="350" fill={orange}>W · {dims().k} × {dims().n}</text>
      <text x="741" y="358">M</text><text x="875" y="358">b*</text>
    </g>
    <Tensor x={400} y={376} w={62} h={12} ink={violet} cols={8} rows={1} d={3}/>
    <Tensor x={525} y={361} w={128} h={64} ink={orange} cols={16} rows={8} d={5}/>
    <Tensor x={711} y={376} w={60} h={12} ink={violet} cols={8} rows={1} d={3}/>
    <Tensor x={826} y={376} w={96} h={12} ink={green} cols={16} rows={1} d={3}/>
    <g fill={fg} text-anchor="middle" class="im-title">
      <text x="493" y="387">×</text><text x="684" y="387">+</text><text x="798" y="387">=</text>
    </g>
    <rect x={525+8*col()} y="361" width="8" height="64" fill={orange} opacity=".82"/>
    <rect x={826+6*col()} y="376" width="6" height="12" fill={green}/>
    <path d={`M${529+8*col()} 426Q${653+col()*3} 451 ${829+6*col()} 389`}
      fill="none" stroke={green} stroke-dasharray="3 3" opacity=".85"/>
    <rect x="525" y="361" width="128" height="64" fill="transparent" role="slider" tabindex="0"
      aria-label="Highlight an output band" aria-valuemin="1" aria-valuemax="16" aria-valuenow={col()+1}
      cursor="crosshair" onMouseMove={pick} onClick={pick} onKeyDown={keys} onMouseLeave={()=>setPin()}>
      <title>Trace a column band from the weights to the encrypted answer</title>
    </rect>
    <text x="426" y="452" class="im-title">b*ⱼ = ∑ᵢ Bᵢ Wᵢⱼ + Mⱼ    (mod q)</text>
    <text x="917" y="452" text-anchor="end" class="im-label" fill={green}>
      j ∈ [{dims().n*col()/16}, {dims().n*(col()+1)/16})</text>
    <path d="M925 382H938V472H346m7 -5 -7 5 7 5" fill="none" stroke={green} stroke-width="1.35"/>
    <Show when={p.progress>.25 && p.progress<.34}>
      <circle cx={938-592*clip((reply()-.13)/.87)} cy={382+90*clip(reply()/.13)} r="4" fill={green}/>
    </Show>
    <text x="18" y="447" class="im-label" fill={green}>SIGNED ANSWER · Ed448 + ML-DSA-44</text>
    <text x="18" y="475" class="im-title">⟨ρ, b*⟩ ≟ ⟨Wρ, B⟩ + ⟨c, K⟩   (mod q)</text>
    <text x="18" y="501" class="im-sub">Check both private probes before decryption.</text>
    <text x="18" y="525" fill={p.progress>=.33?green:fg}>Decrypt → rescale {fmt(dims().n)} outputs locally</text>
    <text x="389" y="501" class="im-sub">Each token gets a fresh key upload K. The worker stages the mask M = H′K.</text>
    <text x="389" y="525" class="im-sub">For each probe ρ the buyer stores Wρ and c = (H′)ᵀρ. All residues are 58 bits.</text>
    <path d="M18 545H942" stroke={rule}/>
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

export function Compute(props:PlateProps) {
  const id = () => ids(props.bundle,props.proof);
  const log = () => id().tx+"/buyer-log";
  const [layer,setLayer] = createSignal(0), [matrix,setMatrix] = createSignal(0);
  const count = createMemo(()=>Math.floor(192*clip((props.progress-tickAt(0))/(tickAt(8)-tickAt(0)))+1e-6));
  const ticks = createMemo(()=>Math.floor(count()/24));
  const rows = () => props.proof.archive?.rows;
  const price = () => rows()?.reduce((n,r)=>n+r.fee,0);
  const statement = createMemo(()=>statementLayout(props.proof.words));
  const selectedWord = createMemo(()=>{
    if(props.selected===id().statement) return Math.floor(props.offset/8);
    if(props.selected===id().proof && props.offset>=46 && props.offset<306) return Math.floor((props.offset-46)/10);
    return -1;
  });

  function showLog() {
    const model = log()+"/model";
    const parameters = range(24).reduce((sum,layer)=>sum+projections.reduce((n,_,i)=>{
      const s=shape(layer,i);
      return n+s.k*s.n;
    },0),0);
    offerObject({id:model,kind:"Model",title:pins.model+" · PTQ1_0",source:"Public model pin · service-pins.json",
      bytes:hexToBytes(pins.model_sha256,32),fields:{"GGUF bytes":modelSize,"SHA-256":pins.model_sha256,
        "Gated DeltaNet layers":18,"Grouped-query attention layers":6,"trunk matrices":96,
        "integer weights in the trunk projections":parameters,"hidden width":2048,"MLP width":6144,
        "local vocabulary":248320},refs:{run:log()}});
    offerObject({id:log(),kind:"Run report",title:"Two assisted tokens",source:runSource,state:"archived",
      fields:{model:pins.model,"GGUF SHA-256":pins.model_sha256,"elapsed seconds":139.76,
        timing:"Prepared sketches · deposit through delivery and local replay",tokens:2,
        "encrypted projections":192,"checks per voucher":24,"cumulative vouchers":8,
        "Devnet lamports per tick":1,"worker revenue (lamports)":8,reservation:deposit,
        evidence:"The public settlement proves the channel claim. The buyer measured the computation separately."},
      refs:{model,collection:id().tx,statement:id().statement,worker:id().output(0)}});
  }
  function inspect() {
    showLog();
    const s=shape(layer(),matrix()), i=layer()*4+matrix()+1, key=log()+"/matrix/"+i;
    offerObject({id:key,kind:"Projection",title:s.name+" · "+s.k+" × "+s.n,
      source:"BonsaiConfig::bonsai_2b · DpwPackedGpuClient · PackedDirectStreamSketch",
      fields:{layer:layer()+1,"matrix per token":i,mixer:attention(layer())?"Grouped-query attention":"Gated DeltaNet",
        "integer weights":s.k*s.n,"input row":s.k,"output row":s.n,"quantization":"absmax 10 bits · ColMaxNorm7",
        q:"288230373735792641",equation:"b* = BW + H′K (mod q)",
        authorization:"Ed448 worker receipt + Ed448 and ML-DSA-44 stream receipt",
        "private check":"Two probes ρ with adjoints Wρ and (H′)ᵀρ before decryption",
        values:"The diagram shows the model geometry. The buyer retains the actual activations."},refs:{run:log()}});
    props.select(key);
  }
  function choose(l:number,m:number) {
    setLayer(l);setMatrix(m);
  }
  function tick(i:number) {
    props.seek(tickAt(i)); showLog();
    const key = log()+"/tick/"+i;
    offerObject({id:key,kind:"PayWord",title:"Cumulative voucher "+i+" of 8",source:"Reconstructed schedule · "+runSource,
      fields:{"projections checked":24*i,"tokens replayed and saved":Math.floor(i/4),
        "cumulative lamports":i,"tick frame":"DTIK0001 · 108 bytes","hash chain":"Hᵏ(preimage) = pay root · k = "+i,
        privacy:"The buyer and worker keep the preimage private."},
      refs:{run:log(),statement:id().statement}});
    props.select(key);
  }
  return <svg width="100%" viewBox="0 0 960 848" class="im-art im-compute" fill={fg} role="group" aria-label="Encrypted Bonsai inference and the PayWord close">
    <title>Two assisted tokens · 192 encrypted projections · one PayWord settlement</title>
    <desc>Choose a layer and one of its four weight matrices. Follow the encrypted row to the worker and back to the two private checks. Select a cumulative voucher or inspect a settlement field.</desc>
    <Decoder layer={layer()} matrix={matrix()} checked={count()} choose={choose} model={()=>{showLog();props.select(log()+"/model");}}/>
    <Query layer={layer()} matrix={matrix()} progress={props.progress} inspect={inspect}/>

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
  </svg>;
}
