import { For, Show, createUniqueId, type JSX } from "solid-js";
import { CodeRef } from "./code-ref";

type Matrix = { k: number; n: number; name: string };
type RackProps = {
  layer:number; matrix:number; progress:number; shapes:Matrix[]; narrow:boolean;
  attention:(index:number)=>boolean;
  choose:(layer:number, matrix:number)=>void;
  model:()=>void; inspect:()=>void;
};
const indices=(n:number)=>Array.from({length:n},(_,k)=>k);
const two=(n:number)=>String(n).padStart(2,"0");
const fmt=(n:number)=>n.toLocaleString("en-US");
const deg=(i:number)=>15*i-82.5;
const xy=(i:number,r:number)=>{
  const t=deg(i)*Math.PI/180;
  return [160+Math.cos(t)*r,160+Math.sin(t)*r];
};
const metal="var(--lr-metal)", cream="var(--lr-cream)";
const green="var(--lr-green)", aqua="var(--lr-sky)", amber="var(--lr-amber)";
function selector(name:string,fn:()=>void):JSX.GSVGAttributes<SVGGElement> {
  return {role:"button",tabindex:0,"aria-label":name,cursor:"pointer",onClick:fn,
    onKeyDown:(e)=>{if(e.key===" "||e.key==="Enter"){e.preventDefault();fn();}}};
}

function Wheel(p:RackProps) {
  const id=createUniqueId();
  const handle=(e:PointerEvent & {currentTarget:SVGGElement})=>{
    const rect=e.currentTarget.ownerSVGElement!.getBoundingClientRect();
    const x=e.clientX-rect.left-rect.width/2,y=e.clientY-rect.top-rect.height/2;
    if(Math.hypot(x,y)>rect.width*.14){
      const theta=Math.atan2(y,x)*180/Math.PI+90;
      p.choose(Math.floor((theta+360)/15)%24,p.matrix);
    }
  };
  return <svg viewBox="0 0 320 320" class="lr-wheel" role="group" aria-label="Trunk selector">
    <defs>
      <radialGradient id={id+"head"} cx=".33" cy=".19" r=".85">
        <stop stop-color="#399fd7"/><stop offset=".64" stop-color="#0967a5"/><stop offset=".95" stop-color="#124776"/><stop offset="1" stop-color="#4098bb"/>
      </radialGradient>
      <linearGradient id={id+"rim"} x1="0" y1="0" x2=".6" y2="1">
        <stop stop-color="#fffbe4"/><stop offset=".36" stop-color="#a5977d"/><stop offset=".66" stop-color="#f7f0cd"/><stop offset="1" stop-color="#8f785a"/>
      </linearGradient>
    </defs>
    <g role="slider" tabindex="0" aria-label="Bonsai layer" aria-valuemin="1" aria-valuemax="24"
      aria-valuenow={p.layer+1} aria-valuetext={`Layer ${p.layer+1}, ${p.attention(p.layer)?"Grouped-query attention":"Gated DeltaNet"}`}
      onKeyDown={e=>{
        const a=({Home:0,End:23,ArrowLeft:-1,ArrowRight:1,ArrowUp:1,ArrowDown:-1} as Record<string,number>)[e.key];
        if(a!==undefined){e.preventDefault();p.choose(Math.abs(a)===1?(p.layer+24+a)%24:a,p.matrix);}
      }}
      onPointerDown={e=>{if(e.button===0 && e.isPrimary){e.currentTarget.setPointerCapture(e.pointerId);handle(e)}}}
      onPointerMove={e=>{if(e.currentTarget.hasPointerCapture(e.pointerId))handle(e)}}
      class="lr-wheel-hit">
      <circle cx="160" cy="160" r="154" fill="transparent" stroke="var(--lr-rule)" stroke-width=".9"/>
      <circle cx="160" cy="160" r="97" stroke="var(--lr-rule)" fill="none"/>
      <circle cx="160" cy="160" r="82" stroke="var(--lr-rule)" stroke-dasharray="1 3" fill="none"/>
      <For each={indices(24)}>{i=>{
        const angle=deg(i);
        const label=xy(i,139),station=xy(i,114);
        const active=()=>p.layer===i;
        const ink=p.attention(i)?"#ea7840":"#1784bd";
        return <g onClick={e=>{if(!e.detail)p.choose(i,p.matrix)}}>
          <title>Layer {i+1} · {p.attention(i)?"Grouped-query attention":"Gated DeltaNet"} · projections {i*4+1}–{i*4+4}</title>
          <g transform={`rotate(${angle} 160 160)`}>
            <path d="M232 160 C245 160 245 154 253 154 Q261 154 262 159 T274 160" fill="none"
              stroke={active()?"var(--tangerine)":"var(--lr-rule)"} stroke-width={active()?2:1}/>
            <path d="M241 160h4m9 0h5" stroke="var(--engrave)"/>
            <path d="M305 160h8" stroke={active()?"var(--tangerine)":"var(--lr-rule)"}/>
          </g>
          <g transform={`translate(${station.join(" ")})`}>
            <circle r="10.5" cy="1.6" fill="#081729aa"/>
            <circle r="10" fill={`url(#${id}rim)`}/>
            <circle r="8.5" fill="#0e2335"/>
            <circle r="6.5" fill={ink}/>
            <circle r="4.5" fill={active()?"#fffadb":"#192331"} classList={{"lr-glow":active()}}/>
            <circle cx="-3" cy="-3.5" r="1.3" fill="white" opacity=".73"/>
          </g>
          <text x={label[0]} y={label[1]!+4.5} text-anchor="middle" fill={active()?"var(--tangerine)":"currentColor"}
            font-weight={active()?800:500} font-size="14">{two(i+1)}</text>
        </g>;
      }}</For>
      <circle cx="160" cy="165" r="71" fill="#011729" opacity=".3"/>
      <circle cx="160" cy="160" r="71.5" fill="#07192a" stroke={`url(#${id}rim)`} stroke-width="3.5"/>
      <circle cx="160" cy="160" r="65" fill="none" stroke="#405872" stroke-width="10" stroke-dasharray="1.7 3.405"/>
      <circle cx="160" cy="160" r="58" fill={`url(#${id}head)`}/>
      <circle cx="160" cy="160" r="43" stroke="#5badd3" stroke-width=".8" fill="#082337"/>
      <g transform={`rotate(${deg(p.layer)} 160 160)`}>
        <path d="M208 160H228" stroke="#fff7d9" stroke-width="4.2" stroke-linecap="round"/>
        <path d="M236 155L248 160L236 165Z" fill="var(--tangerine)"/>
      </g>
      <g text-anchor="middle" pointer-events="none">
        <text x="160" y="145" font-size="10" letter-spacing="1.4" fill="#a4c8d5">LAYER</text>
        <text x="160" y="174" font-size="30" font-weight="700" fill="#ffdb8c">{two(p.layer+1)}</text>
        <text x="160" y="190" font-size="12" fill="#d9f5f8">{p.attention(p.layer)?"GQA":"GDN"}</text>
      </g>
    </g>
  </svg>;
}

function SignalBoard(p:RackProps) {
  const id=createUniqueId();
  const gqa=()=>p.attention(p.layer);
  const socket=(x:number,y:number,txt:string,sz=13)=><g transform={`translate(${x} ${y})`}>
    <circle cy="2" r={sz} fill="#001622" />
    <circle r={sz} fill="#0c3048" stroke={metal} stroke-width="1.5"/>
    <text text-anchor="middle" y="4.5" font-size="13" font-weight="650">{txt}</text>
  </g>;
  const cells=()=>p.narrow
    ? [66,200,324,454].map(y=>({x:46,y}))
    : [{x:90,y:66},{x:349,y:66},{x:90,y:204},{x:349,y:204}];
  const paths=()=>p.narrow ? [
    "M114 14V66", "M114 130V200", "M114 264V324",
    "M114 388V399Q114 404 106 404H77Q58 404 58 421T77 438H114V454",
    "M114 518V566"
  ] : [
    "M8 98H90", "M225 98H349", "M484 98H530C584 98 592 166 543 166H101C51 166 42 190 42 224Q42 236 54 236H90",
    "M225 236H258C282 236 281 216 302 216Q315 216 315 230V236H349", "M484 236H595"];
  return <svg viewBox={p.narrow?"0 0 288 580":"0 0 608 302"} class="lr-signal" classList={{"lr-portrait":p.narrow}} role="group" aria-label="Four projections and two residual connections">
    <defs>
      <linearGradient id={id+"chip"} x2="0" y2="1">
        <stop stop-color="#264760"/><stop offset="1" stop-color="#10263a"/>
      </linearGradient>
      <pattern id={id+"legs"} width="11" height="9" patternUnits="userSpaceOnUse">
        <path d="M2 0v10" stroke="#af9b76" stroke-width="4"/>
        <path d="M1 0v10" stroke="#ffedc0" stroke-width="1.3"/>
      </pattern>
      <pattern id={id+"holes"} width="13" height="13" patternUnits="userSpaceOnUse">
        <circle cx="6" cy="6" r=".85" fill="#bedbe0" fill-opacity=".12"/>
      </pattern>
    </defs>
    <rect width="100%" height="100%" fill={`url(#${id}holes)`}/>
    <g fill="none" stroke-linecap="round" stroke-linejoin="round">
      <For each={paths()}>{(path,i)=><>
        <path d={path} stroke="#01192d" stroke-width="7" transform="translate(0 2)"/>
        <path d={path} stroke={i()<2?aqua:green} stroke-width="3.5"/>
        <path d={path} stroke="#fffff6" stroke-width="1" opacity=".7" transform="translate(0 -1)"/>
        <path d={path} pathLength="100" stroke={amber} stroke-width="5" stroke-dasharray="4 96"
          stroke-dashoffset={-p.progress*100} opacity={i()===p.matrix||i()===p.matrix+1?1:0}/>
      </>}</For>
    </g>
    <Show when={!p.narrow} fallback={<>
      <g stroke={metal} stroke-width="2" fill="none" stroke-linecap="round">
        <path d="M114 16H42Q20 16 20 38V259Q20 280 42 280H100M114 286H43Q20 286 20 309V516Q20 540 43 540H100"/>
        <path d="M93 276l7 4-7 4M93 536l7 4-7 4"/>
        <path d="M114 400H158Q176 400 176 418T158 436H114" stroke={green} stroke-width="3"/>
        <path d="M108 561l6 7 6-7" stroke={cream}/>
      </g>
      {socket(114,39,"N")}{socket(114,280,"+")}{socket(114,305,"N",11)}
      {socket(114,437,"×",11)}{socket(114,540,"+")}
      <g font-size="13">
        <text x="140" y="21" fill={aqua}>h · 2,048</text>
        <text x="140" y="44">N = RMSNorm</text>
        <circle cx="114" cy="165" r="23" fill="#081d2b" stroke={aqua} stroke-width="2"/>
        <text x="114" y="170" fill={aqua} text-anchor="middle" font-weight="700">{gqa()?"GQA":"GDN"}</text>
        <text x="148" y="170" fill={aqua}>{gqa()?"KV cache":"Local state"}</text>
        <text x="140" y="285" fill={metal}>Residual</text>
        <text x="71" y="424" font-size="13">SiLU</text>
        <text x="189" y="423" fill={green}>SwiGLU</text>
        <text x="140" y="545" fill={metal}>Residual</text>
        <text x="140" y="567" fill={green}>h′ · 2,048</text>
      </g>
    </>}>
    <text x="17" y="23" font-size="12" fill={aqua}>HIDDEN STATE · 2,048</text>
    <text x="593" y="23" font-size="12" text-anchor="end" fill={cream}>N = RMSNorm</text>
    <g fill="none" stroke-linecap="round" stroke-linejoin="round">
      <path stroke={metal} stroke-width="2.1" d="M18 98 C44 98 16 40 85 40 H484 C531 40 540 61 540 84 M52 189 H32 C0 189 4 284 48 284 H467 C543 284 540 264 540 250"/>
      <path d="M536 78l4 6 4-6M536 255l4-6 4 6" stroke={metal}/>
      <path d="M254 236C272 236 279 258 295 258 Q315 258 315 236" stroke={green} stroke-width="2.4"/>
    </g>
    <For each={[[18,98],[52,189],[254,236]]}>{s=>
      <g transform={`translate(${s.join(" ")})`}>
        <circle r="4.5" fill="#2b1f18" stroke={metal} stroke-width="1.5"/><circle r="2" fill="#ffe5ac"/>
      </g>}
    </For>
    <path d="M42 189H34" fill="none" stroke={metal} stroke-width="2"/>
    <path d="M76 94l6 4-6 4M333 94l6 4-6 4M76 232l6 4-6 4M333 232l6 4-6 4M588 230l8 6-8 6" stroke={cream} stroke-width="1.8" fill="none"/>
    {socket(58,98,"N")}{socket(58,236,"N")}{socket(540,98,"+")}{socket(540,236,"+")}{socket(315,236,"×")}
    <g transform="translate(283 98)">
      <circle cy="2" r="24" fill="#081d2b" stroke={aqua} stroke-width="2"/>
      <path d="M-9 -27l10 5 -9 5" fill={aqua}/>
      <text text-anchor="middle" y="6" fill={aqua} font-weight="700">{gqa()?"GQA":"GDN"}</text>
    </g>
    <text x="283" y="143" font-size="12" text-anchor="middle">{gqa()?"KV cache":"Local state"}</text>
    <text x="281" y="209" font-size="12" text-anchor="middle">SiLU</text>
    <text x="289" y="276" font-size="12" text-anchor="middle">SwiGLU</text>
    <text x="578" y="219" font-size="14" text-anchor="middle">h′</text>
    </Show>
    <For each={cells()}>{(pos,i)=>{
      const cur=()=>p.matrix===i(), m=()=>p.shapes[i()]!;
      return <g transform={`translate(${pos.x} ${pos.y})`} aria-pressed={cur()}
        {...selector("Inspect matrix "+(i()+1),()=>p.choose(p.layer,i()))}>
        <title>{m().name} · {fmt(m().k)} inputs × {fmt(m().n)} outputs</title>
        <Show when={p.narrow}>
          <g fill={cur()?amber:cream}>
            <path d="M135 32h23" stroke={cur()?amber:cream} stroke-dasharray="2 2"/>
            <text x="167" y="26" font-size="12">MATRIX</text>
            <text x="167" y="47" font-size="19">{two(p.layer*4+i()+1)}</text>
          </g>
        </Show>
        <rect x="9" y="-8" width="115" height="80" fill={`url(#${id}legs)`}/>
        <rect y="3" width="135" height="64" rx="5" fill="#020d1c"/>
        <rect width="135" height="64" rx="5" stroke={cur()?amber:"#547490"} stroke-width={cur()?2:1} fill={`url(#${id}chip)`}/>
        <circle cx="12" cy="12" r="4" fill={cur()?amber:"#081a29"} stroke="#001324" classList={{"lr-glow":cur()}}/>
        <text x="70" y="27" font-size="14" text-anchor="middle" fill={cur()?amber:cream}>{m().name}</text>
        <text x="68" y="48" font-size={p.narrow?"14":"12"} text-anchor="middle" fill="#c4dce2">{m().k} × {m().n}</text>
      </g>;
    }}</For>
  </svg>;
}
export function LayerRack(p:RackProps) {
  return <section class="lr" aria-label="Encrypted Bonsai inference and the PayWord close">
    <div class="lr-top">
      <button onClick={p.model}>Ternary Bonsai 2B ↗</button>
      <span class="lr-stages">Private prefill <b>→</b> 24 layers <span><b>→</b> 248,320 logits · local head</span></span>
      <svg class="im-art" width="97" height="24" aria-label="Model source"><CodeRef topic="compute" x={48} y={12}/></svg>
    </div>
    <div class="lr-modules">
      <div class="lr-selector">
        <div class="lr-legend"><strong>Layer select</strong><span>Drag or use ← →</span></div>
        <Wheel {...p}/>
        <div class="lr-types"><span>18 GDN</span><span>6 GQA</span></div>
      </div>
      <div class="lr-bank">
        <div class="lr-legend"><strong>{p.attention(p.layer)?"Grouped-query attention":"Gated DeltaNet"}</strong>
          <span>Layer {two(p.layer+1)} / 24</span></div>
        <div class="lr-glass"><SignalBoard {...p}/></div>
        <div class="lr-caption">
          <button onClick={p.inspect}>Projection {two(p.layer*4+p.matrix+1)} / 96 ↗</button>
          <span>Choose a chip to trace its computation</span>
        </div>
      </div>
    </div>
  </section>;
}
