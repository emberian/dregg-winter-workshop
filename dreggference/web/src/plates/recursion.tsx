import { createMemo, createSignal, For, mergeProps, onCleanup, onMount, Show, untrack } from "solid-js";
import { bytesToHex } from "../encoding";
import { frames } from "../flows/records";
import { CodeRef } from "./code-ref";
import { blockId, callId, columns, fieldAt, fieldBytes, firstField, frameId, groups, historyData,
  roots, rows, treeId, type History } from "./history-data";
import type { PlateProps } from "./types";

export { counter } from "./history-data";

type Props = Pick<PlateProps, "progress" | "playing" | "selected" | "offset" | "seek" | "select">;
type View = { p: Props; data: History; compact?:boolean };
const cyan="var(--sky)", green="var(--mint)", orange="var(--amber)", gold="var(--gold)", cream="var(--cream)";
const inks=[cyan,"#c9abff",green,"#ffa872"];
const two=(i:number)=>String(i).padStart(2,"0");
const fmt = (v:number) => v.toLocaleString("en-US");
const range = (n:number) => Array.from({length:n}, (_,i)=>i);
const clip = (x:number) => Math.min(1,Math.max(0,x));
const tiny = (hex:string) => hex.slice(0,6) + "…" + hex.slice(-5);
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

function Hardware(){
  return <defs>
    <linearGradient id="hr-brass" x1="0" x2=".25" y2="1">
      <stop stop-color="#9f7041"/><stop offset=".28" stop-color="#ffedba"/>
      <stop offset=".72" stop-color="#bf8c49"/><stop offset="1" stop-color="#fff0c6"/>
    </linearGradient>
    <radialGradient id="hr-well" cx=".48" cy=".4" r=".78">
      <stop stop-color="#1e5177"/><stop offset=".84" stop-color="#0a2943"/><stop offset="1" stop-color="#041c31"/>
    </radialGradient>
    <linearGradient id="hr-blue" x2="0" y2="1">
      <stop stop-color="#47a6d3"/><stop offset=".46" stop-color="#106baf"/><stop offset="1" stop-color="#064678"/>
    </linearGradient>
    <linearGradient id="hr-chip" x2="0" y2="1">
      <stop stop-color="#25445b"/><stop offset="1" stop-color="#0b2033"/>
    </linearGradient>
    <radialGradient id="hr-live" cx=".36" cy=".24" r=".76">
      <stop stop-color="#ffffeb"/><stop offset=".4" stop-color="#ffda6e"/><stop offset="1" stop-color="#ed641b"/>
    </radialGradient>
    <radialGradient id="hr-off" cx=".4" cy=".24" r=".78">
      <stop stop-color="#548199"/><stop offset=".6" stop-color="#17374c"/><stop offset="1" stop-color="#071224"/>
    </radialGradient>
    <pattern id="hr-dots" width="14" height="14" patternUnits="userSpaceOnUse">
      <circle cx="7" cy="7" r=".9" fill="#bddae5" opacity=".17"/>
    </pattern>
    <pattern id="hr-pins" width="10" height="7" patternUnits="userSpaceOnUse">
      <path stroke="url(#hr-brass)" stroke-width="5" d="M2 0l.1 7"/>
    </pattern>
  </defs>;
}

function Lamp(v:{x:number;y:number;on:boolean}){
  return <g transform={`translate(${v.x} ${v.y})`}>
    <circle cy="1.4" r="8.5" fill="#071c30"/>
    <circle r="8.5" fill="url(#hr-brass)"/>
    <circle r="6.5" class="hr-lamp" classList={{"hr-glow":v.on}} fill={v.on?"url(#hr-live)":"url(#hr-off)"}/>
    <circle cx="-2.4" cy="-2.6" r="1.5" fill="#ffffed" opacity=".85"/>
  </g>;
}

function Screen(v:{y:number;height:number}){
  return <>
    <rect class="hr-glass" x="13" width="934" y={v.y} height={v.height} rx="10"/>
    <rect class="hr-etching" x="13" width="934" y={v.y} height={v.height} rx="10"/>
  </>;
}

function Wire(v:{path:string;time:number;ink?:string}){
  return <g class="hr-wire">
    <path d={v.path} stroke="#031326" stroke-width="5" transform="translate(0 1.5)"/>
    <path d={v.path} stroke={v.ink??gold}/>
    <path d={v.path} pathLength="100" class="hr-pulse" stroke-dasharray="7 93"
      stroke-dashoffset={-v.time*100} opacity={v.time>0&&v.time<1?1:0}/>
  </g>;
}

function Rail(v:{y:number;name:string;title:string;topic:string;on:boolean}){
  return <g transform={`translate(0 ${v.y})`}>
    <path class="hr-divider" d="M0 0H960"/>
    <Lamp x={27} y={23} on={v.on}/>
    <text x="46" y="28" class="hr-etch">{v.name}</text>
    <text x="220" y="29" class="hr-title">{v.title}</text>
    <CodeRef x={890} y={23} topic={v.topic}/>
  </g>;
}

function CompactRail(v:{name:string;topic:string;on:boolean}) {
  return <div class="hr-band">
    <strong><svg width="20" height="22" aria-hidden="true"><Lamp x={10} y={10} on={v.on}/></svg>{v.name}</strong>
    <svg class="hr-ref" width="112" height="32" viewBox="0 0 96 26" aria-label={v.name+" source"}>
      <CodeRef x={48} y={13} topic={v.topic}/>
    </svg>
  </div>;
}

// The dense grid and leaves are coarse touch targets. Let the reader step
// by a single value before opening the inspector below the instrument.
function FineTune(v:{label:string;index:number;count:number;move:(n:number)=>void;inspect:()=>void}) {
  return <div class="hr-step">
    <button aria-label={"Previous "+v.label} disabled={!v.index} onClick={()=>v.move(v.index-1)}>−</button>
    <button onClick={v.inspect}>Inspect {v.label} ↗</button>
    <button aria-label={"Next "+v.label} disabled={v.index===v.count-1} onClick={()=>v.move(v.index+1)}>+</button>
  </div>;
}

function callAt(p:Props,i:number) {
  p.seek((i+.5)*callEnd/32);
  p.select(callId(i));
}

function Calls({p,data,compact}:View){
  const {steps,tip,fees,received}=data.result;
  // Only the comparison replays the exchanged order. The proof and the
  // inspector's 32 command objects always belong to the recorded run.
  const compare=()=>p.selected===frameId+"/order";
  const active=createMemo(()=>currentCall(p));
  const source=()=>compare()&&active()<2?1-active():active();
  const call=()=>compare()?data.swapped.steps[active()]!:steps[active()]!;
  const tick=()=>clip(p.progress/callEnd*32-active());
  const first=(i:number)=>callAt(p,i);
  const issuer=(b:number)=>{p.seek((b+.99)*callEnd/8);p.select(blockId(b));};
  if(compact) return <section>
    <CompactRail name="01 / SemVM" topic="paymentBook" on={p.progress<callEnd}/>
    <div class="hr-line">
      <b>Payment sequencer</b>
      <button onClick={()=>p.select(frameId+"/book")} aria-label="Payment book">Book ↗</button>
    </div>
    <div>{fees} transfers · {received} units paid</div>
    <div class="hr-pair">
      <div class="hr-bank">
        <div class="hr-legend"><span>Issuer</span><span>First</span><span>Second transfer</span></div>
        <For each={frames}>{(size,index)=>{
          const b=index();
          return <div class="hr-row">
            <button aria-label={"Issuer "+(b+1)+" frontier"} aria-pressed={(active()>>2)===b} onClick={()=>issuer(b)}>
              Issuer {b+1}<small>{fmt(size)} B</small>
            </button>
            <For each={range(4)}>{j=>{
              const i=4*b+j, s=steps[i]!;
              return <button aria-label={"Call "+(i+1)+" · pay "+s.a+(s.b?" and "+s.b:"")}
                aria-pressed={i===active()} onClick={()=>first(i)}>
                <svg aria-hidden="true" width="34" height="23" viewBox="0 0 38 26">
                  <rect x="2" y="1" width="11" height="24" rx="3" class="hr-slot"/>
                  <rect x="4" y={23-.4*s.a} width="7" height={.4*s.a} fill={cyan}/>
                  <Show when={s.b}><rect x="4" y={22-.4*(s.a+s.b)} width="7" height={.4*s.b} fill="#ff995f"/></Show>
                  <Lamp x={26} y={12} on={i===active()}/>
                </svg>
                {two(i+1)}
              </button>;
            }}</For>
          </div>;
        }}</For>
      </div>
      <div class="hr-stack">
        <div class="hr-well">
          <button aria-label="Open active payment command" onClick={()=>first(source())}>
            <b>{compare()?"Replay":"Call"} {two(active()+1)} · {call().b?"pay_twice":"pay_once"} {call().a}{call().b?" + "+call().b:""}</b>
            <span>Debit {call().a+call().b+(call().b?2:1)} · fuel 2</span>
          </button>
          <svg class="hr-split" viewBox="0 0 260 32" aria-hidden="true">
            <Wire path="M130 0C130 18 65 6 65 32" ink={cyan} time={tick()*2}/>
            <Wire path="M130 0C130 18 195 6 195 32" ink={cyan} time={tick()*2}/>
          </svg>
          <button class="hr-hashes" aria-label="Open current account and history" onClick={()=>p.select(compare()?frameId+"/order":callId(active()))}>
            <span>Payer<br/>{fmt(call().payer)}<br/>Paid {call().received}<br/>Fees {call().fees}</span>
            <span>Prior endpoint<br/>{tiny(call().input)}<br/>+ command</span>
            <svg class="hr-split" viewBox="0 0 260 43" aria-hidden="true">
              <For each={[65,195]}>{x=><g>
                <Wire path={`M${x} 0v43`} time={tick()*2-.5}/>
                <circle cx={x} cy="22" r="13" class="hr-slot"/><text x={x} y="26" text-anchor="middle" fill={gold}>H</text>
              </g>}</For>
            </svg>
            <span>Account<br/>{tiny(bytesToHex(call().account))}</span>
            <span>History<br/>{tiny(bytesToHex(call().history))}</span>
            <svg class="hr-split" viewBox="0 0 260 48" aria-hidden="true">
              <Wire path="M65 0C65 18 130 4 130 34" ink={green} time={tick()*2-1}/>
              <Wire path="M195 0C195 18 130 4 130 34" ink="#bda2fe" time={tick()*2-1}/>
              <circle cx="130" cy="34" r="13" class="hr-slot"/><text x="130" y="39" fill={gold} text-anchor="middle">H</text>
            </svg>
            <b>New endpoint · {short(call().output)}</b>
          </button>
          <small>H = TurboSHAKE12 · 32 B · domain 31</small>
        </div>
        <button class="hr-swap" aria-label="Compare call order" aria-pressed={compare()}
          onClick={()=>p.select(compare()?frameId:frameId+"/order")}>Exchange calls 1 and 2</button>
        <p>{compare()?"Same balances, different tip. The proof covers the original order.":"One fee per transfer. Exchange the first two calls to compare final endpoints."}</p>
        <code>Original · {short(tip)}<br/>Swapped · {short(data.swapped.tip)}</code>
      </div>
    </div>
  </section>;
  return <>
    <Rail y={0} name="01 / SemVM" title="Payment sequencer" topic="paymentBook" on={p.progress<callEnd}/>
    <text x="415" y="28" class="hr-print">{fees} transfers · {received} units paid</text>
    <g {...target("Payment book",()=>p.select(frameId+"/book"))}>
      <text x="818" y="28" text-anchor="end" class="hr-key">payment.sembook ↗</text>
    </g>
    <For each={frames}>{(size,index)=>{
      const b=index(), hot=()=>active()>>2===b;
      return <g transform={`translate(${16+116*b} 45)`}>
        <rect x="2" width="112" y="0" height="162" rx="7" stroke={hot()?"var(--blue)":"var(--rule)"} fill={hot()?"var(--selected)":"none"}/>
        <g {...target("Issuer "+(b+1)+" frontier",()=>issuer(b))} aria-pressed={hot()}>
          <title>Issuer {b+1} · {fmt(size)} proof bytes in a {fmt(data.frame.length)}-byte frame</title>
          <rect x="6" y="129" width="104" height="28" rx="4" class="hr-plate" classList={{on:hot()}}/>
          <text x="58" y="147" text-anchor="middle" fill={hot()?cream:"var(--blue)"}>{fmt(size)} B</text>
        </g>
        <text x="58" y="17" text-anchor="middle" class="hr-etch">ISSUER {b+1}</text>
        <For each={range(4)}>{j=>{
          const i=b*4+j, s=steps[i]!, x=19+26*j;
          return <g {...target("Call "+(i+1)+" · pay "+s.a+(s.b?" and "+s.b:""),()=>first(i))}
            aria-pressed={i===active()} transform={`translate(${x} 0)`}>
            <title>Call {i+1} · {s.a}{s.b?" + "+s.b:""} units · {s.b?2:1} in fees</title>
            <rect x="-12.5" y="19" width="25" height="108" fill="transparent"/>
            <path d="M-10 27h3m-3 11h3m-3 11h3m-3 11h3m-3 11h3m-3 11h3" stroke="var(--engrave)"/>
            <rect x="-6" width="13" y="24" height="61" rx="5" class="hr-slot"/>
            <g opacity={i<=active()?1:.67}>
              <rect x="-4" y={82-s.a} width="9" height={s.a} rx="1" fill={cyan}/>
              <Show when={s.b}><rect x="-4" y={80-s.a-s.b} width="9" height={s.b} rx="1" fill="#ff995f"/></Show>
            </g>
            <path d={`M-6 ${79-s.a-s.b}h13`} stroke={cream} stroke-width="2"/>
            <path d="M0 84v12" stroke="var(--engrave)" stroke-width="2"/>
            <Lamp x={0} y={98} on={i===active()}/>
            <text x="0" y="121" text-anchor="middle" fill={i===active()?"var(--tangerine)":"var(--ink)"} font-weight={i===active()?800:500}>{two(i+1)}</text>
          </g>;
        }}</For>
      </g>;
    }}</For>
    <path d="M22 226h15" stroke="#1694bb" stroke-width="6"/><path d="M160 226h15" stroke="#ee8549" stroke-width="6"/>
    <text x="46" y="231" class="hr-print">First transfer</text><text x="184" y="231" class="hr-print">Second transfer</text>
    <text x="937" y="231" text-anchor="end" class="hr-print">{compare()?
      "Exchanged replay below. The proof covers the original order.":
      "Select a call to see the debit or an issuer’s proof size to inspect its frontier."}</text>
    <Screen y={245} height={158}/>
    <g class="hr-board">
      <Wire path="M200 307 C240 307 200 280 251 280" ink={cyan} time={tick()*2}/>
      <Wire path="M200 314 C225 314 209 359 251 359" ink={cyan} time={tick()*2}/>
      <Wire path="M444 280 H485 M444 359 H485" time={tick()*2}/>
      <Wire path="M511 280 H627 C707 280 640 316 714 316" ink={green} time={tick()*2-1}/>
      <Wire path="M511 359 H627 C707 359 640 322 714 322" ink="#bda2fe" time={tick()*2-1}/>
      <Wire path="M744 319 H922" time={tick()*3-2}/>
      <g {...target("Open active payment command",()=>first(source()))}>
        <rect x="48" y="263" width="141" height="103" fill="url(#hr-pins)"/>
        <rect x="32" y="270" width="168" height="89" rx="5" class="hr-chip"/>
        <circle cx="45" cy="282" r="4" fill={orange}/>
        <text x="59" y="290" fill={orange}>{compare()?"REPLAY":"CALL"} {two(active()+1)}</text>
        <text x="116" y="316" text-anchor="middle" font-weight="bold">{call().b?"pay_twice":"pay_once"} {call().a}{call().b?" + "+call().b:""}</text>
        <text x="116" y="342" text-anchor="middle" fill={cyan}>Debit {call().a+call().b+(call().b?2:1)} · fuel 2</text>
      </g>
      <text x="115" y="386" text-anchor="middle">1 fee per transfer</text>
      <g {...target("Open current account and history",()=>p.select(compare()?frameId+"/order":callId(active())))}>
        <rect x="248" y="256" width="196" height="55" rx="5" class="hr-slot"/>
        <text x="261" y="278">Payer</text><text x="430" y="278" text-anchor="end" fill={green}>{fmt(call().payer)}</text>
        <text x="261" y="299">Paid {call().received}</text><text x="430" y="299" text-anchor="end">Fees {call().fees}</text>
        <rect x="248" y="331" width="196" height="56" rx="5" class="hr-slot"/>
        <text x="261" y="352">Prior endpoint + call</text><text x="261" y="374" fill={cyan}>{short(call().input)}</text>
        <For each={[[498,280],[498,359],[729,319]]}>{pos=><g transform={`translate(${pos.join(" ")})`}>
          <circle r="16" class="hr-slot" stroke="none"/><circle r="14" fill="none" stroke="url(#hr-brass)" stroke-width="2"/>
          <text y="5" text-anchor="middle" font-size="16" fill={gold}>H</text>
        </g>}</For>
        <text x="530" y="272" fill={green}>ACCOUNT</text><text x="530" y="302">{short(bytesToHex(call().account))}</text>
        <text x="530" y="351" fill="#d5bfff">HISTORY</text><text x="530" y="382">{short(bytesToHex(call().history))}</text>
        <text x="766" y="280" fill={gold}>NEW ENDPOINT</text>
        <text x="766" y="303">{short(call().output)}</text>
        <path d="M915 313l9 6-9 6" stroke={gold} stroke-width="2" fill="none"/>
        <text x="766" y="353" fill={cyan}>H = TurboSHAKE12</text>
        <text x="766" y="374">32 B · domain 31</text>
      </g>
    </g>
    <g {...target("Compare call order",()=>p.select(compare()?frameId:frameId+"/order"))} aria-pressed={compare()}>
      <rect x="20" y="418" width="49" height="23" rx="11" class="hr-slot"/>
      <circle cx={compare()?57:32} cy="429.5" r="10" fill="url(#hr-brass)"/>
      <circle cx={compare()?57:32} cy="429.5" r="7" fill={compare()?"url(#hr-live)":"url(#hr-blue)"}/>
      <text x="82" y="434" class="hr-key">Exchange calls 1 and 2</text>
      <text x="291" y="434" class="hr-print">{compare()?"Final balances match. The tip changes.":"Compare the two final endpoints"}</text>
      <text x="935" y="434" text-anchor="end">
        <tspan fill={compare()?"var(--muted)":"var(--positive)"}>{short(tip)}</tspan> → <tspan fill={compare()?"var(--tangerine)":"var(--muted)"}>{short(data.swapped.tip)}</tspan>
      </text>
    </g>
  </>;
}
function Handoff({p,data,compact}:View){
  const active=createMemo(()=>currentCall(p)>>2);
  const segment=()=>clip((p.progress-callEnd)/(gkrStart-callEnd));
  const x=(at:number)=>25+910*at/data.frame.length;
  const parts=data.layout.slice(6);
  const labels=["Slab opening","SIMD","Keccak","Canopy","Unified","Tree 0","Tree 1","Padding"];
  const colors=[cyan,orange,"#b599ff",green,cyan,"#b599ff",green,"#8a99a7"];
  const prior=()=>p.select(active()?blockId(active()-1):frameId+"/registration");
  const selected=(i:number)=>p.selected===frameId&&p.offset>=parts[i]!.start&&p.offset<parts[i]!.end;
  if(compact) return <section>
    <CompactRail name="02 / Sheetpan" topic="paymentStep" on={segment()>0&&segment()<1}/>
    <div class="hr-line">
      <b>Bind four calls</b>
      <button onClick={()=>p.select(frameId+"/registration")}>Registration ↗</button>
    </div>
    <div class="hr-pair">
      <div class="hr-well">
        <button aria-label="Previous frontier" onClick={prior}>
          <b>{active()?"Prior frame "+active()+" · "+fmt(frames[active()-1]!)+" B":"Genesis · initial account"}</b>
          {short(active()?data.result.steps[4*active()-1]!.output:data.result.genesis)}
        </button>
        <svg class="hr-split" viewBox="0 0 260 20" aria-hidden="true">
          <Wire path="M130 0V20" time={segment()*4}/>
        </svg>
        <button aria-label="Transition key" onClick={()=>p.select(frameId,16)}>✓ Pin transition key</button>
        <svg class="hr-split" viewBox="0 0 260 36" aria-hidden="true">
          <For each={range(4)}>{i=><Wire path={`M130 0 C130 22 ${32.5+65*i} 5 ${32.5+65*i} 36`}
            ink={cyan} time={segment()*4-1}/>}</For>
        </svg>
        <div class="hr-lanes">
          <For each={range(4)}>{i=>{
            const lane=()=>4*active()+i;
            return <button aria-label={"Block lane "+(i+1)} aria-pressed={currentCall(p)===lane()}
              onClick={()=>callAt(p,lane())}>#{two(lane()+1)}</button>;
          }}</For>
        </div>
        <svg class="hr-split" viewBox="0 0 260 36" aria-hidden="true">
          <For each={range(4)}>{i=><Wire path={`M${32.5+65*i} 0 C${32.5+65*i} 31 130 14 130 36`}
            ink={cyan} time={segment()*4-2}/>}</For>
        </svg>
        <button aria-label="SIMD word checks" onClick={()=>p.select(frameId,400616)}>
          <b>SIMD + hash</b>4,096 word slots · 36 hash slots
        </button>
        <svg class="hr-split" viewBox="0 0 260 22" aria-hidden="true">
          <Wire path="M130 0V22" ink={green} time={segment()*4-3}/>
        </svg>
        <button aria-label="Open issuer frontier" onClick={()=>p.select(blockId(active()))}>
          <b>Frontier {active()+1} → {active()===7?"receiver":"next step"}</b>
          <span>{(active()+1)*4} calls · {(active()+1)*64} slots</span>
          {short(data.result.steps[active()*4+3]!.output)}
        </button>
      </div>
      <div class="hr-stack">
        <CompactRail name="Final frame" topic="paymentProof" on={segment()===1}/>
        <p>{fmt(data.statement.size)} B proof in {fmt(data.frame.length)} B</p>
        <div class="hr-line">
          <button aria-label="Genesis endpoint" onClick={()=>p.select(frameId,66)}>Genesis ↗</button>
          <button aria-label="Final endpoint" onClick={()=>p.select(frameId,98)}>Tip ↗</button>
        </div>
        <code>{short(data.statement.tip)}</code>
        <svg viewBox="0 0 960 36" class="hr-frame" aria-hidden="true">
          <rect x="10" y="0" width="940" height="36" rx="8" class="hr-slot"/>
          <For each={parts}>{(part,i)=>
            <rect x={x(part.start)} y="8" width={x(part.end)-x(part.start)} height="20" fill={colors[i()]} stroke="#071d32"/>
          }</For>
        </svg>
        <div class="hr-parts">
          <For each={parts}>{(part,i)=>
            <button aria-label={part.label} aria-pressed={selected(i())} onClick={()=>p.select(frameId,part.start)}>
              <svg width="16" height="16" aria-hidden="true"><circle cx="8" cy="8" r="6" stroke="#15354c" fill={colors[i()]}/></svg>
              {labels[i()]}<small>{fmt(part.end-part.start)} B</small>
            </button>
          }</For>
        </div>
      </div>
    </div>
  </section>;
  return <g transform="translate(0 456)">
    <Rail y={0} name="02 / Sheetpan" title="Bind four calls to the previous frontier" topic="paymentStep" on={segment()>0&&segment()<1}/>
    <g {...target("Registration",()=>p.select(frameId+"/registration"))}>
      <text x="818" y="28" text-anchor="end" class="hr-key">Registration ↗</text>
    </g>
    <Screen y={46} height={152}/>
    <g class="hr-board">
      <Wire path="M183 120H284" time={segment()*4}/>
      <Wire path="M393 120H455" time={segment()*4-1}/>
      <Wire path="M630 120H686" time={segment()*4-2}/>
      <Wire path="M839 120H921" time={segment()*4-3}/>
      <path d="M914 115l8 5-8 5" stroke={gold} stroke-width="2" fill="none"/>
      <g {...target("Previous frontier",prior)}>
        <rect x="30" y="81" width="154" height="78" rx="6" class="hr-chip"/>
        <text x="107" y="106" text-anchor="middle" fill={cyan}>{active()?"PRIOR FRAME "+active():"GENESIS"}</text>
        <text x="107" y="126" text-anchor="middle">{active()?fmt(frames[active()-1]!)+" B proof":"Initial account"}</text>
        <text x="107" y="146" text-anchor="middle">{short(active()?data.result.steps[4*active()-1]!.output:data.result.genesis)}</text>
      </g>
      <g {...button(p,"Transition key",16)}>
        <circle cx="232" cy="120" r="20" class="hr-slot"/>
        <circle cx="232" cy="120" r="16" fill="url(#hr-blue)" stroke="url(#hr-brass)" stroke-width="2"/>
        <path d="M225 120l5 5 9-11" stroke={cream} stroke-width="2" fill="none"/>
        <text x="232" y="88" text-anchor="middle" fill={gold}>Pin key</text>
      </g>
      <For each={range(4)}>{i=>{
        const y=75+i*30, lane=()=>active()*4+i;
        return <g {...target("Block lane "+(i+1),()=>callAt(p,lane()))}>
          <Wire path={`M277 120 C298 120 282 ${y} 316 ${y} H361 C394 ${y} 377 120 402 120`} ink={cyan} time={segment()*4-1}/>
          <rect x="311" y={y-12} width="56" height="24" rx="5" fill={lane()===currentCall(p)?"url(#hr-blue)":"url(#hr-chip)"} stroke={cyan}/>
          <text x="339" y={y+5} text-anchor="middle">#{two(lane()+1)}</text>
        </g>;
      }}</For>
      <g {...button(p,"SIMD word checks",400616)}>
        <rect x="466" y="76" width="152" height="88" fill="url(#hr-pins)"/>
        <rect x="455" y="83" width="175" height="74" rx="5" class="hr-chip"/>
        <text x="542" y="105" text-anchor="middle" fill={cyan}>SIMD + HASH</text>
        <text x="542" y="125" text-anchor="middle">4,096 word slots</text>
        <text x="542" y="145" text-anchor="middle">36 hash slots</text>
      </g>
      <g {...target("Open issuer frontier",()=>p.select(blockId(active())))}>
        <rect x="686" y="81" width="153" height="78" rx="6" class="hr-chip"/>
        <text x="762" y="106" text-anchor="middle" fill={green}>FRONTIER {active()+1}</text>
        <text x="762" y="126" text-anchor="middle">{(active()+1)*4} calls · {(active()+1)*64} slots</text>
        <text x="762" y="146" text-anchor="middle">{short(data.result.steps[active()*4+3]!.output)}</text>
      </g>
      <text x="886" y="104" text-anchor="middle" fill={gold}>{active()===7?"Receiver":"Next step"}</text>
      <Show when={active()!==7}>
        <Wire path="M879 120C903 120 901 183 865 183H109Q71 183 71 159" time={segment()*8-7} ink={green}/>
        <path d="M66 166l5-7 5 7" stroke={green} fill="none"/>
      </Show>
    </g>
    <text x="21" y="228" class="hr-etch">FINAL FRAME</text>
    <text x="145" y="228">{fmt(data.statement.size)} B proof in {fmt(data.frame.length)} B</text>
    <g {...button(p,"Genesis endpoint",66)}>
      <text x="478" y="228" class="hr-key">GENESIS →</text>
    </g>
    <g {...button(p,"Final endpoint",98)}>
      <text x="575" y="228" class="hr-key">TIP · {short(data.statement.tip)}</text>
    </g>
    <CodeRef x={890} y={223} topic="paymentProof"/>
    <rect x="20" y="242" width="920" height="28" rx="6" class="hr-slot"/>
    <For each={parts}>{(part,index)=>{
      const i=index(), color=colors[i]!, isSelected=()=>selected(i);
      const at=[23,178,265,377,490,598,696,803][i]!;
      return <g {...button(p,part.label,part.start)} aria-pressed={isSelected()}>
        <title>{part.label} · {fmt(part.end-part.start)} B · offset {part.start}</title>
        <rect x={x(part.start)} y="247" width={x(part.end)-x(part.start)} height="18" fill={color} fill-opacity={isSelected()?1:.72} stroke="#071d32"/>
        <rect x={at-2} y="280" width={i===0?133:82} height="27" fill="transparent"/>
        <circle cx={at+8} cy="293" r="7" fill={color} stroke="#15354c" stroke-width="2"/>
        <text x={at+23} y="298" fill={isSelected()?"var(--blue)":"var(--ink)"} font-weight={isSelected()?750:500}>{labels[i]}</text>
      </g>;
    }}</For>
  </g>;
}

function sliderKey(e:KeyboardEvent, i:number, length:number, stride:number, choose:(j:number)=>void) {
  const key:Record<string,number> = {ArrowLeft:i-1, ArrowRight:i+1, ArrowUp:i-stride, ArrowDown:i+stride, Home:0, End:length-1};
  const next = key[e.key];
  if(next!==undefined){ e.preventDefault(); choose(Math.max(0, Math.min(length-1,next))); }
  else if(e.key===" " || e.key==="Enter"){ e.preventDefault(); choose(i); }
}

// Static paths group adjacent SVG marks by ink and intensity. The cursor can
// travel all 1,236 elements without rebuilding a DOM node per field per tick.
function Permutation({ p, data, compact }:View) {
  const width=8.4, x0=65, y0=139, height=16, total=rows*columns;
  const [hover, setHover] = createSignal<number>();
  const n = createMemo(()=>{
    const at = Math.floor((p.offset-firstField)/fieldBytes);
    if(!p.playing && hover()!==undefined) return hover()!;
    if(!p.playing && p.selected===frameId && at>=0 && at<total) return at;
    return Math.min(total-1, Math.floor(total*clip((p.progress-gkrStart)/(treeStart-gkrStart))));
  });
  const row = ()=>Math.floor(n()/columns), col=()=>n()%columns;
  const group = ()=>groups.find(g=>col()>=g.start && col()<g.start+g.count)!;
  const preview = (i:number)=>{
    setHover(undefined);
    p.seek(gkrStart+(treeStart-gkrStart)*(i+.5)/total);
  };
  const inspect = (i:number)=>{
    preview(i);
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
    bins[bin]+=`M${x} ${y}h4.5q1.2 0 1.2 1.5v9q0 1.5-1.2 1.5h-4.5q-1.2 0-1.2-1.5v-9q0-1.5 1.2-1.5Z`;
  }
  const matrix=()=> <>
      <rect x={x0-4} y={y0-5} width={width*columns+6} height={height*rows+6} rx="4" class="hr-slot"/>
      <For each={bins}>{(d,i)=><path d={d} fill={inks[i()>>3]} fill-opacity={.17+(i()%8)*.118}/>}</For>
      <rect x={x0-3} y={y0+row()*height-2} width={width*columns+3} height="16" rx="3" stroke={cream} fill="none"/>
      <rect x={x0+col()*width-1.7} y={y0+row()*height-1} width={width} height="14" stroke={orange} stroke-width={compact?4:2} fill="none"/>
      <rect x={x0} y={y0} width={width*columns} height={height*rows} fill="transparent" cursor="crosshair"
        tabindex="0" role="slider" aria-label="Keccak field" aria-valuemin="0" aria-valuemax={total-1} aria-valuenow={n()}
        aria-valuetext={`Round ${23-row()} · ${group().label} ${col()-group().start}`}
        onPointerMove={e=>{if(e.pointerType==="mouse")setHover(hit(e));}} onPointerLeave={()=>setHover(undefined)}
        onClick={e=>compact?preview(hit(e)):inspect(hit(e))} onKeyDown={e=>sliderKey(e,n(),total,columns,inspect)}/>
  </>;
  if(compact) return <section>
    <CompactRail name="03 / Keccak GKR" topic="paymentGkr" on={p.progress>=gkrStart&&p.progress<treeStart}/>
    <b>From output claim to input</b>
    <div class="hr-pair">
      <div class="hr-stack">
        <p>16,384 slots, 16 instances per pack. Reduce 1,024 packs to one evaluation and 2,048 positions to three values.</p>
        <code>χ(a, b, c) = a + (1 + b)c</code>
        <div class="hr-parts">
          <For each={groups}>{(g,i)=>
            <button aria-label={g.label+" group"} aria-pressed={group()===g} onClick={()=>preview(row()*columns+g.start)}>
              <svg width="16" height="16" aria-hidden="true"><circle cx="8" cy="8" r="6" stroke="#15354c" fill={inks[i()]}/></svg>
              {g.label}<small>{["47 coeffs","10 × 2","11 × 3","T₀₁₂"][i()]}</small>
            </button>
          }</For>
        </div>
        <p>{group().detail}</p>
      </div>
      <div class="hr-stack">
        <div class="hr-well">
          <b>Round {23-row()} · {group().label} {col()-group().start}</b>
          <svg class="hr-grid" viewBox={`${x0-4} ${y0-4} ${width*columns+8} ${height*rows+8}`} preserveAspectRatio="none">
            {matrix()}
          </svg>
          <small>First byte by brightness · @{fieldAt(n())}</small>
          <code>{bytesToHex(data.frame.subarray(fieldAt(n()),fieldAt(n()+1)))}</code>
        </div>
        <FineTune label="field" index={n()} count={total} inspect={()=>inspect(n())} move={preview}/>
      </div>
    </div>
  </section>;
  return <g transform="translate(0 774)">
    <Rail y={0} name="03 / KECCAK GKR" title="Reduce the output claim back to the input" topic="paymentGkr"
      on={p.progress>=gkrStart&&p.progress<treeStart}/>
    <text x="816" y="28" class="hr-print" text-anchor="end">16,384 permutation slots</text>
    <text x="24" y="62">χ(a, b, c) = a + (1 + b)c</text>
    <text x="253" y="62">16 instances per pack</text>
    <text x="468" y="62">1,024 packs → 1 evaluation</text>
    <text x="720" y="62">2,048 positions → 3 values</text>
    <Screen y={80} height={304}/>
    <g class="hr-board">
      <For each={groups}>{(g,i)=>{
        const x=x0+width*g.start, color=inks[i()];
        return <g {...target(g.label+" group",()=>inspect(row()*columns+g.start))}>
          <title>{g.detail}</title>
          <path d={`M${x} 130q0-7 7-7h${width*g.count-17}q7 0 7 7`} fill="none" stroke={color} stroke-width="1.6"/>
          <text x={g.start===100?931:x+4} y="111" text-anchor={g.start===100?"end":"start"} fill={color}>
            {["PRODUCT · 47 coefficients","PACKS · 10 × 2","POSITIONS · 11 × 3","T₀₁₂"][i()]}
          </text>
        </g>;
      }}</For>
      <For each={range(rows)}>{i=><text x="21" y={y0+height*i+11} fill={row()===i?orange:"#b9ccda"}>RC {23-i}</text>}</For>
      {matrix()}
      <g {...target("Inspect focused field",()=>inspect(n()))}>
        <text x="25" y="364" fill={orange}>RC {23-row()} · {group().label} {col()-group().start} · @{fieldAt(n())}</text>
        <text x="304" y="364" fill={cyan}>{bytesToHex(data.frame.subarray(fieldAt(n()),fieldAt(n()+1)))}</text>
      </g>
    </g>
    <text x="21" y="411" class="hr-print">Brightness encodes the first byte of each 40-byte field. Select a cell or use the arrow keys to inspect it.</text>
  </g>;
}

function Canopy({ p, data, tree, compact }:View & {tree:number}) {
  const { offset, root, levels } = data.statement.canopies[tree]!;
  const ink = tree? green : cyan, x0=compact?16:27+470*tree, w=compact?248:436;
  const bottom=compact?270:271, dy=compact?31:20;
  const x = (level:number, i:number) => x0+w*(i+.5)/(256 >> level);
  const y = (level:number) => bottom-dy*level;
  const [hover,setHover]=createSignal<number>();
  const [preview,setPreview]=createSignal<{node:number;id:string;offset:number}>();
  const move=(node:number)=>{
    p.seek(1);
    setPreview({node,id:p.selected,offset:p.offset});
  };
  const pending=createMemo(()=>{
    const v=preview();
    return v&&v.id===p.selected&&v.offset===p.offset&&p.progress===1?v.node:undefined;
  });
  const pick = createMemo(()=>{
    const at=Math.floor((p.offset-offset)/48);
    if(hover()!==undefined) return hover()!;
    if(pending()!==undefined) return pending()!;
    if(p.selected===frameId && at>=0 && at<256) return at;
    for(let level=0; level<9; level++) if(p.selected===treeId(tree,level)) {
      const last=(256>>level)-1;
      return Math.min(last,Math.floor(Math.max(0,p.offset)/48))<<level;
    }
    return 0;
  });
  const depth=()=>Math.round(8*clip((p.progress-treeStart)/(1-treeStart)));
  const path=(level:number,i:number)=>`M${x(level,i)} ${y(level)}C${x(level,i)} ${y(level)-dy*.8} ${x(level+1,i>>1)} ${y(level)-dy*.2} ${x(level+1,i>>1)} ${y(level+1)}`;
  const choose = (i:number) => { setPreview(undefined); setHover(undefined); p.seek(1); p.select(frameId,offset+48*i); };
  const hit=(e:MouseEvent & {currentTarget:SVGRectElement})=>{
    const box=e.currentTarget.getBoundingClientRect();
    return Math.min(255,Math.floor(256*clip((e.clientX-box.left)/box.width)));
  };
  const focus = createMemo(() => {
    if(pending()!==undefined) return 0;
    if(p.selected===frameId && p.offset>=offset && p.offset<offset+256*48) return 0;
    const level=levels.findIndex((_,i)=>p.selected===treeId(tree,i));
    return level<0?depth():level;
  });
  const branches=()=> <>
    <For each={range(8)}>{level=>
      <path d={range(256>>level).map(i=>path(level,i)).join("")} stroke={ink} stroke-opacity={depth()>level ? .95 : .48}
        fill="none" stroke-width={level<2 ? .75 : level<5 ? 1.5 : 2.5}/>
    }</For>
    <path d={range(8).map(l=>path(l,pick()>>l)).join("")} fill="none" stroke={orange} stroke-width="2.4"/>
    <For each={levels}>{(bytes,index)=>{
      const level=index(), node=()=>pick()>>level;
      return <g {...target("Tree "+tree+" level "+level,()=>{
        p.select(treeId(tree,level),node()*48);
        setPreview(undefined);
        setHover(undefined);
      })}>
        <title>{bytes.length/48} nodes · {short(bytesToHex(bytes.subarray(48*node(),48*(node()+1))))}</title>
        <circle cx={x(level,node())} cy={y(level)} r={compact?15:9} fill="transparent"/>
        <circle cx={x(level,node())} cy={y(level)} r={level===focus()?8:compact?6:4.5}
          stroke="#11253a" fill={level===focus()?"url(#hr-live)":"url(#hr-brass)"}/>
      </g>;
    }}</For>
    <rect x={x0} y={bottom+4} width={w} height="38" fill="transparent" cursor="crosshair"
      tabindex="0" role="slider" aria-label={"Tree "+tree+" canopy node"} aria-valuemin="0" aria-valuemax="255" aria-valuenow={pick()}
      onPointerMove={e=>{if(e.pointerType==="mouse")setHover(hit(e));}} onPointerLeave={()=>setHover(undefined)}
      onClick={e=>compact?move(hit(e)):choose(hit(e))} onKeyDown={e=>sliderKey(e,pick(),256,16,choose)}/>
    <g pointer-events="none">
      <path d={`M${x0} 284h${w}`} stroke={ink} stroke-dasharray="1 3" stroke-width="5"/>
      <path d={`M${x(0,pick())} 277l6 11h-12z`} fill={orange}/>
    </g>
  </>;
  if(compact) return <div class="hr-stack">
    <div class="hr-well">
      <button aria-label={"Tree "+tree+" commitment"} onClick={()=>p.select(frameId,roots[tree]!)}>
        <b>Tree {tree} · height {data.statement.canopies[tree]!.height}</b>Root ✓ {short(root)}
      </button>
      <svg class="hr-canopy" viewBox={`0 0 280 ${bottom+45}`}>
        {branches()}
      </svg>
      <b>Node {pick()} · @{offset+48*pick()}</b>
      <code>{short(bytesToHex(levels[0]!.subarray(pick()*48,(pick()+1)*48)))}</code>
    </div>
    <FineTune label="node" index={pick()} count={256} inspect={()=>choose(pick())} move={move}/>
  </div>;
  return <g class="hr-board">
    <g {...button(p,"Tree "+tree+" commitment",roots[tree]!)}>
      <text x={x0} y="80" fill={ink}>TREE {tree} · HEIGHT {data.statement.canopies[tree]!.height}</text>
      <text x={x0+w} text-anchor="end" y="80">ROOT ✓ {short(root)}</text>
    </g>
    {branches()}
    <g pointer-events="none">
      <text x={x0} y="309" fill={ink}>NODE {pick()} · @{offset+48*pick()} · {short(bytesToHex(levels[0]!.subarray(pick()*48,(pick()+1)*48)))}</text>
    </g>
  </g>;
}

export function Recursion(props:Props) {
  // A direct object link sets the cursor at rest. Once the user moves the
  // clock the inspector stays pinned without freezing playback or scrubbing.
  const selection = createMemo(() => ({ id:props.selected, offset:props.offset, at:untrack(()=>props.progress) }));
  const view = mergeProps(props, {
    get selected(){ return !props.playing && selection().at===props.progress ? selection().id : ""; },
  });
  // The inspector can sit beside or below this plate. Observe the actual
  // surface so the same layout works in a split desk and a phone browser.
  let host!: HTMLDivElement;
  const [compact,setCompact]=createSignal(false);
  onMount(()=>{
    const resize=()=>setCompact(host.clientWidth<820);
    const observer=new ResizeObserver(resize);
    observer.observe(host);
    resize();
    onCleanup(()=>observer.disconnect());
  });
  const wide=(data:History)=><svg class="im-art history-rack" viewBox="0 0 960 1612" width="100%" role="group" aria-label="Recursive Sheetpan payment history">
      <Hardware/>
      <Calls p={view} data={data}/>
      <Handoff p={view} data={data}/>
      <Permutation p={view} data={data}/>
      <g transform="translate(0 1204)">
        <Rail y={0} name="04 / OPENING" title="Recompute both Merkle roots" topic="recurrence" on={view.progress>=treeStart}/>
        <text x="818" y="28" text-anchor="end" class="hr-print">256 digests → 8 levels → 1 root per tree</text>
        <Screen y={46} height={280}/>
        <path d="M480 59V311" stroke="#7090ab"/>
        <Canopy p={view} data={data} tree={0}/>
        <Canopy p={view} data={data} tree={1}/>
        <text x="21" y="352" class="hr-print">Each parent hashes two 48-byte children, tree number, level and position. Pick a node, then follow the gold contacts.</text>
        <path class="hr-divider" d="M0 368H960"/>
        <text x="21" y="393" class="hr-print">Browser checks the frame fingerprint, endpoints and both roots. Native Sheetpan verified the recorded proof in 20 ms after setup.</text>
      </g>
    </svg>;
  return <div class="history-instrument" ref={host}>
    <Show when={historyData()} fallback={<p>Reading the SemVM book and SSP1 frame…</p>}>{data=>
    <Show when={compact()} fallback={wide(data())}>
      <div class="history-rack hr-compact" role="group" aria-label="Recursive Sheetpan payment history">
        <svg width="0" height="0" aria-hidden="true" class="hr-resources"><Hardware/></svg>
        <Calls p={view} data={data()} compact/>
        <Handoff p={view} data={data()} compact/>
        <Permutation p={view} data={data()} compact/>
        <section>
          <CompactRail name="04 / Opening" topic="recurrence" on={view.progress>=treeStart}/>
          <b>Recompute both Merkle roots</b>
          <p>Each tree folds 256 digests through eight levels. Pick a node, then follow the gold contacts.</p>
          <div class="hr-pair">
            <Canopy p={view} data={data()} tree={0} compact/>
            <Canopy p={view} data={data()} tree={1} compact/>
          </div>
          <p>Each parent hashes two 48-byte children, the tree number, level and position.</p>
          <p>The browser checks the frame fingerprint, endpoints and both roots. Native Sheetpan verified the recorded proof in 20 ms after setup.</p>
        </section>
      </div>
    </Show>
    }</Show>
  </div>;
}
