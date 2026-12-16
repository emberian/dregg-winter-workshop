import { createMemo, createUniqueId, createSignal, For, Show, type JSX } from "solid-js";
import { ids, type PlateProps } from "./types";
import { CodeRef } from "./code-ref";
import { readStatement, type ProofEvidence } from "../evidence";
import { pathTrace, statement } from "../coreceipt";
import { hexToBytes } from "../encoding";
import { explorerTransactionUrl } from "../api";
import sheet from "./settlement-rack.css?url";

const n = (x: number) => x.toLocaleString("en-US");
const short = (x: string) => x.slice(0, 6) + "…" + x.slice(-5);
const clamp = (x: number) => Math.min(1, Math.max(0, x));
// Transaction order gets 68% of playback, close 12% and the path 20%.
// The elapsed time display uses the captured block timestamps.
const line = .68, closed = .8;
const sky = "#67e3ff", violet = "#c9a4ff", amber = "#ffc25b", green = "#7cf1bd";
const range = (size: number) => Array.from({length:size}, (_,i)=>i);
const names = {payword:"PayWord", transfer:"JoinSplit", funding:"Order funding", fill:"Swap fill"};

function Heading(p:{number:string; topic:string; title:string; children:JSX.Element}) {
  return <div class="sr-head">
    <h2><span>{p.number}</span>{p.title}</h2>
    {p.children}
    <svg class="im-art" width="96" height="24" aria-label="Source code"><CodeRef x={48} y={12} topic={p.topic}/></svg>
  </div>;
}

// The same transaction can upload, freeze and verify. Infer writes from
// the exclusive end offsets, independently of the final recorded phase.
function history(p: ProofEvidence) {
  let checks = 0, writes = 0, fees = 0, units = 0;
  const rows = p.archive?.rows ?? [];
  const events = rows.map((r, i) => {
    const begin = rows[i-1]?.end ?? 0;
    if (r.end > begin) writes++;
    if (r.phase === "verify") checks++;
    fees += r.fee;
    units += r.cu;
    const phase = r.phase === "verify" ? "Verify" : r.phase === "settle" ? "Close & settle" :
      r.phase === "upload" ? "Write proof" : r.phase === "init" ? "Allocate" : "Freeze";
    const label = r.end > begin && r.phase !== "upload" ? "Write + " + phase.toLowerCase() : phase;
    return {...r, begin, checks, writes, fees, units, index:i, tx:p.history![i]!, label};
  });
  return {events, checks, writes, units};
}

// A separate, addressable four-way hash for each path level. The brighter
// input is the previous level's parent, inserted between the three siblings.
function Membership(p: PlateProps & {fact:ReturnType<typeof readStatement>}) {
  const id = () => ids(p.bundle,p.proof);
  const f = p.fact;
  const data = p.bundle.data;
  const outputs = ("outputs" in f ? f.outputs : [f.proceeds]).map((cm,i)=>{
    const at = "outputs" in f ? f.first+i : data.leaf;
    const path = data.paths?.[i] ?? data.path;
    const trace = at !== undefined && path ? pathTrace(cm, at, path) : undefined;
    return {cm, index:i, at, path, trace};
  });
  const [which, choose] = createSignal(0);
  const leaf = createMemo(() => outputs.find(o => {
    const ref = id().output(o.index);
    return p.selected === ref || p.selected === ref + "/path";
  }) ?? outputs[which()] ?? outputs[0]!);
  const selectedPath = () => id().output(leaf().index)+"/path";
  const progress = () => 12 * clamp((p.progress-closed)/(1-closed));
  const active = createMemo(() => Math.max(0, Math.min(11, Math.floor(
    p.selected === selectedPath() && !p.playing && p.offset>=0 ? p.offset/97 : progress()))));
  const inspect = (i:number, offset=0) => {
    choose(leaf().index);
    p.seek(closed + (1-closed)*(i+1)/12);
    p.select(selectedPath(), i*97+offset);
  };
  const children = createMemo(()=>{
    const {path,cm,trace} = leaf(), i = active(), step = path?.[i];
    if (!step || !trace) return [];
    const group = step.siblings.map((hash,j)=>({hash, offset:1+32*j}));
    group.splice(step.position,0,{hash:i===0 ? cm : trace[i-1]!, offset:0});
    return group;
  });

  return <>
    <Heading number="03" topic="tree" title={"outputs" in f?"Output commitments":"Proceeds"}>
      <span>Each hash combines one input with three siblings.</span>
    </Heading>
    <div class="sr-tree">
      <div class="sr-leaves">
        <For each={outputs}>{item=>
          <button aria-pressed={leaf()===item} title={item.cm} onClick={()=>{
            choose(item.index);
            p.select(id().output(item.index),0);
          }}>
            {item.at===undefined?"Output":"Leaf "+item.at} ↗
            <small>{short(item.cm)}</small>
          </button>
        }</For>
      </div>
      <div class="sr-path sr-glass" role="group" aria-label="Twelve TurboSHAKE256 levels">
        <For each={leaf().path} fallback={<span>No inclusion path in this snapshot.</span>}>{(step,i)=>{
          const level = i(), y = 13+step.position*14;
          const next = leaf().path![level+1];
          const out = next ? 13+next.position*14 : 34;
          return <button onClick={()=>inspect(level)} aria-pressed={active()===level}
            aria-label={`Level ${level+1}, input position ${step.position}. Inspect path bytes`}
            title={`Level ${level+1} · input ${step.position} · parent ${leaf().trace?.[level]}`}>
            <svg viewBox="0 0 52 68" aria-hidden="true">
              <path d={`M0 ${y}H8`} stroke={green} stroke-width="3"/>
              <For each={[0,1,2,3]}>{j=>{
                const a = j*14+13;
                return <>
                  <path d={`M8 ${a}C22 ${a} 17 34 32 34`} fill="none"
                    stroke={a===y ? green : "#d5955f"} stroke-width={a===y?3:1.6}/>
                  <circle cx="8" cy={a} r="4" stroke="#091e30" fill={a===y?green:"#e5b675"}/>
                  <circle cx="8" cy={a} r="1.8" fill={a===y?"white":"#3a2720"}/>
                </>;
              }}</For>
              <path d={`M32 34C44 34 40 ${out} 52 ${out}`} fill="none" stroke={green} stroke-width="3"/>
              <circle cx="32" cy="34" r="7" fill="#0b1a26" stroke="#edce8e" stroke-width="1.6"/>
              <circle cx="32" cy="34" r="4.5" fill={progress()>level ? green : "#28505c"}/>
              <circle cx="30.5" cy="32.5" r="1.5" fill="#fff" opacity=".7"/>
            </svg>
            {String(level+1).padStart(2,"0")}
          </button>;
        }}</For>
      </div>
      <button class="sr-root" onClick={()=>p.select(id().pool,1392+32*(f.pool.count%208))} title={f.pool.root}>
        Pool5 root ↗<strong>{short(f.pool.root)}</strong>
        <small>Slot {n(f.pool.slot)}</small>
        <Show when={leaf().trace}><span>{leaf().trace!.at(-1)===f.pool.root?"✓ Root matches":"Path mismatch"}</span></Show>
      </button>
    </div>
    <Show when={leaf().trace}>
      <div class="sr-hash">
        <span>Level {active()+1} · input {leaf().path![active()]!.position}</span>
        <div class="sr-children">
          <For each={children()}>{(input,j)=>
            <button title={input.hash} aria-label={`Input ${j()}, ${input.offset?"sibling":active()?"previous parent":"output"} ${input.hash}`}
              classList={{"sr-carried":!input.offset}} onClick={()=>{
                if(input.offset) inspect(active(),input.offset);
                else if(active()) inspect(active()-1);
                else p.select(id().output(leaf().index),0);
              }}>{input.hash.slice(0,6)}…</button>
          }</For>
        </div>
        <button class="sr-link" title={leaf().trace![active()]} onClick={()=>inspect(active())}>
          TurboSHAKE256 → {short(leaf().trace![active()]!)}
        </button>
      </div>
    </Show>
  </>;
}

function Verifier(p:{checks:number; total:number; close:number; jump:()=>void}) {
  const uid = createUniqueId();
  const metal = "url(#"+uid+"rim)";
  return <button class="sr-dial" title={p.total?"Jump to verification":"Inspect stage"} onClick={p.jump} aria-label={p.total?`${p.checks} of ${p.total} verification transactions. Jump to first verification`:"Inspect stage"}>
    <svg viewBox="0 0 226 150" preserveAspectRatio="none" aria-hidden="true">
      <defs>
        <linearGradient id={uid+"rim"} x2=".36" y2="1">
          <stop stop-color="#fffbe6"/><stop offset=".22" stop-color="#be9d67"/>
          <stop offset=".61" stop-color="#f9d996"/><stop offset="1" stop-color="#795035"/>
        </linearGradient>
        <radialGradient id={uid+"glass"} cx=".43" cy=".22" r=".81">
          <stop stop-color="#235787"/><stop offset=".85" stop-color="#081d30"/><stop offset="1" stop-color="#193753"/>
        </radialGradient>
      </defs>
      <For each={["M9 25C62 25 17 59 82 59","M9 75C38 75 47 97 84 80","M9 125C65 125 24 92 82 92","M165 75C198 75 173 109 201 109C226 109 193 75 218 75"]}>{(d,i)=>{
        const color=[sky,violet,green,amber][i()]!;
        return <g fill="none" stroke-linecap="round">
          <path d={d} stroke="#05101a" stroke-width="8" transform="translate(0 2)"/>
          <path d={d} stroke={color} stroke-width="5"/>
          <path d={d} stroke="white" stroke-width="1" opacity=".6" transform="translate(0 -1.2)"/>
          <Show when={i()===3 && p.close>0}>
            <path d={d} pathLength="100" stroke="#fffad2" stroke-width="5" stroke-dasharray="9 100" stroke-dashoffset={-91*p.close}/>
          </Show>
          <g transform={i()===3?"translate(218 75)":`translate(9 ${25+50*i()})`}>
            <circle r="8" cy="1" fill="#061623"/><circle r="7" fill={metal}/>
            <circle r="5.3" fill="#101927"/><circle r="3.4" fill={color}/>
            <circle r="1.3" cx="-1" cy="-1" fill="white"/>
          </g>
        </g>;
      }}</For>
    </svg>
    <svg viewBox="44 0 144 150" aria-hidden="true">
      <circle cx="116" cy="78" r="65" fill="#051a2d"/>
      <circle cx="116" cy="75" r="64" fill="#061828" stroke={metal} stroke-width="3"/>
      <circle cx="116" cy="75" r="56" stroke="#506071" fill="none" stroke-width="8"/>
      <circle cx="116" cy="75" r="56" fill="none" stroke={violet} transform="rotate(-90 116 75)"
        stroke-width="8" pathLength="1" stroke-dasharray={p.checks/Math.max(1,p.total)+" 1"}/>
      <circle cx="116" cy="75" r="56" stroke="#061828" fill="none" stroke-width="9" pathLength="48" stroke-dasharray=".23 .77"/>
      <circle cx="116" cy="75" r="48" fill={"url(#"+uid+"glass)"} stroke="#466880"/>
      <g text-anchor="middle" font-family="var(--mono)">
        <text x="116" y="54" font-size="12" fill={violet}>VERIFY</text>
        <text x="116" y="82" font-size={p.total>99?"17":"22"} fill="#fff6d6">{p.total?p.checks+"/"+p.total:"—"}</text>
        <text x="116" y="102" font-size="11" fill="#cbdfeb">transactions</text>
      </g>
    </svg>
  </button>;
}

export function Settlement(p:PlateProps) {
  // live-image keys each scene to its proof, including the two stages of a swap.
  const {bundle,proof} = p;
  const id = ids(bundle,proof);
  const fact = readStatement(bundle.data,bundle.signature);
  const paired = bundle.proofs.length===2;
  const tx = bundle.data.transaction;
  const balance = proof.kind==="funding" && "fundingReleased" in fact ? fact.fundingReleased : fact.released;
  const markers = "outputs" in fact ? [fact.marker, fact.marker1] :
    [fact.marker, ...("fundingMarkers" in fact ? fact.fundingMarkers.map(m=>m.marker) : [])];
  const receipt = hexToBytes(proof.receipt,80);
  const size = new DataView(receipt.buffer).getUint32(76,true);
  const root = statement(proof.words);
  const fields = [
    [0,8,"Tag","PQVERF02"],[8,40,"Key",short(proof.receipt.slice(16,80))],
    [40,72,"Root",short(proof.receipt.slice(80,144))],[72,80,"Info","Tier "+receipt[74]],
  ] as const;

  const {events:rows,checks,writes,units} = history(proof);
  const last = rows.length-1;
  const tick = () => clamp(p.progress/line)*last;
  const index = createMemo(()=>Math.max(0, Math.floor(tick()+1e-8)));
  const now = () => rows[index()]!;
  const close = () => clamp((p.progress-line)/(closed-line));
  const lookup = (i:number) => {
    const row=rows[i];
    if (!row) return;
    p.seek(last>0 ? line*i/last : line);
    if (row.end>row.begin) p.select(id.proof,row.begin);
    else if (row.phase==="settle") p.select(id.receipt,0);
    else p.select(id.stage);
  };
  const uid = createUniqueId();
  const peak = Math.max(1,...rows.map(r=>r.cu));
  const pitch = 600 / Math.max(1,rows.length);
  const cursor = ()=> (tick()+.5)*pitch;
  const level = (end:number) => 65-48*end/Math.max(1,size);
  const curve = "M0 65"+rows.map(r=>"V"+level(r.end)+"H"+pitch*(r.index+1)).join("");
  const first = rows.find(r=>r.phase==="verify");
  const byteRow = createMemo(()=>p.selected===id.proof ? rows.find(r=>r.begin<=p.offset && r.end>p.offset) : undefined);
  const scrub:JSX.EventHandler<SVGRectElement,PointerEvent> = e=>{
    if (e.type==="pointerdown" && e.isPrimary && e.button===0) e.currentTarget.setPointerCapture(e.pointerId);
    if (!e.currentTarget.hasPointerCapture(e.pointerId)) return;
    const rect = e.currentTarget.getBoundingClientRect();
    const row = Math.min(last,Math.floor(clamp((e.clientX-rect.left)/rect.width)*rows.length));
    // Publish bytes only when the gesture ends, keeping large proofs responsive.
    if (e.type==="pointerup") lookup(row);
    else if (last>0) p.seek(line*row/last);
  };
  function step(e:KeyboardEvent) {
    const i=index();
    const to = new Map([["Home",0],["End",last],["ArrowRight",i+1],["ArrowLeft",i-1],["ArrowUp",i+1],["ArrowDown",i-1]]);
    const dest=to.get(e.key);
    if (dest===undefined) return;
    e.preventDefault();
    e.stopPropagation();
    lookup(dest);
  }

  return <section class="sr im-settlement" aria-label="Proof staging, verification and settlement on Solana Devnet">
    <link rel="stylesheet" href={sheet}/>
    <Heading number="01" topic="stage" title={names[proof.kind]+" staging"}>
      <Show when={rows.length}>
        <button class="sr-link" onClick={()=>p.select(id.stage)}>{n(rows.length)} transactions · {writes} writes ↗</button>
        <span>Drag the trace or use ← →</span>
      </Show>
    </Heading>
    <Show when={rows.length} fallback={<div class="sr-missing">
      Stage history unavailable. <a href={"#explorer/"+bundle.signature}>Recover transactions in Explorer →</a>
    </div>}>
      <div class="sr-module">
        <div class="sr-recorder sr-glass">
          <div class="sr-row">
            <button onClick={()=>p.select(id.proof,0)}>Uploaded <strong>{n(now().end)} / {n(size)} B</strong></button>
            <button onClick={()=>p.select(id.stage)}>Compute <strong>{n(now().units)} CU</strong></button>
          </div>
          <svg viewBox="0 0 600 148" preserveAspectRatio="none" class="sr-scope" role="group" aria-label="Cumulative proof bytes, cyan write marks and compute units per transaction">
            <defs>
              <clipPath id={uid}><rect width={cursor()} height="148"/></clipPath>
              <linearGradient id={uid+"wash"} x2="0" y2="1">
                <stop stop-color={sky} stop-opacity=".43"/><stop offset="1" stop-color={sky} stop-opacity=".04"/>
              </linearGradient>
              <g id={uid+"series"}>
                <path d={curve+"V65Z"} fill={"url(#"+uid+"wash)"}/>
                <path d={curve} stroke={sky} stroke-width="2.4" fill="none"/>
                <For each={rows}>{r=>{
                  const h=Math.max(2.3,57*r.cu/peak);
                  return <>
                    {r.end>r.begin && <rect x={pitch*r.index} y="69" width={pitch*.81} height="4" fill={sky}/>}
                    <rect x={pitch*r.index} width={pitch*.81} y={134-h} height={h}
                      fill={r.phase==="verify"?violet:r.phase==="settle"?amber:sky}/>
                  </>;
                }}</For>
              </g>
            </defs>
            <path d="M0 17H600M0 41H600M0 65H600M0 77H600M0 106H600M0 135H600" stroke="#89aec54a"/>
            <For each={range(41)}>{i=>
              <path d={`M${15*i} 4v${i%4?4:9}M${15*i} 145v${i%4?-4:-9}`} stroke="#89aec5"/>
            }</For>
            <For each={range(11)}>{i=>
              <path d={`M${60*i} 13V136`} stroke="#79b3d058" stroke-dasharray="2 3"/>
            }</For>
            <use href={"#"+uid+"series"} opacity=".61"/>
            <use href={"#"+uid+"series"} clip-path={"url(#"+uid+")"}/>
            <Show when={byteRow()}>{b=>
              <rect x={pitch*b().index} width={pitch} y="14" height="121" fill={green} opacity=".45"/>
            }</Show>
            <path d={`M${cursor()} 4V145`} stroke={amber} stroke-width="1.7"/>
            <path d={`M${cursor()-6} 1h12l-6 10Z`} fill={amber}/>
            <circle cx={cursor()} cy={level(now().end)} r="4.4" fill="#fffce2" stroke={amber} stroke-width="2"/>
            <rect width="600" height="148" fill="transparent" cursor="ew-resize" class="im-scrub"
              role="slider" tabindex="0" aria-label="Staging transaction" aria-valuemin={1} aria-valuemax={rows.length}
              aria-valuenow={index()+1} aria-valuetext={`Transaction ${index()+1}, ${now().label}, ${now().end} bytes staged, ${now().cu} compute units`}
              onPointerDown={scrub} onPointerMove={scrub} onPointerUp={scrub} onKeyDown={step}/>
          </svg>
          <div class="sr-row sr-scale">
            <span title="Cyan dashes mark transactions that wrote proof bytes">Writes · CU/tx</span>
            <Show when={first}>{r=>
              <button onClick={()=>lookup(r().index)}>Verify from {n(r().end)} B</button>
            }</Show>
            <button title="Jump to the closing transaction" onClick={()=>lookup(last)}>Total {n(units)} CU →</button>
          </div>
        </div>
        <div class="sr-tx">
          <div class="sr-row">
            <span class="sr-counter">TX <b>{String(index()+1).padStart(String(rows.length).length,"0")}</b> / {rows.length}</span>
            <span>+{now().tx.blockTime-rows[0]!.tx.blockTime} s</span>
          </div>
          <div class="sr-row">
            <strong>{now().label}</strong>
            <a href={explorerTransactionUrl(now().tx.signature)} target="_blank" rel="noreferrer">Slot {now().tx.slot} ↗</a>
          </div>
          <button class="sr-key" onClick={()=>lookup(index())}>{now().end>now().begin?
            "Bytes "+n(now().begin)+"–"+n(now().end-1)+" ↗":now().phase==="settle"?"80-byte receipt ↗":"Stage account ↗"}</button>
          <dl>
            <div><dt>This transaction</dt><dd>{n(now().cu)} CU</dd></div>
            <div><dt>Fee</dt><dd>{n(now().fee)} lamports</dd></div>
            <div><dt>Fees to date</dt><dd>{n(now().fees)} lamports</dd></div>
            <div><dt>In stage</dt><dd>{now().stage===undefined?"—":n(now().stage!)+" lamports"}</dd></div>
          </dl>
        </div>
      </div>
    </Show>
    <Heading number="02" topic="receipt" title="Verify & close">
      <span>{root===proof.receipt.slice(80,144)?"Indexed words match the receipt root.":"Statement root mismatch."}</span>
      <Show when={paired}>
        <button class="sr-link" onClick={()=>p.stage(proof.kind==="funding"?"fill":"funding")}>
          {proof.kind==="funding"?"View fill":"View funding"} ↗
        </button>
      </Show>
    </Heading>
    <div class="sr-module">
      <div class="sr-board sr-glass">
        <div class="sr-inputs">
          <For each={[
            [id.proof,"Proof",n(size)+" B"],
            [id.key,"Frozen key",short(proof.receipt.slice(16,80))],
            [id.statement,"Public inputs",proof.words.length/8+" words"],
          ] as const}>{([ref,name,value],i)=>
            <button aria-pressed={p.selected===ref} onClick={()=>p.select(ref,0)}>
              <span>{name} ↗<strong>{value}</strong></span>
              <svg viewBox="0 0 110 50" preserveAspectRatio="none" aria-hidden="true">
                <g transform={i()===2?"translate(0 50) scale(1 -1)":""}>
                  <path fill="none" stroke="#c89160" stroke-width="3" d="M8 25C40 25 19 8 50 8H69C97 8 74 25 111 25"/>
                  <path fill="none" stroke="#edb87f" stroke-width="1.7" d="M8 33C39 33 33 17 53 17H65C80 17 78 33 100 33"/>
                  <circle cx="8" cy="25" r="4" fill="#ebca8b"/><circle cx="8" cy="25" r="1.8" fill="#0f2330"/>
                  <circle cx="100" cy="33" r="3.4" fill="#f7daad"/>
                </g>
              </svg>
            </button>
          }</For>
        </div>
        <Verifier checks={now()?.checks??0} total={checks} close={close()}
          jump={()=>first?lookup(first.index):p.select(id.stage)}/>
        <div class="sr-tape">
          <div><i class="sr-lamp" classList={{"sr-lit":close()===1}}/>Receipt · 80 B</div>
          <For each={fields}>{([start,end,label,value])=>
            <button title={`${label} · bytes ${start}–${end-1} · ${proof.receipt.slice(2*start,2*end)}`}
              aria-pressed={p.selected===id.receipt && start<=p.offset && p.offset<end}
              onClick={()=>p.select(id.receipt,start)}>
              <span>{String(start).padStart(2,"0")}</span> {label} <b>{value}</b>
            </button>
          }</For>
        </div>
      </div>
      <div class="sr-effects">
        <button class="sr-link" onClick={()=>p.select(id.tx)}>Close · slot {tx.slot} ↗</button>
        <span>Stage balance at close</span>
        <strong>{n(balance)} → 0 lamports</strong>
        <div class="sr-markers">
          Spent markers
          <For each={markers}>{(address,i)=>
            <button aria-label={"Inspect nullifier "+(i()+1)} title={address} aria-pressed={p.selected===id.marker(i()+1)}
              onClick={()=>p.select(id.marker(i()+1),0)}>{i()+1}</button>
          }</For>
        </div>
        <strong>{n(fact.retained)} lamports retained</strong>
      </div>
    </div>
    <Show when={paired}>
      <div class="sr-pair">Funding and fill share one close. Each stage total includes the same {n(tx.meta.fee)} lamport fee. Retained funds cover both stages.</div>
    </Show>
    <Membership {...p} fact={fact}/>
  </section>;
}
