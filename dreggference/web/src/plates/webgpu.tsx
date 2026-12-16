import { createMemo, createSignal, createUniqueId, For, type JSX } from "solid-js";
import css from "./webgpu.css?url";

// Public geometry only. See buyer-wasm/gpu/worker.js and adjoint.wgsl at this revision.
const source = "https://github.com/emberian/dregg-winter-workshop/blob/fabeab3a029347bab01e2a26c3262733820ab1aa/";
const gpu = source + "dreggference/web/buyer-wasm/gpu/";
const shader = gpu + "adjoint.wgsl#L";
const rust = source + "hfhss/crates/dark-pouw/src/stream_reinspire.rs#L6433-L6461";
const N = 2048, WG = 256, batch = 4, steps = 64;
const range = (n:number) => Array.from({length:n}, (_,i)=>i);
const fmt = (n:number) => n.toLocaleString("en-US");
const padded = (n:number, digits:number) => String(n).padStart(digits, "0");
const slots = range(N/WG);

function Source(p:{url:string; children:JSX.Element}) {
  return <a href={p.url} target="_blank" rel="noopener noreferrer">{p.children} ↗</a>;
}

// The 16×16 pad is just an address picker for local_invocation_index.
// The kernel dispatches a one-dimensional workgroup.
function ThreadPad(p:{lane:number; select:(n:number)=>void}) {
  const id = createUniqueId();
  const x = () => 6 + 12*(p.lane % 16);
  const y = () => 6 + 12*Math.floor(p.lane / 16);
  const pick = (e:PointerEvent & {currentTarget:SVGSVGElement}) => {
    const box = e.currentTarget.getBoundingClientRect();
    const cell = (v:number) => Math.max(0, Math.min(15, Math.floor(16*v)));
    p.select(cell((e.clientY-box.top)/box.height)*16 + cell((e.clientX-box.left)/box.width));
  };
  return <svg viewBox="0 0 192 192" class="gpu-pad" aria-hidden="true"
    onPointerDown={e=>{ e.currentTarget.setPointerCapture(e.pointerId); pick(e); }}
    onPointerMove={e=>{ if (e.currentTarget.hasPointerCapture(e.pointerId)) pick(e); }}>
    <defs>
      <radialGradient id={id+"-stud"} cx=".33" cy=".28" r=".78">
        <stop stop-color="#fff4c7"/><stop offset=".31" stop-color="#cca275"/>
        <stop offset=".65" stop-color="#785642"/><stop offset=".86" stop-color="#c59b62"/>
        <stop offset="1" stop-color="#362520"/>
      </radialGradient>
      <pattern id={id+"-pads"} patternUnits="userSpaceOnUse" width="12" height="12">
        <path d="M0 6H12M6 0V12" stroke="#84a4ca" stroke-opacity=".25"/>
        <circle cx="6" cy="6" r="3.3" fill={"url(#"+id+"-stud)"}/>
        <circle cx="6" cy="6" r="1.5" fill="#071934"/>
      </pattern>
    </defs>
    <rect width="192" height="192" fill={"url(#"+id+"-pads)"}/>
    <path d={`M0 ${y()}H192M${x()} 0V192`} stroke="#ffc366" stroke-opacity=".57"/>
    <path d={`M${x()} ${y()}H192`} stroke="#ffe399" stroke-width="2"/>
    <circle cx={x()} cy={y()} r="5.1" class="gpu-bulb" fill="#ffd672"/>
    <circle cx={x()-1} cy={y()-1} r="2.5" fill="#fffdeb"/>
  </svg>;
}

// Each invocation contributes at signed_slot(t + 256*j, neg).
// Keep the output sockets in ascending order so the reversal is visible.
function FanOut(p:{lane:number; neg:boolean; slot:number; select:(j:number)=>void}) {
  const id = createUniqueId();
  const y = (j:number) => 43+j*24;
  const at = (j:number) => p.lane + j*WG;
  const row = (j:number) => p.neg ? slots.length-1-j : j;
  const dest = (j:number) => p.neg ? N-1-at(j) : at(j);
  const route = (j:number) => `M143 ${y(j)}H151C${183+j*4} ${y(j)} ${214+j*4} ${y(row(j))} 261 ${y(row(j))}H269`;
  return <svg viewBox="0 0 358 244" role="group" aria-label="Choose a slot to trace its contribution">
    <defs>
      <linearGradient id={id+"-foil"}>
        <stop stop-color="#e3aa61"/><stop offset=".3" stop-color="#ffeab2"/>
        <stop offset=".55" stop-color="#c38542"/><stop offset=".85" stop-color="#ffdf94"/>
        <stop offset="1" stop-color="#ffeac4"/>
      </linearGradient>
      <g id={id+"-pin"}>
        <circle r="5" fill={"url(#"+id+"-foil)"} stroke="#04172f"/>
        <circle r="2.4" fill="#0c2034"/><path d="M-3 -2l2 -1" stroke="#fffbd8"/>
      </g>
    </defs>
    <g class="gpu-print" text-anchor="middle">
      <text x="23" y="18">T</text><text x="103" y="18">SLOT</text>
      <text x="212" y="18">{p.neg?"2047 − s":"s"}</text><text x="310" y="18">ADJOINT</text>
    </g>
    <path d="M6 28H340M6 226H340" stroke="#7396bf" opacity=".58"/>
    <For each={slots}>{j=>
      <g>
        <path d={`M22 127C54 127 32 ${y(j)} 69 ${y(j)}`} fill="none" stroke={"url(#"+id+"-foil)"} stroke-width="2"/>
        <use href={"#"+id+"-pin"} x="69" y={y(j)}/>
        <text x="106" y={y(j)+5} fill="#ffdc94" text-anchor="middle">{padded(at(j),4)}</text>
        <path d={route(j)} fill="none" stroke="#0a2146" stroke-width="6"/>
        <path d={route(j)} fill="none" stroke={p.neg?"url(#"+id+"-foil)":"#efc17d"} stroke-width="2.2"/>
        <use href={"#"+id+"-pin"} x="143" y={y(j)}/>
        <use href={"#"+id+"-pin"} x="269" y={y(j)}/>
        <text x="305" y={y(j)+5} fill="#9fffe7" text-anchor="middle">{padded(dest(row(j)),4)}</text>
        <circle cx="341" cy={y(j)} r="3" stroke="#6389a8" fill="#0b233d"/>
      </g>
    }</For>
    <path d={route(p.slot)} fill="none" stroke="#09203b" stroke-width="7"/>
    <path d={route(p.slot)} fill="none" stroke="#9bffe0" stroke-width="3"/>
    <circle cx="341" cy={y(row(p.slot))} r="5" class="gpu-bulb" fill="#84ffce"/>
    <For each={slots}>{j=>
      <g role="button" tabindex="0" aria-pressed={j===p.slot} aria-label={`Slot ${at(j)} to adjoint index ${dest(j)}`}
        onClick={()=>p.select(j)}
        onKeyDown={e=>{if (e.key===" " || e.key==="Enter") {e.preventDefault();p.select(j);}}}>
        <rect x="62" y={y(j)-11} width="87" height="22" rx="4"/>
      </g>
    }</For>
    <circle cx="21" cy="127" r="18" stroke={"url(#"+id+"-foil)"} stroke-width="2" fill="#071a37"/>
    <text x="21" y="132" text-anchor="middle" fill="#ffdf9d">{padded(p.lane,3)}</text>
  </svg>;
}

// One pair of contributions per block to the same output coordinate.
function Reduction(p:{blocks:number; index:number}) {
  // The browser accepts up to 16 blocks. Route the ninth pair and beyond
  // into the same sum from below so the individual signs stay readable.
  return <svg viewBox={p.blocks>8?"0 -5 240 120":"0 -5 240 77"} aria-hidden="true">
    <For each={range(p.blocks)}>{b=>{
      const count = () => b<8 ? Math.min(p.blocks,8) : p.blocks-8;
      const x = () => 120+(b%8-(count()-1)/2)*Math.min(40,240/count());
      return <g>
        <g transform={b<8?undefined:"translate(0 110) scale(1 -1)"}>
          <path d={`M${x()-8} 19Q${x()-8} 29 ${x()} 29Q${x()+8} 29 ${x()+8} 19M${x()} 29C${x()} 44 120 34 120 48`}
            stroke="#ffe3a0" fill="none" stroke-width="1.6"/>
          <circle cx={x()-8} cy="19" r="3" fill="#ffcd70"/>
          <circle cx={x()+8} cy="19" r="3" fill="#84ffce"/>
        </g>
        <text x={x()-8} y={b<8?12:109} fill="#ffcd70" text-anchor="middle">+</text>
        <text x={x()+8} y={b<8?12:109} fill="#84ffce" text-anchor="middle">−</text>
      </g>;
    }}</For>
    <path d="M134 55H157" stroke="#f7d391" stroke-width="2"/>
    <circle cx="120" cy="55" r="13" fill="#092041" stroke="#f7d391"/>
    <text x="120" y="60" fill="#fff5d9" text-anchor="middle">Σ</text>
    <circle cx="157" cy="55" r="3" fill="#84ffce" class="gpu-bulb"/>
    <text x="168" y="60" fill="#9fffe7">[{padded(p.index,4)}]</text>
  </svg>;
}

type Props = { layer?:number; matrix?:number; shape?:{k:number;n:number;name:string} };
export function WebGpuPlate(props:Props = {}) {
  const [lane, setLane] = createSignal(37);
  const [slot, setSlot] = createSignal(2);
  const input = () => lane()+slot()*WG;
  const [neg, setNeg] = createSignal(true);
  const index = () => neg()?N-1-input():input();
  const shape = () => props.shape ?? {k:N,n:12288,name:"Gate | up"};
  const blocks = () => Math.ceil(shape().n/N);
  const batches = createMemo(()=>range(Math.ceil(blocks()/batch)).map(i=>Math.min(batch,blocks()-i*batch)));
  const groups = (factor:number) => batches().map(b=>fmt(b*factor)).join(" + ");
  const polys = () => 8+Math.ceil(shape().k/N);
  const dispatches = () => 1 + (2 + N/2/steps)*batches().length;
  return <section class="gpu-plate" aria-label="WebGPU private check setup">
    <link rel="stylesheet" href={css}/>
    <div class="gpu-title">
      <div class="gpu-print">Buyer · Optional WebGPU setup</div>
      <div class="gpu-print">Schematic · R1 / Everyday80</div>
    </div>
    <h2>How the browser prepares private checks</h2>
    <p>The buyer draws two secret probes for each of 96 projections. Its local GPU can compute the masks
      and adjoints used to check the worker’s replies. The GPU sees the probes, never the prompt.
      The recorded run used CPU setup.</p>
    <div class="gpu-board">
      <div class="gpu-tracer">
        <div class="gpu-lane">
          <label class="gpu-print">Thread {padded(lane(),3)} / 255
            <input type="range" min="0" max={WG-1} step="1" value={lane()} aria-label="Local thread index"
              onInput={e=>setLane(e.currentTarget.valueAsNumber)}/>
          </label>
          <ThreadPad lane={lane()} select={setLane}/>
        </div>
        <div class="gpu-map">
          <div class="gpu-sign" role="group" aria-label="Chain sign">
            <button type="button" aria-pressed={!neg()} onClick={()=>setNeg(false)}>+ Positive</button>
            <button type="button" aria-pressed={neg()} onClick={()=>setNeg(true)}>− Negative</button>
          </div>
          <FanOut lane={lane()} neg={neg()} slot={slot()} select={setSlot}/>
        </div>
        <p>Pick a thread, a slot and a sign. Each thread visits eight slots, 256 apart.{" "}
          <span aria-live="polite">Slot {input()} writes to index {index()} for both probes.
            Thread {WG-1-lane()} supplies the opposite sign at that index.</span></p>
      </div>
      <div class="gpu-plan">
        <div class="gpu-print">Projection {padded(4*(props.layer??0)+(props.matrix??2)+1,2)} · {shape().name}</div>
        <strong>{fmt(shape().k)} × {fmt(shape().n)}</strong>
        <p>{blocks()} output {blocks()===1?"block":"blocks"} · {Math.min(batch,blocks())*N*N*8/2**20} MiB scratch
          {shape().n%N!==0?" · "+fmt(blocks()*N-shape().n)+" padded columns":""}</p>
        <div class="gpu-print">Groups per dispatch{batches().length>1?" · by batch":""}</div>
        <dl>
          <div><dt><Source url={shader+"104-L115"}>Prepare</Source></dt><dd>{polys()}</dd></div>
          <div><dt><Source url={shader+"117-L143"}>Columns</Source></dt><dd>{groups(N)}</dd></div>
          <div><dt><Source url={shader+"145-L153"}>Rows</Source></dt><dd>{groups(N)}</dd></div>
          <div><dt><Source url={shader+"155-L219"}>Chain</Source></dt><dd>{groups(2)}</dd></div>
        </dl>
        <p>Each workgroup has 256 threads. After preparation, each batch of up to four blocks runs columns,
          rows, then 16 chain passes of 64 steps each.</p>
        <Source url={gpu+"worker.js#L50-L115"}>{dispatches()} dispatches in all</Source>
      </div>
    </div>
    <div class="gpu-fold">
      <Reduction blocks={blocks()} index={index()}/>
      <div><div class="gpu-print">Rust · Reduction</div>
      <p>For each probe, digit and slot, Rust adds {blocks()*2} contributions
        ({blocks()} {blocks()===1?"block":"blocks"} × 2 signs) modulo the 58-bit prime, then applies
        a transposed transform. The CPU independently checks one full matrix. <Source url={rust}>Read the fold</Source></p></div>
    </div>
  </section>;
}
