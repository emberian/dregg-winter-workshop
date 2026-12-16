import { createEffect, createMemo, createSignal, For, Show } from "solid-js";
import { proofLayout } from "../proof-layout";
import { ids, type PlateProps } from "./types";
import { repoCode } from "./code-ref";
import sheet from "./fold-lanes.css?url";

const lanes = Array.from({length:32}, (_, i) => i);
const two = (i:number) => String(i).padStart(2, "0");
const bits = (n:bigint, lane:number) => Number(n >> BigInt(lane * 2) & 3n);

// dsig-solana-wire/src/field.rs::mul_x0_u64. Each disjoint bit pair
// represents lo + hi·X₀. X₀² = 1 + X₀, so no carry crosses a lane.
function multiply(x:bigint) {
  const mask = 0x5555_5555_5555_5555n;
  const lo = x & mask, hi = (x >> 1n) & mask;
  const shifted = (lo ^ hi) << 1n;
  return {mask, lo, hi, shifted, product:hi | shifted};
}

const source = (file:string, name:string, from:number, to:number) => repoCode({
  path:"dsig-v2/crates/dsig-solana-wire/src/" + file + ".rs", name, from, to,
  language:"Rust", scope:"Everyday80", revision:"27354be1925c9ca0c1a270ae70bff58bd407b4f1",
});

// One copy per lane on the scope. Left terminal is the high bit.
// The gap at the crossover distinguishes the jumper from a branch.
function Trace(p:{b:number; product:number}) {
  return <svg viewBox="0 0 24 84" aria-hidden="true">
    <g stroke-width="1.4" fill="none">
      <path classList={{live:!!(p.b & 2)}} d="M6 8V24C6 37 18 37 18 50V76M6 24V48"/>
      <path d="M18 8V24C18 37 8 37 8 48" stroke="#102d50" stroke-width="4"/>
      <path classList={{live:!!(p.b & 1)}} d="M18 8V24C18 37 8 37 8 48"/>
      <path classList={{live:!!(p.product & 2)}} d="M6 55V76"/>
    </g>
    <circle cx="6" cy="24" r="1.8" classList={{on:!!(p.b & 2)}}/>
    <circle cx="6" cy="51" r="4.2" stroke="#94b2c9" fill="#102d50"/>
    <path d="M3 51h6M6 48v6" stroke="#d6ebf2"/>
    <For each={[6,18]}>{(x,i) => <>
      <circle class="fl-input" cx={x} cy="8" r="3.9" classList={{on:!!(p.b & (2 >> i()))}}/>
      <circle class="fl-output" cx={x} cy="76" r="3.9" classList={{on:!!(p.product & (2 >> i()))}}/>
    </>}</For>
  </svg>;
}

function Probe(p:{a:number; b:number; product:number; out:number}) {
  function port(x:number, y:number, value:()=>number, color:string) {
    return <g transform={`translate(${x} ${y})`}>
      <circle r="12" stroke={color} stroke-width="2" fill={value() ? color : "#102d50"}/>
      <text y="5" fill={value() ? "#092038" : "#fcfbef"}>{value()}</text>
    </g>;
  }
  return <svg viewBox="0 0 316 130" class="fl-probe" aria-hidden="true">
    <g text-anchor="middle">
      <text x="25" y="17">B</text><text x="156" y="17">X₀·B</text>
      <text x="210" y="17">A</text><text x="290" y="17">OUT</text>
      <text x="6" y="50" font-size="11">H</text><text x="6" y="108" font-size="11">L</text>
      <g fill="none" stroke-width="2">
        <path classList={{live:!!(p.b & 2)}} d="M25 46H99M53 46C78 46 80 104 119 104H156"/>
        <path d="M25 104H53C80 104 80 53 99 53" stroke="#102d50" stroke-width="7"/>
        <path classList={{live:!!(p.b & 1)}} d="M25 104H53C80 104 80 53 99 53"/>
        <path classList={{live:!!(p.product & 2)}} d="M109 46H156"/>
      </g>
      <circle cx="53" cy="46" r="3" classList={{on:!!(p.b & 2)}}/>
      <For each={[46,104]}>{(y,i)=>{
        const bit = (n:number) => (n >> (1-i())) & 1;
        return <>
          <g fill="none" stroke-width="2">
            <path classList={{live:!!bit(p.product)}} d={`M156 ${y}H172c14 0 14 20 31 20h19c15 0 14 -15 24 -15`}/>
            <path classList={{live:!!bit(p.a)}} d={`M210 ${y}H248`}/>
            <path classList={{live:!!bit(p.out)}} d={`M260 ${y}H290`}/>
          </g>
          <text x="253" y={y+6} class="fl-xor">⊕</text>
          {port(25, y, ()=>bit(p.b), "#ffcc73")}
          {port(156, y, ()=>bit(p.product), "#60e2ed")}
          {port(210, y, ()=>bit(p.a), "#ffcc73")}
          {port(290, y, ()=>bit(p.out), "#f4f5be")}
        </>;
      }}</For>
      <text x="104" y="52" class="fl-xor">⊕</text>
    </g>
  </svg>;
}

export function FoldLanes(p:PlateProps) {
  const ring = createMemo(() => {
    const proof = p.proof.proof;
    if (!proof) return;
    // The adjacent Argument plate already reports any framing failure.
    try {
      const part = proofLayout(proof,p.proof.receipt)[4];
      if (part?.children?.length === 64)
        return {part, data:new DataView(proof.buffer,proof.byteOffset,proof.byteLength)};
    } catch { return; }
  });
  return <Show when={ring()} keyed>{({part,data})=>{
    const id = ids(p.bundle,p.proof).proof;
    const [pair, setPair] = createSignal(0);
    const [limb, setLimb] = createSignal(0);
    const [lane, setLane] = createSignal(0);
    const start = () => part.start + pair()*48 + limb()*8;
    const a = createMemo(()=>data.getBigUint64(start(),true));
    const b = createMemo(()=>data.getBigUint64(start()+24,true));
    const steps = createMemo(()=>multiply(b()));
    const product = () => steps().product;
    const out = createMemo(()=>a() ^ product());
    const probe = (word:bigint) => bits(word,lane());
    function register(label:string, word:()=>bigint) {
      const digits = createMemo(()=>word().toString(16).padStart(16,"0"));
      const nibble = () => 15 - (lane()>>1);
      return <div classList={{"fl-product":word===product,"fl-result":word===out}}>
        <span>{label}</span>
        <code>{digits().slice(0,nibble())}<mark>{digits()[nibble()]}</mark>{digits().slice(nibble()+1)}</code>
        <span>{probe(word()).toString(2).padStart(2,"0")}</span>
      </div>;
    }

    // Follow the 64 positions of the ring switch in Argument. Only explicit
    // byte links open the inspector, which scrolls into view on small screens.
    createEffect(()=>{
      if (p.selected !== id || p.offset < part.start || p.offset >= part.end) return;
      const at = p.offset - part.start;
      setPair(Math.floor(at/48));
      setLimb(Math.floor((at%24)/8));
      setLane(i => 4 * (at%8) + i%4);
    });
    createEffect(()=>{
      if (p.progress >= .46 && p.progress < .57)
        setPair(Math.min(31,Math.floor((p.progress-.46)*32/.11)));
    });
    function choose(index:number, word:number) {
      setPair((index+32)%32);
      setLimb(word);
      p.seek(.46 + .11*(pair()+.5)/32);
    }
    function link(side:number) {
      const at = () => start() + side*24 + Math.floor(lane()/4);
      return <button type="button" title={"Inspect proof byte " + at()}
        aria-label={"Inspect "+ (side ? "B" : "A") +" at proof byte "+at()}
        onClick={()=>{p.seek(.46 + .11*(pair()*2+side+.5)/64); p.select(id,at());}}>
        {side ? "B" : "A"} @ {at()} ↗
      </button>;
    }
    const keys:HTMLButtonElement[] = [];
    function selectLane(i:number) {
      if (p.playing) choose(pair(),limb());
      setLane(i);
    }

    return <section class="fold-lanes" aria-label="Ring switch bit lanes">
      <link rel="stylesheet" href={sheet}/>
      <header>
        <div><span class="fl-label">Ring switch　/　First pass</span>
          <h2>32 lanes in one word</h2></div>
        <div class="fl-keys">
          <span class="fl-label">Pair</span>
          <button type="button" aria-label="Previous pair" onClick={()=>choose(pair()-1,limb())}>−</button>
          <output>{two(pair()*2)} · {two(pair()*2+1)}</output>
          <button type="button" aria-label="Next pair" onClick={()=>choose(pair()+1,limb())}>+</button>
        </div>
        <div class="fl-keys"><span class="fl-label">Word</span>
          <For each={[0,1,2]}>{i=><button type="button" aria-label={"Word "+i} aria-pressed={i===limb()}
            onClick={()=>choose(pair(),i)}>{i}</button>}</For>
        </div>
      </header>
      <p>The verifier groups 64 proof values into pairs A and B. For each of their three 64-bit words,
        it multiplies B by X₀ and XORs the result with A. Pick a lane to follow two bits.</p>
      <div class="fl-glass">
        <div class="fl-scale"><span>B · input</span><span>Lit = 1　/　Dark = 0</span></div>
        <div class="fl-bank" role="group" aria-label="Two-bit lanes, use arrow keys to move">
          <For each={lanes}>{i=>
            <button type="button" ref={el=>{keys[i]=el;}} aria-label={"Lane "+i}
              aria-pressed={lane()===i} tabindex={lane()===i?0:-1} onClick={()=>selectLane(i)}
              onKeyDown={e=>{
                const next = e.key==="ArrowRight" ? (i+1)%32 : e.key==="ArrowLeft" ? (i+31)%32 :
                  e.key==="Home" ? 0 : e.key==="End" ? 31 : undefined;
                if(next===undefined) return;
                e.preventDefault(); selectLane(next); keys[next]?.focus();
              }}>
              <span>{two(i)}</span>
              <Trace b={bits(b(),i)} product={bits(product(),i)}/>
            </button>
          }</For>
        </div>
        <div class="fl-scale"><span>X₀·B · product</span><span>High bit left</span></div>
        <div class="fl-detail">
          <div>
            <div class="fl-scale"><span>Lane {two(lane())}</span><span>Bits {lane()*2+1} / {lane()*2}</span></div>
            <Probe a={probe(a())} b={probe(b())} product={probe(product())} out={probe(out())}/>
          </div>
          <div>
            <div class="fl-scale"><span>Word · hex</span><span>Lane · binary</span></div>
            <div class="fl-words" aria-live={p.playing?"off":"polite"}>
              {register("B", b)}
              {register("X₀·B", product)}
              {register("A", a)}
              {register("OUT", out)}
            </div>
          </div>
        </div>
      </div>
      <div class="fl-read">
        <span>B’s high bit becomes the low bit. The new high bit is the XOR (⊕) of both.</span>
        <div class="fl-keys">{link(0)}{link(1)}</div>
      </div>
      <details>
        <summary>Inside the CPU word · masks and shifts</summary>
        <p>Each lane holds lo + hi·X₀. Since X₀² = 1 + X₀, the product is hi + (lo ⊕ hi)·X₀.
          The alternating mask keeps all 32 lanes separate. Each line operates on the whole word at once.</p>
        <div class="fl-glass">
          <div class="fl-scale"><span>Register · hex</span><span>Lane {two(lane())} · binary</span></div>
          <div class="fl-words fl-steps">
            {register("M", ()=>steps().mask)}
            {register("lo = B & M", ()=>steps().lo)}
            {register("hi = (B >> 1) & M", ()=>steps().hi)}
            {register("S = (lo ^ hi) << 1", ()=>steps().shifted)}
            {register("P = hi | S", product)}
            {register("OUT = A ^ P", out)}
          </div>
        </div>
        <p>The diagram recomputes these Rust operations in JavaScript. The highlighted hex digit holds
          two lanes. The proof stores each word low byte first.</p>
      </details>
      <footer>
        <span>SIMD within a register (SWAR) · Single-threaded Wasm verifier</span>
        <a href={source("field","mul_x0_u64",339,346)} target="_blank" rel="noopener noreferrer">Rust · multiply ↗</a>
        <a href={source("slab","fold_hex_in_scratch",1130,1173)} target="_blank" rel="noopener noreferrer">Rust · fold ↗</a>
      </footer>
    </section>;
  }}</Show>;
}
