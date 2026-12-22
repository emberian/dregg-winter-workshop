import { watchWidth } from "./measure";
import { createEffect, createMemo, createSignal, createUniqueId, onMount, For, Show } from "solid-js";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { bytesToHex, concatBytes, u32le } from "../encoding";
import { proofLayout, proofShape, type ProofPart } from "../proof-layout";
import { ids, type PlateProps } from "./types";
import { CodeRef, repoCode } from "./code-ref";

const cyan = "#68e2ff", violet = "#c3adff", green = "#74efb8", gold = "#ffcf80", orange = "#ff9661";
const ink = "#fff5d8", background = "#0c2c49", rule = "#345371";
const fmt = (n: number) => n.toLocaleString("en-US");
const range = (length: number) => Array.from({length}, (_, i) => i);
const size = (p: ProofPart) => p.end - p.start;
const time = (t: number, start: number, end: number) => Math.max(0, Math.min((t - start) / (end - start), 1));
const hex = (n: number) => n.toString(16).padStart(2, "0");
const hit = (p: ProofPart, at: number) => p.start <= at && at < p.end;
const span = (p: ProofPart) => `bytes ${fmt(p.start)}–${fmt(p.end - 1)}`;

// One tab stop per grid. Move across the individual proof elements with
// the arrow keys, then press Enter to inspect a message without reloading.
type Grid = { name: string; first: boolean; across: number; down: number };
function target(label: string, action: () => void, grid?: Grid) {
  return {
    role: "button" as const, tabindex: grid && !grid.first ? -1 : 0, "aria-label": label,
    class: "arg-hit", cursor: "pointer", "data-arg-grid": grid?.name,
    onClick: action,
    onKeyDown: (e: KeyboardEvent) => {
      if (e.key === "Enter" || e.key === " ") { e.preventDefault(); action(); }
      if (!grid || !(e.currentTarget instanceof SVGGElement)) return;
      const step = e.key === "ArrowLeft" ? -grid.across : e.key === "ArrowRight" ? grid.across :
        e.key === "ArrowUp" ? -grid.down : e.key === "ArrowDown" ? grid.down : 0;
      if (!step) return;
      e.preventDefault();
      const cells = [...e.currentTarget.ownerSVGElement!.querySelectorAll<SVGGElement>(`[data-arg-grid="${grid.name}"]`)];
      const next = cells[cells.indexOf(e.currentTarget) + step];
      if (next) {
        for (const cell of cells) cell.tabIndex = cell === next ? 0 : -1;
        next.focus();
      }
    },
  };
}

// A WPRG payload in the frozen D12 key is length || WPRG || empty ShoutRead.
// Bin the actual CSR term indices. These are public dependencies, not values
// from a private witness. Record one example term for each occupied bin.
function wiring(key?: Uint8Array) {
  if (!key || key.length < 48) return;
  const view = new DataView(key.buffer, key.byteOffset, key.length);
  const read = (i: number) => view.getUint32(i, true);
  if (read(0) + 8 !== key.length || read(4) !== 0x47525057 || read(8) !== 1 || read(32) || read(key.length - 4)) return;
  const rows = read(28), words = read(12), terms = read(36);
  const offsets = 40 + 24 * rows, start = offsets + 4 * (3 * rows + 1);
  if (!words || !rows || words > 16384 || rows > 16384 || start + 6 * terms + 4 !== key.length) return;
  const bins = 32;
  const sides = ["A", "B", "C"].map((label, i) => ({
    label, color: [cyan, violet, green][i]!, at: -1, count: 0,
    bins: new Uint32Array(bins * bins), first: new Map<number,number>(), paths: ["", "", "", ""],
  }));
  let term = 0;
  for (let row = 0; row < rows; row++) {
    const y = Math.floor(row * bins / rows) * bins;
    for (let i = 0; i < 3; i++) {
      const side = sides[i]!, stop = read(offsets + (3 * row + i + 1) * 4);
      if (stop < term || stop > terms) return;
      if (side.at < 0 && stop > term) side.at = start + 6 * term;
      side.count += stop - term;
      for (; term < stop; term++) {
        const word = read(start + 6 * term);
        if (word >= words) return;
        const bin = y + Math.floor(word * bins / words);
        if (!side.bins[bin]) side.first.set(bin, start + 6 * term);
        side.bins[bin] = side.bins[bin]! + 1;
      }
    }
  }
  if (term !== terms) return;
  for (const side of sides) {
    side.bins.forEach((n, i) => {
      if (n) side.paths[Math.min(3, Math.floor(Math.log2(n) / 3))] +=
        `M${i % bins * 3} ${Math.floor(i / bins) * 3}h2.7v2.7h-2.7z`;
    });
  }
  // Locate a term selected from either the diagram or the linked byte view.
  function termAt(offset: number) {
    const index = Math.floor((offset-start)/6);
    if (index < 0 || index >= terms) return;
    let lo = 0, hi = 3 * rows;
    while (lo+1 < hi) {
      const mid = (lo+hi) >>> 1;
      if (read(offsets+4*mid) <= index) lo = mid;
      else hi = mid;
    }
    const at = start+6*index, word = read(at), row = Math.floor(lo/3), side = lo%3;
    const op = ["id","sll","srl","sar","rotr32","rotr64","sll32","srl32"][key![at+4]!];
    return {at, row, word, side, op: op === "id" ? "id" : op + " " + key![at+5]!,
      x:20+118*side+3*Math.floor(word*bins/words), y:43+3*Math.floor(row*bins/rows)};
  }
  return {rows, words, terms, sides, termAt};
}

// Compress the actual union of paths into two static SVG strokes. Every
// sibling outside the active set contributes one 32-byte Octopus digest.
const treeX = (index: number, height: number) => 5 + 112 * (index + .5) / (1 << height);
const treeY = (level: number, height: number) => 105 - 97 * (level / height) ** 1.65;
function branches(indices: readonly number[], height: number) {
  let layer = new Set(indices), edges = "", siblings = "";
  const dots: [number, number][] = [];
  for (let level = 0; level < height; level++) {
    const h = height - level, y = treeY(level,height), top = treeY(level+1,height);
    for (const i of layer) {
      const x = treeX(i,h);
      const wire = (from:number) => arc(from, y, treeX(i >>> 1, h - 1), top);
      if (h <= 3) dots.push([x, y]);
      edges += wire(x);
      if (!layer.has(i ^ 1)) siblings += wire(treeX(i ^ 1, h));
    }
    layer = new Set([...layer].map(i => i >>> 1));
  }
  return { edges, siblingEdges: siblings, dots };
}

// Match pcs.rs::hash_stage0_leaf and hash_merkle_node for Everyday80.
// Keep both children at every level so moving the probe never hashes again.
function climb(tree: Model["trees"][number], proof: Uint8Array) {
  const bytes = (p:ProofPart) => proof.subarray(p.start,p.end);
  const levels = [];
  let row = new Map<number,Uint8Array>();
  for (const p of tree.leaves!.children!)
    row.set(p.index!, keccak_256(concatBytes(Uint8Array.of(0),bytes(p))));
  for (let level = 0; level < tree.height; level++) {
    const supplied = new Map<number,ProofPart>();
    for (const p of tree.p.children!.find(layer=>layer.index===level)?.children ?? []) {
      supplied.set(p.index!,p);
      row.set(p.index!,bytes(p));
    }
    const parents = new Map<number,Uint8Array>();
    for (const i of row.keys()) if (!(i & 1)) {
      const parent = i >>> 1;
      parents.set(parent, keccak_256(concatBytes(Uint8Array.of(2,level),u32le(parent),row.get(i)!,row.get(i+1)!)));
    }
    levels.push({row,supplied,parents});
    row = parents;
  }
  const root = bytesToHex(row.get(0)!);
  return {levels,root,matches:root===bytesToHex(bytes(tree.root))};
}

// Smooth vertical tap into the parent pad, rounded to a tenth of a unit.
function arc(x:number, y:number, u:number, v:number) {
  const f = (n:number) => n.toFixed(1);
  const mid = f((y+v)/2);
  return `M${f(x)} ${f(y)}C${f(x)} ${mid} ${f(u)} ${mid} ${f(u)} ${f(v)}`;
}
const treeTime = (i:number) => .73 + (i+.5)*.27/7;


function decode(props: PlateProps) {
  const { proof, receipt, vk } = props.proof;
  if (!proof) return;
  const parts = proofLayout(proof, receipt), shape = proofShape(proof[5]!, proof[6]!)!;
  const [header, inputs, outer, inner, ring, fold, work] = parts;
  const roots = [header!.children!.at(-1)!, ...fold!.children!.filter(p => p.label.endsWith(" root"))];
  const trees = parts.filter(p => p.queries).map((p, i) => {
    const height = shape.height - 2 * i;
    const leaves = p.children!.find(layer => layer.label === "Leaf openings");
    const data = leaves ? size(leaves) : 0;
    return { p, height, leaves, data, siblings: size(p) - data, root: roots[i]!,
      ...branches(p.queries!, height) };
  });
  return {
    proof, parts, shape, trees, program: wiring(vk), header: header!, inputs: inputs!, work: work!,
    outer: outer!, inner: inner!, ring: ring!, fold: fold!,
    folds: fold!.children!.filter(p => p.label.startsWith("Fold ")),
    final: fold!.children!.at(-1)!, outerRounds: outer!.children!.slice(1,-2),
    innerRounds: inner!.children!.slice(1,-2), triple: outer!.children!.at(-2)!.children!,
    outerMask: [outer!.children![0]!, outer!.children!.at(-1)!],
    mask: [inner!.children![0]!, ...inner!.children!.slice(-2)],
  };
}
type Model = NonNullable<ReturnType<typeof decode>>;

export function Argument(props: PlateProps) {
  const result = createMemo(() => {
    try { return { data: decode(props), error: "" }; }
    catch (e) { return { data: undefined, error: e instanceof Error ? e.message : "Could not decode this proof" }; }
  });
  return <Show when={result().data} keyed fallback={<p>{result().error || "Recover the stage bytes to trace this proof."}</p>}>
    {model => <Diagram {...props} model={model} />}
  </Show>;
}

function Diagram(props: PlateProps & {model: Model}) {
  const m = props.model, id = ids(props.bundle, props.proof);
  const rim = createUniqueId();
  const digest = (p:ProofPart) => bytesToHex(m.proof.subarray(p.start,p.end));
  const queries = m.trees[0]!.p.queries!;
  let panel!:HTMLElement;
  const [compact,setCompact] = createSignal(false);
  onMount(()=>{
    watchWidth(panel,w=>setCompact(w<830));
  });
  const [focusedQuery, setQuery] = createSignal(queries[Math.floor(queries.length / 3)]!);
  const progress = () => props.progress;
  const selected = createMemo(() => !props.playing && props.selected === id.proof &&
    props.offset >= 0 && props.offset < m.proof.length ? props.offset : -1);
  // Reverse lookup from a byte selection. A shared sibling can authenticate
  // many draws, so keep the current draw when its path includes that node.
  createEffect(() => {
    const at = selected(), i = m.trees.findIndex(t => hit(t.p,at));
    if (i < 0) return;
    const layer = m.trees[i]!.p.children!.find(p => hit(p,at))!;
    const index = layer.children!.find(p => hit(p,at))!.index!;
    const shift = 2*i + (layer.index ?? 0);
    const node = layer.index === undefined ? index : index ^ 1;
    const matches = (q: number) => (q >>> shift) === node;
    setQuery(previous => matches(previous) ? previous : queries.find(matches) ?? previous);
  });
  const selectedTerm = createMemo(() => !props.playing && props.selected === id.key ? m.program?.termAt(props.offset) : undefined);
  const selectTerm = (at: number) => {props.seek(.03); props.select(id.key, Math.max(4,at));};
  const pick = (part: ProofPart, t: number) => { props.seek(t); props.select(id.proof, part.start); };
  const choose = (part: ProofPart, t: number, name = part.label, grid?: Grid) =>
    target(`${name} · ${span(part)}`, () => pick(part, t), grid);
  const outer = m.outerRounds, inner = m.innerRounds, n = outer.length;
  const step = 620 / n;
  const depth = (k: number) => 16 >> k;
  const fy = (level: number, i: number) => 25 + 122 * (i + .5) / depth(level);
  const bit = createMemo(() => Math.min(63,Math.floor(64*time(progress(),.46,.57))));
  const current = createMemo(() => {
    if (selected() >= 0) return selected();
    const t = progress();
    if (t < .12) return t < .06 ? 0 : m.inputs.start;
    if (t < .29) return outer[Math.floor(n*time(t,.12,.29))]!.start;
    if (t < .46) return inner[Math.floor(n*time(t,.29,.46))]!.start;
    if (t < .57) return m.ring.children![bit()]!.start;
    if (t < .715) return m.folds[Math.floor(13*time(t,.57,.715))]!.start;
    if (t < .723) return m.final.start;
    if (t < .73) return m.work.start;
    return m.trees[Math.min(m.trees.length - 1,Math.floor(7*time(t,.73,1)))]!.p.start;
  });
  const detail = createMemo(() => {
    const offset = current();
    let part = m.parts.find(p=>hit(p,offset)) ?? m.header;
    const path = [part.label];
    while(part.children) {
      const child = part.children.find(p => hit(p,offset));
      if (!child) break;
      part = child; path.push(child.label);
    }
    const sample = m.proof.subarray(offset, Math.min(offset+8,part.end));
    return {part, path:path.join(" · "), offset, sample: [...sample].map(hex).join(" ")};
  });

  function byteCell(p: ProofPart, x: number, y: number, color: string, t: number, name: string, width: number, grid?: Grid) {
    const b = m.proof[p.start]!;
    return <g transform={`translate(${x} ${y})`} {...choose(p, t, name, grid)}>
      <title>{name} · {span(p)} · {bytesToHex(m.proof.subarray(p.start,p.end))}</title>
      <rect width={width} height="23" rx="5" fill={hit(p,current()) ? gold : color} fill-opacity={hit(p,current()) ? 1 : .065 + .15 * b / 255}
        stroke={hit(p,current()) ? gold : color} stroke-width={hit(p,selected()) ? 1.8 : .4}/>
      <text x={width/2} y="16" text-anchor="middle" fill={hit(p,current()) ? background : color} class="im-label">{hex(b)}</text>
    </g>;
  }

  function sumcheck(rounds: ProofPart[], y: number, color: string, start: number, label: string) {
    const rows = rounds[0]!.children!.length;
    return <g>
      <For each={rounds}>{(part,i) => {
        const x = 159 + i()*step;
        return <>
          <path d={`M${x + step/2} ${y-7}v${rows*26+11}`} stroke={hit(part,current())?gold:rule} stroke-width="2"/>
          <For each={part.children}>{(p,j) =>
            byteCell(p,x+1,y+j()*26,color,start+.17*(i()+.5)/n,
              `${label} · ${part.label} · ${p.label}`, step-3,
              {name:label,first:!i()&&!j(),across:rows,down:1})}</For>
          {jack(x+step/2,y-7,3.3,color,()=>hit(part,current()))}
        </>;
      }}</For>
    </g>;
  }

  function jack(x:number,y:number,r:number,color:string,on:()=>boolean) {
    return <g transform={`translate(${x} ${y})`} >
      <circle r={r+1} cy="1.2" fill="#041226"/>
      <circle r={r} fill={`url(#${rim})`}/>
      <circle r={r*.72} fill="#031624"/>
      <circle r={r*.55} fill={on()?gold:color} opacity={on()?1:.65}/>
      <circle r={r*.33} fill={on()?ink:background}/>
    </g>;
  }

  function cap(index:string,title:string,topic:string) {
    return <header><strong>{index}</strong><h2>{title}</h2>
      <svg class="im-art" width="97" height="28" viewBox="0 0 97 28"><CodeRef topic={topic} x={48} y={14}/></svg>
    </header>;
  }


  function nearest(x:number,i:number,height:number) {
    const distance = (q:number)=>Math.abs(treeX(q >>> (2*i),height)-x);
    return queries.reduce((best,q)=>distance(q)<distance(best)?q:best);
  }

  function tracePath(pos:number,height:number) {
    return range(height).map(level =>
      arc(treeX(pos >>> level,height-level),treeY(level,height),
        treeX(pos >>> (level+1),height-level-1),treeY(level+1,height))).join("");
  }

  function tree(t: Model["trees"][number], i: number) {
    const when = treeTime(i);
    const pos = createMemo(() => focusedQuery() >>> (2*i));
    const trace = createMemo(()=>tracePath(pos(),t.height));
    const transit = createMemo(() => selected() < 0 ? time(progress(),when-.27/14,when+.27/14) : 0);
    const active = createMemo(() => hit(t.p,current()) || hit(t.root,current()));
    const open = (q: number) => {
      setQuery(q);
      const which = q >>> (2*i);
      const part = t.leaves?.children?.find(p => p.index === which);
      pick(part ?? t.root, when);
    };
    const point = (e: MouseEvent & {currentTarget: SVGGElement}) => {
      const tr = e.currentTarget.getScreenCTM();
      if (!tr) return;
      const { x } = new DOMPoint(e.clientX,e.clientY).matrixTransform(tr.inverse());
      open(nearest(x,i,t.height));
    };
    const unit = 116 / size(m.trees[0]!.p);
    return <g transform={`translate(${19 + 132 * i} 187)`}>
      <g {...target(`Tree ${i} · inspect query`, () => open(focusedQuery()))} onClick={point}
        onKeyDown={e=>{
          const delta = e.key === "ArrowRight" ? 1 : e.key === "ArrowLeft" ? -1 : 0;
          if (delta || e.key === "Enter" || e.key === " ") {
            e.preventDefault();
            open(queries[(queries.indexOf(focusedQuery()) + delta + queries.length) % queries.length]!);
          }
        }}>
        <title>Tree {i} · {t.p.detail} · Select a branch to follow its folds</title>
        <rect y="12" width="122" height="126" fill="transparent"/>
        <path d={t.edges} stroke={green} stroke-width=".82" opacity=".58" fill="none"/>
        <path d={t.siblingEdges} stroke={violet} stroke-width=".72" opacity=".65" fill="none"/>
        <For each={t.dots}>{([x,y]) => <circle cx={x} cy={y} r="2.5" stroke={green} fill={background}/>}</For>
        <path d={trace()} stroke={gold} fill="none" stroke-width={active() ? 3.3 : 2}/>
        <Show when={transit() > 0 && transit() < 1}>
          <path d={trace()} stroke={ink} stroke-width="5" stroke-linecap="round" fill="none"
            pathLength="100" stroke-dasharray="4 104" stroke-dashoffset={-96*transit()} pointer-events="none"/>
        </Show>
        <circle cx={treeX(pos(), t.height)} cy="105" r={active() ? 4.5 : 3} fill={orange}/>
        <text class="im-label" text-anchor="middle" x="61" y="126" fill={orange}>q = {pos()}</text>
      </g>
      <g {...choose(t.root, when)}>
        <title>Tree {i} root · {span(t.root)} · {bytesToHex(m.proof.subarray(t.root.start,t.root.end))}</title>
        <rect x="6" y="-21" width="110" height="20" rx="7" fill={background} stroke={active()?gold:rule}/>
        {jack(61,8,8,green,active)}
        <text x="61" y="-6" text-anchor="middle" class="im-label" fill={active() ? orange : ink}>T{i} · 2^{t.height}</text>
      </g>
      <g {...choose(t.p, when)}>
        <title>{fmt(t.data)} B of leaf values · {fmt(t.siblings/32)} sibling digests · {span(t.p)}</title>
        <rect x="3" y="135" width="116" height="10" fill={rule}/>
        <rect x="3" y="135" width={unit*t.data} height="10" fill={green}/>
        <rect x={3 + unit*t.data} y="135" width={unit*t.siblings} height="10" fill={violet}/>
        <text x="61" y="162" class="im-label" text-anchor="middle" fill={active() ? orange : ink}>{fmt(size(t.p))} B</text>
      </g>
    </g>;
  }

  const ruler = [
    ...m.parts.slice(0,7).map((p,i) => ({p, time:[0,.06,.12,.29,.46,.57,.723][i]!, color:cyan})),
    ...m.trees.flatMap((tree,i) => tree.p.children!.map(p => ({
      p, time:treeTime(i), color:p===tree.leaves ? green : violet,
    }))),
  ];
  const xByte = (offset: number) => 20 + 920*offset/m.proof.length;

  const rounds = [...outer,...inner,...m.folds];
  const round = createMemo(() => rounds.find(p=>hit(p,current())) ?? outer[0]!);
  const pass = () => outer.includes(round()) ? "Outer" : inner.includes(round()) ? "Inner" : "BaseFold";
  const challenge = () => round().challenges!.join(" · ");
  const replay = climb(m.trees[0]!,m.proof);
  const [level, setLevel] = createSignal(0);
  createEffect(() => {
    const at = selected();
    const layer = m.trees[0]!.p.children!.find(p=>hit(p,at));
    if (layer?.index !== undefined) setLevel(layer.index);
  });
  const probe = createMemo(() => {
    const l = level(), i = focusedQuery() >>> l, parent = i >>> 1;
    const {row, supplied, parents} = replay.levels[l]!;
    return {parent, index:i, sibling:supplied.get(i^1), out:bytesToHex(parents.get(parent)!),
      left:bytesToHex(row.get(parent*2)!), right:bytesToHex(row.get(parent*2+1)!)};
  });
  const leaf = () => m.trees[0]!.leaves!.children!.find(p=>p.index===focusedQuery())!;
  const turn = (delta:number) => setQuery(q=>queries[(queries.indexOf(q)+queries.length+delta)%queries.length]!);
  const foldX = (i:number) => 80 + 62*i;
  const socket = (p:ProofPart,when:number,label:string) =>
    <button type="button" title={span(p)} onClick={()=>pick(p,when)}>{label} ↗</button>;

  // On narrow screens only explicit byte links leave the branch probe.
  function dial(name:string,total:number,index:()=>number,set:(i:number)=>void,label:(i:number)=>string) {
    return <div class="ar-dial">
      <button type="button" aria-label={"Previous "+name} onClick={()=>set((index()+total-1)%total)}>−</button>
      <select aria-label={name} value={index()} onChange={e=>set(Number(e.currentTarget.value))}>
        <For each={range(total)}>{i=><option value={i}>{label(i)}</option>}</For>
      </select>
      <button type="button" aria-label={"Next "+name} onClick={()=>set((index()+1)%total)}>+</button>
    </div>;
  }

  function compactSums() {
    const [step,setStep] = createSignal(0);
    createEffect(()=>{
      const i=rounds.findIndex(p=>hit(p,current()));
      if (i>=0 && i<2*n) setStep(i%n);
    });
    return <div>
      {dial("Sumcheck round",n,step,setStep,i=>`Round ${i+1} of ${n}`)}
      <For each={[outer,inner]}>{(row,j)=>{
        const message = () => row[step()]!;
        const when = () => (j() ? .29 : .12)+.17*(step()+.5)/n;
        const name = j() ? "Inner · quadratic" : "Outer · cubic";
        const contact = (p:ProofPart,t:number,label:string) =>
          <button type="button" aria-pressed={hit(p,current())}
            aria-label={`${name} · ${p.label} · ${span(p)}`} onClick={()=>pick(p,t)}>
            {label}<strong>{hex(m.proof[p.start]!)} ↗</strong>
          </button>;
        return <div class="ar-message ar-glass">
          <strong>{name}</strong> · {message().label}
          <div><For each={message().children}>{p=>contact(p,when(),p.label)}</For></div>
          <span>Challenge rₖ</span><code>{message().challenges![0]}</code>
          <span>{j()?"Mask sum, segment and mask value":"Mask sum, gate and mask values"}</span>
          <div><For each={j()?m.mask:[m.outerMask[0]!,...m.triple,m.outerMask[1]!]}>{(p,i)=>
            contact(p,(j()?.29:.12)+(i()===0 ? 0 : .169),(j()?["ΣM","z","M(ρ)"]:["ΣG","A","B","C","G(r)"])[i()]!)
          }</For></div>
        </div>;
      }}</For>
    </div>;
  }

  function compactRing() {
    const [slot,setSlot] = createSignal(0);
    createEffect(()=>{
      const i=m.ring.children!.findIndex(p=>hit(p,current()));
      if(i>=0) setSlot(i);
    });
    const start = createMemo(()=>slot()&~7);
    const value = () => m.ring.children![slot()]!;
    return <>
      {dial("Ring switch bit",64,slot,setSlot,i=>`Bit ${i} / 63`)}
      <div class="ar-glass ar-octet">
        <div class="ar-pads">
          <For each={range(8)}>{i=>
            <button type="button" aria-label={`Probe bit ${start()+i}`} aria-pressed={slot()===start()+i}
              onClick={()=>setSlot(start()+i)}>
              <svg viewBox="0 0 56 34" aria-hidden="true">
                <path d="M0 17H56" stroke={gold} stroke-width="2"/>
                {jack(28,17,13,cyan,()=>slot()===start()+i)}
              </svg>
              {start()+i}
            </button>
          }</For>
        </div>
        <span>Bit {slot()} · 24 bytes → packed claim</span>
        <code>{digest(value())}</code>
      </div>
      <button type="button" onClick={()=>pick(value(),.46+(slot()+.5)*.11/64)}>Inspect bit {slot()} @ {fmt(value().start)} ↗</button>
    </>;
  }

  function compactTrees() {
    const [stage,setStage] = createSignal(0);
    createEffect(()=>{
      const i=m.trees.findIndex(t=>hit(t.p,current()) || hit(t.root,current()));
      const f=m.folds.findIndex(p=>hit(p,current()));
      if(i>=0) setStage(i);
      else if(f>=0) setStage((f+1)>>1);
    });
    const selectedTree = () => m.trees[stage()]!;
    const pos = (i:number) => focusedQuery() >>> (2*i);
    const opened = () => selectedTree().leaves?.children?.find(p=>p.index===pos(stage()));
    function fan(t:Model["trees"][number],i:number,mini:boolean) {
      const q = () => pos(i);
      return <svg viewBox="0 0 122 112" aria-hidden="true">
        <path d={t.edges} stroke={green} stroke-width={mini?1.5:.82} opacity=".66" fill="none"/>
        <path d={t.siblingEdges} stroke={violet} stroke-width={mini?1.4:.72} opacity=".65" fill="none"/>
        <path d={tracePath(q(),t.height)} stroke={gold} stroke-width={mini?4:2} fill="none"/>
        <circle cx={treeX(q(),t.height)} cy="105" r={mini?6:3.5} fill={gold}/>
        {jack(61,8,7,green,()=>stage()===i)}
      </svg>;
    }
    return <>
      <p>Later trees group four positions per leaf. Divide the index q by four and round down to find the next leaf.</p>
      <div class="ar-chain ar-glass">
        <For each={m.trees}>{(t,i)=>
          <button type="button" aria-pressed={stage()===i()} onClick={()=>setStage(i())}>
            <svg viewBox="0 0 24 60" preserveAspectRatio="none" aria-hidden="true">
              <path d={`M12 ${i()?0:30}V${i()===6?30:60} M12 30Q12 17 24 17`} stroke={gold} fill="none" stroke-width="2"/>
              {jack(12,30,8,cyan,()=>stage()===i())}
            </svg>
            <span>Tree {i()}<small>{i()?"Fold "+(2*i()-1):"Initial"}</small></span>
            {fan(t,i(),true)}
            <span>q = {pos(i())}<small>{fmt(size(t.p))} B</small></span>
          </button>
        }</For>
      </div>
      <div class="ar-lens ar-glass">
        <strong>Tree {stage()} · {selectedTree().p.queries!.length} distinct leaves</strong>
        <Show when={selectedTree()} keyed>{t=>{
          const i=stage();
          return <button type="button" class="ar-branch" aria-label={`Tree ${i} · choose a branch`}
            onClick={e=>{
              if(!e.detail) {turn(1);return;}
              const box=e.currentTarget.querySelector("svg")!.getBoundingClientRect();
              const x=122*(e.clientX-box.left)/box.width;
              setQuery(nearest(x,i,t.height));
            }}>
            {fan(t,i,false)}
          </button>;
        }}</Show>
        <span>Tap a branch or change q₀ below.</span>
        {dial("Starting index",queries.length,()=>queries.indexOf(focusedQuery()),i=>setQuery(queries[i]!),i=>`q₀ = ${queries[i]}`)}
        <span>Leaf {pos(stage())} · {stage()===0?"data, mask and salt":
          `${4-(opened()?.children?.length??0)} of 4 slots reused`}</span>
        <div class="ar-bar">
          <button type="button" onClick={()=>pick(selectedTree().root,treeTime(stage()))}>Root @ {fmt(selectedTree().root.start)} ↗</button>
          <Show when={opened()}>{p=><button type="button" onClick={()=>pick(p(),treeTime(stage()))}>Leaf @ {fmt(p().start)} ↗</button>}</Show>
        </div>
        <span>{fmt(selectedTree().data)} B of leaf values · {fmt(selectedTree().siblings/32)} sibling hashes</span>
        <div class="ar-bar">
          <button type="button" onClick={()=>pick(selectedTree().p,treeTime(stage()))}>Openings ↗</button>
        </div>
        <span>{stage()===6?"To final coefficients":"To tree "+(stage()+1)}</span>
        <div class="ar-bar">
          <For each={stage() ? [2*stage(),2*stage()+1] : [1]}>{f=>
            socket(m.folds[f-1]!,.57+(f-.5)*.145/13,"Fold "+f)
          }</For>
        </div>
      </div>
      <div class="ar-bar">{socket(m.final,.72,"Final coefficients")}</div>
    </>;
  }

  function bytePicker() {
    const [index,setIndex] = createSignal(0);
    createEffect(()=>{
      const i=ruler.findIndex(s=>hit(s.p,current()));
      if(i>=0) setIndex(i);
    });
    const part = () => ruler[index()]!;
    return <>
      <select aria-label="Proof byte range" value={index()} onChange={e=>setIndex(Number(e.currentTarget.value))}>
        <For each={ruler}>{(s,i)=>{
          const tree=m.trees.findIndex(t=>hit(t.p,s.p.start));
          return <option value={i()}>{tree<0?"":"Tree "+tree+" · "}{s.p.label}</option>;
        }}</For>
      </select>
      <button type="button" onClick={()=>pick(part().p,part().time)}>Inspect {span(part().p)} ↗</button>
    </>;
  }

  return <section ref={panel} class="arg-plate" aria-label="Inside the SLAB proof">
    <svg width="0" height="0" class="ar-defs" aria-hidden="true">
      <defs><linearGradient id={rim} x1="0" y1=".1" x2=".64" y2="1">
        <stop stop-color="#fff8c8"/><stop offset=".32" stop-color="#b69357"/>
        <stop offset=".64" stop-color="#fff1b9"/><stop offset="1" stop-color="#805128"/>
      </linearGradient></defs>
    </svg>
    <div class="ar-bar">
      <b>SLAB format 3 · {fmt(m.proof.length)} B</b>
      {socket(m.header,0,"Header")}{socket(m.inputs,.06,"Public inputs")}
      <button type="button" onClick={()=>props.select(id.receipt)}>Receipt ↗</button>
    </div>
    <div class="ar-pair">
      <div>
        {cap("01","Registered circuit","wprg")}
        <Show when={m.program} fallback={<p>WPRG key unavailable</p>}>{program=><>
        <p>Each grid maps the rows of {fmt(program().rows)} gate equations to {fmt(program().words)} word positions.</p>
        <svg viewBox="0 0 372 188" class="ar-glass" role="group" aria-label="Public wiring for A AND B equals C">
          <For each={program().sides}>{(s,i) => <g transform={`translate(${20+118*i()} 43)`}
            {...target(`Inspect ${s.label} wiring`, () => selectTerm(s.at))}
            onClick={e=>{
              const mat=e.currentTarget.getScreenCTM();
              if (!mat) return;
              const {x,y}=new DOMPoint(e.clientX,e.clientY).matrixTransform(mat.inverse());
              let best=Infinity, at=s.at;
              for (const [bin,pos] of s.first) {
                const d=(bin%32*3+1.5-x)**2+(Math.floor(bin/32)*3+1.5-y)**2;
                if (d<best) { best=d; at=pos; }
              }
              selectTerm(at);
            }}>
            <title>{s.label} · {fmt(s.count)} references · select the nearest occupied cell</title>
            <rect width="96" height="96" fill="#041b30" stroke={s.color} rx="3"/>
            <For each={s.paths}>{(path,k)=><path d={path} fill={s.color} opacity={.34+.22*k()}/>}</For>
            <text x="48" y="-15" class="ar-side" text-anchor="middle" fill={s.color}>{s.label}<Show when={!compact()}> · {fmt(s.count)}</Show></text>
            <path d="M48 0V-7M48 96V115" stroke={gold}/>
            {jack(48,116,7,s.color,()=>selectedTerm()?.side===i())}
          </g>}</For>
          <path fill="none" stroke={gold} stroke-width="1.65" d="M68 159C93 159 91 174 124 174M186 159C161 159 161 174 132 174M136 174H259C295 174 271 159 297 159"/>
          <circle cx="128" cy="174" r="11" fill={background} stroke={gold}/>
          <text x="128" y="179" text-anchor="middle" fill={gold} font-size="17">∧</text>
          <path d="M288 155l7 4-7 4" fill="none" stroke={gold} stroke-width="2"/>
          <Show when={selectedTerm()}>{term=><rect x={term().x-2} y={term().y-2} width="7" height="7" stroke={orange} fill="none" stroke-width="2" pointer-events="none"/>}</Show>
          <Show when={!selectedTerm() && progress()>0 && progress()<.12}>
            <path transform={`translate(0 ${43+96*time(progress(),0,.12)})`} d="M20 0h96 M138 0h96 M256 0h96" stroke={gold} stroke-width="2" pointer-events="none"/>
          </Show>
        </svg>
        <p><b>A ∧ B = C</b> · {fmt(program().terms)} terms<br/><Show when={selectedTerm()} fallback="The key lists the terms to combine with XOR. The prover keeps the witness private.">{t=>
          <>Row {fmt(t().row)} · {"ABC"[t().side]} · word {fmt(t().word)} · {t().op}</>}</Show></p>
        </>}</Show>
      </div>
      <div>
        {cap("02","Two sumchecks","sumcheck")}
        <p>The outer check reduces A × B + C to one point. The inner check links those evaluations and public inputs to circuit words.</p>
        <svg viewBox={compact()?"0 0 202 178":"0 0 372 188"} class="ar-glass ar-reduce" role="group" aria-label="Pairing the last four sumcheck variables">
          <text x="16" y="19" fill={cyan}>Last four variables</text>
          <For each={range(5)}>{k => {
            const x = 17+k*42;
            const index = n-4+Math.min(k,3);
            const p = () => (pass()==="Inner"?inner:outer)[index]!;
            const active = () => hit(p(),current());
            return <g {...target(`Reduction ${k+1} · ${outer[index]!.label} or ${inner[index]!.label}`,()=>pick(p(),(pass()==="Inner" ? .29 : .12)+.17*(index+.5)/n))}>
              <rect x={x-8} y="24" width={k<4?42:18} height="146" fill="transparent"/>
              <For each={range(depth(k))}>{i => <>
                <Show when={k<4}>
                  <path d={`M${x} ${fy(k,i)} c22 0 18 ${fy(k+1,i>>>1)-fy(k,i)} 42 ${fy(k+1,i>>>1)-fy(k,i)}`}
                    fill="none" stroke={active()?orange:gold} stroke-width={active()?2.5:1.35}/>
                </Show>
                {jack(x,fy(k,i),2.65+k*1.35,cyan,active)}
              </>}</For>
              <text x={x} y="164" text-anchor="middle" fill={ink}>{depth(k)}</text>
            </g>;
          }}</For>
          <Show when={!compact()}><text x="211" y="51" fill={green}>Ext3 · GF(2¹⁹²)</text>
          <g fill={ink} font-family="Georgia,serif" font-size="19" font-style="italic">
            <text x="211" y="87">gₖ(0) + gₖ(1) = Sₖ</text>
            <text x="211" y="116">Sₖ₊₁ = gₖ(rₖ)</text>
          </g>
          <text x="211" y="151" fill={green}>Addition = XOR</text></Show>
        </svg>
        <Show when={compact()}>
          <div class="ar-formula">gₖ(0) + gₖ(1) = Sₖ<br/>Sₖ₊₁ = gₖ(rₖ)</div>
          <p>Ext3 · GF(2¹⁹²) · Addition is XOR.</p>
        </Show>
        <p>Keccak absorbs the round message and derives rₖ. Each challenge fixes one variable.</p>
      </div>
    </div>
    <div class="ar-scope">
      <p>Six bit coordinates come first, then {n-7} address bits and the blinding selector <i>s</i>.</p>
      <Show when={!compact()} fallback={compactSums()}>
        <svg viewBox="0 0 960 215" class="ar-glass ar-wide" role="group" aria-label="Sumcheck messages, arrow keys move between sockets">
          <path d={`M159 27h${6*step-5} M${159+6*step} 27H${774-step} M${779-step} 27H779`} stroke={gold}/>
          <g fill={gold} text-anchor="middle">
            <text x={159+3*step} y="19">6 bits</text><text x={159+(n+5)*step/2} y="19">{n-7} row or word bits</text>
            <text x={779-step/2} y="19">s</text>
          </g>
          <text x="14" y="67" fill={violet} font-size="16">Outer</text>
          <text x="14" y="88" fill={violet}>{n} cubic</text>
          <text x="14" y="164" fill={cyan} font-size="16">Inner</text>
          <text x="14" y="185" fill={cyan}>{n} quadratic</text>
          <For each={["g(0)","g(X₀)","g(X₀+1)","c₀","c₂"]}>{(name,i) =>
            <text x="151" y={64 + 26*i() + (i()>=3?25:0)} text-anchor="end" fill={ink}>{name}</text>
          }</For>
          {sumcheck(outer,48,violet,.12,"Outer")}
          {sumcheck(inner,151,cyan,.29,"Inner")}
          <For each={[m.triple,m.mask]}>{(row,j) => <For each={row}>{(p,i) => {
            const x = 806+47*i(), y = 75+j()*88;
            return <>
              <text x={x+21} y={y-9} text-anchor="middle" fill={gold}>{j() ? ["ΣM","z","M(ρ)"][i()] : p.label}</text>
              {byteCell(p,x,y,gold,j() ? (i() === 0 ? .29 : .459) : .289,p.label,42)}
            </>;
          }}</For>}</For>
          <For each={m.outerMask}>{(p,i) => {
            const x = 806+94*i();
            return <>
              <text x={x+21} y="110" text-anchor="middle" fill={gold}>{["ΣG","G(r)"][i()]}</text>
              {byteCell(p,x,119,gold,i() ? .289 : .12,"Outer "+p.label.toLowerCase(),42)}
            </>;
          }}</For>
        </svg>
        <div class="ar-meter"><span>{pass()} · {round().label} → rₖ</span><code>{challenge()}</code></div>
      </Show>
    </div>
    <div class="ar-pair">
      <div>
        {cap("03","Ring switch","ring")}
        <p>The verifier combines 64 bit positions into one packed claim.</p>
        <Show when={!compact()} fallback={compactRing()}>
        <svg class="ar-glass" viewBox="0 0 372 129" role="group" aria-label="64 ring switch values">
          <For each={range(4)}>{i=><path d={`M18 ${21+i*28} H261 C305 ${21+i*28} 285 63 321 63`} fill="none" stroke={gold} stroke-width="1.5"/>}</For>
          <For each={m.ring.children}>{(p,i) => {
            const x = 17+i()%16*16, y = 21+Math.floor(i()/16)*28;
            return <g {...choose(p,.46+(i()+.5)*.11/64,p.label,{name:"ring",first:!i(),across:1,down:16})}>
              <title>{p.label} · {span(p)} · {digest(p)}</title>
              <rect x={x-8} y={y-13} width="16" height="26" fill="transparent"/>
              <path d={`M${x-5} ${y+10} h${1+9*m.proof[p.start]!/255}`} stroke={cyan} stroke-width="2"/>
              {jack(x,y,7,cyan,()=>hit(p,current()))}
            </g>;
          }}</For>
          <circle cx="323" cy="63" r="15" fill={background} stroke={gold}/>
          <text x="317" y="69" fill={gold} font-size="18">Σ</text>
          <path d="M338 63H362l-6-5m6 5-6 5" stroke={gold} stroke-width="2" fill="none"/>
          <text x="320" y="32" fill={green}>α</text>
          <text x="296" y="111" fill={cyan}>Packed</text>
        </svg>
        <p>Each blue bar measures the first byte.</p>
      </Show>
      </div>
      <div>
        {cap("04","BaseFold","folding")}
        <p>Every fold combines pairs and halves the coefficient count. The first commitment covers the data and mask. Six more follow odd rounds through fold 11.</p>
        <div class="ar-formula">u′ = u + (τ + r + βτ′)(u + v)</div>
        <p>Each pair u, v shares the challenges r and β with the rest of its round. The position sets τ, and the next layer’s position sets τ′.</p>
        <div class="ar-bar">
          {socket(m.fold.children![0]!,.57,"Mask join")}
          <b>{fmt(2**m.shape.codeVars)} → {2**m.shape.finalVars} coeffs + 1 high</b>
        </div>
      </div>
    </div>
    <div class="ar-scope">
      {cap("05","Seven Merkle trees","slabQueries")}
      <p><b>Do the sampled values match what the prover committed to?</b> The prover sends leaf values and sibling hashes. The verifier rebuilds each root and checks that folding the sampled values gives the next layer.</p>
      <div class="ar-bar">
        {socket(m.work,.726,m.shape.pow+"-bit work")}
        <svg class="im-art" width="97" height="28" viewBox="0 0 97 28"><CodeRef topic="work" x={48} y={14}/></svg>
        <span>{m.shape.draws} draws → {queries.length} distinct leaves</span>
        <div class="ar-query"><button type="button" aria-label="Previous query" onClick={()=>turn(-1)}>−</button>
        <output>q = {focusedQuery()}</output>
        <button type="button" aria-label="Next query" onClick={()=>turn(1)}>+</button></div>
      </div>
      <Show when={!compact()} fallback={compactTrees()}>
        <p>Each step drops the two low bits of the index.</p>
        <svg viewBox="0 0 960 360" class="ar-glass ar-wide" role="group" aria-label="BaseFold commitments and shared Merkle paths">
          <For each={m.trees}>{(t,i)=>{
            const x=80+132*i(), from=i()?foldX(2*i()-1):x;
            return <>
              <path d={arc(from,89,x,173)} fill="none" stroke={gold} stroke-width={hit(t.root,current())?4:1.5}/>
              <path d={`M${x-4} 154l4 5 4-5`} fill="none" stroke={gold} stroke-width="2"/>
            </>;
          }}</For>
          <g {...choose(m.trees[0]!.root,.04)}>
            <text x="46" y="24" text-anchor="middle" fill={ink}>Data</text>
            <text x="46" y="43" text-anchor="middle" fill={ink}>+ mask</text>
            <path d="M56 51C56 73 80 58 80 89" stroke={gold} fill="none"/>
            {jack(80,89,10,green,()=>hit(m.trees[0]!.root,current()))}
          </g>
          <For each={m.folds}>{(p,i)=>{
            const x=foldX(i()+1), y=89, width=48-i()*2.9;
            const lit=()=>hit(p,current());
            return <g {...choose(p,.57+(i()+.5)*.145/13,p.label,{name:"fold",first:!i(),across:1,down:1})}>
              <title>{p.label} · {span(p)} · {p.detail}</title>
              <rect x={x-55} y="10" width="61" height="133" fill="transparent"/>
              <text x={x} y="25" text-anchor="middle" fill={lit()?gold:ink}>F{i()+1}</text>
              <For each={[-1,-.66,-.33,.33,.66,1]}>{k=>
                <path d={`M${x-62} ${y+k*width} C${x-36} ${y+k*width} ${x-31} ${y+k*(width-3)} ${x} ${y+k*(width-3)}`}
                  stroke={lit()?gold:green} opacity={lit()?1:.64} fill="none" stroke-width={lit()?2.5:1.25}/>
              }</For>
              <path d={`M${x-62} 89h62 M${x} ${y-width+3}v${2*width-6}`} stroke={lit()?gold:green} stroke-width="2"/>
              {jack(x,y,9,green,lit)}
            </g>;
          }}</For>
          <g {...choose(m.final,.72)}>
            <title>Final coefficients · {span(m.final)}</title>
            <path d="M886 89H914" stroke={gold} stroke-width="2"/>
            <text x="928" y="48" text-anchor="middle" fill={gold}>Final</text>
            <For each={m.final.children}>{(p,i) => {
              const h = 48 / Math.ceil(m.final.children!.length/2);
              return <rect x={910+i()%2*18} y={65+Math.floor(i()/2)*h} width="16" height={h-2} rx="3" fill={gold} fill-opacity={hit(p,current())?1:.24+.7*m.proof[p.start]!/255}/>;
            }}</For>
          </g>
          <For each={m.trees}>{(t,i)=>tree(t,i())}</For>
        </svg>
      </Show>
      <Show when={pass()==="BaseFold"}>
        <div class="ar-meter"><span>{round().label} → r · β</span><code>{challenge()}</code></div>
      </Show>
      <div class="ar-meter"><span>■ Leaf values</span><span>■ Sibling hashes</span>
        <span>{fmt(m.work.end)} B before openings · {((1-m.work.end/m.proof.length)*100).toFixed(1)}% openings</span>
      </div>
    </div>
    <div class="ar-scope">
      <header><strong>06</strong><h2>Recompute the first root</h2>
        <a href={repoCode({path:"dsig-v2/crates/dsig-solana-wire/src/pcs.rs",from:523,to:569,
          revision:"5afda45773704adb101087a7f69e37be831fe68e",name:"hash_merkle_node",scope:"Everyday80",language:"Rust"})}
          target="_blank" rel="noopener noreferrer">Rust · hash inputs ↗</a>
      </header>
      <p>Tree 0 starts with salted leaf hashes. Keccak combines each pair with a domain byte, the level and the parent index.</p>
      <div class="ar-bar">
        {socket(leaf(),treeTime(0),"Leaf "+focusedQuery())}
        <label>Level {level()} <input aria-label="Tree 0 Merkle level" type="range" min="0" max={replay.levels.length-1}
          value={level()} onInput={e=>setLevel(e.currentTarget.valueAsNumber)}/></label>
        <Show when={probe().sibling} fallback={<b>Shared sibling</b>}>{sib=>
          <button type="button" onClick={()=>pick(sib(),treeTime(0))}>Sibling @ {fmt(sib().start)} ↗</button>}</Show>
      </div>
      <div class="ar-pair ar-glass">
        <Show when={!compact()} fallback={
          <svg class="ar-keccak" viewBox="0 0 260 172" role="img" aria-label="Keccak input and output digest prefixes">
            <For each={[0,1]}>{i=>{
              const on = () => (probe().index&1)===i;
              const x = i?194:66;
              return <g text-anchor="middle">
                <path d={arc(x,54,130,92)} fill="none" stroke={on()?gold:violet} stroke-width="2.5"/>
                {jack(x,54,7,violet,on)}
                <text x={x} y="22" fill={on()?gold:violet}>{i?"Right":"Left"} · {probe().parent*2+i}</text>
                <text x={x} y="40" fill={ink}>{(i?probe().right:probe().left).slice(0,10)}…</text>
              </g>;
            }}</For>
            <path d="M130 92V124" stroke={gold} stroke-width="2"/>
            <rect x="91" y="78" width="78" height="28" rx="14" fill={background} stroke={gold}/>
            {jack(130,124,7,gold,()=>true)}
            <text x="130" y="97" text-anchor="middle" fill={gold}>Keccak</text>
            <text x="130" y="153" text-anchor="middle" fill={ink}>#{probe().parent} · {probe().out.slice(0,10)}…</text>
          </svg>
        }>
        <svg viewBox="0 0 372 138" class="ar-keccak" role="img" aria-label="Keccak input and output digest prefixes">
          <For each={[0,1]}>{i=>{
            const y = 38 + 64*i;
            const on = () => (probe().index&1)===i;
            return <g>
              <path d={`M113 ${y} C156 ${y} 142 70 190 70`} fill="none" stroke={on()?gold:violet} stroke-width="2.5"/>
              {jack(113,y,8,violet,on)}
              <text x="12" y={y-8} fill={on()?gold:violet}>{i?"Right":"Left"} · {probe().parent*2+i}</text>
              <text x="12" y={y+12} fill={ink}>{(i?probe().right:probe().left).slice(0,10)}…</text>
            </g>;
          }}</For>
          <path d="M169 70H258" stroke={gold} stroke-width="3"/>
          <circle cx="199" cy="70" r="32" stroke={gold} stroke-width="2" fill={background}/>
          <text x="199" y="75" text-anchor="middle" fill={gold}>Keccak</text>
          {jack(253,70,8,gold,()=>true)}
          <text x="268" y="63" fill={gold}>#{probe().parent}</text>
          <text x="268" y="85" fill={ink}>{probe().out.slice(0,10)}…</text>
        </svg>
        </Show>
        <div class="ar-digests">
          <span>Computed · {replay.matches?"root matches":"root mismatch"}</span>
          <code>{replay.root}</code>
          <button type="button" onClick={()=>pick(m.trees[0]!.root,treeTime(0))}>Committed · header @ 12 ↗</button>
          <code>{digest(m.trees[0]!.root)}</code>
        </div>
      </div>
      <p>This checks Tree 0 against the header. Checking the remaining commitments and the proof requires replay with the registered key.</p>
      <Show when={!compact()} fallback={bytePicker()}>
      <svg viewBox="0 0 960 44" class="ar-glass" role="group" aria-label="Proof byte ranges">
        <For each={ruler}>{(s,i) => <g {...choose(s.p,s.time,s.p.label,{name:"bytes",first:!i(),across:1,down:1})}>
          <title>{s.p.label} · {span(s.p)}</title>
          <rect x={xByte(s.p.start)} y="11" width={920*size(s.p)/m.proof.length} height="22" fill={s.color}/>
        </g>}</For>
        <For each={m.trees}>{tree=><path d={`M${xByte(tree.p.start)} 9v26`} stroke={background} stroke-width="1.6" pointer-events="none"/>}</For>
        <path d="M0 4V40" stroke={orange} stroke-width="4" transform={`translate(${xByte(current())} 0)`} pointer-events="none"/>
      </svg>
      </Show>
      <div class="ar-read">
        <Show when={selectedTerm()} fallback={<>
          <b>@ {fmt(detail().offset)}</b><span>{detail().path}</span>
          <code>{detail().sample}</code><span>{span(detail().part)}</span>
        </>}>{term=><>
          <b>@ {fmt(term().at)}</b>
          <span>WPRG · row {fmt(term().row)} · {"ABC"[term().side]} · word {fmt(term().word)} · {term().op}</span>
          <code>{[...props.proof.vk!.subarray(term().at,term().at+6)].map(hex).join(" ")}</code>
          <span>key bytes {term().at}–{term().at+5}</span>
        </>}</Show>
      </div>
    </div>
  </section>;
}
