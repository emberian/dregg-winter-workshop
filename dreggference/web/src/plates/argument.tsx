import { createMemo, createSignal, For, Show } from "solid-js";
import { bytesToHex } from "../encoding";
import { proofLayout, type ProofPart } from "../proof-layout";
import { ids, type PlateProps } from "./types";
import { CodeRef } from "./code-ref";

const cyan = "var(--im-cyan)", violet = "var(--im-violet)", green = "var(--im-green)";
const orange = "var(--im-orange)", ink = "var(--im-fg)", muted = "var(--im-muted)";
const rule = "var(--im-rule)", background = "var(--im-bg)";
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
    const h = height - level, y = treeY(level, height).toFixed(1), top = treeY(level + 1, height).toFixed(1);
    for (const i of layer) {
      const x = treeX(i, h), end = `L${treeX(i >>> 1, h - 1).toFixed(1)} ${top}`;
      if (h <= 3) dots.push([x, Number(y)]);
      edges += `M${x.toFixed(1)} ${y}${end}`;
      if (!layer.has(i ^ 1)) siblings += `M${treeX(i ^ 1, h).toFixed(1)} ${y}${end}`;
    }
    layer = new Set([...layer].map(i => i >>> 1));
  }
  return { edges, siblingEdges: siblings, dots };
}

function decode(props: PlateProps) {
  const { proof, receipt, vk } = props.proof;
  if (!proof) return;
  const parts = proofLayout(proof, receipt);
  const [header, inputs, outer, inner, ring, fold, work] = parts;
  const roots = [header!.children!.at(-1)!, ...fold!.children!.filter(p => p.label.endsWith(" root"))];
  const trees = parts.filter(p => p.queries).map((p, i) => {
    const height = proof[6]! + 4 - 2 * i;
    const leaves = p.children!.find(layer => layer.label === "Leaf openings");
    const data = leaves ? size(leaves) : 0;
    return { p, height, leaves, data, siblings: size(p) - data, root: roots[i]!,
      ...branches(p.queries!, height) };
  });
  return {
    proof, parts, trees, program: wiring(vk), header: header!, inputs: inputs!, work: work!,
    outer: outer!, inner: inner!, ring: ring!, fold: fold!,
    folds: fold!.children!.filter(p => p.label.startsWith("Fold ")),
    final: fold!.children!.at(-1)!, outerRounds: outer!.children!.slice(0,-1),
    innerRounds: inner!.children!.slice(1,-2), triple: outer!.children!.at(-1)!.children!,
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
  const queries = m.trees[0]!.p.queries!;
  const [query, setQuery] = createSignal(queries[Math.floor(queries.length / 3)]!);
  const progress = () => props.progress;
  const selected = createMemo(() => !props.playing && props.selected === id.proof &&
    props.offset >= 0 && props.offset < m.proof.length ? props.offset : -1);
  // Reverse lookup from a byte selection. A shared sibling can authenticate
  // many draws, so keep the current draw when its path includes that node.
  const focusedQuery = createMemo(() => {
    const at = selected(), i = m.trees.findIndex(t => hit(t.p,at));
    if (i < 0) return query();
    const layer = m.trees[i]!.p.children!.find(p => hit(p,at))!;
    const index = layer.children!.find(p => hit(p,at))!.index!;
    const shift = 2*i + (layer.index ?? 0);
    const node = layer.index === undefined ? index : index ^ 1;
    const matches = (q: number) => (q >>> shift) === node;
    return matches(query()) ? query() : queries.find(matches) ?? query();
  });
  const selectedTerm = createMemo(() => !props.playing && props.selected === id.key ? m.program?.termAt(props.offset) : undefined);
  const selectTerm = (at: number) => {props.seek(.03); props.select(id.key, Math.max(4,at));};
  const pick = (part: ProofPart, t: number) => { props.seek(t); props.select(id.proof, part.start); };
  const choose = (part: ProofPart, t: number, name = part.label, grid?: Grid) =>
    target(`${name} · ${span(part)}`, () => pick(part, t), grid);
  const outer = m.outerRounds, inner = m.innerRounds, n = outer.length;
  const step = 608 / n;
  const depth = (k: number) => 16 >> k;
  const fy = (level: number, i: number) => 46 + 93 * (i + .5) / depth(level);
  const atRound = createMemo(() => {
    const t = progress();
    if (t < .12 || t > .46) return -1;
    const round = Math.floor((t < .29 ? time(t,.12,.29) : time(t,.29,.46)) * n);
    return round - (n-4);
  });

  function byteCell(p: ProofPart, x: number, y: number, color: string, t: number, name: string, width: number, grid?: Grid) {
    const b = m.proof[p.start]!;
    return <g transform={`translate(${x} ${y})`} {...choose(p, t, name, grid)}>
      <title>{name} · {span(p)} · {bytesToHex(m.proof.subarray(p.start,p.end))}</title>
      <rect width={width} height="18" rx="1.5" fill={color} fill-opacity={.07 + .24 * b / 255}
        stroke={hit(p,selected()) ? orange : color} stroke-width={hit(p,selected()) ? 1.8 : .4}/>
      <text x={width/2} y="13.5" text-anchor="middle" fill={color} class="im-label">{hex(b)}</text>
    </g>;
  }

  function sumcheck(rounds: ProofPart[], y: number, color: string, start: number, label: string) {
    const h = rounds[0]!.children!.length * 20;
    return <g>
      <For each={rounds}>{(part,i) => <For each={part.children}>{(p,j) =>
        byteCell(p, 188 + i() * step, y + j() * 20, color, start + .17 * (i()+.5)/n,
          `${label} · ${part.label} · ${p.label}`, step-3,
          {name:label, first:!i()&&!j(), across:h/20, down:1})}</For>}</For>
      <Show when={progress() >= start && progress() < start + .17}>
        <path d={`M0 ${y - 3}v${h+4}`} transform={`translate(${186 + 608 * time(progress(), start, start+.17)} 0)`}
          stroke={orange} stroke-width="2.5" pointer-events="none"/>
      </Show>
    </g>;
  }

  function tree(t: Model["trees"][number], i: number) {
    const when = .73 + (i+.5) * .27 / 7;
    const pos = createMemo(() => focusedQuery() >>> (2*i));
    const trace = createMemo(() => range(t.height + 1).map(level =>
      `${level ? "L":"M"}${treeX(pos() >>> level, t.height-level)} ${treeY(level,t.height)}`).join(""));
    const transit = createMemo(() => time(progress(), when-.27/14, when+.27/14));
    const active = createMemo(() => hit(t.p, selected()) || hit(t.root, selected()) || (transit() > 0 && transit() < 1));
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
      const closest = queries.reduce((best,q) =>
        Math.abs(treeX(q >>> (2*i),t.height) - x) < Math.abs(treeX(best >>> (2*i),t.height)-x) ? q : best);
      open(closest);
    };
    const unit = 116 / size(m.trees[0]!.p);
    return <g transform={`translate(${19 + 132 * i} 599)`}>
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
        <path d={trace()} stroke={orange} fill="none" stroke-width={active() ? 2.9 : 1.5}/>
        <Show when={transit() > 0 && transit() < 1}>
          <path d={trace()} stroke={ink} stroke-width="5" stroke-linecap="round" fill="none"
            pathLength="100" stroke-dasharray="4 104" stroke-dashoffset={-96*transit()} pointer-events="none"/>
        </Show>
        <circle cx={treeX(pos(), t.height)} cy="105" r={active() ? 4.5 : 3} fill={orange}/>
        <text class="im-label" text-anchor="middle" x="61" y="126" fill={orange}>q = {pos()}</text>
      </g>
      <g {...choose(t.root, when)}>
        <title>Tree {i} root · {span(t.root)} · {bytesToHex(m.proof.subarray(t.root.start,t.root.end))}</title>
        <circle cx="61" cy="8" r="6" stroke={orange} fill={active() ? orange : background} stroke-width="1.6"/>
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
      p, time:.73+(i+.5)*.27/7, color:p===tree.leaves ? green : violet,
    }))),
  ];
  const xByte = (offset: number) => 20 + 920*offset/m.proof.length;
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

  return <svg width="100%" viewBox="0 0 960 872" class="im-art arg-plate"
    role="group" aria-label="Inside the SLAB proof. Select a circuit side, transcript byte or Merkle path to inspect its source.">
    <path d="M18 181H942 M18 384H942 M18 543H942 M18 776H942" stroke={rule} fill="none"/>
    <text x="20" y="25" class="im-label" fill={cyan}>01  /  REGISTERED CIRCUIT</text>
    <Show when={m.program}>{program => <>
      <text x="346" y="25" class="im-sub" text-anchor="end">{fmt(program().rows)} AND rows</text>
      <For each={program().sides}>{(s,i) => <g transform={`translate(${20+118*i()} 43)`}
        {...target(`Inspect ${s.label} wiring`, () => selectTerm(s.at))}
        onClick={e=>{
          const mat = e.currentTarget.getScreenCTM();
          if (!mat) return;
          const {x,y} = new DOMPoint(e.clientX,e.clientY).matrixTransform(mat.inverse());
          let best = Infinity, at = s.at;
          for (const [bin, pos] of s.first) {
            const d = (bin%32*3+1.5-x)**2 + (Math.floor(bin/32)*3+1.5-y)**2;
            if (d < best) { best = d; at = pos; }
          }
          selectTerm(at);
        }}>
        <title>{s.label} · {fmt(s.count)} references · {fmt(program().words)} words · select the nearest occupied cell</title>
        <rect width="96" height="96" fill={s.color} fill-opacity=".035" stroke={s.color} stroke-width=".75"/>
        <For each={s.paths}>{(path,k) => <path d={path} fill={s.color} opacity={.29+.23*k()}/>}</For>
        <text x="48" y="113" text-anchor="middle" fill={s.color} class="im-label">{s.label}</text>
      </g>}</For>
      <text x="127" y="96" fill={ink} text-anchor="middle" class="im-title">∧</text>
      <text x="245" y="96" fill={ink} text-anchor="middle" class="im-title">=</text>
      <Show when={selectedTerm()}>{term =>
        <rect x={term().x-1} y={term().y-1} width="5" height="5" stroke={orange} fill="none" stroke-width="1.5" pointer-events="none"/>
      }</Show>
      <Show when={!selectedTerm() && progress()>0 && progress()<.12}>
        <g transform={`translate(0 ${43+96*time(progress(),0,.12)})`} pointer-events="none">
          <path d="M20 0h96 M138 0h96 M256 0h96" stroke={orange} stroke-width="2"/>
          <path d="M20 0h96 M138 0h96 M256 0h96" stroke={orange} stroke-width="9" opacity=".18"/>
        </g>
      </Show>
      <text x="20" y="173" class="im-sub">Rows × word indices · {fmt(program().terms)} public terms</text>
    </>}</Show>
    <Show when={!m.program}><text x="20" y="95" class="im-sub">WPRG key unavailable</text></Show>
    <g {...choose(m.outer,.13)}>
      <title>Last four reductions, shown schematically. Each challenge fixes another variable.</title>
      <For each={range(5)}>{k => <g>
        <For each={range(depth(k))}>{i => <>
          <Show when={k < 4}>
            <path d={`M${405+k*53} ${fy(k,i)} c28 0 25 ${fy(k+1,i>>>1)-fy(k,i)} 53 ${fy(k+1,i>>>1)-fy(k,i)}`}
              fill="none" stroke={atRound() === k ? orange : cyan} stroke-width={atRound()===k ? 2 : .85}/>
          </Show>
          <circle cx={405+k*53} cy={fy(k,i)} r={2+k*.65} fill={background} stroke={cyan}/>
        </>}</For>
        <text x={405+k*53} y="156" text-anchor="middle" class="im-label" fill={cyan}>{depth(k)}</text>
      </g>}</For>
      <text class="im-sub" x="511" y="173" text-anchor="middle">Final four variables</text>
    </g>
    <text x="672" y="62" class="im-title" fill={ink}>One claim per round</text>
    <text x="672" y="89" class="arg-equation" font-family="Georgia, serif" font-size="18" font-style="italic" fill={cyan}>gₖ(0) + gₖ(1) = Sₖ</text>
    <text x="672" y="115" class="arg-equation" font-family="Georgia, serif" font-size="18" font-style="italic" fill={cyan}>Sₖ₊₁ = gₖ(rₖ)</text>
    <text x="672" y="141" class="im-sub">Keccak derives rₖ from the transcript.</text>
    <text x="672" y="161" class="im-sub">Addition in this field is XOR.</text>
    <text x="402" y="25" class="im-label" fill={cyan}>EXT3  /  GF(2¹⁹²)</text>
    <CodeRef x={891} y={20} topic="wprg"/>

    <text x="20" y="208" class="im-label" fill={cyan}>02  /  TWO SUMCHECKS</text>
    <text x="789" y="208" text-anchor="end" class="im-sub">Each tile shows the first byte of one 24-byte Ext3 value.</text>
    <CodeRef x={891} y={203} topic="sumcheck"/>
    <path d={`M188 231h${6*step-4} M${188+6*step} 231H${792-step} M${796-step} 231H792`} stroke={muted}/>
    <text x={188+3*step} y="227" class="im-label" text-anchor="middle" fill={muted}>6 bits</text>
    <text x={188+(n+5)*step/2} y="227" class="im-label" text-anchor="middle" fill={muted}>{n-7} row or word coordinates</text>
    <text x={794-step/2} y="227" class="im-label" text-anchor="middle" fill={muted}>s</text>
    <text x="20" y="257" class="im-title" fill={violet}>Outer</text>
    <text x="20" y="277" class="im-sub">{n} cubic rounds</text>
    <text x="20" y="318" class="im-title" fill={cyan}>Inner</text>
    <text x="20" y="338" class="im-sub">{n} quadratic rounds</text>
    <For each={["g(0)","g(X₀)","g(X₀+1)","c₀","c₂"]}>{(name,i) =>
      <text x="178" y={251 + 20*i() + (i()>=3?7:0)} text-anchor="end" class="im-label" fill={muted}>{name}</text>
    }</For>
    {sumcheck(outer,238,violet,.12,"Outer")}
    {sumcheck(inner,305,cyan,.29,"Inner")}
    <For each={[m.triple,m.mask]}>{(row,j) => <For each={row}>{(p,i) => {
      const x = 817+41*i(), y = 255+j()*67;
      return <>
        <text x={x+16} y={y-5} text-anchor="middle" class="im-label" fill={muted}>{j() ? ["ΣM","z","M(ρ)"][i()] : p.label}</text>
        {byteCell(p,x,y,orange,j() ? (i() === 0 ? .29 : .459) : .289, p.label,32)}
      </>;
    }}</For>}</For>
    <text x="20" y="369" class="im-sub">Outer checks A · B + C. Inner links the gate values to words and public inputs. The selector s mixes in blinding.</text>

    <text x="20" y="408" class="im-label" fill={cyan}>03  /  RING SWITCH</text>
    <text x="351" y="408" class="im-label" fill={green}>BASEFOLD  /  13 ROUNDS</text>
    <text x="536" y="409" class="arg-equation" font-family="Georgia, serif" font-size="18" font-style="italic" fill={green}>u′ = u + (r + τ)(u + v)</text>
    <text x="828" y="407" text-anchor="end" class="im-sub">{fmt(2**(m.proof[6]!+2))} → {m.final.children!.length} coeffs</text>
    <CodeRef x={286} y={403} topic="ring"/>
    <CodeRef x={891} y={403} topic="folding"/>
    <For each={m.ring.children}>{(p,i) =>
      <g transform={`translate(${20+i()%16*10} ${427 + Math.floor(i()/16)*17})`}
        {...choose(p, .46+(i()+.5)*.11/64,p.label,{name:"ring",first:!i(),across:1,down:16})}>
        <title>{p.label} · {span(p)}</title>
        <rect width="9" height="16" fill={cyan} fill-opacity={.12 + .88*m.proof[p.start]!/255}
          stroke={hit(p,selected()) ? orange : "none"}/>
      </g>
    }</For>
    <For each={range(4)}>{i => <path d={`M182 ${435+17*i} Q203 ${435+17*i} 221 461`} stroke={cyan} fill="none"/>}</For>
    <circle cx="226" cy="461" r="12" fill={background} stroke={cyan}/>
    <text x="226" y="466" text-anchor="middle" fill={cyan}>Σ</text>
    <path d="M238 461H299 M294 457l5 4-5 4" stroke={green} fill="none"/>
    <text x="260" y="449" class="arg-equation" font-family="Georgia, serif" font-size="18" font-style="italic" fill={green}>α</text>
    <text x="20" y="517" class="im-sub">64 bit positions → one packed claim</text>
    <For each={m.folds}>{(p,i) => {
      const x = 322 + 43*i(), h = 84-4*i(), top = 465-h/2;
      const lit = createMemo(() => hit(p,selected()) || (progress() >= .57 && progress() < .715 &&
        i() === Math.floor(13 * time(progress(),.57,.715))));
      return <g {...choose(p,.57+(i()+.5)*.145/13,p.label,{name:"fold",first:!i(),across:1,down:1})}>
        <title>{p.label} · {span(p)} · {p.detail}</title>
        <path d={`M${x+17} ${top}l26 2v${h-4}l-26 2`} fill={green} fill-opacity=".035" stroke={muted} stroke-width=".55"/>
        <rect x={x} y={top} width="17" height={h} stroke={lit() ? orange : green} fill={lit() ? orange : green}
          fill-opacity={lit() ? .65 : .10}/>
        <path d={`M${x+8.5} ${top}v${h}` + range(Math.ceil(h/7)-1).map(k => `M${x} ${top+(k+1)*7}h17`).join("")}
          stroke={green} fill="none" stroke-width=".65"/>
        <text x={x+8.5} y="527" class="im-label" fill={green} text-anchor="middle">{i()+1}</text>
      </g>;
    }}</For>
    <g {...choose(m.final,.72)}>
      <title>Final coefficients · {span(m.final)}</title>
      <rect x="881" y="449" width="36" height="32" fill={background} stroke={orange}/>
      <For each={m.final.children}>{(p,i) => {
        const h = 32 / (m.final.children!.length/2);
        return <rect x={882+i()%2*18} y={450+Math.floor(i()/2)*h} width="16" height={h-2} fill={orange} fill-opacity={.2+.8*m.proof[p.start]!/255}/>;
      }}</For>
      <text x="899" y="527" class="im-label" fill={orange} text-anchor="middle">final</text>
    </g>
    <Show when={progress()>=.46 && progress()<.57}>
      <rect x={19+10*(bit()%16)} y={426+17*Math.floor(bit()/16)}
        width="11" height="18" fill="none" stroke={orange} stroke-width="2" pointer-events="none"/>
    </Show>
    <Show when={progress()>=.57 && progress()<.723}>
      <circle cx={320 + time(progress(),.57,.723)*580} cy="465" r="5" stroke={background} fill={orange} pointer-events="none"/>
    </Show>

    <text x="20" y="567" class="im-label" fill={green}>04  /  SEVEN MERKLE TREES</text>
    <g {...choose(m.work,.726)}>
      <title>{m.work.detail} · {span(m.work)}</title>
      <text x="244" y="567" class="im-label" fill={orange}>16-bit work → 195 draws</text>
    </g>
    <text x="446" y="567" class="im-sub">Choose a branch to follow one query across folds.</text>
    <CodeRef x={891} y={562} topic="slabQueries"/>
    <For each={m.trees}>{(t,i)=>tree(t,i())}</For>
    <text x="20" y="803" class="im-label" fill={ink}>SLAB v2  /  {fmt(m.proof.length)} B</text>
    <text x="420" y="803" text-anchor="end" fill={green} class="im-label">■ Leaf values</text>
    <text x="601" y="803" text-anchor="end" fill={violet} class="im-label">■ Sibling hashes</text>
    <text x="940" y="803" class="im-label" text-anchor="end" fill={muted}>
      {fmt(m.work.end)} B before openings · {((1-m.work.end/m.proof.length)*100).toFixed(1)}% openings
    </text>
    <For each={ruler}>{(s,i) => <g {...choose(s.p,s.time,s.p.label,{name:"bytes",first:!i(),across:1,down:1})}>
      <title>{s.p.label} · {span(s.p)}</title>
      <rect x={xByte(s.p.start)} y="813" width={920*size(s.p)/m.proof.length} height="14" fill={s.color}/>
    </g>}</For>
    <For each={m.trees}>{tree=><path d={`M${xByte(tree.p.start)} 810v20`} stroke={background} stroke-width="1.6" pointer-events="none"/>}</For>
    <path d="M0 809V831" stroke={orange} stroke-width="2.5" transform={`translate(${xByte(current())} 0)`} pointer-events="none"/>
    <Show when={selectedTerm()} fallback={<>
      <text x="20" y="852" class="im-label" fill={orange}>@ {fmt(detail().offset)}</text>
      <text x="118" y="852" class="im-label" fill={ink}>{detail().path}</text>
      <text x="748" y="852" text-anchor="end" class="im-label" fill={cyan}>{detail().sample}</text>
      <text x="940" y="852" class="im-label" fill={muted} text-anchor="end">{span(detail().part)}</text>
    </>}>{term=><>
      <text x="20" y="852" class="im-label" fill={orange}>@ {fmt(term().at)}</text>
      <text x="118" y="852" class="im-label" fill={ink}>
        WPRG · row {fmt(term().row)} · {"ABC"[term().side]} · word {fmt(term().word)} · {term().op}
      </text>
      <text x="748" y="852" text-anchor="end" class="im-label" fill={cyan}>
        {[...props.proof.vk!.subarray(term().at,term().at+6)].map(hex).join(" ")}
      </text>
      <text x="940" y="852" class="im-label" fill={muted} text-anchor="end">key bytes {term().at}–{term().at+5}</text>
    </>}</Show>
  </svg>;
}
