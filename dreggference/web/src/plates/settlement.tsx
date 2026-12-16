import { createMemo, createUniqueId, createSignal, For, Show, type JSX } from "solid-js";
import { ids, type PlateProps } from "./types";
import { CodeRef } from "./code-ref";
import { readStatement, type ProofEvidence } from "../evidence";
import { pathTrace } from "../coreceipt";
import { explorerTransactionUrl } from "../api";

const cyan = "var(--im-cyan)", violet = "var(--im-violet)", orange = "var(--im-orange)";
const green = "var(--im-green)", muted = "var(--im-muted)", edge = "var(--im-rule)";
const pane = "var(--im-pane)", bg = "var(--im-bg)";
const n = (x: number) => x.toLocaleString("en-US");
const short = (x: string) => x.slice(0, 7) + "…" + x.slice(-6);
const clamp = (x: number) => Math.min(1, Math.max(0, x));
// Together the upload and verification rows occupy 68% of playback.
// Reserve time for the single close and all twelve path hashes. The chart
// uses transaction order, with observed elapsed seconds beside each slot.
const line = 0.68, closed = 0.8;
const x0 = 165, span = 504;

function target(name: string, run: () => void) {
  return {
    tabindex: 0, role: "button", "aria-label": name, class:"im-hot",
    onClick: run,
    onKeyDown(e: KeyboardEvent) {
      if (e.key === "Enter" || e.key === " ") { e.preventDefault(); e.stopPropagation(); run(); }
    },
  } as const;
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
    return {...r, begin, checks, writes, fees, units, index:i, tx:p.history![i]!};
  });
  return { events, checks, writes, units };
}

export function Settlement(props: PlateProps) {
  const id = () => ids(props.bundle, props.proof);
  const fact = createMemo(() => readStatement(props.bundle.data, props.bundle.signature));
  const log = createMemo(() => history(props.proof));
  const rows = () => log().events;
  const last = () => rows().length - 1;
  const length = () => props.proof.proof?.length ?? 0;
  const tick = () => clamp(props.progress / line) * last();
  const index = createMemo(() => Math.max(0, Math.floor(tick()+1e-8)));
  const now = () => rows()[index()];
  const close = () => clamp((props.progress-line)/(closed-line));
  const cursor = () => x0 + (tick()+0.5)*pitch();
  const pitch = () => span / Math.max(1, rows().length);
  const x = (i:number) => x0 + i*pitch();
  const lookup = (i: number) => {
    const row = rows()[i];
    if (!row) return;
    props.seek(last() > 0 ? line*i/last() : line);
    if (row.end > row.begin) props.select(id().proof, row.begin);
    else if (row.phase === "settle") props.select(id().receipt, 0);
    else props.select(id().stage);
  };
  const trace = createUniqueId();
  const peak = createMemo(() => Math.max(1, ...rows().map(r => r.cu)));
  const bytesCurve = createMemo(() => {
    let d = "M" + x0 + ",74";
    for (const r of rows()) d += "V" + (74 - 40*r.end/length()) + "H" + x(r.index+1);
    return d;
  });
  const firstCheck = createMemo(() => rows().find(r => r.phase === "verify"));
  const byteRow = createMemo(() => props.selected === id().proof
    ? rows().find(r => r.begin <= props.offset && r.end > props.offset) : undefined);
  const scrub: JSX.EventHandler<SVGRectElement,PointerEvent> = e => {
    if (e.type === "pointerdown") e.currentTarget.setPointerCapture(e.pointerId);
    if (!e.currentTarget.hasPointerCapture(e.pointerId)) return;
    const matrix = e.currentTarget.getScreenCTM();
    if (!matrix) return;
    const at = new DOMPoint(e.clientX, e.clientY).matrixTransform(matrix.inverse()).x;
    const row = Math.min(last(), Math.max(0, Math.floor((at-x0)/pitch())));
    // Scrubbing a large upload should not re-open the proof reader for
    // every pixel. Publish the selected range when the gesture ends.
    if (e.type === "pointerup") lookup(row);
    else if (last() > 0) props.seek(line*row/last());
  };
  function step(e:KeyboardEvent) {
    const i = index();
    const to: Record<string,number> = {Home:0,End:last(),ArrowRight:i+1,ArrowLeft:i-1};
    if (to[e.key] === undefined) return;
    e.preventDefault();
    e.stopPropagation();
    lookup(to[e.key]!);
  }
  const pathData = createMemo(() => {
    const f = fact(), data = props.bundle.data;
    const leaves = "outputs" in f ? f.outputs : [f.proceeds];
    return leaves.map((cm, i) => {
      const at = "outputs" in f ? f.first+i : data.leaf;
      const path = (data.paths?.[i] ?? data.path);
      const trace = at !== undefined && path ? pathTrace(cm, at, path) : undefined;
      return {cm, index:i, at, path, trace};
    });
  });
  const [which, choose] = createSignal(0);
  const leaf = createMemo(() => pathData().find(o => {
    const ref = id().output(o.index);
    return props.selected === ref || props.selected === ref + "/path";
  }) ?? pathData()[which()] ?? pathData()[0]!);
  const selectedPath = () => id().output(leaf().index)+"/path";
  const pathProgress = () => 12 * clamp((props.progress-closed)/(1-closed));
  const level = createMemo(() => Math.min(11, Math.floor(pathProgress())));
  const activeStep = () => props.selected === selectedPath()
    && !props.playing ? Math.min(11, Math.floor(props.offset / 97)) : level();
  const markers = createMemo(() => {
    const f = fact();
    if ("outputs" in f) return [f.marker, f.marker1];
    return [f.marker, ...("fundingMarkers" in f ? f.fundingMarkers.map(m => m.marker) : [])];
  });
  const count = () => log().checks;
  const stageBalance = () => {
    const f = fact();
    return props.proof.kind === "funding" && "fundingReleased" in f ? f.fundingReleased : f.released;
  };
  const tx = () => props.bundle.data.transaction;
  const paired = () => props.bundle.proofs.length === 2;

  return (
    <svg class="im-art im-settlement" role="group" viewBox="0 0 960 482" width="100%" aria-label="Solana settlement, from proof upload to pool membership">
      <title>Proof staging, verification and settlement on Solana Devnet</title>
      <g class="im-label" fill={cyan}>
        <text x="18" y="20">01 / STAGE THE PROOF</text>
      </g>
      <CodeRef x={611} y={15} topic="stage" />
      <Show when={now()} fallback={
        <g>
          <text x="18" y="79" class="im-title">The receipt identifies the proof. Stage history is unavailable.</text>
          <a href={"#explorer/" + props.bundle.signature}>
            <text x="18" y="112" fill={cyan}>Recover stage transactions in Explorer →</text>
          </a>
        </g>
      }>
        <g {...target("Open proof stage", () => props.select(id().stage))}>
          <text x="212" y="20" class="im-sub">{n(rows().length)} transactions · {n(log().writes)} writes</text>
        </g>
        <g {...target("Inspect uploaded proof", () => props.select(id().proof,0))}>
          <text x="18" y="50" class="im-sub">Uploaded</text>
          <text x="18" y="70" class="im-title" fill={cyan}>{n(now()!.end)} B</text>
        </g>
        <g {...target("Stage compute and fees", () => props.select(id().stage))}>
          <text class="im-sub" x="18" y="105">Compute to date</text>
          <text x="18" y="125" class="im-title" fill={violet}>{n(now()!.units)} CU</text>
        </g>
        <defs>
          <clipPath id={trace}><rect x={x0} y="26" width={cursor()-x0} height="108"/></clipPath>
        </defs>
        <g stroke={edge}>
          <path d="M165 74H669 M165 131H669 M165 82H669 M165 30H669" />
          <For each={[0, .25, .5, .75, 1]}>{t =>
            <line x1={x0+t*span} x2={x0+t*span} y1="30" y2="131" stroke-dasharray="2 4"/>
          }</For>
        </g>
        <defs>
          <g id={trace+"-series"}>
            <path d={bytesCurve() + "V74Z"} fill={cyan} opacity=".18"/>
            <path d={bytesCurve()} fill="none" stroke={cyan} stroke-width="1.6"/>
            <For each={rows()}>{r =>
              <rect x={x(r.index)} width={pitch()*.83} y={131-Math.max(1.5,46*r.cu/peak())}
                height={Math.max(1.5,46*r.cu/peak())}
                fill={r.phase === "verify" ? violet : r.phase === "settle" ? orange : cyan}/>
            }</For>
          </g>
        </defs>
        <use href={"#"+trace+"-series"} opacity=".42"/>
        <use href={"#"+trace+"-series"} clip-path={"url(#"+trace+")"}/>
        <Show when={byteRow()}>{b =>
          <rect x={x(b().index)} width={pitch()} y="30" height="101" fill={green} opacity=".3"/>
        }</Show>
        <path d={"M"+cursor()+" 28V134"} stroke={orange} stroke-width="1.5"/>
        <circle cx={cursor()} cy={74 - 40*now()!.end/length()} fill={orange} r="3.5"/>
        <rect x={x0} width={span} y="26" height="110" fill="transparent"
          cursor="ew-resize" class="im-scrub" role="slider" tabindex="0"
          aria-label="Staging transaction" aria-valuemin={1} aria-valuemax={rows().length}
          aria-valuenow={index()+1} onPointerDown={scrub} onPointerMove={scrub} onPointerUp={scrub} onKeyDown={step}/>
        <text x="18" y="159" class="im-sub">CU per transaction</text>
        <Show when={firstCheck()}>{first =>
          <g {...target("Go to first verification transaction", () => lookup(first().index))}>
            <circle cx="171" cy="154" r="4" fill={violet}/>
            <text x="182" y="159">Verification starts at {n(first().end)} B</text>
          </g>
        }</Show>
        <g {...target("Last transaction", () => lookup(last()))}>
          <text x="669" y="159" text-anchor="end" class="im-sub">
            {n(length())} B · {n(log().units)} CU total →
          </text>
        </g>

        <rect x="696" y="4" width="247" height="162" rx="3" fill={pane} stroke={edge}/>
        <g><a href={explorerTransactionUrl(now()!.tx.signature)} target="_blank" rel="noreferrer">
          <text x="710" y="25" class="im-label" fill={cyan}>
            TX {index()+1} / {rows().length} · {now()!.tx.slot} ↗
          </text>
        </a></g>
        <text x="710" y="49" class="im-title">
          {now()!.phase === "verify" && now()!.end > now()!.begin ? "Write + verify" :
            now()!.phase === "settle" ? "Close & settle" : now()!.phase === "verify" ? "Verify" :
            now()!.phase === "upload" ? "Write proof" : now()!.phase === "init" ? "Allocate" : "Freeze"}
        </text>
        <text x="928" y="49" text-anchor="end" class="im-sub">+{now()!.tx.blockTime - rows()[0]!.tx.blockTime} s</text>
        <g {...target("Inspect this transaction’s contribution", () => lookup(index()))}>
          <text x="710" y="73" class="im-label" fill={now()!.end > now()!.begin ? cyan : violet}>
            {now()!.end > now()!.begin ? "Bytes " + n(now()!.begin) + "–" + n(now()!.end-1) + " →"
              : now()!.phase === "settle" ? "80-byte receipt →" : "Stage account →"}
          </text>
        </g>
        <line x1="710" x2="928" y1="85" y2="85" stroke={edge}/>
        <text x="710" y="106" class="im-sub">Compute</text>
        <text x="710" y="129" class="im-sub">Fees to date</text>
        <text x="710" y="151" class="im-sub">Stage</text>
        <g text-anchor="end" class="im-label">
          <text x="928" y="106">{n(now()!.cu)} CU</text>
          <text x="928" y="129">{n(now()!.fees)} lamports</text>
          <text x="928" y="151">{now()!.stage === undefined ? "—" : n(now()!.stage!) + " lamports"}</text>
        </g>
      </Show>

      <path d="M18 181H942M18 337H942" stroke={edge}/>
      <text x="18" y="205" class="im-label" fill={violet}>02 / VERIFY &amp; CLOSE</text>
      <CodeRef x={608} y={199} topic="receipt"/>
      <g {...target("Inspect the frozen verification key", () => props.select(id().key,0))}>
        <text x="18" y="238">Frozen key →</text>
        <text x="18" y="257" class="im-label" fill={violet}>{short(props.proof.receipt.slice(16,80))}</text>
      </g>
      <g {...target("Inspect the public statement", () => props.select(id().statement,0))}>
        <text x="18" y="289">Public inputs →</text>
        <text x="18" y="308" class="im-label" fill={cyan}>{props.proof.words.length/8} words</text>
      </g>
      <path d="M134 241 C156 241 151 263 175 263" stroke={violet} fill="none"/>
      <path d="M134 288 C156 288 151 270 175 270" stroke={cyan} fill="none"/>
      <g {...target("Verification transactions", () => firstCheck() ? lookup(firstCheck()!.index) : props.select(id().stage))}>
        <circle cx="217" cy="266" r="42" fill={pane} stroke={edge} stroke-width="6"/>
        <circle cx="217" cy="266" r="42" fill="none" stroke={violet} stroke-width="6"
          transform="rotate(-90 217 266)" pathLength="1"
          stroke-dasharray={((now()?.checks ?? 0) / Math.max(1,count())) + " 1"}/>
        <text x="217" y="265" class="im-title" text-anchor="middle">
          {count() ? (now()?.checks ?? 0) + "/" + count() : "—"}
        </text>
        <text x="217" y="282" class="im-sub" text-anchor="middle">verify txs</text>
      </g>
      <path d="M262 266H308m-6-4 6 4-6 4" stroke={muted} fill="none"/>
      <circle cx={262+46*close()} cy="266" r="3.3" fill={violet}/>
      <text x="466" y="230" text-anchor="middle" class="im-title">PQVERF02 · 80 bytes</text>
      <For each={[
        [0,8,"Tag",muted], [8,40,"Key digest",violet], [40,72,"Statement root",cyan],
        [72,80,"Info",orange],
      ] as const}>{([start,end,label,color]) => {
        const width = (end-start)*3.8;
        return (
          <g {...target(label+" in receipt", () => props.select(id().receipt,start))}>
            <title>{label} · bytes {start}–{end-1} · {props.proof.receipt.slice(2*start,2*end)}</title>
            <rect x={315+start*3.8} y="249" width={width-2} height="34"
              fill={color} fill-opacity={0.08+0.17*close()} stroke={color}
              stroke-width={props.selected === id().receipt && start <= props.offset && props.offset < end ? 2.7 : 1}/>
            <text class="im-label" fill={color} font-size={width < 40 ? "11px" : "12px"} x={314+(start+end)*1.9} y="270"
              text-anchor="middle">{label}</text>
            <text x={315+start*3.8} y="300" class="im-label">{start}</text>
          </g>
        );
      }}</For>
      <path d="M623 266H648Q655 266 655 259V237H683M655 260V294H683" fill="none" stroke={muted}/>
      <circle cx="655" cy="266" r="3" fill={orange}/>
      <g {...target("Open settlement transaction", () => props.select(id().tx))}>
        <text x="697" y="205" class="im-label" fill={orange}>CLOSE · SLOT {tx().slot} →</text>
        <text x="697" y="235" class="im-title">Release stage balance</text>
        <text x="697" y="255" class="im-label" fill={orange}>
          {n(stageBalance()) + " → 0 lamports"}
        </text>
        <text x="697" y="291" class="im-title">Spent markers</text>
        <text x="697" y="312" class="im-label">
          {n(fact().retained)} lamports · {paired() ? "both stages" : "settlement"}
        </text>
      </g>
      <For each={markers()}>{(address,i) => {
        const marker = () => id().marker(i()+1);
        const x = 845 + 35*i();
        return (
          <g {...target("Inspect nullifier " + (i()+1), () => props.select(marker(),0))}>
            <title>{address}</title>
            <circle cx={x} cy="285" r="12" fill={props.selected===marker()?pane:bg} stroke={orange}
              stroke-width={props.selected===marker()?3:1}/>
            <text x={x} y="289" text-anchor="middle" class="im-label" fill={orange}>{i()+1}</text>
          </g>
        );
      }}</For>
      <Show when={paired()}>
        <g {...target("Switch to the other stage", () => props.stage(props.proof.kind === "funding" ? "fill" : "funding"))}>
          <text x="231" y="205" fill={orange}>
            {props.proof.kind === "funding" ? "Also closes the fill →" : "Also closes funding →"}
          </text>
        </g>
      </Show>

      <text x="18" y="360" class="im-label" fill={green}>03 / {paired() ? "FILL PROCEEDS" : "OUTPUTS"}</text>
      <text x="191" y="360" class="im-sub">Each level hashes four children to one parent</text>
      <CodeRef x={609} y={355} topic="tree"/>
      <For each={pathData()}>{item => {
        const y = () => pathData().length === 1 ? 404 : 384+40*item.index;
        const active = () => leaf() === item;
        return (
          <g {...target("Open output " + (item.index+1), () => {
            choose(item.index);
            props.select(id().output(item.index),0);
          })}>
            <title>{item.cm}</title>
            <rect x="18" y={y()-16} width="118" height="32" rx="2" fill={pane} stroke={active()?green:edge}/>
            <text x="77" y={y()+5} text-anchor="middle" fill={active()?green:muted}>
              {item.at === undefined ? "Output" : "Leaf " + item.at} →
            </text>
            <Show when={active() && item.path}>
              <path d={"M136 "+y()+"C154 "+y()+" 154 "+(385+item.path![0]!.position*12)+" 176 "+(385+item.path![0]!.position*12)}
                fill="none" stroke={green}/>
            </Show>
          </g>
        );
      }}</For>
      <For each={leaf().path ?? []} fallback={
        <text x="192" y="410" class="im-sub">No inclusion path available at this snapshot.</text>
      }>{(step,i) => {
        const pos = i(), x = 176+pos*47;
        const chosen = () => props.selected === selectedPath() && activeStep() === pos;
        const nextY = leaf().path![pos+1] ? 385+leaf().path![pos+1]!.position*12 : 403;
        return (
          <g {...target("Level " + (pos+1) + " of output path", () => {
            props.seek(closed+(1-closed)*(pos+1)/12);
            props.select(selectedPath(), pos*97);
          })}>
            <title>Level {pos+1} · input {step.position} · {leaf().trace?.[pos]}</title>
            <rect x={x-7} y="376" width="43" height="75" fill={chosen()?pane:"transparent"}/>
            <For each={[0,1,2,3]}>{j => {
              const y = 385 + 12*j, current = j === step.position;
              return (
                <>
                  <path d={"M"+x+" "+y+"c12 0 14 "+(403-y)+" 25 "+(403-y)}
                    stroke={current ? green : edge} fill="none" stroke-width={current ? 1.6 : 1}/>
                  <circle cx={x} cy={y} r={current ? 3.8 : 2.1}
                    fill={current ? green : muted}/>
                </>
              );
            }}</For>
            <path d={"M"+(x+25)+" 403C"+(x+37)+" 403 "+(x+37)+" "+nextY+" "+(x+47)+" "+nextY}
              fill="none" stroke={green} opacity={pathProgress() > pos ? 1 : .46}/>
            <circle cx={x+25} cy="403" r="4.5" fill={pathProgress()>pos ? green : bg}
              stroke={green} stroke-width={chosen()?3:1.3}/>
            <text x={x+12} y="445" text-anchor="middle" class="im-label"
              fill={activeStep() === pos ? green : muted}>{pos+1}</text>
          </g>
        );
      }}</For>
      <g {...target("Current pool root in the snapshot",
        () => props.select(id().pool, 1392 + 32*(fact().pool.count%208)))}>
        <text x="760" y="382" class="im-title">Pool5 root →</text>
        <text x="760" y="407" class="im-label" fill={green}>{short(fact().pool.root)}</text>
        <text x="760" y="431" class="im-sub">Slot {n(fact().pool.slot)}</text>
      </g>
      <Show when={leaf().trace}>
        <g {...target("Open authentication path", () => props.select(selectedPath(),activeStep()*97))}>
          <text x="18" y="473" class="im-label" fill={green}>TURBOSHAKE →</text>
          <text x="173" y="473" class="im-label">
            Level {activeStep()+1} · position {leaf().path?.[activeStep()]?.position} · parent {short(leaf().trace![activeStep()]!)}
          </text>
          <text x="941" y="473" class="im-sub" text-anchor="end">
            {leaf().trace?.at(-1) === fact().pool.root ? "All 12 levels match the snapshot" : "Path mismatch"}
          </text>
        </g>
      </Show>
    </svg>
  );
}
