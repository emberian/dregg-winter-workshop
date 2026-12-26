// SPDX-License-Identifier: AGPL-3.0-or-later
import { For, type JSX, Show, createMemo, createSignal } from "solid-js";
import { hex } from "../../wallet-ext/src/wire";
import { count, said, size } from "../format";
import { type Packet, type Specimen, blindPrefix, blindSpecimen, example, flip, headerSpecimen, packets, shardHeader, slabSpecimen, zoleanHeaders } from "../lib/byte_flipper";
import { Badge, Copy, Field, Tabs } from "../ui";
import "./proof_inspector.css";

const lenses = [["use", "Use"], ["verify", "Verify / Math"], ["wire", "Wire / Agent"]] as const;
type Lens = typeof lenses[number][0];

type Props = {
  packet: Packet;
  children: JSX.Element;
  verify?: JSX.Element;
  wire?: JSX.Element;
  source?: Specimen | undefined;
};

/** Keep the action and its entered values mounted while the user inspects a
 * copy. A new source discards mutations, including those on a previous node. */
export function ProofLenses(p: Props) {
  const [lens, select] = createSignal<Lens>("use"), [kind, choose] = createSignal<Packet>(p.packet);
  const [files, load] = createSignal<Specimen[]>([]), [index, pick] = createSignal(0);
  const [error, warn] = createSignal(""), [pin, setPin] = createSignal("");
  const source = createMemo(() => kind() === p.packet ? p.source : undefined);
  const current = createMemo(() => files()[index()] ?? source() ?? example(kind()));
  const header = createMemo(() => kind() === "zolean" ? shardHeader(current().bytes) : undefined);
  let turn = 0;
  function reset() { turn++; load([]); pick(0); warn(""); }
  async function open(file: File) {
    reset();
    const id = turn;
    try {
      if (file.size > (kind() === "zolean" ? 64 : 16) * 1024 ** 2) throw new Error("File too large for local inspection.");
      const b = new Uint8Array(await (kind() === "toprf" ? file.slice(0, blindPrefix) : file).arrayBuffer());
      if (turn !== id) return;
      const items = kind() === "zolean" ? zoleanHeaders(b, pin().trim() || undefined).map(headerSpecimen)
        : kind() === "toprf" ? [blindSpecimen(b)] : [slabSpecimen(b)];
      load(items);
    } catch (e) { if (turn === id) warn(said(e)); }
  }
  const label = () => files().length ? "Local file" : source() ? "Current input" : "Example";
  return <div class="proof-lenses">
    <Tabs name="Proof lens" of={lenses} value={lens()} set={select} />
    <div hidden={lens() !== "use"}>{p.children}</div>
    <Show when={lens() !== "use"}>
      <div class="stack">
        <div class="lens-head">
          <label class="field"><span>Inspect</span>
            <select value={kind()} onChange={e => { reset(); choose(e.currentTarget.value as Packet); }}>
              <For each={Object.keys(packets) as Packet[]}>{k => <option value={k}>{packets[k]}</option>}</For>
            </select>
          </label>
          <Badge kind="local">{label()} · {size(current().bytes.length)}</Badge>
        </div>
        <Show when={header()}>{h => <>
          <div class="lens-head"><span>envRoot48</span><Copy text={h().envRoot48} what="environment root" head={12} tail={8} /></div>
          <Show when={files().length > 1}>
            <label class="field"><span>Shard</span><select value={index()} onChange={e => pick(Number(e.currentTarget.value))}>
              <For each={files()}>{(_, i) => <option value={i()}>{i() + 1} / {files().length}</option>}</For>
            </select></label>
          </Show>
          <details><summary>Compare with a trusted environment</summary>
            <Field name="Independent envRoot48 (96 hex digits)" value={pin()} set={v => { turn++; setPin(v); }} />
            <Show when={pin().trim()}><p role="status">{pin().trim().toLowerCase() === h().envRoot48 ? "Environment pin matches" : "envRoot48 mismatch"}</p></Show>
          </details>
        </>}</Show>
        <Show when={kind() === "zolean" || kind() === "toprf" || kind() === "pqtr16" || kind() === "claim"}>
          <div class="actions">
            <label class="button file">Open {kind() === "zolean" ? ".zolean" : kind() === "toprf" ? "DRGBLD03" : "SLP1 proof"} locally
              <input type="file" onChange={e => {
                const file = e.currentTarget.files?.[0];
                e.currentTarget.value = "";
                if (file) void open(file);
              }} />
            </label>
            <Show when={files().length}><button type="button" onClick={reset}>Close file</button></Show>
          </div>
        </Show>
        <Show when={error()}><p role="alert" class="banner">{error()}</p></Show>
        <Show when={current()} keyed>{s => <Inspector sample={s} lens={lens()} kind={kind()} pin={pin().trim()} />}</Show>
        <p class="fine">Local structure and reference checks only. Proof validity requires the protocol verifier.</p>
        <Show when={kind() === p.packet}>{lens() === "verify" ? p.verify : p.wire}</Show>
      </div>
    </Show>
  </div>;
}

const PAGE = 32;
const byte = (v: number) => v.toString(16).padStart(2, "0");
function Inspector(p: { sample: Specimen; kind: Packet; lens: Lens; pin: string }) {
  const s = p.sample, original = s.bytes;
  const [bytes, edit] = createSignal(original), [at, select] = createSignal(0);
  const failed = createMemo(() => {
    const failure = s.check(bytes());
    if (failure) return failure;
    if (p.kind === "zolean" && p.pin && p.pin.toLowerCase() !== shardHeader(bytes()).envRoot48)
      return { at: 72, reason: "envRoot48 mismatch" };
  });
  const offset = () => Math.floor(at() / PAGE) * PAGE;
  const end = () => Math.min(bytes().length, offset() + PAGE);
  const field = () => s.spans.find(r => at() >= r.start && at() < r.end)!;
  const retired = () => p.kind === "vpir" && !!failed();
  const positions = createMemo(() => Array.from({ length: end() - offset() }, (_, i) => offset() + i));
  const change = (pos: number, bit: number) => {
    if (retired()) return;
    select(pos);
    edit(flip(bytes(), pos, bit));
  };
  const reset = () => { edit(original); select(0); };
  return <div class="viz-box proof-bytes">
    <p class="fine">{s.scope}</p>
    <Show when={p.lens === "verify"} fallback={<>
      <div class="lens-head"><strong>Original bytes · {offset()}–{Math.min(original.length, offset() + PAGE) - 1}</strong><Copy text={hex(original.subarray(offset(), offset() + PAGE))} what="original page in hex" /></div>
      <code>{hex(original.subarray(offset(), Math.min(original.length, offset() + PAGE)))}</code>
      <For each={s.spans.filter(r => r.end > r.start)}>{r => <div class="lens-head">
        <span>{r.name}</span><code>{r.start}–{r.end - 1}</code>
      </div>}</For>
    </>}>
      <div class="lens-head">
        <label class="field"><span>Jump to field</span><select value={field().start} onChange={e => select(Number(e.currentTarget.value))}>
          <For each={s.spans.filter(r => r.end > r.start)}>{r =>
            <option value={r.start} disabled={r.start >= bytes().length}>{r.name}</option>}</For>
        </select></label>
        <button type="button" onClick={reset}>{retired() ? "New example session" : "Reset bytes"}</button>
      </div>
      <div role="group" aria-label="Flip a byte" class="byte-grid">
        <For each={positions()}>{i => <button type="button" class="byte-cell"
          data-selected={at() === i || undefined} data-flipped={bytes()[i] !== original[i] || undefined}
          aria-label={"Flip byte " + i + " (" + byte(bytes()[i]!) + ")"} title={"Byte " + i}
          disabled={retired()} onClick={() => change(i, 0)}>{byte(bytes()[i]!)}</button>}</For>
      </div>
      <div class="lens-head">
        <button type="button" disabled={!offset()} onClick={() => select(offset() - PAGE)}>Previous</button>
        <span class="mono">{count(offset())}–{count(end() - 1)} / {count(bytes().length)}</span>
        <button type="button" disabled={end() === bytes().length} onClick={() => select(end())}>Next</button>
      </div>
      <div class="bit-toggles" role="group" aria-label="Flip a bit">
        <span class="mono">#{at()} · {byte(original[at()]!)} → {byte(bytes()[at()]!)}</span>
        <For each={[7, 6, 5, 4, 3, 2, 1, 0]}>{bit =>
          <button type="button" class="bit-btn" disabled={retired()} aria-label={"Flip bit " + bit}
            data-on={!!(bytes()[at()]! & (1 << bit))} onClick={() => change(at(), bit)}>{(bytes()[at()]! >> bit) & 1}</button>
        }</For>
      </div>
      <Show when={p.kind === "pqtr16" && original.length === 120 && s.spans[0]?.name === "Guardian policy root"}>
        <button type="button" class="text" disabled={bytes().length !== 120} onClick={() => { select(0); edit(bytes().slice(0, 112)); }}>Drop lane word</button>
      </Show>
      <div role="status" class={failed() ? "bn-refusal" : "bn-accept"}>
        <strong>{failed() ? "Refused · " + failed()!.reason : "Local checks pass"}</strong>
        <small>{failed() ? "Check at byte " + failed()!.at : "Select any byte to flip its low bit."}</small>
      </div>
    </Show>
  </div>;
}
