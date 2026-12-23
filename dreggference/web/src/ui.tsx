// SPDX-License-Identifier: AGPL-3.0-or-later
// The few parts that every view is made of.
import { type Accessor, For, type JSX, Show, createSignal } from "solid-js";
import { encode } from "uqr";
import { said, short } from "./format";

export const good = <T,>(x: T | { error: string } | undefined): T | undefined => x !== null && typeof x === "object" && "error" in x ? undefined : x as T | undefined;
export const bad = (x: unknown): string | undefined => x !== null && typeof x === "object" && "error" in x ? String((x as { error: unknown }).error) : undefined;

export function Panel(p: { title: string; note?: JSX.Element; side?: JSX.Element; class?: string; children: JSX.Element }) {
  return <section class={"panel " + (p.class ?? "")} aria-label={p.title}>
    <header><h2>{p.title}</h2>{p.side}</header>
    <Show when={p.note}><p class="note">{p.note}</p></Show>
    {p.children}
  </section>;
}
export type Fact = [name: string, value: JSX.Element, tone?: "good" | "bad" | "quiet"];
export const Facts = (p: { of: readonly Fact[] }) => <dl class="facts"><For each={p.of}>{([name, value, tone]) => <><dt>{name}</dt><dd data-tone={tone}>{value}</dd></>}</For></dl>;

const done = (text: string) => navigator.clipboard.writeText(text);
/** Bytes or an address, cut to fit. A press copies all of it. */
export function Copy(p: { text: string; head?: number; tail?: number; what: string }) {
  const [copied, setCopied] = createSignal(false);
  return <button type="button" class="copy" title={p.text.length > 200 ? "Copy " + p.what : p.text} aria-label={`Copy ${p.what}: ${short(p.text, 40, 0)}`}
    onClick={() => void done(p.text).then(() => { setCopied(true); setTimeout(() => setCopied(false), 1200); }, () => {})}>{copied() ? "Copied" : short(p.text, p.head ?? 6, p.tail ?? 4)}</button>;
}
/** A button that copies `text`, and says so. */
export function CopyButton(p: { text: string; name: string; primary?: boolean }) {
  const [is, set] = createSignal<"" | "Copied" | "Not copied">("");
  return <button type="button" classList={{ primary: p.primary }} onClick={() => void done(p.text).then(() => set("Copied"), () => set("Not copied")).then(() => setTimeout(() => set(""), 1500))}>{is() || p.name}</button>;
}

export function Choice<T extends string>(p: { name: string; of: readonly (readonly [T, string])[]; value: T; set: (v: T) => void }) {
  return <div class="choice" role="group" aria-label={p.name}><For each={p.of}>{([v, text]) => <button type="button" aria-pressed={p.value === v} onClick={() => p.set(v)}>{text}</button>}</For></div>;
}
export function Field(p: { name: string; unit?: string; value: string; set: (v: string) => void; numeric?: boolean; placeholder?: string; help?: JSX.Element; area?: boolean }) {
  return <label class="field"><span>{p.name}</span><span class="box">
    <Show when={p.area} fallback={<input type="text" value={p.value} placeholder={p.placeholder ?? ""} inputmode={p.numeric ? "decimal" : "text"} autocomplete="off" autocapitalize="off" spellcheck={false} onInput={e => p.set(e.currentTarget.value)} />}>
      <textarea rows={2} value={p.value} placeholder={p.placeholder ?? ""} autocomplete="off" autocapitalize="off" spellcheck={false} onInput={e => p.set(e.currentTarget.value)} /></Show>
    <Show when={p.unit}><em>{p.unit}</em></Show></span><Show when={p.help}><small>{p.help}</small></Show></label>;
}

/** Something the user starts that takes a while: the button, and what came of it. */
export function doing(run: () => Promise<string | void>) {
  const [state, setState] = createSignal<{ is: "idle" | "busy" } | { is: "done" | "failed"; text: string }>({ is: "idle" });
  const start = async () => {
    if (state().is === "busy") return;
    setState({ is: "busy" });
    try { const text = await run(); setState(text ? { is: "done", text } : { is: "idle" }); } catch (e) { setState({ is: "failed", text: said(e) }); }
  };
  return { state, start, clear: () => { if (state().is !== "busy") setState({ is: "idle" }); } };
}
export type Doing = ReturnType<typeof doing>;
export const Outcome = (p: { of: Doing }) => {
  const text: Accessor<string> = () => { const s = p.of.state(); return "text" in s ? s.text : ""; };
  return <p class="outcome" role={p.of.state().is === "failed" ? "alert" : "status"} data-is={p.of.state().is}>{text()}</p>;
};
export function Go(p: { of: Doing; name: string; busy?: string | undefined; quiet?: boolean; disabled?: boolean }) {
  return <div class="go"><button type="button" classList={{ primary: !p.quiet }} disabled={p.disabled || p.of.state().is === "busy"} aria-busy={p.of.state().is === "busy"} onClick={() => void p.of.start()}>{p.of.state().is === "busy" ? p.busy ?? "Working…" : p.name}</button>
    <Outcome of={p.of} /></div>;
}

/** `text` for the camera of a phone, dark on light whatever the page's colours are. */
export function Code2D(p: { text: string; what: string }) {
  const made = () => encode(p.text, { ecc: "M", border: 3 });
  const dark = () => made().data.flatMap((row, y) => row.flatMap((on, x) => on ? [`M${x} ${y}h1v1h-1z`] : [])).join("");
  return <svg class="qr" role="img" aria-label={p.what} viewBox={`0 0 ${made().size} ${made().size}`} shape-rendering="crispEdges"><rect width="100%" height="100%" fill="#fff" /><path d={dark()} fill="#000" /></svg>;
}
