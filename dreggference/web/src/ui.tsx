// SPDX-License-Identifier: AGPL-3.0-or-later
// The few parts that every view is made of.
import { type Accessor, For, type JSX, Show, createSignal } from "solid-js";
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
export function Plate(p: { name: string; value: string | undefined; note?: string | undefined; tone?: "bad" | undefined }) {
  return <div class="plate" data-tone={p.tone}><dt>{p.name}</dt><dd>{p.value ?? "–"}</dd><Show when={p.note}><small>{p.note}</small></Show></div>;
}
export type Fact = [name: string, value: JSX.Element, tone?: "good" | "bad" | "quiet"];
export const Facts = (p: { of: readonly Fact[] }) => <dl class="facts"><For each={p.of}>{([name, value, tone]) => <><dt>{name}</dt><dd data-tone={tone}>{value}</dd></>}</For></dl>;

/** Bytes or an address, cut to fit. A press copies all of it. */
export function Copy(p: { text: string; head?: number; tail?: number; what: string }) {
  const [done, setDone] = createSignal(false);
  return <button type="button" class="copy" title={p.text.length > 200 ? "Copy " + p.what : p.text} aria-label={`Copy ${p.what}: ${short(p.text, 40, 0)}`}
    onClick={() => void navigator.clipboard.writeText(p.text).then(() => { setDone(true); setTimeout(() => setDone(false), 1200); }, () => {})}>{done() ? "copied" : short(p.text, p.head ?? 6, p.tail ?? 4)}</button>;
}

export function Choice<T extends string>(p: { name: string; of: readonly (readonly [T, string])[]; value: T; set: (v: T) => void }) {
  return <div class="choice" role="group" aria-label={p.name}><For each={p.of}>{([v, text]) => <button type="button" aria-pressed={p.value === v} onClick={() => p.set(v)}>{text}</button>}</For></div>;
}
export function Field(p: { name: string; unit?: string; value: string; set: (v: string) => void; numeric?: boolean; placeholder?: string }) {
  return <label class="field"><span>{p.name}</span><span class="box"><input type="text" value={p.value} placeholder={p.placeholder ?? ""} inputmode={p.numeric ? "decimal" : "text"} autocomplete="off" spellcheck={false} onInput={e => p.set(e.currentTarget.value)} />
    <Show when={p.unit}><em>{p.unit}</em></Show></span></label>;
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
export function Go(p: { of: Doing; name: string; busy?: string; quiet?: boolean; disabled?: boolean }) {
  const text: Accessor<string> = () => { const s = p.of.state(); return "text" in s ? s.text : ""; };
  return <div class="go"><button type="button" classList={{ primary: !p.quiet }} disabled={p.disabled || p.of.state().is === "busy"} aria-busy={p.of.state().is === "busy"} onClick={() => void p.of.start()}>{p.of.state().is === "busy" ? p.busy ?? "Working…" : p.name}</button>
    <p class="outcome" role="status" data-is={p.of.state().is}>{text()}</p></div>;
}
