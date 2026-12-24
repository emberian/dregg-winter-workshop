// SPDX-License-Identifier: AGPL-3.0-or-later
// The few parts that every view is made of.
import { type Accessor, For, type JSX, Show, createEffect, createMemo, createSignal, mergeProps } from "solid-js";
import { encode } from "uqr";
import { eitherWay } from "../wallet-ext/src/wire";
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
/** A list whose rows can do something. Each batch brings new objects for the same things, and `For` would make every row anew: what a press was doing, and what it failed with, would go with the old
 *  one. Here a row stays for as long as something in the list has its name `by`, and shows what that is now. */
export const Rows = <T extends object>(p: { each: readonly T[]; by: (x: T) => string; children: (x: T) => JSX.Element }) =>
  <For each={[...new Set(p.each.map(x => p.by(x)))]}>{name => { const now = createMemo<T>(had => p.each.find(x => p.by(x) === name) ?? had!); return p.children(mergeProps(now) as T); }}</For>;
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
    <Show when={p.unit}><em>{p.unit}</em></Show></span><Show when={p.numeric && eitherWay(p.value)} fallback={<Show when={p.help}><small>{p.help}</small></Show>}>{why => <small role="alert">{why()}</small>}</Show></label>;
}

/** The sign of what an amount is of. */
const Sign = (p: { of: string }) => <Show when={p.of === "SOL"} fallback={<svg viewBox="0 0 20 20" width="20" height="20" aria-hidden="true"><circle cx="10" cy="10" r="10" fill="#2f7d5b" /><path d="M10 4.5v11M13 7.2c-.5-1-1.6-1.5-3-1.5-1.7 0-3 .8-3 2.1 0 2.9 6.1 1.3 6.1 4.2 0 1.4-1.4 2.2-3.1 2.2-1.6 0-2.8-.6-3.2-1.7" fill="none" stroke="#fff" stroke-width="1.3" /></svg>}>
  <svg viewBox="0 0 20 20" width="20" height="20" aria-hidden="true"><circle cx="10" cy="10" r="10" fill="#14101f" /><path d="M6.8 6h8l-1.7 1.9h-8zM5.1 9.1h8l1.7 1.9h-8zM6.8 12.2h8l-1.7 1.9h-8z" fill="#c9b6ff" /></svg></Show>;
export const Token = (p: { of: string }) => <span class="token"><Sign of={p.of} />{p.of}</span>;
/** An amount in the middle of a card: written large, with what it is of beside it. `most` is what can be given, and `has` what is said of it. Without `set` it is an answer, which may still be on its way. */
export function Sum(p: { name: string; of: string; value: string; set?: (v: string) => void; most?: bigint | undefined; places?: number; has?: JSX.Element; coming?: boolean; label?: string }) {
  const part = (n: bigint) => { const d = 10n ** BigInt(p.places ?? 9), whole = n / d, rest = (n % d).toString().padStart(p.places ?? 9, "0").replace(/0+$/, ""); p.set?.(whole + (rest && "." + rest)); };
  return <div class="sum" classList={{ answers: !p.set }}><div class="sum-top"><span>{p.name}</span><Show when={p.has !== undefined}><small>{p.has}</small></Show>
    <Show when={p.set && p.most !== undefined && p.most > 0n}><button type="button" class="mini" onClick={() => part(p.most! / 2n)}>Half</button><button type="button" class="mini" onClick={() => part(p.most!)}>Max</button></Show></div>
    <div class="sum-row"><Show when={p.set} fallback={<output aria-label={p.label ?? p.name}><Show when={!p.coming} fallback={<span class="skeleton" aria-label="Asking the pool" />}>{p.value || "0"}</Show></output>}>
      <input type="text" aria-label={p.label ?? p.name} value={p.value} placeholder="0" inputmode="decimal" autocomplete="off" spellcheck={false} onInput={e => p.set!(e.currentTarget.value)} /></Show><Token of={p.of} /></div>
    <Show when={p.set && eitherWay(p.value)}>{why => <p class="outcome" role="alert" data-is="failed">{why()}</p>}</Show></div>;
}
/** Between two amounts: give what was got, and get what was given. */
export const Turn = (p: { turn: () => void }) => <button type="button" class="turn" aria-label="Turn it around" onClick={() => p.turn()}><svg viewBox="0 0 20 20" width="18" height="18" aria-hidden="true"><path d="M7 4v12M7 16l-3-3M7 16l3-3M13 16V4M13 4l-3 3M13 4l3 3" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" /></svg></button>;
/** How much of the largest in a table something is, from 0 to 1. */
export const Bar = (p: { of: number; tone?: "good" | "bad" }) => <svg class="bar" data-tone={p.tone} viewBox="0 0 100 6" preserveAspectRatio="none" aria-hidden="true"><rect width={Math.max(1, Math.min(100, p.of * 100))} height="6" /></svg>;
/** What goes with an amount, in small lines under it. */
export const Lines = (p: { of: readonly (Fact | undefined | false)[] }) => <dl class="lines"><For each={p.of.filter(x => !!x) as Fact[]}>{([name, value, tone]) => <div><dt>{name}</dt><dd data-tone={tone}>{value}</dd></div>}</For></dl>;
/** A sheet over the page. Escape, its button and a press beside it close it. */
export function Sheet(p: { title: string; open: boolean; close: () => void; children: JSX.Element }) {
  let at!: HTMLDialogElement;
  createEffect(() => { if (p.open && !at.open) at.showModal(); else if (!p.open && at.open) at.close(); });
  return <dialog ref={at} class="sheet" aria-label={p.title} onClose={() => p.close()} onPointerDown={e => { if (e.target === at) at.close(); }}>
    <Show when={p.open}><div><header><h2>{p.title}</h2><button type="button" class="close" aria-label="Close" onClick={() => at.close()}>×</button></header>{p.children}</div></Show></dialog>;
}
export function Tabs<T extends string>(p: { name: string; of: readonly (readonly [T, string])[]; value: T; set: (v: T) => void }) {
  return <div class="switch" role="group" aria-label={p.name}><For each={p.of}>{([v, text]) => <button type="button" aria-pressed={p.value === v} onClick={() => p.set(v)}>{text}</button>}</For></div>;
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
