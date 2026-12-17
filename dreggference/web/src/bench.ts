// The bench's shared instruments (styles in bench.css): element builder,
// status badges, readout plates, budget meters, the turn log and the lab
// service client every page uses. No dependency on the wallet or a prover.
import { ApiError, DreggFiApi, configuredApiBase, type JsonObject } from "./api";

type Attrs = Record<string, string | number | boolean | undefined | null>;
type Child = Node | string | number | false | null | undefined;

export function h<K extends keyof HTMLElementTagNameMap>(tag: K, attrs: Attrs = {}, ...children: Child[]): HTMLElementTagNameMap[K] {
  const el = document.createElement(tag);
  for (const [key, value] of Object.entries(attrs)) {
    if (value === undefined || value === null || value === false) continue;
    if (key === "class") el.className = String(value);
    else if (key === "text") el.textContent = String(value);
    else el.setAttribute(key, value === true ? "" : String(value));
  }
  for (const child of children) if (child !== false && child !== null && child !== undefined) el.append(child instanceof Node ? child : String(child));
  return el;
}

export function icon(name: string): SVGSVGElement {
  const svg = document.createElementNS("http://www.w3.org/2000/svg", "svg");
  svg.setAttribute("aria-hidden", "true");
  const use = document.createElementNS("http://www.w3.org/2000/svg", "use");
  use.setAttribute("href", "#wi-" + name);
  svg.append(use);
  return svg;
}

/** Where an instrument's data comes from. One badge per instrument. */
export type Source = "live" | "local" | "recorded" | "browser" | "down";
const sourceText: Record<Source, [string, string]> = {
  live: ["Live", "Read from a deployed test network now."],
  local: ["Lab service", "Runs on the lab service this page talks to, on test data. Not a deployed contract."],
  recorded: ["Recorded", "An artifact captured from an earlier run. Nothing here touches a network."],
  browser: ["In this browser", "Computed on this device. Nothing is sent."],
  down: ["Unreachable", "The service this instrument reads did not answer."],
};
export function badge(kind: Source, label?: string): HTMLSpanElement {
  const [text, title] = sourceText[kind];
  return h("span", { class: "bn-badge", "data-kind": kind, title }, label ?? text);
}
export function setBadge(el: HTMLElement, kind: Source, label?: string) {
  const [text, title] = sourceText[kind];
  el.dataset.kind = kind;
  el.textContent = label ?? text;
  el.title = title;
}

/** A dark readout. `set` flashes the value when it changes. */
export type Plate = { el: HTMLElement; set(value: string, sub?: string, state?: "ok" | "down" | "wait"): void };
export function plate(label: string, href?: string): Plate {
  const value = h("strong", {}, "—"), sub = h("small", {});
  const el = href ? h("a", { class: "bn-plate", href, "data-state": "wait" }, h("span", {}, label), value, sub)
    : h("div", { class: "bn-plate", "data-state": "wait" }, h("span", {}, label), value, sub);
  return {
    el,
    set(next, detail = "", state = "ok") {
      el.dataset.state = state;
      sub.textContent = detail;
      if (value.textContent === next) return;
      const first = value.textContent === "—";
      value.textContent = next;
      if (first) return;
      el.removeAttribute("data-tick");
      void el.offsetWidth;
      el.setAttribute("data-tick", "");
    },
  };
}

/** used / cap bar; `mark` (0..1) draws a floor or limit line. */
export type Meter = { el: HTMLElement; set(used: number, cap: number, text?: string, kind?: string, mark?: number): void };
export function meter(label: string): Meter {
  const text = h("span", {}), bar = h("i", {});
  const el = h("div", { class: "bn-meter" }, h("span", {}, label), text, bar);
  return {
    el,
    set(used, cap, readout, kind, mark) {
      const fill = cap > 0 ? Math.max(0, Math.min(1, used / cap)) : 0;
      bar.style.setProperty("--bn-fill", String(fill));
      bar.style.setProperty("--bn-mark", mark === undefined ? "-1" : String(Math.max(0, Math.min(1, mark))));
      text.textContent = readout ?? `${used.toLocaleString()} / ${cap.toLocaleString()}`;
      if (kind) el.dataset.kind = kind; else delete el.dataset.kind;
    },
  };
}

/** Numbered turn log, newest first. */
export type Turn = { kind: "ok" | "refused" | "note"; title: string; detail?: Child[]; tag?: string };
export function turnLog(empty: string, limit = 80) {
  const el = h("ol", { class: "bn-log", "data-empty": empty });
  let n = 0;
  return {
    el,
    get count() { return n; },
    add(turn: Turn) {
      const row = h("li", { "data-kind": turn.kind, "data-new": true },
        h("b", {}, "#" + String(++n).padStart(2, "0")), h("strong", {}, turn.title),
        h("em", {}, turn.tag ?? new Date().toLocaleTimeString([], { hour12: false })),
        turn.detail?.length ? h("p", {}, ...turn.detail) : null);
      el.prepend(row);
      while (el.children.length > limit) el.lastElementChild?.remove();
      return row;
    },
    clear() { el.replaceChildren(); n = 0; },
  };
}

export function facts(rows: [string, Child, boolean?][]): HTMLElement {
  const dl = h("dl", { class: "bn-facts" });
  for (const [label, value, plain] of rows) dl.append(h("dt", {}, label), h("dd", plain ? { "data-plain": true } : {}, value));
  return dl;
}

export function claims(proved: Child[], checked: Child[], trusted: Child[]): HTMLElement {
  const column = (title: string, items: Child[]) =>
    h("div", {}, h("h3", {}, title), h("ul", {}, ...items.map(item => h("li", {}, item))));
  return h("section", { class: "bn-claims", "aria-label": "What this page establishes" },
    column("Proved", proved), column("Checked here", checked), column("Trusted", trusted));
}

export function deeper(links: [string, string, string][]): HTMLElement {
  return h("nav", { class: "bn-deeper", "aria-label": "Go deeper" },
    ...links.map(([href, label, note]) => h("a", { href }, label, h("small", {}, note))));
}

export const short = (v: string, head = 8, tail = 6) => v.length > head + tail + 1 ? v.slice(0, head) + "…" + v.slice(-tail) : v;
export const isObject = (v: unknown): v is JsonObject => typeof v === "object" && v !== null && !Array.isArray(v);
export const str = (v: unknown) => typeof v === "string" ? v : undefined;
export const num = (v: unknown) => typeof v === "number" && Number.isFinite(v) ? v : undefined;

/** Runs `fn` while the key shows a spinner; one run at a time per key. */
export function busy(key: HTMLButtonElement, fn: () => Promise<unknown>) {
  key.addEventListener("click", async () => {
    if (key.getAttribute("aria-busy") === "true") return;
    key.setAttribute("aria-busy", "true");
    key.disabled = true;
    try { await fn(); } finally { key.removeAttribute("aria-busy"); key.disabled = false; }
  });
  return key;
}
export function key(label: string, kind?: "primary" | "quiet", attrs: Attrs = {}): HTMLButtonElement {
  return h("button", { type: "button", class: "bn-key", "data-kind": kind, ...attrs }, label);
}

/** One choice among a few, as joined keys. `multi` lets several be on at once. */
export type Segmented<T> = { el: HTMLElement; get(): T; all(): T[]; set(...values: T[]): void };
export function segmented<T extends string | number>(label: string, options: [T, string, string?][], initial: T[], onChange?: () => void, multi = false): Segmented<T> {
  const el = h("div", { class: "bn-seg", role: multi ? "group" : "radiogroup", "aria-label": label });
  const on = new Set<T>(initial);
  const keys = new Map<T, HTMLButtonElement>();
  const paint = () => { for (const [value, k] of keys) k.setAttribute(multi ? "aria-pressed" : "aria-checked", String(on.has(value))); };
  for (const [value, text, title] of options) {
    const k = h("button", { type: "button", role: multi ? undefined : "radio", title }, text);
    k.addEventListener("click", () => {
      if (multi) { if (on.has(value)) on.delete(value); else on.add(value); }
      else { on.clear(); on.add(value); }
      paint();
      onChange?.();
    });
    keys.set(value, k);
    el.append(k);
  }
  paint();
  return {
    el,
    get: () => [...on][0]!,
    all: () => options.map(o => o[0]).filter(v => on.has(v)),
    set(...values) { on.clear(); for (const v of values) on.add(v); paint(); },
  };
}

/** The lab service: `/v1/lab/*` on the relay this page talks to. */
export type LabReply = { ok: boolean; status: number; data: JsonObject; ms: number };
let lab: DreggFiApi | undefined;
export function labBase(): string { return (lab ??= new DreggFiApi(configuredApiBase())).baseUrl; }
export async function labCall(path: string, body?: JsonObject, timeoutMs = 120_000): Promise<LabReply> {
  lab ??= new DreggFiApi(configuredApiBase());
  const started = performance.now();
  try {
    const data = await lab.request(path, body ? { method: "POST", body, timeoutMs } : { timeoutMs });
    return { ok: true, status: 200, data, ms: performance.now() - started };
  } catch (error) {
    const ms = performance.now() - started;
    if (error instanceof ApiError) {
      const data = isObject(error.details) ? error.details : { error: error.message };
      return { ok: false, status: error.status ?? 0, data: { error: error.message, ...data }, ms };
    }
    return { ok: false, status: 0, data: { error: error instanceof Error ? error.message : String(error) }, ms };
  }
}

/** Polls `fn` every `ms` while the page is visible; returns a stop function. */
export function every(ms: number, fn: () => Promise<void> | void): () => void {
  let stopped = false, timer = 0;
  const run = async () => {
    if (stopped) return;
    if (!document.hidden) { try { await fn(); } catch { /* the instrument shows its own state */ } }
    if (!stopped) timer = window.setTimeout(run, ms);
  };
  void run();
  return () => { stopped = true; clearTimeout(timer); };
}
