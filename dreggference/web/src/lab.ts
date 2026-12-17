// The shell owns hash changes, stylesheet loading and the page lifecycle.
// Server strings go through textContent or h(), never through an HTML parser.

import { labTools, type LabPath } from "./lab-tools";
import { buildExchange } from "./private-exchange";
import { LabActions } from "./lab-actions";
import { encodeObjects, inspectObject, offerObject, reachable, type Inspectable } from "./image";
import { benchmarkGraph, labGraph, type LabGraph } from "./lab-objects";
import { ApiError } from "./api";
import type { DreggFiApi, JsonObject } from "./api";
import { type BenchProof, type BenchReport, type BenchWorkload, JOINSPLIT_TIERS, runProverBench, workloadLabel } from "./prover-bench";
import { readEvmSnapshot, type Provider } from "./evm-snapshot";
import { defaultProverThreads, multiThreadAvailable, VaultWasm, WALLET_PROOF_TIER } from "./vault";

type Child = Node | string | number | null | undefined | false;
type Attrs = Record<string, string | boolean | undefined>;

function h<K extends keyof HTMLElementTagNameMap>(tag: K, attrs: Attrs = {}, ...children: Child[]): HTMLElementTagNameMap[K] {
  const el = document.createElement(tag);
  for (const [key, value] of Object.entries(attrs)) {
    if (value === undefined || value === false) continue;
    el.setAttribute(key, value === true ? "" : value);
  }
  for (const child of children) {
    if (child === null || child === undefined || child === false) continue;
    el.append(child instanceof Node ? child : String(child));
  }
  return el;
}

function isObject(value: unknown): value is JsonObject {
  return !!value && typeof value === "object" && !Array.isArray(value);
}

function num(value: unknown): number | undefined {
  return typeof value === "number" && Number.isFinite(value) ? value : undefined;
}

function str(value: unknown): string | undefined {
  return typeof value === "string" ? value : undefined;
}

function fmtMs(ms: number): string {
  return ms >= 1000 ? `${(ms / 1000).toFixed(2)} s` : `${ms.toFixed(ms < 10 ? 2 : 1)} ms`;
}

function fmtBytes(n: number): string {
  return `${n.toLocaleString("en-US")} B`;
}

function shortHex(hex: string): string {
  return hex.length > 24 ? `${hex.slice(0, 12)}…${hex.slice(-8)}` : hex;
}

function humanKey(key: string, suffix: string): string {
  const base = key.slice(0, key.length - suffix.length).replace(/_$/, "");
  return (base || key).replace(/_/g, " ");
}

// ---------------------------------------------------------------------------------------------
// Shared response view. Transport success and protocol acceptance are separate verdicts.

function inspectRun({ root, children }: LabGraph): HTMLElement {
  for (const child of children) offerObject(child);
  offerObject(root);
  const link = (obj: Inspectable) => {
    const btn = h("button", { type: "button" }, obj.title,
      obj.bytes && h("span", {}, " · " + fmtBytes(obj.bytes.length)));
    btn.addEventListener("click", () => inspectObject(obj));
    return btn;
  };
  const artifacts = children.filter(c => c.bytes && c.kind !== "Signature" && c.kind !== "Digest50");
  const save = h("button", { type: "button" }, "Download object JSON");
  save.addEventListener("click", () => {
    const text = encodeObjects(reachable(root.id));
    const url = URL.createObjectURL(new Blob([text], { type: "application/json" }));
    h("a", { href: url, download: root.kind + ".image.json" }).click();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
  });
  const status = str(root.fields.evidence);
  return h("div", { class: "lab-objects" },
    h("span", { class: "lab-label" }, "Inspect"), link(root), ...artifacts.map(link),
    children.some(child => child.bytes) && save, status && h("small", {}, status));
}

interface LabResponse {
  path?: string;
  status: number;
  data: unknown;
  clientMs: number;
}

class ResultView {
  readonly el: HTMLDivElement;
  private readonly chips: HTMLDivElement;
  private readonly visual: HTMLDivElement;
  private readonly notes: HTMLDivElement;
  private readonly objects = h("div", { class: "lab-object-host" });
  private readonly drawer: HTMLDetailsElement;
  private readonly pre: HTMLPreElement;
  private readonly summaryLabel: HTMLSpanElement;
  private readonly copy: HTMLButtonElement;
  private displayed = "";
  private latest: LabGraph["root"] | undefined;

  constructor(private readonly registration?: ResultView) {
    this.chips = h("div", { class: "lab-chips", role: "status" });
    this.visual = h("div", { class: "lab-visual" });
    this.notes = h("div", { class: "lab-notes" });
    this.pre = h("pre", { class: "lab-json" });
    this.summaryLabel = h("span");
    this.copy = h("button", { class: "lab-copy", type: "button" }, "Copy JSON");
    this.copy.addEventListener("click", async () => {
      try {
        await navigator.clipboard.writeText(this.displayed);
        this.copy.textContent = "Copied";
      } catch {
        this.copy.textContent = "Copy unavailable";
        this.drawer.open = true;
      }
    });
    this.drawer = h("details", { class: "lab-drawer" }, h("summary", {}, this.summaryLabel), this.pre);
    this.drawer.addEventListener("toggle", () => this.renderJson());
    this.el = h("div", { class: "lab-result", hidden: true }, this.chips, this.objects, this.visual, this.notes,
      h("div", { class: "lab-raw" }, this.drawer, this.copy));
  }

  private renderJson() {
    // Avoid an invisible multi-megabyte text node for each large proof.
    this.pre.textContent = this.drawer.open || this.displayed.length < 65536 ? this.displayed : "";
  }

  pending(label: string): void {
    this.el.hidden = false;
    this.el.classList.add("is-pending");
    this.chips.replaceChildren(chip(`${label}…`, "pending"));
  }

  show(res: LabResponse, visual?: (data: JsonObject) => Node | null): void {
    this.el.hidden = false;
    this.el.classList.remove("is-pending");
    // A generated scope is handed only to the private input by the caller.
    // Keep plaintext and key material out of nested views, clipboard and exports.
    const lab = res.path?.startsWith("/v1/lab/");
    const hidden = new Set(["scope_secret_hex", "decrypted_message", "recovered_k_note_hex"]);
    let privateFields = false;
    const display = JSON.stringify(res.data, (k, value) => {
      if (lab && hidden.has(k)) { privateFields = true; return "[private]"; }
      return value;
    }, 2) ?? "null";
    const data: unknown = privateFields ? JSON.parse(display) : res.data;
    this.latest = undefined;
    this.objects.replaceChildren();
    this.chips.replaceChildren(...chipsFor(res));
    this.notes.replaceChildren();
    this.visual.replaceChildren();
    if (isObject(data)) {
      if (res.path && res.status === 200) {
        try {
          const graph = labGraph(res.path, data, this.registration?.latest);
          if (graph) {
            this.latest = graph.root;
            this.objects.append(inspectRun(graph));
          }
        } catch (e) {
          this.objects.append(chip("Cannot decode lab evidence. " + (e instanceof Error ? e.message : ""), "warn"));
        }
      }
      const notes = data.notes;
      const lines = Array.isArray(notes) ? notes.filter((n): n is string => typeof n === "string") : typeof notes === "string" ? [notes] : [];
      for (const line of lines) this.notes.append(h("p", {}, line));
      if (visual && res.status < 500) {
        const node = visual(data);
        if (node) this.visual.append(node);
      }
    }
    this.displayed = display;
    this.renderJson();
    this.copy.textContent = "Copy JSON";
    this.summaryLabel.textContent = `JSON · ${display.length.toLocaleString("en-US")} characters` +
      (privateFields ? " · private values omitted" : "");
  }
}

function chip(text: string, kind = ""): HTMLSpanElement {
  return h("span", { class: `lab-chip ${kind}`.trim() }, text);
}

function chipsFor(res: LabResponse): HTMLSpanElement[] {
  const out: HTMLSpanElement[] = [];
  const data = res.data;
  if (res.status) out.push(chip(`HTTP ${res.status}`, res.status < 300 ? "" : res.status === 429 ? "warn" : "bad"));
  if (!isObject(data)) return out;
  if (str(data.route)) out.push(chip(String(data.route)));
  if (typeof data.accepted === "boolean") out.push(chip(data.accepted ? "ACCEPTED" : "REFUSED", data.accepted ? "ok" : "bad"));
  const result = str(data.result);
  if (result) out.push(chip(result.toUpperCase().replace(/_/g, "-"), result === "hit" ? "ok" : "info"));
  const refusal = str(data.refusal);
  if (refusal) out.push(chip(refusal, "bad"));
  const error = str(data.error);
  if (error) out.push(chip(error, "bad"));
  for (const [key, value] of Object.entries(data)) {
    const n = num(value);
    if (n === undefined || key === "total_ms") continue;
    if (key.endsWith("_ms")) out.push(chip(`${humanKey(key, "_ms")} ${fmtMs(n)}`, "time"));
    else if (key.endsWith("_bytes")) out.push(chip(`${humanKey(key, "_bytes")} ${fmtBytes(n)}`, "size"));
  }
  const total = num(data.total_ms);
  if (total !== undefined) out.push(chip(`server ${fmtMs(total)}`, "time"));
  if (res.clientMs > 0) out.push(chip(`round trip ${fmtMs(res.clientMs)}`, "time"));
  return out;
}

// ---------------------------------------------------------------------------------------------
// Small visuals built from response fields. Each returns null when the fields are absent.

function kvGrid(data: JsonObject, keys: string[]): HTMLElement | null {
  const rows = keys.filter((k) => data[k] !== undefined && data[k] !== null);
  if (!rows.length) return null;
  return h("dl", { class: "lab-kv" }, ...rows.map((k) => {
    const v = data[k];
    const text = typeof v === "string" ? (/^[0-9a-f]{40,}$/i.test(v) ? shortHex(v) : v) : JSON.stringify(v);
    const dd = h("dd", { title: typeof v === "string" ? v : JSON.stringify(v) }, text);
    return h("div", {}, h("dt", {}, k), dd);
  }));
}

function bar(label: string, value: number, max: number, kind: string, marker?: { at: number; label: string }): HTMLElement {
  const fill = h("span", { class: `lab-bar-fill ${kind}` });
  fill.style.width = `${max > 0 ? Math.min(100, (value / max) * 100) : 0}%`;
  const track = h("span", { class: "lab-bar-track" }, fill);
  if (marker && max > 0) {
    const m = h("span", { class: "lab-bar-marker", title: marker.label });
    m.style.left = `${Math.min(100, (marker.at / max) * 100)}%`;
    track.append(m);
  }
  return h("div", { class: "lab-bar" }, h("span", { class: "lab-bar-label" }, label), track, h("span", { class: "lab-bar-value" }, value.toLocaleString("en-US")));
}

function histogram(hist: unknown): HTMLElement | null {
  if (!isObject(hist)) return null;
  const entries = Object.entries(hist).map(([k, v]) => [k, num(v) ?? 0] as const).filter(([, v]) => v > 0);
  if (!entries.length) return null;
  entries.sort((a, b) => b[1] - a[1]);
  const max = entries[0]![1];
  return h("div", { class: "lab-hist" }, h("span", { class: "lab-label" }, "Active regions"), ...entries.map(([k, v]) => bar(k, v, max, "blue")));
}

function table(rows: unknown, columns: [string, string][]): HTMLElement | null {
  if (!Array.isArray(rows) || !rows.length) return null;
  const head = h("tr", {}, ...columns.map(([, label]) => h("th", {}, label)));
  const body = rows.filter(isObject).map((row) => h("tr", {}, ...columns.map(([key]) => {
    const v = row[key];
    const text = v === null || v === undefined ? "—" : typeof v === "string" ? v : JSON.stringify(v);
    const cell = h("td", {}, text);
    if (v === true || (key === "fired" && v)) cell.classList.add("ok");
    if ((key === "error" || key === "refusal") && v) cell.classList.add("bad");
    return cell;
  })));
  return h("div", { class: "lab-scroll" }, h("table", { class: "lab-table" }, h("thead", {}, head), h("tbody", {}, ...body)));
}

function stack(...nodes: (Node | null)[]): HTMLElement | null {
  const kept = nodes.filter((n): n is Node => n !== null);
  return kept.length ? h("div", { class: "lab-stack" }, ...kept) : null;
}

// ---------------------------------------------------------------------------------------------
// Form helpers.

function field(label: string, control: HTMLElement, hint?: string): HTMLLabelElement {
  return h("label", { class: "lab-field" }, h("span", {}, label), control, hint ? h("small", {}, hint) : null);
}

function integer(value: number, min: number, max: number, id?: string): HTMLInputElement {
  return h("input", { type: "number", required: true, value: String(value), min: String(min), max: String(max), id });
}

function selectOf(options: [string, string][], value?: string): HTMLSelectElement {
  const sel = h("select", {}, ...options.map(([v, label]) => h("option", { value: v }, label)));
  if (value) sel.value = value;
  return sel;
}

function toggle(label: string, hint: string): { el: HTMLLabelElement; input: HTMLInputElement } {
  const input = h("input", { type: "checkbox" });
  return { el: h("label", { class: "lab-toggle" }, input, h("span", {}, h("strong", {}, label), h("small", {}, hint))), input };
}

function tool(context: string, title: string, summary: string, ...content: Child[]): HTMLElement {
  return h("section", { class: "lab-tool" },
    h("div", { class: "lab-tool-heading" }, h("h2", {}, title), h("code", {}, context)),
    summary && h("p", { class: "lab-blurb" }, summary), ...content);
}

const roleSummaries = {
  market: "Verify signed offers for a two-layer model. The seed controls a bond-weighted draw and a second selection after the first operator starts unbonding. The daemon uses public keys and simulated chain records.",
  projection: "Compare a valid pattern match with a signed incorrect result. The verifier checks the arithmetic before decryption. This run uses synthetic data and an insecure test ring.",
  tab: "Settle the last cumulative voucher after the payer disconnects and refund the unused balance. Both parties and the escrow run in memory. No funds move.",
};

interface LastRun {
  inputs: string;
  metrics: Map<string, string>;
}

function roleTrace(data: JsonObject, inputs: string, previous: LastRun): HTMLElement {
  const { title, profile, scope, steps, metrics } = data;
  if (typeof title !== "string" || typeof profile !== "string" || typeof scope !== "string"
      || !Array.isArray(steps) || !steps.length || !Array.isArray(metrics)
      || !steps.every(s => isObject(s) && str(s.role) && str(s.action) && str(s.detail))
      || !metrics.every(m => isObject(m) && str(m.label) && typeof m.value === "string")) {
    return chip("Incomplete role trace. Inspect the daemon response below.", "warn");
  }

  const timeline = h("ol", { class: "lab-handoffs", "aria-label": "Role handoffs" },
    ...steps.map((step, index) => h("li", {},
      h("span", { class: "lab-step", "aria-hidden": "true" }, String(index + 1).padStart(2, "0")),
      h("strong", {}, step.role),
      h("div", {}, h("b", {}, step.action), h("p", {}, step.detail)))));
  const outcomes = h("dl", { class: "lab-outcomes" },
    ...metrics.map(({ label, value }) => {
      const old = previous.metrics.get(label);
      return h("div", {}, h("dt", {}, label), h("dd", {}, value),
        old !== undefined && old !== value && h("small", {}, `Previous (${previous.inputs}) · ${old}`));
    }));
  previous.inputs = inputs;
  previous.metrics = new Map(metrics.map(m => [m.label, m.value]));
  return h("section", { class: "lab-trace" },
    h("div", { class: "lab-trace-head" }, h("h3", {}, title), chip(inputs, "info")),
    h("p", { class: "lab-blurb" }, h("b", {}, profile), " · ", scope),
    outcomes, timeline);
}

// ---------------------------------------------------------------------------------------------
// Group all tools by scope in a single index. Only the active tool is mounted.
// A route change preserves prior results, including in-flight runs and comparisons.

const glyphs: Record<LabPath, string> = {
  naming: "M3 2h12v14H3zM1 5h4M1 9h4M1 13h4M7 13q3-4 6 0M10 9a2 2 0 1 0 0-4 2 2 0 0 0 0 4Z",
  ble: "M3 8h12v8H3zM5 8V6a4 4 0 0 1 8 0v2M9 11v2",
  lair: "m2 5 7-3 7 3-7 3zM2 9l7 3 7-3M2 13l7 3 7-3",
  poa: "M2 6h14v9H2zM9 6V2M8 2h2M6 10v1M12 10v1",
  zolean: "M6 3 1 9l5 6M12 3l5 6-5 6M10 5l-2 8",
  exchange: "M2 6H16L12 2M16 12H2L6 16",
  "roles/market": "M2 4h5v5H2zM11 2h5v5h-5zM2 12h5v4H2zM10 13l2 2 4-5",
  "roles/projection": "M2 3h5v5H2zM11 10h5v5h-5zM2 11v4h5M11 3h5v4M7 8l4 2",
  "roles/tab": "M2 5h14v9H2zM2 8h14M5 11h2",
  prover: "M4 4h10v10H4zM7 1v3m4-3v3M7 14v3m4-3v3M1 7h3m-3 4h3M14 7h3m-3 4h3M7 7h4v4H7z",
  vault: "M2 2h14v14H2zM9 12a3 3 0 1 0 0-6 3 3 0 1 0 0 6M9 4v2m0 6v2M4 9h2m6 0h2",
  zkml: "M1 10h4l2-7 4 12 2-7 2 2h2",
  requests: "M2 4h14v11H2zM2 5l7 5 7-5",
  bounty: "M5 2h8v5a4 4 0 0 1-8 0zM5 4H2q0 5 3 5M13 4h3q0 5-3 5M9 11v4m-4 1h8",
};

function toolIcon(path: LabPath) {
  const ns = "http://www.w3.org/2000/svg";
  const icon = document.createElementNS(ns, "svg");
  icon.setAttribute("viewBox", "0 0 18 18");
  icon.setAttribute("aria-hidden", "true");
  const glyph = document.createElementNS(ns, "path");
  glyph.setAttribute("d", glyphs[path]);
  icon.append(glyph);
  return icon;
}

class ProtocolLab {
  private readonly actions = new LabActions();
  private readonly page: HTMLElement;
  private readonly workspace = h("div", { class: "lab-workspace" });
  private readonly picker = h("select", { class: "lab-picker", "aria-label": "Lab tool" });
  private readonly tools = new Map<string, { link: HTMLAnchorElement; build: () => HTMLElement; panel?: HTMLElement }>();

  private readonly first: string;

  // `only` names the experiments one section shows (the first path segment of each).
  constructor(readonly api: DreggFiApi, readonly only: string[]) {
    const panels: Record<LabPath, (name: string) => HTMLElement> = {
      naming: () => this.namingPanel(),
      ble: () => this.blePanel(),
      lair: () => this.lairPanel(),
      poa: () => this.poaPanel(),
      zolean: () => this.zoleanPanel(),
      exchange: () => buildExchange(),
      "roles/market": name => this.rolePanel("market", name),
      "roles/projection": name => this.rolePanel("projection", name),
      "roles/tab": name => this.rolePanel("tab", name),
      prover: () => this.proverPanel(),
      vault: () => this.snapshotPanel(),
      zkml: () => this.inferencePanel(),
      requests: () => this.requestsPanel(),
      bounty: () => this.bountyPanel(),
    };
    const shown = labTools.filter(tool => only.includes(tool.path.split("/")[0]!));
    this.first = shown[0]!.path;
    const nav = h("nav", { class: "lab-index", "aria-label": "Experiments" });
    for (const group of new Set(shown.map(tool => tool.group))) {
      const section = h("div", {}, h("h2", { class: "lab-label" }, group));
      const options = h("optgroup", { label: group });
      for (const { path, label, description } of shown.filter(tool => tool.group === group)) {
        const link = h("a", { href: `#lab/${path}`, title: description }, toolIcon(path), label);
        this.tools.set(path, { link, build: () => panels[path](label) });
        section.append(link);
        options.append(h("option", { value: path }, label));
      }
      this.picker.append(options);
      nav.append(section);
    }
    this.picker.addEventListener("change", () => { location.hash = `lab/${this.picker.value}`; });
    this.page = h("div", { class: "lab-layout", "data-solo": shown.length === 1 }, nav, this.picker, this.workspace);
  }

  private destination(path: string) {
    const live = path === "requests" || path === "bounty";
    const strip = (mode: string, target: string, url?: string) =>
      h("div", { class: "lab-endpoint", "data-live": live },
        h("strong", {}, mode), target, url && h("code", {}, url));
    if (path === "exchange") return strip("Local replay", "Two browser proofs · deployed Solana binaries in LiteSVM");
    if (path === "prover") return strip("Local only", "This browser");
    if (path === "vault") return strip("Read only", "Ethereum wallet provider");
    return strip(live ? "Live request" : path === "zkml" ? "Read only" : "Test data", "Daemon", this.api.baseUrl);
  }

  mount(root: HTMLElement, route: string): void {
    const path = route.replace(/^lab\/?/, "").replace(/\/$/, "");
    const key = path === "roles" ? "roles/market" : this.tools.has(path) ? path : this.first;
    const selected = this.tools.get(key)!;
    for (const [id, { link }] of this.tools) {
      if (key === id) link.setAttribute("aria-current", "page");
      else link.removeAttribute("aria-current");
    }
    this.picker.value = key;
    selected.panel ??= selected.build();
    if (selected.panel.parentElement !== this.workspace) this.workspace.replaceChildren(this.destination(key), selected.panel);
    if (this.page.parentElement !== root) root.replaceChildren(this.page);
  }

  private async call(method: "GET" | "POST", path: string, body?: JsonObject): Promise<LabResponse> {
    const started = performance.now();
    try {
      const data = await this.api.request(path, body ? { method, body, timeoutMs: 120_000 } : { method, timeoutMs: 120_000 });
      return { path, status: 200, data, clientMs: performance.now() - started };
    } catch (error) {
      const clientMs = performance.now() - started;
      if (error instanceof ApiError) {
        const data = isObject(error.details) && str(error.details.error)
          ? error.details : { error: error.message, details: error.details };
        return { path, status: error.status ?? 0, data, clientMs };
      }
      return { status: 0, data: { error: error instanceof Error ? error.message : String(error) }, clientMs };
    }
  }

  /** A button that runs one request and renders it into `view`. */
  private runner(label: string, kind: string, view: ResultView, path: string, body: () => JsonObject | null, visual?: (d: JsonObject) => Node | null, after?: (res: LabResponse, submitted: JsonObject) => void): HTMLButtonElement {
    const btn = h("button", { class: `lab-button ${kind}`, type: "button", title: `POST ${path}` }, label);
    this.actions.bind(path, btn, async () => {
      const payload = body();
      if (!payload) return;
      view.pending(label);
      const res = await this.call("POST", path, payload);
      view.show(res, visual);
      after?.(res, payload);
    });
    return btn;
  }

  private rolePanel(id: keyof typeof roleSummaries, name: string): HTMLElement {
    const path = `/v1/lab/${id}/run`;
    const seed = integer(7, 0, 65535);
    const ticks = id === "tab" ? integer(3, 1, 8) : null;
    const run = h("button", { type: "submit", class: "lab-button primary" }, "Run trace");
    const controls = h("form", { class: "lab-role-controls" },
      field("Seed (0–65535)", seed), ticks && field("Ticks (1–8)", ticks), run);
    const view = new ResultView();
    const previous: LastRun = { inputs: "", metrics: new Map() };
    controls.addEventListener("submit", async event => {
      event.preventDefault();
      if (run.disabled) return;
      const body = { seed: seed.valueAsNumber, ...(ticks && { ticks: ticks.valueAsNumber }) };
      const inputs = `Seed ${body.seed}` + (ticks ? ` · Ticks ${body.ticks}` : "");
      run.disabled = true;
      view.pending(name);
      try {
        const res = await this.call("POST", path, body);
        view.show(res, data => {
          if (!res.status || res.status === 404) return chip("Check the daemon address and support for this route.", "warn");
          return res.status === 200 && data.accepted !== false ? roleTrace(data, inputs, previous) : null;
        });
      } finally {
        run.disabled = false;
      }
    });
    return tool(`POST ${path}`, name, roleSummaries[id], controls, view.el);
  }

  private namingPanel(): HTMLElement {
    const modes: [string, string][] = [
      ["scoped_secret", "ScopedSecret"],
      ["scoped_public", "ScopedPublic"],
      ["web_attested", "WebAttested"],
      ["global_handle", "GlobalHandle"],
    ];
    const mode = selectOf(modes);
    const name = h("input", { value: "alice-lab", spellcheck: "false", autocomplete: "off" });
    const domain = h("input", { value: "example.org", spellcheck: "false", autocomplete: "off" });
    const scope = h("input", { type: "password", placeholder: "optional 32-byte hex", spellcheck: "false", autocomplete: "off" });
    const owner = h("input", { placeholder: "optional 32-byte hex", spellcheck: "false", autocomplete: "off" });
    const notary = toggle("Lab notary (WebAttested)", "A 2-of-3 ML-DSA-87 committee signs a test transcript. Domain ownership remains unverified.");
    const nameBody = (): JsonObject => {
      const b: JsonObject = { mode: mode.value, name: name.value.trim() };
      if (mode.value === "web_attested") b.domain = domain.value.trim();
      if (mode.value === "scoped_secret" && scope.value.trim()) b.scope_secret_hex = scope.value.trim();
      if (mode.value === "scoped_public" && owner.value.trim()) b.owner_root_hex = owner.value.trim();
      return b;
    };
    const regView = new ResultView();
    const pirView = new ResultView(regView);
    const namingVisual = (d: JsonObject) => stack(
      kvGrid(d, ["mode", "display_label", "name_key_hex", "slot_idx", "epoch", "registered_count", "capacity", "offline_dictionary_resistance", "proof_backend", "directory_root_hex", "gap_root_hex", "record_root_hex", "tx_digest_hex", "fee_nullifier_hex", "scope_secret_generated", "owner_auth_root_hex"]),
      isObject(d.attestation) ? kvGrid(d.attestation, Object.keys(d.attestation)) : null);
    const pirVisual = (d: JsonObject) => stack(
      kvGrid(d, ["result", "gap_lo_hex", "gap_hi_hex", "gap_slot_idx", "non_existence_verified", "non_existence_error", "sk_reads", "compile_cached", "bucket_bits", "directory_root_hex"]),
      isObject(d.record) ? kvGrid(d.record, ["slot_idx", "record_seq", "lease_era", "dir_id_hex", "owner_auth_root_hex",
        "ek_mlkem1024_sha256_hex", "gap_merkle_path_len", "record_merkle_path_len"]) : null);

    const modeHint = h("small", { id: "lab-mode-hint", "aria-live": "polite" });
    mode.setAttribute("aria-describedby", modeHint.id);
    const modeField = h("div", { class: "lab-field" }, field("Mode", mode), modeHint);
    const scopeField = field("Scope secret", scope, "Leave blank to generate one at registration.");
    const ownerField = field("Owner root", owner, "Leave blank to use the daemon’s lab root.");
    const domainField = field("Domain", domain);
    const selectMode = () => {
      switch (mode.value) {
        case "scoped_secret": modeHint.textContent = "Use the same secret for lookup."; break;
        case "scoped_public": modeHint.textContent = "The owner root scopes the name."; break;
        case "web_attested": modeHint.textContent = "Registration requires the lab notary."; break;
        case "global_handle": modeHint.textContent = "Registration generates a zero-reveal proof."; break;
      }
      scopeField.hidden = mode.value !== "scoped_secret";
      ownerField.hidden = mode.value !== "scoped_public";
      domainField.hidden = notary.el.hidden = mode.value !== "web_attested";
    };
    mode.addEventListener("change", selectMode);
    selectMode();

    const register = this.runner("Register", "primary", regView, "/v1/lab/naming/register",
      () => ({ ...nameBody(), ...(mode.value === "global_handle" && {include_artifacts: true}), lab_notary: mode.value === "web_attested" && notary.input.checked }),
      namingVisual, (res, submitted) => {
        // A mode switch while the request is in flight must not discard the
        // generated scope or send it with a public-mode query.
        const secret = isObject(res.data) ? str(res.data.scope_secret_hex) : undefined;
        if (res.status === 200 && submitted.mode === "scoped_secret" && !submitted.scope_secret_hex
            && secret && /^[0-9a-f]{64}$/i.test(secret) && !scope.value.trim()) scope.value = secret;
      });
    const query = this.runner("Run EpochPIR query", "secondary", pirView, "/v1/lab/naming/pir-query",
      nameBody, pirVisual);
    const reset = this.runner("Reset lab directory", "danger", regView, "/v1/lab/naming/register",
      () => ({ reset: true }), namingVisual);

    return tool("ObliviousDirectory · 32 slots", "Name registration and lookup",
      "Registration and EpochPIR queries use the daemon’s shared lab directory. Use test data only. The daemon receives names, queries and scope secrets in plain text.",
      h("div", { class: "lab-form" }, modeField, field("Name", name, "3–63 canonical bytes"), domainField, scopeField, ownerField),
      notary.el, h("div", { class: "lab-actions" }, register, query, reset),
      regView.el, pirView.el);
  }

  private blePanel(): HTMLElement {
    const bleMsg = h("input", { value: "meet at the lighthouse", maxlength: "256" });
    const roommate = toggle("Try Bob’s key on the shared slot", "Compare what each recipient can decrypt with their own key.");
    const tier = selectOf([["everyday80", "Everyday80"], ["standard128", "Standard128"]]);
    const bleView = new ResultView();
    const recipients = (data: JsonObject) => {
      const people = data.cuckoo, outcome = data.roommate;
      if (!isObject(people) || !isObject(outcome)) return kvGrid(data, ["decrypted_ok", "proof_verified"]);
      const list = [people.alice, people.bob].filter(isObject).map((person, i) => ({
        recipient: i ? "Bob" : "Alice", slot: person.slot,
        candidates: Array.isArray(person.candidate_slots) ? person.candidate_slots.join(", ") : undefined,
        outcome: i ? outcome.bob_decrypt_alice : data.decrypted_ok === true ? "decrypted" : "failed",
      }));
      return stack(table(list, [["recipient", "Recipient"], ["slot", "Occupied slot"], ["candidates", "Candidate slots"], ["outcome", "Message"]]),
        kvGrid(outcome, ["is_cuckoo_roommate", "alice_isolated", "alice_decrypts_after"]),
        kvGrid(data, ["proof_verified", "directory_root_digest_hex", "anchor_hex"]));
    };
    return tool("DRGBLE1 · depth 12", "Cuckoo encryption",
      "The daemon receives the test message in plain text. It registers Alice and Bob, encrypts for Alice, verifies a decryptability proof and checks that Bob cannot read the ciphertext.",
      h("div", { class: "lab-form" }, field("Message", bleMsg, "≤ 256 B, sealed under the note key"), field("Tier", tier)),
      h("div", { class: "lab-actions" }, roommate.el,
        this.runner("Run DRGBLE1 round", "primary", bleView, "/v1/lab/ble/demo", () => ({ include_artifacts: true, message: bleMsg.value, corrupt_roommate: roommate.input.checked, tier: tier.value }),
          recipients)),
      bleView.el);
  }

  private requestsPanel(): HTMLElement {
    return this.daemonConsole("Live daemon", "Escrow and messaging",
      "These routes accept wallet-built requests and can change daemon state. A successful sweep_and_graduate claim adds the recipient to the daemon’s directory. The standalone lab server does not accept live requests.",
      [
        ["/v1/wibe/deposit", { asset: "usdc", amount: "1", condition: {}, rabe1_memo_b64: "", auth_grant_b64: "", force_wibe: false }],
        ["/v1/wibe/claim", { action: "extract_blinded_shares", escrow_id: "", condition: {}, witness: {}, seat_requests: [], drgdisc2_memos: [] }],
        ["/v1/rabe/memo", { rabe1_memo_b64: "" }],
        ["/v1/onion/submit", { mode: "", cohort_id: "", tick_id: 0, envelope_b64: "", packet_wire_b64: "" }],
      ]);
  }

  private lairPanel(): HTMLElement {
    const path = "/v1/lab/lair/step";
    const umemView = new ResultView();
    const depth = integer(4, 1, 12);
    const prefix = h("input", { placeholder: "Next leaf", spellcheck: "false", autocomplete: "off" });
    const umem = tool("PrefixRadixUmem", "Blind frame",
      "A frame commits to the changed prefix and one 50-byte sibling per level. Compare the roots across writes. Changing the depth rebuilds the tree.",
      h("div", { class: "lab-form" }, field("Depth", depth, "1–12"), field("Active prefix", prefix, "0/1 string of length depth")),
      h("div", { class: "lab-actions" },
        this.runner("Write prefix", "primary", umemView, path, () => {
          if (!depth.reportValidity()) return null;
          const b: JsonObject = { action: "umem_turn", depth: depth.valueAsNumber };
          if (prefix.value.trim()) b.prefix_bits = prefix.value.trim();
          return b;
        }, (d) => stack(
          kvGrid(d, ["turn_index", "active_prefix", "blind_sibling_bytes", "diff_since_steps", "frame_verified", "frame_refusal", "diff_since_genesis", "diff_since_disjoint_frustum", "root_before_hex", "root_after_hex", "frame_statement_digest_hex", "tree_reset"]),
          table(d.blind_siblings, [["prefix", "sibling prefix"], ["root_hex", "blind root (50 B)"]]))),
        this.runner("Reset all Lair state", "danger", umemView, path, () => ({ action: "reset" }))),
      umemView.el);

    const soonView = new ResultView();
    const soon = tool("Soonvar<T>", "Pipelined calls",
      "The call_on_soon chain waits for both the target and the argument to resolve.",
      h("div", { class: "lab-actions" },
        this.runner("Pipeline calls", "primary", soonView, path, () => ({ action: "soonvar_pipeline" }),
          (d) => stack(kvGrid(d, ["resolved", "early_guard_fired_on_narrow", "replay_refusal", "callee_cap"]), table(d.calls, [["target", "target"], ["arg", "arg"], ["resolved_value", "resolved"], ["state", "state"], ["resolved_port_opens", "port opens"]]), table(d.refusals, [["value", "write"], ["refusal", "refusal"]])))),
      soonView.el);

    const intervals = h("input", { value: "[[0,1000],[100,900],[250,600],[400,500]]", spellcheck: "false" });
    const disjoint = toggle("End on a disjoint write", "Append an interval outside the current bounds.");
    const lvarView = new ResultView();
    const lvar = tool("LVar", "Interval narrowing",
      "Each write narrows the interval. A disjoint write yields Unsatisfiable.",
      h("div", { class: "lab-form" }, field("Interval writes (JSON)", intervals)),
      h("div", { class: "lab-actions" }, disjoint.el,
        this.runner("Apply writes", "primary", lvarView, path, () => {
          let parsed: unknown;
          try { parsed = JSON.parse(intervals.value); } catch { lvarView.show({ status: 0, data: { error: "interval writes must be JSON like [[0,10],[2,8]]" }, clientMs: 0 }); return null; }
          return { action: "lvar_narrow", intervals: parsed as JsonObject[keyof JsonObject], disjoint: disjoint.input.checked };
        }, (d) => stack(kvGrid(d, ["final", "unsatisfiable", "dependent"]), table(d.steps, [["write", "write"], ["state", "state"], ["early_guard_fired", "guard"], ["error", "error"]])))),
      lvarView.el);

    const fires = integer(6, 1, 64);
    const streamView = new ResultView();
    const stream = tool("ReactiveTrigger", "Event replay",
      "The standing trigger fires once per fresh event. SlidingReactionBitmap512 checks for repeated sequence numbers.",
      h("div", { class: "lab-form" }, field("Fires", fires, "1–64")),
      h("div", { class: "lab-actions" },
        this.runner("Fire events and replay", "primary", streamView, path, () => fires.reportValidity() ? { action: "reactive_stream", fires: fires.valueAsNumber } : null,
          (d) => stack(kvGrid(d, ["bitmap_window", "replay_refused", "fire_count", "cursor_seq", "bitmap_base_seq", "stream_head_hex"]), firesStrip(d.fires), table(d.fires, [["seq", "seq"], ["fired", "fired"], ["replay", "replay"], ["refusal", "refusal"]])))),
      streamView.el);

    const ratchetView = new ResultView();
    const ratchetVisual = (d: JsonObject): Node | null => {
      const before = num(d.measure_before);
      const proposed = num(d.measure_proposed);
      const current = num(d.current_measure);
      if (before === undefined) return kvGrid(d, Object.keys(d));
      const max = Math.max(before, proposed ?? 0, current ?? 0);
      return stack(
        bar("measure before", before, max, "dim"),
        proposed !== undefined ? bar("proposed", proposed, max, d.accepted ? "positive" : "danger") : null,
        current !== undefined ? bar("current measure", current, max, "positive") : null,
        kvGrid(d, ["trial", "refusal_code", "features_before", "features_proposed", "features_after", "journal_index", "journal_verifies", "class_seq", "trials_used"]));
    };
    const trialBtn = (trial: string, label: string, kind: string) =>
      this.runner(label, kind, ratchetView, path, () => ({ action: "ratchet", trial }), ratchetVisual);
    const ratchet = tool("MetaOp::RatchetOptimize", "MeasureRatchet",
      "A change must lower the measure and preserve every feature. The other trials delete a feature or repeat the current measure.",
      h("div", { class: "lab-actions" },
        trialBtn("valid_optimization", "Optimize", "primary"),
        trialBtn("goodhart_lobotomy", "Remove feature", "secondary"),
        trialBtn("zero_drop_spam", "Repeat measure", "secondary"),
        this.runner("Reset all Lair state", "danger", ratchetView, path, () => ({ action: "reset" }))),
      ratchetView.el);

    const operations = new Map([
      ["PrefixRadixUmem", umem], ["Soonvar", soon], ["LVar", lvar],
      ["EventStream", stream], ["MeasureRatchet", ratchet],
    ]);
    const select = selectOf(Array.from(operations.keys(), name => [name, name]));
    const host = h("div", {}, umem);
    select.addEventListener("change", () => host.replaceChildren(operations.get(select.value)!));
    return h("div", {}, field("Lair operation", select), host);
  }

  private poaPanel(): HTMLElement {
    const path = "/v1/lab/poa/step";
    const view = new ResultView();
    const treasury = h("div", { class: "lab-treasury" }, h("p", { class: "lab-blurb" }, "No treasury snapshot yet."));
    const events = h("ol", { class: "lab-events" });
    const render = (res: LabResponse) => {
      const d = res.data;
      if (!isObject(d)) return;
      if (isObject(d.state)) treasury.replaceChildren(treasuryView(d.state));
      if (Array.isArray(d.events)) {
        const stamp = new Date().toLocaleTimeString();
        for (const e of [...d.events].reverse()) events.prepend(h("li", {}, h("span", { class: "lab-label" }, `${stamp} · ${str(d.action) ?? ""}`), typeof e === "string" ? e : JSON.stringify(e)));
        while (events.children.length > 60) events.lastElementChild?.remove();
      }
    };
    const extras = (d: JsonObject) => stack(
      kvGrid(d, ["mails_accepted", "mails_refused", "vault_free_drained", "sealed_inbox_hex", "beacon_hex", "keeper_beacon_hex", "seal_slot", "beacon_slot", "derived_seed_hex", "prompt_tokens", "thought", "cortex", "receipt_digest_hex", "floor_holds", "wakeups_scheduled", "spend_per_wakeup", "clamped_by"]),
      isObject(d.refusals_by_reason) ? kvGrid(d.refusals_by_reason, Object.keys(d.refusals_by_reason)) : null);
    const step = (label: string, kind: string, body: () => JsonObject | null) => this.runner(label, kind, view, path, body, extras, render);
    const attack = selectOf([
      ["", "Normal step"], ["floor_breach", "Spend below floor"], ["epoch_overspend", "Exceed epoch cap"],
      ["reroll_beacon", "Reroll after seal"], ["mail_pump", "Charge mail to vault"],
    ]);
    const amount = integer(10, 1, Number.MAX_SAFE_INTEGER);
    const withAmount = (action: string, extra: JsonObject = {}) =>
      amount.reportValidity() ? { action, amount: amount.valueAsNumber, ...extra } : null;
    return tool("CommonsMind", "Public operatorless agent",
      "The lab service keeps one shared agent with a keyless treasury. Mail pays its own gas. Each turn a worker runs a small model on the agent's constitution, memory and mail, signs a replay receipt for every token, and the service recomputes each token before it joins the agent's memory. The model is a four-layer test model with seeded weights, so its words mean nothing. The spending rules (cap, floor, mail gas) are compiled from Lean; the beacon is drawn locally by the lab service.",
      h("div", { class: "lab-form" }, field("Amount", amount, "Mail gas or spend per wakeup"), field("Beacon step", attack, "For a floor breach, schedule wakeups and roll the epoch first.")),
      h("div", { class: "lab-actions" },
        step("Seal inbox and reveal beacon", "primary", () => withAmount("seal_and_step_beacon", attack.value ? { attack: attack.value } : {})),
        step("Post mail", "secondary", () => withAmount("post_mail")),
        step("Schedule wakeups", "secondary", () => withAmount("self_scheduled_wakeup")),
        step("Roll epoch", "secondary", () => ({ action: "roll_epoch" })),
        step("Test 1,000 messages", "secondary", () => ({ action: "spam_1000_mails" })),
        step("Reset agent", "danger", () => ({ action: "reset" }))),
      h("div", { class: "lab-state-heading" }, h("h3", {}, "Treasury"),
        step("Refresh status", "secondary", () => ({ action: "status" }))),
      treasury, events, view.el);
  }

  private zoleanPanel(): HTMLElement {
    const tactics: [string, string, string[]][] = [
      ["u64_lrat_forall", "R_lrat_rup · ∀ x : UInt64, u64_roundtrip x", ["sat"]],
      ["farkas_lia", "Farkas LIA certificate", ["sat", "nonpositive"]],
      ["pac_grobner_z", "PAC Gröbner over Z[x]", ["char2", "single_point"]],
      ["union_find_cc", "Union-find congruence closure", ["cyclic_rank", "unrelated_query"]],
      ["swar_custom_inductive", "R_17..R_23 SWAR custom inductive", ["nonpositive", "forged_iota", "smuggled_axiom", "shadow_const_id"]],
    ];
    const trapLabels: Record<string, string> = {
      sat: "satisfiable instance (no refutation exists)",
      nonpositive: "non-positive multiplier / occurrence",
      char2: "certificate valid only in characteristic 2",
      single_point: "single-point CRT4 passed off as ideal membership",
      cyclic_rank: "cyclic union-find rank witness",
      unrelated_query: "query terms never merged",
      forged_iota: "forged iota reduction in the witness",
      smuggled_axiom: "axiom smuggled into the witness",
      shadow_const_id: "constant id shadowing a base declaration",
    };
    const tactic = selectOf(tactics.map(([v, l]) => [v, l]));
    const trap = h("select");
    const refreshTraps = () => {
      const entry = tactics.find(([v]) => v === tactic.value);
      const traps = entry?.[2] ?? [];
      trap.replaceChildren(h("option", { value: "" }, "Reference statement"), ...traps.map((t) => h("option", { value: t }, trapLabels[t] ?? t)));
    };
    tactic.addEventListener("change", refreshTraps);
    refreshTraps();
    const view = new ResultView();
    const profile = selectOf([["everyday80", "Everyday80"], ["standard128", "Standard128"]]);
    return tool(".zolean · SemVm", "Reflective kernel",
      "Choose a statement and examine which rules the kernel uses. A satisfiable instance, for example, cannot produce a refutation.",
      h("div", { class: "lab-form" }, field("Tactic", tactic), field("Case", trap), field("Profile", profile)),
      h("div", { class: "lab-actions" },
        this.runner("Prove & verify", "primary", view, "/v1/lab/zolean/prove", () => ({ include_artifacts: true, tactic: tactic.value, trap: trap.value || null, profile: profile.value }),
          (d) => stack(kvGrid(d, ["statement", "rule", "sembook", "profile", "outcome", "refusal_stage", "semvm_activations", "active_regions", "regions_total", "hash_ops", "fuel_used", "fuel_limit", "stmt_digest", "goal_expr_hash", "plain_verify_accepted"]), histogram(d.region_histogram)))),
      view.el);
  }

  private inferencePanel(): HTMLElement {
    const view = new ResultView();
    const status = h("button", { class: "lab-button primary", type: "button" }, "Read status");
    status.addEventListener("click", async () => {
      status.disabled = true;
      view.pending("Reading status");
      try {
        const res = await this.call("GET", "/v1/inference/status");
        view.show(res, d => kvGrid(d, ["model", "model_commitment", "phase", "ready", "verified_ticks", "max_ticks", "updated_unix_s", "checked_unix_s", "gguf_sha256"]));
      } finally {
        status.disabled = false;
      }
    });
    return tool("GET /v1/inference/status", "Native inference status",
      "Read the latest report from the selected endpoint. This requires an inference reporter. Payment approval stays in the native client.",
      h("div", { class: "lab-actions" }, status), view.el);
  }

  private bountyPanel(): HTMLElement {
    return this.daemonConsole("Live daemon", "Bounty proof",
      "The daemon checks a Flappy FDRP0002 proof against a registered dungeon root. An accepted claim records a local acknowledgement and nullifier. Payment requires a separate sponsor.",
      [["/v1/flappy/bounty", { action: "claim", escrow_id_hex: "", proof_hex: "" }]]);
  }

  private proverPanel(): HTMLElement {
    const workloads: [string, BenchWorkload][] = [
      ...(["transfer", "fee", "withdraw", "single"] as const).flatMap(action =>
        (["quarter-everyday", "quarter", "small", "fast"] as const).map((schedule): [string, BenchWorkload] =>
          [`evm-${action}-${schedule}`, { kind: "evm", action, schedule }])),
      ["poi-2", { kind: "poi", depth: 2 }],
      ["poi-6", { kind: "poi", depth: 6 }],
      ["poi-12", { kind: "poi", depth: 12 }],
      ...JOINSPLIT_TIERS.flatMap(([tier]): [string, BenchWorkload][] => [
        [`js-${tier}-12`, { kind: "joinsplit", depth: 12, tier }],
        [`js-${tier}-2`, { kind: "joinsplit", depth: 2, tier }],
      ]),
    ];
    const workload = selectOf(workloads.map(([key, w]) => [key, workloadLabel(w)]), `js-${WALLET_PROOF_TIER}-12`);
    workload.id = "prover-bench-workload";
    const workloadField = field("Workload", workload);
    // Narrow native selects truncate the schedule and depth at the end of each label.
    const currentWorkload = h("small", { class: "lab-workload-name", "aria-hidden": "true" });
    const showWorkload = () => { currentWorkload.textContent = workload.selectedOptions[0]?.text ?? ""; };
    workload.addEventListener("change", showWorkload);
    workloadField.append(currentWorkload);
    showWorkload();
    const repetitions = integer(3, 1, 9, "prover-bench-reps");
    const threaded = multiThreadAvailable();
    const threads = integer(Math.max(2, defaultProverThreads()), 2, 16, "prover-bench-threads");
    threads.disabled = !threaded;
    const memoryAvailable = window.crossOriginIsolated && "measureUserAgentSpecificMemory" in performance;
    const pageMemory = toggle("Measure page memory", memoryAvailable ? "Adds up to 30 s per mode." : "Unavailable in this browser.");
    pageMemory.input.id = "prover-bench-page-memory";
    pageMemory.input.disabled = !memoryAvailable;
    const status = h("p", { class: "lab-blurb", id: "prover-bench-status", role: "status" },
      threaded ? "Single-threaded first, then multithreaded." : "Only single-threaded proving is available in this browser.");
    const results = h("div", { class: "lab-stack", id: "prover-bench-results" });
    const json = h("pre", { class: "lab-json", id: "prover-bench-json" });
    const details = h("details", { class: "lab-drawer", hidden: true }, h("summary", {}, "Measurement JSON"), json);
    const run = h("button", { class: "lab-button primary", type: "button", id: "prover-bench-run" }, "Run benchmark");
    run.addEventListener("click", async () => {
      const selected = workloads.find(([key]) => key === workload.value)?.[1];
      if (!selected || !repetitions.reportValidity() || !threads.reportValidity()) return;
      run.disabled = true;
      details.hidden = true;
      status.textContent = "Loading the vault…";
      run.classList.add("is-busy");
      results.replaceChildren();
      json.textContent = "";
      try {
        const samples = new Map<string, BenchProof[]>();
        const report = await runProverBench({
          onSample: (mode, proofs) => samples.set(mode, proofs),
          workload: selected,
          repetitions: repetitions.valueAsNumber,
          threads: threaded ? threads.valueAsNumber : 1,
          measurePageMemory: pageMemory.input.checked,
          onProgress: (message) => { status.textContent = message; },
        });
        const sample = report.runs[0]!.proofMs.length > 1 ? "Warm" : "Cold";
        status.textContent = report.speedup !== undefined
          ? `${report.workload} · ${sample} ST / MT time ratio ${report.speedup.toFixed(2)}×`
          : `${report.workload} · single-threaded`;
        results.replaceChildren(benchTable(report), inspectRun(benchmarkGraph(report, samples)),
          h("small", {}, "Proofs and statements are from the final repetition in each mode."));
        json.textContent = JSON.stringify(report, null, 2);
        details.hidden = false;
      } catch (error) {
        status.textContent = `Benchmark failed: ${error instanceof Error ? error.message : String(error)}`;
      } finally {
        run.disabled = false;
        run.classList.remove("is-busy");
      }
    });
    return tool("WebAssembly · local", "Browser prover",
      "Benchmark the vault with synthetic Ethereum notes or dummy inputs. Ethereum runs include local verification. No transaction or daemon request is sent.",
      h("div", { class: "lab-form" }, workloadField, field("Proofs per mode", repetitions, "First proof is cold. Warm time is the median of the rest."),
        field("Threads", threads, "Multithreaded run only"), pageMemory.el),
      h("div", { class: "lab-actions" }, run), status, results, details);
  }

  private snapshotPanel(): HTMLElement {
    const network = selectOf([["inspect", "Selected wallet network · inspect only"], ["sepolia", "Sepolia · check deployment record"]]);
    const scope = h("input", { placeholder: "0x…", autocomplete: "off" });
    const spendKey = h("input", { placeholder: "0x…", autocomplete: "off" });
    const verifier = h("input", { placeholder: "0x…", autocomplete: "off" });
    const pins = h("div", {},
      h("p", { class: "lab-blurb" }, "Use an independent deployment record. These checks compare configuration and require deployed code. They don’t verify the runtime bytecode or a spend."),
      h("div", { class: "lab-form" }, field("Expected pool scope", scope), field("Expected verifier", verifier), field("Expected spend key digest", spendKey)));
    pins.hidden = true;
    const address = h("input", { placeholder: "0x…", autocomplete: "off", id: "evm-vault" });
    const deployment = h("input", { type: "number", min: "0", placeholder: "Vault deployment block" });
    const index = h("input", { type: "number", min: "0", value: "0" });
    const check = h("button", { type: "button", class: "lab-button primary" }, "Check note inclusion");
    const result = h("p", { class: "lab-blurb", role: "status" });
    const details = h("pre", { class: "lab-json" });
    const inputs = [network, scope, spendKey, verifier, address, deployment, index];
    for (const input of inputs) input.addEventListener("input", () => {
      pins.hidden = network.value !== "sepolia";
      result.textContent = details.textContent = "";
    });
    check.addEventListener("click", async () => {
      for (const input of inputs) input.disabled = true;
      check.disabled = true;
      details.textContent = "";
      let reader: VaultWasm | undefined;
      try {
        const provider = (window as Window & {ethereum?: Provider}).ethereum;
        if (!provider) throw new Error("Open this page in a browser with an Ethereum wallet provider.");
        if (!/^\d+$/.test(deployment.value) || !/^\d+$/.test(index.value)) throw new Error("Enter a block and a zero-based leaf index.");
        result.textContent = "Reading the vault and rebuilding its published tree…";
        reader = await VaultWasm.load({ threads: 1 });
        const i = Number(index.value);
        const snapshot = await readEvmSnapshot(provider, reader, address.value, BigInt(deployment.value), [i, i],
          network.value === "sepolia" ? { chainId: 11155111, scope: scope.value, verifier: verifier.value, spendVkDigest: spendKey.value } : undefined);
        result.textContent = snapshot.state === "verified"
          ? `Leaf ${i} is included. The root rebuilt from the logs matches the vault. Ownership and spent status are separate checks.`
          : snapshot.state === "pending"
            ? `Leaf ${i} is pending. Anyone can publish the root by calling commitRoot() on the vault.`
            : `Leaf ${i} has not been inserted at this block.`;
        details.textContent = [
          ...(snapshot.pins ? [
            "Sepolia deployment settings match the supplied record",
            `Verifier ${snapshot.pins.verifier}`,
            `Spend key digest ${snapshot.pins.spendVkDigest}`,
          ] : ["Inspection only · deployment settings unchecked"]),
          `Chain ${BigInt(snapshot.chainId)} · block ${BigInt(snapshot.block)}`,
          `Published ${snapshot.count} of ${snapshot.total} leaves`,
          `Root ${snapshot.current}`,
          `Scope ${snapshot.scope}`,
        ].join("\n");
      } catch (err) {
        result.textContent = err instanceof Error ? err.message : "Could not read the vault.";
      } finally {
        reader?.dispose();
        for (const input of inputs) input.disabled = false;
        check.disabled = false;
      }
    });
    return tool("Ethereum · read only", "Vault snapshot",
      "Use the network selected in your Ethereum wallet. Your provider sees the vault and block range. The leaf index stays in this browser.",
      field("Network check", network), pins,
      h("div", { class: "lab-form" }, field("Vault address", address), field("First block", deployment), field("Leaf index", index)),
      h("div", { class: "lab-actions" }, check), result, details);
  }

  /** Raw request console for live daemon routes that need wallet-built inputs. */
  private daemonConsole(eyebrow: string, title: string, blurb: string, routes: [string, JsonObject][]): HTMLElement {
    const route = selectOf(routes.map(([p]) => [p, `POST ${p}`]));
    const body = h("textarea", { rows: "10", spellcheck: "false", autocomplete: "off" });
    const drafts = new Map(routes.map(([path, example]) => [path, JSON.stringify(example, null, 2)]));
    const view = new ResultView();
    body.value = drafts.get(route.value)!;
    body.addEventListener("input", () => drafts.set(route.value, body.value));
    route.addEventListener("change", () => {
      body.value = drafts.get(route.value)!;
      view.el.hidden = true;
    });
    const send = h("button", { class: "lab-button primary", type: "button" }, "Send to daemon");
    send.addEventListener("click", async () => {
      let parsed: unknown;
      try { parsed = JSON.parse(body.value); } catch (e) { view.show({ status: 0, data: { error: `Invalid JSON · ${e instanceof Error ? e.message : e}` }, clientMs: 0 }); return; }
      if (!isObject(parsed)) { view.show({ status: 0, data: { error: "The body must be a JSON object." }, clientMs: 0 }); return; }
      route.disabled = send.disabled = body.readOnly = true;
      view.pending(route.value);
      try {
        view.show(await this.call("POST", route.value, parsed));
      } finally {
        route.disabled = send.disabled = body.readOnly = false;
      }
    });
    return tool(eyebrow, title, blurb, h("div", { class: "lab-form" }, field("Route", route), field("Body", body)), h("div", { class: "lab-actions" }, send), view.el);
  }
}

function benchTable(report: BenchReport): HTMLElement {
  const rows = report.runs.map((r) => ({
    mode: r.mode === "mt" ? `MT · ${r.threads} threads` : `ST${r.simd128 ? " · SIMD128" : ""}`,
    load: fmtMs(r.loadMs),
    cold: fmtMs(r.coldMs),
    warm: r.proofMs.length > 1 ? fmtMs(r.warmMs) : "—",
    proof: fmtBytes(r.proofBytes),
    wasm: `${r.wasmPeakMiB.toFixed(1)} MiB`,
    page: r.pageMemoryMiB === undefined ? "—" : `${r.pageMemoryMiB.toFixed(1)} MiB`,
    threads: r.mode === "mt" ? `${r.threadHighWater} / ${r.workers}` : "1",
  }));
  return table(rows, [["mode", "Prover"], ["load", "Load"], ["cold", "Cold proof"], ["warm", "Warm proof"], ["proof", "Proof size"],
    ["wasm", "Wasm peak"], ["page", "Page memory"], ["threads", "Threads peak / pool"]]) ?? h("span");
}

function firesStrip(fires: unknown): HTMLElement | null {
  if (!Array.isArray(fires) || !fires.length) return null;
  return h("div", { class: "lab-bitmap", title: "one cell per event: filled = fired, red = refused" }, ...fires.filter(isObject).map((f) => {
    const cell = h("span", { class: f.fired ? "on" : "off" }, String(num(f.seq) ?? "?"));
    if (!f.fired) cell.title = str(f.refusal) ?? "refused";
    return cell;
  }));
}

function treasuryView(s: JsonObject): HTMLElement {
  const vault = num(s.vault_free) ?? 0;
  const floor = num(s.floor_reserve) ?? 0;
  const escrow = num(s.mail_gas_escrow) ?? 0;
  const spent = num(s.epoch_spent) ?? 0;
  const cap = num(s.max_epoch_spend) ?? 0;
  const vmax = Math.max(vault, floor, 1);
  return h("div", { class: "lab-stack" },
    bar("S_floor · vault_free", vault, vmax, vault >= floor ? "positive" : "danger", { at: floor, label: `floor_reserve ${floor}` }),
    bar("floor_reserve", floor, vmax, "dim"),
    bar("S_ext · mail_gas_escrow", escrow, Math.max(vmax, escrow), "blue"),
    bar("epoch_spent / max_epoch_spend", spent, Math.max(cap, 1), spent <= cap ? "positive" : "danger"),
    kvGrid(s, ["epoch", "episode_seq", "slot", "pending_mails", "self_wakeup_pending", "lifecycle", "substrate", "agent_treasury", "tree_root_hex", "floor_leaf_hex", "extension_root_hex"]) ?? h("span"));
}

const labs = new WeakMap<HTMLElement, ProtocolLab>();

export function mountLab(root: HTMLElement, api: DreggFiApi, route: string, only: string[]): void {
  let lab = labs.get(root);
  if (!lab || lab.api.baseUrl !== api.baseUrl || lab.only.join() !== only.join()) {
    lab = new ProtocolLab(api, only);
    labs.set(root, lab);
  }
  lab.mount(root, route);
}
