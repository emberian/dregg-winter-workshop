// DreggOS Protocol Lab: a developer workbench over the daemon's `/v1/lab/*` routes.
//
// Loaded on demand (`#lab`, `?lab=1`, Ctrl+Shift+L, or the footer trigger) so the public wallet
// bundle never carries it. The Prover tab runs locally and can read a vault snapshot
// through the user's Ethereum provider. Server strings are written with textContent only.

import { LabActions } from "./lab-actions";
import labCssUrl from "./lab.css?url";
import { ApiError } from "./api";
import type { DreggFiApi, JsonObject } from "./api";
import { type BenchReport, type BenchWorkload, JOINSPLIT_TIERS, runProverBench, workloadLabel } from "./prover-bench";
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
// Result view: verdict chips, timing/size badges, notes, a custom visual slot and a JSON drawer.

interface LabResponse {
  status: number;
  data: unknown;
  clientMs: number;
}

class ResultView {
  readonly el: HTMLDivElement;
  private readonly chips: HTMLDivElement;
  private readonly visual: HTMLDivElement;
  private readonly notes: HTMLDivElement;
  private readonly drawer: HTMLDetailsElement;
  private readonly pre: HTMLPreElement;
  private readonly summaryLabel: HTMLSpanElement;

  constructor() {
    this.chips = h("div", { class: "lab-chips" });
    this.visual = h("div", { class: "lab-visual" });
    this.notes = h("div", { class: "lab-notes" });
    this.pre = h("pre", { class: "lab-json" });
    this.summaryLabel = h("span", {}, "JSON inspector");
    const copy = h("button", { class: "lab-copy", type: "button" }, "copy");
    copy.addEventListener("click", (event) => {
      event.preventDefault();
      void navigator.clipboard?.writeText(this.pre.textContent ?? "");
    });
    this.drawer = h("details", { class: "lab-drawer" }, h("summary", {}, this.summaryLabel, copy), this.pre);
    this.el = h("div", { class: "lab-result", hidden: true }, this.chips, this.notes, this.visual, this.drawer);
  }

  pending(label: string): void {
    this.el.hidden = false;
    this.el.classList.add("is-pending");
    this.chips.replaceChildren(chip(`running ${label}…`, "pending"));
  }

  show(res: LabResponse, visual?: (data: JsonObject) => Node | null): void {
    this.el.hidden = false;
    this.el.classList.remove("is-pending");
    const data = res.data;
    this.chips.replaceChildren(...chipsFor(res));
    this.notes.replaceChildren();
    this.visual.replaceChildren();
    if (isObject(data)) {
      const notes = data.notes;
      const lines = Array.isArray(notes) ? notes.filter((n): n is string => typeof n === "string") : typeof notes === "string" ? [notes] : [];
      for (const line of lines) this.notes.append(h("p", {}, line));
      if (visual && res.status < 500) {
        const node = visual(data);
        if (node) this.visual.append(node);
      }
    }
    this.pre.textContent = JSON.stringify(data, null, 2);
    this.summaryLabel.textContent = `JSON inspector · HTTP ${res.status} · ${this.pre.textContent.length.toLocaleString("en-US")} chars`;
  }
}

function chip(text: string, kind = ""): HTMLSpanElement {
  return h("span", { class: `lab-chip ${kind}`.trim() }, text);
}

function chipsFor(res: LabResponse): HTMLSpanElement[] {
  const out: HTMLSpanElement[] = [];
  const data = res.data;
  out.push(chip(`HTTP ${res.status}`, res.status < 300 ? "ok" : res.status === 429 ? "warn" : "bad"));
  if (!isObject(data)) return out;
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
  out.push(chip(`round trip ${fmtMs(res.clientMs)}`, "time dim"));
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
  return h("div", { class: "lab-hist" }, h("span", { class: "micro-label" }, "ACTIVE REGION HISTOGRAM"), ...entries.map(([k, v]) => bar(k, v, max, "violet")));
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
  return h("table", { class: "lab-table" }, h("thead", {}, head), h("tbody", {}, ...body));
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

function selectOf(options: [string, string][], value?: string): HTMLSelectElement {
  const sel = h("select", {}, ...options.map(([v, label]) => h("option", { value: v }, label)));
  if (value) sel.value = value;
  return sel;
}

function toggle(label: string, hint: string): { el: HTMLLabelElement; input: HTMLInputElement } {
  const input = h("input", { type: "checkbox" });
  return { el: h("label", { class: "lab-toggle" }, input, h("span", {}, h("strong", {}, label), h("small", {}, hint))), input };
}

function card(eyebrow: string, title: string, blurb: string, ...body: Child[]): HTMLElement {
  return h("article", { class: "lab-card" },
    h("header", {}, h("span", { class: "micro-label" }, eyebrow), h("h3", {}, title)),
    blurb ? h("p", { class: "lab-blurb" }, blurb) : null,
    ...body);
}

// ---------------------------------------------------------------------------------------------
// Each role demo is a separate, repeatable request to the selected daemon.

const roleDemos = [
  {
    id: "market", name: "Choose an operator", roles: "Publisher · Operator · Client",
    question: "How does a client choose who serves a model?",
    hint: "Why might the cheapest offer lose? Check which workers can serve both layers, then change the seed to try a new draw.",
  },
  {
    id: "projection", name: "Compute privately", roles: "Client · Worker · Verifier",
    question: "Can a client catch a signed wrong answer?",
    hint: "Ask a worker to find a pattern in an encrypted signal. See which check catches a bad projection before decryption.",
  },
  {
    id: "tab", name: "Settle a PayWord tab", roles: "Payer · Worker · Escrow",
    question: "Can a worker collect after the payer leaves?",
    hint: "Release one payment at a time, then settle with a single voucher. Try one tick, then eight, and compare the payouts.",
  },
] as const;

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

  const roles = [...new Set(steps.map(s => s.role))];
  const timeline = h("ol", { class: "lab-handoffs", "aria-label": "Role handoffs" },
    ...steps.map((step, index) => h("li", { class: `actor-${roles.indexOf(step.role) % 4}` },
      h("span", { class: "lab-step", "aria-hidden": "true" }, String(index + 1).padStart(2, "0")),
      h("strong", {}, step.role),
      h("div", {}, h("b", {}, step.action), h("p", {}, step.detail)))));
  const outcomes = h("dl", { class: "lab-outcomes" },
    ...metrics.map(({ label, value }) => {
      const old = previous.metrics.get(label);
      return h("div", {}, h("dt", {}, label), h("dd", {}, value),
        old !== undefined && old !== value && h("small", {}, `${previous.inputs} → ${old}`));
    }));
  previous.inputs = inputs;
  previous.metrics = new Map(metrics.map(m => [m.label, m.value]));
  return h("section", { class: "lab-trace" },
    h("div", { class: "lab-trace-head" }, h("h4", {}, title), chip(inputs, "info")),
    h("p", { class: "lab-blurb" }, h("b", {}, profile), " · ", scope),
    outcomes, timeline);
}

// ---------------------------------------------------------------------------------------------
// The workbench.

class ProtocolLab {
  private readonly actions = new LabActions();
  private readonly root: HTMLElement;
  private readonly panels = new Map<string, HTMLElement>();
  private readonly tabs = new Map<string, HTMLButtonElement>();

  constructor(private readonly api: DreggFiApi) {
    const nav = h("nav", { class: "lab-tabs", role: "tablist", "aria-label": "Protocol lab sections" });
    const panelsHost = h("div", { class: "lab-panels" });
    const sections: [string, string, () => HTMLElement][] = [
      ["roles", "Protocol roles", () => this.rolesPanel()],
      ["naming", "Authmesh & Private Naming", () => this.namingPanel()],
      ["lair", "Lair, Soonvar & MeasureRatchet", () => this.lairPanel()],
      ["poa", "Public Operatorless Agent", () => this.poaPanel()],
      ["zolean", ".zolean & Reflective Kernel", () => this.zoleanPanel()],
      ["zkml", "zkML & Causal Physics", () => this.zkmlPanel()],
      ["prover", "Browser Prover", () => this.proverPanel()],
    ];
    sections.forEach(([key, label, build], i) => {
      const tab = h("button", { class: "lab-tab", type: "button", role: "tab", "aria-selected": "false" }, h("span", {}, String(i).padStart(2, "0")), label);
      tab.addEventListener("click", () => {
        this.activate(key);
        if (key === "roles") history.replaceState(null, "", `#lab/roles/${this.activeRole}`);
        else if (key === "prover") history.replaceState(null, "", "#lab/prover");
        else if (window.location.hash.startsWith("#lab/")) history.replaceState(null, "", "#lab");
      });
      nav.append(tab);
      this.tabs.set(key, tab);
      const panel = build();
      panel.classList.add("lab-panel");
      panel.setAttribute("role", "tabpanel");
      panel.hidden = true;
      panelsHost.append(panel);
      this.panels.set(key, panel);
    });

    const close = h("button", { class: "lab-close", type: "button", "aria-label": "Close protocol lab" }, "×");
    close.addEventListener("click", () => this.close());
    const endpoint = h("code", { class: "lab-endpoint" }, this.api.baseUrl);
    this.root = h("section", { class: "lab-root", id: "protocol-lab", "aria-label": "DreggOS Protocol Lab", hidden: true },
      h("header", { class: "lab-head" },
        h("div", {}, h("span", { class: "micro-label" }, "DEVELOPER WORKBENCH · ESC TO CLOSE"), h("h2", {}, "DreggOS Protocol Lab")),
        h("div", { class: "lab-head-right" }, h("span", { class: "micro-label" }, "DAEMON"), endpoint, close)),
      nav, panelsHost);
    document.body.append(this.root);
    document.addEventListener("keydown", (event) => {
      if (event.key === "Escape" && !this.root.hidden) this.close();
    });
    this.activate("naming");
  }

  open(): void {
    if (window.location.hash === "#lab/prover") {
      this.activate("prover");
      this.root.scrollTop = 0;
    } else if (window.location.hash.startsWith("#lab/roles")) {
      this.activate("roles");
      this.selectRole(window.location.hash.split("/")[2] ?? "market");
      this.root.scrollTop = 0;
    }
    this.root.hidden = false;
    document.body.classList.add("lab-open");
  }

  close(): void {
    this.root.hidden = true;
    document.body.classList.remove("lab-open");
    if (window.location.hash === "#lab" || window.location.hash.startsWith("#lab/")) history.replaceState(null, "", window.location.pathname + window.location.search);
  }

  toggle(): void {
    if (this.root.hidden) this.open();
    else this.close();
  }

  private activate(key: string): void {
    for (const [k, panel] of this.panels) panel.hidden = k !== key;
    for (const [k, tab] of this.tabs) {
      tab.classList.toggle("active", k === key);
      tab.setAttribute("aria-selected", String(k === key));
    }
  }

  private async call(method: "GET" | "POST", path: string, body?: JsonObject): Promise<LabResponse> {
    const started = performance.now();
    try {
      const data = await this.api.request(path, body ? { method, body, timeoutMs: 120_000 } : { method, timeoutMs: 120_000 });
      return { status: 200, data, clientMs: performance.now() - started };
    } catch (error) {
      const clientMs = performance.now() - started;
      if (error instanceof ApiError) {
        return { status: error.status ?? 0, data: error.details ?? { error: error.message }, clientMs };
      }
      return { status: 0, data: { error: error instanceof Error ? error.message : String(error) }, clientMs };
    }
  }

  /** A button that runs one request and renders it into `view`. */
  private runner(label: string, kind: string, view: ResultView, path: string, body: () => JsonObject | null, visual?: (d: JsonObject) => Node | null, after?: (res: LabResponse) => void): HTMLButtonElement {
    const btn = h("button", { class: `button ${kind}`, type: "button" }, label);
    this.actions.bind(path, btn, async () => {
      const payload = body();
      if (!payload) return;
      view.pending(label);
      const res = await this.call("POST", path, payload);
      view.show(res, visual);
      after?.(res);
    });
    return btn;
  }

  private activeRole = "market";
  private readonly roleChoices = new Map<string, { link: HTMLAnchorElement; demo: HTMLElement }>();

  private selectRole(id: string): void {
    this.activeRole = this.roleChoices.has(id) ? id : "market";
    for (const [key, choice] of this.roleChoices) {
      choice.demo.hidden = key !== this.activeRole;
      choice.link.setAttribute("aria-current", key === this.activeRole ? "page" : "false");
    }
  }

  private rolesPanel(): HTMLElement {
    const choices = h("nav", { class: "lab-role-choices", "aria-label": "Role demos" });
    const workspace = h("div", { class: "lab-role-workspace" });
    for (const { id, name, roles, question, hint } of roleDemos) {
      const link = h("a", { href: `#lab/roles/${id}` }, h("strong", {}, name), h("span", {}, roles));
      choices.append(link);
      const seed = h("input", { type: "number", min: "0", max: "65535", required: true, value: "7" });
      const ticks = id === "tab" ? h("input", { type: "number", min: "1", max: "8", required: true, value: "3" }) : null;
      const run = h("button", { type: "submit", class: "button primary" }, "Run demo");
      const controls = h("form", { class: "lab-role-controls" },
        field("Seed (0–65535)", seed), ticks && field("Ticks (1–8)", ticks), run);
      const view = new ResultView();
      const previous: LastRun = { inputs: "", metrics: new Map() };
      view.el.setAttribute("aria-live", "polite");
      controls.addEventListener("submit", async event => {
        event.preventDefault();
        if (run.disabled) return;
        const body = { seed: seed.valueAsNumber, ...(ticks && { ticks: ticks.valueAsNumber }) };
        const inputs = `Seed ${body.seed}` + (ticks ? ` · Ticks ${body.ticks}` : "");
        run.disabled = true;
        run.classList.add("is-busy");
        view.pending(name);
        try {
          const res = await this.call("POST", `/v1/lab/${id}/run`, body);
          view.show(res, data => {
            if (!res.status || res.status === 404) {
              return chip("Check the daemon address above and make sure it supports the role demos.", "warn");
            }
            return res.status === 200 ? roleTrace(data, inputs, previous) : null;
          });
          run.textContent = "Run again";
        } finally {
          run.disabled = false;
          run.classList.remove("is-busy");
        }
      });
      const demo = card("LOCAL DEMO", question, hint, controls, view.el);
      this.roleChoices.set(id, { link, demo });
      workspace.append(demo);
    }
    this.selectRole(this.activeRole);
    return h("div", { class: "lab-roles" },
      h("div", {}, h("h3", {}, "Protocol roles"),
        h("p", { class: "lab-blurb" }, "Each demo runs independently on the selected daemon with sample data. No wallet or funds needed."),
        choices), workspace);
  }

  // -- 1. Authmesh & Private Naming ------------------------------------------------------------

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
    const scope = h("input", { placeholder: "optional 32-byte hex", spellcheck: "false", autocomplete: "off" });
    const owner = h("input", { placeholder: "optional 32-byte hex", spellcheck: "false", autocomplete: "off" });
    const tamper = toggle("Tamper PIR answer", "GlobalHandle only: corrupt the server answer; the client must reject it.");
    const notary = toggle("Lab notary (WebAttested)", "Sign a fixture transcript with a lab-local 2-of-3 ML-DSA-87 committee. Attests the committee's signatures, not WebPKI ownership.");
    const nameBody = (): JsonObject => {
      const b: JsonObject = { mode: mode.value, name: name.value.trim() };
      if (mode.value === "web_attested") b.domain = domain.value.trim();
      if (mode.value === "scoped_secret" && scope.value.trim()) b.scope_secret_hex = scope.value.trim();
      if (mode.value === "scoped_public" && owner.value.trim()) b.owner_root_hex = owner.value.trim();
      return b;
    };
    const regView = new ResultView();
    const pirView = new ResultView();
    const namingVisual = (d: JsonObject) => stack(
      kvGrid(d, ["mode", "display_label", "name_key_hex", "slot_idx", "epoch", "registered_count", "capacity", "offline_dictionary_resistance", "proof_backend", "directory_root_hex", "gap_root_hex", "record_root_hex", "tx_digest_hex", "fee_nullifier_hex", "scope_secret_hex", "owner_auth_root_hex"]),
      isObject(d.attestation) ? kvGrid(d.attestation, Object.keys(d.attestation)) : null);
    const pirVisual = (d: JsonObject) => stack(
      kvGrid(d, ["result", "gap_lo_hex", "gap_hi_hex", "gap_slot_idx", "non_existence_verified", "non_existence_error", "sk_reads", "compile_cached", "bucket_bits", "directory_root_hex"]),
      isObject(d.tamper) ? kvGrid(d.tamper, Object.keys(d.tamper)) : null,
      isObject(d.record) ? kvGrid(d.record, Object.keys(d.record)) : null);

    const selectMode = () => {
      scope.disabled = mode.value !== "scoped_secret";
      owner.disabled = mode.value !== "scoped_public";
      domain.disabled = notary.input.disabled = mode.value !== "web_attested";
      tamper.input.disabled = mode.value !== "global_handle";
    };
    mode.addEventListener("change", selectMode);
    selectMode();

    const naming = card("OBLIVIOUSNAMING · LAB DIRECTORY", "Register a test name",
      "Use test data only. The daemon sees the name and any scope secret you send. Registration uses a separate 32-slot lab directory. GlobalHandle proves registration without revealing the name in the proof. Scoped modes use authenticated insertion.",
      h("div", { class: "lab-form" }, field("Mode", mode), field("Name", name, "3–63 canonical bytes"), field("Domain", domain, "WebAttested only"), field("Scope secret", scope, "ScopedSecret · generated on registration if empty"), field("Owner root", owner, "ScopedPublic · optional")),
      h("div", { class: "lab-actions" },
        notary.el,
        this.runner("Register", "primary", regView, "/v1/lab/naming/register", () => ({ ...nameBody(), lab_notary: mode.value === "web_attested" && notary.input.checked }), namingVisual, (res) => {
          const secret = isObject(res.data) ? str(res.data.scope_secret_hex) : undefined;
          if (mode.value === "scoped_secret" && secret && !scope.value.trim()) scope.value = secret;
        }),
        this.runner("Reset lab directory", "ghost", regView, "/v1/lab/naming/register", () => ({ reset: true }), namingVisual)),
      regView.el);

    const pir = card("BSGSSUBRINGENGINE · EPOCHPIR", "Check a name with EpochPIR",
      "The daemon runs both sides of this private information retrieval experiment. It receives your query in plain text. A missing name returns a checked gap in the directory.",
      h("div", { class: "lab-actions" }, tamper.el,
        this.runner("Run EpochPIR query", "primary", pirView, "/v1/lab/naming/pir-query", () => ({ ...nameBody(), tamper: mode.value === "global_handle" && tamper.input.checked }), pirVisual)),
      pirView.el);

    const bleMsg = h("input", { value: "meet at the lighthouse", maxlength: "256" });
    const corrupt = toggle("Corrupt roommate “bob”", "Damage bob's Cuckoo slot material; alice must stay isolated.");
    const tier = selectOf([["everyday80", "Everyday80"], ["standard128", "Standard128"]]);
    const bleView = new ResultView();
    const ble = card("DRGBLE1 · CUCKOO MODULE-BLE", "Registration-based encryption, depth-12 ternary Cuckoo",
      "Registers alice and her Cuckoo roommate bob, encrypts to alice, proves decryptability (Phi71LnpLiteZk), decrypts, then checks that bob cannot read alice's ciphertext.",
      h("div", { class: "lab-form" }, field("Message", bleMsg, "≤ 256 B, sealed under the note key"), field("Tier", tier)),
      h("div", { class: "lab-actions" }, corrupt.el,
        this.runner("Run DRGBLE1 round", "primary", bleView, "/v1/lab/ble/demo", () => ({ message: bleMsg.value, corrupt_roommate: corrupt.input.checked, tier: tier.value }),
          (d) => stack(kvGrid(d, ["decrypted_ok", "proof_verified"]), isObject(d.cuckoo) ? kvGrid(d.cuckoo, Object.keys(d.cuckoo)) : null, isObject(d.roommate) ? kvGrid(d.roommate, Object.keys(d.roommate)) : null))),
      bleView.el);

    const consoleCard = this.daemonConsole("LIVE DAEMON ROUTES", "WIBE escrow, onion SURB claims and RABE memos",
      "These routes take wallet-built artifacts (gate conditions, JoinSplits, DRGRABE1 envelopes). Paste a body produced by the wallet or a test vector; the response is the daemon's verdict, including its refusals. The first successful sweep_and_graduate claim graduates the recipient into the daemon's directory.",
      [
        ["/v1/wibe/deposit", { asset: "usdc", amount: "1", condition: {}, rabe1_memo_b64: "", auth_grant_b64: "", force_wibe: false }],
        ["/v1/wibe/claim", { action: "extract_blinded_shares", escrow_id: "", condition: {}, witness: {}, seat_requests: [], drgdisc2_memos: [] }],
        ["/v1/rabe/memo", { rabe1_memo_b64: "" }],
        ["/v1/onion/submit", { mode: "", cohort_id: "", tick_id: 0, envelope_b64: "", packet_wire_b64: "" }],
      ]);

    return h("div", {}, h("div", { class: "lab-grid" }, naming, pir, ble), consoleCard);
  }

  // -- 2. Lair, Soonvar & MeasureRatchet ---------------------------------------------------------

  private lairPanel(): HTMLElement {
    const path = "/v1/lab/lair/step";
    const umemView = new ResultView();
    const depth = h("input", { type: "number", min: "1", max: "12", value: "4" });
    const prefix = h("input", { placeholder: "e.g. 1011 (default: next leaf)", spellcheck: "false", autocomplete: "off" });
    const umem = card("PREFIXRADIXUMEM", "Blind-frame turn on an active prefix",
      "Each turn writes under the active prefix and emits the blind sibling frame a verifier needs: one 50 B blind sibling per prefix bit. The lab re-verifies the frame and shows a tampered frame refused. Successive turns advance diff_since.",
      h("div", { class: "lab-form" }, field("Depth", depth, "1–12; changing it rebuilds the tree"), field("Active prefix", prefix, "0/1 string of length depth")),
      h("div", { class: "lab-actions" },
        this.runner("Take a turn", "primary", umemView, path, () => {
          const b: JsonObject = { action: "umem_turn", depth: Number(depth.value) || 4 };
          if (prefix.value.trim()) b.prefix_bits = prefix.value.trim();
          return b;
        }, (d) => stack(
          kvGrid(d, ["turn_index", "active_prefix", "blind_sibling_bytes", "diff_since_steps", "frame_verified", "frame_refusal", "tamper_refusal", "diff_since_genesis", "diff_since_disjoint_frustum", "root_before_hex", "root_after_hex", "frame_hex", "tree_reset"]),
          table(d.blind_siblings, [["prefix", "sibling prefix"], ["root_hex", "blind root (50 B)"]]))),
        this.runner("Reset lair state", "ghost", umemView, path, () => ({ action: "reset" }))),
      umemView.el);

    const soonView = new ResultView();
    const soon = card("SOONVAR<T>", "call_on_soon pipelining",
      "Sends calls to a target and argument that are both still promises; the chain resolves once they settle.",
      h("div", { class: "lab-actions" },
        this.runner("Pipeline calls", "primary", soonView, path, () => ({ action: "soonvar_pipeline" }),
          (d) => stack(kvGrid(d, ["resolved", "early_guard_fired_on_narrow", "replay_refusal", "callee_cap"]), table(d.calls, [["target", "target"], ["arg", "arg"], ["resolved_value", "resolved"], ["state", "state"], ["resolved_port_opens", "port opens"]]), table(d.refusals, [["value", "write"], ["refusal", "refusal"]])))),
      soonView.el);

    const intervals = h("input", { value: "[[0,1000],[100,900],[250,600],[400,500]]", spellcheck: "false" });
    const disjoint = toggle("End on a disjoint write", "Append an interval outside the current one; the LVar must report Unsatisfiable.");
    const lvarView = new ResultView();
    const lvar = card("@CONFLUENT LVAR", "Interval narrowing [lo, hi]",
      "Writes only ever narrow the interval; a write disjoint from the current interval breaks with Unsatisfiable.",
      h("div", { class: "lab-form" }, field("Interval writes (JSON)", intervals)),
      h("div", { class: "lab-actions" }, disjoint.el,
        this.runner("Apply writes", "primary", lvarView, path, () => {
          let parsed: unknown;
          try { parsed = JSON.parse(intervals.value); } catch { lvarView.show({ status: 0, data: { error: "interval writes must be JSON like [[0,10],[2,8]]" }, clientMs: 0 }); return null; }
          return { action: "lvar_narrow", intervals: parsed as JsonObject[keyof JsonObject], disjoint: disjoint.input.checked };
        }, (d) => stack(kvGrid(d, ["final", "unsatisfiable", "dependent"]), table(d.steps, [["write", "write"], ["state", "state"], ["early_guard_fired", "guard"], ["error", "error"]])))),
      lvarView.el);

    const fires = h("input", { type: "number", min: "1", max: "64", value: "6" });
    const streamView = new ResultView();
    const stream = card("REACTIVETRIGGER · EVENTSTREAM", "Standing multi-fire trigger",
      "A standing trigger fires once per fresh event; the SlidingReactionBitmap512 window refuses a replayed sequence number.",
      h("div", { class: "lab-form" }, field("Fires", fires, "1–64")),
      h("div", { class: "lab-actions" },
        this.runner("Fire stream (+ replay)", "primary", streamView, path, () => ({ action: "reactive_stream", fires: Number(fires.value) || 6 }),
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
        proposed !== undefined ? bar("proposed", proposed, max, d.accepted ? "mint" : "danger") : null,
        current !== undefined ? bar("current measure", current, max, "mint") : null,
        kvGrid(d, ["trial", "refusal_code", "features_before", "features_proposed", "features_after", "journal_index", "journal_verifies", "class_seq", "trials_used"]));
    };
    const trialBtn = (trial: string, label: string, kind: string) =>
      this.runner(label, kind, ratchetView, path, () => ({ action: "ratchet", trial }), ratchetVisual);
    const ratchet = card("METAOP::RATCHETOPTIMIZE", "MeasureRatchet vs Goodhart",
      "The host accepts an optimisation only if the measure strictly drops and every behaviour survives. Try a genuine optimisation, a lobotomy that buys its drop by deleting a feature, and a no-drop resubmission.",
      h("div", { class: "lab-actions wrap" },
        this.runner("Reset ratchet", "ghost", ratchetView, path, () => ({ action: "reset" })),
        trialBtn("valid_optimization", "Valid optimisation", "primary"),
        trialBtn("goodhart_lobotomy", "Goodhart lobotomy ⚠", "secondary danger"),
        trialBtn("zero_drop_spam", "Zero-drop spam ⚠", "secondary danger")),
      ratchetView.el);

    return h("div", { class: "lab-grid" }, umem, soon, lvar, stream, ratchet);
  }

  // -- 3. Public Operatorless Agent ---------------------------------------------------------------

  private poaPanel(): HTMLElement {
    const path = "/v1/lab/poa/step";
    const view = new ResultView();
    const treasury = h("div", { class: "lab-treasury" }, h("p", { class: "lab-blurb" }, "Reset or step the agent to read its treasury."));
    const events = h("ol", { class: "lab-events" });
    const render = (res: LabResponse) => {
      const d = res.data;
      if (!isObject(d)) return;
      if (isObject(d.state)) treasury.replaceChildren(treasuryView(d.state));
      if (Array.isArray(d.events)) {
        const stamp = new Date().toLocaleTimeString();
        for (const e of [...d.events].reverse()) events.prepend(h("li", {}, h("span", { class: "micro-label" }, `${stamp} · ${str(d.action) ?? ""}`), typeof e === "string" ? e : JSON.stringify(e)));
        while (events.children.length > 60) events.lastElementChild?.remove();
      }
    };
    const extras = (d: JsonObject) => stack(
      kvGrid(d, ["mails_accepted", "mails_refused", "vault_free_drained", "sealed_inbox_hex", "beacon_hex", "keeper_beacon_hex", "seal_slot", "beacon_slot", "derived_seed_hex", "receipt_digest_hex", "floor_holds", "wakeups_scheduled", "spend_per_wakeup", "clamped_by"]),
      isObject(d.refusals_by_reason) ? kvGrid(d.refusals_by_reason, Object.keys(d.refusals_by_reason)) : null);
    const step = (label: string, kind: string, body: () => JsonObject) => this.runner(label, kind, view, path, body, extras, render);
    const attack = selectOf([["", "honest step"], ["floor_breach", "attack: spend below floor"], ["epoch_overspend", "attack: exceed epoch cap"], ["reroll_beacon", "attack: re-roll beacon after seal"], ["mail_pump", "attack: mail drawing on the vault"]]);
    const amount = h("input", { type: "number", min: "1", value: "50" });

    const controls = card("COMMONSMIND · S_FLOOR ⋆ S_EXT", "Public Operatorless Agent",
      "An agent with no operator: a keyless vault on the floor substrate, a mail-gas escrow on the extension substrate, and a two-phase sealInboxFrontier → revealBeacon step so no keeper can grind the beacon. External mail pays its own gas; the floor reserve is untouchable.",
      h("div", { class: "lab-form" }, field("Amount", amount, "mail gas / spend per wakeup"), field("Beacon step", attack, "floor breach: wakeups → roll epoch first")),
      h("div", { class: "lab-actions wrap" },
        step("Reset agent", "ghost", () => ({ action: "reset" })),
        step("Post mail", "secondary", () => ({ action: "post_mail", amount: Number(amount.value) || 1 })),
        step("Spam 1,000 mails ⚠", "secondary danger", () => ({ action: "spam_1000_mails" })),
        step("Seal inbox → reveal beacon", "primary", () => (attack.value ? { action: "seal_and_step_beacon", attack: attack.value } : { action: "seal_and_step_beacon" })),
        step("Self-scheduled wakeups", "secondary", () => ({ action: "self_scheduled_wakeup" })),
        step("Roll epoch", "ghost", () => ({ action: "roll_epoch" })),
        step("Status", "ghost", () => ({ action: "status" }))),
      view.el);

    const stateCard = card("TREASURY", "Live agent state", "", treasury, h("span", { class: "micro-label" }, "EVENT LOG"), events);
    return h("div", { class: "lab-grid two" }, controls, stateCard);
  }

  // -- 4. .zolean & Reflective Kernel -------------------------------------------------------------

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
      tamper_proof: "flip one proof byte",
    };
    const tactic = selectOf(tactics.map(([v, l]) => [v, l]));
    const trap = h("select");
    const refreshTraps = () => {
      const entry = tactics.find(([v]) => v === tactic.value);
      const traps = [...(entry?.[2] ?? []), "tamper_proof"];
      trap.replaceChildren(h("option", { value: "" }, "none (honest run)"), ...traps.map((t) => h("option", { value: t }, `trap: ${trapLabels[t] ?? t}`)));
    };
    tactic.addEventListener("change", refreshTraps);
    refreshTraps();
    const view = new ResultView();
    const profile = selectOf([["everyday80", "Everyday80"], ["standard128", "Standard128"]]);
    const runCard = card("SEMVM · REFLECTIVE TACTICS", "Prove a theorem on the reflective kernel",
      "Builds the tactic's certificate, runs it through the SemVm prover, then the verifier. Traps feed the kernel inputs it must reject.",
      h("div", { class: "lab-form" }, field("Tactic", tactic), field("Negative trap", trap), field("Profile", profile)),
      h("div", { class: "lab-actions" },
        this.runner("Prove & verify", "primary", view, "/v1/lab/zolean/prove", () => ({ tactic: tactic.value, trap: trap.value || null, profile: profile.value }),
          (d) => stack(kvGrid(d, ["statement", "rule", "sembook", "profile", "outcome", "refusal_stage", "semvm_activations", "active_regions", "regions_total", "hash_ops", "fuel_used", "fuel_limit", "stmt_digest", "goal_expr_hash", "tamper", "plain_verify_accepted"]), histogram(d.region_histogram)))),
      view.el);
    return h("div", { class: "lab-grid one" }, runCard);
  }

  // -- 5. zkML & Causal Physics -------------------------------------------------------------------

  private zkmlPanel(): HTMLElement {
    const statusView = new ResultView();
    const statusBtn = h("button", { class: "button secondary", type: "button" }, "Read /v1/inference/status");
    statusBtn.addEventListener("click", async () => {
      statusBtn.disabled = true;
      statusView.pending("status");
      const res = await this.call("GET", "/v1/inference/status");
      statusView.show(res, (d) => {
        const keys = ["model", "model_commitment", "phase", "ready", "verified_ticks", "max_ticks", "updated_unix_s"];
        return keys.length ? kvGrid(d, keys) : null;
      });
      statusBtn.disabled = false;
    });
    const flappyHref = new URL("/flappy/", window.location.origin).toString();
    const statusCard = card("TERNARY BONSAI", "Native client status",
      "Read the latest inference report. Payment approval stays in the native client.",
      h("div", { class: "lab-actions" }, statusBtn, h("a", { class: "button ghost", href: flappyHref, target: "_blank", rel: "noopener noreferrer" }, "Open /flappy/ ↗")),
      statusView.el);
    const consoleCard = this.daemonConsole("FLAPPY BOUNTY", "Bounty verifier",
      "Submit a game-built FDRP0002 run proof against its dungeon root.",
      [
        ["/v1/flappy/bounty", { escrow_id_hex: "", dungeon_root_hex: "", proof_hex: "", bounty_amount: 0 }],
      ]);
    return h("div", { class: "lab-grid two" }, statusCard, consoleCard);
  }

  // -- 6. Browser Prover ----------------------------------------------------------------------------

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
    const repetitions = h("input", { type: "number", min: "1", max: "9", value: "3", id: "prover-bench-reps" });
    const threads = h("input", { type: "number", min: "2", max: "16", value: String(defaultProverThreads()), id: "prover-bench-threads" });
    const pageMemory = toggle("Measure page memory", "performance.measureUserAgentSpecificMemory after each mode; can take up to 30 s per mode.");
    pageMemory.input.id = "prover-bench-page-memory";
    const status = h("p", { class: "lab-blurb", id: "prover-bench-status" },
      multiThreadAvailable()
        ? `Cross-origin isolated: runs single-threaded, then ${defaultProverThreads()} threads.`
        : "Not cross-origin isolated: only the single-threaded vault can run here.");
    const results = h("div", { class: "lab-stack", id: "prover-bench-results" });
    const json = h("pre", { class: "lab-json", id: "prover-bench-json" });
    const run = h("button", { class: "button primary", type: "button", id: "prover-bench-run" }, "Run ST vs MT");
    run.addEventListener("click", async () => {
      const selected = workloads.find(([key]) => key === workload.value)?.[1];
      if (!selected) return;
      run.disabled = true;
      run.classList.add("is-busy");
      results.replaceChildren();
      json.textContent = "";
      try {
        const report = await runProverBench({
          workload: selected,
          repetitions: Math.min(9, Math.max(1, Number(repetitions.value) || 1)),
          threads: Math.min(16, Math.max(2, Number(threads.value) || defaultProverThreads())),
          measurePageMemory: pageMemory.input.checked,
          onProgress: (message) => { status.textContent = message; },
        });
        status.textContent = report.speedup !== undefined
          ? `${report.workload}: ${report.speedup.toFixed(2)}× faster with ${report.runs[1]?.threads} threads (warm).`
          : `${report.workload}: single-threaded only.`;
        results.replaceChildren(benchTable(report));
        json.textContent = JSON.stringify(report, null, 2);
      } catch (error) {
        status.textContent = `Benchmark failed: ${error instanceof Error ? error.message : String(error)}`;
      } finally {
        run.disabled = false;
        run.classList.remove("is-busy");
      }
    });
    const benchCard = card("CIPHERCLERK VAULT · WASM", "Single- vs multi-threaded proving in this browser",
      "Ethereum runs spend synthetic notes and include local proof verification. Other runs use dummy inputs. Compare single-threaded and threaded WebAssembly here. No transactions are sent.",
      h("div", { class: "lab-form" }, field("Workload", workload), field("Proofs per mode", repetitions, "first is cold; warm is the median of the rest"),
        field("Threads", threads, "threaded run only"), pageMemory.el),
      h("div", { class: "lab-actions" }, run), status, results,
      h("details", { class: "lab-drawer" }, h("summary", {}, "Report JSON"), json));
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
    const check = h("button", { type: "button", class: "button ghost" }, "Check note inclusion");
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
          network.value === "sepolia" ? { scope: scope.value, verifier: verifier.value, spendVkDigest: spendKey.value } : undefined);
        result.textContent = snapshot.state === "verified"
          ? `Leaf ${i} is included. The root rebuilt from the logs matches the vault. Ownership and spent status are separate checks.`
          : snapshot.state === "pending"
            ? `Leaf ${i} is pending. Anyone can publish the root by calling commitRoot() on the vault.`
            : `Leaf ${i} has not been inserted at this block.`;
        details.textContent = [
          ...(snapshot.sepoliaPins ? [
            "Sepolia deployment settings match the supplied record",
            `Verifier ${snapshot.sepoliaPins.verifier}`,
            `Spend key digest ${snapshot.sepoliaPins.spendVkDigest}`,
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
    const recovery = card("ETHEREUM · READ ONLY", "Check a vault snapshot",
      "Use the network selected in your Ethereum wallet. Your provider sees the vault and block range. The leaf index stays in this browser.",
      field("Network check", network), pins,
      h("div", { class: "lab-form" }, field("Vault address", address), field("First block", deployment), field("Leaf index", index)),
      h("div", { class: "lab-actions" }, check), result, details);
    return h("div", { class: "lab-grid one" }, benchCard, recovery);
  }

  /** Raw request console for live daemon routes that need wallet-built inputs. */
  private daemonConsole(eyebrow: string, title: string, blurb: string, routes: [string, JsonObject][]): HTMLElement {
    const route = selectOf(routes.map(([p]) => [p, `POST ${p}`]));
    const body = h("textarea", { rows: "9", spellcheck: "false", class: "lab-code" });
    const fill = () => {
      const entry = routes.find(([p]) => p === route.value);
      body.value = JSON.stringify(entry?.[1] ?? {}, null, 2);
    };
    route.addEventListener("change", fill);
    fill();
    const view = new ResultView();
    const send = h("button", { class: "button primary", type: "button" }, "Send to daemon");
    send.addEventListener("click", async () => {
      let parsed: unknown;
      try { parsed = JSON.parse(body.value); } catch (e) { view.show({ status: 0, data: { error: `body is not JSON: ${e instanceof Error ? e.message : e}` }, clientMs: 0 }); return; }
      if (!isObject(parsed)) { view.show({ status: 0, data: { error: "body must be a JSON object" }, clientMs: 0 }); return; }
      send.disabled = true;
      view.pending(route.value);
      view.show(await this.call("POST", route.value, parsed));
      send.disabled = false;
    });
    return card(eyebrow, title, blurb, h("div", { class: "lab-form" }, field("Route", route), field("Body", body)), h("div", { class: "lab-actions" }, send), view.el);
  }
}

function benchTable(report: BenchReport): HTMLElement {
  const rows = report.runs.map((r) => ({
    mode: r.mode === "mt" ? `MT · ${r.threads} threads` : `ST${r.simd128 ? " · SIMD128" : ""}`,
    load: fmtMs(r.loadMs),
    cold: fmtMs(r.coldMs),
    warm: fmtMs(r.warmMs),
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
    bar("S_floor · vault_free", vault, vmax, vault >= floor ? "mint" : "danger", { at: floor, label: `floor_reserve ${floor}` }),
    bar("floor_reserve", floor, vmax, "dim"),
    bar("S_ext · mail_gas_escrow", escrow, Math.max(vmax, escrow), "violet"),
    bar("epoch_spent / max_epoch_spend", spent, Math.max(cap, 1), spent <= cap ? "mint" : "danger"),
    kvGrid(s, ["epoch", "episode_seq", "slot", "pending_mails", "self_wakeup_pending", "lifecycle", "substrate", "agent_treasury", "tree_root_hex", "floor_leaf_hex", "extension_root_hex"]) ?? h("span"));
}

let lab: ProtocolLab | undefined;

/** The page CSP allows only `'self'` stylesheets, so the lab's CSS arrives as a <link>. */
function ensureLabStylesheet(): void {
  if (document.getElementById("lab-stylesheet")) return;
  document.head.append(h("link", { id: "lab-stylesheet", rel: "stylesheet", href: labCssUrl }));
}

/** Builds the workbench on first use and opens it. */
export function openProtocolLab(api: DreggFiApi): void {
  ensureLabStylesheet();
  lab ??= new ProtocolLab(api);
  lab.open();
}

/** Opens or closes the workbench. */
export function toggleProtocolLab(api: DreggFiApi): void {
  ensureLabStylesheet();
  lab ??= new ProtocolLab(api);
  lab.toggle();
}
