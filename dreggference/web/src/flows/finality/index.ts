import { base64ToBytes } from "../../encoding";
import { committeeMap } from "./positions";
import { captures, reading, type Anchor, type Capture, type Check } from "./checks";

function verifier() {
  if (!window.DREGG_FILES) return new Worker(new URL("./check.worker.ts", import.meta.url), { type: "module" });
  const source = window.DREGG_FILES["finality/check.worker.js"];
  if (!source) throw Error("Missing offline verifier");
  const url = URL.createObjectURL(new Blob([base64ToBytes(source).slice()], { type: "text/javascript" }));
  try { return new Worker(url); } finally { URL.revokeObjectURL(url); }
}

async function asset(name: string, signal: AbortSignal) {
  const packed = window.DREGG_FILES?.[name];
  if (packed) return base64ToBytes(packed).slice().buffer;
  if (window.DREGG_FILES) throw Error("This offline copy is missing " + name);
  const response = await fetch("/" + name, { signal, credentials: "omit" });
  if (!response.ok) throw Error("Could not load " + name);
  return response.arrayBuffer();
}

function save(name: string, bytes: BlobPart, mime = "application/octet-stream") {
  const url = URL.createObjectURL(new Blob([bytes], { type: mime }));
  const link = document.createElement("a");
  link.href = url;
  link.download = name;
  link.click();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
}

function inspect(panel: HTMLElement, title: string, fields: [string, string][]) {
  const box = document.createElement("details");
  const heading = document.createElement("summary");
  heading.textContent = title;
  box.append(heading);
  for (const [label, value] of fields) {
    const caption = document.createElement("small");
    caption.textContent = label;
    const data = document.createElement("code");
    data.textContent = value;
    box.append(caption, data);
  }
  panel.append(box);
}

export function mountFinality(root: HTMLElement, run: string, signal?: AbortSignal, requested?: string) {
  root.innerHTML = `<div class="fn-check">
    <label>Evidence capture
      <select>${Object.entries(captures).map(([key, c]) => `<option value="${key}">${c.title}</option>`).join("")}</select>
    </label>
    <h3></h3><p data-description></p>
    ${run ? "<small>This check uses a separate capture from the recorded events on this page.</small>" : ""}
    <fieldset data-anchor hidden><legend>Starting point you trust</legend>
      <label>Beacon root <input data-root spellcheck="false" autocomplete="off" pattern="(0x)?[0-9a-fA-F]{64}"></label>
      <label>Slot <input data-slot inputmode="numeric" autocomplete="off"></label>
      <label>Checked at (UTC) <input data-at spellcheck="false" autocomplete="off"></label>
      <button type="button" data-now>Now</button>
    </fieldset>
    <div class="fn-actions"><button type="button" class="primary" data-verify>Verify in browser</button>
      <button type="button" data-local>Open file…</button><input type="file" hidden></div>
    <output aria-live="polite"></output>
    <ol class="fn-path"></ol>
    <section class="fn-trust"><b>What you trust</b><p></p></section>
    <section data-details></section>
    <div class="fn-actions" data-downloads hidden>
      <button type="button" data-download>Save evidence</button>
      <button type="button" data-report>Save report</button>
    </div>
    <small>Checks run locally with Rust and Lean in WebAssembly and Noble for BLS signatures. Files stay in your browser. No funds move.</small>
  </div>`;
  const el = root.querySelector<HTMLElement>(".fn-check")!;
  const select = el.querySelector("select")!;
  const input = el.querySelector("input")!;
  const start = el.querySelector<HTMLButtonElement>("[data-verify]")!;
  const out = el.querySelector("output")!;
  const path = el.querySelector("ol")!;
  const details = el.querySelector<HTMLElement>("[data-details]")!;
  const downloads = el.querySelector<HTMLElement>("[data-downloads]")!;
  const determine = (): Capture => select.value as Capture;
  const fields = el.querySelector<HTMLFieldSetElement>("[data-anchor]")!;
  const rootInput = fields.querySelector<HTMLInputElement>("[data-root]")!;
  const slotInput = fields.querySelector<HTMLInputElement>("[data-slot]")!;
  const atInput = fields.querySelector<HTMLInputElement>("[data-at]")!;
  fields.querySelector<HTMLButtonElement>("[data-now]")!.onclick = () => { atInput.value = new Date().toISOString().slice(0, 19) + "Z"; };
  function anchor(): Anchor {
    const c = captures[determine()];
    if (!("anchor" in c)) throw Error("This capture has no starting point.");
    const beaconRoot = rootInput.value.trim().replace(/^0x/, "").toLowerCase();
    const slot = Number(slotInput.value.trim());
    const observedAt = Math.floor(Date.parse(atInput.value.trim()) / 1000);
    if (!/^[0-9a-f]{64}$/.test(beaconRoot)) throw Error("The beacon root must be 32 bytes of hex.");
    if (!Number.isSafeInteger(slot) || slot < 0) throw Error("The slot must be a whole number.");
    if (!Number.isSafeInteger(observedAt)) throw Error("The check time must be a UTC date such as 2026-12-17T08:54:51Z.");
    return { network: c.anchor.network, beaconRoot, slot, observedAt };
  }
  select.value = requested && Object.hasOwn(captures, requested) ? requested :
    run.startsWith("eth-") ? "bank" : run.endsWith("paid") ? "paid" : "sepolia";
  let active: AbortController | undefined;
  signal?.addEventListener("abort", () => active?.abort(), { once: true });

  function status(text: string, kind = "") {
    out.textContent = text;
    out.dataset.status = kind;
    el.setAttribute("aria-busy", String(kind === "checking"));
  }
  function steps(results?: string[]) {
    path.replaceChildren(...captures[determine()].steps.map((label, i) => {
      const row = document.createElement("li");
      const name = document.createElement("strong");
      name.textContent = label;
      row.append(name);
      if (results) {
        const note = document.createElement("span");
        note.textContent = results[i]!;
        row.append(note);
      }
      return row;
    }));
    path.dataset.done = String(!!results);
  }
  function prefill() {
    const c = captures[determine()];
    if (!("anchor" in c)) return;
    rootInput.value = c.anchor.beaconRoot;
    slotInput.value = String(c.anchor.slot);
    atInput.value = new Date(c.anchor.observedAt * 1000).toISOString().slice(0, 19) + "Z";
  }
  function reset() {
    active?.abort();
    const c = captures[determine()];
    el.querySelector("h3")!.textContent = c.chain;
    el.querySelector("[data-description]")!.textContent = c.summary;
    el.querySelector(".fn-trust p")!.textContent = c.scope;
    fields.hidden = !("anchor" in c);
    status("Ready to check the bundled capture or your own copy.");
    start.disabled = false;
    start.textContent = "Verify in browser";
    details.replaceChildren();
    downloads.hidden = true;
    el.querySelector<HTMLButtonElement>("[data-download]")!.onclick = null;
    el.querySelector<HTMLButtonElement>("[data-report]")!.onclick = null;
    steps();
  }
  async function check(file?: File) {
    reset();
    const current = new AbortController();
    active = current;
    const key = determine();
    const c = captures[key];
    start.disabled = true;
    status("Loading verifier…", "checking");
    try {
      const trusted = "anchor" in c ? anchor() : undefined;
      const { result, evidence } = await checkCapture(key, {
        anchor: trusted, file, signal: current.signal, onStep: text => status(text, "checking"),
      });
      if (current.signal.aborted) return;
      const view = reading(result);
      status(view.verdict, "ok");
      steps(view.steps);
      if ("updates" in result.report) committeeMap(details, result.report.updates);
      inspect(details, "Inspect trust inputs", view.anchors);
      inspect(details, "Inspect verified bytes", [...view.details, ["Evidence · SHA-256", result.digest], ["Verifier WASM · SHA-256", result.wasmDigest]]);
      const source = document.createElement("small");
      source.textContent = (file ? "Local file" : "Bundled capture") + " · " + result.bytes.toLocaleString("en-US") +
        " bytes · " + result.signatures + (result.signatures === 1 ? " aggregate signature" : " aggregate signatures");
      details.append(source);
      el.querySelector<HTMLButtonElement>("[data-download]")!.onclick = () => save(c.name, evidence);
      el.querySelector<HTMLButtonElement>("[data-report]")!.onclick = () =>
        save(key + "-verification.json", JSON.stringify({
          format: "dregg.finality/1", capture: key, scope: c.scope, source: file ? "local" : "bundled", ...result,
        }, null, 2), "application/json");
      downloads.hidden = false;
      start.disabled = false;
      start.textContent = "Verify bundled capture";
    } catch (e) {
      if (current.signal.aborted) return;
      status("Could not verify · " + (e instanceof Error ? e.message : "Unable to read the capture."), "error");
      start.disabled = false;
    } finally {
      current.abort();
    }
  }
  select.onchange = () => { prefill(); reset(); };
  start.onclick = () => void check();
  el.querySelector<HTMLButtonElement>("[data-local]")!.onclick = () => input.click();
  input.onchange = () => {
    const file = input.files?.[0];
    input.value = "";
    if (file) void check(file);
  };
  prefill();
  reset();
}

/** Run one finality check without a page. `anchor` (for an Ethereum
 * capture) defaults to the capture's own; `file` replaces the bundled
 * evidence. Rejects with the verifier's reason. */
export async function checkCapture(key: Capture, opts: {
  anchor?: Anchor | undefined; file?: File | undefined; signal?: AbortSignal | undefined;
  onStep?: ((text: string) => void) | undefined;
} = {}): Promise<{ result: Check; evidence: ArrayBuffer }> {
  const c = captures[key];
  const signal = opts.signal ?? new AbortController().signal;
  if (opts.file && opts.file.size > (c.mode === 2 ? 8 << 20 : 192 << 10)) throw Error("File is too large for this capture.");
  const [wasm, evidence] = await Promise.all([
    asset("dregg_finality.wasm", signal),
    opts.file ? opts.file.arrayBuffer() : asset("finality/" + c.name, signal),
  ]);
  const trusted = "anchor" in c ? opts.anchor ?? c.anchor : undefined;
  const input = trusted ? new TextEncoder().encode(JSON.stringify({
    anchor: trusted, evidence: JSON.parse(new TextDecoder("utf-8", { fatal: true }).decode(evidence)),
  })).buffer : evidence;
  const worker = verifier();
  return await new Promise((resolve, reject) => {
    const stop = (error?: Error, result?: Check) => {
      clearTimeout(timeout);
      worker.terminate();
      if (error) reject(error); else resolve({ result: result!, evidence });
    };
    const timeout = setTimeout(() => stop(Error("Verification timed out.")), 60_000);
    signal.addEventListener("abort", () => stop(Error("Verification stopped.")), { once: true });
    worker.onerror = () => stop(Error("Browser verifier unavailable."));
    worker.onmessage = ({ data }) => {
      if (data.step) return opts.onStep?.(data.step);
      if (data.error) return stop(Error(data.error));
      try {
        reading(data as Check);
        stop(undefined, data as Check);
      } catch { stop(Error("Unexpected verification report.")); }
    };
    worker.postMessage({ mode: c.mode, wasm, evidence: input }, [wasm]);
  });
}
