import { base64ToBytes } from "../../encoding";
import { committeeMap } from "./positions";
import { captures, reading, type Capture, type Check } from "./checks";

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
    <small>This check uses a separate capture from the recorded events on this page.</small>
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
  select.value = requested && Object.hasOwn(captures, requested) ? requested :
    run.startsWith("eth-") ? "bank" : run.endsWith("paid") ? "paid" : "mainnet";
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
  function reset() {
    active?.abort();
    const c = captures[determine()];
    el.querySelector("h3")!.textContent = c.chain;
    el.querySelector("[data-description]")!.textContent = c.summary;
    el.querySelector(".fn-trust p")!.textContent = c.scope;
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
    function fail(reason: string) {
      if (current.signal.aborted) return;
      status("Could not verify · " + reason, "error");
      start.disabled = false;
      current.abort();
    }
    try {
      if (file && file.size > (c.mode === 2 ? 8 << 20 : 192 << 10)) throw Error("File is too large for this capture.");
      const [wasm, evidence] = await Promise.all([
        asset("dregg_finality.wasm", current.signal),
        file ? file.arrayBuffer() : asset("finality/" + c.name, current.signal),
      ]);
      if (current.signal.aborted) return;
      const worker = verifier();
      const timeout = setTimeout(() => fail("Verification timed out."), 60_000);
      current.signal.addEventListener("abort", () => { clearTimeout(timeout); worker.terminate(); }, { once: true });
      worker.onerror = () => fail("Browser verifier unavailable.");
      worker.onmessage = ({data}) => {
        if (current.signal.aborted) return;
        if (data.step) return status(data.step, "checking");
        if (data.error) return fail(data.error);
        try {
          const result: Check = data;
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
          current.abort();
        } catch { fail("Unexpected verification report."); }
      };
      worker.postMessage({mode: c.mode, wasm, evidence}, [wasm]);
    } catch (e) {
      fail(e instanceof Error ? e.message : "Unable to read the capture.");
    }
  }
  select.onchange = reset;
  start.onclick = () => void check();
  el.querySelector<HTMLButtonElement>("[data-local]")!.onclick = () => input.click();
  input.onchange = () => {
    const file = input.files?.[0];
    input.value = "";
    if (file) void check(file);
  };
  reset();
}
