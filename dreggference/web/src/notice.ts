import "./notice.css";
import { startCheck, type VerifiedNotice } from "./notice-check";

const empty = "Choose a receipt and enter its SHA-256.";
const maxSize = (8 << 20) + 130;

export function mountNotice(root: HTMLElement): () => void {
  root.innerHTML = `
    <section class="notice" data-notice-state="idle" aria-labelledby="notice-title">
      <header class="ac-title">
        <div>
          <h1 id="notice-title">Check a receipt</h1>
          <p>Native market · Signed replay · Local D12 ledger</p>
        </div>
        <div><a href="${window.DREGG_FILES ? "#protocol" : "#activity"}">${window.DREGG_FILES ? "Workshop" : "Pool activity"}</a><a href="#buy">Compute</a></div>
      </header>
      <div class="ac-data">
        <div class="notice-main">
          <form class="ac-sheet" novalidate autocomplete="off">
            <h2>Verify on this device</h2>
            <p>Choose or drop the file here. Your receipt and fingerprint stay on this device. No wallet connection is required.</p>
            <label for="notice-file">Receipt file</label>
            <input id="notice-file" type="file" accept=".notice" required aria-describedby="notice-kind">
            <small id="notice-kind">Use a <code>.notice</code> export from the native buyer. Encrypted browser orders use a different receipt.</small>
            <label for="notice-pin">Expected SHA-256</label>
            <input id="notice-pin" type="text" required spellcheck="false" autocapitalize="none" autocomplete="off"
              placeholder="64 hexadecimal characters" aria-describedby="notice-trust">
            <small id="notice-trust">Get this fingerprint directly from the buyer through a separate trusted channel. A digest supplied with the file cannot establish its origin.</small>
            <div class="notice-controls">
              <button id="notice-check" type="submit">Verify receipt</button>
              <button id="notice-cancel" type="button" hidden>Cancel</button>
              <button id="notice-clear" type="button">Clear</button>
            </div>
            <progress hidden aria-label="Checking receipt"></progress>
            <p id="notice-status" role="status" aria-atomic="true"></p>
          </form>
          <section id="notice-result" class="ac-sheet" aria-labelledby="notice-verified" hidden>
            <h2 id="notice-verified">Transcript verified</h2>
            <div class="ac-metrics">
              <div><span>Reported payment</span><strong id="notice-amount"></strong></div>
              <div><span>Action</span><strong>Webhook</strong></div>
              <div><span>Receipt size</span><strong id="notice-bytes"></strong></div>
            </div>
            <p>The issuer signed a request to report this charge. Payment and delivery are not confirmed by this check.</p>
            <dl id="notice-detail"></dl>
          </section>
        </div>
        <aside class="ac-sheet">
          <h2>What the check covers</h2>
          <ol>
            <li><strong>File and issuer</strong>Match the buyer’s fingerprint and verify the local issuer’s signature on the three-step transcript.</li>
            <li><strong>Private fields</strong>Check the proof linking redacted JSON fields to their signed commitments.</li>
            <li><strong>Policy and request</strong>Apply the public policy, reconstruct the exact webhook request and check its binding to the suspended Bushel form.</li>
          </ol>
          <p>This check cannot establish webhook delivery, recompute the model, confirm chain finality or authorize spending.</p>
          <details>
            <summary>Export from market-node</summary>
            <p>After withdrawal, use the buyer’s original DREGG_BUYER_HEAD and DREGG_MARKET_ROOT. Enter the confirmed tick count and the funding pin you saved at purchase.</p>
            <code class="notice-command">DREGG_INFERENCE_PROFILE=signed-replay market-node export-notice ORDER CAPACITY PRICE TICKS FUNDED_PIN NEW_FILE.notice</code>
            <p>The file discloses the reported amount and identifiers. Share it privately. Send the SHA-256 printed by the command separately.</p>
          </details>
        </aside>
      </div>
    </section>`;

  const get = <T extends HTMLElement>(selector: string) => root.querySelector<T>(selector)!;
  const view = get(".notice");
  const form = get<HTMLFormElement>("form");
  const file = get<HTMLInputElement>("#notice-file");
  const pin = get<HTMLInputElement>("#notice-pin");
  const submit = get<HTMLButtonElement>("#notice-check");
  const cancel = get("#notice-cancel");
  const status = get("#notice-status");
  const result = get("#notice-result");
  const detail = get("#notice-detail");
  const amount = get("#notice-amount");
  const bytes = get("#notice-bytes");
  const progress = get("progress");
  let task: ReturnType<typeof startCheck> | undefined;
  let revision = 0;

  function state(next: "idle" | "busy" | "verified" | "error", message: string) {
    view.dataset.noticeState = next;
    submit.disabled = next === "busy";
    progress.hidden = cancel.hidden = next !== "busy";
    status.textContent = message;
    result.hidden = next !== "verified";
  }

  function invalidate() {
    revision++;
    task?.cancel();
    task = undefined;
    detail.replaceChildren();
    amount.textContent = bytes.textContent = "";
    file.removeAttribute("aria-invalid");
    pin.removeAttribute("aria-invalid");
    state("idle", !file.files?.length ? empty :
      !pin.value.trim() ? "Enter the buyer’s SHA-256." : "Ready to check.");
  }

  function display(check: VerifiedNotice) {
    amount.textContent = check.amount.toLocaleString() + " quote";
    bytes.textContent = check.bytes.toLocaleString() + " B";
    for (const [key, label, value] of [
      ["charge", "Charge reference", check.charge],
      ["recipient", "Recipient identifier", check.recipient],
      ["form", "Suspended form digest", check.form],
      ["sha", "File SHA-256", check.sha256],
    ] as const) {
      const term = document.createElement("dt");
      const entry = document.createElement("dd");
      term.textContent = label;
      entry.id = "notice-" + key;
      entry.textContent = value;
      detail.append(term, entry);
    }
    state("verified", "Transcript verified for " + amount.textContent + ". Payment and delivery are not confirmed by this check.");
  }

  function invalid(field: HTMLInputElement, message: string) {
    field.setAttribute("aria-invalid", "true");
    state("error", message);
    field.focus();
  }

  file.onchange = pin.oninput = invalidate;
  form.ondragover = event => {
    if (!event.dataTransfer?.types.includes("Files")) return;
    event.preventDefault();
    event.dataTransfer.dropEffect = "copy";
  };
  form.ondrop = event => {
    if (!event.dataTransfer?.types.includes("Files")) return;
    event.preventDefault();
    file.value = "";
    invalidate();
    if (event.dataTransfer.files.length !== 1) return invalid(file, "Drop one receipt file.");
    file.files = event.dataTransfer.files;
    invalidate();
    (pin.value ? submit : pin).focus();
  };
  get("#notice-clear").onclick = () => {
    form.reset();
    invalidate();
    file.focus();
  };
  cancel.onclick = () => {
    invalidate();
    status.textContent = "Check canceled.";
    submit.focus();
  };
  form.onsubmit = async event => {
    event.preventDefault();
    invalidate();
    const selected = file.files?.[0];
    if (!selected) return invalid(file, "Choose a .notice file.");
    if (selected.size <= 130 || selected.size > maxSize) {
      return invalid(file, "Unexpected receipt size. Choose an original market-node export.");
    }
    const expected = pin.value.trim().toLowerCase();
    if (!/^[a-f0-9]{64}$/.test(expected)) {
      return invalid(pin, "Enter the buyer’s SHA-256 as 64 hexadecimal characters.");
    }
    const current = revision;
    state("busy", "Reading receipt…");
    try {
      task = startCheck(selected, expected, message => {
        if (current === revision) status.textContent = message;
      });
      const checked = await task.result;
      if (current === revision) display(checked);
    } catch (e) {
      if (current === revision) state("error", e instanceof Error ? e.message : "Receipt could not be verified.");
    } finally {
      if (current === revision) task = undefined;
    }
  };
  invalidate();
  return () => {
    invalidate();
    form.reset();
    root.replaceChildren();
  };
}
