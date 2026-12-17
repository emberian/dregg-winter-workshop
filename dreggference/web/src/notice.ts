import "./notice.css";
import { badge, claims, h } from "./bench";
import { startCheck, type VerifiedNotice } from "./notice-check";
import { mountR1Receipt } from "./flows/receipt-r1";
import { takeR1Handoff, type R1Handoff } from "./flows/receipt-handoff";

const empty = "Choose a receipt and enter its SHA-256.";
const maxSize = (8 << 20) + 130;

type Kind = "signed" | "r1";
const includedNotice = () => window.DREGG_FILES?.["included.notice"];
const includedPin = () => window.DREGG_FILES?.["included.sha256"];

export function mountNotice(root: HTMLElement): () => void {
  const kind = (id: string, name: string, note: string) =>
    h("button", { type: "button", id, class: "bn-key", "aria-controls": "receipt-reader" }, h("strong", {}, name), h("span", {}, note));
  root.replaceChildren(h("div", { class: "bn" }, h("section", { class: "receipt-hub" },
    h("header", { class: "bn-head" },
      h("div", {},
        h("h1", {}, "Check a receipt", badge("browser")),
        h("p", {}, "A receipt is a signed file describing a purchase. The check shows which of its statements the file proves and which rest on its signer's word.")),
      h("div", { class: "receipt-kinds", role: "group", "aria-label": "Receipt type" },
        kind("receipt-signed", "Market charge", "Signed replay · .notice"),
        kind("receipt-r1", "Native R1", "Encrypted inference · .json"))),
    h("div", { class: "receipt-drop", role: "status" }),
    h("div", { id: "receipt-reader" }),
    claims(
      ["Market charge: each redacted JSON field matches its signed commitment. The file carries a proof of this; the DSIG verifier checks it here."],
      ["Market charge: the file's SHA-256, the issuer's signature on the three-step transcript, the public policy, and the exact webhook request bound to the suspended Bushel form.",
        "Native R1: the Ed25519 signature over model, delivery commitment and accounting, and the vouchers against the Lean-generated R1 schedule."],
      ["The issuer's word for payment and amounts. Get the buyer's SHA-256 or the issuer key from a separate channel.",
        "Neither check establishes webhook delivery, the model's computation, chain finality or permission to spend."]),
    h("nav", { class: "bn-deeper" },
      h("a", { href: "#protocol/inference/full" }, "A recorded purchase", h("small", {}, "Where a receipt comes from")),
      h("a", { href: "#buy/native" }, "Compute on your machine", h("small", {}, "Make a Native R1 receipt")),
      h("a", { href: "#proofs" }, "Every proof artifact", h("small", {}, "The Proofs gallery"))))));
  const hub = root.querySelector<HTMLElement>(".receipt-hub")!;
  const reader = hub.querySelector<HTMLElement>("#receipt-reader")!;
  const drop = hub.querySelector<HTMLElement>(".receipt-drop")!;
  const signed = hub.querySelector<HTMLButtonElement>("#receipt-signed")!;
  const r1 = hub.querySelector<HTMLButtonElement>("#receipt-r1")!;
  let close: (() => void) | undefined;
  let selected: Kind | undefined;
  function choose(kind: Kind, file?: File, handoff?: R1Handoff) {
    if (selected === kind && !file) return;
    close?.();
    drop.textContent = "";
    if (file && selected !== kind) drop.textContent = kind === "r1" ? "Opened in the Native R1 reader." : "Opened in the signed replay reader.";
    reader.replaceChildren();
    selected = kind;
    signed.setAttribute("aria-pressed", String(kind === "signed"));
    r1.setAttribute("aria-pressed", String(kind === "r1"));
    close = kind === "r1"
      ? mountR1Receipt(reader, handoff, file, notice => choose("signed", notice))
      : mountSigned(reader, file, json => choose("r1", json));
  }
  signed.onclick = () => choose("signed");
  r1.onclick = () => choose("r1");
  hub.ondragover = event => {
    if (!event.dataTransfer?.types.includes("Files")) return;
    event.preventDefault();
    event.dataTransfer.dropEffect = "copy";
    hub.classList.add("dragging");
  };
  hub.ondragleave = event => {
    if (!(event.relatedTarget instanceof Node) || !hub.contains(event.relatedTarget)) hub.classList.remove("dragging");
  };
  hub.ondrop = event => {
    hub.classList.remove("dragging");
    if (!event.dataTransfer?.types.includes("Files")) return;
    event.preventDefault();
    const items = event.dataTransfer.files;
    const item = items[0];
    if (!item || items.length !== 1 || !/\.(json|notice)$/i.test(item.name)) {
      drop.textContent = "Drop one .notice or Native R1 .json receipt.";
      return;
    }
    choose(/\.json$/i.test(item.name) ? "r1" : "signed", item);
  };
  const current = takeR1Handoff();
  choose(current ? "r1" : "signed", undefined, current);
  return () => {
    close?.();
    root.replaceChildren();
  };
}

function mountSigned(root: HTMLElement, dropped: File | undefined, onR1: (file: File) => void) {
  const attached = includedNotice() && includedPin();
  root.innerHTML = `
    <section class="notice" data-notice-state="idle" aria-label="Signed replay receipt">
      <div class="rc-data">
        <div class="notice-main">
          <form class="rc-sheet" novalidate autocomplete="off">
            <div id="notice-included" ${attached && !dropped ? "" : "hidden"}>
              <div class="receipt-caption">PRIVATE COPY · MARKET RECEIPT</div>
              <h2>Check the included purchase</h2>
              <p>Verify the signed transcript on this device. The receipt and fingerprint came together, so the sender’s identity is unconfirmed.</p>
            </div>
            <div id="notice-own" ${attached && !dropped ? "hidden" : ""}>
              <h2>Check a market charge</h2>
              <p>Choose the .notice file or drop it on the page, then paste the buyer’s SHA-256.</p>
              <label for="notice-file">Receipt file</label>
              <input id="notice-file" type="file" accept=".notice,.json" required aria-describedby="notice-kind">
              <small id="notice-kind">Exported by market-node after a local D12 withdrawal.</small>
              <label for="notice-pin">Expected SHA-256</label>
              <input id="notice-pin" type="text" required spellcheck="false" autocapitalize="none" autocomplete="off"
                placeholder="Paste the fingerprint or export record" aria-describedby="notice-trust">
              <small id="notice-trust">64 hex characters or the buyer’s export JSON, obtained apart from the file.</small>
              <button type="button" class="bn-key" id="notice-use-included" ${attached ? "" : "hidden"}>Use included receipt</button>
            </div>
            <div class="notice-controls">
              <button id="notice-check" class="bn-key" data-kind="primary" type="submit">Verify receipt</button>
              <button id="notice-other" class="bn-key" type="button" hidden>Choose another receipt</button>
              <button id="notice-cancel" class="bn-key" type="button" hidden>Cancel</button>
              <button id="notice-clear" class="bn-key" data-kind="quiet" type="button">Clear</button>
            </div>
            <progress hidden aria-label="Checking receipt"></progress>
            <p id="notice-status" role="status" aria-atomic="true"></p>
          </form>
          <section id="notice-result" class="rc-sheet" aria-labelledby="notice-verified" hidden>
            <h2 id="notice-verified">Transcript verified</h2>
            <div class="bn-plates">
              <div class="bn-plate"><span>Reported payment</span><strong id="notice-amount"></strong></div>
              <div class="bn-plate"><span>Action</span><strong>Webhook</strong></div>
              <div class="bn-plate"><span>Receipt size</span><strong id="notice-bytes"></strong></div>
            </div>
            <p>The issuer signed a request to report this charge. No webhook was sent by this check.</p>
            <section class="proof-steps" aria-label="Verified transcript">
              <div><b>1</b><span>Private record</span><strong id="notice-redactions"></strong></div>
              <div><b>2</b><span>Policy ceiling</span><strong id="notice-ceiling"></strong></div>
              <div><b>3</b><span>Webhook request</span><strong>Exact match</strong></div>
            </section>
            <details><summary>Proof and identifiers</summary><dl id="notice-detail"></dl></details>
          </section>
        </div>
        <aside class="rc-sheet">
          <h2>What runs</h2>
          <ol>
            <li><strong>File and issuer</strong>SHA-256 and the issuer’s signature on the transcript.</li>
            <li><strong>Private fields</strong>The proof linking redacted fields to their commitments.</li>
            <li><strong>Policy and request</strong>The policy, and the webhook request bound to the Bushel form.</li>
          </ol>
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
    get("#notice-clear").hidden = !included.hidden;
    get("#notice-other").hidden = included.hidden;
    progress.hidden = cancel.hidden = next !== "busy";
    status.textContent = message;
    result.hidden = next !== "verified";
  }

  function invalidate() {
    revision++;
    task?.cancel();
    task = undefined;
    detail.replaceChildren();
    detail.closest("details")!.open = false;
    for (const id of ["#notice-redactions", "#notice-ceiling"]) get(id).textContent = "";
    amount.textContent = bytes.textContent = "";
    file.removeAttribute("aria-invalid");
    pin.removeAttribute("aria-invalid");
    state("idle", !file.files?.length ? empty :
      !pin.value.trim() ? "Enter the buyer’s SHA-256." : "Ready to check.");
  }

  function display(check: VerifiedNotice, elapsed: number) {
    amount.textContent = check.amount.toLocaleString() + " quote";
    bytes.textContent = check.bytes.toLocaleString() + " B";
    get("#notice-redactions").textContent = check.redacted + (check.redacted === 1 ? " redaction" : " redactions");
    get("#notice-ceiling").textContent = check.policyLimit.toLocaleString() + " quote";
    for (const [key, label, value] of [
      ["proof-bytes", "JSON proof size", check.proofBytes.toLocaleString() + " B"],
      ["call", "Call identifier", check.callId],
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
    state("verified", "Transcript verified in " + (elapsed / 1000).toFixed(2) + " s for " + amount.textContent + ". Payment and delivery are not confirmed by this check." +
      (included.hidden ? "" : " The receipt and fingerprint were bundled together. Sender identity is unconfirmed."));
  }

  function invalid(field: HTMLInputElement, message: string) {
    field.setAttribute("aria-invalid", "true");
    state("error", message);
    field.focus();
  }

  const included = get("#notice-included");
  const own = get("#notice-own");
  const selectSource = (useAttached: boolean) => {
    included.hidden = !useAttached;
    own.hidden = useAttached;
    form.reset();
    invalidate();
    if (useAttached) {
      status.textContent = "Ready to verify the included receipt on this device.";
      submit.focus();
    } else {
      file.focus();
    }
  };
  get("#notice-other").onclick = () => selectSource(false);
  get("#notice-use-included").onclick = () => selectSource(true);
  file.onchange = () => {
    const selected = file.files?.[0];
    if (selected && /\.json$/i.test(selected.name)) { onR1(selected); return; }
    invalidate();
  };
  pin.oninput = () => {
    const raw = pin.value.trim();
    if (raw.startsWith("{") && raw.length < 4096) {
      try {
        const value: unknown = JSON.parse(raw);
        if (value && typeof value === "object" && "sha256" in value &&
          typeof value.sha256 === "string" && /^[a-f0-9]{64}$/i.test(value.sha256)) {
          pin.value = value.sha256;
        }
      } catch { /* An incomplete paste can be edited. */ }
    }
    invalidate();
  };
  get("#notice-clear").onclick = () => selectSource(false);
  cancel.onclick = () => {
    invalidate();
    status.textContent = "Check canceled.";
    submit.focus();
  };
  form.onsubmit = async event => {
    event.preventDefault();
    invalidate();
    const bundled = !included.hidden;
    let selected = file.files?.[0];
    if (bundled) {
      const data = includedNotice();
      if (!data || data.length > 4 * Math.ceil(maxSize / 3)) {
        return state("error", "The included receipt is unavailable.");
      }
      try {
        const bytes = Uint8Array.from(atob(data), c => c.charCodeAt(0));
        selected = new File([bytes], "included.notice");
      } catch { return state("error", "The included receipt could not be read."); }
    }
    if (!selected) return invalid(file, "Choose a .notice file.");
    if (selected.size <= 130 || selected.size > maxSize) {
      return state("error", "Unexpected size. Choose an original market-node export.");
    }
    const expected = bundled ? includedPin() || "" : pin.value.trim().toLowerCase();
    if (!/^[a-f0-9]{64}$/.test(expected)) {
      if (bundled) return state("error", "The included fingerprint is unavailable.");
      return invalid(pin, "Enter the buyer’s SHA-256 as 64 hexadecimal characters.");
    }
    const current = revision;
    const started = performance.now();
    state("busy", "Reading receipt…");
    try {
      task = startCheck(selected, expected, message => {
        if (current === revision) status.textContent = message;
      });
      const checked = await task.result;
      if (current === revision) display(checked, performance.now() - started);
    } catch (e) {
      if (current === revision) state("error", e instanceof Error ? e.message : "Receipt could not be verified.");
    } finally {
      if (current === revision) task = undefined;
    }
  };
  invalidate();
  if (dropped) {
    const transfer = new DataTransfer();
    transfer.items.add(dropped);
    file.files = transfer.files;
    invalidate();
    pin.focus();
  } else if (attached) {
    status.textContent = "Ready to verify the included receipt on this device.";
  }
  return () => {
    invalidate();
    form.reset();
    root.replaceChildren();
  };
}
