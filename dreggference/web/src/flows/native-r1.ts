import "../native-r1.css";
import { r1Rows } from "./native-r1-plan";
import { checkDelivery, settlementSummary, verifyReceipt, type Delivery, type Envelope, type Receipt } from "./native-r1-receipt";
import { exampleKey } from "./native-r1-pin";
import { openR1InVerify, type R1Handoff } from "./receipt-handoff";
import example from "./native-r1-example.json";

const docs = "https://github.com/emberian/dregg-winter-workshop/blob/main/docs/notes/";
const primary = r1Rows.filter(row => row.ticks === 5);
const { price, ticks } = primary[0]!;
const size = primary[1]!.first;
const hold = ticks * price;
const cost = primary.length * price;
const limit = 8192;
const launch = '"${MARKET_NODE:-market-node}" fi-r1 dreggference/web/dist "$HOME/.dregg-r1-order"';

type Source = R1Handoff["source"];
type Order = {
  phase: "ready" | "running" | "recoverable" | "complete" | "refunded";
  groups: number;
  peer: boolean;
  error?: string;
  receipt?: Envelope;
  result?: Delivery;
  opening?: string;
};

function localHost() {
  if (location.hostname !== "127.0.0.1" || window !== window.top) return;
  const key = document.querySelector<HTMLMetaElement>('meta[name="dregg-r1"]')?.content;
  const session = document.querySelector<HTMLMetaElement>('meta[name="dregg-r1-session"]')?.content;
  if (key && session && /^[0-9a-f]{64}$/.test(key) && /^[0-9a-f]{64}$/.test(session)) {
    return { key, session };
  }
}

function launcher() {
  return `<section class="cp-panel cp-body r1-launch">
    <div class="cp-line">
      <h2>Run your own order</h2>
      <a href="${docs}compute-log.md" target="_blank" rel="noreferrer">Setup guide ↗</a>
    </div>
    <p>From a <a href="${docs}native-r1.md" target="_blank" rel="noreferrer">configured workshop checkout ↗</a>
      with the web build, model and Vulkan worker, start the Rust buyer. Open the URL it prints on that host.
      <b>Keep the URL private.</b> It grants access to the order.</p>
    <div class="cp-snippet">
      <pre data-command>${launch}</pre>
      <button type="button" data-copy="buy">Copy command</button>
      <span role="status"></span>
    </div>
    <p>For local Everyday80 workshop workers, prefix the command with <code>DREGG_R1_RETAIN=1</code>
      to keep earnings in the shielded pool for later spending. By default, workers withdraw at close.</p>
    <p>Use the same private directory to reopen this order and a new directory for another purchase. Prompt and output stay on the buyer’s host.
      Bring back only the signed receipt.</p>
  </section>`;
}

function buyer() {
  return `<div data-r1-local hidden>
    <form autocomplete="off" hidden>
      <div class="cp-line">
        <label for="r1-prompt">Private prompt</label>
        <select id="r1-format" aria-label="Prompt format">
          <option value="text">UTF-8 text</option>
          <option value="ids">JSON token IDs</option>
        </select>
      </div>
      <textarea id="r1-prompt" rows="3" required spellcheck="false" autocorrect="off" autocapitalize="off"
        aria-describedby="r1-help"></textarea>
      <p id="r1-help">1–256 tokens · Up to 16 KiB. Your local buyer selects the first token and uses
        encrypted projections for the next. The worker sees request sizes and timing.</p>
      <button class="primary" data-r1-buy>Reserve ${hold} units and run</button>
    </form>
    <button type="button" data-r1-reopen hidden>Reopen this order</button>
    <section data-r1-result hidden>
      <div class="cp-line"><h2>Local output</h2><code></code></div>
      <pre dir="auto"></pre>
      <p>The order directory holds the exact result. The receipt excludes your prompt and output. Start a new host with a fresh directory for another order.</p>
    </section>
  </div>`;
}

function importer() {
  return `<form data-r1-importer hidden autocomplete="off">
    <label for="r1-envelope">Signed receipt JSON</label>
    <p>Choose a file or paste the exported receipt. Checks run in this tab.
      Keep <code>complete.json</code>, logs and private order files off this page.</p>
    <textarea id="r1-envelope" rows="3" spellcheck="false" autocapitalize="off" autocorrect="off"></textarea>
    <input id="r1-file" type="file" aria-label="Open receipt file" accept=".json,application/json">
    <label for="r1-pin">Issuer public key <span>· Optional</span></label>
    <input id="r1-pin" type="text" placeholder="64 hexadecimal characters" spellcheck="false"
      autocapitalize="off" autocorrect="off" aria-describedby="r1-pin-help">
    <p id="r1-pin-help">Use a key obtained separately from the issuer. Without it, anyone can sign their own report.</p>
    <button class="primary" data-r1-verify>Check receipt</button>
  </form>`;
}

function view(local: boolean) {
  return `<header class="cp-head">
    <div><h1>Inference on your machine</h1>
      <p>Native R1 · Ternary Bonsai 2B. The Rust buyer, the model and a Vulkan worker run on a host you control, and the
        order settles on that host's local ledger with workshop test funds, not on Devnet or Sepolia. This page reads
        and checks the signed receipt the order produces.</p>
      ${local ? "<p><b>Keep this URL private.</b> It grants access to your order.</p>" : ""}
    </div>
  </header>
  <div class="cp-grid">
    <section class="cp-panel" aria-label="Order and receipt">
      <div class="cp-tabs" role="group" aria-label="Order source">
        ${local ? '<button type="button" data-r1-local-tab>My order</button>' : ""}
        <button type="button" data-r1-example>Example receipt</button>
        <button type="button" data-r1-import>Open receipt</button>
      </div>
      <div class="cp-body">
        <div class="cp-market" role="status">
          <strong data-state data-r1-phase></strong>
          <span data-r1-source></span>
        </div>
        <p data-r1-error role="alert"></p>
        <button type="button" data-r1-retry hidden>Check order status</button>
        ${local ? buyer() : ""}
        ${importer()}
        <div data-r1-work hidden>
          <div class="cp-line"><h2></h2><span></span></div>
          <figure>
            <div class="r1-strip"></div>
            <figcaption></figcaption>
          </figure>
          <p data-r1-explanation></p>
        </div>
        <div data-r1-proof hidden>
          <div class="cp-line">
            <h2>Receipt checks</h2>
            <div class="cp-row">
              <button type="button" data-r1-handoff>Check this receipt</button>
              <button type="button" data-r1-copy>Copy JSON</button>
              <button type="button" data-r1-download>Download receipt</button>
            </div>
          </div>
          <p role="status"></p>
          <p data-r1-trust></p>
          <details>
            <summary>Issuer and model</summary>
            <dl><dt>Issuer public key</dt><dd data-r1-key></dd>
              <dt>Model SHA-256</dt><dd data-r1-model></dd>
              <dt>Order commitment</dt><dd data-r1-commitment></dd></dl>
          </details>
        </div>
      </div>
    </section>
    <aside class="cp-panel cp-terms">
      <div class="cp-line"><h2></h2><code>Test units</code></div>
      <p></p>
      <dl></dl>
      <p data-r1-basis></p>
      <div class="cp-links">
        ${"DREGG_FILES" in window ? "" : '<a href="#lab/roles/projection">Try one projection</a>'}
        <a href="#protocol/inference/full">Follow a purchase</a>
        <a href="#verify">Check a signed replay notice</a>
      </div>
    </aside>
    ${local ? "" : launcher()}
  </div>`;
}

// The receipt accounts for vouchers. Each mark denotes one projection in
// the corresponding scheduled group, never an individual browser check.
function work(panel: HTMLElement, receipt?: Receipt, confirmed = 0) {
  const rows = receipt ? receipt.legs.flatMap(leg =>
    r1Rows.filter(row => row.ticks === leg.capacity && row.tick <= leg.ticks)
      .map(row => ({ ...row, worker: leg.worker }))) : [];
  const count = receipt ? rows.length : confirmed;
  panel.hidden = false;
  panel.querySelector("h2")!.textContent = receipt
    ? receipt.status === "settled" ? "One paid token" : "No paid groups"
    : "Encrypted projections";
  panel.querySelector(".cp-line span")!.textContent =
    `${count} / ${primary.length} groups ${receipt ? "paid" : "confirmed"}`;
  panel.querySelector(".r1-strip")!.innerHTML = primary.map(({ first }, i) => {
    const row = rows[i];
    const voucher = row ? `Worker ${row.worker}, cumulative voucher ${row.earned} units` :
      i < count ? "confirmed" : receipt ? "unpaid" : "unconfirmed";
    return `<div class="${i < count ? "r1-filled" : ""}" role="img"
      aria-label="Projections ${first + 1} to ${first + size}, ${voucher}">
      <span>${first + 1}–${first + size}</span>
      <div>${"<i></i>".repeat(size)}</div>
      <b>${row ? row.earned + " units" : i < count ? "Confirmed" : "—"}</b>
      ${row ? `<small>Worker ${row.worker}</small>` : ""}
    </div>`;
  }).join("");
  panel.querySelector("figcaption")!.textContent = rows.length
    ? "Cumulative vouchers · Each group adds 2 units. Only the last voucher per channel is paid."
    : "One mark per projection · 24 projections per voucher";
  panel.querySelector("[data-r1-explanation]")!.textContent = !receipt
    ? "The buyer checks each group before releasing its voucher. A final receipt records settlement."
    : rows.length
      ? "The buyer selects the first token locally. The next token uses 96 encrypted projections, checked in groups of 24."
      : "The reservation expired without a paid voucher. The buyer recovered the full hold.";
}

function terms(panel: HTMLElement, receipt?: Receipt) {
  const item = (label: string, amount: string | number, total = false) =>
    `<div${total ? ' class="cp-total"' : ""}><dt>${label}</dt><dd${total ? " data-r1-total" : ""}>${amount}</dd></div>`;
  panel.querySelector("h2")!.textContent = receipt ? "D12 settlement" : "D12 terms";
  panel.querySelector("p")!.textContent = receipt
    ? `Local ledger · ${receipt.transport === "peer" ? "Peer" : "Local"} worker · ${receipt.profile}`
    : "One paid token on the local ledger. This pilot uses test funds only.";
  const list = panel.querySelector("dl")!;
  const note = panel.querySelector("[data-r1-basis]")!;
  if (!receipt) {
    list.innerHTML = item("Initial hold", hold) + item("Per group", `${price} × ${primary.length}`)
      + item("Returned with one worker", hold - cost) + item("Full order cost", `${cost} units`, true);
    note.textContent = "A replacement worker can require a separate hold for the remaining groups. No public chain or wallet is involved.";
    return;
  }
  const paid = receipt.legs.reduce((sum, leg) => sum + leg.paid, 0);
  const split = receipt.legs.length > 1;
  list.innerHTML = item("Buyer at start", receipt.remaining + paid) +
    receipt.legs.map((leg, i) =>
      item(i ? "Replacement hold" : "Initial hold", leg.capacity * price) +
      item(`Worker ${leg.worker} ${receipt.settlement ? "retained" : "paid"}`, leg.paid) + item("Returned to buyer", leg.refund)).join("") +
    item("Buyer at close", receipt.remaining) + item("Total paid", `${paid} units`, true);
  note.textContent = (split ? "Each worker has a separate hold. " : "") +
    settlementSummary(receipt) + " No public chain transaction took place.";
}

const bytes = (value: string) => new TextEncoder().encode(value).byteLength;

function requestBody(text: string, format: string) {
  if (!text || bytes(text) > 16384) throw Error("Enter a prompt of up to 16 KiB.");
  if (format === "text") return { prompt: text };
  let ids: unknown;
  try { ids = JSON.parse(text); } catch { throw Error("Enter a JSON array of token IDs."); }
  if (!Array.isArray(ids) || ids.length < 1 || ids.length > 256 ||
      !ids.every(id => Number.isSafeInteger(id) && id >= 0 && id <= 0xffffffff) ||
      JSON.stringify(ids) !== text.replace(/[ \t\r\n]/g, "")) {
    throw Error("Enter 1–256 non-negative integer token IDs in a JSON array.");
  }
  return { ids };
}

async function copy(content: string, status: HTMLElement) {
  try {
    await navigator.clipboard.writeText(content);
    status.textContent = "Copied.";
  } catch {
    status.textContent = "Clipboard unavailable. Select the command or download the receipt.";
  }
}

export function mountNativeR1(root: HTMLElement) {
  const host = localHost();
  root.classList.add("compute", "native-r1");
  root.innerHTML = view(!!host);
  const get = <T extends HTMLElement = HTMLElement>(selector: string) => root.querySelector<T>(selector)!;
  const phase = get("[data-r1-phase]");
  const source = get("[data-r1-source]");
  const error = get("[data-r1-error]");
  const retry = get("[data-r1-retry]");
  const proof = get("[data-r1-proof]");
  const chart = get("[data-r1-work]");
  const aside = get("aside");
  const importer = get<HTMLFormElement>("[data-r1-importer]");
  const pasted = get<HTMLTextAreaElement>("#r1-envelope");
  const file = get<HTMLInputElement>("#r1-file");
  const pin = get<HTMLInputElement>("#r1-pin");
  const local = root.querySelector<HTMLElement>("[data-r1-local]");
  const result = get("[data-r1-result]");
  const form = get<HTMLFormElement>("[data-r1-local] form");
  const reopen = get("[data-r1-reopen]");
  const prompt = get<HTMLTextAreaElement>("#r1-prompt");
  let selected: Source = host ? "local" : "example";
  let version = 0;
  let timer: number | undefined;
  let json = "";
  let verified: R1Handoff | undefined;

  function reset(title: string, state = "") {
    ++version;
    window.clearTimeout(timer);
    phase.dataset.state = state;
    phase.textContent = title;
    source.textContent = error.textContent = json = "";
    verified = undefined;
    retry.hidden = chart.hidden = proof.hidden = true;
    get("[data-r1-proof] [role=status]").textContent = "";
    if (local) {
      form.hidden = result.hidden = reopen.hidden = true;
      get("[data-r1-result] pre").textContent = get("[data-r1-result] code").textContent = "";
    }
    terms(aside);
    return version;
  }

  function failed(id: number, cause: unknown) {
    if (id !== version) return;
    reset(selected === "local" ? "Order status unknown" : "Receipt rejected", "mismatch");
    error.textContent = cause instanceof Error ? cause.message : "Unable to check this order.";
    retry.hidden = selected !== "local";
  }

  async function check(id: number, value: unknown, expected?: string, order?: Order) {
    const receipt = await verifyReceipt(value, expected);
    if (order) await checkDelivery(receipt, order.opening, order.result);
    if (id !== version) return;
    if (order && ((receipt.status === "settled" ? "complete" : "refunded") !== order.phase ||
        (receipt.transport === "peer") !== order.peer)) throw Error("Receipt and local order disagree.");
    const envelope = value as Envelope;
    verified = { envelope, source: selected, ...(expected === undefined ? {} : { expected }) };
    json = JSON.stringify(envelope, null, 2) + "\n";
    phase.textContent = receipt.status === "settled"
      ? expected ? "Settled" : "Reported settlement"
      : expected ? "Refunded" : "Reported refund";
    phase.dataset.state = expected ? "ready" : "busy";
    source.textContent = selected === "example" ? "Recorded order · Pinned example key" :
      selected === "local" ? "Local order · Host key matched" :
      expected ? "Imported receipt · Issuer key matched" : "Imported receipt · Self-supplied key";
    work(chart, receipt);
    terms(aside, receipt);
    get("[data-r1-key]").textContent = envelope.public_key;
    get("[data-r1-model]").textContent = receipt.model_sha256;
    get("[data-r1-commitment]").textContent = receipt.commitment;
    get("[data-r1-trust]").textContent =
      (expected ? "" : "The signer’s identity is unknown. ") +
      "The Ed25519 signature is valid. The amounts match the Lean-generated payment schedule. " +
      (order?.result ? "Your token IDs and exact output bytes match the signed commitment. " : "") +
      "These checks cannot prove the inference or ledger finality.";
    proof.hidden = false;
    if (order?.phase === "complete" && order.result) {
      get("[data-r1-result] code").textContent = "Token IDs · " + order.result.tokens.join(", ");
      get("[data-r1-result] pre").textContent = order.result.text ?? "Partial UTF-8 sequence. See the exact bytes in complete.json.";
      result.hidden = false;
    }
  }

  async function readReceipt() {
    const id = reset("Checking receipt…", "busy");
    const input = file.files?.[0];
    const issuer = pin.value.trim().toLowerCase();
    try {
      if (issuer && !/^[0-9a-f]{64}$/.test(issuer)) throw Error("The issuer key must contain 64 hexadecimal characters.");
      if (input ? input.size > limit : pasted.value.length > limit || bytes(pasted.value) > limit) {
        throw Error("Receipt exceeds 8 KiB.");
      }
      const text = input ? await input.text() : pasted.value;
      let value: unknown;
      try { value = JSON.parse(text); } catch { throw Error("Choose a receipt file or paste valid JSON."); }
      await check(id, value, issuer || undefined);
    } catch (cause) { failed(id, cause); }
  }

  async function sync(action: "status" | "buy" | "reopen" = "status", body: object = {}, polling = false) {
    const current = localHost();
    if (!host || current?.key !== host.key || current.session !== host.session || selected !== "local") return;
    // Keep the last confirmed groups visible between polls. Never replay a POST.
    const id = polling ? ++version : reset(action === "status" ? "Checking local order…" : "Contacting buyer…", "busy");
    try {
      const response = await fetch(location.origin + "/r1/" + action + (polling ? "?wait" : ""), {
        cache: "no-store", credentials: "omit", redirect: "error", mode: "same-origin",
        referrerPolicy: "same-origin", referrer: "",
        headers: { "Content-Type": "application/json", "X-Dregg-R1": host.session },
        ...(action === "status" ? {} : { method: "POST", body: JSON.stringify(body) }),
      });
      const order: Order = await response.json();
      if (id !== version) return;
      if (!response.ok) throw Error(order.error || "The local buyer could not read this order.");
      if (order.phase === "complete" || order.phase === "refunded") {
        prompt.value = "";
        await check(id, order.receipt, host.key, order);
        return;
      }
      const worker = order.peer ? "Pinned peer · Local D12" : "Local worker · Local D12";
      if (source.textContent !== worker) source.textContent = worker;
      if (order.phase === "ready") {
        error.textContent = order.error ?? "";
        phase.dataset.state = "ready";
        phase.textContent = "Ready for one order";
        chart.hidden = true;
        form.hidden = false;
        return;
      }
      if (!["running", "recoverable"].includes(order.phase) ||
          !Number.isInteger(order.groups) || order.groups < 0 || order.groups > primary.length) {
        throw Error("Unexpected response from the local buyer.");
      }
      prompt.value = "";
      work(chart, undefined, order.groups);
      if (order.phase === "running") {
        if (!polling) phase.textContent = "Order in progress";
        timer = window.setTimeout(() => void sync("status", {}, true), 50);
      } else {
        error.textContent = order.error ?? "";
        phase.textContent = "Saved order";
        reopen.hidden = false;
        source.textContent = "Reopen the original order to check delivery or recover a refund.";
      }
    } catch (cause) { failed(id, cause); }
  }

  function switchTo(next: Source) {
    selected = next;
    const tabs = { local: "[data-r1-local-tab]", example: "[data-r1-example]", import: "[data-r1-import]" };
    for (const [name, selector] of Object.entries(tabs)) {
      root.querySelector(selector)?.setAttribute("aria-pressed", String(name === next));
    }
    if (local) local.hidden = next !== "local";
    importer.hidden = next !== "import";
    if (next === "local") return void sync();
    if (next === "import") return void reset("Check a signed receipt");
    const id = reset("Checking example…", "busy");
    void check(id, example, exampleKey).catch(cause => failed(id, cause));
  }
  get("[data-r1-example]").onclick = () => switchTo("example");
  get("[data-r1-import]").onclick = () => switchTo("import");
  importer.onsubmit = event => { event.preventDefault(); void readReceipt(); };
  pasted.oninput = () => { file.value = ""; reset("Check a signed receipt"); };
  file.onchange = () => {
    if (!file.files?.length) return void reset("Check a signed receipt");
    pasted.value = "";
    void readReceipt();
  };
  pin.oninput = () => { reset("Check a signed receipt"); };
  get("[data-r1-handoff]").onclick = () => {
    if (verified && !proof.hidden) openR1InVerify(verified);
  };
  get("[data-r1-copy]").onclick = () => void copy(json, get("[data-r1-proof] [role=status]"));
  get("[data-r1-download]").onclick = () => {
    if (!json) return;
    const a = document.createElement("a");
    a.href = URL.createObjectURL(new Blob([json], { type: "application/json" }));
    a.download = "r1-receipt.json";
    a.click();
    window.setTimeout(() => URL.revokeObjectURL(a.href), 1000);
  };
  if (local) {
    get("[data-r1-local-tab]").onclick = () => switchTo("local");
    retry.onclick = () => void sync();
    reopen.onclick = () => void sync("reopen");
    form.onsubmit = event => {
      event.preventDefault();
      if (form.hidden) return;
      try {
        void sync("buy", requestBody(prompt.value, get<HTMLSelectElement>("#r1-format").value));
      } catch (cause) {
        error.textContent = cause instanceof Error ? cause.message : "Invalid prompt.";
        prompt.focus();
      }
    };
  } else {
    get("[data-copy=buy]").onclick = () => void copy(launch, get(".r1-launch [role=status]"));
  }
  switchTo(selected);
  return () => {
    ++version;
    window.clearTimeout(timer);
    root.replaceChildren();
    root.classList.remove("compute", "native-r1");
  };
}
