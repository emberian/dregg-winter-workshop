import { DreggFiApi } from "../api";
import {
  leaseTokens, offerCurrent, orderLimit, serviceSite as site, tokenPrice, watchWorker, type WorkerReport,
} from "../inference-offer";
import pins from "./service-pins.json";
import type { mountBuyer } from "../buyer/console";
import { mountEthService } from "../buyer/eth-service";

const repository = "https://github.com/emberian/dregg-winter-workshop";
const guide = repository + "/blob/main/docs/notes/buy-confidential.md";
const gguf = pins.model + "-PTQ1_0.gguf";
const weights =
  "https://huggingface.co/prism-ml/Ternary-Bonsai-2-2B-gguf/resolve/a6032a5089ac27e96be3a80c7b42d1ad0bd89887/" +
  gguf;
const link = (url: string, title: string) =>
  `<a href="${url}" target="_blank" rel="noopener noreferrer">${title}</a>`;
/** Who sees what in a purchase; `ledger` says what the paying chain shows. */
export const whoSees = (ledger: string) => "Your device runs Ternary Bonsai 2B and keeps the prompt and output; " +
  "a paid worker computes each large matrix product on encrypted inputs and sees their size, timing and payment; " +
  ledger + ".";
const utc = (ms: number) => new Date(ms).toISOString().slice(11, 19) + " UTC";

const checkout = `git clone ${repository}.git && cd dregg-winter-workshop`;
const workspace = `umask 077
export JOB="$HOME/.dregg-bonsai"
export PRIVATE_SKETCH_DIR="$JOB/sketches"
export DREGG_BONSAI_2B_GGUF="$JOB/${gguf}"`;
const activate = `export PATH="$PWD/target/debug:$PWD/target/debug/examples:$PATH" &&
command -v buy-confidential &&
command -v inference-tab &&
command -v payword-settlement &&
command -v confidential_buyer`;
const environment = `${workspace}
${activate}`;
// Match the two PATH entries even when Cargo has a custom target directory.
const install = `${workspace}
cargo build --locked -j2 --target-dir "$PWD/target" -p dreggference-node --bin buy-confidential --bin inference-tab --bin payword-settlement --example confidential_buyer &&
mkdir -p -m 700 "$PRIVATE_SKETCH_DIR" &&
curl -fL --proto '=https' --proto-redir '=https' -o "$DREGG_BONSAI_2B_GGUF" '${weights}' &&
${activate}`;

const icon = (path: string) =>
  `<svg aria-hidden="true" width="16" height="16" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="${path}"/></svg>`;
const copyIcon = icon("M9 9h12v12H9z M15 5V3H3v12h2");
const refreshIcon = icon("M21 4v6h-6 M3 20v-6h6 M20.5 10a8.6 8.6 0 0 0-16-2 M3.5 14a8.6 8.6 0 0 0 16 2");
const downloadIcon = icon("M12 3v12m-5-5 5 5 5-5M4 15v5h16v-5");

function snippet(action: string, title: string, description: string) {
  return `<section class="cp-snippet" data-action="${action}">
    <div class="cp-line">
      <h2>${title}</h2>
      <button type="button" data-copy="${action}" aria-label="Copy ${action} command">
        ${copyIcon}<span>${action === "buy" ? "Copy buy command" : "Copy"}</span>
      </button>
    </div>
    <p>${description}</p>
    <pre${action === "buy" ? " data-command" : ""}></pre>
    <span role="status"></span>
  </section>`;
}

function purchase() {
  return `<div data-view="purchase">
    ${snippet("prepare", "Local preparation", `Save the prompt as <code data-prompt></code> (1–256 tokens, up to 16 KiB).
      The buyer checks the model and builds private verification data offline.`)}
    <div data-purchase hidden>
      ${snippet("buy", "Reserve and run", `Running <code>buy</code> authorizes up to <b data-public-cap></b> in public deposits plus network fees and any initial vault rent.
        Set <code>DEVNET_PAYER</code> to a funded Devnet-only keypair file (mode 0600).`)}
      <p>The buyer rechecks the worker and price before signing. Another order can take the slot before funding completes.
        Keep the purchase directory for recovery.</p>
    </div>
    <p data-wait></p>
  </div>`;
}

function recovery() {
  return `<div data-view="recovery" hidden>
    <p>Use the original token count, directory and prompt. Keep <code>owner.prf</code> and all purchase files.
      A missing reply can leave funds reserved. Check the existing deposit before making another.</p>
    <label class="cp-lease">Lease to inspect<select data-lease></select></label>
    ${snippet("status", "Reservation status", "Check the selected deposit on Devnet. An RPC error leaves the outcome unknown.")}
    ${snippet("verify", "Replay saved output", "Verify the saved continuation offline using the original prompt and purchase directory, across all leases.")}
    ${snippet("use-funded", "Reuse a live deposit", `Only before admission, with no outbox and at least 8,000 of 12,000 slots remaining.
      <span data-reuse></span>`)}
    ${snippet("refund", "Prepare a refund", `For an expired, unspent lease. This writes <code>settlement.json</code>.
      A ${link(repository + "/blob/main/docs/notes/solana-payword-rpc.md#driver", "fee sponsor")} must submit it.
      A worker claim may settle first.`)}
    <p>Recorded recoveries: <a href="#protocol/inference/resume">a lost reply</a>,
      <a href="#protocol/inference/stranded">a buyer disconnect</a>.</p>
  </div>`;
}

function setup() {
  return `<div data-view="setup" hidden>
    ${snippet("checkout", "Source checkout", `Use an existing ${link(repository, "workshop checkout")} or clone the repository.
      The build requires a Unix shell, rustup, a C compiler and curl.`)}
    ${snippet("install", "Build buyer and fetch model", `Run from the repository root. This configures the current shell and prints the four executable paths.
      The buyer verifies the 429 MB GGUF during local preparation.`)}
    ${snippet("environment", "Reuse an installation", "In a new shell, restore the buyer environment from the same repository root.")}
    <p>Set <code>DEVNET_PAYER</code> locally to a dedicated Solana keypair path.
      The ${link("https://faucet.solana.com/", "Devnet faucet")} takes only the public address.</p>
  </div>`;
}

function terms() {
  return `<section class="cp-panel cp-terms" aria-label="Service terms">
    <div class="cp-line"><h2>Ternary Bonsai 2B</h2><code>PTQ1_0</code></div>
    <dl>
      <div><dt>Worker</dt><dd>Any operator in the Devnet registry</dd></div>
      <div><dt>Price</dt><dd>${pins.unit_price} lamport per 24 projections</dd></div>
      <div><dt>Deposit</dt><dd>${leaseTokens} paid tokens at most</dd></div>
    </dl>
    <p>Each paid token takes 96 encrypted projections, paid for in groups of 24 as each is verified; a worker can
      still collect the groups it earned if you disconnect. The first token is chosen on your device.</p>
    <details>
      <summary>Pool and model pins</summary>
      <dl>
        <div><dt>Pool</dt><dd>${pins.pool}</dd></div>
        <div><dt>GGUF SHA-256</dt><dd>${pins.model_sha256}</dd></div>
        <div><dt>Operator keys</dt><dd>Read from the Devnet registry for each signed offer</dd></div>
      </dl>
    </details>
    <div data-export hidden>
      <div class="cp-line">
        <button type="button" data-download>${downloadIcon}Offer JSON</button>
        <span data-until></span>
      </div>
      <p data-export-note hidden>Append <code>--offer PATH</code> to <code>buy</code> to check this file alongside the live offer before signing.</p>
    </div>
  </section>`;
}

export function mountService(root: HTMLElement, network: "solana" | "ethereum" = "solana") {
  if (network === "ethereum") return mountEthService(root, weights);
  const live = !("DREGG_FILES" in window) && location.origin === site;
  root.classList.add("compute");
  root.innerHTML = `
    <div class="cp-head">
      <div><h1>Inference on encrypted data</h1>
        <p>${whoSees("Solana Devnet shows the payer and the deposit")}</p>
        ${live ? "" : `<p>Buying runs only on ${link(site + "/#buy", "fi-demo.dregg.pro")}; this copy shows the terms and the command-line buyer.</p>`}
      </div>
      ${live ? `<div class="cp-market">
        <div role="status"><strong data-state>Checking worker</strong><span data-time></span></div>
        <button type="button" data-refresh>${refreshIcon}Refresh offer</button>
      </div>` : ""}
    </div>
    <div class="cp-grid">
      <section class="cp-panel cp-buyer" aria-label="Buyer">
        <div class="cp-tabs" role="group" aria-label="Buyer options">
          ${live ? '<button type="button" data-tab="browser" aria-pressed="true">Browser</button>' : ""}
          <button type="button" data-tab="purchase" aria-pressed="${!live}">Terminal</button>
          <button type="button" data-tab="setup" aria-pressed="false">Install CLI</button>
          <button type="button" data-tab="recovery" aria-pressed="false">CLI recovery</button>
        </div>
        <div class="cp-body">
          <div class="cp-config">
            <div class="cp-quantity">
              <label><span>Paid tokens <span class="cp-range">1–${orderLimit}</span></span>
                <input type="number" data-tokens min="1" max="${orderLimit}" step="1" value="${leaseTokens}"
                  inputmode="numeric" autocomplete="off" aria-describedby="cp-quantity-error">
              </label>
              <div>Per token<strong>${tokenPrice} lamports</strong></div>
              <div>Deposit cap<strong data-cap aria-live="polite"></strong></div>
            </div>
            <p class="cp-schedule" data-schedule>
              <b data-lease-count></b>: <span data-split></span>.
              Each deposit pays its own fee, and the buyer waits up to 10 minutes for settlement and a fresh offer between them.
            </p>
            <span role="alert" id="cp-quantity-error"></span>
            <div class="cp-controls">
            <label>Prompt format<select data-format>
              <option value="text">UTF-8 text</option>
              <option value="ids">JSON token IDs</option>
            </select></label>
            <label>Devnet RPC<select data-rpc>
              <option value="default">Default</option>
              <option value="helius">Configured Helius</option>
            </select></label>
            <label>Purchase directory<span class="cp-path"><span>$JOB/</span><input data-dir value="purchase"
              autocomplete="off" autocapitalize="off" spellcheck="false" aria-describedby="cp-error"></span></label>
            <span role="alert" id="cp-error"></span>
            </div>
          </div>
          ${purchase()}
          ${recovery()}
          ${setup()}
          <div class="cp-links">${link(guide, "Native buyer guide")}${link(repository + "/blob/main/dreggference/crates/dreggference-node/src/bin/buy-confidential.rs", "Buyer source")}</div>
          ${live ? '<div data-view="browser"><p role="status">Opening buyer…</p></div>' : ""}
        </div>
      </section>
      ${terms()}
    </div>`;

  const get = <T extends HTMLElement = HTMLElement>(selector: string) => root.querySelector<T>(selector)!;
  const tokens = get<HTMLInputElement>("[data-tokens]");
  const format = get<HTMLSelectElement>("[data-format]");
  const lease = get<HTMLSelectElement>("[data-lease]");
  const rpc = get<HTMLSelectElement>("[data-rpc]");
  const dir = get<HTMLInputElement>("[data-dir]");
  const refresh = root.querySelector<HTMLButtonElement>("[data-refresh]");
  const state = root.querySelector<HTMLElement>("[data-state]");
  const sections = Array.from(root.querySelectorAll<HTMLElement>("[data-action]"));
  let offer: WorkerReport["offer"];
  let watcher: ReturnType<typeof watchWorker> | undefined;
  let feedback: number | undefined;
  let disposed = false;
  let buyer: ReturnType<typeof mountBuyer> | undefined;

  function update() {
    const count = tokens.valueAsNumber;
    const validCount = /^[1-9][0-9]*$/.test(tokens.value) && Number.isSafeInteger(count) && count <= orderLimit;
    const total = count * tokenPrice;
    const cap = validCount ? total + " lamports" : "";
    const leases = validCount ? Math.ceil(count / leaseTokens) : 0;
    const size = (n: number) => Math.min(leaseTokens, count - (n - 1) * leaseTokens);
    const full = Math.floor(count / leaseTokens);
    const tail = count % leaseTokens;
    const splits = [];
    if (full > 0) splits.push(full + " × " + leaseTokens * tokenPrice);
    if (tail > 0) splits.push("1 × " + tail * tokenPrice);
    get("[data-schedule]").hidden = leases <= 1;
    get("[data-lease-count]").textContent = leases + " deposits";
    get("[data-split]").textContent = splits.join(" + ") + " lamports";
    if (lease.dataset.count !== tokens.value) {
      const selected = Number(lease.value) || 1;
      lease.replaceChildren();
      for (let n = 1; n <= leases; n++) {
        const label = "Lease " + n + " of " + leases + " · " + (size(n) * tokenPrice) + " lamports";
        lease.add(new Option(label, String(n)));
      }
      lease.value = String(Math.min(selected, leases));
      lease.dataset.count = tokens.value;
    }
    get(".cp-lease").hidden = leases <= 1;
    const selected = Number(lease.value) || 1;
    tokens.setAttribute("aria-invalid", String(!validCount));
    get("#cp-quantity-error").textContent = validCount ? "" : "Enter a whole number from 1 to " + orderLimit + ".";
    get("[data-cap]").textContent = cap;
    get("[data-public-cap]").textContent = validCount ? total + " Devnet lamports" : "";
    buyer?.update(validCount ? count : 0, offer, get("[data-wait]").textContent ?? "");
    // Only a single, validated leaf under $JOB can enter the command.
    const valid = /^[A-Za-z0-9][A-Za-z0-9_-]{0,39}$/.test(dir.value) && !/^sketches$/i.test(dir.value);
    dir.setAttribute("aria-invalid", String(!valid));
    get("#cp-error").textContent = valid ? "" :
      "Use 1–40 letters, digits, underscores or hyphens. Start with a letter or digit. The name sketches is reserved.";
    const ids = format.value === "ids";
    const file = ids ? "prompt.json" : "prompt.txt";
    const prompt = '"${JOB:?}/' + file + '"' + (ids ? " --ids" : "");
    const directory = '"${JOB:?}/' + dir.value + '"';
    const leaseDir = selected === 1 ? directory : '"${JOB:?}/' + dir.value + "/lease-" + selected + '"';
    const retryFile = ids ? "restart.json" : "restart.txt";
    const reusePrompt = selected === 1 ? prompt : '"${JOB:?}/' + retryFile + '"' + (ids ? " --ids" : "");
    get("[data-reuse]").textContent = selected === 1
      ? "This runs only the first lease."
      : "Use a fresh prompt at $JOB/" + retryFile + " for this lease alone. It cannot resume the original continuation.";
    const route = rpc.value === "helius" ? " --helius" : "";
    const continued = " \\\n  ";
    const owner = offer ? "--worker-owner " + offer.worker_owner : "";
    const cli = "buy-confidential ";
    const commands: Record<string, string> = {
      checkout,
      environment,
      install,
      prepare: cli + "prepare " + prompt,
      buy: valid && validCount && offer ? cli + "buy " + prompt + " " + directory + route + continued +
        '--devnet-payer "${DEVNET_PAYER:?}" --tokens ' + count + ' --max-lamports ' + total + continued + owner : "",
      status: valid && validCount ? cli + "status " + leaseDir + route : "",
      verify: valid ? cli + "verify " + prompt + " " + directory : "",
      "use-funded": valid && validCount ? cli + "use-funded " + reusePrompt + " " + leaseDir + route +
        " --tokens " + size(selected) + continued + owner : "",
      refund: valid && validCount ? cli + "refund " + leaseDir + route : "",
    };
    get("[data-prompt]").textContent = "$JOB/" + file;
    get("[data-purchase]").hidden = !offer || !valid || !validCount;
    get("[data-wait]").hidden = !!offer || !get("[data-wait]").textContent;
    for (const section of sections) {
      const value = commands[section.dataset.action!]!;
      section.hidden = !value;
      const pre = section.querySelector("pre")!;
      if (pre.textContent !== value) {
        pre.textContent = value;
        section.querySelector('[role="status"]')!.textContent = "";
      }
    }
  }

  function render(reading: WorkerReport) {
    offer = reading.offer;
    state!.textContent = reading.title;
    state!.dataset.state = reading.state;
    get("[data-time]").textContent = reading.observed ? "Checked " + utc(reading.observed) : "";
    get("[data-export]").hidden = !offer;
    get("[data-export-note]").hidden = true;
    get("[data-until]").textContent = offer && reading.expires ? "Expires " + utc(reading.expires) : "";
    const polling = !offer && reading.state !== "checking";
    get("[data-wait]").textContent = reading.detail + (polling ? " Checking again within 15 seconds." : "");
    update();
  }

  function current() {
    if (!offer || disposed) return false;
    if (offerCurrent(offer)) return true;
    void watcher?.refresh();
    return false;
  }

  format.onchange = rpc.onchange = lease.onchange = dir.oninput = tokens.oninput = update;
  const tabs = root.querySelectorAll<HTMLButtonElement>("[data-tab]");
  for (const tab of tabs) {
    tab.onclick = () => {
      for (const button of tabs) button.setAttribute("aria-pressed", String(tab === button));
      for (const view of root.querySelectorAll<HTMLElement>("[data-view]"))
        view.hidden = tab.dataset.tab !== view.dataset.view;
      get(".cp-config").hidden = tab.dataset.tab === "setup";
      get(".cp-controls").hidden = get(".cp-links").hidden = tab.dataset.tab === "browser";
      if (offer) current();
    };
  }
  for (const section of sections) {
    const pre = section.querySelector("pre")!;
    const status = section.querySelector<HTMLElement>('[role="status"]')!;
    section.querySelector("button")!.onclick = async () => {
      if (section.dataset.action === "buy" && !current()) return;
      const text = pre.textContent;
      if (!text) return;
      window.clearTimeout(feedback);
      for (const item of sections) item.querySelector('[role="status"]')!.textContent = "";
      try {
        await navigator.clipboard.writeText(text);
        if (!disposed && text === pre.textContent) {
          status.textContent = "Command copied.";
          feedback = window.setTimeout(() => { status.textContent = ""; }, 2500);
        }
      } catch {
        status.textContent = "Clipboard unavailable. Select the command and copy manually.";
      }
    };
  }
  get("[data-download]").onclick = () => {
    if (!current() || !offer) return;
    const a = document.createElement("a");
    // The worker report as the operator served it: the native buyer checks the signed bytes itself.
    const served = { version: 2, status: "ready", available: true, observed_unix_s: offer.observed_unix_s,
      offer: offer.signed_offer };
    a.href = URL.createObjectURL(new Blob([JSON.stringify(served, null, 2) + "\n"], { type: "application/json" }));
    a.download = "dregg-offer.json";
    a.click();
    get("[data-export-note]").hidden = false;
    window.setTimeout(() => URL.revokeObjectURL(a.href), 1000);
  };
  if (!live) update();
  else {
    get<HTMLButtonElement>('[data-tab="browser"]').click();
    watcher = watchWorker(new DreggFiApi(site), root, render, refresh!);
    root.addEventListener("resume", watcher.resume);
    const panel = get('[data-view="browser"]');
    if (!isSecureContext || !crossOriginIsolated || typeof WebAssembly.Memory === "undefined") {
      panel.textContent = "The browser buyer requires HTTPS and cross-origin isolation. Open the live site directly or use the Terminal tab.";
    } else {
      void import("../buyer/console").then(({ mountBuyer }) => {
        if (disposed) return;
        buyer = mountBuyer(panel, tokens, weights);
        update();
      }).catch(() => {
        if (!disposed) panel.textContent = "Browser buyer unavailable. Reload to retry or use the Terminal tab.";
      });
    }
  }
  return () => {
    disposed = true;
    if(watcher) root.removeEventListener("resume", watcher.resume);
    buyer?.dispose();
    watcher?.dispose();
    window.clearTimeout(feedback);
    root.replaceChildren();
  };
}
