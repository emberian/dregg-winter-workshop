import { DreggFiApi, type JsonObject } from "../api";
import pins from "./service-pins.json";

const site = "https://fi-demo.dregg.pro";
const repository = "https://github.com/emberian/dregg-winter-workshop";
const gguf = pins.model + "-PTQ1_0.gguf";
const weights =
  "https://huggingface.co/prism-ml/Ternary-Bonsai-2-2B-gguf/resolve/a6032a5089ac27e96be3a80c7b42d1ad0bd89887/" +
  gguf;
// The native buyer supports a single Devnet deployment. Only a recent
// matching response may unlock a command. All shell arguments come from
// the release pins and local variables, never from the network response.
function offerTime(data: JsonObject) {
  const now = Math.floor(Date.now() / 1000);
  const checked = data.checked_unix_s;
  if (
    data.available !== true ||
    typeof checked !== "number" ||
    !Number.isSafeInteger(checked) ||
    checked > now ||
    now - checked >= 60 ||
    Object.entries(pins).some(([name, value]) => data[name] !== value)
  )
    throw Error("Unsupported offer");
  return checked * 1000;
}

const lamports = (n: number) => n + (n === 1 ? " lamport" : " lamports");
const link = (url: string, title: string) =>
  `<a href="${url}" target="_blank" rel="noopener noreferrer">${title} ↗</a>`;

export function mountService(root: HTMLElement) {
  root.classList.add("network-work", "service-work");
  root.innerHTML = `
    <div class="intro"><div class="label">Solana Devnet · Native buyer</div>
      <h1>Buy a confidential token</h1>
      <p>Your computer runs Ternary Bonsai 2B on your prompt and picks the first token.
      A remote worker helps generate the next one. Your device checks 96 encrypted calculations
      and authorizes payment after each group of 24.</p>
    </div>
    <section aria-label="Worker offer">
      <div class="record network-target">
        <div role="status"><div class="label">Ternary Bonsai 2B · PTQ1_0</div>
          <strong>Checking for an offer…</strong><p></p>
        </div>
        <button type="button" data-refresh>Check again</button>
      </div>
      <div class="service-panel">
        <div data-terms hidden>
          <h2 data-price></h2>
          <p>Devnet transaction fees and any initial vault rent are extra. If work stops early,
          the worker can still claim payment for completed groups.</p>
          <details><summary>Worker, pool and model identity</summary>
            <p>Check these values against your trusted deployment before funding.</p>
            <dl>
              <div><dt>Worker payment owner</dt><dd data-owner></dd></div>
              <div><dt>Ed448 public key</dt><dd data-ed448></dd></div>
              <div><dt>ML-DSA-44 key hash</dt><dd data-mldsa></dd></div>
              <div><dt>Pool</dt><dd data-pool></dd></div>
              <div><dt>Encrypted service</dt><dd>${pins.endpoint}</dd></div>
              <div><dt>GGUF SHA-256</dt><dd>${pins.model_sha256}</dd></div>
            </dl>
          </details>
        </div>
        <p>Your prompt, generated text and payer key stay on your computer. The service sees encrypted inputs,
        traffic size, timing and payment details. Devnet publishes the deposit amount and payer address.</p>
      </div>
    </section>

    <section class="service-steps" aria-label="Purchase instructions">
      <div>
        <h2>1. Prepare on your computer</h2>
        <p>Follow the ${link(repository + "/blob/main/docs/notes/buy-confidential.md", "installation and recovery guide")} to set up your local buyer.</p>
        <p>Use a Unix terminal, Rust, Python 3.11+ with <code>websockets</code> 15 or newer, and a funded
        Solana keypair reserved for Devnet. To request test SOL, use only its public address
        at the ${link("https://faucet.solana.com/", "Solana Devnet faucet")}. Keep all private files outside your checkout.</p>
        <details><summary>Get the model and build the buyer</summary>
          <p>Download the ${link(weights, "429 MB GGUF")} to <code>~/Downloads</code>.
          Review the ${link(repository + "/blob/main/scripts/buy-confidential", "buyer script")}.
          Run these commands from the root of the ${link(repository, "workshop repository")}.</p>
          <pre>cargo build --locked -j2 -p dreggference-node --bin inference-tab --bin payword-settlement --example confidential_buyer
export PATH="$PWD/target/debug:$PWD/target/debug/examples:$PATH"
export DREGG_BONSAI_2B_GGUF="$HOME/Downloads/${gguf}"
umask 077
export JOB="$HOME/.dregg-bonsai"
export PRIVATE_SKETCH_DIR="$JOB/sketches"
mkdir -p -m 700 "$PRIVATE_SKETCH_DIR"</pre>
          <p>Save a short UTF-8 prompt at <code>$JOB/prompt.txt</code> (1–256 tokens, up to 16 KiB).
          Use a private editor. Run the local preparation in the same terminal before paying.
          The first run can take several minutes.</p>
          <pre>scripts/buy-confidential prepare "$JOB/prompt.txt"</pre>
          <p>Expected model SHA-256</p><code>${pins.model_sha256}</code>
        </details>
      </div>
      <div>
        <h2>2. Review and fund one token</h2>
        <p data-wait>Check the offer above when you’re ready. Wait for a current price before funding.</p>
        <div data-purchase hidden>
          <p>Set <code>DEVNET_PAYER</code> to your private Solana keypair file path.
          The launcher creates <code>$JOB/purchase</code> and checks the current price and worker.
          Running this command can spend Devnet SOL. The worker takes one buyer at a time
          and may become busy before your deposit lands.</p>
          <pre data-command></pre>
          <button type="button" data-copy>Copy purchase command</button>
          <span role="status" data-copied></span>
        </div>
      </div>
      <div>
        <h2>3. Verify or recover</h2>
        <p>Keep the original prompt, keys and private purchase directory. If a connection drops after funding,
        check the original payment before starting another. A missing reply can still leave funds reserved.</p>
        <details><summary>Check the result or prepare a refund</summary>
          <p>Check the original reservation. If its status is unclear, keep the files and avoid another deposit.</p>
          <pre>scripts/buy-confidential status "$JOB/purchase"</pre>
          <p>If the reservation is live and the buyer never started, wait for an available worker
          and use that same deposit. This command stops if a local session already exists.</p>
          <pre>scripts/buy-confidential use-funded "$JOB/prompt.txt" "$JOB/purchase"</pre>
          <p>For a completed purchase, replay the saved result locally and read both tokens.</p>
          <pre>scripts/buy-confidential verify "$JOB/prompt.txt" "$JOB/purchase"</pre>
          <p>For an unspent reservation after expiry, prepare a refund from the same directory.</p>
          <pre>scripts/buy-confidential refund "$JOB/purchase"</pre>
          <p>Preparation alone returns no funds. Submit <code>$JOB/purchase/settlement.json</code> with a fee payer and a
          sponsor journal using ${link(repository + "/blob/main/docs/notes/solana-payword-rpc.md", "settlement instructions")}.
          A worker claim can still settle first.</p>
        </details>
      </div>
    </section>
    <div class="service-links"><a href="#inference/full">Review a recorded purchase →</a>
      <a href="#network">Check network status →</a></div>`;

  const get = (selector: string) => root.querySelector<HTMLElement>(selector)!;
  const refresh = root.querySelector<HTMLButtonElement>("[data-refresh]")!;
  const title = get("strong");
  const note = get('[role="status"] p');
  const command = get("[data-command]");
  const copied = get("[data-copied]");
  let expires = 0;
  let timer: number | undefined;

  function close(heading: string, detail: string) {
    window.clearTimeout(timer);
    expires = 0;
    title.textContent = heading;
    note.textContent = detail;
    get("[data-terms]").hidden = get("[data-purchase]").hidden = true;
    get("[data-wait]").hidden = false;
    command.textContent = copied.textContent = "";
  }
  if ("DREGG_FILES" in window || location.origin !== site) {
    close("Live offers on fi-demo.dregg.pro", "Use the hosted workbench to check availability.");
    refresh.outerHTML = link(site + "/#buy", "Open hosted workbench");
    return;
  }
  function expire() {
    close("Offer expired", "Check again for a current price and worker.");
  }
  async function check() {
    close("Checking for an offer…", "");
    refresh.disabled = true;
    try {
      const data = await new DreggFiApi(site).request("/v1/inference/offer", { timeoutMs: 6000 });
      if (data.version === 1 && data.available === false) {
        close("No worker available", "New purchases are closed. Try again later.");
        return;
      }
      const checked = offerTime(data);
      const unit = Number(pins.unit_price);
      const total = unit * pins.max_ticks;
      expires = checked + 60_000;
      timer = window.setTimeout(expire, Math.max(0, expires - Date.now()));
      title.textContent = `Reserve ${lamports(total)}`;
      note.textContent =
        `Worker ${pins.worker_owner.slice(0, 8)}… · Checked ` +
        new Date(checked).toISOString().slice(11, 19) +
        " UTC";
      get("[data-price]").textContent = `${pins.max_ticks} groups × ${lamports(unit)} per group`;
      get("[data-owner]").textContent = pins.worker_owner;
      get("[data-ed448]").textContent = pins.worker_ed448_pk;
      get("[data-mldsa]").textContent = pins.worker_mldsa44_hash;
      get("[data-pool]").textContent = pins.pool;
      command.textContent = [
        'scripts/buy-confidential buy "${JOB:?Set JOB}/prompt.txt" "$JOB/purchase"',
        '--devnet-payer "${DEVNET_PAYER:?Set DEVNET_PAYER}"',
        `--max-lamports ${total} --worker-owner ${pins.worker_owner}`,
      ].join(" ");
      get("[data-terms]").hidden = get("[data-purchase]").hidden = false;
      get("[data-wait]").hidden = true;
    } catch {
      close("Offer unavailable", "We couldn’t confirm current terms. Check your connection and try again.");
    } finally {
      refresh.disabled = false;
    }
  }
  refresh.onclick = () => void check();
  get("[data-copy]").onclick = async () => {
    if (Date.now() >= expires) return expire();
    const text = command.textContent!;
    try {
      await navigator.clipboard.writeText(text);
      if (text === command.textContent) copied.textContent = "Copied to clipboard.";
    } catch {
      copied.textContent = "Select the command above and copy it manually.";
    }
  };
  void check();
}
