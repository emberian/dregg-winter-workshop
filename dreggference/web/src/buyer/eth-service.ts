import { DreggFiApi } from "../api";
import { orderLimit, serviceSite, watchWorker, type WorkerReport } from "../inference-offer";
import { allowsInclusion, ethAmount, ethDeployment, ethNetwork } from "./eth-pins";
import type { mountBuyer } from "./console";

export function mountEthService(root: HTMLElement, weights: string) {
  root.classList.add("compute");
  const service = ethDeployment?.service;
  const network = service ? ethNetwork(service) : "Ethereum";
  root.innerHTML = `
    <div class="cp-head">
      <div><h1>Confidential inference</h1>
        <p>Ternary Bonsai 2B · ${network} · <a href="#buy">Use Solana Devnet</a></p>
      </div>
      <div class="cp-market">
        <div role="status"><strong data-state>Checking worker</strong><span data-time></span></div>
        <button type="button" data-refresh hidden>Refresh offer</button>
      </div>
    </div>`;
  const state = root.querySelector<HTMLElement>("[data-state]")!;
  if (!service) {
    state.textContent = "Service unavailable";
    root.insertAdjacentHTML("beforeend", `<p>There is no Ethereum inference escrow configured for this build.
      You can <a href="#buy">buy with Solana Devnet</a> or open the <a href="#sepolia">Ethereum wallet</a>.</p>`);
    return () => root.replaceChildren();
  }
  const unit = BigInt(service.unit_price);
  const cost = (n: number) => ethAmount(BigInt(n * service.ticks_per_token) * unit);
  const capacity = service.max_ticks / service.ticks_per_token;
  root.insertAdjacentHTML("beforeend", `
    <div class="cp-grid">
      <section class="cp-panel cp-buyer" aria-label="Ethereum buyer">
        <div class="cp-body">
          <div class="cp-quantity">
            <label><span>Paid tokens <span class="cp-range">1–${orderLimit}</span></span>
              <input type="number" data-tokens min="1" max="${orderLimit}" step="1" value="${service.early_ticks === 4 ? 1 : capacity}"
                inputmode="numeric" autocomplete="off" aria-describedby="eth-quantity-error">
            </label>
            <div>Per token<strong>${cost(1)}</strong></div>
            <div>Deposit cap<strong data-cap aria-live="polite"></strong></div>
          </div>
          <p class="cp-schedule" data-schedule></p>
          <p data-inclusion hidden>With one paid token, inference can start when the deposit appears in a block.
            The payment is still provisional. A chain reorganization could remove it.</p>
          <span role="alert" id="eth-quantity-error"></span>
          <div data-view="browser"><p role="status">Opening buyer…</p></div>
        </div>
      </section>
      <div class="cp-sidebar">
        <section class="cp-panel cp-terms" aria-label="Service terms">
          <div class="cp-line"><h2>Ternary Bonsai 2B</h2><code>PTQ1_0</code></div>
          <p>The first token is local. Each paid token requires 96 encrypted projections.
            Your browser releases payment for each group of 24 after verification.</p>
          <dl>
            <div><dt>Network</dt><dd>${network} · ${service.chain_id}</dd></div>
            <div><dt>Lease capacity</dt><dd>${capacity} paid tokens</dd></div>
            <div><dt>Billing unit</dt><dd>${ethAmount(unit)} / 24 projections</dd></div>
            <div><dt>Work ordered</dt><dd data-groups></dd></div>
            <div class="cp-total"><dt>Deposit cap</dt><dd data-limit></dd></div>
          </dl>
          <p>Each lease requires a public test ETH deposit. The wallet shows gas separately.
            Another order may take the slot before confirmation. ${service.chain_id === 11155111
              ? "Keep this tab open. Stopping will not reverse a deposit." : ""}</p>
          <p data-safe hidden>Allow 6–16 minutes or more for each deposit to reach Ethereum’s safe or finalized block.</p>
          <p>The worker can collect earned groups after a disconnect. Check a saved deposit to reclaim the remainder
            after collection or expiry, about two hours after opening. Refunds require gas and go to the
            original payer. Use a wallet that can receive ETH directly from a contract.</p>
          <details><summary>Worker, escrow and model pins</summary><dl>
            <div><dt>Escrow</dt><dd>${service.pool}</dd></div>
            <div><dt>Worker address</dt><dd>${service.worker}</dd></div>
            <div><dt>Payment owner</dt><dd>${service.worker_owner}</dd></div>
            <div><dt>Ed448 public key</dt><dd>${service.worker_ed448_pk}</dd></div>
            <div><dt>ML-DSA-44 key hash</dt><dd>${service.worker_mldsa44_hash}</dd></div>
            <div><dt>GGUF SHA-256</dt><dd>${service.model_sha256}</dd></div>
            <div><dt>Service</dt><dd>${service.endpoint}</dd></div>
          </dl></details>
        </section>
        <section class="cp-data" aria-label="Data visibility">
          <h2>Data visibility</h2>
          <dl>
            <div><dt>Device</dt><dd>Prompt, output and verification data</dd></div>
            <div><dt>Worker</dt><dd>Encrypted inputs, traffic size, timing and payment details</dd></div>
            <div><dt>Public Ethereum escrow</dt><dd>Payer, worker, deposit, claim and refund. These payments are unshielded.</dd></div>
          </dl>
        </section>
      </div>
    </div>`);
  const tokens = root.querySelector<HTMLInputElement>("[data-tokens]")!;
  const panel = root.querySelector<HTMLElement>('[data-view="browser"]')!;
  const refresh = root.querySelector<HTMLButtonElement>("[data-refresh]")!;
  let buyer: ReturnType<typeof mountBuyer> | undefined;
  let report: WorkerReport | undefined;
  let disposed = false;
  const update = () => {
    const count = tokens.valueAsNumber;
    const valid = /^[1-9][0-9]*$/.test(tokens.value) && Number.isSafeInteger(count) && count <= orderLimit;
    const leases = valid ? Math.ceil(count / capacity) : 0;
    const early = valid && allowsInclusion(service, count);
    root.querySelector<HTMLElement>("[data-inclusion]")!.hidden = !early;
    root.querySelector<HTMLElement>("[data-safe]")!.hidden = early || service.chain_id !== 11155111;
    tokens.setAttribute("aria-invalid", String(!valid));
    root.querySelector("#eth-quantity-error")!.textContent = valid ? "" : "Enter a whole number from 1 to " + orderLimit + ".";
    root.querySelector("[data-cap]")!.textContent = root.querySelector("[data-limit]")!.textContent = valid ? cost(count) : "—";
    root.querySelector("[data-groups]")!.textContent = valid ? count * 4 + " groups" : "—";
    root.querySelector("[data-schedule]")!.textContent = valid ? leases + (leases === 1 ? " lease" : " leases") +
      " · One wallet approval per deposit." + (leases > 1
        ? " The buyer waits up to an hour for settlement and a fresh offer between leases." : "") : "";
    buyer?.update(valid ? count : 0, report?.offer, report?.detail ?? "");
  };
  tokens.oninput = update;
  update();
  if ("DREGG_FILES" in window || location.origin !== serviceSite) {
    state.textContent = "Reference terms";
    panel.innerHTML = '<a href="' + serviceSite + '/#buy/ethereum">Open the live Ethereum buyer</a>';
    return () => root.replaceChildren();
  }
  refresh.hidden = false;
  const watcher = watchWorker(new DreggFiApi(serviceSite), root, value => {
    report = value;
    state.dataset.state = value.state;
    state.textContent = value.title;
    root.querySelector("[data-time]")!.textContent = value.observed ? new Date(value.observed).toLocaleTimeString() : "";
    update();
  }, refresh, service);
  root.addEventListener("resume", watcher.resume);
  if (!isSecureContext || !crossOriginIsolated || typeof WebAssembly.Memory === "undefined")
    panel.textContent = "The browser buyer requires HTTPS and cross-origin isolation. Open the site directly.";
  else void import("./console").then(({ mountBuyer }) => {
    if (disposed) return;
    buyer = mountBuyer(panel, tokens, weights, service);
    update();
  }).catch(() => { if (!disposed) panel.textContent = "Browser buyer unavailable. Reload to retry."; });
  return () => {
    disposed = true;
    root.removeEventListener("resume", watcher.resume);
    watcher.dispose();
    buyer?.dispose();
    root.replaceChildren();
  };
}
