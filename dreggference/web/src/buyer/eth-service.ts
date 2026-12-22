import { DreggFiApi } from "../api";
import { whoSees } from "../flows/service";
import { orderLimit, serviceSite, watchWorker, type WorkerReport } from "../inference-offer";
import { allowsInclusion, ethAmount, ethDeployment, ethNetwork } from "./eth-pins";
import type { mountBuyer } from "./console";

export function mountEthService(root: HTMLElement, weights: string) {
  root.classList.add("compute");
  const service = ethDeployment?.service;
  if (!service) {
    root.innerHTML = `<div class="cp-head"><div><h1>Inference on encrypted data</h1>
      <p>This build has no Ethereum inference escrow. <a href="#buy/native">Run it on your machine</a> instead.</p></div></div>`;
    return () => root.replaceChildren();
  }
  const network = ethNetwork(service);
  const live = !("DREGG_FILES" in window) && location.origin === serviceSite;
  root.innerHTML = `
    <div class="cp-head">
      <div><h1>Inference on encrypted data</h1>
        <p>${whoSees(network + " shows the payer, worker, deposit, claim and refund")}</p>
        ${live ? "" : `<p>Buying runs only on <a href="${serviceSite}/#buy/ethereum">fi-demo.dregg.pro</a>; this copy shows the terms.</p>`}
      </div>
      ${live ? `<div class="cp-market">
        <div role="status"><strong data-state>Checking worker</strong><span data-time></span></div>
        <button type="button" data-refresh>Refresh offer</button>
      </div>` : ""}
    </div>`;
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
          <p class="cp-schedule" data-schedule hidden></p>
          <p data-inclusion hidden>With one paid token, inference can start when the deposit appears in a block.
            The payment is still provisional. A chain reorganization could remove it.</p>
          <span role="alert" id="eth-quantity-error"></span>
          ${live ? '<div data-view="browser"><p role="status">Opening buyer…</p></div>' : ""}
        </div>
      </section>
      <section class="cp-panel cp-terms" aria-label="Service terms">
        <div class="cp-line"><h2>Ternary Bonsai 2B</h2><code>PTQ1_0</code></div>
        <dl>
          <div><dt>Chain</dt><dd>${network} (${service.chain_id})</dd></div>
          <div><dt>Price</dt><dd>${ethAmount(unit)} per 24 projections</dd></div>
          <div><dt>Deposit</dt><dd>${capacity} paid tokens at most</dd></div>
        </dl>
        <p>Each paid token takes 96 encrypted projections; your browser releases payment for each group of 24
          after checking it, and the first token is chosen on your device. Each deposit is public test ETH, gas is shown by your wallet, and another order may take
          the slot before confirmation.${service.chain_id === 11155111 ? " Stopping does not reverse a deposit." : ""}</p>
        <p>To spend encrypted notes, <a id="eth-compute-wallet" href="#sepolia">withdraw them in the Ethereum wallet</a>
          first; the withdrawal and the deposit both show the account you use.</p>
        <p data-safe hidden>Allow 6–16 minutes or more for each deposit to reach Ethereum’s safe or finalized block.</p>
        <p>A worker can still collect the groups it earned if you disconnect. About two hours after opening, check
          a saved deposit to reclaim the rest; the refund costs gas and goes to the original payer, which must accept
          ETH from a contract.</p>
        <details><summary>Kernel and model pins</summary><dl>
          <div><dt>Voucher kernel</dt><dd>${service.p12}</dd></div>
          <div><dt>Escrow and worker address</dt><dd>Named by each operator's signed offer; the escrow's code and terms are checked before a deposit</dd></div>
          <div><dt>GGUF SHA-256</dt><dd>${service.model_sha256}</dd></div>
          <div><dt>Operator keys</dt><dd>Read from the Devnet registry for each signed offer</dd></div>
        </dl></details>
      </section>
    </div>`);
  const tokens = root.querySelector<HTMLInputElement>("[data-tokens]")!;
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
    root.querySelector("[data-cap]")!.textContent = valid ? cost(count) : "";
    const schedule = root.querySelector<HTMLElement>("[data-schedule]")!;
    schedule.hidden = leases <= 1;
    schedule.textContent = leases + " deposits, one wallet approval each. The buyer waits up to an hour for " +
      "settlement and a fresh offer between them.";
    buyer?.update(valid ? count : 0, report?.offer, report?.detail ?? "");
  };
  tokens.oninput = update;
  update();
  if (!live) return () => root.replaceChildren();
  const state = root.querySelector<HTMLElement>("[data-state]")!;
  const panel = root.querySelector<HTMLElement>('[data-view="browser"]')!;
  const refresh = root.querySelector<HTMLButtonElement>("[data-refresh]")!;
  const watcher = watchWorker(new DreggFiApi(serviceSite), root, value => {
    report = value;
    state.dataset.state = value.state;
    state.textContent = value.title;
    root.querySelector("[data-time]")!.textContent = value.observed
      ? "Checked " + new Date(value.observed).toISOString().slice(11, 19) + " UTC" : "";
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
