import { leaseTokens, offerCurrent, tokenPrice, type WorkerReport } from "../inference-offer";
import { VaultWasm } from "../vault";
import { createHardwarePasskey, hasHardwarePasskey, unlockHardwarePasskey } from "../webauthn_prf";
import { MAX_FEE, sessionWallet, walletReserve, wallets, type FundingWallet } from "./funding";
import { payment, paymentStorage, type PaymentStorage } from "./payment";
import { BuyerRuntime, compileBuyer } from "./runtime";
import { buy, listOrders, type BuyerOrder } from "./session";
import { forgetAnswer, recoverAnswer } from "./private-recovery";
import { exportPending, importPending } from "./portable";
import pins from "../flows/service-pins.json";
import { ethAmount, ethNetwork, type EthPins } from "./eth-pins";
import { connectEth, ethBalance, type EthPayer } from "./eth-payment";
import { displayOrder, downloadFile } from "./order-view";
import { checkFile, deleteModel, loadModel, ModelError, modelSize } from "./model-loader";

const price = (value: number) => value.toLocaleString("en-US") + " lamports";

function layout(weights: string, eth?: EthPins) {
  return `
    <div class="cp-line cp-next">
      <span data-next></span>
      <button type="button" data-history-jump>Saved orders ↓</button>
    </div>
    <div class="cp-model">
      <div class="cp-line">
        <h2>Local model</h2>
        <div class="cp-row">
          <a href="https://huggingface.co/prism-ml/Ternary-Bonsai-2-2B-gguf" target="_blank" rel="noopener noreferrer">Bonsai by Prism ML ↗</a>
          <a href="/models/LICENSE" target="_blank" rel="noopener noreferrer">License</a>
          <a href="/models/NOTICE.txt" target="_blank" rel="noopener noreferrer">Notices</a>
        </div>
      </div>
      <div class="cp-row cp-model-buttons">
        <button type="button" data-load-model aria-describedby="cp-cache">Load model · 429 MB</button>
        <button type="button" data-delete-model>Delete cached model</button>
        <button type="button" data-cancel-model hidden>Cancel</button>
      </div>
      <p id="cp-cache">Uses a verified copy or downloads and caches the model in this browser. The browser may evict it.</p>
      <div class="cp-line">
        <label for="cp-file">Or use a local GGUF</label>
        <a href="${weights}" target="_blank" rel="noopener noreferrer">Download manually ↗</a>
      </div>
      <input type="file" data-model id="cp-file" accept=".gguf" autocomplete="off">
      <progress data-model-progress max="${modelSize}" value="0" aria-label="Model bytes" hidden></progress>
      <p data-hash role="status"></p>
      <label class="cp-row" data-gpu-control hidden>
        <input type="checkbox" data-gpu autocomplete="off" aria-describedby="cp-gpu-note">
        Use this device’s GPU for private checks
      </label>
      <p id="cp-gpu-note" data-gpu-note hidden>Only use a trusted GPU and driver. They process private verification data.
        On an M2 Max in Chrome, first preparation took about 84 seconds with WebGPU and 9½ minutes on CPU.
        Times vary. If WebGPU is unavailable, preparation starts on the CPU.</p>
    </div>
    <div class="cp-prompt">
      <div class="cp-line"><h2><label for="cp-prompt">Prompt</label></h2><span data-length></span></div>
      <textarea id="cp-prompt" data-local-prompt rows="3" autocomplete="off" autocorrect="off" autocapitalize="off"
        spellcheck="false" translate="no" maxlength="16384" placeholder="Enter text to continue"></textarea>
      <div class="cp-line">
        <button type="button" data-prepare disabled>Prepare locally</button>
        <p data-preparation role="status">1–256 tokens · No payment</p>
      </div>
    </div>
    <section class="cp-account">
      <div class="cp-line">
        <h2>Buyer passkey</h2>
        <div class="cp-row" data-locked>
          <button type="button" data-unlock>Unlock</button>
          <button type="button" data-create>Create passkey</button>
        </div>
        <button type="button" data-lock hidden>Lock buyer</button>
      </div>
      <p data-identity>Unlock with your DreggFi passkey to reopen orders and check deposits in this browser.
        You can check a saved order without loading the model.</p>
      <div data-account hidden>
        <div class="cp-line">
          <h2><label for="cp-wallet">${eth ? ethNetwork(eth) : "Devnet"} payer</label></h2>
          <div class="cp-row">
            <select id="cp-wallet" data-wallet></select>
            <button type="button" data-connect>Connect</button>
          </div>
        </div>
        <p data-temporary hidden>The temporary address loses access to all remaining funds on reload or tab close. Use Devnet SOL only.</p>
        <div data-payer hidden>
          <code data-address></code>
          <div class="cp-line"><p data-balance role="status"></p>
            <div class="cp-row">
              ${eth ? '<a href="#sepolia">Ethereum wallet</a>' :
                '<a href="https://faucet.solana.com/" target="_blank" rel="noopener noreferrer">Devnet faucet ↗</a>'}
              <button type="button" data-refresh-balance>Check balance</button>
            </div>
          </div>
        </div>
      </div>
    </section>
    <div class="cp-pay">
      <p data-cost></p>
      <p data-recovery-note hidden>Keep the original prompt for recovery. This browser does not save it.
        It keeps the encrypted recovery key until it saves the answer or you delete the key.</p>
      <p data-availability></p>
      <p data-need></p>
      <div class="cp-line">
        <button type="button" data-fund disabled>Fund and run</button>
        <button type="button" data-stop hidden>Stop</button>
        <span role="status" data-task></span>
      </div>
      <p role="alert" data-failure></p>
    </div>
    <section class="cp-orders" data-orders hidden>
      <div class="cp-line">
        <h2><label for="cp-history">Local orders</label></h2>
        <select id="cp-history" data-history></select>
      </div>
      <details>
        <summary>Recover from another device</summary>
        <p>Use a recovery file created under this passkey. You’ll also need the original prompt.
          You can restore one pending answer without connecting a payer.</p>
        <label>Import encrypted recovery <input type="file" data-import-query autocomplete="off"></label>
      </details>
      <div data-result></div>
    </section>`;
}

type Account = { vault?: VaultWasm; storage: PaymentStorage };
async function clearVault(vault?: VaultWasm) {
  if (!vault) return;
  try { await vault.clear(); }
  finally { vault.dispose(); }
}

async function openAccount(create: boolean, signal: AbortSignal, ethereum: boolean): Promise<Account> {
  if (create && hasHardwarePasskey()) throw new Error("Use the existing passkey.");
  const secret = await (create ? createHardwarePasskey() : unlockHardwarePasskey());
  try {
    signal.throwIfAborted();
    const storage = await paymentStorage(secret.prf);
    if (ethereum) return { storage };
    // Only open notes and derive leases here. The buyer doesn't need a
    // competing pool of proof workers alongside the Bonsai runtime.
    const vault = await VaultWasm.load({ threads: 1 });
    try {
      signal.throwIfAborted();
      await vault.open(secret.prf);
      signal.throwIfAborted();
      return { vault, storage };
    } catch (error) {
      await clearVault(vault);
      throw error;
    }
  } finally {
    secret.prf.fill(0);
  }
}

export function mountBuyer(panel: HTMLElement, quantity: HTMLInputElement, weights: string, eth?: EthPins) {
  const html = layout(weights, eth);
  panel.innerHTML = eth ? html.replace(/(id|for|aria-describedby)="cp-/g, '$1="eth-cp-') : html;
  const get = <T extends HTMLElement = HTMLElement>(name: string) => panel.querySelector<T>(`[data-${name}]`)!;
  const button = (name: string) => get<HTMLButtonElement>(name);
  const show = (name: string, text: string) => { get(name).textContent = text; };
  const model = get<HTMLInputElement>("model");
  const meter = get<HTMLProgressElement>("model-progress");
  const gpu = get<HTMLInputElement>("gpu");
  gpu.checked = false;
  get("gpu-control").hidden = !("gpu" in navigator);
  const prompt = get<HTMLTextAreaElement>("local-prompt");
  const choices = get<HTMLSelectElement>("wallet");
  const history = get<HTMLSelectElement>("history");
  const lifetime = new AbortController();
  const { signal } = lifetime;
  let count = 0;
  let offer: WorkerReport["offer"];
  let busy = false;
  let loading: AbortController | undefined;
  let fromCache = false;
  let preparing: AbortController | undefined;
  let operation: AbortController | undefined;
  let buying = false;
  let checked: File | undefined;
  let runtime: BuyerRuntime | undefined;
  let prepared: string | undefined;
  let account: Account | undefined;
  let payer: FundingWallet | EthPayer | undefined;
  let funds: { balance: bigint; reserve: bigint } | undefined;
  let orders: BuyerOrder[] = [];
  let selected: BuyerOrder | undefined;

  const providers = eth ? [] : wallets();
  for (const [index, provider] of providers.entries()) choices.add(new Option(provider.name, String(index)));
  if (eth) choices.add(new Option("Ethereum wallet", "ethereum"));
  else choices.add(new Option("Temporary address", "temporary"));

  // Jump to the existing controls without invoking the authenticator, loading
  // a model or making a network request. The same shortcut works after unlock.
  button("history-jump").onclick = () => {
    const target = !account ? button("unlock") : !buying && orders.length ? history : get("result");
    target.scrollIntoView({ block: "center" });
    target.focus({ preventScroll: true });
  };
  get("result").tabIndex = -1;

  function draw() {
    if (signal.aborted) return;
    const bytes = new TextEncoder().encode(prompt.value).byteLength;
    const usable = bytes > 0 && bytes <= 16384;
    const ready = prepared === prompt.value && !!runtime;
    const fee = Math.ceil(count / leaseTokens) * MAX_FEE;
    const cap = count * tokenPrice;
    const required = eth ? BigInt(eth.unit_price) * BigInt(count * 4)
      : BigInt(cap + fee) + (funds?.reserve ?? 0n);
    const short = !!funds && (eth ? funds.balance <= required : funds.balance < required);
    prompt.disabled = gpu.disabled = busy || !!preparing;
    model.disabled = button("load-model").disabled = button("delete-model").disabled =
      busy || !!preparing || !!loading;
    if (fromCache) button("load-model").disabled = true;
    button("load-model").textContent = fromCache ? "Model loaded" : "Load model · 429 MB";
    button("delete-model").hidden = !!loading || !navigator.storage?.getDirectory;
    button("cancel-model").hidden = !loading;
    button("cancel-model").disabled = !!loading?.signal.aborted;
    get("gpu-note").hidden = !gpu.checked;
    quantity.disabled = buying;
    get("locked").hidden = !!account;
    get("account").hidden = button("lock").hidden = !account;
    button("create").hidden = !!account || hasHardwarePasskey();
    button("create").disabled = button("unlock").disabled = busy;
    button("lock").disabled = busy || !!preparing;
    choices.disabled = history.disabled = busy;
    get<HTMLInputElement>("import-query").disabled = busy || !!preparing;
    get("temporary").hidden = choices.value !== "temporary";
    get("availability").hidden = buying;
    get("payer").hidden = !payer;
    button("connect").disabled = button("refresh-balance").disabled = busy;
    button("connect").hidden = !!payer;
    button("prepare").disabled = busy || !!preparing || !checked || !usable || ready;
    button("fund").disabled = busy || !!preparing || !ready || !count || !account || !payer || !funds ||
      short || !offer || !offerCurrent(offer);
    show("next", buying ? "Order running · keep this tab open" :
      !count ? "Choose a valid token count" :
      loading ? "Checking model…" : !checked ? "Load the model or choose a local GGUF" :
      !usable ? "Enter a prompt of up to 16,384 bytes" :
      preparing ? "Preparing private checks…" : !ready ? "Prepare your prompt locally" :
      !account ? "Open the buyer with a passkey" : !payer ? "Connect a payer" :
      !funds ? "Check the payer balance" : short ? "Check the required balance below" :
      busy ? "Buyer busy" : button("fund").disabled ? "Waiting for a fresh offer" :
      "Ready · review the deposit and fees below");
    button("history-jump").disabled = busy && !buying;
    button("history-jump").textContent = buying ? "View order ↓" : "Saved orders ↓";
    button("stop").hidden = !operation && !preparing;
    button("stop").disabled = !!(operation ?? preparing)?.signal.aborted;
    button("stop").textContent = preparing ? "Stop preparation" : buying ? "Stop order" : "Stop recovery";
    get("recovery-note").hidden = count !== 1;
    button("fund").textContent = count ? "Fund and run · " +
      (eth ? ethAmount(required) + " + gas" : "up to " + price(cap + fee)) : "Fund and run";
    show("length", bytes.toLocaleString("en-US") + " / 16,384 bytes");
    prompt.setAttribute("aria-invalid", String(bytes > 16384));
    show("cost", count && eth ? ethAmount(required) + " in public deposits. Review gas in your wallet for each lease." :
      count ? price(cap) + " in deposits + up to " + price(fee) + " in network fees. Keep Compute open during the run." : "");
    show("need", short ? "Payer needs " + (eth ? ethAmount(required) + " plus gas." :
      price(Number(required)) + " including its rent reserve.") : "");
    if (payer) {
      show("address", payer.address);
      show("balance", !funds ? "Balance unknown" : eth ? ethAmount(funds.balance) + " balance" :
        price(Number(funds.balance)) + " balance · " + price(Number(funds.reserve)) + " reserve");
    }
    get("orders").hidden = !account;
    history.hidden = orders.length === 0;
    for (const control of panel.querySelectorAll<HTMLButtonElement>("[data-result] button"))
      control.disabled = busy || !!preparing;
  }

  // Allow opening the vault or connecting a payer while the buyer builds
  // its initial sketches. Serialize the account's operations with each other.
  async function task(title: string, failure: string, work: () => Promise<void>) {
    if (busy || signal.aborted) return;
    busy = true;
    show("task", title);
    show("failure", "");
    draw();
    try {
      await work();
    } catch {
      if (!signal.aborted) show("failure", failure);
    } finally {
      const finished = buying;
      busy = false;
      operation = undefined;
      buying = false;
      show("task", "");
      draw();
      if (finished && selected && account && !signal.aborted) renderResult();
    }
  }

  function forgetModel() {
    prepared = undefined;
    runtime?.dispose();
    runtime = undefined;
  }
  // The order store and the chain wallet have separate passkey sessions.
  // Keep a way back to each unlocked buyer even on a different chain.
  function announceBuyer(unlocked: boolean) {
    document.dispatchEvent(new CustomEvent("dregg-buyer", {
      detail: { network: eth ? "ethereum" : "solana", unlocked },
    }));
  }
  function forgetAccount() {
    const closing = account;
    if (closing) announceBuyer(false);
    account = payer = funds = selected = undefined;
    orders = [];
    history.replaceChildren();
    get("result").replaceChildren();
    show("address", "");
    if (closing) void clearVault(closing.vault).catch(() => {
      if (!signal.aborted) show("failure", "Could not clear the passkey vault. Reload this tab.");
    });
  }
  function resetPrompt() {
    prepared = undefined;
    show("preparation", "1–256 tokens · No payment");
    draw();
  }
  prompt.oninput = resetPrompt;
  gpu.onchange = () => {
    forgetModel();
    resetPrompt();
  };
  function resetFile() {
    checked = undefined;
    fromCache = false;
    forgetModel();
    resetPrompt();
  }
  function progress(label: string, bytes: number) {
    meter.hidden = false;
    meter.value = bytes;
    show("hash", label + " · " + Math.floor(bytes * 100 / modelSize) + "%");
  }
  async function selectFile(file?: File) {
    if (model.disabled || signal.aborted) return;
    resetFile();
    loading = new AbortController();
    const cancel = loading.signal;
    draw();
    show("hash", file ? "Checking file…" : "Checking browser cache…");
    try {
      if (file) {
        if (!await checkFile(file, cancel, progress))
          throw new ModelError("Wrong model. Choose the 429,183,456-byte PTQ1_0 GGUF.");
        checked = file;
        show("hash", "SHA-256 matched · Ternary Bonsai 2B");
      } else {
        model.value = "";
        const loaded = await loadModel(cancel, progress);
        cancel.throwIfAborted();
        fromCache = loaded.source !== "temporary";
        checked = loaded.file;
        const location = loaded.source === "temporary" ? "Tab only · cache unavailable" :
          loaded.source === "cached" ? "Loaded from browser cache" : "Saved in browser cache";
        show("hash", "SHA-256 matched · " + location);
      }
    } catch (error) {
      show("hash", cancel.aborted ? "Model loading cancelled." : error instanceof ModelError ? error.message :
        file ? "Cannot read this file. Choose the pinned GGUF again." :
          "Could not load the model. Retry or select a local GGUF.");
    } finally {
      loading?.abort();
      loading = undefined;
      meter.hidden = true;
      draw();
    }
  }
  model.onchange = () => {
    const file = model.files?.[0];
    if (file) void selectFile(file);
    else { resetFile(); show("hash", ""); }
  };
  button("load-model").onclick = () => void selectFile();
  button("cancel-model").onclick = () => {
    loading?.abort();
    draw();
  };
  button("delete-model").onclick = () => void task("Deleting cached model…", "Cannot remove the cached model. Retry when other tabs have closed.", async () => {
    if (fromCache) resetFile();
    const removed = await deleteModel();
    show("hash", (removed ? "Cached model deleted." : "No cached model found.") +
      (checked ? " The selected file is still ready." : ""));
  });
  button("prepare").onclick = async () => {
    const file = checked;
    if (!file || button("prepare").disabled) return;
    preparing = new AbortController();
    const cancel = preparing.signal;
    draw();
    const text = prompt.value;
    try {
      if (fromCache) {
        try { await file.slice(0, 1).arrayBuffer(); }
        catch {
          resetFile();
          show("hash", "Cached model unavailable. Load the model again or choose a local GGUF.");
          return;
        }
        cancel.throwIfAborted();
      }
      if (!runtime) {
        show("preparation", "Loading browser buyer…");
        const wasm = await compileBuyer();
        cancel.throwIfAborted();
        runtime = new BuyerRuntime(wasm, file);
      }
      let device = "CPU";
      runtime.onProgress = ({ phase, bytes, backend }) => {
        if (backend) device = backend === "webgpu" ? "WebGPU" : "CPU";
        const size = Math.floor(bytes / 1e6) + " MB";
        show("preparation", phase === "model" ? "Reading model · " + size : device + " · Building private checks · " + size);
      };
      show("preparation", "Preparing private checks. The first run can take several minutes.");
      await runtime.prepare(text, { webgpu: gpu.checked });
      cancel.throwIfAborted();
      delete runtime.onProgress;
      prepared = text;
      show("preparation", "Ready · local checks prepared · " + device);
    } catch {
      forgetModel();
      show("preparation", cancel.aborted ? "Preparation stopped." : gpu.checked ?
        "Preparation failed. Disable WebGPU to retry on the CPU." :
        "Preparation failed. Check the prompt length, model and available memory.");
    } finally {
      preparing = undefined;
      draw();
    }
  };

  function renderResult() {
    if (!selected || !account) {
      show("result", "No saved orders for this passkey in this browser.");
      return;
    }
    displayOrder(get("result"), selected, account, signal, buying, task, recover, forget, transfer);
  }
  const archive = get<HTMLInputElement>("import-query");
  archive.onchange = () => {
    const file = archive.files?.[0];
    archive.value = "";
    if (!account || !file || archive.disabled || signal.aborted) return;
    const { storage } = account;
    void task("Opening encrypted recovery…", "Could not import. Check the passkey, file, network and whether this order is already saved here.", async () => {
      const order = await importPending(storage, file, eth ?? pins, signal);
      if (!signal.aborted) record(order);
    });
  };
  function transfer() {
    const order = selected;
    if (!order?.pending || !account || busy || preparing || signal.aborted) return;
    const { storage } = account;
    void task("Preparing encrypted recovery…", "Could not export the private query.", async () => {
      const bundle = await exportPending(storage, order, signal);
      signal.throwIfAborted();
      downloadFile("bonsai-recovery.bin", bundle);
    });
  }
  function forget() {
    const order = selected;
    if (!order?.pending || !account || busy || preparing || signal.aborted) return;
    if (!window.confirm("Permanently delete this browser’s recovery key and saved reply for the order? Previously exported copies can still be used on another device. Payments and receipts will remain unchanged.")) return;
    const { storage } = account;
    void task("Deleting the private query…", "Could not delete the private query. Check whether another tab is using the buyer.", async () => {
      const result = await forgetAnswer(storage, order, signal);
      if (!signal.aborted) record(result);
    });
  }
  function recover(reply?: File) {
    const order = selected;
    if (!order?.pending || !account || busy || preparing || signal.aborted) return;
    if (!checked || loading) {
      show("failure", "Load the pinned model or choose a local GGUF to recover your answer.");
      button("load-model").focus();
      return;
    }
    if (!prompt.value) {
      show("failure", "Enter the original prompt to unlock the saved reply.");
      prompt.focus();
      return;
    }
    if (!order.pending.replyPin && !reply) {
      show("failure", "This device saved the query only. Attach its signed reply to continue.");
      get("result").querySelector<HTMLInputElement>("input[type=file]")?.focus();
      return;
    }
    const { storage } = account;
    const file = checked;
    const text = prompt.value;
    void task("Verifying the saved reply…", "Could not recover the answer. Check the original prompt, signed reply and model.", async () => {
      operation = new AbortController();
      const stop = AbortSignal.any([operation.signal, signal]);
      forgetModel();
      resetPrompt();
      const wasm = await compileBuyer();
      stop.throwIfAborted();
      const reader = new BuyerRuntime(wasm, file);
      const cancel = () => reader.dispose();
      stop.addEventListener("abort", cancel, { once: true });
      try {
        const result = await recoverAnswer(storage, order, reader, text, stop, reply);
        if (!signal.aborted) record(result);
      } finally {
        stop.removeEventListener("abort", cancel);
        reader.dispose();
      }
    });
  }
  function select(order: BuyerOrder | undefined) {
    selected = order;
    if (order) history.value = order.orderId;
    renderResult();
  }
  function orderOption(order: BuyerOrder) {
    const quantity = order.tokens === 1 ? "1 token" : order.tokens + " tokens";
    const origin = order.archived ? " · imported" : "";
    return new Option(new Date(order.created).toLocaleString() + " · " + quantity + origin, order.orderId);
  }
  function record(order: BuyerOrder) {
    const index = orders.findIndex(o => o.orderId === order.orderId);
    if (index === -1) {
      orders.unshift(order);
      history.add(orderOption(order), 0);
    } else orders[index] = order;
    history.hidden = false;
    select(order);
  }
  history.onchange = () => select(orders.find(order => order.orderId === history.value));
  for (const name of ["create", "unlock"]) {
    button(name).onclick = () => void task("Opening passkey…", "Could not open buyer. Check passkey PRF and browser storage.", async () => {
      const opened = await openAccount(name === "create", signal, !!eth);
      try {
        const saved = await listOrders(opened.storage, !!eth);
        signal.throwIfAborted();
        account = opened;
        announceBuyer(true);
        orders = saved;
        for (const order of orders) history.add(orderOption(order));
        select(orders[0]);
        show("identity", "Buyer unlocked · Outputs and receipts stay encrypted in this browser between visits.");
      } catch (error) {
        if (account === opened) forgetAccount();
        else await clearVault(opened.vault);
        throw error;
      }
    });
  }
  button("lock").onclick = () => {
    forgetAccount();
    prompt.value = "";
    forgetModel();
    show("identity", "Unlock with the same passkey to open saved orders.");
    resetPrompt();
  };
  async function balance() {
    funds = undefined;
    draw();
    if (!payer) return;
    if ("provider" in payer) {
      const balance = await ethBalance(payer);
      signal.throwIfAborted();
      funds = { balance, reserve: 0n };
      return;
    }
    const [balance, reserve] = await Promise.all([payer.balance(signal), walletReserve(signal)]);
    signal.throwIfAborted();
    funds = { balance: BigInt(balance), reserve: BigInt(reserve) };
  }
  choices.onchange = () => {
    payer = funds = undefined;
    draw();
  };
  const walletError = eth ? "Select " + ethNetwork(eth) + " and the payer account in your browser wallet, then reconnect."
    : "Cannot connect or check this Devnet payer.";
  button("connect").onclick = () => void task("Connecting payer…", walletError, async () => {
    payer = eth ? await connectEth() : await (choices.value === "temporary" ? sessionWallet() : providers[Number(choices.value)]!.connect());
    signal.throwIfAborted();
    await balance();
  });
  button("refresh-balance").onclick = () => void task("Checking balance…", walletError, async () => {
    try { await balance(); }
    catch (error) { if (eth) payer = undefined; throw error; }
  });
  button("fund").onclick = () => {
    if (!offer || !offerCurrent(offer) || button("fund").disabled || prepared !== prompt.value ||
        quantity.valueAsNumber !== count || !account || !payer || !runtime) return;
    const common = { tokens: count, prompt: prepared, runtime, storage: account.storage };
    const request = eth && "provider" in payer
      ? { ...common, maxWei: BigInt(count * 4) * BigInt(eth.unit_price), payer }
      : !eth && account.vault && "deposit" in payer
        ? { ...common, maxLamports: count * tokenPrice, fund: payment(account.vault, payer, account.storage) }
        : undefined;
    if (!request) return;
    void task("", "Order interrupted. Check saved deposits before funding another order.", async () => {
      operation = new AbortController();
      buying = true;
      draw();
      show("task", "Starting order…");
      try {
        const result = await buy({
          ...request, signal: operation.signal,
          onProgress: order => {
            if (signal.aborted) return;
            show("task", "");
            record(order);
          },
        });
        if (!signal.aborted) record(result);
      } finally {
        if (operation.signal.aborted) forgetModel();
        prepared = undefined;
        funds = undefined;
        show("preparation", "Prepare again to start a new order.");
      }
    });
  };
  button("stop").onclick = () => {
    operation?.abort();
    preparing?.abort();
    if (preparing) forgetModel();
    draw();
  };

  const warn = (e: BeforeUnloadEvent) => {
    if (buying) { e.preventDefault(); e.returnValue = true; }
  };
  window.addEventListener("beforeunload", warn, { signal });
  draw();
  return {
    update(tokens: number, current: WorkerReport["offer"], availability: string) {
      count = tokens;
      offer = current;
      show("availability", offer ? "" : availability);
      draw();
    },
    dispose() {
      lifetime.abort();
      loading?.abort();
      operation?.abort();
      preparing?.abort();
      forgetModel();
      forgetAccount();
      prompt.value = "";
      model.value = "";
      quantity.disabled = false;
    },
  };
}
