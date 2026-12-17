import "./receipt-r1.css";
import { verifyReceipt, type Envelope, type Receipt } from "./native-r1-receipt";
import { exampleKey } from "./native-r1-pin";
import example from "./native-r1-example.json";
import type { R1Handoff } from "./receipt-handoff";

const ids = ["paid", "refund", "remaining", "source", "trust", "commitment", "model", "key",
  "summary", "legs", "outcome", "origin", "channel"] as const;

async function readFile(file: File): Promise<unknown> {
  if (!file.size || file.size > 8192) throw Error("Choose a signed R1 receipt up to 8 KiB.");
  try {
    return JSON.parse(new TextDecoder("utf-8", { fatal: true }).decode(await file.arrayBuffer()));
  } catch {
    throw Error("Could not read the receipt. Choose the JSON exported from Native R1.");
  }
}

// Verify every source using the buyer's original signature and schedule
// checks. Only a local order holding the private opening can check delivery.
export function mountR1Receipt(
  root: HTMLElement, handoff?: R1Handoff, dropped?: File, onNotice?: (file: File) => void,
): () => void {
  root.innerHTML = `
    <section class="ac-data" data-r1-receipt data-state="idle" aria-label="Native R1 receipt">
      <div class="rr-main">
        <section class="ac-sheet rr-report" id="receipt-r1-result" hidden>
          <div class="ac-title"><h2 id="receipt-r1-outcome"></h2><span id="receipt-r1-source"></span></div>
          <p id="receipt-r1-origin"></p>
          <div class="ac-metrics">
            <div><span>Workers paid</span><strong id="receipt-r1-paid"></strong></div>
            <div><span>Returned</span><strong id="receipt-r1-refund"></strong></div>
            <div><span>Buyer at close</span><strong id="receipt-r1-remaining"></strong></div>
          </div>
          <table>
            <caption id="receipt-r1-channel"></caption>
            <thead><tr><th scope="col">Worker</th><th scope="col">Groups</th>
              <th scope="col">Held</th><th scope="col">Paid</th><th scope="col">Returned</th></tr></thead>
            <tbody id="receipt-r1-legs"></tbody>
          </table>
          <p id="receipt-r1-summary"></p>
        </section>
        <form class="ac-sheet" autocomplete="off" novalidate>
          <div class="ac-title"><h2>Native R1</h2>
            <button id="receipt-r1-example" type="button">Check example</button></div>
          <p>Open the signed JSON from <a href="#buy/native">Compute → Native R1</a>.
             Use only the receipt. Keep private order files and logs off this page.</p>
          <label for="receipt-r1-file">R1 receipt file</label>
          <input type="file" id="receipt-r1-file" accept=".json,.notice,application/json">
          <small id="receipt-r1-selected"></small>
          <label for="receipt-r1-pin">Expected issuer key <span>· Optional</span></label>
          <input type="text" id="receipt-r1-pin" autocomplete="off" autocapitalize="none"
            spellcheck="false" aria-describedby="receipt-r1-help" placeholder="64 hexadecimal characters">
          <small id="receipt-r1-help">Get this key separately from the issuer. Without it, anyone can sign their own report.</small>
          <div class="ac-actions">
            <button id="receipt-r1-check" type="submit">Check file</button>
            <button id="receipt-r1-clear" type="button">Clear</button>
          </div>
          <p role="status" id="receipt-r1-status" aria-atomic="true"></p>
        </form>
      </div>
      <aside class="ac-sheet">
        <h2>Issuer and evidence</h2>
        <p id="receipt-r1-trust" hidden></p>
        <p>The Ed25519 signature covers the model, delivery commitment and accounting.
          The check compares the reported vouchers with the Lean-generated R1 schedule.</p>
        <p>No prompt or answer travels with this receipt. It cannot prove the computation,
          confirm delivery or establish ledger finality. All checks run on this device.</p>
        <dl id="receipt-r1-details" hidden>
          <dt>Issuer public key</dt><dd id="receipt-r1-key"></dd>
          <dt>Model SHA-256</dt><dd id="receipt-r1-model"></dd>
          <dt>Delivery commitment</dt><dd id="receipt-r1-commitment"></dd>
        </dl>
      </aside>
    </section>`;

  const panel = root.querySelector<HTMLElement>("[data-r1-receipt]")!;
  const el = <T extends HTMLElement = HTMLElement>(id: string) => panel.querySelector<T>("#receipt-r1-" + id)!;
  const file = el<HTMLInputElement>("file");
  const pin = el<HTMLInputElement>("pin");
  const form = panel.querySelector("form")!;
  const status = el("status");
  let generation = 0;
  let imported: Envelope | undefined = handoff?.source === "import" && !dropped ? handoff.envelope : undefined;
  let heldFile = dropped;

  function reset(message = "") {
    ++generation;
    panel.dataset.state = "idle";
    delete panel.dataset.pinned;
    for (const id of ids) el(id).replaceChildren();
    el("result").hidden = el("details").hidden = el("trust").hidden = true;
    el<HTMLButtonElement>("check").disabled = false;
    status.textContent = message;
  }

  function render(receipt: Receipt, envelope: Envelope, source: R1Handoff["source"], pinned: boolean) {
    const trust = !pinned ? "Signer unconfirmed" : source === "example" ? "Example key matched" :
      source === "local" ? "Local host key matched" : "Expected key matched";
    const settled = receipt.status === "settled";
    const paid = receipt.legs.reduce((sum, leg) => sum + leg.paid, 0);
    const returned = receipt.legs.reduce((sum, leg) => sum + leg.refund, 0);
    el("source").textContent = source === "local" ? "Local buyer" :
      source === "example" ? "Recorded example" : "Imported file";
    el("outcome").textContent = settled ? "Reported settlement" : "Reported refund";
    el("origin").textContent = trust + " · Local D12 test units";
    el("paid").textContent = paid + " units";
    el("refund").textContent = returned + " units";
    el("remaining").textContent = receipt.remaining + " units";
    el("channel").textContent = "Ternary Bonsai 2B · " + receipt.profile + " · " +
      (receipt.transport === "peer" ? "Peer" : "Local") + " worker";
    for (const leg of receipt.legs) {
      const row = document.createElement("tr");
      for (const value of [leg.worker, leg.ticks + "/" + leg.capacity, leg.paid + leg.refund, leg.paid, leg.refund]) {
        const cell = document.createElement(row.children.length ? "td" : "th");
        if (!row.children.length) cell.scope = "row";
        cell.textContent = String(value);
        row.append(cell);
      }
      el("legs").append(row);
    }
    el("summary").textContent = (settled
      ? "Each group covers 24 projections. Only the final cumulative voucher per worker counts."
      : "The hold expired without a paid group. The buyer recovered the full deposit.") +
      " Buyer " + (receipt.remaining + paid) + " → " + receipt.remaining +
      " · Vault " + receipt.before + " → " + receipt.after + ".";
    el("trust").textContent = trust;
    el("key").textContent = envelope.public_key;
    el("model").textContent = receipt.model_sha256;
    el("commitment").textContent = receipt.commitment;
    el("result").hidden = el("details").hidden = el("trust").hidden = false;
    panel.dataset.pinned = String(pinned);
    panel.dataset.state = "verified";
    status.textContent = trust + ". Signature and schedule checked. This is an issuer report.";
  }

  async function check(source: R1Handoff["source"], envelope?: Envelope, expected?: string) {
    reset("Checking signature and schedule…");
    const id = generation;
    panel.dataset.state = "checking";
    el<HTMLButtonElement>("check").disabled = true;
    try {
      if (expected !== undefined && !/^[a-f0-9]{64}$/.test(expected)) {
        throw Error("Enter the expected issuer key as 64 hexadecimal characters.");
      }
      const selected = heldFile ?? file.files?.[0];
      if (!envelope && !selected) throw Error("Choose a signed R1 receipt or check the example.");
      const value = envelope ?? await readFile(selected!);
      if (id !== generation) return;
      const receipt = await verifyReceipt(value, expected);
      if (id !== generation) return;
      render(receipt, value as Envelope, source, expected !== undefined);
    } catch (error) {
      if (id !== generation) return;
      panel.dataset.state = "error";
      status.textContent = error instanceof Error ? error.message : "Could not verify the receipt.";
    } finally {
      if (id === generation) el<HTMLButtonElement>("check").disabled = false;
    }
  }

  function clear() {
    heldFile = imported = undefined;
    form.reset();
    el("selected").textContent = "";
    reset();
  }
  file.onchange = () => {
    heldFile = imported = undefined;
    el("selected").textContent = "";
    const selected = file.files?.[0];
    reset();
    if (selected?.name.toLowerCase().endsWith(".notice")) onNotice?.(selected);
  };
  pin.oninput = () => reset();
  form.onsubmit = event => {
    event.preventDefault();
    void check("import", imported, pin.value.trim().toLowerCase() || undefined);
  };
  el("example").onclick = () => {
    clear();
    void check("example", example, exampleKey);
  };
  el("clear").onclick = () => { clear(); file.focus(); };

  if (dropped) {
    el("selected").textContent = "Dropped receipt selected. Enter a trusted key to recheck its issuer.";
    void check("import");
  } else if (handoff) {
    if (imported) {
      el("selected").textContent = "Using the receipt opened in Compute.";
      pin.value = handoff.expected ?? "";
    }
    void check(handoff.source, handoff.envelope, handoff.expected);
  }
  return () => { clear(); root.replaceChildren(); };
}
