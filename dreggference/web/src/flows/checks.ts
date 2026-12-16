import { bytesToHex, hexToBytes } from "../encoding";
import { capturedCosts, inspect, SAMPLE, type Capture } from "../coreceipt";
import { replay } from "../replay-proof";
import type { Archive } from "../stage";
import { mountHistoryCheck } from "./history-check";
import { paymentBatch, number } from "./records";
import { mountComputeCheck } from "./compute-check";
import { mountMarketCheck } from "./market-check";
import { mountPermissionCheck } from "./permission-check";
import cashOuts from "../../../../docs/notes/p3-batch-cash-out.json";
import pairedExits from "../../../../docs/notes/p3-paired-exits.json";
import changeDelivery from "../../../../docs/notes/p3-change-joint.json";
import splitDelivery from "../../../../docs/notes/p3-split-delivery.json";
import osaka from "./osaka.json";

declare global {
  interface Window {
    DREGG_FILES?: Record<string, string>;
  }
}
const decode = (s: string) => Uint8Array.from(atob(s), (c) => c.charCodeAt(0));
async function asset(key: string): Promise<Uint8Array<ArrayBuffer>> {
  const packed = window.DREGG_FILES?.[key];
  if (packed) return decode(packed);
  const response = await fetch("/" + key);
  if (!response.ok || response.headers.get("Content-Type")?.includes("text/html"))
    throw Error("Missing " + key);
  return new Uint8Array(await response.arrayBuffer());
}
function status(out: HTMLOutputElement, message: string, kind = "") {
  out.textContent = message;
  out.dataset.status = kind;
}
const problem = (e: unknown) => (e instanceof Error ? e.message : "Unexpected error");

function swapCheck(root: HTMLElement) {
  root.innerHTML = `<h3>Test the proof</h3>
    <p>Check the original payment or change the amount by just one lamport.</p>
    <div class="proof-controls">
      <label>Received · wSOL<input type="text" id="amount" inputmode="decimal" value="0.094965947" autocomplete="off" maxlength="21"></label>
      <button type="button" class="primary" id="check">Verify proof <span aria-hidden="true">↗</span></button>
      <button type="button" id="change">Add 1 lamport</button>
      <button type="button" class="plain" id="restore">Reset</button>
    </div>
    <output aria-live="polite">Ready to check the 224,106-byte proof in your browser.</output>
    <details><summary>Inspect the 80-byte receipt</summary><code></code><p class="subtle">The middle 32 bytes after the tag and key identify the original payment statement. Editing the amount changes that statement.</p><a download="coreceipt-proof.bin">Download proof ↓</a></details>`;
  const amount = root.querySelector("input")!;
  const out = root.querySelector("output")!;
  const btn = root.querySelector<HTMLButtonElement>("#check")!;
  const link = root.querySelector("a")!;
  const code = root.querySelector("code")!;
  link.href = window.DREGG_FILES
    ? "data:application/octet-stream;base64," + window.DREGG_FILES["coreceipt-proof.bin"]
    : "/coreceipt-proof.bin";
  function parse() {
    const m = /^(\d{1,11})(?:\.(\d{1,9}))?$/.exec(amount.value.trim());
    if (!m) return;
    const v = BigInt(m[1]!) * 1000000000n + BigInt((m[2] || "").padEnd(9, "0"));
    return v < 2n ** 64n ? v : undefined;
  }
  const validated = async () => {
    const [a, b] = await Promise.all([asset("coreceipt-devnet.json"), asset("coreceipt-cost.json")]);
    const json = (input: Uint8Array) => JSON.parse(new TextDecoder().decode(input));
    const data = json(a) as Capture;
    const cost = capturedCosts(data.history, json(b) as Archive, data.transaction.meta.fee);
    const fill = inspect(data.transaction, data.pool, SAMPLE);
    if (
      !cost ||
      fill.buy !== 94965947n ||
      fill.minimum !== 80000000n ||
      fill.sold !== 15000000n ||
      data.history.length !== 372 ||
      data.transaction.slot !== 532690412 ||
      fill.proofBytes !== 224106
    )
      throw Error("Archive disagrees with the displayed swap");
    code.textContent = fill.receipt;
    return { fill, cost };
  };
  void validated().catch((e) => status(out, problem(e), "error"));
  function edit() {
    const v = parse();
    btn.disabled = v === undefined;
    status(
      out,
      v === undefined
        ? "Enter a nonnegative wSOL amount with up to 9 decimal places."
        : v === 94965947n
          ? "Ready to check the 224,106-byte proof in your browser."
          : v >= 80000000n
            ? "This amount still meets the minimum. Verify it against the original proof."
            : "This amount falls below the order’s minimum.",
    );
  }
  amount.oninput = edit;
  root.querySelector<HTMLButtonElement>("#restore")!.onclick = () => {
    amount.value = "0.094965947";
    edit();
  };
  root.querySelector<HTMLButtonElement>("#change")!.onclick = () => {
    const v = (parse() ?? 94965947n) + 1n;
    amount.value = v / 1000000000n + "." + (v % 1000000000n).toString().padStart(9, "0");
    edit();
  };
  btn.onclick = async () => {
    const v = parse();
    if (v === undefined) return;
    const controls = root.querySelectorAll<HTMLInputElement | HTMLButtonElement>("input,button");
    controls.forEach((c) => (c.disabled = true));
    status(out, "Checking the recorded transaction, key and proof…");
    try {
      const [{ fill, cost }, wasm, vk, proof] = await Promise.all([
        validated(),
        asset("dregg_explorer.wasm"),
        asset("coreceipt-vk.bin"),
        asset("coreceipt-proof.bin"),
      ]);
      if (bytesToHex(new Uint8Array(await crypto.subtle.digest("SHA-256", proof))) !== cost.sha256)
        throw Error("Proof checksum mismatch");
      const candidate = fill.rootFor(v);
      const trial = hexToBytes(fill.receipt, 80);
      trial.set(hexToBytes(candidate, 32), 40);
      const receipt = bytesToHex(trial);
      const result = await replay(wasm.buffer, receipt, vk, proof);
      if (result < 0) throw Error("Verifier could not read the key or proof");
      if (result === 0 && candidate === fill.expected)
        status(out, "Verified · The proof matches the original receipt and amount.", "ok");
      else if (result !== 0 && candidate !== fill.expected)
        status(out, "Rejected · The changed amount no longer matches the proved payment.", "refused");
      else status(out, "Inconsistent proof result. Check the recorded inputs.", "error");
    } catch (e) {
      status(out, "Check unavailable · " + problem(e), "error");
    } finally {
      controls.forEach((c) => (c.disabled = false));
    }
  };
}

function historyCheck(root: HTMLElement, run: string) {
  const mask = run.endsWith("refund") ? 2 : 1;
  root.innerHTML = `<h3>Check a historical ${mask === 2 ? "absence" : "payment"}</h3>
    <p>This separate local capture starts at block 74. Trace ${mask === 2 ? "48 links to an empty order slot at block 26" : "64 links to the note published at block 10"}.</p>
    <div class="buttons"><button>Verify history</button><button>Change block 42 &amp; verify</button></div>
    <output>Ready to check the archive against the supplied block hash.</output>
    <small>Assumes the recorded checkpoint. This checks execution evidence only. It cannot choose the canonical chain, pay a solver or issue a refund.</small>`;
  const out = root.querySelector("output")!;
  const buttons = root.querySelectorAll("button");
  buttons.forEach(
    (button, index) =>
      (button.onclick = async () => {
        buttons.forEach((b) => (b.disabled = true));
        status(out, "Checking headers and evidence…");
        try {
          let result = "",
            bytes = 0,
            changed = false;
          const desk = {
            read(key: number, ptr: number, max: number) {
              const b64 = osaka[key];
              if (!b64) return 0;
              const b = decode(b64);
              if (b.length > max) return 0;
              if (index === 1 && key === 42) {
                b[b.length - 1] = b[b.length - 1]! ^ 1;
                changed = true;
              }
              new Uint8Array(api.memory.buffer, ptr, b.length).set(b);
              if (key >= 3) bytes += b.length;
              return b.length;
            },
            report(ptr: number, len: number) {
              result = new TextDecoder().decode(new Uint8Array(api.memory.buffer, ptr, len));
            },
          };
          const module = await WebAssembly.instantiate((await asset("dregg_history.wasm")).buffer, { desk });
          const api = module.instance.exports as unknown as {
            memory: WebAssembly.Memory;
            query: (mask: number, limit: number, execute: boolean) => number;
          };
          const ok = api.query(mask, 64, true);
          if (index === 1 && (!changed || ok)) throw Error("Changed header check was inconclusive");
          status(
            out,
            (ok ? "Verified · " : "Rejected · ") + result + " · " + number(bytes) + " B read",
            ok ? "ok" : "refused",
          );
        } catch (e) {
          status(out, "Check unavailable · " + problem(e), "error");
        } finally {
          buttons.forEach((b) => (b.disabled = false));
        }
      }),
  );
}

function quoteCheck(root: HTMLElement) {
  root.innerHTML = `<h3>Price a SOL delivery</h3><p>The recorded quote adds 2 million lamports for the exit and a flat service charge. Test a different recipient amount.</p>
    <label>Net lamports<input type="text" inputmode="numeric" value="48000000" maxlength="20"></label>
    <button class="plain">Reset</button><output></output>
    <small>Recalculates the local quote of 20,000,000 wei per lamport with a 250,000,000,000,000 wei service charge. Funding gas is extra. No current exchange rate or live order.</small>`;
  const field = root.querySelector("input")!,
    out = root.querySelector("output")!;
  const apply = () => {
    if (
      !/^[0-9]{1,20}$/.test(field.value) ||
      BigInt(field.value) === 0n ||
      BigInt(field.value) + 2000000n >= 2n ** 64n
    )
      return status(out, "Enter a positive amount that fits the vault with the exit fee.", "error");
    const gross = BigInt(field.value) + 2000000n,
      cost = gross * 20000000n + 250000000000000n;
    status(
      out,
      gross.toLocaleString("en-US") + " lamports to fund · " + cost.toLocaleString("en-US") + " wei in escrow.",
    );
  };
  field.oninput = apply;
  root.querySelector("button")!.onclick = () => {
    field.value = "48000000";
    apply();
  };
  apply();
}

function batchCheck(root: HTMLElement, run: string) {
  const batch = paymentBatch(run);
  const r = batch.result;
  const cash = "rankCheck" in batch
    ? cashOuts.runs.find((entry) => entry.rate === r.rate && entry.result.width === r.width)
    : undefined;
  const paired = "rankCheck" in batch
    ? pairedExits.runs.find((entry) => entry.result.rate === r.rate)
    : undefined;
  const change = "rankCheck" in batch
    ? changeDelivery.runs.find((entry) => entry.result.rate === r.rate && entry.result.width === r.width)
    : undefined;
  const split = "rankCheck" in batch
    ? splitDelivery.runs.find((entry) => entry.rate === r.rate)?.receipt
    : undefined;
  root.innerHTML = `<h3>Who pays for verification?</h3>
  <p>Compare actual gas from the same proofs on two local histories, including root publication and independent withdrawals.</p>
  <label>Gas price · gwei<input type="number" value="1" min="0" step="any"></label>
  <label>Share of the bill<select><option value="1">Entire group</option><option value="${r.width}">Mean per wallet</option></select></label>
  <output></output>
  <small>Excludes funding and verifier setup. Average costs do not establish individual fees.</small>
  <label>Follow a recipient<select data-recipient>${Array.from({length:r.width}, (_, i) =>
    `<option value="${i}">Recipient ${i+1}</option>`).join("")}</select></label>
  <div data-journey aria-live="polite"></div>
  ${cash ? `<details data-cash><summary>Withdraw one note in full</summary>
    <p>Each recipient withdraws the whole note to one public address. With no private change, there is no new note to deliver and no new root to publish.</p>
    <label>Submission<select data-cash-route><option value="solo">Submit directly</option>
      <option value="shared">Use a shared certificate</option></select></label>
    <p data-cash-bill aria-live="polite"></p>
    <small>Mean gas per recipient on the same full withdrawal proofs. A shared certificate can arrive first. Direct submission works without waiting for it.</small>
  </details>` : ""}
  ${paired ? `<details data-pair><summary>Withdraw two payments together</summary>
    <p>Two different senders paid each recipient. Each wallet reopened, found its two notes and spent both in one proof to a single public address.</p>
    <label>Notes received<select data-note-pair>${paired.result.amounts.map((amount, i) =>
      `<option value="${i}">${amount} + ${amount} test wei</option>`).join("")}</select></label>
    <p data-pair-gas aria-live="polite"></p>
    <p data-pair-comparison></p>
    <small>This separate run shared verification across ${paired.result.width} wallets. All costs include publication. Combining notes reveals the sum at withdrawal. The wallet can withdraw one note earlier.</small>
  </details>` : ""}
  ${change ? `<details data-change><summary>Pay two people and keep change</summary>
    <p>Each of the ${r.width} senders paid 80 and 70 test wei to two people and returned 50 to a separate wallet. Keep the change credential to recover that balance.</p>
    <p data-change-bill></p>
    <label>Include withdrawals<select data-exits>
      <option value="0">Send only</option>
      <option value="2">Both recipients withdraw</option>
      <option value="3">Recipients and sender withdraw</option>
    </select></label>
    <p data-change-total aria-live="polite"></p>
    <small>The calculation divides the group bill by ${2*r.width} external payments. Change adds a withdrawal cost and never counts as another payment.</small>
  </details>` : ""}
  ${split ? `<details data-split><summary>One sender paying three people</summary>
    <p>The sender used both inputs in full. The three notes paid 80, 70 and 50 test wei. Sending change back would take one of those slots.</p>
    <p data-split-bill></p>
    <label>Inspect an independent withdrawal<select data-slot>${split.exits.map((leg, slot) =>
      `<option value="${slot}">Recipient ${slot + 1} · ${leg.amount} test wei</option>`).join("")}</select></label>
    <p data-exit-cost aria-live="polite"></p>
    <small>All three wallets closed after preparing their exits. Anyone holding an exit can trigger its fixed payout. Local receipt times exclude network finality. The sender’s cost is divided equally here.</small>
  </details>` : ""}
  <details><summary>Inspect gas for every payment</summary><div class="rows"></div></details>`;
  const field = root.querySelector("input")!,
    choice = root.querySelector("select")!,
    out = root.querySelector("output")!;
  function compare() {
    const price = field.valueAsNumber;
    const format = (n: number) => n.toLocaleString("en-US", { maximumFractionDigits: 10 });
    const eth = (gas: number) => format((gas * price) / 1e9 / Number(choice.value));
    if (!Number.isFinite(price * r.controlThroughExit) || price < 0)
      return status(out, "Enter a nonnegative price.", "error");
    status(
      out,
      eth(r.throughExit) +
        " ETH shared · " +
        eth(r.controlThroughExit) +
        " ETH solo · " +
        eth(r.controlThroughExit - r.throughExit) +
        " ETH saved",
    );
  }
  const recipient = root.querySelector<HTMLSelectElement>("[data-recipient]")!;
  const journey = root.querySelector<HTMLElement>("[data-journey]")!;
  function follow() {
    const i = Number(recipient.value);
    const legs = batch.phases.map((phase, index) => {
      const shared = phase.spends[i]!.gas;
      const overhead = (phase.batch.gas + phase.publication) / r.width;
      const direct = phase.control[i]! + phase.ordinaryPublication / r.width;
      const measured = "rankCheck" in batch ? batch.phases[index] : undefined;
      const metrics = measured
        ? ` · ${measured.attempts[i]} proof attempt${measured.attempts[i] === 1 ? "" : "s"} · ${(measured.walletMemoryBytes[i]! / 2 ** 20).toFixed(1)} MiB Wasm`
        : "";
      return { shared: shared + overhead, direct,
        text: `<p><strong>${phase.exit ? "Withdraw" : "Send"}</strong> · ${number(shared)} gas + ${number(overhead)} shared gas<br>${number(phase.proofBytes[i]!)} proof bytes · ${(phase.walletMs[i]! / 1000).toFixed(2)} s${metrics}</p>` };
    });
    const [send, exit] = legs;
    if (!send || !exit) throw Error("Missing payment phase");
    journey.innerHTML = send.text +
      `<p><strong>Reopen</strong> · Recipient ${i + 1} found 200 test wei using the wallet credential and public history.</p>` +
      exit.text + `<p>Through withdrawal · ${number(send.shared + exit.shared)} gas shared · ${number(send.direct + exit.direct)} gas solo</p>
      <small>Certificate and publication costs are split equally. The last scan found no spendable balance.</small>`;
  }
  if (cash) {
    const route = root.querySelector<HTMLSelectElement>("[data-cash-route]")!;
    const exit = cash.phases.find((phase) => phase.exit)!;
    const showCash = () => {
      const shared = route.value === "shared";
      const gas = (shared ? exit.total : exit.controlTotal) / r.width;
      const overhead = shared ? ` Includes ${number(exit.batch.gas / r.width)} gas for a share of the certificate.` : "";
      root.querySelector("[data-cash-bill]")!.textContent =
        `One payout transaction · ${number(gas)} gas per withdrawal.${overhead}`;
    };
    route.onchange = showCash;
    showCash();
  }
  if (paired) {
    const pick = root.querySelector<HTMLSelectElement>("[data-note-pair]")!;
    const exits = paired.phases.filter((phase) => phase.exit);
    const sends = paired.phases.filter((phase) => !phase.exit);
    const sendGas = sends.reduce((sum, p) => sum + p.total, 0) / paired.result.coldScans;
    function quotePair() {
      const exit = exits[Number(pick.value)]!;
      const shared = exit.total / exit.spends.length;
      const alone = exit.controlTotal / exit.control.length;
      root.querySelector("[data-pair-gas]")!.textContent =
        `One withdrawal · ${number(shared)} gas shared, or ${number(alone)} gas with direct verification. The shared cost works out to ${number(shared / 2)} gas per note.`;
      root.querySelector("[data-pair-comparison]")!.textContent =
        `Including the sender’s share of both three-recipient payments · ${number(sendGas + shared)} gas per wallet.`;
    }
    pick.onchange = quotePair;
    quotePair();
  }
  if (change) {
    const external = change.result.width * 2;
    const exits = root.querySelector<HTMLSelectElement>("[data-exits]")!;
    const send = change.phases[0]!;
    root.querySelector("[data-change-bill]")!.textContent =
      `Sending cost ${number(send.total / external)} gas per recipient shared, or ${number(send.controlTotal / external)} gas solo.`;
    const showTotal = () => {
      const phases = change.phases.slice(0, 1 + Number(exits.value));
      const gas = phases.reduce((sum, phase) => sum + phase.total, 0);
      root.querySelector("[data-change-total]")!.textContent =
        `${number(gas)} gas for the group · ${number(gas / external)} per external payment`;
    };
    exits.onchange = showTotal;
    showTotal();
  }
  if (split) {
    const published = split.transfer.gas + split.publication;
    const slot = root.querySelector<HTMLSelectElement>("[data-slot]")!;
    root.querySelector("[data-split-bill]")!.textContent =
      `One proof and root publication cost ${number(published)} gas, or ${number(published / split.exits.length)} per recipient. Including all three withdrawals, the group spent ${number(split.throughAllExits)} gas.`;
    const showExit = () => {
      const leg = split.exits[Number(slot.value)]!;
      root.querySelector("[data-exit-cost]")!.textContent =
        `Withdrawal and publication · ${number(leg.wire.gas + leg.publication)} gas. Preparation took ${(leg.recoveryAndProofMs / 1000).toFixed(2)} s. After ${leg.rapid.rootAdvances} root updates, a fee payer submitted the prepared exit. Local payout receipt in ${Math.round(leg.rapid.payoutMs)} ms, before the next root publication.`;
    };
    slot.onchange = showExit;
    showExit();
  }
  recipient.onchange = follow;
  follow();
  field.oninput = choice.onchange = compare;
  compare();
  root.querySelector(".rows")!.innerHTML = batch.phases
    .map(
      (p) =>
        `<p>${p.exit ? "Exit" : "Transfer"} · ${number(p.total)} gas</p><ol>${p.spends.map((s) => "<li>" + number(s.gas) + " gas</li>").join("")}</ol>`,
    )
    .join("");
}

// The reverse rehearsal retained distinct approval and collection stages.
function refundCheck(root: HTMLElement) {
  root.innerHTML = `<h3>When can the payer spend the refund?</h3>
    <p>The payer put 0.00125 ETH in escrow. Inspect the recorded balance at each stage.</p>
    <label>Last completed action<select><option value="request">Request refund</option><option value="finalize" selected>Finalize refund</option><option value="collect">Collect ETH</option></select></label>
    <output></output><small>This replays stages of the local test. Checking an actual order or collecting it requires the funded wallet and contract.</small>`;
  const select = root.querySelector("select")!,
    out = root.querySelector("output")!;
  function update() {
    status(
      out,
      select.value === "collect"
        ? "0.00125 ETH returned to the wallet · No further collection due."
        : select.value === "finalize"
          ? "0 ETH received · The contract owes the payer 0.00125 ETH. Collection is still required."
          : "0 ETH received · The waiting period must finish before finalization.",
    );
  }
  select.onchange = update;
  update();
}

export function mountCheck(container: HTMLElement, id: string, run: string) {
  container.replaceChildren();
  switch (id) {
    case "swap":
      return swapCheck(container);
    case "payments":
      return batchCheck(container, run);
    case "interchain":
      return run.startsWith("sol-")
        ? historyCheck(container, run)
        : run === "eth-sol-refund"
          ? refundCheck(container)
          : quoteCheck(container);
    case "inference":
      return mountComputeCheck(container, run);
    case "market":
      return mountMarketCheck(container, run);
    case "authority":
      return mountPermissionCheck(container, run);
    case "recursion":
      return mountHistoryCheck(container);
  }
}
