import { paymentBatch } from "./records";

const format = (n: number | bigint) => n.toLocaleString("en-US", { maximumFractionDigits: 4 });

// Proposed for the width-8 archive. Only width 16 recorded enforced limits.
// Keep in step with scripts/p3-batch-wallet.mjs and ../scripts/p3_sponsor.py.
const proposed = {
  certificate: 10_000_000,
  row: 9_000_000,
  solo: 14_000_000,
  publication: 150_000,
  feeWei: 758_122_594,
};

export function mountEvmRelay(container: HTMLElement, run: string): void {
  const batch = paymentBatch(run);
  const {
    phases,
    result: { width, caps },
  } = batch;
  const cap = caps ?? proposed;
  const wei = (gas: number) => BigInt(gas) * BigInt(cap.feeWei);
  container.innerHTML = `<section data-evm-relay>
    <h2>Take over a payment batch</h2>
    <p>Replay local EVM receipts and model a sponsor covering one phase. Each wallet settles separately.</p>
    <label>Phase<select name="phase"><option value="transfer">Transfer</option><option value="exit">Withdrawal</option></select></label>
    <label>What happens?<select name="event">
      <option value="stale">Row 1 settles directly</option>
      <option value="departure">Relay leaves</option>
      <option value="direct">No certificate</option>
    </select></label>
    <p data-branch aria-live="polite"></p>
    <button type="button" data-next></button>
    <button type="button" data-finish>Finish phase</button>
    <button type="button" data-loss>Lose next reply</button>
    <button type="button" data-withdraw hidden>Continue to withdrawal</button>
    <button type="button" class="plain" data-reset>Start over</button>
    <output aria-live="polite" data-progress></output>
    <p data-gas></p>
    <details>
      <summary>Can the sponsor afford one attempt?</summary>
      <p data-limits></p>
      <label>Available up front · wei<input type="text" inputmode="numeric" maxlength="32" autocomplete="off"></label>
      <button type="button" data-full>Cover all limits</button>
      <button type="button" data-average>Use mean × wallets</button>
      <output aria-live="polite" data-quote></output>
      <p data-exposure></p>
      <small>Count only prepaid funds and the operator’s available loss allowance. A promise to repay counts as zero. Keep every unresolved call reserved, even after a timeout. Withdrawal needs its own budget.</small>
    </details>
    <small>Local Osaka experiment · receipt replay and fee model only. No signing, submission, fee collection or proof verification.</small>
  </section>`;
  const get = <T extends HTMLElement = HTMLElement>(selector: string) =>
    container.querySelector<T>(selector)!;
  const phase = get<HTMLSelectElement>('[name="phase"]');
  const event = get<HTMLSelectElement>('[name="event"]');
  const next = get<HTMLButtonElement>("[data-next]");
  const finish = get<HTMLButtonElement>("[data-finish]");
  const loss = get<HTMLButtonElement>("[data-loss]");
  const withdraw = get<HTMLButtonElement>("[data-withdraw]");
  withdraw.onclick = () => {
    phase.value = "exit";
    start();
    phase.focus({ preventScroll: true });
  };
  const progress = get<HTMLOutputElement>("[data-progress]");
  const funding = get<HTMLInputElement>("input");
  const quote = get<HTMLOutputElement>("[data-quote]");

  let manualBudget = false;
  function start() {
    const p = phases.find((x) => x.exit === (phase.value === "exit"))!;
    const direct = event.value === "direct";
    const stale = event.value === "stale";
    let missing = event.value === "departure";
    let unresolved = false;
    let rows = stale ? 1 : 0;
    let done = false;
    const cert = direct ? 0 : p.batch.gas;
    const root = direct ? p.ordinaryPublication : p.publication;
    const rowLimit = direct ? cap.solo : cap.row;
    const full = (direct ? 0 : cap.certificate) + width * rowLimit + cap.publication;
    const baseline = direct ? p.controlTotal : p.total;
    // Only the stale receipt was saved from the race snapshot. The winning
    // direct call belongs to another payer. Price the tail from the clean run.
    const attempts = direct ? p.control.slice() : p.spends.map((s) => s.gas);
    if (stale) attempts[0] = p.staleGas;

    get("[data-limits]").textContent =
      `Reserve ${format(wei(full))} wei before signing at the workshop cap of ${format(cap.feeWei)} wei/gas. ` +
      `Equal share per wallet · ${format((wei(full) + BigInt(width - 1)) / BigInt(width))} wei. ` +
      (caps ? "Local signing limits" : "Proposed limits for this run") +
      ` in gas · ${direct ? "" : format(cap.certificate) + " certificate + "}${width} × ${format(rowLimit)} per row + ${format(cap.publication)} root.`;

    function assess() {
      const valid = /^\d{1,32}$/.test(funding.value);
      funding.setAttribute("aria-invalid", String(!valid));
      const short = wei(full) - (valid ? BigInt(funding.value) : 0n);
      quote.dataset.status = !valid ? "error" : short > 0n ? "refused" : "ok";
      quote.value = !valid
        ? "Enter whole, nonnegative wei."
        : short > 0n
          ? `Decline before signing · short by ${format(short)} wei.`
          : "Covered for one phase, including failed calls. A retry needs fresh authorization.";
    }

    function show() {
      const used = cert + attempts.slice(0, rows).reduce((a, b) => a + b, 0) + (done ? root : 0);
      const pending = done ? 0 : (width - rows) * rowLimit + cap.publication;
      get("[data-branch]").textContent = stale
        ? `The certificate reserves no inputs. Row 1 settled directly, so its shared call failed. The sponsor would still owe ${format(p.staleGas)} gas for the failed call.`
        : direct
          ? "The relay never published. A fee payer can submit each original proof, statement and encrypted memo directly."
          : missing
            ? "The relay left after publication. You can reconstruct row paths from the public certificate, but still need the wallets’ original packets. Settlement is paused."
            : "With the original proofs, statements and encrypted memos restored, a second fee payer can use the public row paths.";
      const call = rows < width ? "row " + (rows + 1) : "root publication";
      next.textContent = missing
        ? "Restore wallet packets"
        : unresolved
          ? "Recover receipt"
          : "Replay " + call;
      withdraw.hidden = !done || p.exit;
      next.hidden = done;
      loss.hidden = done || missing || unresolved;
      finish.hidden = loss.hidden || rows === width;
      progress.dataset.status = done ? "ok" : missing || unresolved || (stale && rows === 1) ? "refused" : "";
      progress.value =
        `${unresolved ? "Confirmed so far · " : ""}${rows} of ${width} settled · ${done ? "root published" : "root pending"}. ` +
        (stale ? `1 direct, ${rows - 1} shared, 1 failed attempt. ` : "") +
        `Sponsor total${stale && rows > 1 ? " (modeled)" : ""} · ${format(used)} gas.` +
        (done ? p.exit
          ? " All recipients withdrew. The final scan found no spendable notes."
          : " Recipients can reopen with their credentials and scan the published history." : "") +
        (unresolved
          ? ` No reply for ${call}. Keep ${format(wei(rows < width ? rowLimit : cap.publication))} wei reserved for it. Look up the same transaction before retrying.`
          : "");
      const last = done
        ? "Vault root · " + format(root)
        : rows && !(stale && rows === 1)
          ? `Row ${rows} · ${format(attempts[rows - 1]!)}`
          : direct
            ? "First direct call · " + format(p.control[0]!)
            : "Certificate · " + format(cert);
      get("[data-gas]").textContent =
        `${last} gas. The ${direct ? "direct" : "shared"} run averaged ${format(baseline / width)} gas per wallet including overhead.` +
        (stale
          ? ` The sponsor excludes the competing spend (direct control · ${format(p.control[0]!)} gas). Later rows and root use the clean run’s gas.`
          : "");
      get("[data-exposure]").textContent =
        `At this replay step · ${format(wei(used))} wei for receipts at the fee cap + ${format(wei(pending))} wei still reserved = ${format(wei(used + pending))} wei to cover.`;
    }

    next.onclick = () => {
      unresolved = false;
      if (missing) missing = false;
      else if (rows < width) rows++;
      else done = true;
      show();
    };
    loss.onclick = () => {
      unresolved = true;
      show();
      next.focus({ preventScroll: true });
    };
    finish.onclick = () => {
      if (missing || unresolved) return;
      rows = width;
      done = true;
      show();
    };
    funding.oninput = () => {
      manualBudget = true;
      assess();
    };
    const budget = (gas: number) => {
      manualBudget = false;
      funding.value = String(wei(gas));
      assess();
    };
    get("[data-full]").onclick = () => budget(full);
    get("[data-average]").onclick = () => budget(baseline);
    if (manualBudget) assess();
    else budget(baseline);
    show();
  }

  get("[data-reset]").onclick = () => {
    manualBudget = false;
    start();
  };
  phase.onchange = event.onchange = start;
  start();
}
