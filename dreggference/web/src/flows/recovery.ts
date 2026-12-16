import { flows } from "./records";
import type { Run } from "./model";

type Role = "Payer" | "Recipient" | "Worker" | "Verifier";
type Case = [Role, string, string, string, string];
const cases: Case[] = [
  [
    "Worker",
    "inference",
    "stranded",
    "The buyer disappeared before sending the voucher",
    "Only the last voucher delivered to the worker can be collected.",
  ],
  [
    "Payer",
    "inference",
    "resume",
    "The worker saved a voucher but its reply was lost",
    "Match the two saved records and resume from the paid group.",
  ],
  [
    "Recipient",
    "payments",
    "salted-16",
    "I closed the wallet before payment",
    "Rescan encrypted deliveries, then check the spent markers.",
  ],
  [
    "Recipient",
    "interchain",
    "sol-eth-paid",
    "The solver left after paying me",
    "Use the deposit opening from the settled order to spend the proceeds.",
  ],
  [
    "Payer",
    "interchain",
    "sol-eth-refund",
    "My order expired without delivery",
    "Supply a late proof that the fill key is empty. A timer cannot prove absence.",
  ],
  [
    "Payer",
    "interchain",
    "eth-sol-refund",
    "The refund was approved but never reached me",
    "Look up the uncollected transfer and submit the collection call.",
  ],
  [
    "Payer",
    "market",
    "expiry",
    "The auction book is gone",
    "Use the private refund opening after the deadline.",
  ],
  [
    "Worker",
    "market",
    "workers",
    "Another worker took over the next lease",
    "Collect against the original worker’s own budget and voucher.",
  ],
  [
    "Verifier",
    "authority",
    "restart",
    "Someone retried an approved settlement",
    "Fetch the saved receipt and check that the approval is still consumed.",
  ],
  [
    "Verifier",
    "recursion",
    "chain",
    "The earlier proof issuers are offline",
    "Check the final frame against the pinned program and expected balances.",
  ],
];
export function mountRecovery(container: HTMLElement, href: (s: string) => string) {
  const records = cases.map(([role, id, mode, question, action]) => {
    const flow = flows.find((f) => f.id === id)!;
    const run: Run = flow.runs.find((r) => r.id === mode)!;
    return { role, id, mode, question, action, run, flow };
  });
  container.innerHTML = `
    <div class="intro"><div class="label">Recorded tests</div><h1>Recovery desk</h1>
    <p>Choose what went wrong. See who can still act, what they need and which outcome was tested.</p></div>
    <div class="recover-wallet"><span><b>Looking for your own Devnet send or swap?</b>Saved references stay in the original wallet tab. In a new tab, unlock the same wallet to rescan for change or paste a send reference.</span>
      <a href="${href("/?task=recover")}">Check a payment →</a></div>
    <div class="filters" role="group" aria-label="Filter recovery cases by participant"></div>
    <div class="recoveries"></div>`;
  const list = container.querySelector<HTMLElement>(".recoveries")!;
  const buttons = ["All", "Payer", "Recipient", "Worker", "Verifier"].map((role) => {
    const btn = document.createElement("button");
    btn.textContent = role;
    btn.onclick = () => {
      for (const other of buttons) other.setAttribute("aria-pressed", String(other === btn));
      list.innerHTML = records
        .filter((r) => role === "All" || r.role === role)
        .map(
          (r) => `<article>
        <small>${r.role} · ${r.flow.title}</small><h3>${r.question}</h3>
        <p>${r.action}</p>
        <details><summary>What do I need?</summary><p>${r.run.retained}</p><p>${r.run.limit}</p></details>
        <a href="#${r.id}/${r.mode}">View recorded case →</a>
      </article>`,
        )
        .join("");
    };
    return btn;
  });
  container.querySelector(".filters")!.append(...buttons);
  buttons[0]!.click();
}

// A breakdown of a single observed run. The interactive PayWord below
// this diagram is a fresh channel and can diverge from this record.
export function funding(run: Run) {
  const worker = Number.parseInt(run.metrics[0][1], 10);
  const buyer = Number.parseInt(run.metrics[1][1], 10);
  if (worker + buyer !== 140 || worker % 2 || worker > 8 || worker < 0) throw Error("Recorded payout mismatch");
  const bars = Array.from(
    { length: 5 },
    (_, i) => '<i class="' + (i < worker / 2 ? "earn" : "unused") + '"></i>',
  ).join("");
  return `<div class="run-metric">${run.metrics[2][0]} · ${run.metrics[2][1]}</div><div class="funding" aria-label="Recorded split of auction change">
    <div class="fund-label">Auction change <b>140</b></div>
    <div class="wires" aria-hidden="true"><svg viewBox="0 0 96 100" preserveAspectRatio="none">
      <path d="M0 50H28 C58 50 38 18 68 18H96M0 50H28 C58 50 38 82 68 82H96"/>
    </svg></div>
    <div class="fund-parts"><div>Kept immediately <b>130</b></div><div>Reserved <b>10</b></div></div>
    <div class="wires" aria-hidden="true"><svg viewBox="0 0 96 100" preserveAspectRatio="none">
      <path d="M0 18H96M0 82H96"/><path class="refund" d="M0 82H28 C62 82 34 18 76 18H96"/>
    </svg></div>
    <div class="fund-parts"><div>Buyer <b>${buyer}</b></div><div>Worker <b>${worker}</b></div></div>
    <div class="groups"><span>10 reserved</span><div>${bars}</div>
    <span><i class="earn"></i> ${worker} earned</span><span><i class="unused"></i> ${10 - worker} returned</span></div>
  </div>`;
}
