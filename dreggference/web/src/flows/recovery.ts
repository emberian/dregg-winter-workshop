import type { Run } from "./model";

type Role = "Payer" | "Recipient" | "Worker" | "Verifier";
type Case = [Role, string, string, string, string];
export const cases: Case[] = [
  [
    "Worker",
    "inference",
    "stranded",
    "Buyer disconnected before voucher delivery",
    "Only the last voucher delivered to the worker can be collected.",
  ],
  [
    "Payer",
    "inference",
    "resume",
    "Lost reply after voucher storage",
    "Match the two saved records and resume from the paid group.",
  ],
  [
    "Recipient",
    "payments",
    "salted-16",
    "Recipient offline at payment",
    "Rescan encrypted deliveries, then check the spent markers.",
  ],
  [
    "Recipient",
    "interchain",
    "sol-eth-paid",
    "Solver offline after delivery",
    "Use the deposit opening from the settled order to spend the proceeds.",
  ],
  [
    "Payer",
    "interchain",
    "sol-eth-refund",
    "Expired order without delivery",
    "Supply a late proof that the fill key is empty. A timer cannot prove absence.",
  ],
  [
    "Payer",
    "interchain",
    "eth-sol-refund",
    "Refund approved but uncollected",
    "Look up the uncollected transfer and submit the collection call.",
  ],
  [
    "Payer",
    "market",
    "expiry",
    "Auction book unavailable",
    "Use the private refund opening after the deadline.",
  ],
  [
    "Worker",
    "market",
    "workers",
    "Worker change between leases",
    "Collect against the original worker’s own budget and voucher.",
  ],
  [
    "Verifier",
    "authority",
    "restart",
    "Settlement replay after restart",
    "Fetch the saved receipt and check that the approval is still consumed.",
  ],
  [
    "Verifier",
    "recursion",
    "chain",
    "Previous issuers offline",
    "Check the final frame against the pinned program and expected balances.",
  ],
];

// A breakdown of a single observed run. The interactive PayWord below
// this diagram is a fresh channel and can diverge from this record.
export function reserveSplit(run: Run) {
  const worker = Number.parseInt(run.metrics[0][1], 10);
  const buyer = Number.parseInt(run.metrics[1][1], 10);
  if (worker + buyer !== 140 || worker % 2 || worker > 8 || worker < 0) throw Error("Recorded payout mismatch");
  return { worker, buyer, vouchers: worker / 2, unused: 10 - worker };
}

export function funding(run: Run) {
  const { worker, buyer, vouchers, unused } = reserveSplit(run);
  const bars = Array.from(
    { length: 5 },
    (_, i) => '<i class="' + (i < vouchers ? "earn" : "unused") + '"></i>',
  ).join("");
  return `<div class="funding" aria-label="Recorded split of auction change">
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
    <span><i class="earn"></i> ${worker} earned</span><span><i class="unused"></i> ${unused} returned</span></div>
  </div>`;
}
