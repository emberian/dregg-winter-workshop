import pins from "../flows/service-pins.json";
import { inspectObject, offerObject, type Inspectable } from "../image";
import type { VaultWasm } from "../vault";
import { paymentStatus, type PaymentStorage } from "./payment";
import { projectionObject } from "./projection-object";
import { projection, publicReceipt, signedReceipt, type BuyerOrder } from "./session";

const phase = {
  waiting: "Waiting for a fresh offer",
  funding: "Funding deposit",
  admitting: "Opening encrypted session",
  computing: "Verifying projections",
  complete: "Complete",
  stopped: "Stopped",
};
const observations = {
  unsigned: "No signature saved",
  unsent: "Stopped before broadcast",
  unconfirmed: "Confirmation unknown. Check the original transaction.",
  failed: "Deposit failed on Devnet",
  funded: "Funded · unspent",
  spent: "Spent",
  expired: "Expired · unspent. No browser refund is available.",
};

function action(name: string, run: () => void) {
  const button = document.createElement("button");
  button.type = "button";
  button.textContent = name;
  button.onclick = run;
  return button;
}

function receiptLink(signature: string, settlement = false) {
  const link = document.createElement("a");
  link.href = (settlement ? "#explorer/" : "#activity/") + encodeURIComponent(signature);
  link.textContent = signature.slice(0, 10) + "…" + signature.slice(-7);
  link.title = signature;
  return link;
}

function downloadJSON(file: string, data: unknown) {
  const a = document.createElement("a");
  a.download = file;
  a.href = URL.createObjectURL(new Blob([JSON.stringify(data)], { type: "application/json" }));
  a.click();
  window.setTimeout(() => URL.revokeObjectURL(a.href), 1000);
}

function references(deposit: string, settlement: string) {
  const fields = { network: pins.network, pool: pins.pool, deposit, settlement };
  const row = document.createElement("div");
  row.className = "cp-row";
  row.append("Public references link the payer to this settlement.",
    action("Inspect references", () => inspectObject({
      id: "settlement/" + settlement, kind: "Settlement", title: "Bonsai lease settlement",
      source: "Matched on Solana Devnet", fields,
    })),
    action("Save references", () => downloadJSON("bonsai-settlement.json", fields)));
  return row;
}

// The image remains open after leaving Compute. Only deliberately selected
// public fields enter it. No callback captures the passkey or private order.
function openProjection(summary: ReturnType<typeof publicReceipt>, index: number,
  receipt: Awaited<ReturnType<typeof projection>>) {
  const tokenPrice = Number(summary.unit_price) * summary.ticks_per_token;
  const paid = Math.floor(index / (24 * summary.ticks_per_token));
  const lease = summary.leases.find(l => l.offset <= paid && paid < l.offset + l.count);
  if (!lease?.signature) throw new Error("No deposit for this projection.");
  const terms: Inspectable = {
    id: "model/" + summary.model_sha256, kind: "Model", title: summary.model + " · PTQ1_0",
    source: "Local order", fields: { model: summary.model, sha256: summary.model_sha256 },
  };
  const deposit: Inspectable = {
    id: "lease/" + lease.signature, kind: "Deposit", title: "Lease · " + lease.count * tokenPrice + " lamports",
    source: "Local deposit record · Solana Devnet", fields: {
      pool: summary.pool, signature: lease.signature, lamports: lease.count * tokenPrice,
      worker: summary.worker_owner, authorized: lease.authorized, acknowledged: lease.acknowledged,
    },
  };
  const group = Math.floor(index / 24) - lease.offset * summary.ticks_per_token + 1;
  const batch: Inspectable = {
    id: deposit.id + "/group/" + group, kind: "Authorization", title: "Group " + group + " · 24 projections",
    source: "Local payment journal", fields: {
      group, authorized: group <= lease.authorized, acknowledged: group <= lease.acknowledged,
      lamports: Number(summary.unit_price),
    },
    refs: { deposit: deposit.id, model: terms.id },
  };
  for (const object of [terms, deposit, batch]) offerObject(object);
  const { worker_ed448_pk, worker_mldsa44_hash } = summary;
  inspectObject(projectionObject(receipt, { worker_ed448_pk, worker_mldsa44_hash }, index + 1, batch.id));
}

export function displayOrder(root: HTMLElement, order: BuyerOrder,
  { vault, storage }: { vault: VaultWasm; storage: PaymentStorage },
  signal: AbortSignal, live: boolean,
  task: (title: string, failure: string, work: () => Promise<void>) => Promise<void>) {
  const summary = publicReceipt(order);
  const total = order.tokens * summary.ticks_per_token;
  const tokenPrice = Number(summary.unit_price) * summary.ticks_per_token;
  const verified = order.leases.reduce((n, lease) => n + lease.authorized, 0);
  const maximum = verified * 24;
  const status = live || order.phase === "complete" || order.phase === "stopped"
    ? phase[order.phase] : "Last saved · " + phase[order.phase];
  root.innerHTML = `
    <div role="status" class="cp-line">
      <b>${status}</b><span>${summary.verifiedTokens} / ${order.tokens} paid tokens verified</span>
    </div>
    <progress value="${verified}" max="${total}" aria-label="Verified groups"></progress>
    <p>${maximum} projections · ${verified} / ${total} groups authorized</p>
    <div class="cp-answer" data-answer hidden>
      <b>Continuation · 1 local token + ${summary.verifiedTokens} paid</b>
      <pre translate="no" dir="auto"></pre>
      <code></code>
    </div>
    <div data-leases></div>`;
  const answer = root.querySelector<HTMLElement>("[data-answer]")!;
  if (order.result) {
    answer.hidden = false;
    answer.querySelector("pre")!.textContent = order.result.text;
    answer.querySelector("code")!.textContent = "Token IDs · " + order.result.tokens.join(" ");
  }
  const leases = root.querySelector("[data-leases]")!;
  for (const [index, lease] of order.leases.entries()) {
    const item = document.createElement("div");
    item.className = "cp-deposit";
    const details = document.createElement("p");
    details.textContent = "Lease " + (index + 1) + " · " + lease.count * tokenPrice + " lamports · " +
      lease.authorized + " authorized · " + lease.acknowledged + " acknowledged";
    item.append(details);
    if (!live) {
      const link = document.createElement("span");
      if (lease.signature) link.append(receiptLink(lease.signature));
      const feedback = document.createElement("div");
      feedback.setAttribute("role", "status");
      item.append(link, action("Check deposit", () => {
        void task("Checking deposit…", "Deposit status unknown. Check again before funding a new order.", async () => {
          feedback.textContent = "";
          const result = await paymentStatus(vault, storage, order.orderId, lease.offset, signal);
          if (result?.signature && ["funded", "spent", "expired", "failed"].includes(result.status))
            link.replaceChildren(receiptLink(result.signature));
          feedback.textContent = result ? observations[result.status] + " · expiry slot " + result.expirySlot :
            "No saved reservation for this lease.";
          if (result?.settlement && result.signature) {
            const { paidTicks, refundLamports, signature } = result.settlement;
            feedback.append(" · " + paidTicks + " paid groups · " + refundLamports +
              " lamports refunded · settlement ", receiptLink(signature, true),
              references(result.signature, signature));
          }
        });
      }), feedback);
    }
    leases.append(item);
  }
  if (live || maximum < 1) return;
  const inspect = document.createElement("div");
  inspect.className = "cp-public";
  inspect.innerHTML = `
    <p>Public receipts link work to the payer’s deposits. The inspector receives the selected receipt. Lock the buyer to clear your prompt and private session.</p>
    <div class="cp-row">
      <label>Projection <input type="number" min="1" max="${maximum}" value="1" step="1" required> of ${maximum}</label>
    </div>`;
  const input = inspect.querySelector("input")!;
  const open = action("Inspect signature", () => {
    if (!input.reportValidity()) return;
    const index = input.valueAsNumber - 1;
    void task("Checking signatures…", "Could not verify the selected projection.", async () => {
      const receipt = await projection(storage, order, index);
      if (!signal.aborted) openProjection(summary, index, receipt);
    });
  });
  const download = action("Download public receipts", () => {
    void task("Checking receipts…", "Could not export this receipt.", async () => {
      const evidence = await signedReceipt(storage, order);
      if (signal.aborted) return;
      downloadJSON("bonsai-receipts.json", evidence);
    });
  });
  inspect.querySelector(".cp-row")!.append(open, download);
  root.append(inspect);
}
