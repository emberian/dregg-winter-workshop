import pins from "../flows/service-pins.json";
import { inspectObject, offerObject, type Inspectable } from "../image";
import type { VaultWasm } from "../vault";
import { paymentStatus, type PaymentStorage } from "./payment";
import { ethStatus, type EthConfirmation } from "./eth-payment";
import { allowsInclusion, ethAmount } from "./eth-pins";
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

function ethLink(hash: string, chain: number) {
  const link = document.createElement("a");
  if (chain === 11155111) {
    link.href = "https://sepolia.etherscan.io/tx/" + encodeURIComponent(hash);
    link.target = "_blank";
    link.rel = "noopener noreferrer";
    link.textContent = hash.slice(0, 10) + "…" + hash.slice(-7) + " ↗";
  } else link.textContent = hash;
  link.title = hash;
  return link;
}

function paymentLinks(hash: string, chain: number) {
  const links = document.createElement("span");
  if (chain === 11155111) {
    const activity = document.createElement("a");
    activity.href = "#activity/ethereum/" + encodeURIComponent(hash);
    activity.textContent = "View receipt";
    links.append(activity, " · Etherscan ");
  }
  links.append(ethLink(hash, chain));
  return links;
}

function confirmationText(status: EthConfirmation) {
  const { included, head, elapsed, retrying } = status;
  const stage = included
    ? "Included in block " + included + (head ? " · " + head.kind + " block " + head.height : "")
    : "Submitted · waiting for inclusion";
  const time = Math.floor(elapsed / 60) + "m " + (elapsed % 60) + "s";
  return stage + " · " + time + " elapsed" + (retrying ? " · Retrying the chain check" :
    status.waitingForWorker ? " · Waiting for worker availability" : "");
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

function depositAmount(summary: ReturnType<typeof publicReceipt>, count: number) {
  return groupAmount(summary, summary.ticks_per_token * count);
}

function groupAmount(summary: ReturnType<typeof publicReceipt>, groups: number) {
  const value = BigInt(summary.unit_price) * BigInt(groups);
  return "chain_id" in summary ? ethAmount(value) : value + (value === 1n ? " lamport" : " lamports");
}

// The image remains open after leaving Compute. Only deliberately selected
// public fields enter it. No callback captures the passkey or private order.
function openProjection(summary: ReturnType<typeof publicReceipt>, index: number,
  receipt: Awaited<ReturnType<typeof projection>>) {
  const paid = Math.floor(index / (24 * summary.ticks_per_token));
  const lease = summary.leases.find(l => l.offset <= paid && paid < l.offset + l.count);
  if (!lease?.signature) throw new Error("No deposit for this projection.");
  const value = BigInt(summary.unit_price) * BigInt(summary.ticks_per_token * lease.count);
  const terms: Inspectable = {
    id: "model/" + summary.model_sha256, kind: "Model", title: summary.model + " · PTQ1_0",
    source: "Local order", fields: { model: summary.model, sha256: summary.model_sha256 },
  };
  const deposit: Inspectable = {
    id: "lease/" + lease.signature, kind: "Deposit", title: "Lease · " + depositAmount(summary, lease.count),
    source: "Local deposit record · " + summary.network, fields: {
      ...("chain_id" in summary
        ? { escrow: summary.pool, transaction: lease.signature, wei: String(value) }
        : { pool: summary.pool, signature: lease.signature, lamports: Number(value) }),
      worker: summary.worker_owner, authorized: lease.authorized, acknowledged: lease.acknowledged,
    },
  };
  const group = Math.floor(index / 24) - lease.offset * summary.ticks_per_token + 1;
  const batch: Inspectable = {
    id: deposit.id + "/group/" + group, kind: "Authorization", title: "Group " + group + " · 24 projections",
    source: "Local payment journal", fields: {
      group, authorized: group <= lease.authorized, acknowledged: group <= lease.acknowledged,
      ...("chain_id" in summary ? { wei: summary.unit_price } : { lamports: Number(summary.unit_price) }),
    },
    refs: { deposit: deposit.id, model: terms.id },
  };
  for (const object of [terms, deposit, batch]) offerObject(object);
  const { worker_ed448_pk, worker_mldsa44_hash } = summary;
  inspectObject(projectionObject(receipt, { worker_ed448_pk, worker_mldsa44_hash }, index + 1, batch.id));
}

export function displayOrder(root: HTMLElement, order: BuyerOrder,
  { vault, storage }: { vault?: VaultWasm; storage: PaymentStorage },
  signal: AbortSignal, live: boolean,
  task: (title: string, failure: string, work: () => Promise<void>) => Promise<void>) {
  const summary = publicReceipt(order);
  const total = order.tokens * summary.ticks_per_token;
  const verified = order.leases.reduce((n, lease) => n + lease.authorized, 0);
  const maximum = verified * 24;
  const status = live || order.phase === "complete" || order.phase === "stopped"
    ? phase[order.phase] : "Last saved · " + phase[order.phase];
  root.innerHTML = `
    <div role="status" class="cp-line">
      <b>${status}</b><span>${summary.verifiedTokens} / ${order.tokens} paid tokens verified</span>
    </div>
    <progress value="${verified}" max="${total}" aria-label="Verified groups"></progress>
    <p>${maximum} projections · ${verified} / ${total} groups authorized · ${groupAmount(summary, verified)}</p>
    <div class="cp-answer" data-answer hidden>
      <b>Bonsai output · 1 local token + ${summary.verifiedTokens} paid</b>
      <pre translate="no" dir="auto"></pre>
      <code></code>
    </div>
    <div data-leases></div>`;
  if (!live && order.leases.length) {
    root.insertAdjacentHTML("beforeend", `<p class="cp-hold cp-recovery">The journal shows the vouchers you authorized.
      Use <b>Check deposit</b> for settlement on the ledger. Check each lease before ordering again.
      <a href="#protocol/inference/resume">See a recorded recovery →</a></p>`);
  }
  const answer = root.querySelector<HTMLElement>("[data-answer]")!;
  if (order.result) {
    answer.hidden = false;
    answer.querySelector("pre")!.textContent = order.result.text;
    const ids = answer.querySelector("code")!;
    const [first, ...paid] = order.result.tokens;
    ids.textContent = "Token IDs · " + first + " local · " + paid.join(" ") + " paid";
    ids.title = "Token sequence · " + order.result.tokens.join(" ");
  }
  const leases = root.querySelector("[data-leases]")!;
  for (const [index, lease] of order.leases.entries()) {
    const item = document.createElement("div");
    item.className = "cp-deposit";
    const details = document.createElement("p");
    details.textContent = "Lease " + (index + 1) + " · " + depositAmount(summary, lease.count) + " · " +
      lease.authorized + " authorized · " + lease.acknowledged + " acknowledged";
    item.append(details);
    if (lease.authorized > lease.acknowledged) {
      const note = document.createElement("p");
      note.className = "cp-unconfirmed";
      note.textContent = live ? "Waiting for the worker to acknowledge the voucher." :
        "The last voucher has no saved acknowledgment. The worker may still collect it.";
      item.append(note);
    }
    if (lease.admittedOnInclusion) {
      const note = document.createElement("p");
      note.textContent = "Inference started on deposit inclusion, before safe confirmation. Check the receipt for settlement.";
      item.append(note);
    }
    if (live && "chain_id" in summary && order.phase === "funding" &&
        lease === order.leases.at(-1) && lease.signature) {
      const wait = document.createElement("p");
      wait.setAttribute("role", "status");
      wait.dataset.confirmation = "";
      wait.textContent = confirmationText(lease.confirmation ?? { elapsed: 0 });
      item.append(wait, ethLink(lease.signature, summary.chain_id));
      if (summary.chain_id === 11155111) {
        const note = document.createElement("p");
        const early = "chain_id" in order.service && allowsInclusion(order.service, order.tokens);
        note.textContent = (early
          ? "Inference can start on inclusion. A chain reorganization could remove the deposit. "
          : "The safe or finalized block must reach the deposit block. ") + "Keep this tab open. " +
          "Stopping does not cancel the transaction. Check the deposit before ordering again.";
        item.append(note);
      }
    }
    if (!live) {
      const link = document.createElement("span");
      const chain = "chain_id" in summary ? summary.chain_id : undefined;
      if (lease.signature) link.append(chain ? paymentLinks(lease.signature, chain) : receiptLink(lease.signature));
      if (chain && lease.confirmation) {
        const note = document.createElement("p");
        note.textContent = "Confirmation interrupted. The deposit may still succeed. Check it before placing another order.";
        item.append(note);
      }
      const feedback = document.createElement("div");
      feedback.setAttribute("role", "status");
      item.append(link, action("Check deposit", () => {
        void task("Checking deposit…", "Deposit status unknown. Check again before funding a new order.", async () => {
          feedback.textContent = "";
          if (chain) {
            const status = await ethStatus(storage, order.orderId, lease.offset, signal);
            if (!status) {
              feedback.textContent = "No saved reservation for this lease.";
              return;
            }
            if (status.tx) link.replaceChildren(paymentLinks(status.tx, chain));
            const saved = status.lease;
            if (!saved) {
              feedback.textContent = "No deposit found at the latest block. Check the wallet for a pending transaction.";
              return;
            }
            feedback.textContent = saved.paidTicks + (saved.paidTicks === 1 ? " group" : " groups") + " collected · " +
              (saved.refunded ? ethAmount(status.remainder!) + " refunded" :
                saved.closed ? "Closed" : "Expiry " + new Date(saved.expiry * 1000).toLocaleString());
            if (status.refundTx) feedback.append(" · Refund ", paymentLinks(status.refundTx, chain));
            const refund = status.refund;
            if (refund) {
              if (status.refundTx) feedback.append(" · Check the previous refund before retrying. Both attempts may cost gas.");
              feedback.append(" · Original payer " + status.payer + " ",
                action((status.refundTx ? "Retry refund " : "Refund ") + ethAmount(status.remainder!) + " · gas required", () =>
                  void task("Requesting refund…", "Check this deposit and the original payer account before retrying.", async () => {
                    const hash = await refund();
                    feedback.replaceChildren("Refund confirmed · ", paymentLinks(hash, chain));
                  })));
            }
            return;
          }
          if (!vault) throw Error("Unlock the Solana buyer.");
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
