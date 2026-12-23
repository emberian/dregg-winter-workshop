(() => {
  "use strict";
  const el = id => document.getElementById(id);
  const api = globalThis.DreggServiceBill;
  const text = (id, value) => { el(id).textContent = value; };
  const report = (id, value, tone = "") => {
    el(id).dataset.tone = tone;
    text(id, value);
    if (id === "comparison") {
      const summary = el("summary");
      summary.hidden = !bill;
      summary.dataset.tone = tone;
      summary.textContent = bill ? (value || "Compare with your order") + " ↓" : "";
    }
  };
  let bill;
  let generation = 0;

  function compare() {
    const budget = el("budget").value.trim();
    const fees = el("expected-fees").value.trim();
    const limit = el("limit").value.trim();
    const purchaseId = el("expected-id").value.trim();
    if (!budget) {
      report("comparison", purchaseId || limit || fees ? "Enter a budget to compare this purchase." : "");
      return;
    }
    const isAmount = raw => /^(0|[1-9][0-9]*)$/.test(raw) && Number.isSafeInteger(Number(raw));
    if (!isAmount(budget) || (limit && !isAmount(limit)) || (fees && !isAmount(fees))) {
      report("comparison", "Use whole quote units from 0 to 9,007,199,254,740,991.", "error");
      return;
    }
    if (purchaseId && !/^[0-9a-f]{64}$/.test(purchaseId)) {
      report("comparison", "Enter a purchase ID with 64 lowercase hexadecimal digits.", "error");
      return;
    }
    if (!bill) {
      report("comparison", "Choose a receipt to compare with this order.");
      return;
    }
    try {
      api.validateServiceBill(bill, {
        budget: Number(budget), tier: el("expected-tier").value, model: el("expected-model").value,
        ...(fees && { fees: Number(fees) }),
        ...(limit && { maxUnitPrice: Number(limit) }),
        ...(purchaseId && { purchaseId }),
      });
      const headroom = Number(budget) - bill.buyer.reserved - bill.buyer.fees;
      const margin = headroom === 0 ? "Reservations plus fees equal budget." :
        headroom.toLocaleString("en-US") + " quote units under budget.";
      report("comparison", margin + " Tier and model match. " +
        (fees ? "Fees match. " : "") +
        (limit && bill.workers.length ? "Rates within limit. " : "") +
        (purchaseId ? "Purchase ID matches." : "Purchase ID unchecked."), "ok");
    } catch (error) {
      report("comparison", error.message, "error");
    }
  }

  function row(target, cells) {
    const tr = document.createElement("tr");
    cells.forEach((value, index) => {
      const cell = document.createElement(index === 0 ? "th" : "td");
      if (index === 0) cell.scope = "row";
      else cell.dataset.label = ["", "Ticks", "Per tick", "Reserved", "Paid", "Returned"][index];
      cell.textContent = String(value);
      tr.append(cell);
    });
    el(target).append(tr);
  }

  function render(receipt) {
    const {buyer, seller, workers, verified_steps: steps} = receipt;
    text("recovered", buyer.recovered);
    text("remaining", buyer.remaining);
    const percent = amount => buyer.recovered ? amount * 100 / buyer.recovered : 0;
    let offset = 0;
    for (const [key, amount] of [["change", buyer.change], ["refund", buyer.refunded], ["paid", buyer.paid], ["fees", buyer.fees]]) {
      text(key, amount);
      const segment = el(key + "-bar");
      segment.setAttribute("x", String(percent(offset)));
      segment.setAttribute("width", String(percent(amount)));
      offset += amount;
    }
    text("seller", "The auction seller separately received " + seller.proceeds +
      " quote units. These proceeds are outside the buyer’s balance.");
    text("steps", steps + (steps === 1 ? " step reported" : " steps reported"));
    el("no-leases").hidden = workers.length !== 0;
    el("lease-table").hidden = workers.length === 0;
    for (const w of workers) {
      row("workers", [w.lease, w.ticks, w.unit_price, w.reserved, w.paid, w.refunded]);
    }
    row("totals", ["Total", steps, "—", buyer.reserved, buyer.paid, buyer.refunded]);
    text("tier", receipt.tier);
    text("model", receipt.model === "registered" ? "Registered" : "Synthetic");
    text("purchase", receipt.purchase_id);
    text("guarantee", receipt.guarantee);
    el("intro").hidden = true;
    el("bill").hidden = false;
    el("replace").hidden = false;
    report("status", "Amounts reconcile · Unsigned local Pool5 bill", "ok");
    bill = receipt;
    compare();
  }

  // Clear sensitive fields even when an import fails or is superseded.
  function forget() {
    bill = undefined;
    for (const id of ["purchase", "tier", "model", "guarantee", "steps", "seller",
      "recovered", "remaining", "change", "refund", "paid", "fees", "workers", "totals"]) {
      el(id).replaceChildren();
    }
    for (const name of ["change", "refund", "paid", "fees"]) {
      el(name + "-bar").setAttribute("width", "0");
      el(name + "-bar").setAttribute("x", "0");
    }
    report("status", "");
    report("comparison", "");
    el("intro").hidden = false;
    el("bill").hidden = true;
    el("replace").hidden = true;
    el("file").value = "";
  }

  function clear() {
    ++generation;
    forget();
    el("budget").value = "";
    el("limit").value = "";
    el("expected-fees").value = "";
    el("expected-id").value = "";
    el("expected-tier").selectedIndex = 0;
    el("expected-model").selectedIndex = 0;
    el("clear").hidden = true;
  }

  async function openFiles(files) {
    const id = ++generation;
    const count = files.length;
    const file = files[0];
    forget();
    el("clear").hidden = false;
    if (!api) return report("status", "Receipt reader unavailable. Keep service-receipt.js beside index.html.", "error");
    if (count !== 1) return report("status", "Choose one JSON bill at a time.", "error");
    if (file.size > api.maxBytes) return report("status", "Choose a JSON bill of at most 8 KiB.", "error");
    report("status", "Reading local file…");
    let contents;
    try {
      contents = new TextDecoder("utf-8", {fatal:true}).decode(await file.arrayBuffer());
    } catch {
      if (id === generation) report("status", "Cannot read this file. Choose a UTF-8 JSON bill.", "error");
      return;
    }
    if (id !== generation) return;
    let receipt;
    try {
      receipt = api.validateServiceBill(api.parseReceipt(contents));
    } catch (error) {
      report("status", error.message, "error");
      return;
    }
    render(receipt);
  }

  for (const id of ["open", "replace"]) el(id).addEventListener("click", () => el("file").click());
  el("file").addEventListener("change", () => {
    if (el("file").files.length) void openFiles(el("file").files);
  });
  el("clear").addEventListener("click", () => { clear(); el("open").focus(); });
  for (const id of ["budget", "limit", "expected-fees", "expected-tier", "expected-model", "expected-id"]) {
    el(id).addEventListener("input", () => {
      el("clear").hidden = false;
      compare();
    });
  }
  window.addEventListener("dragover", event => {
    event.preventDefault();
    el("drop").classList.add("over");
  });
  window.addEventListener("dragleave", event => {
    if (!event.relatedTarget) el("drop").classList.remove("over");
  });
  window.addEventListener("drop", event => {
    event.preventDefault();
    el("drop").classList.remove("over");
    void openFiles(event.dataTransfer.files);
  });
  window.addEventListener("pagehide", clear);
  clear();
})();
