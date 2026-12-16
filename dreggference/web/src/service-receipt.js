// Shared by a file:// viewer and the Node CLI. No network, storage or wallet.
// This checks the local report's arithmetic. Authentication and proof replay
// belong to the independently pinned auditor, before this report is exported.
(() => {
  "use strict";
  const maxBytes = 8192;
  const guarantee = "Local model replay and Pool5 settlement checked. No live transfer or portable proof.";
  const tiers = ["Everyday80", "Standard128"];
  const models = ["synthetic", "registered"];
  const purchase = /^[0-9a-f]{64}$/;

  function requireCondition(condition, message) {
    if (!condition) throw new Error(message);
  }

  function parseReceipt(text) {
    requireCondition(typeof text === "string" && text.length <= maxBytes &&
      new TextEncoder().encode(text).length <= maxBytes, "Choose a JSON bill of at most 8 KiB.");
    let receipt;
    try { receipt = JSON.parse(text); }
    catch { throw new Error("The bill is not valid JSON."); }

    // JSON.parse discards repeated keys and rounds number literals before
    // validation. Inspect the already syntax-checked tokens for those cases.
    const keys = [];
    const tokens = /"(?:[^"\\]|\\.)*"|[{}]|-?\d+(?:\.\d+)?(?:[Ee][+-]?\d+)?/g;
    for (const match of text.matchAll(tokens)) {
      const token = match[0];
      if (token === "{") keys.push(new Set());
      else if (token === "}") keys.pop();
      else if (token.startsWith('"')) {
        if (/^\s*:/.test(text.slice(match.index + token.length))) {
          const key = JSON.parse(token);
          const seen = keys[keys.length - 1];
          requireCondition(!seen.has(key), "The bill contains duplicate fields.");
          seen.add(key);
        }
      } else {
        requireCondition(/^(0|[1-9]\d*)$/.test(token), "Use nonnegative integer literals for bill amounts and counts.");
      }
    }
    return receipt;
  }

  function fields(obj, required, optional = []) {
    requireCondition(obj !== null && typeof obj === "object" && !Array.isArray(obj) &&
      required.every(key => Object.hasOwn(obj, key)) &&
      Object.keys(obj).every(key => required.includes(key) || optional.includes(key)),
      "Missing or unrecognized bill or comparison fields.");
  }

  function amount(value) {
    requireCondition(Number.isSafeInteger(value) && value >= 0 && !Object.is(value, -0),
      "Amounts and counts must be nonnegative safe integers.");
    return BigInt(value);
  }

  function validateServiceBill(bill, expected) {
    fields(bill, ["schema", "mode", "unit", "tier", "model", "purchase_id", "guarantee",
      "buyer", "seller", "workers", "verified_steps"]);
    requireCondition(bill.schema === "dregg.service.bill.v2" && bill.mode === "local_fixture" &&
      bill.unit === "quote" && bill.guarantee === guarantee, "Expected a local Pool5 replay bill in quote units.");
    requireCondition(tiers.includes(bill.tier) && models.includes(bill.model), "Unknown model or proof tier.");
    requireCondition(typeof bill.purchase_id === "string" && purchase.test(bill.purchase_id),
      "Invalid purchase identifier.");
    const {buyer, workers, seller} = bill;
    fields(buyer, ["recovered", "reserved", "change", "paid", "refunded", "remaining", "fees"]);
    fields(seller, ["proceeds"]);
    requireCondition(Array.isArray(workers) && workers.length <= 256, "Expected a bounded list of leases.");
    let totalPaid = 0n, totalReserved = 0n, totalRefunded = 0n, steps = 0n;
    for (let i = 0; i < workers.length; i++) {
      const worker = workers[i];
      fields(worker, ["lease", "ticks", "unit_price", "reserved", "paid", "refunded"]);
      requireCondition(worker.lease === i + 1, "Lease numbers must be distinct and in award order.");
      const ticks = amount(worker.ticks);
      const price = amount(worker.unit_price);
      const reserved = amount(worker.reserved);
      const paid = amount(worker.paid);
      const refunded = amount(worker.refunded);
      requireCondition(ticks * price === paid && paid + refunded === reserved,
        "A lease disagrees with its rate, ticks or refund.");
      requireCondition(price > 0n, "Lease unit price must be positive.");
      totalPaid += paid;
      totalReserved += reserved;
      totalRefunded += refunded;
      steps += ticks;
    }
    requireCondition(amount(bill.verified_steps) === steps, "Verified steps differ from billed ticks.");
    requireCondition(amount(buyer.paid) === totalPaid && amount(buyer.reserved) === totalReserved &&
      amount(buyer.refunded) === totalRefunded, "Buyer totals disagree with the leases.");
    amount(seller.proceeds);
    const fees = amount(buyer.fees);
    const change = amount(buyer.change);
    requireCondition(totalReserved + fees + change === amount(buyer.recovered) &&
      change + totalRefunded === amount(buyer.remaining), "The buyer's change or remaining balance does not reconcile.");

    if (expected !== undefined) {
      fields(expected, ["budget", "tier", "model"], ["maxUnitPrice", "purchaseId", "workers", "fees"]);
      requireCondition(amount(expected.budget) >= totalReserved + fees, "Reservation and fees exceed your budget.");
      requireCondition(expected.tier === bill.tier, "Proof tier differs from your request.");
      requireCondition(expected.model === bill.model, "Model differs from your request.");
      if (Object.hasOwn(expected, "fees")) {
        requireCondition(amount(expected.fees) === fees, "Fees differ from approved terms.");
      }
      if (Object.hasOwn(expected, "workers")) {
        requireCondition(Array.isArray(expected.workers) && expected.workers.length === workers.length,
          "Lease count differs from approved terms.");
        for (let i=0; i<workers.length; i++) {
          const approved = expected.workers[i];
          fields(approved, ["lease", "unit_price", "reserved"], ["paid"]);
          requireCondition(approved.lease === workers[i].lease &&
            amount(approved.unit_price) === amount(workers[i].unit_price) &&
            amount(approved.reserved) === amount(workers[i].reserved) &&
            (!Object.hasOwn(approved,"paid") || amount(approved.paid) === amount(workers[i].paid)),
            "Lease differs from independently supplied terms.");
        }
      }
      if (Object.hasOwn(expected, "maxUnitPrice")) {
        const ceiling = amount(expected.maxUnitPrice);
        requireCondition(workers.every(worker => amount(worker.unit_price) <= ceiling), "Unit price exceeds your limit.");
      }
      if (Object.hasOwn(expected, "purchaseId")) {
        requireCondition(expected.purchaseId === bill.purchase_id, "Purchase differs from your saved reference.");
      }
    }
    return bill;
  }

  globalThis.DreggServiceBill = Object.freeze({ parseReceipt, validateServiceBill, maxBytes });
})();
