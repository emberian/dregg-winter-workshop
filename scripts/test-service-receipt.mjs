// Run with node --test scripts/test-service-receipt.mjs. All fixtures are local.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import "../dreggference/web/src/service-receipt.js";
const { parseReceipt, validateServiceBill } = globalThis.DreggServiceBill;
const sample = {
  schema: "dregg.service.bill.v1", mode: "local_fixture", purchase_id: "ab".repeat(32),
  unit: "quote", tier: "Everyday80", model: "synthetic",
  guarantee: "Local model replay and Pool5 settlement checked. No live transfer or portable proof.",
  buyer: { recovered: 140, reserved: 20, change: 120, paid: 8, refunded: 12, remaining: 132 },
  seller: { proceeds: 110 },
  workers: [1, 2].map(lease => ({ lease, ticks: 2, unit_price: 2, reserved: 10, paid: 4, refunded: 6 })),
  verified_steps: 4,
};
const text = JSON.stringify(sample);
const expected = { budget: 20, tier: sample.tier, model: sample.model, purchaseId: sample.purchase_id, maxUnitPrice: 2 };

test("Both local proof tiers and model selections must match explicit terms", () => {
  for (const tier of ["Everyday80", "Standard128"]) {
    for (const model of ["synthetic", "registered"]) {
      const bill = { ...sample, tier, model };
      assert.equal(validateServiceBill(bill, { ...expected, tier, model }), bill);
    }
  }
  // A wallet with enough to pay for all accepted tokens may still lack the reservation.
  for (const diff of [{budget: 8}, {budget: "20"}, {tier: "Standard128"}, {model: "registered"},
                      {purchaseId: "cd".repeat(32)}, {maxUnitPrice: 1}, {amount: 20}]) {
    assert.throws(() => validateServiceBill(sample, { ...expected, ...diff }));
  }
  assert.throws(() => validateServiceBill(sample, {}));
});

test("JSON refuses duplicate keys, lossy numbers, invalid and oversized text", () => {
  assert.deepEqual(validateServiceBill(parseReceipt(JSON.stringify(sample, null, 2))), sample);
  for (const bad of [null, "{", " ".repeat(8193), "🐢".repeat(2049),
    text.replace('"paid":8', '"paid":100,"pa\\u0069d":8'),
    text.replace('"paid":8', '"paid":100,"paid":8'),
    text.replace('"paid":8', '"paid":8.0000000000000001'),
    text.replace('"paid":8', '"paid":8e0'),
    text.replace('"paid":8', '"paid":-0')]) {
    assert.throws(() => parseReceipt(bad));
  }
});

test("Fixture schema, every amount and individual lease allocation are checked", () => {
  for (const path of [[], ["buyer"], ["seller"], ["workers", 0], ["workers", 1]]) {
    const part = obj => path.reduce((v, k) => v[k], obj);
    for (const [key, value] of Object.entries(part(sample))) {
      const bad = structuredClone(sample);
      delete part(bad)[key];
      assert.throws(() => validateServiceBill(bad));
      part(bad)[key] = typeof value === "number" ? value + 1 : "private-untrusted-data";
      assert.throws(() => validateServiceBill(bad), err => !err.message.includes("private-untrusted-data"));
    }
    const extra = structuredClone(sample);
    part(extra).unrecognized = null;
    assert.throws(() => validateServiceBill(extra));
  }
  for (const value of [NaN, Infinity, 0.5, -1, -0, false, null, "4", 2 ** 53]) {
    assert.throws(() => validateServiceBill({ ...sample, verified_steps: value }));
  }
  const moved = structuredClone(sample);
  Object.assign(moved.workers[0], { ticks: 1, paid: 2, refunded: 8 });
  Object.assign(moved.workers[1], { ticks: 3, paid: 6, refunded: 4 });
  assert.throws(() => validateServiceBill(moved), /Lease terms/);
  assert.throws(() => validateServiceBill({ ...sample, workers: sample.workers.toReversed() }));
});

test("Terminal comparison emits machine-readable results without echoing the reference", () => {
  const run = (input, ...args) => spawnSync(process.execPath, [
    fileURLToPath(new URL("service-receipt.mjs", import.meta.url)), "-", ...args,
  ], { encoding: "utf8", input });
  const flags = ["--tier", "Everyday80", "--model", "synthetic", "--budget", "23"];
  const ok = run(text, ...flags, "--purchase-id", sample.purchase_id, "--max-unit-price", "2");
  assert.equal(ok.status, 0, ok.stderr);
  const summary = JSON.parse(ok.stdout);
  assert.equal(summary.comparison, "matched");
  assert.equal(summary.proof_verified, false);
  assert.equal(summary.unreserved_budget, 3);
  assert.equal(summary.purchase_reference_compared, true);
  assert.ok(!ok.stdout.includes(sample.purchase_id));
  for (const bad of [run(text), run(text, ...flags, "--budget", "20"),
    run(text, ...flags, "--purchase-id", "00".repeat(32)), run(text, ...flags, "--max-unit-price", "1"),
    run(Buffer.from([0xff]), ...flags), run(" ".repeat(8193), ...flags), run("private-untrusted-data", ...flags)]) {
    assert.equal(bad.status, 1);
    assert.equal(bad.stdout, "");
    assert.equal(JSON.parse(bad.stderr).comparison, "refused");
    assert.doesNotMatch(bad.stderr, /private-untrusted-data/);
  }
});
