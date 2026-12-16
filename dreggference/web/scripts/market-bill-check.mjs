// node dreggference/web/scripts/market-bill-check.mjs [bill.json ... | --jsonl < bills.jsonl]
// Run the standalone page's actual scripts and handlers without a browser or network.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { runInNewContext } from "node:vm";
import { setImmediate as flush } from "node:timers/promises";

const read = path => readFileSync(new URL("../" + path, import.meta.url), "utf8");
const html = read("market.html");
assert.match(html, /connect-src 'none'/);
assert.doesNotMatch(html, /(?:href|src)="(?:https?:|\/\/)/);
assert.match(read("src/market-bill.css"), /\[hidden\]/);

function element() {
  const handlers = new Map();
  return {
    children: [], dataset: {}, attributes: {}, value: "", textContent: "",
    classList: {add() {}, remove() {}},
    addEventListener(name, fn) { handlers.set(name, fn); },
    emit(name, event) { handlers.get(name)(event); },
    setAttribute(name, value) { this.attributes[name] = value; },
    append(child) { this.children.push(child); },
    replaceChildren() { this.textContent = ""; this.children.length = 0; },
    click() { this.emit("click"); },
    focus() {},
  };
}

const ids = [...html.matchAll(/\bid="([^"]+)"/g)].map(match => match[1]);
assert.equal(new Set(ids).size, ids.length);
const ui = Object.fromEntries(ids.map(id => [id, element()]));
const window = element();
const document = { getElementById: id => ui[id], createElement: element };
const context = { window, document, TextEncoder, TextDecoder };
for (const [, path] of html.matchAll(/<script defer src="([^"]+)"/g)) {
  runInNewContext(read(path), context, {filename: path});
}
const {validateServiceBill, parseReceipt} = context.DreggServiceBill;
const file = obj => new Blob([JSON.stringify(obj)]);
const drop = (...files) => window.emit("drop", {preventDefault() {}, dataTransfer: {files}});
function edit(id, value) {
  ui[id].value = value;
  ui[id].emit("input");
}
const cells = row => row.children.map(cell => cell.textContent);
const empty = () => {
  assert.equal(ui.bill.hidden, true);
  assert.equal(ui.intro.hidden, false);
  assert.equal(ui.purchase.textContent, "");
  assert.equal(ui.summary.hidden, true);
  assert.equal(ui.summary.textContent, "");
  assert.equal(ui.workers.children.length, 0);
  assert.equal(ui.totals.children.length, 0);
};
empty();

// Test input stays in this script. The reader itself opens without a bill.
const receipt = {
  schema: "dregg.service.bill.v2", mode: "local_fixture", unit: "quote",
  purchase_id: "1a".repeat(32), tier: "Everyday80", model: "synthetic",
  guarantee: "Local model replay and Pool5 settlement checked. No live transfer or portable proof.",
  buyer: { recovered: 93, fees: 3, reserved: 37, change: 53, paid: 16, refunded: 21, remaining: 74 },
  seller: { proceeds: 110 }, verified_steps: 4,
  workers: [
    { lease: 1, ticks: 3, unit_price: 3, reserved: 15, paid: 9, refunded: 6 },
    { lease: 2, ticks: 0, unit_price: 2, reserved: 8, paid: 0, refunded: 8 },
    { lease: 3, ticks: 1, unit_price: 7, reserved: 14, paid: 7, refunded: 7 },
  ],
};
edit("expected-tier", receipt.tier);
edit("expected-model", receipt.model);
const cap = receipt.buyer.reserved + receipt.buyer.fees;
edit("budget", String(cap));
ui.file.files = [file(receipt)];
ui.file.emit("change");
await flush();
assert.equal(ui.bill.hidden, false);
assert.equal(ui.intro.hidden, true);
assert.equal(ui.status.dataset.tone, "ok");
assert.equal(ui.comparison.dataset.tone, "ok");
assert.match(ui.comparison.textContent, /ID unchecked/);
assert.equal(ui.purchase.textContent, receipt.purchase_id);
assert.equal(ui.guarantee.textContent, receipt.guarantee);
function checkRendered({buyer, workers, verified_steps, tier, purchase_id}) {
  assert.equal(ui.bill.hidden, false);
  assert.equal(ui.purchase.textContent === purchase_id, true);
  assert.equal(ui.tier.textContent, tier);
  assert.equal(ui.workers.children.length, workers.length);
  assert.equal(ui["no-leases"].hidden, workers.length > 0);
  assert.equal(ui["lease-table"].hidden, workers.length === 0);
  for (const key of ["remaining", "recovered"]) assert.equal(String(ui[key].textContent), String(buyer[key]));
  workers.forEach((w, i) => assert.deepEqual(cells(ui.workers.children[i]),
    [w.lease, w.ticks, w.unit_price, w.reserved, w.paid, w.refunded].map(String)));
  assert.deepEqual(cells(ui.totals.children[0]),
    ["Total", verified_steps, "—", buyer.reserved, buyer.paid, buyer.refunded].map(String));
  let offset = 0;
  for (const id of ["change", "refund", "paid", "fees"]) {
    const amount = buyer[id === "refund" ? "refunded" : id];
    assert.equal(String(ui[id].textContent), String(amount));
    const bar = ui[id + "-bar"].attributes;
    assert.equal(Number(bar.x), buyer.recovered ? offset * 100 / buyer.recovered : 0);
    assert.equal(Number(bar.width), buyer.recovered ? amount * 100 / buyer.recovered : 0);
    offset += amount;
  }
  assert.equal(offset, buyer.recovered);
}
checkRendered(receipt);
assert.match(ui.comparison.textContent, /fees equal budget/);
for (const [id, mismatch, restore] of [
  ["budget", String(cap - 1), String(cap)], ["budget", "2e1", String(cap)],
  ["budget", "9007199254740993", String(cap)],
  ["expected-fees", "0", String(receipt.buyer.fees)],
  ["limit", "1", "7"], ["limit", "2.5", "7"],
  ["expected-tier", "Standard128", receipt.tier], ["expected-model", "registered", receipt.model],
  ["expected-id", "ef".repeat(32), receipt.purchase_id],
]) {
  edit(id, mismatch);
  assert.equal(ui.comparison.dataset.tone, "error");
  assert.equal(ui.summary.hidden, false);
  assert.equal(ui.summary.dataset.tone, "error");
  edit(id, restore);
  assert.equal(ui.comparison.dataset.tone, "ok");
}
assert.match(ui.comparison.textContent, /ID matches/);

for (const files of [
  [file(receipt), file(receipt)], [new Blob(["x".repeat(8193)])], [new Blob([Uint8Array.of(255)])],
  [new Blob(["{"])], [file({...receipt, buyer:{...receipt.buyer, paid:7}})],
  [file({...receipt, guarantee:"unconfirmed"})],
]) {
  drop(...files);
  await flush();
  empty();
  assert.equal(ui.status.dataset.tone, "error");
  assert.equal(ui.comparison.textContent, "");
}
const delayed = () => {
  let release;
  const pending = new Promise(resolve => { release = resolve; });
  drop({size: 500, arrayBuffer: () => pending});
  return async () => { release(await file(receipt).arrayBuffer()); await flush(); };
};
const late = delayed();
const other = {...receipt, purchase_id: "ab".repeat(32), tier: "Standard128", model: "registered"};
drop(file(other));
await flush();
await late();
assert.equal(ui.purchase.textContent, other.purchase_id);
assert.equal(ui.comparison.dataset.tone, "error");
const cancelled = delayed();
ui.clear.click();
await cancelled();
empty();
assert.equal(ui.budget.value, "");
assert.equal(ui["expected-id"].value, "");
assert.equal(ui.status.textContent, "");
assert.equal(ui["expected-fees"].value, "");
async function checkImport(raw) {
  const expected = validateServiceBill(parseReceipt(new TextDecoder("utf-8", {fatal:true}).decode(raw)));
  drop(new Blob([raw]));
  await flush();
  checkRendered(expected);
  edit("expected-model", expected.model);
  edit("expected-tier", expected.tier);
  edit("expected-fees", String(expected.buyer.fees));
  edit("budget", String(expected.buyer.reserved + expected.buyer.fees));
  assert.equal(ui.comparison.dataset.tone, "ok");
  assert.match(ui.comparison.textContent, /fees equal budget/);
}
for (const [workers, reserved] of [
  [[{ lease:1, ticks:0, unit_price:5, reserved:5, paid:0, refunded:5 }], 5],
  [[], 0],
]) {
  await checkImport(Buffer.from(JSON.stringify({
    ...receipt, workers, verified_steps:0,
    buyer: {recovered:reserved, reserved, fees:0, change:0, paid:0, refunded:reserved, remaining:reserved},
  })));
}
const args = process.argv.slice(2);
if (args.length === 1 && args[0] === "--jsonl") {
  const rows = readFileSync(0, "utf8").trim().split("\n");
  for (const raw of rows) await checkImport(Buffer.from(raw));
  console.log("Imported", rows.length, "supplied service bills.");
} else {
  for (const path of args) await checkImport(readFileSync(path));
  if (args.length) console.log("Imported", args.length, "supplied service bills.");
}
window.emit("pagehide");
empty();
console.log("Receipt UI passed accounting, order checks, rejected imports, replacement and clear.");
