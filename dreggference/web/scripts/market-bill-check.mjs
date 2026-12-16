// node dreggference/web/scripts/market-bill-check.mjs [path-to-audited-bill.json]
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
  schema: "dregg.service.bill.v1", mode: "local_fixture", unit: "quote",
  purchase_id: "1a".repeat(32), tier: "Everyday80", model: "synthetic",
  guarantee: "Local model replay and Pool5 settlement checked. No live transfer or portable proof.",
  buyer: { recovered: 140, reserved: 20, change: 120, paid: 8, refunded: 12, remaining: 132 },
  seller: { proceeds: 110 }, verified_steps: 4,
  workers: [1,2].map(lease => ({ lease, ticks: 2, unit_price: 2, reserved: 10, paid: 4, refunded: 6 })),
};
edit("expected-tier", receipt.tier);
edit("expected-model", receipt.model);
edit("budget", "20");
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
assert.equal(String(ui.remaining.textContent), "132");
assert.deepEqual(cells(ui.workers.children[0]), ["1","2","2","10","4","6"]);
assert.deepEqual(cells(ui.totals.children[0]), ["Total","4","—","20","8","12"]);
let offset = 0;
for (const [id, amount] of [["change",120], ["refund",12], ["paid",8]]) {
  const bar = ui[id + "-bar"].attributes;
  assert.equal(Number(bar.x), offset * 100 / 140);
  assert.equal(Number(bar.width), amount * 100 / 140);
  offset += amount;
}
for (const [id, mismatch, restore] of [
  ["budget", "19", "20"], ["budget", "2e1", "20"], ["budget", "9007199254740993", "20"],
  ["limit", "1", "2"], ["limit", "2.5", "2"],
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
if (process.argv[2]) {
  const raw = readFileSync(process.argv[2]);
  const expected = validateServiceBill(parseReceipt(raw.toString("utf8")));
  drop(new Blob([raw]));
  await flush();
  assert.equal(ui.purchase.textContent === expected.purchase_id, true);
  assert.equal(ui.workers.children.length, expected.workers.length);
  assert.equal(ui.tier.textContent, expected.tier);
  assert.equal(ui.bill.hidden, false);
  console.log("Imported the supplied service bill.");
}
window.emit("pagehide");
empty();
console.log("Receipt UI passed accounting, order checks, rejected imports, replacement and clear.");
