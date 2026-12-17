// From web/ after a Vite build (`- DIR` serves a build in DIR), or pass the
// standalone workbench HTML. No buyer, wallet, relay or network service is needed.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { preview } from "vite";

const [file, dir] = process.argv.slice(2);
const offline = file && file !== "-" ? file : undefined;
const fixture = new URL("../src/flows/native-r1-example.json", import.meta.url);
const envelope = JSON.parse(readFileSync(fixture, "utf8"));
// Use the separately maintained issuer pin, including when re-opening the export.
const pinSource = readFileSync(new URL("../src/flows/native-r1-pin.ts", import.meta.url), "utf8");
const [, pin] = /exampleKey\s*=\s*["']([0-9a-f]{64})["']/.exec(pinSource) ?? [];
assert(pin && envelope.public_key === pin, "example signer differs from the configured key");
const payload = JSON.parse(envelope.payload);
const paid = payload.legs.reduce((sum, leg) => sum + leg.paid, 0);
const refunded = payload.legs.reduce((sum, leg) => sum + leg.refund, 0);
const { chromium } = createRequire(import.meta.url)("playwright");
const server = offline ? undefined : await preview({ preview: { host: "127.0.0.1", port: 0, strictPort: false },
  ...(dir && { build: { outDir: resolve(dir) } }) });
let browser;
try {
  const base = offline ? pathToFileURL(offline) : new URL(server.resolvedUrls.local[0]);
  browser = await chromium.launch({
    executablePath: process.env.CHROME || undefined,
    args: ["--disable-background-networking", "--host-resolver-rules=MAP * ~NOTFOUND, EXCLUDE 127.0.0.1"],
  });
  const page = await browser.newPage({ viewport: { width: 390, height: 844 }, serviceWorkers: "block", reducedMotion: "reduce" });
  page.setDefaultTimeout(15_000);
  const context = page.context();
  const secrets = [envelope.public_key, envelope.signature, payload.commitment, envelope.payload];
  const containsReceipt = text => secrets.some(part => text.includes(part));
  let exposed = false;
  page.on("framenavigated", frame => { exposed ||= containsReceipt(frame.url()); });
  await context.routeWebSocket("**/*", socket => socket.close());
  await context.route("**/*", route => {
    const req = route.request();
    const url = new URL(req.url());
    exposed ||= containsReceipt(req.url() + JSON.stringify(req.headers()) + (req.postData() ?? ""));
    if (req.method() !== "GET" || url.search) return route.abort();
    if (offline) return url.href.split("#")[0] === base.href ? route.continue() : route.abort();
    if (url.origin !== base.origin || url.pathname.startsWith("/v1/")) return route.abort();
    return route.continue();
  });
  async function privateRoute(hash) {
    assert.equal(page.url(), new URL(hash, base).href);
    const state = await page.evaluate(() =>
      JSON.stringify([history.state, localStorage, sessionStorage, window.name]));
    assert(!containsReceipt(state) && !exposed, "receipt data escaped the in-memory view");
  }
  async function fits() {
    assert(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth + 1),
      "receipt journey overflows viewport");
  }
  const text = async selector => (await page.locator(selector).textContent()).trim();
  async function checkReceipt(source, trust) {
    await page.locator('[data-r1-receipt][data-state="verified"] #receipt-r1-result').waitFor();
    await privateRoute("#verify");
    assert((await text("#receipt-r1-source")).includes(source), "unexpected source");
    assert((await text("#receipt-r1-trust")).includes(trust), "unexpected trust statement");
    assert.equal(await text("#receipt-r1-key"), envelope.public_key);
    assert.equal(await text("#receipt-r1-commitment"), payload.commitment);
    const rows = await page.locator("#receipt-r1-legs tr").evaluateAll(list =>
      list.map(row => Array.from(row.cells, cell => cell.textContent.trim())));
    assert.deepEqual(rows, payload.legs.map(leg =>
      [String(leg.worker), leg.ticks + "/" + leg.capacity, String(leg.paid + leg.refund),
        String(leg.paid), String(leg.refund)]));
    for (const [name, amount] of Object.entries({ paid, refund: refunded, remaining: payload.remaining })) {
      assert.equal((await text("#receipt-r1-" + name)).replace(/\D/g, ""), String(amount), "R1 " + name);
    }
    await fits();
  }
  async function emptyPanel() {
    await page.locator('[data-r1-receipt][data-state="idle"]').waitFor();
    assert(await page.locator("#receipt-r1-result").isHidden());
    assert.equal(await page.locator("#receipt-r1-pin").inputValue(), "");
    assert.equal(await page.locator("#receipt-r1-file").evaluate(input => input.files.length), 0);
    assert(!containsReceipt(await page.locator("[data-r1-receipt]").textContent()), "stale details after reset");
  }

  await page.goto(new URL("#buy/native", base).href);
  await page.locator("[data-r1-example]").click();
  await page.locator("[data-r1-proof]").waitFor();
  await privateRoute("#buy/native");
  assert.equal(await text("[data-r1-key]"), envelope.public_key);
  assert.equal(await text("[data-r1-commitment]"), payload.commitment);
  assert.equal(await text("[data-r1-total]"), paid + " units");
  await fits();

  // Save the actual export before leaving Inference. The first handoff below
  // needs neither this file nor an issuer pasted into the receipt reader.
  const download = page.waitForEvent("download");
  await page.locator("[data-r1-download]").click();
  const file = await download;
  const parts = [];
  for await (const part of await file.createReadStream()) parts.push(part);
  const bytes = Buffer.concat(parts);
  assert.deepEqual(JSON.parse(bytes.toString("utf8")), envelope);
  await file.delete();
  const handoff = page.getByRole("button", { name: "Check this receipt", exact: true });
  await handoff.focus();
  await handoff.press("Enter");
  await checkReceipt("Recorded example", "Example key matched");
  if (!offline) {
    assert.equal(await text(".df-nav a[aria-current=page]"), "Proofs");
    assert.equal(await text(".df-tabs a[aria-current=page]"), "Receipt");
  }
  await page.setViewportSize({ width: 1400, height: 940 });
  // Exercise a second handoff independently of the pinned example. The
  // importer's optional key is trusted only if the reader supplied it.
  for (const expected of [undefined, pin]) {
    await page.goto(new URL("#buy/native", base).href);
    await page.locator("[data-r1-import]").click();
    if (expected) await page.locator("#r1-pin").fill(expected);
    await page.locator("#r1-file").setInputFiles({
      name: "export.json", mimeType: "application/json", buffer: bytes,
    });
    await handoff.click();
    await checkReceipt("Imported file", expected ? "Expected key matched" : "Signer unconfirmed");
    assert.equal(await page.locator("#receipt-r1-pin").inputValue(), expected ?? "");
  }

  await fits();

  await page.locator("#receipt-signed").click();
  await page.locator("section.notice").waitFor();
  if (await page.locator("#notice-other").isVisible()) await page.locator("#notice-other").click();
  await page.locator("#notice-file").waitFor();
  assert(await page.locator("#notice-result").isHidden());
  assert.equal(await page.locator("#notice-pin").inputValue(), "");
  await page.locator("#receipt-r1").click();
  await emptyPanel();

  // Identical bytes re-enter as an import, without inheriting the trust
  // assigned to the bundled example. Confirm the pin separately.
  await page.locator("#receipt-r1-file").setInputFiles({
    name: "r1-receipt.json", mimeType: "application/json", buffer: bytes,
  });
  await page.locator("#receipt-r1-check").click();
  await checkReceipt("Imported file", "Signer unconfirmed");
  await page.locator("#receipt-r1-pin").fill(pin);
  await page.locator("#receipt-r1-check").click();
  await checkReceipt("Imported file", "Expected key matched");
  await page.locator("#receipt-r1-clear").click();
  await emptyPanel();
  // Dropped JSON should select its verifier even while the market panel is open.
  await page.locator("#receipt-signed").click();
  const drop = await page.evaluateHandle(raw => {
    const transfer = new DataTransfer();
    transfer.items.add(new File([raw], "r1-receipt.json", { type: "application/json" }));
    return transfer;
  }, bytes.toString("utf8"));
  await page.locator(".receipt-hub").dispatchEvent("drop", { dataTransfer: drop });
  await drop.dispose();
  await checkReceipt("Imported file", "Signer unconfirmed");
  await page.reload();
  await page.locator("#receipt-r1").click();
  await emptyPanel();
  await privateRoute("#verify");
  console.log((offline ? "Offline" : "Served") +
    " R1 Inference → Proofs › Receipt, export and reimport, issuer pin and cleanup passed on mobile and desktop.");
} finally {
  await browser?.close();
  await server?.close();
}
