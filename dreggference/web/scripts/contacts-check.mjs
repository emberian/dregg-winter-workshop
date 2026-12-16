import { d2 } from "./pool5-fixture.mjs";
// Local Chrome, a simulated empty pool, the shipped Wasm vault and two valid addresses.
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { createServer } from "vite";

const { chromium } = createRequire(import.meta.url)("playwright");
const browser = await chromium.launch({ channel: process.env.CHROME_CHANNEL || "chrome" });
const server = await createServer({ server: { host: "127.0.0.1", port: 0, strictPort: false } });

try {
  await server.listen();
  const url = new URL(server.resolvedUrls.local[0]);
  url.searchParams.set("api", url.origin);
  const page = await browser.newPage();
  page.setDefaultTimeout(6000);
  const errors = [], calls = [], prompts = [];
  page.on("pageerror", e => errors.push(e.message));
  let accept = false;
  page.on("dialog", async dialog => {
    prompts.push(dialog.message());
    if (accept) await dialog.accept();
    else await dialog.dismiss();
  });
  await page.route("**/*", route => {
    const req = route.request();
    const reqUrl = new URL(req.url());
    if (reqUrl.origin !== url.origin) return route.abort();
    if (!reqUrl.pathname.startsWith("/v1/")) return route.continue();
    calls.push([req.method(), reqUrl.pathname, reqUrl.search]);
    return route.fulfill({ json: {
      ...d2, min_security_tier: "Everyday80",
      pool_depth: 2, pool_root: "03".repeat(32), assets: { usdc: "01".repeat(32) },
    } });
  });
  await page.goto(url.href);
  await page.click("#demo-passkey");
  await page.waitForFunction(() => document.querySelector("#scan-status-text").textContent.includes("owned notes"));
  await page.click("#tab-send");
  const [first, second] = await page.evaluate(async () => {
    const { VaultWasm } = await import("/src/vault.ts");
    const { bytesToHex, bytesToBase64Url } = await import("/src/encoding.ts");
    const vault = await VaultWasm.load({ threads: 1 });
    const results = [];
    for (const seed of [17, 19]) {
      const d = await vault.open(new Uint8Array(32).fill(seed));
      results.push({ address: "dreggfi5:" + bytesToBase64Url(d.raw), hex: bytesToHex(d.raw), root: bytesToHex(d.ownerRoot) });
      await vault.clear();
    }
    return results;
  });
  const pin = async label => {
    await page.fill("#contact-name", label);
    await page.press("#contact-name", "Enter");
    await page.waitForSelector("#pin-contact:not([disabled])", { state: "attached" });
  };
  await page.click("#contact-add summary");
  await page.fill("#send-recipient", "invalid");
  await pin("studio");
  assert.equal(prompts.length, 0);
  assert.equal(await page.isVisible("#contact-error"), true);
  await page.fill("#send-recipient", first.address);
  await pin("a/b");
  assert.match(await page.textContent("#contact-error"), /local name/);
  assert.equal(prompts.length, 0);
  await pin(" Studio ");
  assert.ok(prompts.at(-1).includes(first.root));
  assert.equal(await page.inputValue("#send-contact"), "");
  accept = true;
  await pin(" Studio ");
  assert.equal(await page.inputValue("#send-contact"), "studio");
  assert.ok((await page.textContent("#contact-review")).includes(first.root));
  const selected = () => page.evaluate(() => window.cipherclerk.requestSelectedContact());
  const share = await selected();
  assert.equal(share.ownerRoot5, first.root);
  assert.equal(Buffer.from(share.rawBase64, "base64").toString("hex"), first.hex);
  assert.equal(Object.hasOwn(share, "name"), false);
  accept = false;
  await assert.rejects(selected(), /declined/);

  // A change away and back still invalidates an outstanding request.
  await assert.rejects(page.evaluate(() => {
    const pending = window.cipherclerk.requestSelectedContact();
    const address = document.querySelector("#send-recipient");
    const original = address.value;
    address.value = "";
    address.dispatchEvent(new Event("input"));
    address.value = original;
    address.dispatchEvent(new Event("input"));
    return pending;
  }), /changed/);
  // Submit and edit in the same turn. Returning to the original text
  // must not let the in-flight operation use stale review context.
  await page.evaluate(() => {
    document.querySelector("#send-form").requestSubmit();
    const address = document.querySelector("#send-recipient");
    const original = address.value;
    address.value = "";
    address.dispatchEvent(new Event("input"));
    address.value = original;
    address.dispatchEvent(new Event("input"));
  });
  await page.waitForFunction(() => document.querySelector("#send-result").textContent.includes("Recipient changed"));
  // The owner field still matches after a discovery key change.
  const changed = first.hex.slice(0, -2) + (first.hex.endsWith("00") ? "01" : "00");
  await page.fill("#send-recipient", changed);
  await assert.rejects(selected(), /Select a saved contact/);
  await page.click("#send-submit");
  await page.waitForFunction(() => document.querySelector("#send-result").textContent.includes("differs from the pinned contact"));
  await page.click("#restore-contact");
  assert.equal(await page.inputValue("#send-recipient"), first.address);
  await page.fill("#send-recipient", second.address);
  assert.match(await page.textContent("#contact-review"), /differs/);
  await page.selectOption("#send-contact", "");
  assert.equal(await page.inputValue("#send-recipient"), "");
  await page.fill("#send-recipient", second.address);
  await page.click("#contact-add summary");
  accept = true;
  await pin("STUDIO");
  assert.match(await page.textContent("#contact-error"), /different descriptor/);
  await page.selectOption("#send-contact", "studio");
  assert.equal(await page.inputValue("#send-recipient"), first.address);
  // Same address in hex also works. The empty local pool stops before proof construction.
  await page.fill("#send-recipient", first.hex);
  await page.click("#send-submit");
  await page.waitForFunction(() => document.querySelector("#send-result").textContent.includes("Insufficient spendable"));
  accept = false;
  await page.click("#forget-contact");
  assert.equal(await page.inputValue("#send-contact"), "studio");
  accept = true;
  await page.click("#forget-contact");
  assert.equal(await page.locator("#send-contact option").count(), 1);
  await page.fill("#send-recipient", second.address);
  await page.click("#send-submit");
  await page.waitForFunction(() => document.querySelector("#send-result").textContent.includes("Insufficient spendable"));
  await page.click("#contact-add summary");
  await pin("studio");
  await page.click("#tab-wallet");
  await page.click("#lock-wallet");
  assert.equal(await page.locator("#send-contact option").count(), 1);
  assert.equal(await page.inputValue("#send-recipient"), "");
  assert.equal(await page.textContent("#contact-review"), "");
  await assert.rejects(selected(), /Unlock/);
  assert.ok(calls.every(([method, path, query]) =>
    method === "GET" && !path.includes("studio") && !query.includes("studio")));
  assert.deepEqual(await page.evaluate(() => [localStorage.length, sessionStorage.length]), [0, 0]);
  assert.deepEqual(errors, []);
  console.log("Local recipient pin, exact descriptor checks, consent, duplicate refusal, manual entry and lock passed.");
} finally {
  await browser.close();
  await server.close();
}
