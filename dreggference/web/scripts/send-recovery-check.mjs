// Run in web/ with Playwright and Chrome. Mock the local daemon, use the real vault.
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { createServer } from "vite";
const { chromium } = createRequire(import.meta.url)("playwright");
const browser = await chromium.launch({ channel: process.env.CHROME_CHANNEL || "chrome" });
const server = await createServer({ server: { host: "127.0.0.1", port: 0, strictPort: false } });
try {
  await server.listen();
  const base = server.resolvedUrls.local[0];
  const url = new URL(base);
  url.searchParams.set("api", url.origin);
  const page = await browser.newPage();
  const errors = [];
  page.on("pageerror", error => errors.push(error.message));
  let online = false;
  const requests = [];
  await page.route("**/v1/**", route => {
    const req = route.request();
    requests.push([req.method(), new URL(req.url()).pathname + new URL(req.url()).search]);
    return route.fulfill(online ? { json: { network: "devnet", min_security_tier: "Everyday80", pool_scope: "02".repeat(32), pool_depth: 2 } }
      : { status: 503, json: { error: "Unavailable" } });
  });
  await page.goto(url.href);
  await page.click("#demo-passkey");
  await page.waitForFunction(() => document.querySelector("#scan-status-text").textContent.includes("Scan unavailable"));
  assert.equal(await page.locator("#balance-usdc").textContent(), "—");
  await page.click("#tab-send");
  await page.click("#send-lookup summary");
  await page.fill("#send-reference", "ab".repeat(32));
  online = true;
  await page.click("#check-send");
  await page.waitForFunction(() => document.querySelector("#send-placement").textContent.includes("may still settle"));
  assert.deepEqual(requests.slice(-2), [["GET", "/v1/status"], ["GET", "/v1/sync?after=0"]]);
  assert.equal(await page.textContent("#spend-tier"), "Everyday80");
  await page.check("#require-standard");
  assert.equal(await page.textContent("#spend-tier"), "Standard128");
  await page.uncheck("#require-standard");
  assert.equal(await page.textContent("#spend-tier"), "Everyday80");
  online = false;
  await page.click("#check-send");
  await page.waitForFunction(() => document.querySelector("#send-placement").textContent.includes("Scan failed"));
  await page.click("#tab-wallet");
  await page.click("#lock-wallet");
  assert.equal(await page.inputValue("#send-reference"), "");
  assert.equal(await page.textContent("#send-placement"), "");
  assert.deepEqual(errors, []);
  console.log("Offline unlock, send reference reconciliation, failed refresh and lock passed.");
} finally {
  await browser.close();
  await server.close();
}
