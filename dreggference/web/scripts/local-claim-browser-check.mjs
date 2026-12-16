// From web/ after a production build, with Playwright available.
// Supply the paid claims from check-market-network and a timeout claim.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { pathToFileURL } from "node:url";
import { preview } from "vite";

const [first, second, timeout, offline, alternative] = process.argv.slice(2);
assert(first && second && timeout, "Supply paired payment, single payment, timeout");
const { chromium } = createRequire(import.meta.url)("playwright");
const server = offline ? undefined : await preview({ preview: { host: "127.0.0.1", port: 0, strictPort: false } });
let browser;
try {
  const base = offline ? pathToFileURL(offline) : new URL(server.resolvedUrls.local[0]);
  browser = await chromium.launch(process.env.CHROME ? { executablePath: process.env.CHROME } : {});
  const page = await browser.newPage({ viewport: { width: 390, height: 844 }, serviceWorkers: "block" });
  page.setDefaultTimeout(10_000);
  let wasm = 0;
  await page.route("**/*", route => {
    const url = new URL(route.request().url());
    if (offline && url.protocol === "file:") return route.continue();
    if (offline || url.origin !== base.origin || route.request().method() !== "GET") return route.abort();
    if (url.pathname.endsWith("/dregg_explorer.wasm")) ++wasm;
    return route.continue();
  });
  await page.goto(new URL("#protocol/inference/full", base).href);
  await page.getByRole("button", { name: "Audit report" }).click();
  const panel = page.locator("section:has(> [data-proof])").last();
  const file = panel.locator("input");
  const proof = panel.locator("[data-proof]");
  async function check(inputs, want) {
    await file.setInputFiles(inputs);
    await page.waitForFunction(() => !document.querySelector("[data-proof]").textContent.startsWith("Checking"));
    assert.match(await proof.textContent(), want);
  }
  await check([first, second], /Worker payment and buyer change. Worker payment. Different channel/);
  await panel.locator("summary").click();
  assert(await panel.evaluate(e => e.scrollWidth <= e.clientWidth));
  await check(timeout, /Timeout refund/);
  if (alternative) await check([first, alternative], /Competing claims share a nullifier/);
  const copy = name => ({ name, mimeType: "application/octet-stream", buffer: readFileSync(first) });
  await check([copy("a.bin"), copy("b.bin")], /Count this claim once/);
  const bad = copy("c.bin");
  bad.buffer[400] ^= 1;
  await check([copy("a.bin"), bad], /Rejected claim 2. Proof verification failed/);
  assert.equal(await panel.locator("code").textContent(), "");
  assert.equal(wasm, offline ? 0 : 1);
  await file.setInputFiles(first);
  await panel.locator("[data-clear]").click();
  await check(timeout, /Timeout refund/);
  assert.equal(wasm, offline ? 0 : 2);
  console.log("Verified mobile comparison, refund, duplicate, changed proof, asset reuse and clear");
} finally {
  await browser?.close();
  await server?.close();
}
