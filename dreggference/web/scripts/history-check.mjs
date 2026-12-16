// Run from web/ with Playwright. Optionally pass a compiled panzk-zkvm
// lib-test executable to also verify the same tip in native Sheetpan.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { resolve } from "node:path";
import { createServer } from "vite";

const { chromium } = createRequire(import.meta.url)("playwright");
const frame = await readFile("src/flows/payment-32.ssp1");
// The 64 public bytes passed to the fresh verifier of the eight-block run.
// The browser independently reconstructs these from the requested calls.
const frontier = Buffer.from(
  "54919cbff8f42ebaa91fe506e8edfa131de9c389ac163efb5c0721d32ad19c90" +
  "17f154c34a5782eb2afc49c525c538638859c7360884fde8b5f9c8a77b4099b9", "hex");
if (process.argv[2]) {
  const cwd = await mkdtemp(resolve(tmpdir(), "sheetpan-history-"));
  try {
    await writeFile(resolve(cwd, "tip"), frame);
    await writeFile(resolve(cwd, "frontier"), frontier);
    const log = execFileSync(resolve(process.argv[2]),
      ["--ignored", "--exact", "lair::tests::journal::induction::worker", "--test-threads=1", "--nocapture"],
      { cwd, encoding: "utf8", env: { ...process.env, DSIG_THREADS: "2", DWW_IVC_JOB: "1,32" } });
    assert.match(log, /1 passed/);
    console.log("Native verifier accepted the original frame");
  } finally {
    await rm(cwd, { recursive: true });
  }
}

const server = await createServer({ server: { host: "127.0.0.1", port: 0, hmr: false } });
let browser;
try {
  await server.listen();
  const url = new URL("history-test", server.resolvedUrls.local[0]);
  browser = await chromium.launch({ channel: process.env.CHROME_CHANNEL || "chrome" });
  const page = await browser.newPage({ viewport: { width: 375, height: 800 } });
  page.setDefaultTimeout(5000);
  let corrupt;
  await page.route("**/*", async route => {
    const request = new URL(route.request().url());
    if (request.origin !== url.origin) return route.abort();
    if (request.href === url.href) return route.fulfill({
      contentType: "text/html",
      body: `<link rel="stylesheet" href="/src/flows/style.css"><div class="tool"></div>
        <script type="module">import { mountHistoryCheck } from "/src/flows/history-check.ts";
        mountHistoryCheck(document.querySelector(".tool"))</script>`,
    });
    if (corrupt && request.pathname.endsWith(corrupt.file) && !request.search.includes("url")) {
      const response = await route.fetch();
      const body = await response.body();
      body[corrupt.offset] ^= 1;
      return route.fulfill({ response, body });
    }
    return route.continue();
  });
  await page.goto(url.href);
  const output = page.locator("output[data-status]");
  assert.match(await output.innerText(), /match.*525,240.*999,003.*954.*43/);
  await page.click("summary");
  await page.locator("input").press("Home");
  assert.match(await page.locator("details").innerText(), /999,886.*109.*5\s+Original run · 527,256/);
  await page.getByText("Swap calls 1 and 2").click();
  assert.match(await output.innerText(), /different history.*999,003.*954.*43/);
  assert.equal(await output.getAttribute("data-status"), "refused");
  await page.getByText("Add 1 to call 1").click();
  assert.match(await output.innerText(), /999,002.*955.*43/);
  await page.getByText("Replay 32 calls").click();
  assert.equal(await output.getAttribute("data-status"), "ok");
  assert(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));

  for (const [file, offset, reason] of [
    [".sembook", 400, /payment book/], [".ssp1", 16, /key/],
    [".ssp1", 130, /eight blocks/], [".ssp1", 500664, /canopy/], [".ssp1", 512960, /canopy/],
    [".ssp1", 9000, /archived run/], [".ssp1", frame.length - 1, /padding/],
  ]) {
    corrupt = { file, offset };
    await page.reload();
    assert.match(await output.innerText(), reason);
    assert.equal(await output.getAttribute("data-status"), "error");
  }
  console.log("Browser replay, order, amounts, key, count, canopy, fingerprint and padding passed");
} finally {
  await browser?.close();
  await server.close();
}
