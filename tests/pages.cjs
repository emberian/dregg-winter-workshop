// SPDX-License-Identifier: Apache-2.0 OR MIT
// Usage: node tests/pages.cjs (requires Playwright and Chrome).
const assert = require("node:assert/strict");
const fs = require("node:fs/promises");
const http = require("node:http");
const path = require("node:path");
const { chromium } = require("playwright");

async function main() {
  const root = path.resolve(__dirname, "../docs");
  const mime = { ".html": "text/html", ".js": "text/javascript", ".css": "text/css" };
  const server = http.createServer(async (req, res) => {
    const url = new URL(req.url, "http://localhost");
    const file = path.resolve(root, "." + (url.pathname === "/" ? "/index.html" : url.pathname));
    if (!file.startsWith(root + path.sep)) return res.writeHead(403).end();
    try {
      const bytes = await fs.readFile(file);
      res.writeHead(200, { "Content-Type": mime[path.extname(file)] ?? "application/octet-stream" }).end(bytes);
    } catch {
      res.writeHead(404).end();
    }
  });
  await new Promise(resolve => server.listen(0, "127.0.0.1", resolve));
  let browser;
  try {
    browser = await chromium.launch({channel: "chrome"});
    const page = await browser.newPage();
    const errors = [];
    page.on("pageerror", error => errors.push(error.message));
    page.on("console", msg => { if (msg.type() === "error") errors.push(msg.text()); });
    await page.goto("http://127.0.0.1:" + server.address().port);
    assert.equal(await page.locator('[role=tab][aria-selected=true]').innerText().then(t=>t.split("\n")[0]),"1. Recorded LiteSVM SBF Trace Visualizer");
    await page.locator("#btn-r71-runall").click();
    await page.waitForFunction(() => document.querySelector("#r71-step-badge").textContent === `Step ${window.DREGG_FIXTURES.ring71.total_steps} / ${window.DREGG_FIXTURES.ring71.total_steps}`);
    const recordedCU = await page.evaluate(() => window.DREGG_FIXTURES.ring71.step_cu.reduce((a, b) => a + b, 0));
    assert.equal(await page.locator("#r71-total-cu").textContent(), `Recorded cumulative total: ${recordedCU.toLocaleString("en-US")} CU`);
    await page.locator('[data-tab="tab-fba"]').click();
    for (const [button, result] of [["honest","pass"],["tamper-salt","fail"],["honest","pass"]]) {
      await page.locator("#btn-fba-" + button).click();
      await page.waitForSelector("#fba-verdict.verdict-" + result);
    }
    await page.locator('[data-tab="tab-erasure"]').click();
    for (const [button, expected] of [["honest","VERIFIED"],["forge","REJECTED"],["lazy","REJECTED"],["honest","VERIFIED"]]) {
      await page.locator("#btn-er-" + button).click();
      await page.waitForFunction(prefix => document.querySelector("#er-verdict-title").textContent.startsWith(prefix), expected);
    }
    await page.locator('[data-tab="tab-workbench"]').click();
    await page.locator("#btn-burner-wallet").click();
    await page.locator("#btn-wb-encrypt").click();
    await page.locator("#btn-wb-sign").click();
    await page.waitForFunction(() => document.querySelector("#wb-verdict-title").innerText.startsWith("SIGNED"));
    await page.locator("#btn-wb-decrypt").click();
    await page.waitForFunction(() => document.querySelector("#wb-verdict-title").innerText.startsWith("DECRYPTED"));
    const fixture = await fs.readFile(path.join(root, "fixtures/erasure-receipt.bin"));
    const embedded = await page.evaluate(() => window.DREGG_FIXTURES.erasure.bytes_base64);
    assert.deepEqual(Buffer.from(embedded, "base64"), fixture);
    await page.goto(require("node:url").pathToFileURL(path.join(root, "index.html")).href);
    await page.locator('[data-tab="tab-erasure"]').click();
    await page.locator("#btn-er-honest").click();
    await page.waitForFunction(() => document.querySelector("#er-verdict-title").textContent.startsWith("VERIFIED"));
    assert.deepEqual(errors, []);
    console.log("Recorded SBF trace, auction and receipt checks passed with zero console errors.");
  } finally {
    if (browser) await browser.close();
    await new Promise(resolve => server.close(resolve));
  }
}
main().catch(error => { console.error(error); process.exitCode = 1; });
