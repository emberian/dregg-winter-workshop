// SPDX-License-Identifier: Apache-2.0 OR MIT
// Usage: node tests/pages.cjs (with Playwright available in NODE_PATH).
const assert = require("node:assert/strict");
const fs = require("node:fs/promises");
const http = require("node:http");
const path = require("node:path");
const { pathToFileURL } = require("node:url");
const { chromium } = require("playwright");

async function main() {
  const root = path.resolve(__dirname, "../docs");
  const mime = {
    ".html": "text/html",
    ".js": "text/javascript",
    ".css": "text/css",
    ".wasm": "application/wasm",
  };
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
  await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));

  let browser;
  try {
    browser = await chromium.launch({ channel: "chrome" });
    const page = await browser.newPage();
    const errors = [];
    page.on("pageerror", (error) => errors.push(error.message));
    page.on("console", (msg) => {
      if (msg.type() === "error") errors.push(msg.text());
    });

    // 1. Live HTTP check of all 4 tabs + compiled Rust hfhss_wire.wasm interactions + live Devnet state fetch
    await page.goto("http://127.0.0.1:" + server.address().port);
    await page.waitForFunction(() => document.querySelector("#ch-verdict-title").textContent.startsWith("VERIFIED"));

    // Verify pre-filled live Devnet Program IDs & finalized tx links + live read-only Devnet RPC fetch
    assert.equal(await page.locator("#prog-core").inputValue(), "Dn9oFTTPeNFbHBmgBUZPr97NPVv3XkcfAFrKPUN9u3En");
    assert.equal(await page.locator("#prog-col").inputValue(), "CRAoVPesiaS7TdLJFNLLfaUFXh4mgnhfcyLiNzYFRuP4");
    assert.match(await page.locator("#devnet-tx-links").innerText(), /PTJ1 RESOLVE_CELL/);
    await page.locator("#btn-query-rpc").click();
    await page.waitForFunction(
      () => document.querySelector("#rpc-status-text").textContent.includes("Live RPC sync complete"),
      { timeout: 20000 }
    );
    const liveLog = await page.locator("#rpc-account-log").innerText();
    assert.match(liveLog, /ProtocolConfig:.*DRGCONF4/);
    assert.match(liveLog, /ModelRecord:.*manifest\(2 matrices\)/);
    assert.match(liveLog, /SlashedMarker:.*DRGCSL01/);

    // Tab 1: DRGCHN01 channel split, tamper rejection, and signed OPEN_CHANNEL tx preview
    await page.locator("#btn-pay-sol").click();
    assert.match(await page.locator("#split-table-body").innerText(), /15% of net/);
    await page.locator("#btn-pay-dregg").click();
    assert.match(await page.locator("#split-table-body").innerText(), /0% \(\$DREGG fee waiver\)/);
    await page.locator("#btn-ch-tamper-sig").click();
    await page.waitForFunction(() => document.querySelector("#ch-verdict-title").textContent.startsWith("REJECTED"));
    await page.locator("#btn-ch-sign-open").click();
    await page.waitForFunction(() => document.querySelector("#ch-verdict-title").textContent.startsWith("SIGNED"));

    // Tab 2: Everyday80 Verify-Before-Decrypt WASM Lab (setup -> honest -> tamper with 0 extra sk reads)
    await page.locator('[data-tab="tab-zc"]').click();
    await page.locator("#btn-zc-setup").click();
    await page.waitForFunction(() => document.querySelector("#zc-verdict-title").textContent.startsWith("SETTLED"));
    await page.locator("#btn-zc-honest").click();
    await page.waitForFunction(() => document.querySelector("#zc-verdict-title").textContent.startsWith("RECOVERED"));
    const skAfterHonest = await page.locator("#zc-kpi-skreads").textContent();
    await page.locator("#btn-zc-tamper").click();
    await page.waitForFunction(() => document.querySelector("#zc-verdict-title").textContent.startsWith("REJECTED"));
    assert.equal(await page.locator("#zc-kpi-skreads").textContent(), skAfterHonest);

    // Tab 3: PTJ1 Multi-Width Court & ReceiptMmr WASM SHA-256 verification + tamper rejection
    await page.locator('[data-tab="tab-ptj1"]').click();
    await page.locator("#btn-mmr-verify").click();
    await page.waitForFunction(() => document.querySelector("#mmr-verdict-title").textContent.startsWith("VERIFIED"));
    await page.locator("#btn-mmr-tamper").click();
    await page.waitForFunction(() => document.querySelector("#mmr-verdict-title").textContent.startsWith("REJECTED"));

    // Tab 4: SBF Footprint & Lean 4 Proof Inventory
    await page.locator('[data-tab="tab-metrics"]').click();
    const metricsText = await page.locator("#sbf-programs-tbody").innerText();
    assert.match(metricsText, /dreggference-program/);
    assert.match(metricsText, /dreggference-col-dispute/);
    assert.doesNotMatch(metricsText, /darkfba|batch-sumcheck/i);

    // 2. Offline file:// verification (loads hfhss_wire.wasm.js cleanly)
    await page.goto(pathToFileURL(path.join(root, "index.html")).href);
    await page.waitForFunction(() => document.querySelector("#ch-verdict-title").textContent.startsWith("VERIFIED"));
    await page.locator('[data-tab="tab-ptj1"]').click();
    await page.locator("#btn-mmr-verify").click();
    await page.waitForFunction(() => document.querySelector("#mmr-verdict-title").textContent.startsWith("VERIFIED"));

    assert.deepEqual(errors, []);
    console.log("Playwright WASM explorer check passed on HTTP and file:// with 0 console errors.");
  } finally {
    if (browser) await browser.close();
    await new Promise((resolve) => server.close(resolve));
  }
}

main().catch((error) => {
  console.error(error);
  process.exitCode = 1;
});
