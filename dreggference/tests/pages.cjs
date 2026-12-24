// SPDX-License-Identifier: AGPL-3.0-or-later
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
  // A validator that holds one account of `CORE`: a ProtocolConfig of the version before this tree's.
  const CORE = "11111111111111111111111111111112";
  const old = Buffer.alloc(178);
  old.write("DRGCONF4");
  const answers = {
    getGenesisHash: () => "GH7ome3EiwEr7tu9JuTh2dpYWBJK3z69Xm1ZE3MEE6JC",
    getSlot: () => 7,
    getProgramAccounts: ([program]) => program === CORE ? [{ pubkey: "SysvarC1ock11111111111111111111111111111111", account: { data: [old.toString("base64"), "base64"] } }] : [],
  };
  const server = http.createServer(async (req, res) => {
    if (req.method === "POST") {
      let body = "";
      for await (const part of req) body += part;
      const { id, method, params } = JSON.parse(body);
      return res.writeHead(200, { "Content-Type": "application/json" }).end(JSON.stringify({ jsonrpc: "2.0", id, result: answers[method](params) }));
    }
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

    // 1. HTTP check of all four tabs, the JS Keccak-256 known answers, and a fetch from a validator.
    await page.goto("http://127.0.0.1:" + server.address().port);
    await page.waitForFunction(() => document.querySelector("#tk-verdict-title").textContent.startsWith("VERIFIED"));

    // Keccak-256 (pad 0x01) and the dregg-tab PayWord known answers, computed in the page.
    const kat = await page.evaluate(() => {
      const C = window.dreggCrypto;
      const K = window.DREGG_FIXTURES.paywordKat;
      const tab = C.hexToBytes(K.tabId);
      const chain = C.hexToBytes(K.chainId);
      const seed = C.hexToBytes(K.seed);
      let cur = seed;
      const steps = [];
      for (let i = 0; i < 3; i++) {
        cur = C.paywordStep(tab, chain, cur);
        steps.push(C.bytesToHex(cur));
      }
      const allowance = new Uint8Array(32).fill(0x44);
      const frame = C.tabTickFrame(tab, allowance, 1, C.paywordIterate(tab, chain, seed, 2));
      const verifier = C.tabTickVerifier({ tabId: tab, allowanceId: allowance, chainId: chain, payRoot: cur, maxTicks: 3, unitPrice: 7n });
      const first = verifier.verifyWireTick(frame);
      const replay = verifier.verifyWireTick(frame);
      const jump = C.tabTickVerifier({ tabId: tab, allowanceId: allowance, chainId: chain, payRoot: cur, maxTicks: 3, unitPrice: 7n, maxStepTicks: 1 })
        .verifyWireTick(C.tabTickFrame(tab, allowance, 3, seed));
      return {
        empty: C.bytesToHex(C.keccak256(new Uint8Array(0))),
        steps,
        frameLen: frame.length,
        frameHead: C.bytesToHex(frame.subarray(0, 8)),
        frameTick: C.bytesToHex(frame.subarray(72, 76)),
        framePreimage: C.bytesToHex(frame.subarray(76)),
        first,
        replay,
        jump,
        accrued: verifier.accruedPayout().toString(),
        checkpoints: C.tabClaimCheckpointTicks(0, 10000),
      };
    });
    assert.equal(kat.empty, "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470");
    assert.deepEqual(kat.steps, [
      "f1fa36341892a076343dc72bc718bfc0ff295439be1ae69ae1e6a7d98fbd7c15",
      "829270354d8d822ff30ee240d487307f67197ec9f2d144daf73f39b6ed37ae9d",
      "b8a3c53a127a0aaa0a6cceeac4797ee09cb84ebea29c242a2cbab7b365fb5230",
    ]);
    assert.equal(kat.frameLen, 108);
    assert.equal(kat.frameHead, Buffer.from("DTIK0001").toString("hex"));
    assert.equal(kat.frameTick, "01000000");
    // Tick 1 of a 3-tick chain reveals H^2(seed).
    assert.equal(kat.framePreimage, "829270354d8d822ff30ee240d487307f67197ec9f2d144daf73f39b6ed37ae9d");
    assert.deepEqual(kat.first, { delta: 1 });
    assert.deepEqual(kat.replay, { err: "StaleOrReplayTick" });
    assert.deepEqual(kat.jump, { err: "TickStepTooLarge" });
    assert.equal(kat.accrued, "7");
    assert.deepEqual(kat.checkpoints, [1808, 5904, 10000]);

    // No program is offered, since none is deployed. Accounts are read of the one that is named, and one of another layout is not decoded.
    for (const id of ["#prog-core", "#prog-col"]) assert.equal(await page.locator(id).inputValue(), "");
    assert.match(await page.locator("#devnet-tx-links").innerText(), /BOND_OPERATOR/);
    await page.locator("#rpc-url").fill("http://127.0.0.1:" + server.address().port);
    await page.locator("#btn-query-rpc").click();
    await page.waitForFunction(() => document.querySelector("#rpc-status-text").textContent.includes("Enter deployed Program ID"));
    await page.locator("#prog-core").fill(CORE);
    await page.locator("#btn-query-rpc").click();
    await page.waitForFunction(
      () => document.querySelector("#rpc-status-text").textContent.includes("Live RPC sync complete"),
      { timeout: 20000 }
    );
    assert.match(await page.locator("#rpc-account-log").innerText(), /1 account[\s\S]*DRGCONF4 178 B \(this tree's DRGCONF5 ProtocolConfig is 174 B\)/);

    // Tab 1: claim split, tick tamper rejection, and a signed OPEN_PQ_TAB tx preview.
    await page.locator("#btn-pay-sol").click();
    assert.match(await page.locator("#split-table-body").innerText(), /15% of net/);
    await page.locator("#btn-pay-dregg").click();
    assert.match(await page.locator("#split-table-body").innerText(), /0% \(\$DREGG escrow\)/);
    assert.match(await page.locator("#tk-frame-hex").innerText(), /^4454494b30303031.*\(108 B\)$/);
    await page.locator("#btn-tk-tamper").click();
    await page.waitForFunction(() => document.querySelector("#tk-verdict-title").textContent.startsWith("REJECTED · InvalidPaywordPreimage"));
    await page.locator("#btn-tk-verify").click();
    await page.waitForFunction(() => document.querySelector("#tk-verdict-title").textContent.startsWith("VERIFIED"));
    await page.locator("#btn-tk-sign-open").click();
    await page.waitForFunction(() => document.querySelector("#tk-verdict-title").textContent.startsWith("SIGNED"));
    assert.match(await page.locator("#tk-meta").innerText(), /OPEN_PQ_TAB \(op 26\) body=197 B accounts=7 .*sig_valid=true/);

    // Tab 2: verify-before-decrypt WASM lab (setup -> honest -> tamper with no further sk read).
    await page.locator('[data-tab="tab-zc"]').click();
    await page.locator("#btn-zc-setup").click();
    await page.waitForFunction(() => document.querySelector("#zc-verdict-title").textContent.startsWith("SETTLED"));
    await page.locator("#btn-zc-honest").click();
    await page.waitForFunction(() => document.querySelector("#zc-verdict-title").textContent.startsWith("RECOVERED"));
    const skAfterHonest = await page.locator("#zc-kpi-skreads").textContent();
    await page.locator("#btn-zc-tamper").click();
    await page.waitForFunction(() => document.querySelector("#zc-verdict-title").textContent.startsWith("REJECTED"));
    assert.equal(await page.locator("#zc-kpi-skreads").textContent(), skAfterHonest);

    // Tab 3: claim checkpoints under the 4096-step cap and the two-phase expiry windows.
    await page.locator('[data-tab="tab-settle"]').click();
    await page.locator("#btn-cp-plan").click();
    await page.waitForFunction(() => document.querySelector("#cp-verdict-title").textContent.startsWith("PLANNED · 3 claims"));
    assert.match(await page.locator("#cp-tbody").innerText(), /1,808[\s\S]*5,904[\s\S]*10,000/);
    assert.match(await page.locator("#cp-expiry-meta").innerText(), /INITIATE_TAB_EXPIRY accepted from slot 5,151 .*FINALIZE_TAB_EXPIRY accepted from slot 5,301/);
    await page.locator("#btn-cp-jump").click();
    await page.waitForFunction(() => document.querySelector("#cp-verdict-title").textContent.startsWith("REJECTED · StepTooLarge"));

    // Tab 4: SBF footprint, compute units, and the Lean module inventory.
    await page.locator('[data-tab="tab-metrics"]').click();
    const metricsText = await page.locator("#sbf-programs-tbody").innerText();
    assert.match(metricsText, /dreggference-program/);
    assert.match(metricsText, /dreggference-col-dispute/);
    assert.match(await page.locator("#cu-bench-tbody").innerText(), /CLAIM_PQ_TAB_TICKS \(op 27\), SOL\s+not yet measured/);

    // 2. Offline file:// check (loads hfhss_wire.wasm.js).
    await page.goto(pathToFileURL(path.join(root, "index.html")).href);
    await page.waitForFunction(() => document.querySelector("#tk-verdict-title").textContent.startsWith("VERIFIED"));
    await page.locator('[data-tab="tab-settle"]').click();
    await page.locator("#btn-cp-plan").click();
    await page.waitForFunction(() => document.querySelector("#cp-verdict-title").textContent.startsWith("PLANNED"));

    assert.deepEqual(errors, []);
    console.log("Playwright explorer check passed on HTTP and file:// with 0 console errors.");
  } finally {
    if (browser) await browser.close();
    await new Promise((resolve) => server.close(resolve));
  }
}

main().catch((error) => {
  console.error(error);
  process.exitCode = 1;
});
