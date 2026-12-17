// Cold browser exercise for the disposable native query-96 fixture. The
// local worker and original buyer have already exited. The file input is
// test-only; ordinary dispatch writes these same checkpoint records itself.
// See BUYER_CAPTURE in buyer-session-check.mjs for the live browser cut.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { resolve } from "node:path";
import { createServer } from "vite";
import { buyerTestOrigin, buyerTestArgs } from "./buyer-test-origin.mjs";

const { chromium } = createRequire(import.meta.url)("playwright");
const [, , fixture, gguf] = process.argv;
assert(fixture && gguf, "Pass a private native snapshot directory and the pinned GGUF.");
const path = name => resolve(fixture, name);
const { expected, ...pins } = JSON.parse(readFileSync(path("pins.json")));
const prompt = readFileSync(path("prompt"), "utf8");
assert.equal(pins.seq, 96);
assert.equal(pins.max_ticks, 4);
assert.equal(pins.paid_ticks, 3);
assert.equal(pins.chain_id, 31337);
assert.match(pins.funding_tx, /^0x[0-9a-f]{64}$/);
assert.match(pins.escrow, /^0x[0-9a-f]{40}$/);
const origin = "https://fi-demo.dregg.pro";
const { cert, key, pin } = buyerTestOrigin();
const server = await createServer({
  optimizeDeps: { entries: ["src/buyer/console.ts", "src/buyer/private-recovery.ts"] },
  publicDir: process.env.BUYER_ASSETS ?? "public",
  cacheDir: "node_modules/.vite-continuation",
  server: { host: "127.0.0.1", port: 0, strictPort: false, https: { cert, key }, hmr: false },
});
let browser;
try {
  await server.listen();
  browser = await chromium.launch({ channel: "chrome", args: buyerTestArgs(pin, server.httpServer.address().port) });
  // Separate browser profiles model a cut before or after saving the reply.
  await exercise(true, true);
  if (!process.argv.includes("--forget-only")) {
    for (const saved of [true, false]) await exercise(saved, false);
  }
} finally {
  await browser?.close();
  await server.close();
}

async function exercise(saved, forget) {
  const context = await browser.newContext();
  const page = await context.newPage();
  const cdp = await context.newCDPSession(page);
  await cdp.send("WebAuthn.enable");
  await cdp.send("WebAuthn.addVirtualAuthenticator", { options: {
    protocol: "ctap2", transport: "internal", hasResidentKey: true, hasUserVerification: true,
    isUserVerified: true, hasPrf: true,
  } });
  let unexpected = 0;
  await context.routeWebSocket("**/*", ws => { unexpected++; return ws.close(); });
  await context.route("**/*", route => {
    const request = route.request();
    const url = new URL(request.url());
    if (url.origin !== origin || request.method() !== "GET" || url.pathname.startsWith("/v1/") ||
        decodeURIComponent(url.href).includes(prompt)) {
      unexpected++;
      return route.abort();
    }
    if (url.pathname === "/test") return route.fulfill({
      contentType: "text/html", headers: {
        "cross-origin-opener-policy": "same-origin", "cross-origin-embedder-policy": "require-corp",
      }, body: `<!doctype html><link rel="icon" href="data:,">
        <link rel="stylesheet" href="/src/desk.css"><link rel="stylesheet" href="/src/enamel.css">
        <link rel="stylesheet" href="/src/instrument-faces.css"><link rel="stylesheet" href="/src/workbench.css">
        <link rel="stylesheet" href="/src/compute.css">
        <input type=file multiple hidden id=snapshot><input id=quantity type=number value=1 hidden>
        <section id="compute-view"><div data-chain="ethereum" class="compute">
        <section class="cp-panel"><div class="cp-body"><div data-view="browser" id=buyer></div></div></section>
        </div></section>`,
    });
    return route.continue();
  });
  await page.goto(origin + "/test");
  const inputs = saved ? [path("query"), path("reply")] : [path("query")];
  await page.setInputFiles("#snapshot", inputs);
  const recorded = await page.evaluate(async pins => {
    const { createHardwarePasskey } = await import("/src/webauthn_prf.ts");
    const { paymentStorage } = await import("/src/buyer/payment-storage.ts");
    const { storeOrder } = await import("/src/buyer/private-recovery.ts");
    // The installed Ethereum terms; the escrow and worker are the snapshot operator's.
    const ethDeployment = (await import("/src/flows/eth-service-pins.json")).default;
    const key = await createHardwarePasskey();
    const storage = await paymentStorage(key.prf);
    key.prf.fill(0);
    const order = {
      orderId: crypto.randomUUID(), phase: "computing", created: Date.now(), tokens: 1,
      service: { ...ethDeployment.service, network: "ethereum-anvil", chain_id: pins.chain_id,
        worker: pins.settlement.worker, worker_owner: pins.worker_owner, p12: pins.p12, early_ticks: undefined,
        pool: pins.escrow, unit_price: String(pins.price_wei), worker_ed448_pk: pins.worker_ed448,
        worker_mldsa44_hash: pins.mldsa44_pin },
      maxWei: String(BigInt(pins.price_wei) * 4n),
      leases: [{ channel: pins.channel, signature: pins.funding_tx, count: 1, offset: 0,
        authorized: pins.paid_ticks, acknowledged: pins.paid_ticks,
        dpwBytesIn: pins.dpwBytesIn, dpwBytesOut: pins.dpwBytesOut }],
    };
    await storeOrder(storage, order, true);
    for (const file of document.querySelector("#snapshot").files) {
      const bytes = new Uint8Array(await file.arrayBuffer());
      try { await storeOrder(storage, order, false, { part: file.name, bytes }); }
      finally { bytes.fill(0); }
    }
    return order.pending.pin === pins.query_pin &&
      (!order.pending.replyPin || order.pending.replyPin === pins.reply_pin);
  }, pins);
  assert(recorded, "Fixture pins differ from the recorded query or reply.");

  // Inspect stored sizes with no unlock capability. Both writes carry
  // the AES-GCM nonce and tag. A cold passkey session reads them below.
  const sealed = await page.evaluate(async () => {
    const db = await new Promise((resolve, reject) => {
      const request = indexedDB.open("DreggFi/Bonsai/Devnet/v1");
      request.onsuccess = () => resolve(request.result);
      request.onerror = () => reject(request.error);
    });
    try {
      const rows = await new Promise((resolve, reject) => {
        const request = db.transaction("records").objectStore("records").getAll();
        request.onsuccess = () => resolve(request.result);
        request.onerror = () => reject(request.error);
      });
      const files = document.querySelector("#snapshot").files;
      return [...files].every(file => rows.some(row => row instanceof Uint8Array && row.length === file.size + 28));
    } finally { db.close(); }
  });
  assert(sealed, "Missing encrypted recovery records.");

  async function openOrder() {
    await page.reload();
    await page.evaluate(async () => {
      const { mountBuyer } = await import("/src/buyer/console.ts");
      // The installed Ethereum terms; the escrow and worker are the snapshot operator's.
      const ethDeployment = (await import("/src/flows/eth-service-pins.json")).default;
      const ui = mountBuyer(document.querySelector("#buyer"), document.querySelector("#quantity"), "",
        { ...ethDeployment.service, network: "ethereum-anvil", chain_id: 31337 });
      ui.update(1, undefined, "Offline");
    });
    await page.click("[data-unlock]");
    await page.waitForSelector("[data-lock]", { timeout: 12000 });
  }
  async function screenshot(stage) {
    for (const width of [320, 720]) {
      await page.setViewportSize({ width, height: 960 });
      const orders = page.locator("[data-orders]");
      assert(await orders.evaluate(panel => panel.scrollWidth <= panel.clientWidth), "Overflow at " + width);
      if (process.env.SCREEN_DIR) await orders.screenshot({
        path: resolve(process.env.SCREEN_DIR, (saved ? "saved" : "file") + "-" + stage + "-" + width + ".png"),
        mask: [page.locator("[data-leases] .cp-deposit > span")], maskColor: "#d2d7dc",
      });
    }
  }
  await openOrder();
  await page.waitForSelector("[data-recover]");
  assert.equal(await page.locator("[data-local-prompt]").inputValue(), "");
  assert(await page.locator("[data-fund]").isDisabled());
  if (forget) {
    page.once("dialog", dialog => dialog.dismiss());
    await page.click("[data-forget-query]");
    await openOrder();
    await page.waitForSelector("[data-recover]");
    page.once("dialog", dialog => dialog.accept());
    await page.click("[data-forget-query]");
    await page.locator("[data-result]").filter({ hasText: "Private query deleted" }).waitFor();
    await openOrder();
    await page.locator("[data-result]").filter({ hasText: "Private query deleted" }).waitFor();
    const intact = await page.evaluate(async () => {
      const { unlockHardwarePasskey } = await import("/src/webauthn_prf.ts");
      const { paymentStorage } = await import("/src/buyer/payment-storage.ts");
      const { listOrders } = await import("/src/buyer/session.ts");
      const key = await unlockHardwarePasskey();
      const storage = await paymentStorage(key.prf);
      key.prf.fill(0);
      const [order] = await listOrders(storage, true);
      return order.forgotten && !order.pending && !order.recovered && !order.result &&
        order.leases.length === 1 && order.leases[0].authorized === 3 &&
        order.leases[0].acknowledged === 3 && !(await storage.keys("session.private.")).length &&
        !(await storage.keys("session.signed.")).length;
    });
    assert(intact && unexpected === 0);
    console.log("Explicit forgetting removed both private records and preserved the payment journal.");
    await context.close();
    return;
  }
  await screenshot("before");
  if (!saved) {
    const reference = JSON.parse(await page.locator("[data-request-ref]").textContent());
    assert.deepEqual(reference, { channel: pins.channel, request_sha256: pins.request_sha256 });
    await page.setInputFiles("[data-result] input[type=file]", path("reply"));
  }
  await page.setInputFiles("[data-model]", gguf);
  await page.locator("[data-hash]").filter({ hasText: "SHA-256 matched" }).waitFor({ timeout: 120000 });
  await page.locator("[data-local-prompt]").fill(prompt);
  await page.click("[data-recover]");
  await page.waitForFunction(() => {
    if (document.querySelector("[data-failure]").textContent) throw new Error("Private recovery failed.");
    return document.querySelector("[data-answer]")?.hidden === false;
  }, undefined, { timeout: 300000 });
  assert(await page.locator("[data-answer] pre").textContent() === expected.text);
  await screenshot("after");
  await page.click("[data-lock]");
  assert.equal(await page.locator("[data-result]").textContent(), "");
  assert.equal(await page.locator("[data-local-prompt]").inputValue(), "");
  await openOrder();
  // The verified answer survives even if the prompt, model and temporary
  // recovery key are unavailable in this page.
  assert(await page.locator("[data-answer] pre").textContent() === expected.text);
  assert.equal(await page.locator("[data-recover]").count(), 0);
  await page.locator("[data-answer] summary").click();
  const [download] = await Promise.all([page.waitForEvent("download"), page.click("[data-save-reply]")]);
  assert.equal(download.suggestedFilename(), "bonsai-reply-96.bin");
  assert(readFileSync(await download.path()).equals(readFileSync(path("reply"))),
    "The exported signed receipt differs from the original wire bytes.");
  const valid = await page.evaluate(async ({ expected, pins }) => {
    const { unlockHardwarePasskey } = await import("/src/webauthn_prf.ts");
    const { paymentStorage } = await import("/src/buyer/payment-storage.ts");
    const { listOrders, publicReceipt } = await import("/src/buyer/session.ts");
    const key = await unlockHardwarePasskey();
    const storage = await paymentStorage(key.prf);
    key.prf.fill(0);
    const [order] = await listOrders(storage, true);
    const answer = order.recovered;
    const shared = publicReceipt(order);
    return answer.channel === pins.channel && answer.seq === pins.seq &&
      answer.query_pin === pins.query_pin && answer.reply_pin === pins.reply_pin &&
      answer.request_sha256 === expected.request_sha256 && answer.receipt_digest === expected.receipt_digest &&
      answer.tip === expected.tip &&
      JSON.stringify(answer.tokens) === JSON.stringify(expected.tokens) &&
      !order.pending && !order.result && !shared.recovered && shared.verifiedTokens === 0 &&
      shared.leases[0].authorized === 3 && shared.leases[0].acknowledged === 3 &&
      shared.leases[0].dpwBytesIn === pins.dpwBytesIn && shared.leases[0].dpwBytesOut === pins.dpwBytesOut &&
      (await storage.keys("session.private.")).length === 0 &&
      (await storage.keys("session.signed.")).length === 1;
  }, { expected, pins });
  assert(valid, "Recovery differs from the original query, response, result or payment.");
  assert.equal(unexpected, 0);
  console.log(saved ? "Saved reply" : "Attached reply",
    "verified in a cold console. Saved identical signed bytes after lock and reload. No wallet, worker or RPC calls.");
  await context.close();
}
