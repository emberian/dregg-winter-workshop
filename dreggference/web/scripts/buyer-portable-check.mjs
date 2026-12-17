// The two HTTPS origins share a WebAuthn RP ID, never IndexedDB or
// localStorage. Keep the virtual authenticator attached through navigation;
// no test code needs to extract or copy a credential or a PRF result.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { resolve } from "node:path";
import { createServer } from "vite";
import { buyerTestOrigin, buyerTestArgs } from "./buyer-test-origin.mjs";
import { OPERATOR, PAYEE } from "./offer-fixture.mjs";

const { chromium } = createRequire(import.meta.url)("playwright");
const [, , fixture, model] = process.argv;
assert(fixture && model, "Pass a suspended native order directory and its registered GGUF.");
const path = name => resolve(fixture, name);
const { expected, ...pins } = JSON.parse(readFileSync(path("pins.json")));
// An order carries the operator its verified offer named, and a recovery file carries it on. The
// local snapshot was paid outside any registry, so the order names the fixture operator.
pins.operator = { operator: OPERATOR.operator, worker_owner: PAYEE, endpoint: "wss://fi-demo.dregg.pro/eth/bonsai" };
const prompt = readFileSync(path("prompt"), "utf8");
assert.equal(pins.seq, 96);
assert.equal(pins.max_ticks, 4);
assert.equal(pins.paid_ticks, 3);
assert.equal(pins.chain_id, 31337);
const origin = "https://fi-demo.dregg.pro";
const fresh = origin + ":8443";
const { cert, key, pin } = buyerTestOrigin();
const server = await createServer({
  optimizeDeps: { entries: ["src/buyer/console.ts"] },
  server: { host: "127.0.0.1", port: 0, strictPort: false, https: { cert, key }, hmr: false },
});
let browser;
let unexpected = 0;
try {
  await server.listen();
  browser = await chromium.launch({ channel: "chrome", args: buyerTestArgs(pin, server.httpServer.address().port) });
  for (const saved of [false, true]) await exercise(saved);
  assert.equal(unexpected, 0);
} finally {
  await browser?.close();
  await server.close();
}

async function buyerPage() {
  const context = await browser.newContext();
  const page = await context.newPage();
  const cdp = await context.newCDPSession(page);
  await cdp.send("WebAuthn.enable");
  await cdp.send("WebAuthn.addVirtualAuthenticator", { options: {
    protocol: "ctap2", transport: "internal", hasResidentKey: true, hasUserVerification: true,
    isUserVerified: true, hasPrf: true,
  } });
  await context.routeWebSocket("**/*", ws => { unexpected++; return ws.close(); });
  await context.route("**/*", route => {
    const r = route.request();
    const url = new URL(r.url());
    if (![origin, fresh].includes(url.origin) || r.method() !== "GET" ||
        url.pathname.startsWith("/v1/") || decodeURIComponent(url.href).includes(prompt)) {
      unexpected++;
      return route.abort();
    }
    if (url.pathname === "/test") return route.fulfill({
      contentType: "text/html", headers: {
        "cross-origin-opener-policy": "same-origin", "cross-origin-embedder-policy": "require-corp",
      }, body: '<!doctype html><link rel="icon" href="data:,"><input id="files" type="file" multiple hidden>' +
        '<input id="quantity" type="number" value="1" hidden><section class="compute" id="buyer"></section>',
    });
    return route.continue();
  });
  return page;
}

async function open(page, site, create = false) {
  await page.goto(site + "/test");
  await page.evaluate(async pins => {
    const { mountBuyer } = await import("/src/buyer/console.ts");
    // The installed Ethereum terms; the escrow and worker are the snapshot operator's.
    const ethDeployment = (await import("/src/flows/eth-service-pins.json")).default;
    const service = { ...ethDeployment.service, network: "ethereum-anvil", chain_id: pins.chain_id,
      pool: pins.escrow, unit_price: String(pins.price_wei), worker_ed448_pk: pins.worker_ed448,
      worker_mldsa44_hash: pins.mldsa44_pin, ...pins.operator };
    window.service = service;
    const ui = mountBuyer(document.querySelector("#buyer"), document.querySelector("#quantity"), "", service);
    ui.update(1, undefined, "Offline");
    window.readOrder = async () => {
      const { unlockHardwarePasskey } = await import("/src/webauthn_prf.ts");
      const { paymentStorage } = await import("/src/buyer/payment-storage.ts");
      const { listOrders } = await import("/src/buyer/session.ts");
      const key = await unlockHardwarePasskey();
      const storage = await paymentStorage(key.prf);
      key.prf.fill(0);
      return { storage, orders: await listOrders(storage, true) };
    };
  }, pins);
  await page.click(create ? "[data-create]" : "[data-unlock]");
  await page.waitForSelector("[data-lock]", { timeout: 12000 });
}

async function exercise(saved) {
  const page = await buyerPage();
  await open(page, origin, true);
  await page.setInputFiles("#files", saved ? [path("query"), path("reply")] : [path("query")]);
  await page.evaluate(async pins => {
    const { storeOrder } = await import("/src/buyer/private-recovery.ts");
    const { storage } = await window.readOrder();
    const order = {
      orderId: crypto.randomUUID(), phase: "computing", created: Date.now(), tokens: 1,
      service: window.service, maxWei: String(BigInt(pins.price_wei) * 4n),
      leases: [{ channel: pins.channel, signature: pins.funding_tx, count: 1, offset: 0,
        authorized: pins.paid_ticks, acknowledged: pins.paid_ticks,
        dpwBytesIn: pins.dpwBytesIn, dpwBytesOut: pins.dpwBytesOut }],
    };
    await storeOrder(storage, order, true);
    for (const file of document.querySelector("#files").files) {
      const bytes = new Uint8Array(await file.arrayBuffer());
      try { await storeOrder(storage, order, false, { part: file.name, bytes }); }
      finally { bytes.fill(0); }
    }
  }, pins);
  await open(page, origin);
  const [download] = await Promise.all([page.waitForEvent("download"), page.click("[data-export-query]")]);
  const file = await download.path();
  const encrypted = readFileSync(file);
  for (const secret of [readFileSync(path("query")).subarray(-32), readFileSync(path("reply")),
      Buffer.from(pins.channel), Buffer.from(pins.funding_tx), Buffer.from(prompt)]) {
    assert(!encrypted.includes(secret), "Plaintext escaped the encrypted file.");
  }
  const reject = async target => {
    await target.setInputFiles("[data-import-query]", file);
    await target.locator("[data-failure]").filter({ hasText: "Could not import" }).waitFor();
  };
  // A different virtual passkey cannot restore the file.
  const other = await buyerPage();
  await open(other, fresh, true);
  await reject(other);
  assert(await other.evaluate(async () => !(await (await window.readOrder()).storage.keys("")).length));
  await other.context().close();
  // Forget locally and attempt to replay the archive over the tombstone.
  page.once("dialog", dialog => dialog.accept());
  await page.click("[data-forget-query]");
  await page.locator("[data-result]").filter({ hasText: "Private query deleted" }).waitFor();
  await reject(page);
  assert(await page.evaluate(async () => {
    const { storage, orders } = await window.readOrder();
    return orders[0].forgotten && !(await storage.keys("session.private.")).length;
  }));
  // No hint, storage, wallet, or outstanding lease exists in this origin.
  await page.goto(fresh + "/test");
  assert(await page.evaluate(async () => !localStorage.length && !(await indexedDB.databases()).length));
  await open(page, fresh);
  await page.setInputFiles("[data-import-query]", file);
  await page.waitForSelector("[data-recover]", { timeout: 12000 });
  assert.match(await page.locator("[data-result]").textContent(), /read only/i);
  assert.equal(await page.locator("[data-leases] button").count(), 0);
  assert(await page.evaluate(async ({ pins, saved }) => {
    const { storage, orders } = await window.readOrder();
    const [order] = orders;
    return orders.length === 1 && order.archived && order.phase === "stopped" &&
      order.pending.pin === pins.query_pin && !!order.pending.replyPin === saved &&
      order.leases[0].signature === pins.funding_tx && order.leases[0].channel === pins.channel &&
      order.leases[0].authorized === pins.paid_ticks && order.leases[0].acknowledged === pins.paid_ticks &&
      order.leases[0].dpwBytesIn === pins.dpwBytesIn && order.leases[0].dpwBytesOut === pins.dpwBytesOut &&
      order.maxWei === String(BigInt(pins.price_wei) * 4n) &&
      (await storage.keys("")).length === (saved ? 3 : 2);
  }, { pins, saved }));
  await reject(page);
  await open(page, fresh);
  if (!saved) await page.setInputFiles("[data-result] input[type=file]", path("reply"));
  await page.setInputFiles("[data-model]", model);
  await page.locator("[data-hash]").filter({ hasText: "SHA-256 matched" }).waitFor({ timeout: 120000 });
  await page.fill("[data-local-prompt]", prompt);
  await page.click("[data-recover]");
  await page.waitForFunction(() => {
    if (document.querySelector("[data-failure]").textContent) throw new Error("Private recovery failed.");
    return document.querySelector("[data-answer]")?.hidden === false;
  }, undefined, { timeout: 300000 });
  assert.equal(await page.locator("[data-answer] pre").textContent(), expected.text);
  await reject(page);
  await open(page, fresh);
  assert(await page.evaluate(async ({ pins, expected }) => {
    const { storage, orders } = await window.readOrder();
    const [order] = orders;
    return order.archived && !order.pending && order.recovered.receipt_digest === expected.receipt_digest &&
      order.recovered.reply_pin === pins.reply_pin && order.leases[0].authorized === 3 &&
      order.leases[0].acknowledged === 3 && !(await storage.keys("session.private.")).length;
  }, { pins, expected }));
  console.log(saved ? "Saved reply" : "Attached reply",
    encrypted.length, "encrypted bytes. Restored in fresh storage, verified original answer. No new payment.");
  await page.context().close();
}
