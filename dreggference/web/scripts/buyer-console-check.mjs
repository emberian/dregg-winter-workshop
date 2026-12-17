// Exercise the real browser UI over an intercepted HTTPS origin. A virtual
// passkey and a temporary fee address, no chain traffic, signing or worker.
// Optional DREGG_BONSAI_2B_GGUF also runs the installed Wasm preparation.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { createReadStream } from "node:fs";
import { resolve } from "node:path";
import { createRequire } from "node:module";
import { createServer, preview } from "vite";
import { buyerTestOrigin, buyerTestArgs } from "./buyer-test-origin.mjs";
import { offerTerms, readyReport, registryReply, signOffers, siteSolana } from "./offer-fixture.mjs";

const require = createRequire(import.meta.url);
const { chromium } = require("playwright");
const pins = require("../src/flows/service-pins.json");
const model = process.env.DREGG_BONSAI_2B_GGUF;
const dir = process.argv[2];
if (model) {
  const hash = createHash("sha256");
  for await (const chunk of createReadStream(model)) hash.update(chunk);
  assert.equal(hash.digest("hex"), pins.model_sha256);
}
const site = "https://fi-demo.dregg.pro";
const solana = siteSolana();
const rpc = new URL(solana.rpc).href;
// The fixture operator's registry; each ready report carries an offer it signs at that second.
const registry = signOffers([], { solana });
const offer = now => signOffers([offerTerms(pins, solana.pool_id, now)], { solana }).offers[0];
const prompt = "The color of fresh snow is";
const { cert, key, pin } = buyerTestOrigin();
const options = { host: "127.0.0.1", port: 0, strictPort: false, https: { cert, key } };
const server = dir
  ? await preview({ preview: options, build: { outDir: resolve(dir) } })
  : await createServer({ server: { ...options, hmr: false } });
let browser;
try {
  if (!dir) await server.listen();
  browser = await chromium.launch({
    channel: process.env.CHROME_CHANNEL || "chrome", args: buyerTestArgs(pin, server.httpServer.address().port),
  });
  const page = await browser.newPage({ viewport: { width: 1366, height: 980 } });
  const failures = [];
  if (process.env.DEBUG_BUYER) {
    page.on("console", message => console.log(message.type(), message.text()));
    page.on("response", response => { if (!response.ok()) console.log(response.status(), response.url()); });
    await page.addInitScript(() => {
      window.Worker = class extends Worker {
        constructor(url, options) {
          super(url, options);
          this.addEventListener("message", ({ data }) => {
            if (data?.type === "error") console.error(data.message);
            if (data?.type === "progress" && data.progress.phase === "sketch")
              console.log("Sketch bytes", data.progress.bytes);
          });
        }
      };
    });
  }
  const cdp = await page.context().newCDPSession(page);
  await cdp.send("WebAuthn.enable");
  await cdp.send("WebAuthn.addVirtualAuthenticator", { options: {
    protocol: "ctap2", transport: "internal", hasResidentKey: true, hasUserVerification: true,
    isUserVerified: true, hasPrf: true,
  } });
  let balance = 0, busy = false;
  page.on("pageerror", e => failures.push(e.message));
  await page.context().routeWebSocket("**/*", route => {
    const url = new URL(route.url());
    if (dir || url.pathname !== "/" || !url.searchParams.has("token")) failures.push("Unexpected WebSocket");
    return route.close();
  });
  await page.context().route("**/*", async route => {
    const req = route.request();
    const url = new URL(req.url());
    const requestBody = req.postData() ?? "";
    if (requestBody.includes(prompt) || decodeURIComponent(url.href).includes(prompt)) failures.push("Private prompt leaked");
    if (url.href === site + "/v1/inference/offer" && req.method() === "GET") {
      const now = Math.floor(Date.now() / 1000);
      return route.fulfill({ json: busy
        ? { version: 2, status: "busy", available: false, observed_unix_s: now }
        : readyReport(offer(now), now) });
    }
    if (url.href === rpc) {
      const headers = {
        "access-control-allow-origin": site, "access-control-allow-methods": "POST",
        "access-control-allow-headers": "content-type",
      };
      if (req.method() === "OPTIONS") return route.fulfill({ headers, status: 204 });
      const { id, method, params } = req.postDataJSON();
      const result = registryReply(registry, method, params, { solana });
      if (result !== undefined) return route.fulfill({ headers, json: { id, jsonrpc: "2.0", result } });
      if (method === "getMinimumBalanceForRentExemption" || method === "getBalance")
        return route.fulfill({ headers, json: { id, jsonrpc: "2.0",
          result: method === "getBalance" ? { context: { slot: 1 }, value: balance } : 890880 } });
    }
    if (url.origin === site && !url.pathname.startsWith("/v1/") && req.method() === "GET") {
      return route.continue();
    }
    failures.push("Unexpected " + req.method() + " " + url.origin + url.pathname);
    await route.abort();
  });
  const panel = page.locator("#compute-view");
  const node = name => panel.locator(`[data-${name}]`);
  const screenshot = async label => {
    if (process.env.SCREEN_DIR)
      await page.screenshot({ path: resolve(process.env.SCREEN_DIR, label + ".png"), fullPage: true });
  };
  const layout = async width => {
    await page.setViewportSize({ width, height: 920 });
    assert(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), "Overflow at " + width);
  };
  await page.goto(site + "/#buy");
  await node("local-prompt").waitFor();
  assert.equal(await node("gpu").isChecked(), false);
  if (process.env.BUYER_WEBGPU === "1") await node("gpu").check();
  await screenshot("buyer");
  await node("local-prompt").fill(prompt);
  await node("tokens").fill("1");
  assert(await node("fund").isDisabled());
  await node("create").click();
  await page.locator("[data-lock]:visible,[data-failure]:not(:empty)").waitFor();
  assert.equal(await node("failure").innerText(), "", failures.join(", "));
  await node("lock").waitFor();
  assert(await node("create").isHidden());
  await node("wallet").selectOption("temporary");
  await node("connect").click();
  await panel.locator("[data-need]:not(:empty), [data-failure]:not(:empty)").waitFor({ timeout: 8000 });
  assert.equal(await node("failure").innerText(), "", failures.join(", "));
  await node("need").filter({ hasText: "895,884" }).waitFor();
  const address = await node("address").textContent();
  assert.match(address, /^[1-9A-HJ-NP-Za-km-z]{32,44}$/);
  assert(await node("fund").isDisabled());
  balance = 895884;
  await node("refresh-balance").click();
  await node("balance").filter({ hasText: "895,884" }).waitFor();
  assert(await node("fund").isDisabled());
  if (model) {
    const start = Date.now();
    await node("model").setInputFiles(model);
    await node("hash").filter({ hasText: "matched" }).waitFor({ timeout: 120000 });
    await node("prepare").click();
    await node("preparation").filter({ hasText: /Ready|failed/ }).waitFor({ timeout: 1800000 });
    assert.match(await node("preparation").textContent(), /Ready/);
    assert.match(await node("preparation").textContent(), process.env.BUYER_WEBGPU === "1" ? /WebGPU/ : /CPU/);
    console.log("GGUF + Wasm preparation", Date.now() - start, "ms");
    assert(await node("fund").isEnabled());
    await node("tokens").fill("5");
    assert(await node("fund").isDisabled());
    await node("tokens").fill("1");
    assert(await node("fund").isEnabled());
    busy = true;
    await node("refresh").click();
    await node("state").filter({ hasText: /busy/ }).waitFor();
    assert(await node("fund").isDisabled());
    busy = false;
    await node("refresh").click();
    await node("state").filter({ hasText: /available/ }).waitFor();
    assert(await node("fund").isEnabled());
    await node("local-prompt").fill(prompt + " ");
    assert(await node("fund").isDisabled());
  }
  await layout(375);
  await screenshot("buyer-mobile");
  await layout(320);
  await node("lock").click();
  assert.equal(await node("local-prompt").inputValue(), "");
  assert(await node("address").isHidden());
  assert(await node("create").isHidden());
  await node("unlock").click();
  await node("lock").waitFor();
  await node("wallet").selectOption("temporary");
  await node("connect").click();
  await node("balance").filter({ hasText: "895,884" }).waitFor();
  assert.equal(await node("address").textContent(), address);
  assert.deepEqual(failures, []);
  console.log("Isolated buyer passkey, payer, balance, lock and viewport checks passed");
} finally {
  await browser?.close();
  await server.close();
}
