// Exercise the actual Compute panel with a streaming loopback response. No
// public server, wallet, prompt submission or inference operation is needed.
import "./pool5-network.mjs";
import assert from "node:assert/strict";
import { createReadStream } from "node:fs";
import { createRequire } from "node:module";
import { resolve } from "node:path";
import { createServer, preview } from "vite";
import { buyerTestArgs, buyerTestOrigin } from "./buyer-test-origin.mjs";

const require = createRequire(import.meta.url);
const { chromium } = require("playwright");
const pins = require("../src/flows/service-pins.json");
const model = process.env.DREGG_BONSAI_2B_GGUF;
const dir = process.argv[2];
const site = "https://fi-demo.dregg.pro";
const url = "/models/ternary-bonsai-2-2b.gguf";
const cache = "dreggfi-bonsai-" + pins.model_sha256 + ".gguf";
const { cert, key, pin } = buyerTestOrigin();
const config = { host: "127.0.0.1", port: 0, strictPort: false, https: { cert, key } };
const requests = [];
const errors = [];
let mode = "paused";
let preparing = false;
function intercept(s) {
  s.middlewares.use((req, res, next) => {
    if (req.url !== url) return next();
    if (req.method !== "GET" || req.headers.cookie || req.headers.authorization || req.headers.referer)
      errors.push("Unexpected credentials or request method");
    requests.push(mode);
    if (mode === "short") return res.writeHead(200, { "content-length": 4 }).end("GGUF");
    res.writeHead(200, { "content-type": "application/octet-stream", "content-length": 429183456 });
    if (mode === "paused") return res.write(Buffer.alloc(262144));
    const file = createReadStream(model, { start: mode === "corrupt" ? 4 : 0 });
    if (mode === "corrupt") res.write("XXXX");
    res.once("close", () => file.destroy());
    file.pipe(res);
  });
}
const plugins = [{ name: "browser-model", configureServer: intercept, configurePreviewServer: intercept }];
const server = dir
  ? await preview({ plugins, preview: config, build: { outDir: resolve(dir) } })
  : await createServer({ plugins, server: { ...config, hmr: false } });
let browser;
try {
  if (!dir) await server.listen();
  browser = await chromium.launch({
    channel: process.env.CHROME_CHANNEL || "chrome", args: buyerTestArgs(pin, server.httpServer.address().port),
  });
  const page = await browser.newPage({ viewport: { width: 375, height: 900 } });
  await page.context().addCookies([{ name: "sentinel", value: "test", url: site }]);
  await page.addInitScript(() => {
    if (!globalThis.StorageManager) return;
    window.cacheVisits = 0;
    const open = StorageManager.prototype.getDirectory;
    StorageManager.prototype.getDirectory = function() {
      window.cacheVisits++;
      return open.call(this);
    };
  });
  page.on("pageerror", error => errors.push(error.message));
  await page.route("**/*", route => {
    const req = route.request();
    const u = new URL(req.url());
    if (u.href === site + "/v1/inference/offer") return route.fulfill({
      json: { version: 2, status: "busy", available: false, observed_unix_s: Math.floor(Date.now() / 1000) },
    });
    if (u.origin !== site || req.method() !== "GET" || u.pathname.startsWith("/v1/") ||
        (!preparing && u.pathname.startsWith("/confidential-buyer.")) ||
        (u.pathname.startsWith("/models/") && u.href !== site + url)) {
      errors.push("Unexpected request " + u.pathname);
      return route.abort();
    }
    return route.continue();
  });
  const node = name => page.locator("#compute-view [data-" + name + "]");
  const wait = (text, timeout = 30000) => node("hash").filter({ hasText: text }).waitFor({ timeout });
  const files = () => page.evaluate(async () => {
    const list = [];
    for await (const name of (await navigator.storage.getDirectory()).keys()) list.push(name);
    return list.sort();
  });
  const open = async () => {
    const count = requests.length;
    await page.goto(site + "/#buy");
    await node("load-model").waitFor();
    await node("local-prompt").fill("Keep this local");
    await node("refresh").click();
    await node("state").filter({ hasText: "busy" }).waitFor();
    assert.equal(await page.evaluate(() => window.cacheVisits), 0);
    assert.equal(requests.length, count);
    assert(await node("prepare").isDisabled());
    assert(await node("fund").isDisabled());
  };
  await open();
  await node("model").setInputFiles({ name: "bad.gguf", mimeType: "application/octet-stream", buffer: Buffer.from("GGUF") });
  await wait(/Wrong model/);
  assert.equal(await page.evaluate(() => window.cacheVisits), 0);
  assert.deepEqual(requests, []);
  const partial = page.waitForResponse(site + url);
  await node("load-model").click();
  await partial;
  await wait(/Downloading/);
  await node("cancel-model").click();
  await wait(/cancelled/);
  assert.deepEqual(await files(), []);
  assert(await node("prepare").isDisabled());
  mode = "short";
  await node("load-model").click();
  await wait(/Wrong model size/);
  assert.deepEqual(await files(), []);
  assert.deepEqual(requests, ["paused", "short"]);
  if (model) {
    mode = "corrupt";
    await node("load-model").click();
    await wait(/failed SHA-256/, 120000);
    assert.deepEqual(await files(), []);
    assert(await node("prepare").isDisabled());
    mode = "good";
    const start = Date.now();
    await node("load-model").click();
    await wait(/Saved in browser cache/, 120000);
    console.log("429 MB stream, hash and OPFS commit", Date.now() - start, "ms");
    assert.deepEqual(await files(), [cache]);
    assert(await node("prepare").isEnabled());
    assert(await node("fund").isDisabled());
    await page.goto("about:blank");
    await open();
    await node("load-model").click();
    await wait(/Loaded from browser cache/, 120000);
    assert.deepEqual(requests, ["paused", "short", "corrupt", "good"]);
    assert(await node("prepare").isEnabled());
    if (process.env.BUYER_WEBGPU === "1") {
      // OPFS Files must survive structured cloning into the real buyer.
      await node("gpu").check();
      preparing = true;
      const start = Date.now();
      await node("prepare").click();
      await node("preparation").filter({ hasText: /Ready|failed/ }).waitFor({ timeout: 240000 });
      assert.match(await node("preparation").textContent(), /Ready.*WebGPU/);
      assert(await node("fund").isDisabled());
      console.log("Cached model into Wasm + WebGPU", Date.now() - start, "ms");
    }
    await page.evaluate(async () => (await navigator.storage.getDirectory()).getFileHandle("other", { create: true }));
    await node("delete-model").click();
    await wait(/Cached model deleted/);
    assert.deepEqual(await files(), ["other"]);
    assert(await node("prepare").isDisabled());
    await page.evaluate(async name => (await navigator.storage.getDirectory()).getFileHandle(name, { create: true }), cache);
    await node("load-model").click();
    await wait(/cached model failed/);
    assert.deepEqual(await files(), ["other"]);
    assert.deepEqual(requests, ["paused", "short", "corrupt", "good"]);
  }
  assert(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  assert.deepEqual(errors, []);
  console.log("Explicit model load, cache isolation, cancellation and rejection passed", requests);
} finally {
  await browser?.close();
  await server.close();
}
