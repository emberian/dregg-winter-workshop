// node scripts/buyer-eth-console-check.mjs WORKER_PORT ANVIL_PORT [MODEL.gguf]
// Set BUYER_STOP_EARLY=1 to interrupt a paid lease and recover unused ETH.
// The worker's signed offer supplies the test terms; its offer.json names the
// site's Solana program and genesis, and the registry reads are answered with
// accounts that enrol its signer (scripts/offer-fixture.mjs). Chrome can reach
// only our loopback origin, with a virtual passkey and Anvil's first unlocked
// fixture payer.
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { createServer } from "vite";
import { buyerTestOrigin, buyerTestArgs } from "./buyer-test-origin.mjs";
import { anvilFixture } from "./buyer-eth-fixture.mjs";
import { ethService, fulfillRpc, offerTerms, readyReport, registryReply, rpcUrl, servedOffer, signOffers, siteSolana }
  from "./offer-fixture.mjs";
const require = createRequire(import.meta.url);
const { chromium } = require("playwright");
const modelPins = require("../src/flows/service-pins.json");
const site = "https://fi-demo.dregg.pro";
const [, , rawPort, anvil, model] = process.argv;
const port = Number(rawPort);
assert(Number.isInteger(port) && port > 1023 && port < 65536);
const worker = "http://127.0.0.1:" + port;
const stop = process.env.BUYER_STOP_EARLY === "1";
const offer = async () => (await fetch(worker + "/offer", { redirect: "error", signal: AbortSignal.timeout(15000) })).json();
const solana = siteSolana();
const served = servedOffer(await offer(), solana);
const service = ethService(served.describe, modelPins);
// The page dials the endpoint the offer signs; this origin relays it to the worker.
assert.equal(served.describe.endpoint, "wss://fi-demo.dregg.pro/eth/bonsai", "offer.json session_url");
// A second, enrolled operator whose offers name another chain: the registry accepts them and
// the buyer refuses their terms.
const elsewhere = { ...service, chain_id: service.chain_id + 1 };
const sessions = ["wss://fi-demo.dregg.pro/eth/bonsai"];
const other = signOffers([], { solana, sessions });
const operator = { escrow: served.describe.pool, worker: served.describe.worker };
const changedOffer = now => readyReport(signOffers([offerTerms(elsewhere, operator, now)], { solana, sessions }).offers[0], now);
const fixture = await anvilFixture(Number(anvil), service, served.describe.pool);
const { cert, key, pin } = buyerTestOrigin();
const server = await createServer({
  plugins: [{
    name: "local-ethereum-pins", enforce: "pre",
    load(id) {
      if (id.endsWith("/eth-service-pins.json")) return JSON.stringify(fixture.deployment);
    },
  }],
  server: { host: "127.0.0.1", port: 0, strictPort: false, https: { cert, key }, hmr: false,
    proxy: { "/eth/bonsai": { target: worker, ws: true } } },
});
let browser;
try {
  await server.listen();
  browser = await chromium.launch({ channel: "chrome", args: buyerTestArgs(pin, server.httpServer.address().port) });
  const page = await browser.newPage({ viewport: { width: 1366, height: 980 } });
  const failures = [];
  page.on("pageerror", error => { console.error(error.message); failures.push(error.message); });
  const cdp = await page.context().newCDPSession(page);
  await cdp.send("WebAuthn.enable");
  await cdp.send("WebAuthn.addVirtualAuthenticator", { options: {
    protocol: "ctap2", transport: "internal", hasResidentKey: true, hasUserVerification: true,
    isUserVerified: true, hasPrf: true,
  } });
  await page.exposeFunction("anvilRequest", fixture.request);
  await page.addInitScript(() => { window.ethereum = { request: args => window.anvilRequest(args) }; });
  const prompt = "The capital of France is";
  let changed = false;
  await page.context().route("**/*", async route => {
    const req = route.request();
    const url = new URL(req.url());
    if (req.postData()?.includes(prompt) || decodeURIComponent(url.href).includes(prompt)) failures.push("Prompt leaked");
    if (url.href === site + "/v1/eth/inference/offer")
      return route.fulfill({ json: changed ? changedOffer(Math.floor(Date.now() / 1000)) : await offer() });
    if (url.href === rpcUrl(solana)) return fulfillRpc(route, (method, params) => {
      const result = registryReply([served, other], method, params, { solana });
      if (result === undefined) failures.push("Unexpected Solana request " + method);
      return result ?? null;
    });
    if (url.href === site + "/v1/inference/offer") return route.fulfill({ json: {
      version: 2, status: "busy", available: false, observed_unix_s: Math.floor(Date.now() / 1000),
    } });
    if (url.origin === site && req.method() === "GET" && !url.pathname.startsWith("/v1/")) return route.continue();
    failures.push("Unexpected " + req.method() + " " + url.origin + url.pathname);
    await route.abort();
  });
  const eth = page.locator('#compute-view > [data-chain="ethereum"]');
  const node = name => eth.locator("[data-" + name + "]");
  const text = (name, pattern, timeout = 30000) => node(name).filter({ hasText: pattern }).waitFor({ timeout });
  const layout = async width => {
    await page.setViewportSize({ width, height: 920 });
    assert(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), "Overflow at " + width);
  };
  await page.goto(site + "/#buy/ethereum");
  await text("state", "available");
  assert(!/lamports|SOL only/.test(await eth.innerText()));
  await node("local-prompt").fill(prompt);
  await node("tokens").fill("1");
  await text("cap", "0.000004 ETH");
  await node("create").click();
  await node("lock").waitFor({ timeout: 10000 });
  await node("connect").click();
  await text("balance", "ETH");
  await text("address", fixture.payer);
  await eth.locator('a[href="#buy"]').click();
  await page.locator('#compute-view > [data-chain="solana"] [data-local-prompt]').waitFor();
  await page.locator('#compute-view > [data-chain="solana"] a[href="#buy/ethereum"]').click();
  assert.equal(await node("local-prompt").inputValue(), prompt);
  await text("balance", "ETH");
  for (const width of [375, 320, 1366]) await layout(width);
  assert.equal(fixture.sends.length, 0);
  if (model) {
    if (process.env.BUYER_WEBGPU === "1") await node("gpu").check();
    await node("model").setInputFiles(model);
    await text("hash", "matched", 120000);
    console.log("Preparing model");
    await node("prepare").click();
    await text("preparation", /Ready|failed/, 1800000);
    assert.match(await node("preparation").textContent(), /Ready/);
    changed = true;
    await node("refresh").click();
    await text("state", /mismatch/);
    assert(await node("fund").isDisabled());
    changed = false;
    await node("refresh").click();
    await text("state", "available");
    assert.equal(fixture.sends.length, 0);
    console.log("Funding lease");
    await node("fund").click();
    if (stop) {
      await text("result", /[12] acknowledged/, 180000);
      await node("stop").click();
    }
    await text("result", /Complete|Stopped/, 180000);
    assert.match(await node("result").textContent(), stop ? /Stopped/ : /Complete/);
    if (!stop) await text("answer", /11751 local · 13 paid/);
    assert.equal(fixture.sends.length, 1);
    assert.equal(BigInt(fixture.sends[0].value), 4n * BigInt(service.unit_price));
    await page.reload();
    await node("unlock").click();
    if (stop) await text("result", /Stopped/);
    else {
      await text("answer", /11751 local · 13 paid/);
      await text("answer", /Bonsai output/);
      assert.match(await node("answer").locator("code").getAttribute("title"), /11751 13/);
    }
    const check = eth.getByRole("button", { name: "Check deposit" });
    for (let i = 0; i < 30; i++) {
      await check.click();
      await text("result", /groups? collected/);
      if (/[1-4] groups? collected/.test(await node("result").innerText())) break;
      await page.waitForTimeout(2000);
    }
    assert.match(await node("result").innerText(), stop ? /[1-3] groups? collected/ : /4 groups? collected/);
    if (stop) {
      await eth.getByRole("button", { name: /Refund .*gas required/ }).click();
      await text("result", /Refund confirmed/);
      assert.equal(fixture.sends.length, 2);
      assert.equal(BigInt(fixture.sends[1].value), 0n);
    }
    console.log(await node("result").innerText());
  }
  assert.deepEqual(failures, []);
  console.log("Ethereum buyer UI passed", fixture.sends.length, "transactions");
} finally {
  await browser?.close();
  await server.close();
}
