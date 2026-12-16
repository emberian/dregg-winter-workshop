// Run from web/ with Playwright on NODE_PATH. Optionally pass a packed workbench HTML file.
// All API traffic is intercepted, including the loopback daemon.
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { createServer } from "vite";

const { chromium } = createRequire(import.meta.url)("playwright");
const file = process.argv[2];
const local = "http://127.0.0.1:47920";
const site = "https://workbench.test";
const daemon = "/v1/status",
  inference = "/v1/inference/status";
const instant = Date.parse("2026-12-15T12:00:00Z");
const session = {
  model: "Ternary-Bonsai-2-2B",
  model_commitment: "24b224a6f503d08ba673e5636604edb6c1148588ed0d000e356dd9decfaa1a8e",
  phase: "ready",
  ready: true,
  verified_ticks: 2,
  max_ticks: 4,
  gguf_sha256: "36061ad406df8a4903a6db005be350c50fabfaf717f9ef0acf4b76adcd9929fa",
};
const relay = {
  network: "solana-devnet",
  current_slot: "9007199254740993",
  leaf_count: 0,
  spine_tip_height: 42,
  rpc_url: "do-not-display",
};
let browser, server;
try {
  if (!file) {
    server = await createServer({ server: { host: "127.0.0.1", port: 0, strictPort: false, hmr: false } });
    await server.listen();
  }
  browser = await chromium.launch({ channel: process.env.CHROME_CHANNEL || "chrome" });
  for (const width of [1366, 375]) {
    const page = await browser.newPage({ offline: !!file, viewport: { width, height: 900 } });
    page.setDefaultTimeout(6000);
    const errors = [],
      calls = [];
    page.on("pageerror", (error) => errors.push(error.message));
    const origin = width === 1366 ? site : server?.resolvedUrls.local[0];
    const url = file ? pathToFileURL(resolve(file)) : new URL(width === 1366 ? "/" : "/flows/", origin);
    url.hash = "network";
    const expected = url.protocol === "https:" ? url.origin : local;
    const fixtures = {};
    await page.route("**/*", async (route) => {
      const req = route.request(),
        target = new URL(req.url());
      if (["file:", "blob:", "data:"].includes(target.protocol)) return route.continue();
      if (!file && [daemon, inference].includes(target.pathname)) {
        calls.push([req.method(), req.url()]);
        const headers = await req.allHeaders();
        if (headers.authorization || headers.cookie || headers.referer)
          errors.push("private request headers");
        return route.fulfill({
          headers: { "access-control-allow-origin": url.origin },
          ...fixtures[target.pathname],
        });
      }
      if (!file && !target.pathname.startsWith("/v1/") && target.origin === url.origin) {
        if (url.origin !== site) return route.continue();
        // Serve Vite assets under a synthetic HTTPS origin without a public connection.
        const response = await page.request.get(
          new URL(target.pathname + target.search, server.resolvedUrls.local[0]).href,
          { headers: { accept: req.headers().accept ?? "*/*" } },
        );
        return route.fulfill({ response });
      }
      errors.push("Unexpected request to " + target.origin);
      return route.abort();
    });
    await page.clock.install({ time: new Date(instant - 1000) });
    await page.clock.pauseAt(new Date(instant));
    await page.goto(url.href);
    const panel = page.locator(".network-work");
    await panel.waitFor();
    assert.equal(
      await panel
        .locator("dl > div")
        .first()
        .evaluate((el) => getComputedStyle(el).display),
      "grid",
    );
    const rows = () => panel.locator("dd b").allTextContents();
    const button = panel.getByRole("button");
    assert.deepEqual(await rows(), ["Not checked", "Not checked", "Not checked"]);
    assert.deepEqual(calls, []);
    if (file) {
      assert.equal(await button.count(), 0);
      assert.match(await panel.innerText(), /disabled/);
      assert.equal(
        await panel.getByRole("link", { name: "Open hosted workbench" }).getAttribute("href"),
        "https://fi-demo.dregg.pro/#network",
      );
    } else {
      const run = async (status, model) => {
        fixtures[daemon] = status;
        fixtures[inference] = model;
        await button.click();
        await panel.getByRole("button", { name: "Check again" }).waitFor();
        assert.deepEqual(
          calls.splice(0).sort(),
          [
            ["GET", expected + daemon],
            ["GET", expected + inference],
          ].sort(),
        );
        assert.doesNotMatch(await panel.innerText(), /do-not-display/);
      };
      const now = instant / 1000;
      await run({ json: relay }, { json: { ...session, checked_unix_s: now, updated_unix_s: now - 59 } });
      assert.deepEqual(await rows(), ["Responded", "File matched", "Ready"]);
      assert.match(await panel.innerText(), /9007199254740993 · 0 pool leaves · Spine height 42/);
      assert.match(await panel.innerText(), /2 of 4 ticks/);
      assert.match(await panel.innerText(), /2026-12-15 · 12:00:00 UTC/);
      if (process.env.SCREEN_DIR)
        await page.screenshot({
          path: resolve(process.env.SCREEN_DIR, "network-" + width + ".png"),
          fullPage: true,
        });
      await page.clock.fastForward(2100);
      assert.deepEqual(await rows(), ["Responded", "File matched", "Stale"]);
      await page.clock.fastForward(60000);
      assert.deepEqual(await rows(), ["Stale", "Stale", "Stale"]);
      assert.deepEqual(calls, []);
      const next = now + 62;
      await run(
        { json: { ...relay, current_slot: null, slot_error: "do-not-display" } },
        {
          json: {
            ready: false,
            phase: "unavailable",
            checked_unix_s: next,
            gguf_sha256: session.gguf_sha256,
          },
        },
      );
      assert.deepEqual(await rows(), ["Slot unavailable", "File matched", "Unavailable"]);
      await run(
        { json: { ...relay, network: "other" } },
        { json: { ...session, checked_unix_s: next - 61, updated_unix_s: next + 1 } },
      );
      await page.clock.fastForward(2000);
      assert.deepEqual(await rows(), ["Unconfirmed", "Stale", "Unavailable"]);
      await run(
        { status: 502, json: { error: "do-not-display" } },
        { json: { ...session, checked_unix_s: next, updated_unix_s: next, model_commitment: "wrong" } },
      );
      assert.deepEqual(await rows(), ["Unavailable", "File matched", "No current client report"]);
      await run({ json: relay }, { body: "<html>do-not-display</html>" });
      assert.deepEqual(await rows(), ["Responded", "Unavailable", "Unavailable"]);
    }
    assert(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    await panel.getByRole("link", { name: "Review a recorded purchase" }).click();
    await page.waitForSelector('#runs a[href="#inference/full"][aria-current]');
    assert.deepEqual(calls, []);
    assert.deepEqual(errors, []);
    console.log(width, file ? "offline" : expected, "network and recorded purchase checks passed");
    await page.close();
  }
} finally {
  await browser?.close();
  await server?.close();
}
