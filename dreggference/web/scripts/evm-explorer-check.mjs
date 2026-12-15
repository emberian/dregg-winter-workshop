// Run from web/ with Playwright and Chrome. All inputs come from checked-in captures.
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { createRequire } from "node:module";
import { createServer, preview } from "vite";

const { chromium } = createRequire(import.meta.url)("playwright");
const options = {host:"127.0.0.1", port:0, strictPort:true};
const outDir = process.env.SETTLEMENT_BUILD;
const server = outDir ? await preview({preview:options, build:{outDir}})
  : await createServer({server:{...options, hmr:false}});
let browser;
try {
  if (!outDir) {
    await server.listen();
    const {directRun, fast} = await server.ssrLoadModule("/src/settlement-runs.ts");
    for (const corrupt of [
      r => r.gas++, r => r.paidWei++, r => r.conditional = true, r => r.settled = false,
      r => r.publicationWire.bytes++, r => r.withdrawal.wire.pop(), r => r.proofBytes[0]++,
    ]) {
      const record = structuredClone(fast.data.runs.browser);
      corrupt(record.receipt);
      assert.throws(() => directRun("invalid", record));
    }
  }
  const url = new URL("/explorer/evm/", server.resolvedUrls.local[0]);
  browser = await chromium.launch({channel:process.env.CHROME_CHANNEL || "chrome"});
  for (const width of [1366, 360]) {
    const page = await browser.newPage({viewport:{width,height:900}});
    const errors = [];
    page.on("pageerror", e => errors.push(e.message));
    await page.route("**/*", route => {
      const request = new URL(route.request().url());
      if (request.origin === url.origin || request.protocol === "blob:") return route.continue();
      errors.push("Unexpected network request " + request.origin);
      return route.abort();
    });
    await page.goto(url.href + "#staged");
    const text = selector => page.locator(selector).innerText();
    const layout = async () => assert(await page.evaluate(() =>
      document.documentElement.scrollWidth <= window.innerWidth), "Horizontal overflow at " + width);
    await page.waitForSelector("#comparison button");
    assert.equal(await text("#retained"), "6 slots");
    assert.equal(await text("#checkpoints"), "0 slots");
    await page.click("#gasRail button:first-child");
    assert.match(await text("#running"), /verifier 1 slot/);
    await page.click("#cost button:last-child");
    assert.match(await text("#step"), /#19 · Withdrawal/);
    await layout();

    for (const [i, calls, gas] of [[0,3,28769277], [1,3,26095784], [2,5,37413213], [3,19,203299765]]) {
      const button = page.locator("#comparison button").nth(i);
      await button.click();
      assert.equal(await button.getAttribute("aria-pressed"), "true");
      assert.equal(await page.locator("#gasRail button").count(), calls);
      assert.equal(await page.isVisible("#changes"), i === 3);
      assert.equal(await page.isVisible("#persistent"), i === 3);
      assert.equal((await text("#setup")).includes("setup cost unavailable"), i >= 2);
      assert.match(await text("#running"), new RegExp(gas.toLocaleString("en-US")));
      await page.fill("#price", "-1");
      assert.match(await text("#eth"), /nonnegative/);
      await page.fill("#price", "2");
      assert.equal(await text("#eth"), (2*gas/1e9) + " ETH for " + calls + " transactions");
      await page.click("#cost button:nth-child(2)");
      assert.match(await text("#detail"), /76,021 gas · 4 bytes/);
      await layout();
    }
    await page.locator("#comparison button").first().click();
    assert.equal(new URL(page.url()).hash, "#browser");
    await page.reload();
    await page.waitForSelector("#comparison button[aria-pressed=true]");
    assert.equal(await page.locator("#gasRail button").count(), 3);
    for (const [button, state] of [["rebuild","verified"],["tamper","rejected"],["rebuild","verified"]]) {
      await page.click("#" + button);
      await page.waitForSelector("#outcome:not([data-state=loading])");
      assert.equal(await page.getAttribute("#outcome","data-state"), state, await text("#outcome"));
      assert.match(await text("#rebuilt"), /^0x[0-9a-f]{64}$/);
      assert.equal((await text("#rebuilt")) === (await text("#root")), state === "verified");
      await layout();
    }
    for (const id of ["download", "snapshot"]) {
      const waiting = page.waitForEvent("download");
      await page.click("#" + id);
      const data = JSON.parse(await readFile(await (await waiting).path(), "utf8"));
      if (id === "download") assert.equal(data.runs.browser.receipt.paidWei, 150);
      else {
        assert.equal(data.tier, "Everyday80");
        assert.deepEqual(Object.keys(data).sort(), ["address","invoice","reads","tier"]);
        assert.equal(data.reads.some(r => JSON.stringify(r.params).includes(data.invoice)), false);
      }
    }
    assert.deepEqual(errors, []);
    if (process.env.SCREEN_DIR) await page.screenshot({path:process.env.SCREEN_DIR + "/" + width + ".png",fullPage:true});
    console.log(width, await text("#outcome"), await text("#tradeoff"));
    await page.context().close();
  }
} finally {
  await browser?.close();
  await server.close();
}
