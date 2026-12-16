// Run from web/ with Playwright and Chrome. All inputs come from checked-in captures.
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { createRequire } from "node:module";
import { createServer, preview } from "vite";

const { chromium } = createRequire(import.meta.url)("playwright");
const options = {host:"127.0.0.1", port:5237, strictPort:false};
const outDir = process.env.SETTLEMENT_BUILD;
const server = outDir ? await preview({preview:options, build:{outDir}})
  : await createServer({server:{...options, hmr:false}});
let browser;
try {
  if (!outDir) {
    await server.listen();
    const {directRun, fast, exitRun, collections} = await server.ssrLoadModule("/src/settlement-runs.ts");
    for (const corrupt of [
      r => r.gas++, r => r.paidWei++, r => r.conditional = true, r => r.settled = false,
      r => r.publicationWire.bytes++, r => r.withdrawal.wire.pop(), r => r.proofBytes[0]++,
      r => r.transfer.wire[0].floor++, r => r.withdrawal.hash = "0x",
    ]) {
      const record = structuredClone(fast.data.runs.browser);
      corrupt(record.receipt);
      assert.throws(() => directRun("invalid", record));
    }
    const sample = collections[1].runs[0].exit;
    assert.throws(() => exitRun({...sample, paidWei:1}, 0));
    assert.throws(() => exitRun({...sample, floor:0}, 0));
    const {estimateEth} = await server.ssrLoadModule("/src/evm-capital.ts");
    assert.equal(estimateEth(26049897, "0.000000001"), "0.000000000026049897 ETH");
    assert.equal(estimateEth(26049897, "0.0000000001"), undefined);
    assert.equal(estimateEth(26049897, "0"), "0 ETH");
  }
  const url = new URL("/explorer/evm/", server.resolvedUrls.local[0]);
  browser = await chromium.launch({channel:process.env.CHROME_CHANNEL || "chrome"});
  for (const width of [1366, 360]) {
    const page = await browser.newPage({viewport:{width,height:900}});
    const errors = [];
    page.on("pageerror", e => errors.push(e.message));
    page.on("console", msg => { if (msg.type() === "error") errors.push(msg.text()); });
    await page.route("**/*", route => {
      const request = new URL(route.request().url());
      if (request.origin === url.origin || request.protocol === "blob:") return route.continue();
      errors.push("Unexpected network request " + request.origin);
      return route.abort();
    });
    await page.goto(url.href + "#staged");
    const text = selector => page.locator("#evm-" + selector).innerText();
    const layout = async () => assert(await page.evaluate(() =>
      document.documentElement.scrollWidth <= window.innerWidth &&
        [...document.querySelectorAll(".evm-panel")].every(x => x.scrollWidth <= x.clientWidth)),
      "Horizontal overflow at " + width);
    await page.waitForSelector("#evm-comparison button", {timeout:8000});
    assert.equal(new URL(page.url()).hash, "#ethereum/staged");
    assert.match(await text("retained"), /Net vault 6 slots · Verifier 0 slots/);
    await page.click("#evm-gas-rail button:first-child");
    assert.match(await text("running"), /verifier 1 slot/);
    await page.click("#evm-cost button:last-child");
    assert.match(await text("step"), /#19 · Withdrawal/);
    await layout();

    for (const [tab, runs] of [
      [2, [[3,28769277], [3,26095784], [5,37413213], [19,203299765]]],
      [1, [[1,8859582], [1,8859354], [1,7863129], [1,7844939]]],
      [0, [[3,26049897], [3,23494531], [5,36601288], [3,26037307]]],
    ]) {
      await page.locator("#evm-collections button").nth(tab).click();
      for (const [i, [calls, gas]] of runs.entries()) {
        const button = page.locator("#evm-comparison button").nth(i);
        await button.click();
        assert.equal(await button.getAttribute("aria-pressed"), "true");
        assert.equal(await page.locator("#evm-gas-rail button").count(), calls);
        assert.equal(await page.isVisible("#evm-changes"), calls === 19);
        assert.equal(await page.isVisible("#evm-persistent"), calls === 19);
        assert.equal((await text("setup")).includes("setup cost unavailable"), tab === 2 && i >= 2);
        assert.match(await text("running"), new RegExp(gas.toLocaleString("en-US")));
        await page.fill("#evm-price", "-1");
        assert.match(await text("eth"), /nonnegative/);
        await page.fill("#evm-price", "2");
        assert.equal(await text("eth"), (2*gas/1e9) + " ETH");
        if (tab === 1) {
          assert.equal(await page.isVisible("#evm-cost"), false);
          assert.match(await text("components"), /Gate and wiring/);
          assert.match(await text("detail"), /Failed replay/);
        } else {
          if (calls !== 19) assert.match(await text("detail"), /0x[0-9a-f]{64}/);
          await page.click("#evm-cost button:nth-child(2)");
          assert.match(await text("detail"), /76,021/);
          assert.match(await text("detail"), /4 B/);
        }
        await layout();
      }
    }
    await page.locator("#evm-comparison button").first().click();
    assert.equal(new URL(page.url()).hash, "#ethereum/rate5");
    await page.reload();
    await page.waitForSelector("#evm-comparison button[aria-pressed=true]");
    assert.equal(await page.locator("#evm-gas-rail button").count(), 3);
    await page.fill("#evm-invoice", "not a hash");
    await page.click("#evm-rebuild");
    await page.waitForSelector("#evm-outcome[data-state=error]");
    await page.fill("#evm-invoice", "ff".repeat(32));
    await page.click("#evm-rebuild");
    await page.waitForSelector("#evm-outcome[data-state=missing]");
    await page.click("#evm-reset");
    await page.click("#evm-rebuild");
    await page.waitForSelector("#evm-outcome[data-state=verified]");
    assert.match(await text("outcome"), /Leaf #4 in 7 commitments/);
    assert.match(await text("rebuilt"), /^0x[0-9a-f]{64}$/);
    assert.equal(await text("rebuilt"), await text("root"));
    await layout();
    for (const id of ["download", "snapshot"]) {
      const waiting = page.waitForEvent("download");
      await page.click("#evm-" + id);
      const data = JSON.parse(await readFile(await (await waiting).path(), "utf8"));
      if (id === "download") assert.equal(data.runs.rate5.receipt.paidWei, 150);
      else {
        assert.equal(data.tier, "Everyday80");
        assert.deepEqual(Object.keys(data).sort(), ["address","invoice","reads","tier"]);
        assert.equal(data.reads.some(r => JSON.stringify(r.params).includes(data.invoice)), false);
        const first = data.reads.find(r => r.method === "eth_getLogs").result[0];
        await page.fill("#evm-invoice", first.topics[2]);
        assert.equal(await page.isVisible("#evm-computed"), false);
        await page.press("#evm-invoice", "Enter");
        await page.waitForSelector("#evm-outcome[data-state=verified]");
        assert.match(await text("outcome"), /Leaf #0 in 7 commitments/);
        assert.equal(await text("rebuilt"), await text("root"));
      }
    }
    if (process.env.SCREEN_DIR) await page.screenshot({path:process.env.SCREEN_DIR + "/" + width + ".png",fullPage:true});
    await page.evaluate(() => { location.hash = "ethereum/exit2-2"; });
    await page.waitForSelector("#evm-gas-rail button:only-child");
    assert.match(await text("running"), /7,844,939/);
    assert.deepEqual(errors, []);
    console.log(width, await text("outcome"), await text("tradeoff"));
    await page.context().close();
  }
} finally {
  await browser?.close();
  await server.close();
}
