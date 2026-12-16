import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { createServer } from "vite";
import { resolve } from "node:path";

const require = createRequire(import.meta.url);
const { chromium } = require("playwright");
const recording = require("../../../docs/notes/fi-private-exchange.json");
const { settlement, controls } = recording;
const signed = require("../../../docs/notes/fi-private-exchange-signed.json");
assert.notEqual(signed.afterRoot, settlement.afterRoot);
const server = await createServer({ server: { host: "127.0.0.1", port: 0, strictPort: false, hmr: false } });
let browser;
try {
  await server.listen();
  const url = new URL(server.resolvedUrls.local[0]);
  browser = await chromium.launch({ channel: process.env.CHROME_CHANNEL || "chrome" });
  for (const width of [1366, 375]) {
    const page = await browser.newPage({ viewport: { width, height: 990 } });
    const errors = [];
    page.on("pageerror", error => errors.push(error.message));
    page.setDefaultTimeout(6000);
    await page.route("**/*", route => new URL(route.request().url()).origin === url.origin ? route.continue() : route.abort());
    await page.goto(url.href + "#lab/exchange");
    const bench = page.locator("#lab-view .exchange");
    const text = selector => bench.locator(selector).innerText();
    const layout = async () => assert(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    assert.equal(await text("h2"), "Paired exchange");
    assert.match(await text("output"), /2\/2 statements match · 4\/4 paths/);
    assert.match(await text(".ex-result"), /Both payments accepted/);
    await layout();
    if (process.env.SCREEN_DIR)
      await bench.screenshot({ path: resolve(process.env.SCREEN_DIR, "exchange-" + width + ".png") });
    const roles = bench.getByLabel("View as");
    for (const [index, expected] of ["250 B and 25 A", "100 A and 50 B", "four nullifiers"].entries()) {
      await roles.selectOption({ index: index + 1 });
      assert((await text(".ex-caption")).includes(expected));
      const flow = await text(".ex-flow");
      if (index < 2) {
        assert.match(flow, /100 A/);
        assert.match(flow, /250 B/);
        assert.doesNotMatch(flow, index === 0 ? /300 B|50 change/ : /125 A|25 change/);
      }
      await layout();
    }
    assert.doesNotMatch(await text(".ex-flow"), /100 A|250 B/);
    const trials = bench.locator(".ex-options button");
    for (const [index, expected] of ["Alice’s payment accepted", "Bob’s payment accepted",
      controls.changedPayment.error, controls.changedWriter.error, controls.replay.error].entries()) {
      await trials.nth(index + 1).click();
      assert((await text(".ex-result")).includes(expected));
    }
    await trials.first().click();
    await bench.getByText("Compare settlement and proof costs").click();
    assert((await text(":scope > details")).includes(settlement.totals.cu.toLocaleString("en-US")));
    await bench.getByRole("button", { name: "Verify both payments" }).click();
    for (const [index, { commitment }] of settlement.outputs.entries()) {
      await bench.getByLabel("Inspect output").selectOption({ index });
      const detail = await text(".ex-check .ex-trace");
      assert(detail.includes(commitment));
      assert.equal(detail.split(settlement.afterRoot).length, 3);
      assert.equal(await bench.locator(".ex-check .ex-trace details").count(), 12);
    }
    const local = bench.locator(".ex-signed");
    await local.getByRole("button", { name: "Check signatures" }).click();
    assert.match(await text(".ex-signed-check"), /both writer signatures fail/);
    assert.deepEqual(await local.locator("tbody tr").allInnerTexts(), [
      "Alice only\tValid\t0/1 valid\tRefused", "Bob only\tValid\t0/1 valid\tRefused",
      "Wrong payment\tValid\t2/2 valid\tRolled back", "Both payments\tValid\t2/2 valid\tAccepted",
    ]);
    assert((await local.innerText()).includes(signed.rollback.error));
    await local.locator("summary").click();
    assert.deepEqual(await local.locator("dd").allInnerTexts(), ["25 A + 250 B", "100 A + 50 B", "125 A + 300 B"]);
    assert((await local.innerText()).includes(signed.afterRoot));
    await layout();
    assert.deepEqual(errors, []);
    await page.close();
  }
  console.log("Paired exchange · six recorded outcomes, four views and four output paths plus signed payment checks at desktop and phone widths");
} finally {
  await browser?.close();
  await server.close();
}
