// Run from web/ with Playwright on NODE_PATH. Optionally supply a packed workbench.
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { pathToFileURL } from "node:url";
import { createServer } from "vite";

const require = createRequire(import.meta.url);
const { chromium } = require("playwright");
const { runs } = require("../../../docs/notes/p3-joint-delivery.json");
const salted = require("../../../docs/notes/p3-salted-joint.json");
const file = process.argv[2];
const num = (n) => n.toLocaleString("en-US", { maximumFractionDigits: 4 });
const wei = (gas) => BigInt(gas) * 758_122_594n;
const errors = [];
let browser, server;
try {
  if (!file) {
    server = await createServer({ server: { host: "127.0.0.1", port: 0, strictPort: false, hmr: false } });
    await server.listen();
  }
  const url = file ? pathToFileURL(file) : new URL("/", server.resolvedUrls.local[0]);
  url.hash = "protocol/payments/group-16";
  browser = await chromium.launch({ channel: process.env.CHROME_CHANNEL || "chrome" });
  const page = await browser.newPage({ offline: !!file, viewport: { width: 375, height: 900 } });
  page.setDefaultTimeout(4000);
  page.on("pageerror", (e) => errors.push(e.message));
  await page.route("**/*", (route) => {
    const target = new URL(route.request().url());
    if (
      target.protocol === "data:" ||
      target.href === url.href.split("#")[0] ||
      (!file && target.origin === url.origin)
    )
      return route.continue();
    errors.push("Unexpected request " + target.origin);
    return route.abort();
  });
  await page.goto(url.href);
  const pane = page.locator("[data-evm-relay]");
  const get = (name) => pane.locator("[data-" + name + "]");
  const includes = async (name, fragment) => {
    const text = await get(name).textContent();
    assert.ok(text.includes(fragment), JSON.stringify({ text, fragment }));
  };
  const complete = async (width, total) => {
    await includes("progress", width + " of " + width + " settled · root published");
    await includes("progress", num(total) + " gas");
    await includes("exposure", "0 wei still reserved = " + num(wei(total)) + " wei");
    assert.ok(await get("next").isHidden());
  };

  for (const {phases, result} of [...runs, ...salted.runs]) {
    const {width} = result;
    const id = (result.salted ? "salted-" : "group-") + width;
    await page.getByLabel("Recorded run", { exact: true }).selectOption(id);
    await page.locator(`[data-protocol-run="${id}"]`).waitFor();
    await page.getByRole("button", { name: "Batch relay" }).click();
    const cap = result.caps ?? {
      certificate: 10_000_000,
      row: 9_000_000,
      solo: 14_000_000,
      publication: 150_000,
    };
    const full = wei(cap.certificate + width * cap.row + cap.publication);
    const funds = pane.locator("input");
    const scenario = pane.locator("[name=event]");
    await pane.locator("summary").click();
    for (const p of phases) {
      await pane.locator("[name=phase]").selectOption(p.exit ? "exit" : "transfer");
      await scenario.selectOption("stale");
      const prefix = p.batch.gas + p.staleGas;
      assert.equal(p.staleGas, p.spends[0].floor);
      await includes("branch", num(p.staleGas));
      await includes("progress", "1 of " + width + " settled");
      await includes("progress", num(prefix) + " gas");
      await includes("gas", num(p.control[0]) + " gas");
      await includes("exposure", num(wei((width - 1) * cap.row + cap.publication)) + " wei still reserved");
      await includes("limits", result.caps ? "Local signing limits" : "Proposed limits");
      assert.equal(await funds.inputValue(), String(wei(p.total)));
      await includes("quote", num(full - wei(p.total)) + " wei");
      await funds.fill(String(full - 1n));
      await includes("quote", "short by 1 wei");
      await scenario.selectOption("direct");
      assert.equal(await funds.inputValue(), String(full - 1n));
      await scenario.selectOption("stale");
      await includes("quote", "short by 1 wei");
      await funds.fill("-1");
      assert.equal(await get("quote").getAttribute("data-status"), "error");
      await get("full").click();
      assert.equal(await funds.inputValue(), String(full));
      assert.equal(await get("quote").getAttribute("data-status"), "ok");
      await get("average").click();
      assert.equal(await get("quote").getAttribute("data-status"), "refused");
      const reserved = await get("exposure").textContent();
      await get("loss").click();
      await includes("progress", "No reply for row 2. Keep " + num(wei(cap.row)));
      assert.equal(await get("exposure").textContent(), reserved);
      assert.ok(await get("finish").isHidden());
      await get("next").click();
      await includes("progress", "2 of " + width + " settled");
      await includes("progress", "(modeled) · " + num(prefix + p.spends[1].gas));
      await get("finish").click();
      await complete(width, p.total - p.spends[0].gas + p.staleGas);
      await includes("progress", "1 direct, " + (width - 1) + " shared, 1 failed");
      await get("reset").click();
      await includes("progress", "1 of " + width + " settled");
      await scenario.selectOption("departure");
      await includes("branch", "Settlement is paused");
      await includes("progress", num(p.batch.gas) + " gas");
      assert.ok(await get("finish").isHidden());
      const held = await get("exposure").textContent();
      await get("next").click();
      assert.equal(await get("exposure").textContent(), held);
      await includes("progress", "0 of " + width + " settled");
      for (const row of p.spends) {
        await get("next").click();
        await includes("gas", num(row.gas) + " gas");
      }
      await includes("progress", "root pending");
      await get("loss").click();
      await includes("progress", "No reply for root publication. Keep " + num(wei(cap.publication)));
      await get("next").click();
      await complete(width, p.total);
      await scenario.selectOption("direct");
      await includes("progress", "0 of " + width + " settled");
      await includes("limits", num(wei(width * cap.solo + cap.publication)));
      await get("next").click();
      await includes("gas", num(p.control[0]) + " gas");
      await includes("gas", num(p.controlTotal / width));
      await get("finish").click();
      await complete(width, p.controlTotal);
      assert.equal(await get("withdraw").isHidden(), p.exit);
      if (!p.exit) {
        await get("withdraw").click();
        assert.equal(await pane.locator("[name=phase]").inputValue(), "exit");
        await includes("progress", "0 of " + width + " settled");
      }
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    }
  }
  assert.deepEqual(errors, []);
  console.log(
    file ? "Offline" : "Served",
    "EVM handoff, stale row, direct fallback and sponsor limits passed for both widths and phases",
  );
} finally {
  await browser?.close();
  await server?.close();
}
