import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { readFile, stat } from "node:fs/promises";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { createServer, preview } from "vite";

const require = createRequire(import.meta.url);
const { chromium } = require("playwright");
const cash = require("../../../docs/notes/p3-batch-cash-out.json");
const pairs = require("../../../docs/notes/p3-paired-exits.json");
const change = require("../../../docs/notes/p3-change-joint.json").runs[0];
const split = require("../../../docs/notes/p3-split-delivery.json");
const salted = require("../../../docs/notes/p3-salted-joint.json");
const [file, dir] = process.argv.slice(2);
const offline = !!file && file !== "-";
const options = { host: "127.0.0.1", port: 0, strictPort: false };
let server, browser;
try {
  if (!offline) {
    server = dir
      ? await preview({ preview: options, build: { outDir: resolve(dir) } })
      : await createServer({ server: { ...options, hmr: false } });
    if (!dir) await server.listen();
  }
  const url = offline ? pathToFileURL(resolve(file)) : new URL("/", server.resolvedUrls.local[0]);
  browser = await chromium.launch({ channel: process.env.CHROME_CHANNEL || "chrome" });
  for (const width of [1366, 375]) {
    const page = await browser.newPage({ offline, viewport: { width, height: 920 } });
    page.setDefaultTimeout(4500);
    const errors = [];
    page.on("pageerror", (e) => errors.push(e.message));
    page.on("console", (m) => {
      if (m.type() === "error") errors.push(m.text().slice(0, 200));
    });
    await page.route("**/*", (route) => {
      const r = new URL(route.request().url());
      if (
        r.protocol === "file:" ||
        r.protocol === "blob:" ||
        r.protocol === "data:" ||
        (!offline && r.origin === url.origin)
      )
        return route.continue();
      errors.push("Unexpected request " + r.origin);
      return route.abort();
    });
    await page.goto(url.href + "#protocol");
    const go = async (id) => {
      await page.click('.df-nav a[href="#protocol"]');
      await page.locator(`.pr-list a[href^="#protocol/${id}/"]`).first().click();
      await page.waitForSelector(".pr-check:visible");
    };
    const text = (sel) => page.locator(sel).innerText();
    const result = () => text(".pr-check:visible output");
    const run = async (id) => {
      await page.selectOption(".pr-head select", id);
      await page.waitForSelector(`[data-protocol-run="${id}"]`);
    };
    const layout = async () =>
      assert(
        await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth),
        "overflow " + width + " " + page.url(),
      );
    const screenshot = async (name) => {
      if (process.env.SCREEN_DIR)
        await page.screenshot({
          path: resolve(process.env.SCREEN_DIR, name + "-" + width + ".png"),
          fullPage: true,
        });
    };
    await page.waitForSelector(".pr-list tbody tr");
    await layout();
    await screenshot("research");
    const records = await page.locator(".pr-list tbody a").evaluateAll((els) => els.map((link) => link.hash));
    const links = [...new Set(records.map((path) => path.split("/")[1]))];
    assert.equal(records.length, 20);
    assert.equal(new Set(records).size, records.length);
    await page.selectOption(".pr-filters select", "Private payment");
    assert.equal(await page.locator(".pr-list tbody tr:visible").count(), 4);
    await page.fill(".pr-search input", "salted 16");
    assert.equal(await page.locator(".pr-list tbody tr:visible").count(), 1);
    await page.locator(".pr-list tbody tr:visible a").click();
    await page.waitForSelector('[data-protocol-run="salted-16"]');
    await page.click('.pr-return a[href="#protocol"]');
    assert.equal(await page.inputValue(".pr-search input"), "salted 16");
    await page.fill(".pr-search input", "unknown");
    await page.click(".pr-empty button");
    assert.equal(await page.locator(".pr-list tbody tr:visible").count(), 20);
    await go("inference");
    await page.click(".pr-split summary");
    assert.match(await text(".funding"), /132/);
    await screenshot("funded");
    await page.getByRole("button", { name: "Audit report" }).click();
    assert.match(await text(".pr-check [data-result]"), /6,436,640/);
    await page.click(".pr-check [data-retry]");
    assert.match(await text(".pr-check [data-result]"), /Rejected/);
    await page.click(".pr-check [data-record]");
    assert.match(await text(".pr-check [data-result]"), /Totals match/);
    await run("endwithhold");
    const pay = page.locator(".pr-check button");
    assert.match(await result(), /Worker 6/);
    await pay.nth(1).click();
    assert.match(await text(".pr-check [role=status]"), /Rejected/);
    await pay.first().click();
    assert.match(await result(), /Worker 8/);
    await pay.first().click();
    assert.match(await result(), /Worker 8/);
    assert.match(await text(".pr-check [role=status]"), /Already saved/);
    await run("stranded");
    assert.match(await result(), /Worker 2/);
    await go("swap");
    await page.click("#pr-check");
    await page.waitForSelector('.pr-check output[data-status="ok"]');
    await page.click("#pr-change");
    await page.click("#pr-check");
    await page.waitForSelector('.pr-check output[data-status="refused"]');
    await screenshot("swap");
    await page.fill("#pr-amount", "0.1234567890");
    assert(await page.isDisabled("#pr-check"));
    await page.click("#pr-restore");
    await go("authority");
    await page.waitForFunction(() => document.querySelector(".pr-check output").value.includes("fits"));
    await page.selectOption(".pr-check select", "auditor");
    assert.match(await result(), /auditor/);
    await run("restart");
    await page.waitForFunction(() =>
      document.querySelector(".pr-check output").value.includes("already used"),
    );
    await go("market");
    await pay.first().click();
    assert.equal(await page.locator(".pr-check output").getAttribute("data-match"), "false");
    await pay.last().click();
    assert.equal(await page.locator(".pr-check output").getAttribute("data-match"), "true");
    await go("payments");
    for (const batch of salted.runs) {
      const {width, throughExit} = batch.result;
      await run("salted-" + width);
      assert.ok((await result()).includes(String(throughExit / 1e9)));
      await page.selectOption("[data-recipient]", String(width - 1));
      const journey = await text("[data-journey]");
      const fullExit = cash.runs.find((entry) => entry.rate === batch.result.rate).phases.find(p => p.exit);
      await page.click("[data-cash] summary");
      for (const [route, total] of [["solo", fullExit.controlTotal], ["shared", fullExit.total]]) {
        await page.selectOption("[data-cash-route]", route);
        assert.ok((await text("[data-cash-bill]")).includes((total / width).toLocaleString("en-US")));
      }
      const paired = pairs.runs.find((entry) => entry.result.rate === batch.result.rate);
      await page.click("[data-pair] summary");
      for (const exit of paired.phases.filter((phase) => phase.exit)) {
        await page.selectOption("[data-note-pair]", String(exit.slot));
        const quote = await text("[data-pair-gas]");
        assert.ok(quote.includes((exit.total / paired.result.width).toLocaleString("en-US")));
        assert.ok(quote.includes((exit.total / (2 * paired.result.width)).toLocaleString("en-US")));
      }
      if (change.result.width === width) {
        await page.click("[data-change] summary");
        for (const n of [0, 2, 3]) {
          await page.selectOption("[data-exits]", String(n));
          const total = change.phases.slice(0, n + 1).reduce((sum, phase) => sum + phase.total, 0);
          assert.ok((await text("[data-change-total]")).includes(total.toLocaleString("en-US")));
        }
      }
      const payment = split.runs.find((r) => r.rate === batch.result.rate).receipt;
      await page.click("[data-split] summary");
      assert.ok((await text("[data-split-bill]")).includes(payment.throughAllExits.toLocaleString("en-US")));
      for (const [slot, leg] of payment.exits.entries()) {
        await page.selectOption("[data-slot]", String(slot));
        assert.ok((await text("[data-exit-cost]")).includes((leg.wire.gas + leg.publication).toLocaleString("en-US")));
      }
      await layout();
      assert.ok(journey.includes("Recipient " + width + " found 200 test wei"));
      for (const phase of batch.phases) {
        assert.ok(journey.includes(phase.spends[width - 1].gas.toLocaleString("en-US")));
      }
    }
    await run("group-16");
    assert.match(await result(), /0.256491841/);
    await run("group-8");
    assert.match(await result(), /0.152945219/);
    await go("interchain");
    for (const id of ["sol-eth-paid", "sol-eth-refund"]) {
      await run(id);
      await pay.first().click();
      await page.waitForSelector('.pr-check output[data-status="ok"]');
      assert.match(await result(), id.endsWith("paid") ? /Delivered 100/ : /Unfilled after expiry/);
      await pay.nth(1).click();
      await page.waitForSelector('.pr-check output[data-status="refused"]');
    }
    await run("eth-sol-paid");
    assert.match(await result(), /1,250,000,000,000,000/);
    await page.fill(".pr-check input", "-1");
    assert.match(await result(), /positive/);
    await run("eth-sol-refund");
    assert.match(await result(), /still required/);
    await page.selectOption(".pr-check select", "collect");
    assert.match(await result(), /0.00125 ETH returned/);
    await page.click('.pr-return a[href="#protocol/recover"]');
    await page.waitForSelector(".pr-cases details");
    await layout();
    assert.equal(await page.locator(".pr-cases details").count(), 10);
    await page.selectOption(".pr-filters select", "Worker");
    assert.equal(await page.locator(".pr-cases details:visible").count(), 2);
    const recovery = page.locator(".pr-cases details:visible").first();
    await recovery.locator("summary").click();
    await screenshot("recovery");
    await recovery.locator("a").click();
    await page.waitForSelector('[data-protocol-run="stranded"]');
    await page.reload();
    await page.waitForSelector('[data-protocol-run="stranded"]');
    await go("recursion");
    await page.waitForSelector('.pr-check output[data-status="ok"]');
    assert.match(await result(), /525,240/);
    await page.click(".pr-check summary");
    await page.locator(".pr-check input").press("Home");
    assert.match(await text(".pr-check details"), /527,256/);
    await page.getByRole("button", { name: "Swap calls 1 and 2" }).click();
    assert.match(await result(), /Same balances, different history/);
    let count = 0;
    const destinations = new Set();
    let manual;
    for (const id of links) {
      await go(id);
      const reading = page.locator(".pr-sources a").filter({ hasText: "DreggOS Manual" });
      const pdf = new URL(await reading.getAttribute("href"));
      if (offline) {
        assert.equal(pdf.href, "https://github.com/emberian/dregg-winter-workshop/blob/main/docs/manual/dregg-manual.pdf");
      } else {
        assert.equal(pdf.origin, url.origin);
        assert.match(pdf.hash, /^#nameddest=(ch|sec)-[a-z-]+$/);
        destinations.add(pdf.hash);
        if (!manual) {
          manual = pdf.pathname;
          const response = await page.request.get(pdf.href);
          assert.equal(response.status(), 200);
          assert.deepEqual(await response.body(), await readFile("../../docs/manual/dregg-manual.pdf"));
        }
        assert.equal(pdf.pathname, manual);
      }
      const runs = records.filter((hash) => hash.startsWith("#protocol/" + id + "/")).map((path) => path.split("/")[2]);
      for (const name of runs) {
        if (runs.length > 1) await run(name);
        await page.click(".pr-evidence button");
        await page.waitForSelector(".pr-evidence details[open]");
        await layout();
        assert(!(await text(".pr-evidence")).includes("undefined"));
        assert((await page.locator(".pr-evidence details[open]").count()) >= 6);
        assert.equal(await page.locator(".pr-summary dd").count(), 3);
        assert.equal(await page.locator(".pr-check:visible output").count(), 1);
        count++;
      }
      const docs = await page.locator(".pr-sources a").evaluateAll((els) => els.map((e) => e.href));
      assert(docs.length);
      for (const link of docs)
        if (link.includes("/blob/main/")) {
          const path = link.split("/blob/main/")[1].split("#")[0];
          await stat(resolve("../../", path));
        }
    }
    const waiting = page.waitForEvent("download");
    await page.click("[data-export]");
    const saved = JSON.parse(await readFile(await (await waiting).path(), "utf8"));
    assert.equal(saved.run.id, "chain");
    assert.equal(links.length, 7);
    if (!offline) assert.equal(destinations.size, links.length);
    assert.equal(count, 20);
    assert.deepEqual(errors, []);
    console.log(width, offline ? "offline" : "served", count, "runs, local checks, recovery and export passed");
    await page.close();
  }
} finally {
  await browser?.close();
  await server?.close();
}
