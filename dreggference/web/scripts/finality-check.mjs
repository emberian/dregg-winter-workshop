// Run after the regular web build (`- DIR` serves a build in DIR), or pass a
// packed workbench path.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFile } from "node:fs/promises";
import { createRequire } from "node:module";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { preview } from "vite";

const { chromium } = createRequire(import.meta.url)("playwright");
const [arg, dir] = process.argv.slice(2);
const file = arg && arg !== "-" ? arg : undefined;
const server = file ? null : await preview({ preview: { host: "127.0.0.1", port: 0, strictPort: false },
  ...(dir && { build: { outDir: resolve(dir) } }) });
const url = file ? pathToFileURL(file) : new URL(server.resolvedUrls.local[0]);
const root = url.href + "#protocol/interchain/";
const browser = await chromium.launch({channel: process.env.CHROME_CHANNEL || "chrome"});
const sha = data => createHash("sha256").update(data).digest("hex");

try {
  const page = await browser.newPage({ viewport: {width: 1190, height: 1040}, offline: !!file });
  const errors = [];
  page.on("pageerror", e => errors.push(e.message));
  page.on("console", m => { if (m.type() === "error") console.error(m.text().slice(0, 300)); });
  await page.route("**/*", route => {
    const req = new URL(route.request().url());
    if (req.origin === url.origin || ["blob:", "data:"].includes(req.protocol)) return route.continue();
    errors.push("Unexpected request to " + req.origin);
    return route.abort();
  });
  if (file && process.env.DWW_FINALITY_START) {
    await page.goto(url.href);
    const picker = page.getByLabel("Evidence capture");
    await picker.waitFor();
    assert.equal(await picker.inputValue(),"mainnet");
    await page.getByRole("button",{name:"Verify in browser"}).click();
    await page.locator('.fn-check output[data-status="ok"]').waitFor();
    console.log("Offline launch verified the mainnet selection.");
  }
  if (!file) {
    // In the site the check is Interchain's Chain finality tab.
    await page.goto(url.href + "#protocol");
    await page.locator("#find-page").click();
    await page.locator("#df-jump input").fill("chain finality");
    await page.locator('#jump-results a[href="#verify/finality"]').click();
    await page.waitForURL(url.href + "#verify/finality");
    await page.getByLabel("Evidence capture").waitFor();
    assert.equal(await page.locator(".df-nav a[aria-current=page]").textContent(),"Interchain");
    assert.equal(await page.locator(".df-tabs a[aria-current=page]").textContent(),"Chain finality");
    assert.equal(await page.getByLabel("Evidence capture").inputValue(),"mainnet");
  }
  await page.goto(root + "sol-eth-paid/finality");
  const tool = page.locator(".fn-check");
  const output = tool.locator("output");
  const select = tool.getByLabel("Evidence capture");
  async function finish() {
    await tool.locator('output:is([data-status="ok"],[data-status="error"])').waitFor();
    assert.equal(await output.getAttribute("data-status"), "ok", await output.textContent());
    assert.equal(await tool.locator(".fn-path li span").count(), 3);
    console.log(await output.textContent());
  }
  async function download(selector) {
    const [download] = await Promise.all([page.waitForEvent("download"), tool.locator(selector).click()]);
    return readFile(await download.path());
  }
  async function fits() {
    assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth),true);
  }
  const cases = [
    ["paid", "paid.bin", 1],
    ["sepolia", "sepolia-2026-12-17.json", 1],
    ["mainnet", "mainnet.json", 2],
    ["bank", "run10.bin", 2],
  ];
  for (const [value, name, signatures] of cases) {
    await select.selectOption(value);
    await tool.locator("[data-verify]").click();
    await finish();
    const raw = await download("[data-download]");
    const report = JSON.parse(await download("[data-report]"));
    assert.equal(report.capture, value);
    assert.equal(sha(raw), report.digest);
    assert.deepEqual(raw, await readFile("public/finality/" + name));
    assert.equal(report.signatures, signatures);
    assert.equal(report.wasmDigest,sha(await readFile("public/dregg_finality.wasm")));
    const r = report.report;
    if (value === "paid") {
      assert.equal(r.paid_lamports, 5_000_000_000);
      assert.equal(r.escrow_before - r.escrow_after, r.paid_lamports);
      assert.equal(r.delivered_wei, 100);
      assert.equal(r.vm_state_trusted, true);
    } else if (value === "mainnet") {
      assert.deepEqual(r.updates.map(u => u.participants), [512,511]);
      assert.equal(r.execution.blockNumber,26635692);
      assert.equal(await tool.locator("circle").count(),512);
      assert.match(await tool.locator(".fn-roster small").textContent(),/position 381/i);
      const committee = tool.getByLabel("Committee", {exact:true});
      await committee.selectOption({index:0});
      assert.equal(await tool.locator(".fn-missing").count(),0);
      await committee.selectOption({index:1});
      assert.equal(await tool.locator(".fn-missing").count(),1);
    } else if (value === "sepolia") {
      assert.equal(r.profile,"gloas");
      assert.equal(r.updates.length,1);
      assert.equal(r.updates[0].finalizedSlot,11813600);
      assert.equal(r.execution.blockNumber,null);
    } else {
      assert.deepEqual(r.banks.map(b => b.slot),[10,12]);
      assert.deepEqual(r.records.map(m => m.record.length), [394,394,394]);
      assert.equal(r.evmMatch,true);
    }
    if (process.env.DWW_SCREENSHOTS) {
      await page.screenshot({ path: process.env.DWW_SCREENSHOTS + "/" + value + ".png" });
    }
    await tool.locator("input[type=file]").setInputFiles({name,mimeType:"application/octet-stream",buffer:raw});
    await finish();
    await page.setViewportSize({width:375,height:812});
    await tool.getByText("Inspect verified bytes").click();
    await fits();
    if (process.env.DWW_SCREENSHOTS && value === "bank") {
      await page.screenshot({ path: process.env.DWW_SCREENSHOTS + "/narrow.png" });
    }
    await page.setViewportSize({width:1190,height:1040});
  }
  for (const run of ["sol-eth-refund","eth-sol-paid","eth-sol-refund","sol-eth-paid"]) {
    await page.goto(root+run);
    await page.locator('[data-protocol-run="'+run+'"]').waitFor();
    await page.getByRole("button",{name:"Finality",exact:true}).click();
    assert.equal(await select.inputValue(),run.startsWith("eth-") ? "bank" : run.endsWith("paid") ? "paid" : "sepolia");
  }
  await page.getByRole("button",{name:"History verifier"}).click();
  await page.getByRole("button",{name:"Verify history"}).click();
  await page.locator('.pr-check:visible output[data-status="ok"]').waitFor();
  assert.deepEqual(errors,[]);
  console.log("All four records, three evidence downloads and local replays, and history check passed.");
} finally {
  await browser.close();
  await server?.close();
}
