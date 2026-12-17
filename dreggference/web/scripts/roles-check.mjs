// Run from web/ with Playwright, Chrome and a running local wallet and daemon.
// node scripts/roles-check.mjs "http://127.0.0.1:5178/?api=http://127.0.0.1:47923"
import assert from "node:assert/strict";
import { createRequire } from "node:module";

const { chromium } = createRequire(import.meta.url)("playwright");
const url = new URL(process.argv[2] ?? "http://127.0.0.1:5173/");
url.hash = "";
const api = new URL(url.searchParams.get("api") ?? "http://127.0.0.1:47920");
for (const endpoint of [url, api]) {
  assert.ok(["localhost", "127.0.0.1", "[::1]"].includes(endpoint.hostname), "Use a local wallet and daemon.");
}
url.searchParams.set("api", api.origin);
const browser = await chromium.launch({ channel: process.env.CHROME_CHANNEL || "chrome" });
try {
  const page = await browser.newPage();
  const errors = [];
  page.on("pageerror", e => errors.push(e.message));
  // The role traces are Inference's experiments: the lab lists only those.
  await page.goto(url + "#lab/roles/projection");
  await page.locator("#lab-view .lab-tool").waitFor();
  assert.equal(await page.locator('.df-nav a[aria-current="page"]').textContent(), "Inference");
  assert.equal(await page.locator('.df-tabs a[aria-current="page"]').textContent(), "Under the hood");
  assert.deepEqual(await page.locator("#lab-view .lab-index a").allTextContents(),
    ["Operator selection", "Encrypted projection", "PayWord settlement", "Inference status"]);
  await page.locator("#lab-view .lab-index").getByRole("link", { name: "Operator selection" }).click();
  const panel = page.locator("#lab-view .lab-tool");
  const seed = panel.getByLabel(/Seed/);
  const ticks = panel.getByLabel(/Ticks/);
  const run = panel.getByRole("button", { name: /Run/ });
  const execute = async (id, inputs) => {
    const [response] = await Promise.all([
      page.waitForResponse(res => res.request().method() === "POST" && res.url() === api.origin + "/v1/lab/" + id + "/run"),
      run.click(),
    ]);
    assert.deepEqual(response.request().postDataJSON(), inputs);
    assert.equal(response.status(), 200, await response.text());
    const report = await response.json();
    await panel.locator(".lab-result:not(.is-pending) .lab-trace").waitFor();
    assert.deepEqual(await panel.locator(".lab-handoffs strong").allTextContents(), report.steps.map(s => s.role));
    assert.deepEqual(await panel.locator(".lab-outcomes dd").allTextContents(), report.metrics.map(m => m.value));
    assert.deepEqual(JSON.parse(await panel.locator(".lab-json").textContent()), report);
    assert.ok(await panel.locator(".lab-trace").getByText(report.scope).isVisible());
    assert.ok(await page.locator("#lab-view").evaluate(el => el.scrollWidth <= el.clientWidth));
    console.log(id, inputs, report.steps.length, "steps");
  };

  await execute("market", { seed: 7 });
  await page.locator("#lab-view .lab-index").getByRole("link", { name: "Encrypted projection" }).click();
  await panel.getByRole("heading", { name: "Encrypted projection" }).waitFor();
  await seed.fill("65535");
  await execute("projection", { seed: 65535 });
  await page.setViewportSize({ width: 375, height: 800 });
  await page.goto(url + "#lab/roles/tab");
  await ticks.fill("9");
  assert.ok(await ticks.evaluate(el => !el.checkValidity()));
  await ticks.fill("1");
  await seed.fill("0");
  await execute("tab", { seed: 0, ticks: 1 });
  await ticks.fill("8");
  await execute("tab", { seed: 0, ticks: 8 });
  assert.ok(await panel.locator(".lab-outcomes small").first().isVisible());
  const picker = page.getByRole("combobox", { name: "Lab tool" });
  await picker.selectOption("roles/market");
  await panel.getByRole("heading", { name: "Operator selection" }).waitFor();
  assert.equal(await seed.inputValue(), "7");
  assert.equal(new URL(page.url()).hash, "#lab/roles/market");
  await page.goBack();
  await panel.getByText("Seed 0 · Ticks 8", { exact: true }).waitFor();
  assert.equal(await ticks.inputValue(), "8");
  assert.equal(await picker.inputValue(), "roles/tab");
  assert.deepEqual(errors, []);
} finally {
  await browser.close();
}
