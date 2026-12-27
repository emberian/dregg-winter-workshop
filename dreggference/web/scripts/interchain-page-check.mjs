// SPDX-License-Identifier: AGPL-3.0-or-later
// `#/markets/interchain` in a browser, with no node behind it: both chains, recorded proof and price disclosures, both themes and a phone's width.
//   npm run build && node scripts/interchain-page-check.mjs [<directory for pictures>]
// Playwright is where $PLAYWRIGHT names it (its index.mjs), or installed. $DIST is another build than dist/.
import { createServer } from "node:http";
import { existsSync, mkdirSync, readFileSync } from "node:fs";
import { extname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const { chromium } = await import(process.env.PLAYWRIGHT ?? "playwright");
const DIST = resolve(process.env.DIST ?? fileURLToPath(new URL("../dist", import.meta.url))), SHOTS = process.argv[2]?.replace(/\/?$/, "/");
if (SHOTS) mkdirSync(SHOTS, { recursive: true });
const MIME = { ".html": "text/html; charset=utf-8", ".js": "text/javascript", ".css": "text/css", ".svg": "image/svg+xml", ".wasm": "application/wasm", ".json": "application/json" };
const server = createServer((req, res) => {
  const path = decodeURIComponent(new URL(req.url, "http://x").pathname), file = join(DIST, path === "/" ? "index.html" : path);
  if (!file.startsWith(DIST) || !existsSync(file)) { res.writeHead(404); res.end(); return; }
  res.writeHead(200, { "content-type": MIME[extname(file)] ?? "application/octet-stream" }); res.end(readFileSync(file));
});
await new Promise(r => server.listen(0, "127.0.0.1", r));
const origin = `http://127.0.0.1:${server.address().port}`, browser = await chromium.launch(), errors = [];
let failed = 0, checks = 0;
const check = (name, ok, detail = "") => { checks++; if (!ok) failed++; console.log(`${ok ? "ok  " : "FAIL"} ${name}${!ok && detail ? ": " + detail : ""}`); };

async function chain(id) {
  const context = await browser.newContext({ viewport: { width: 1320, height: 900 }, colorScheme: "light" }), page = await context.newPage();
  page.on("console", m => { if (m.type() === "error") errors.push(`${id}: ${m.text()}`); });
  page.on("pageerror", e => errors.push(`${id}: ${e.message}`));
  await page.route(u => u.origin !== origin, r => r.fulfill({ status: 200, contentType: "application/json", body: JSON.stringify({ error: "no node in this check" }) }));
  await page.goto(`${origin}/#/markets/interchain/${id}`);
  await page.waitForSelector('[data-testid="ia-hops"]');
  const snapshot = page.getByRole("region", { name: id === "base" ? "ETH on Uniswap" : "NVDA on Chainlink" });
  check(`${id}: the first view shows a dated price without a simulated trade`,
    /\$[1-9][\d,.]+/.test(await snapshot.innerText()) && /UTC/.test(await snapshot.innerText()) &&
    !(await page.locator('[data-testid="ia-flow"], [data-testid="evm-onboarding-card"]').count()));
  check(`${id}: no sample trades or agent orders`, !await page.locator('main [data-intent], main input, main button:has-text("simulation")').count() &&
    !/sample (dealer|liquidity)/i.test(await page.locator("main").innerText()));
  const wide = () => page.evaluate(() => document.documentElement.scrollWidth - innerWidth);

  check(`${id}: canonical chain page under Markets`,
    (await page.locator("main h1").innerText()) === (id === "base" ? "Base" : "Robinhood Chain") &&
    await page.locator('main a[href="#/markets/interchain"]').isVisible() &&
    await page.locator(`main a[href="#/markets/interchain/${id}"][aria-current=page]`).isVisible());
  const hops = page.locator('[data-testid="ia-hops"] > li');
  check(`${id}: every step from the beacon block holds`, (await hops.count()) >= 7 && (await page.locator('[data-testid="ia-hops"] > li[data-is=holds]').count()) === (await hops.count()));
  await page.locator("main summary", { hasText: "Proof rules for this block" }).click();
  for (const t of ["light", "dark"]) {
    await page.emulateMedia({ colorScheme: t });
    for (const width of [1320, 390]) {
      await page.setViewportSize({ width, height: 844 });
      check(`${id} ${t} ${width}: proof rules and dated price fit`, await snapshot.isVisible() &&
        await page.locator('main details[open] a[href*=".lean"]').first().isVisible() && await wide() <= 0);
      if (SHOTS) await page.screenshot({ path: `${SHOTS}${id}-${t}-${width}.png`, fullPage: true });
    }
  }
  await context.close();
}
try {
  await Promise.all([chain("base"), chain("robinhood")]);
  const page = await browser.newPage(); await page.route(u => u.origin !== origin, r => r.fulfill({ status: 200, contentType: "application/json", body: '{"error":"no node"}' }));
  await page.goto(origin + "/#/markets/interchain");
  const prices = page.getByRole("region", { name: "Recorded prices" });
  await prices.waitFor();
  check("Market index lists both captures, without a simulated order or wallet", await prices.locator("tbody tr").count() === 2 &&
    await page.locator('main a[href="#/markets"]').isVisible() && !(await page.locator('[data-testid="ia-flow"], [data-testid="evm-onboarding-card"]').count()));
  await prices.getByRole("link", { name: "Base" }).click();
  await page.getByRole("heading", { name: "ETH on Uniswap" }).waitFor();
  check("The Base row opens its block", page.url().endsWith("#/markets/interchain/base"));
  await page.locator(".ia-chains").getByRole("link", { name: "Robinhood Chain" }).click();
  await page.getByRole("heading", { name: "NVDA on Chainlink" }).waitFor();
  check("The chain switch updates the URL", page.url().endsWith("#/markets/interchain/robinhood"));
  await page.locator('main a[href="#/markets/interchain"]').click();
  await prices.waitFor();
  check("The index offers no sample transaction", !await page.getByText(/Ethereum escrow preview|Private swap|Price collar/).count());
  await page.setViewportSize({ width: 390, height: 820 });
  await page.evaluate(() => document.querySelectorAll("main details").forEach(d => { d.open = true; }));
  check("Opened to the last detail it fits a phone", await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
} finally { await browser.close(); server.close(); }
check("no error in the console", errors.length === 0, errors.slice(0, 5).join(" | "));
console.log(failed ? `${failed} of ${checks} failed` : `all ${checks} hold`);
process.exit(failed ? 1 : 0);
