// SPDX-License-Identifier: AGPL-3.0-or-later
// The markets of a network that runs, in the built app in Chromium: test money, an order to the pool, one to an order book, an offer of one's own, and a
// bundle in the hall that is cleared, checked in the browser and taken out. What the page says is held against what the node says to this script.
//   NODE_PATH=~/tools/playwright/node_modules node scripts/markets-check.mjs --node URL [--dist DIR] [--shots DIR]
// The network is one of `solana-squared localnet up`, whose light client is at URL.
import assert from "node:assert/strict";
import { mkdir } from "node:fs/promises";
import { createRequire } from "node:module";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { preview } from "vite";

const { chromium } = createRequire(import.meta.url)("playwright");
const root = fileURLToPath(new URL("..", import.meta.url)), arg = n => process.argv.includes(n) ? process.argv[process.argv.indexOf(n) + 1] : undefined;
const NODE = arg("--node"), shots = arg("--shots"), dist = arg("--dist") ?? join(root, "dist");
if (!NODE) throw new Error("Name the network's light client with --node.");
if (shots) await mkdir(shots, { recursive: true });
const began = Date.now(), step = s => console.log(((Date.now() - began) / 1000).toFixed(1).padStart(6) + " s  " + s);
const ask = async path => { const v = await (await fetch(NODE + path)).json(); if (v.error) throw new Error(v.error); return v.ok; };
const until = async (what, f, within = 90_000) => { for (const end = Date.now() + within; Date.now() < end; await new Promise(r => setTimeout(r, 200))) { const x = await f(); if (x) return x; } throw new Error(what + ": not in time"); };

const server = await preview({ root, configFile: join(root, "vite.config.ts"), logLevel: "error", build: { outDir: dist }, preview: { port: 0, strictPort: false } });
const SITE = "http://127.0.0.1:" + server.httpServer.address().port, browser = await chromium.launch();
try {
  const context = await browser.newContext({ viewport: { width: 1280, height: 900 } });
  context.setDefaultTimeout(60_000);
  await context.addInitScript(node => { localStorage.setItem("solana2/node", node); }, NODE);
  const page = await context.newPage(), errors = [];
  page.on("console", m => { if (m.type() === "error") errors.push(m.text()); });
  page.on("pageerror", e => errors.push(String(e)));
  const panel = name => page.getByRole("region", { name, exact: true }), shot = async name => { if (shots) await page.screenshot({ path: join(shots, name + ".png"), fullPage: true }); };
  const said = async (at, button, says) => {
    await at.getByRole("button", { name: button, exact: true }).click();
    const out = at.locator(".go", { has: page.getByRole("button", { name: button, exact: true }) }).locator(".outcome");
    const text = await until(button, async () => ["done", "failed"].includes(await out.getAttribute("data-is").catch(() => "")) && out.innerText(), 120_000);
    assert.match(text, says);
    return text;
  };

  await page.goto(SITE + "/#/markets");
  await page.getByRole("heading", { level: 1, name: "Markets" }).waitFor();
  await panel("Place an order").waitFor();
  await panel("Your account").getByRole("button", { name: "Get test money" }).click();
  await panel("Your account").getByText("3 SOL").waitFor();
  step("an account with test money, from one press");

  // The hall: a bundle of all three goods, at the price that the page said.
  const form = panel("Place an order");
  await form.getByLabel("How many bundles").fill("2");
  await form.getByText(/would be filled at 0\.07 SOL each/).waitFor();
  await form.getByText("0.15 SOL").waitFor();
  await shot("hall-order");
  await said(form, "Place the order", /It is in batch \d+ of the hall/);
  assert((await ask("/markets")).hall.waiting.length > 1, "the house answers");
  step("a bundle is in the hall, and the house with it");
  await panel("Yours to take out").waitFor({ timeout: 120_000 });
  const cleared = panel("Cleared batches");
  await cleared.getByText(/Checked in this browser in/).first().waitFor();
  const { hall } = await ask("/markets"), mine = hall.resolved[0].orders.find(o => !o.house);
  assert.deepEqual([mine.fill, hall.resolved[0].prices.map(Number)], ["2", [40_000_000, 20_000_000, 10_000_000]]);
  await cleared.getByText("The certificate").first().click();
  await shot("hall-cleared");
  step("it was cleared at one price a good, and this browser checked it");
  await panel("Yours to take out").getByRole("button", { name: "Take it out" }).click();
  for (const good of hall.market.goods) await panel("Your account").getByText(good.name).waitFor();
  // Two at 0.07 SOL, and the fee.
  await panel("Your account").getByText("2.859995 SOL").waitFor();
  step("the goods and the change are in the account");

  await page.getByRole("button", { name: "Concentrated pool", exact: true }).click();
  await panel("Trade with the pool").getByText(/You would get/).waitFor();
  await said(panel("Trade with the pool"), "Place the order", /^Filled: 2\d\d\.\d+ tUSD\.$/);
  await panel("One proof for everybody's orders").getByText(/Your last batch: 1 order, proved in/).waitFor();
  await shot("pool");
  step("an order to the pool");

  await page.getByRole("button", { name: "Order books", exact: true }).click();
  const take = panel("Take an offer");
  await take.getByLabel("Give").fill("0.1");
  // Under every offer there is: nothing is filled, and the page says so.
  await take.getByLabel(/Do not take the price over/).fill("0.004");
  await take.getByText(/You would get/).waitFor();
  await said(take, "Place the order", /Not filled/);
  await take.getByLabel(/Do not take the price over/).fill("");
  await said(take, "Place the order", /^Filled: 2\d\.\d+ tUSD\.$/);
  step("an order to a book, and one whose limit held");
  const rest = panel("Leave an offer of your own");
  await said(rest, "Leave the offer", /It rests in your book/);
  await rest.getByText(/Sells 50 tUSD at/).waitFor();
  await shot("book");
  await rest.getByRole("button", { name: "Take it out", exact: true }).click();
  await until("the offer's end", async () => (await ask("/markets")).books.find(b => !b.house)?.slots.every(s => s.maker === 0));
  step("an offer rested in a book of the account's own, and was taken out");

  for (const width of [390, 1280]) {
    await page.setViewportSize({ width, height: 900 });
    for (const m of ["Bundle hall", "Concentrated pool", "Order books"]) {
      await page.getByRole("button", { name: m, exact: true }).click();
      assert(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), `${m} is wider than ${width}`);
      await shot(`${width}-${m.replace(/ /g, "-").toLowerCase()}`);
    }
  }
  assert.deepEqual(errors, []);
  step("no error in the console, and nothing wider than the screen");
} finally {
  await browser.close();
  await new Promise(r => server.httpServer.close(r));
}
