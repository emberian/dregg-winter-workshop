// SPDX-License-Identifier: AGPL-3.0-or-later
// The markets of a network that runs, in the built app in Chromium: test money, an order to the pool, one to an order book, an offer of one's own, and a
// bundle in the hall that is cleared, checked in the browser and taken out, and two goods sold together. Where the network has whom to seal orders to, the hall's are sealed,
// and nobody reads them at the node before their batch closes. Then a market of claims: opened, sets made and
// given back, ended by the ledger, and a leg redeemed. What the page says is held against what the node says to this script.
//   NODE_PATH=~/tools/playwright/node_modules node scripts/markets-check.mjs --node URL [--site URL | --dist DIR] [--shots DIR] [--browser webkit|firefox] [--width 390]
// The network is one of `solana-squared localnet up`, whose light client is at URL. With --site it is the app that is served there, and else the one built in DIR.
import assert from "node:assert/strict";
import { mkdir } from "node:fs/promises";
import { createRequire } from "node:module";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { preview } from "vite";

const playwright = createRequire(import.meta.url)("playwright");
const root = fileURLToPath(new URL("..", import.meta.url)), arg = n => process.argv.includes(n) ? process.argv[process.argv.indexOf(n) + 1] : undefined;
const NODE = arg("--node"), shots = arg("--shots"), dist = arg("--dist") ?? join(root, "dist");
if (!NODE) throw new Error("Name the network's light client with --node.");
if (shots) await mkdir(shots, { recursive: true });
const began = Date.now(), step = s => console.log(((Date.now() - began) / 1000).toFixed(1).padStart(6) + " s  " + s);
const ask = async path => { const v = await (await fetch(NODE + path)).json(); if (v.error) throw new Error(v.error); return v.ok; };
// Long, for a machine that is busy with other work.
const until = async (what, f, within = 300_000) => { for (const end = Date.now() + within; Date.now() < end; await new Promise(r => setTimeout(r, 200))) { const x = await f(); if (x) return x; } throw new Error(what + ": not in time"); };

const server = arg("--site") ? undefined : await preview({ root, configFile: join(root, "vite.config.ts"), logLevel: "error", build: { outDir: dist }, preview: { port: 0, strictPort: false } });
const SITE = arg("--site") ?? "http://127.0.0.1:" + server.httpServer.address().port, browser = await playwright[arg("--browser") ?? "chromium"].launch();
try {
  const context = await browser.newContext({ viewport: { width: Number(arg("--width") ?? 1280), height: 900 } });
  context.setDefaultTimeout(300_000);
  await context.addInitScript(node => { localStorage.setItem("solana2/node", node); }, NODE);
  const page = await context.newPage(), errors = [];
  // The wallet signs an order again that came a batch too late, and the browser notes the first answer.
  page.on("console", m => { if (m.type() === "error" && !/status of 400/.test(m.text())) errors.push(m.text()); });
  page.on("pageerror", e => errors.push(String(e)));
  /** What the node refused, and why: the console has only that it did. */
  const refused = [];
  page.on("response", async r => { if (r.status() >= 400) refused.push(`${new URL(r.url()).pathname} ${r.status()}: ${await r.text().catch(() => "")} <- ${(r.request().postData() ?? "").slice(0, 40)}`); });
  const panel = name => page.getByRole("region", { name, exact: true }), shot = async name => { if (shots) await page.screenshot({ path: join(shots, name + ".png"), fullPage: true }); };
  const said = async (at, button, says) => {
    await at.getByRole("button", { name: button, exact: true }).click();
    const out = at.locator(".go", { has: page.getByRole("button", { name: button, exact: true }) }).locator(".outcome");
    const text = await until(button, async () => ["done", "failed"].includes(await out.getAttribute("data-is").catch(() => "")) && out.innerText(), 300_000);
    assert.match(text, says);
    return text;
  };

  await page.goto(SITE + "/#/markets");
  await page.getByRole("heading", { level: 1, name: "Markets" }).waitFor();
  await panel("Place an order").waitFor();
  await panel("Your account").getByRole("button", { name: "Get test money" }).click();
  // The balance, and not the words of the offer.
  await panel("Your account").locator("dd", { hasText: /^3 SOL$/ }).waitFor({ timeout: 300_000 });
  step("an account with test money, from one press");

  // The hall: a bundle of all three goods, at the price that the page said.
  const form = panel("Place an order"), sealed = (await ask("/network")).sealers !== null, placed = sealed ? /It was opened when batch \d+ of the hall closed/ : /It is in batch \d+ of the hall/;
  if (sealed) await form.getByText(/Your order is encrypted on this device/).waitFor();
  // What the page asked the node about orders in the hall. Of a sealed one it may ask nothing: the question has the order in it.
  const asked = [];
  page.on("request", r => { if (r.url().endsWith("/markets/quote") && /"venue":"hall"/.test(r.postData() ?? "")) asked.push(r.postData()); });
  const estimate = says => sealed ? form.getByText(/no estimate for a sealed order/).waitFor() : form.getByText(says).waitFor();
  await form.getByLabel("How many bundles").fill("2");
  await estimate(/would be filled at 0\.07 SOL each/);
  await form.getByText("0.15 SOL").waitFor();
  await shot("hall-order");
  await said(form, "Place the order", placed);
  // A second order, for less than anybody sells at: it comes to its money alone, and the first to goods and money. They are taken out together.
  await form.getByRole("button", { name: "GPU hour", exact: true }).click();
  await form.getByLabel("How many").fill("1");
  await form.getByLabel(/Pay at most/).fill("0.03");
  await estimate(/would get nothing/);
  await said(form, "Place the order", placed);
  step("two orders are in the hall");
  const done = panel("Yours to take out"), cleared = panel("Cleared batches");
  await until("both orders are done", async () => await done.locator("li").count() === 2, 300_000);
  await cleared.getByText(/Checked in this browser in/).first().waitFor();
  const { hall } = await ask("/markets"), mine = hall.resolved.flatMap(r => r.orders.filter(o => !o.house && !o.sell).map(o => ({ ...o, prices: r.prices.map(Number), house: r.orders.filter(o => o.house).length })));
  const bundle = mine.find(o => o.basket[1] === 2 && o.lots === "2"), low = mine.find(o => o.basket[1] === 0 && o.limit === "30000000");
  assert(bundle.house > 0 && low.house > 0, "the house answers in the same batch");
  assert.deepEqual([bundle.fill, bundle.prices, low.fill], ["2", [40_000_000, 20_000_000, 10_000_000], "0"]);
  await cleared.getByText("The certificate").first().click();
  await shot("hall-cleared");
  step("it was cleared at one price a good, and this browser checked it");
  await panel("Yours to take out").getByRole("button", { name: "Take it out" }).click();
  for (const good of hall.market.goods) await panel("Your account").getByText(good.name).waitFor();
  // Two at 0.07 SOL, and a fee for each order. A sealed one pays for its bytes.
  await panel("Your account").getByText(sealed ? /^2\.85\d+ SOL$/ : "2.85999 SOL", { exact: true }).waitFor();
  step("the goods and the change are in the account");

  // Two goods go back together, for the house's bids of 0.036 and 0.017.
  await form.getByRole("button", { name: "Sell", exact: true }).click();
  await form.getByRole("button", { name: "GPU hour + Memory hour", exact: true }).click();
  await form.getByLabel("How many bundles").fill("2");
  await form.getByLabel(/Take at least/).fill("0.05");
  await estimate(/all would sell at 0\.053 SOL each/);
  await shot("hall-sell-bundle");
  await said(form, "Place the order", placed);
  await until("the bundle is sold", async () => await done.locator("li").count() === 1, 300_000);
  const pair = (await ask("/markets")).hall.resolved.flatMap(r => r.orders.map(o => ({ ...o, prices: r.prices.map(Number) }))).find(o => !o.house && o.sell);
  assert.deepEqual([pair.basket, pair.fill, pair.prices[0] + pair.prices[1], pair.back], [[0, 1], "0", 53_000_000, ["0", "0"]]);
  await done.getByRole("button", { name: "Take it out" }).click();
  await panel("Your account").getByText(sealed ? /^2\.9[56]\d+ SOL$/ : "2.96599 SOL", { exact: true }).waitFor();
  assert(sealed ? asked.length === 0 : asked.length > 0, `the page asked the node of a sealed order: ${asked[0]}`);
  step("two goods were sold together, at the sum of their prices");

  await page.getByRole("button", { name: "Concentrated pool", exact: true }).click();
  await panel("Trade with the pool").getByText(/^1 SOL = [\d.]+ tUSD$/).waitFor();
  // A comma with three digits after it is a thousand to one reader and a thousandth to another: the page says so, and offers nothing for it.
  const give = panel("Trade with the pool").locator(".sum input"), typed = await give.inputValue();
  await give.fill("1,500");
  await panel("Trade with the pool").getByText('Write 1500 or 1.5').waitFor();
  assert.equal(await give.inputValue(), "1,500");
  await panel("Trade with the pool").getByRole("button", { name: "Place the order" }).click();
  await panel("Trade with the pool").getByText("Enter an amount above zero.").waitFor();
  await give.fill(typed);
  await said(panel("Trade with the pool"), "Place the order", /^Filled: 2\d\d\.\d+ tUSD\.$/);
  await panel("One proof for everybody's orders").getByText(/Your last batch: 1 order, proved in/).waitFor();
  await shot("pool");
  step("an order to the pool");

  // Liquidity of one's own: it goes in at the prices the page offers, others see it, and it comes out again.
  const put = panel("Put liquidity in"), key = (await ask("/markets")).clmm.ranges.length;
  await put.getByText(/your range would hold/).waitFor();
  await said(put, "Put it in", /It is range \d+ of the pool/);
  const own = panel("Your ranges");
  await own.getByText("earning").waitFor();
  assert.equal((await ask("/markets")).clmm.ranges.length, key + 1);
  await shot("range");
  await own.getByRole("button", { name: "Take it all out", exact: true }).click();
  await until("the range is out", async () => (await ask("/markets")).clmm.ranges.length === key);
  await own.waitFor({ state: "detached" });
  step("a range of one's own, in and out");

  await page.getByRole("button", { name: "Order books", exact: true }).click();
  const take = panel("Take an offer");
  await take.getByLabel("Give").fill("0.1"); await take.getByRole("button", { name: /% less$/ }).click();
  // Under every offer there is: nothing is filled, and the page says so.
  await take.getByLabel(/Do not take the price over/).fill("0.004");
  await take.getByText(/^1 SOL = [\d.]+ tUSD$/).waitFor();
  await said(take, "Place the order", /Not filled/);
  await take.getByLabel(/Do not take the price over/).fill("");
  await said(take, "Place the order", /^Filled: 2\d\.\d+ tUSD\.$/);
  step("an order to a book, and one whose limit held");
  const rest = panel("Leave an offer of your own");
  await said(rest, "Leave the offer", /It rests in your book/);
  await rest.getByText(/Sells 50 tUSD at/).waitFor();
  await shot("book");
  await rest.getByRole("button", { name: "Take it out", exact: true }).click();
  await until("the offer's end", async () => (await ask("/markets")).books.every(b => b.house));
  step("an offer rested in a book of the account's own, and was taken out");

  // A market of claims that the visitor opens. Nobody says its number: the ledger ends it when the batch that it looks at is settled.
  {
    await page.getByRole("button", { name: "Claims and loans", exact: true }).click();
    await page.getByRole("button", { name: "Open your own", exact: true }).click();
    const opens = panel("Open a market"), asked = "Does it fall, " + Date.now().toString(36).slice(-5);
    await opens.getByLabel("Begins after").fill("10"); await opens.getByLabel("Looks at").fill("1"); await opens.getByLabel(/Its name/).fill(asked);
    await opens.getByRole("button", { name: "Open it", exact: true }).click();
    const claim = async () => (await ask("/markets")).claims.find(c => c.name === asked);
    await until("the market is open", claim);
    await page.getByRole("button", { name: asked, exact: true }).click();
    await panel(asked).waitFor();
    await panel("Make sets").getByLabel("How many sets").fill("12");
    await said(panel("Make sets"), "Make them", /12 of each leg/);
    const own = panel("Your claims");
    await own.getByText("12 of It is not").waitFor(); await own.getByText("12 of It is", { exact: true }).waitFor();
    await shot("claims");
    step("a market of its own, twelve sets of it, and only this wallet knows whose they are");
    // Each set that comes back is a batch, until the one that the market looks at is over.
    let back = 0;
    while ((await claim()).outcome === null && back < 11) {
      const before = BigInt((await claim()).sets);
      await own.getByRole("button", { name: /^Give back for/ }).click();
      await until("a set comes back", async () => { const c = await claim(); return BigInt(c.sets) < before || c.outcome !== null; });
      if (BigInt((await claim()).sets) < before) back++;
    }
    const over = await until("the ledger ends the market", async () => { const c = await claim(); return c.outcome && c; });
    assert.deepEqual([over.outcome.number, over.outcome.pays], ["0", ["100000000", "0"]]);
    await own.getByRole("button", { name: /^Redeem [1-9]\d*$/ }).click();
    await until("the leg is paid", async () => await own.getByText(/of It is not/).count() === 0);
    await shot("claims-over");
    step(`${back} sets came back, the ledger ended the market with nobody's word, and the leg was paid`);
  }

  for (const width of [390, 1280]) {
    await page.setViewportSize({ width, height: 900 });
    for (const m of ["Bundle hall", "Concentrated pool", "Order books", "Claims and loans"]) {
      await page.getByRole("button", { name: m, exact: true }).click();
      assert(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), `${m} is wider than ${width}`);
      await shot(`${width}-${m.replace(/ /g, "-").toLowerCase()}`);
    }
  }
  // A signature is for one batch and one state of the account. Where others closed that batch first the node refuses it and the wallet signs again: that, and nothing
  // else, may be refused.
  const again = refused.filter(r => /\/market 400: .*(signature|closed)/.test(r)), others = refused.filter(r => !again.includes(r));
  if (refused.length) console.log("refused:\n" + refused.join("\n"));
  assert.deepEqual(others, []);
  assert.deepEqual(errors.filter(e => !/status of 400/.test(e)), []);
  assert(errors.length <= again.length);
  step("no error in the console, and nothing wider than the screen");
} finally {
  await browser.close();
  if (server) await new Promise(r => server.httpServer.close(r));
}
