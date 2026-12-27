// SPDX-License-Identifier: AGPL-3.0-or-later
// The markets of a network that runs, in the built app in Chromium, by four visitors at once, each with an account and test money of its own:
//   hall    a bundle that is cleared, checked in the browser and taken out, and two goods sold together. Where the network has whom to seal orders to, the
//           orders are sealed, and nobody reads them at the node before their batch closes.
//   pool    an order to the pool, and a range of one's own, put in and taken out.
//   books   an order to a book, one whose limit holds, and an offer of one's own.
//   claims  a market that is opened, sets made, a leg sold and bought in the market's own hall, sets given back, ended by the ledger, and a leg redeemed.
// What the page says is held against what the node says to this script. `--only hall,claims` has some of them.
//   NODE_PATH=~/tools/playwright/node_modules node scripts/markets-check.mjs --node URL [--site URL | --dist DIR] [--shots DIR] [--browser webkit|firefox] [--width 390]
// The network is one of `solana-squared localnet up`, whose light client is at URL. With --site it is the app that is served there, and else the one built in DIR.
import assert from "node:assert/strict";
import { nextReads } from "./market-responses.mjs";
import { doneAgain, readyNode, waitForSettlement } from "./demo-checks.mjs";
import { base58 } from "../wallet-ext/src/wire.ts";
import { mkdir } from "node:fs/promises";
import { createRequire } from "node:module";
import { join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { preview } from "vite";

const playwright = process.env.PLAYWRIGHT ? await import(pathToFileURL(process.env.PLAYWRIGHT).href) : createRequire(import.meta.url)("playwright");
const root = fileURLToPath(new URL("..", import.meta.url)), arg = n => process.argv.includes(n) ? process.argv[process.argv.indexOf(n) + 1] : undefined;
const NODE = arg("--node"), shots = arg("--shots"), dist = arg("--dist") ?? join(root, "dist");
if (!NODE) throw new Error("Name the network's light client with --node.");
await readyNode("", NODE);
if (shots) await mkdir(shots, { recursive: true });
const began = Date.now(), say = s => console.log(((Date.now() - began) / 1000).toFixed(1).padStart(6) + " s  " + s);
// The light client says "ask again" of an account in a batch that it has not followed yet.
const ask = async path => { for (let tries = 1; ; tries++) { const v = await (await fetch(NODE + path)).json(); if (!v.error) return v.ok; if (tries === 20 || !/ask again/.test(v.error)) throw new Error(v.error); await new Promise(r => setTimeout(r, 500)); } };
// Long, for a machine that is busy with other work.
const until = async (what, f, within = 300_000) => { for (const end = Date.now() + within; Date.now() < end; await new Promise(r => setTimeout(r, 200))) { const x = await f(); if (x) return x; } throw new Error(what + ": not in time"); };

const server = arg("--site") ? undefined : await preview({ root, configFile: join(root, "vite.config.ts"), logLevel: "error", build: { outDir: dist }, preview: { port: 0, strictPort: false } });
const SITE = arg("--site") ?? "http://127.0.0.1:" + server.httpServer.address().port, browser = await playwright[arg("--browser") ?? "chromium"].launch();
/** One visitor: a browser with nothing in it, test money from one press, and what `does` does with it. */
async function visitor(who, does) {
  const step = s => say(who + ": " + s), shot = async name => { if (shots) await page.screenshot({ path: join(shots, name + ".png"), fullPage: true }); };
  // Each visitor has a share of the front's limits. One on this machine that has it in `behind` takes this for a visitor's address.
  const from = `10.${[0, 0, 0].map(() => Math.floor(Math.random() * 250) + 1).join(".")}`;
  const context = await browser.newContext({ viewport: { width: Number(arg("--width") ?? 1280), height: 900 } });
  if (/^http:\/\/127\./.test(SITE)) await context.route(SITE + "/**", r => r.continue({ headers: { ...r.request().headers(), "x-forwarded-for": from } }));
  context.setDefaultTimeout(300_000);
  await context.addInitScript(node => { localStorage.setItem("solana2/node", node); }, NODE);
  const page = await context.newPage(), errors = [], next = nextReads();
  // The wallet signs an order again that came a batch too late, and the browser notes the first answer. For a picture Playwright gives WebKit a style that the page does not allow.
  // A node that stands alone has no list of relays, and the page asks every node for one.
  const alone = url => new URL(url).pathname.endsWith("/relays");
  page.on("console", m => { if (m.type() === "error" && !next.consoleLine(m) && !/status of 4(00|29)/.test(m.text()) && !(/status of 404/.test(m.text()) && alone(m.location().url)) && !(shots && /^Refused to apply a stylesheet/.test(m.text()))) errors.push(m.text()); });
  page.on("pageerror", e => errors.push(String(e)));
  /** What the node refused, and why: the console has only that it did. */
  const replies = [];
  page.on("response", r => {
    if (next.response(r) || r.status() < 400 || (r.status() === 404 && alone(r.url()))) return;
    replies.push(r.text().catch(() => "").then(text => `${new URL(r.url()).pathname} ${r.status()}: ${text} <- ${(r.request().postData() ?? "").slice(0, 40)}`));
  });
  const panel = name => page.getByRole("region", { name, exact: true });
  const said = async (at, button, says) => {
    const out = at.locator(".go", { has: page.getByRole("button", { name: button, exact: true }) }).locator(".outcome");
    for (let presses = 1; ; presses++) {
      await at.getByRole("button", { name: button, exact: true }).click();
      const text = await until(who + ": " + button, async () => ["done", "failed"].includes(await out.getAttribute("data-is").catch(() => "")) && out.innerText(), 300_000);
      // A sealed order whose round closed without it is not sealed again by the wallet: the visitor is told, and presses again.
      if (presses < 4 && /was not admitted for that round and was not re-sealed automatically/.test(text)) { step("a sealed order missed its round, and is placed again"); continue; }
      assert.match(text, says);
      return text;
    }
  };

  /** Press, and wait until it is so at the node. What the page says of a failure ends the wait. */
  const press = async (what, button, is) => {
    await button.click();
    return until(who + ": " + what, async () => { const x = await is(); if (x) return x; const bad = page.locator(".outcome[data-is=failed]"); if (await bad.count()) throw new Error(`${what}: ${await bad.first().innerText()}`); });
  };

  // Enter through the catalog, then verify the object shown uses the address on its row.
  const venue = async kind => {
    await page.goto(SITE + "/#/markets");
    await page.getByRole("heading", { level: 1, name: "Markets" }).waitFor();
    const links = page.locator(`.object-list a[href^="#/markets/${kind}/"]`);
    const link = kind === "book" ? links.filter({ hasText: "House order book" }) : links.first();
    const href = await link.getAttribute("href");
    await link.click();
    await page.locator(`.address-line button[title="${href.split("/").at(-1)}"]`).waitFor();
    assert.equal(new URL(page.url()).hash, href);
  };
  const net = await ask("/network");
  const isProof = net.oneTime === true || net.settledBy === "proof";
  if (isProof) {
    // On a proof-settled one-time-key network, open an account and receive SOL from the faucet.
    await page.goto(SITE + "/#/you");
    await page.getByRole("button", { name: "Open an account here", exact: true }).click();
    await page.getByRole("link", { name: "Your wallet", exact: true }).waitFor();
    await page.locator("dt", { hasText: /^Public account$/ }).waitFor({ timeout: 300_000 });
    const initial = BigInt((await ask("/faucet")).lamports);
    assert.ok(initial > 0n, "the public faucet offers SOL");
    const want = `${initial / 1_000_000_000n}.${String(initial % 1_000_000_000n).padStart(9, "0")}`.replace(/\.?0+$/, "") + " SOL";
    await until(who + ": receives " + want, async () => await page.locator("p.balance").first().innerText({ timeout: 1_000 }).catch(() => "") === want);
    step("a one-time account funded with " + want + " from the faucet");
  } else {
    await venue("hall");
    await panel("Your account").getByRole("button", { name: "Get test money" }).click();
    // The balance, and not the words of the offer.
    await panel("Your account").locator("dd", { hasText: /^3 SOL$/ }).waitFor({ timeout: 300_000 });
    step("an account with test money, from one press");
  }
  await does({ page, panel, said, press, step, shot, venue, isProof });
  const pages = isProof
    ? [["clmm", "Trade with the pool"], ["book", "Trade with this book"]]
    : [["hall", "Place an order"], ["clmm", "Trade with the pool"], ["book", "Trade with this book"], ["claims", "Your claims"]];
  for (const width of [390, 1280]) {
    await page.setViewportSize({ width, height: 900 });
    for (const [m, section] of pages) {
      await venue(m);
      await panel(section).waitFor();
      assert(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), `${m} is wider than ${width}`);
      await shot(`${who}-${width}-${m.replace(/ /g, "-").toLowerCase()}`);
    }
  }
  // A signature is for one batch and one state of the account. Where others closed that batch first the node refuses it and the wallet signs again: that, and nothing
  // else, may be refused, beside what one address asks at once (all visitors of a run share one) and an account that the light client does not have yet in the batch
  // that was just made, which it says to ask for again.
  const refused = await Promise.all(replies);
  assert.deepEqual([...next.waiting], [], "GET /next returned 503 without a later 200 at the same URL");
  const again = refused.filter(doneAgain), others = refused.filter(r => !again.includes(r));
  if (refused.length) say(who + ": refused:\n" + refused.join("\n"));
  assert.deepEqual(others, []);
  assert.deepEqual(errors.filter(e => !/status of 4(00|29)/.test(e)), []);
  assert(errors.length <= again.length);
  step("no error in the console, and nothing wider than the screen");
  await context.close();
}

const VISITS = {
 async hall({ page, panel, said, step, shot }) {
  // The hall: a bundle of all three goods, at the price that the page said.
  const form = panel("Place an order"), sealed = (await ask("/network")).sealers != null, placed = sealed ? /It was opened when batch \d+ of the hall closed/ : /It is in batch \d+ of the hall/;
  const submit = sealed ? "Place slot-encrypted order" : "Place public order";
  if (sealed) await form.getByText(/Your order is encrypted on this device/).waitFor();
  // Changing an order must quote locally. A request for a quote would expose a sealed order too.
  const asked = [];
  page.on("request", r => { if (r.url().endsWith("/markets/quote") && /"venue":"hall"/.test(r.postData() ?? "")) asked.push(r.postData()); });
  const estimate = says => form.locator(".quote").filter({ hasText: says }).waitFor();
  await form.getByLabel("How many bundles").fill("2");
  await estimate(/Estimated fill 2 of 2 at 0\.07 SOL each/);
  await form.getByText("0.15 SOL").waitFor();
  await shot("hall-order");
  await said(form, submit, placed);
  // A second order, for less than anybody sells at: it comes to its money alone, and the first to goods and money. They are taken out together.
  await form.getByRole("button", { name: "GPU hour", exact: true }).click();
  await form.getByLabel("How many").fill("1");
  await form.getByLabel(/Maximum price each/).fill("0.03");
  await estimate(/No fill at this limit/);
  await said(form, submit, placed);
  step("two orders are in the hall");
  const done = panel("Collect from this hall"), cleared = panel("Clearing results");
  await until("both orders are done", async () => await done.locator("li").count() === 2, 300_000);
  await cleared.getByText(/Checked in this browser in/).first().waitFor();
  const { hall } = await ask("/markets"), mine = hall.resolved.flatMap(r => r.orders.filter(o => !o.house && !o.sell).map(o => ({ ...o, prices: r.prices.map(Number), house: r.orders.filter(o => o.house).length })));
  const bundle = mine.find(o => o.basket[1] === 2 && o.lots === "2"), low = mine.find(o => o.basket[1] === 0 && o.limit === "30000000");
  assert(bundle.house > 0 && low.house > 0, "the house answers in the same batch");
  assert.deepEqual([bundle.fill, bundle.prices, low.fill], ["2", [40_000_000, 20_000_000, 10_000_000], "0"]);
  await cleared.getByText("The certificate").first().click();
  await shot("hall-cleared");
  step("it was cleared at one price a good, and this browser checked it");
  await done.getByRole("button", { name: "Collect all" }).click();
  for (const good of hall.market.goods) await panel("Your account").getByText(good.name).waitFor();
  // Two at 0.07 SOL, and a fee for each order. A sealed one pays for its bytes.
  await panel("Your account").getByText(sealed ? /^2\.85\d+ SOL$/ : "2.85999 SOL", { exact: true }).waitFor();
  step("the goods and the change are in the account");

  // Two goods go back together, for the house's bids of 0.036 and 0.017.
  await form.getByRole("button", { name: "Sell", exact: true }).click();
  await form.getByRole("button", { name: "GPU hour + Memory hour", exact: true }).click();
  await form.getByLabel("How many bundles").fill("2");
  await form.getByLabel(/Minimum price each/).fill("0.05");
  await estimate(/Estimated fill 2 of 2 at 0\.053 SOL each/);
  await shot("hall-sell-bundle");
  await said(form, submit, placed);
  await until("the bundle is sold", async () => await done.locator("li").count() === 1, 300_000);
  const pair = (await ask("/markets")).hall.resolved.flatMap(r => r.orders.map(o => ({ ...o, prices: r.prices.map(Number) }))).find(o => !o.house && o.sell);
  assert.deepEqual([pair.basket, pair.fill, pair.prices[0] + pair.prices[1], pair.back], [[0, 1], "0", 53_000_000, ["0", "0"]]);
  await done.getByRole("button", { name: "Collect all" }).click();
  await panel("Your account").getByText(sealed ? /^2\.9[56]\d+ SOL$/ : "2.96599 SOL", { exact: true }).waitFor();
  assert.equal(asked.length, 0, "a local quote must not send the order to the node");
  step("two goods were sold together, at the sum of their prices");
 },
 async pool({ page, panel, said, step, shot, venue, isProof }) {
  await venue("clmm");
  const trade = panel("Trade with the pool");
  if (isProof) {
    assert.equal(await page.getByRole("region", { name: "Add liquidity", exact: true }).count(), 0, "takersOnly CLMM must not offer Add liquidity");
    await trade.getByLabel("Give", { exact: true }).fill("0.005");
  }
  await trade.getByText(/^1 SOL = [\d.]+ tUSD$/).waitFor();
  const receipt = page.waitForResponse(r => r.ok() && r.url().endsWith("/market") && r.request().method() === "POST" && r.request().postDataJSON()?.act === "order");
  await said(trade, "Place the order", isProof ? /^Filled: [\d,.]+ tUSD\.$/ : /^Filled: 2\d\d\.\d+ tUSD\.$/);
  const resp = await receipt;
  const sent = resp.request().postDataJSON(), ok = (await resp.json()).ok;
  if (isProof) {
    assert.equal(sent.signer_pubkey_hex, "", "proof-settled CLMM taker must use one-time key signature");
    assert.equal(sent.limit, null, "proof-settled CLMM taker must omit price limit");
    assert.equal(ok.proofMode, "l1_proof", "CLMM taker response must report l1_proof");
    assert.ok(BigInt(ok.paid) > 0n, "CLMM taker must fill with positive payout");
    await waitForSettlement(NODE, (await ask("/state")).batches);
    await shot("pool-proof");
    step("a one-time-key CLMM taker swap filled and settled on the L1 proof vault");
    return;
  }
  const { proof } = ok;
  assert.ok(proof?.orders > 0 && proof.micros > 0 && proof.bytes > 0, "the pool returned the batch proof measurements");
  await shot("pool");
  step("an order to the pool");

  // Liquidity of one's own: it goes in at the prices the page offers, others see it, and it comes out again.
  const put = panel("Add liquidity"), there = async id => (await ask("/markets")).clmm.ranges.some(r => String(r.id) === id);
  await put.getByText(/Estimated deposit/).waitFor();
  const id = (await said(put, "Add liquidity", /It is range \d+ of the pool/)).match(/range (\d+)/)[1];
  const own = panel("Your ranges");
  await own.getByText("Earning fees").waitFor();
  assert(await there(id));
  await shot("range");
  await own.getByRole("button", { name: "Withdraw all", exact: true }).click();
  await until("the range is out", async () => !await there(id));
  await own.waitFor({ state: "detached" });
  step("a range of one's own, in and out");
 },
 async books({ page, panel, said, press, step, shot, venue, isProof }) {
  await venue("book");
  const take = panel("Trade with this book");
  if (isProof) {
    // The house's book takes no offers. A book of one's own is offered where the node proves it, and only there. `stranger-proof-trade-walk.mjs` rests an offer in one.
    const form = panel("Open your own book");
    if ((await ask("/markets")).ownBookProofMode === "l1_proof") await form.waitFor();
    else assert.equal(await form.count(), 0, "a maker's form where the node proves no maker's book");
    await take.getByLabel("Give", { exact: true }).fill("0.005");
    await take.getByText(/^1 SOL = [\d.]+ tUSD$/).waitFor();
    const receipt = page.waitForResponse(r => r.ok() && r.url().endsWith("/market") && r.request().method() === "POST" && r.request().postDataJSON()?.act === "order");
    await said(take, "Place the order", /^Filled: [\d,.]+ tUSD\.$/);
    const resp = await receipt;
    const sent = resp.request().postDataJSON(), ok = (await resp.json()).ok;
    assert.equal(sent.signer_pubkey_hex, "", "proof-settled orderbook taker must use one-time key signature");
    assert.equal(sent.limit, null, "proof-settled orderbook taker must omit price limit");
    assert.equal(ok.proofMode, "l1_proof", "orderbook taker response must report l1_proof");
    assert.ok(BigInt(ok.paid) > 0n, "orderbook taker must fill with positive payout");
    await waitForSettlement(NODE, (await ask("/state")).batches);
    await shot("book-proof");
    step("a one-time-key orderbook taker trade filled and settled on the L1 proof vault");
    return;
  }
  await take.getByLabel("Give").fill("0.1"); await take.getByRole("button", { name: /% less$/ }).click();
  // A limit below every offer must never produce a fill.
  await take.getByLabel(/Do not take the price over/).fill("0.004");
  await take.getByText(/No matching quote/).waitFor();
  assert(await take.getByRole("button", { name: "Place the order" }).isDisabled(), "a limit below all offers must prevent submission");
  await take.getByLabel(/Do not take the price over/).fill("");
  await take.getByText(/^1 SOL = [\d.]+ tUSD$/).waitFor();
  await said(take, "Place the order", /^Filled: 2\d\.\d+ tUSD\.$/);
  step("an order to a book, and one whose limit held");
  const own = panel("Open your own book");
  await own.getByRole("button", { name: "Leave the offer" }).click();
  await panel("Your offers").getByRole("link", { name: "Open your book" }).click();
  const rest = panel("Post an offer"), offers = rest.getByText(/Sells 50 tUSD at/);
  await offers.waitFor();
  await shot("book");
  await press("an offer is taken out", rest.getByRole("button", { name: "Take it out", exact: true }), async () => await offers.count() === 0);
  step("an offer rested in a book of the account's own, and was taken out");
 },
 async claims({ page, panel, said, press, step, shot }) {
  // A market of claims that the visitor opens. Nobody says its number: the ledger ends it when the batch that it looks at is settled.
  await page.goto(SITE + "/#/markets");
  await page.locator('main a[href="#/markets/new"]').first().click();
  const opens = panel("Market terms"), asked = "Does it fall, " + Date.now().toString(36).slice(-5);
  // Far enough for the batches of its hall, also while the others make some.
  await opens.getByLabel("Start after").fill(String(20 + Math.floor(Math.random() * 12) * 3 + (Number(arg("--width") ?? 1280) < 500 ? 1 : 0))); await opens.getByLabel(/^Observations/).fill("1"); await opens.getByLabel("Set price").fill("0.01"); await opens.getByLabel(/Market name/).fill(asked);
  const claim = async () => (await ask("/markets")).claims.find(c => c.name === asked);
  await press("the market is open", opens.getByRole("button", { name: "Open market", exact: true }), claim);
  await page.getByRole("heading", { level: 1, name: asked, exact: true }).waitFor();
  const address = await page.locator(".address-line button").getAttribute("title");
  assert.equal(address, base58((await claim()).of.address));
  assert.equal(new URL(page.url()).hash, "#/markets/claims/" + address);
  await panel("Make sets").getByLabel("Number of sets").fill("40");
  await said(panel("Make sets"), "Make sets", /40 of each leg/);
  const own = panel("Your claims");
  await own.getByText("40 of It is not").waitFor(); await own.getByText("40 of It is", { exact: true }).waitFor();
  await shot("claims");
  step("a market of its own, forty sets of it, and only this wallet knows whose they are");
  // A batch of the hall closes when the ledger's slots have passed, and those pass when somebody does something.
  const back = async () => {
    const before = BigInt((await claim()).sets), give = own.getByRole("button", { name: /^Give back for/ });
    await press("a set comes back", give, async () => { const c = await claim(); return BigInt(c.sets) < before; });
  };
  // A leg changes hands in the market's own hall: sold from 30 hundredths of a set and bought up to 60, so both are filled at one price between. A batch of the hall takes orders for three slots:
  // where the others' batches part the two orders, both come back whole, and they are sent again, four times at most.
  const trade = panel("Trade claims"), hall = async () => (await claim()).hall;
  for (let tries = 1; ; tries++) {
    await trade.getByRole("button", { name: "Sell", exact: true }).click();
    await trade.getByLabel("Quantity").fill("3"); await trade.getByLabel(/Minimum price each/).fill("30");
    await said(trade, "Place the order", /batch \d+ of this market's hall/);
    await trade.getByRole("button", { name: "Buy", exact: true }).click();
    await trade.getByLabel(/Maximum price each/).fill("60");
    await shot("claims-trade");
    await said(trade, "Place the order", /batch \d+ of this market's hall/);
    for (let n = 0; (await hall()).ended.length < 2; n++) { assert(n < 12, "the hall resolves its batches"); await back(); }
    const { ended, last } = await hall(), bought = ended.find(d => d.legs.length === 1 && d.legs[0].leg === 0 && d.lamports !== "18000000"), sold = ended.find(d => !d.legs.length);
    const met = last.orders === 2, price = Number(last.prices[0]);
    if (met) assert(bought && sold && price >= 3_000_000 && price <= 6_000_000 && Number(sold.lamports) === 3 * price, JSON.stringify(ended));
    const take = trade.getByRole("button", { name: "Take it out", exact: true });
    for (let n = 2; n > 0; n--) { await until("the page has what is left", async () => await take.count() === n); await press("it is taken out", take.first(), async () => (await hall()).ended.length < n); }
    await until("the page has none left", async () => await take.count() === 0);
    if (met || tries === 4) { step(met ? "three of a leg were sold and bought at one price in the market's hall, and taken out" : "two orders never came into one batch of the market's hall, and each came back whole"); break; }
  }
  // Each set that comes back is a batch, until the one that the market looks at is over.
  let sets = 0;
  while ((await claim()).outcome === null) {
    assert(BigInt((await claim()).sets) > 1n, "no outcome with only one unredeemed set left");
    await back(); sets++;
  }
  const over = await until("the ledger ends the market", async () => { const c = await claim(); return c.outcome && c; });
  assert.deepEqual([over.outcome.number, over.outcome.pays], ["0", ["10000000", "0"]]);
  // A busy button changes its name. Only the decrease in the winning
  // balance after a fresh read is evidence that a note was redeemed.
  const balance = () => own.evaluate(el => {
    const bad = el.querySelector('[data-is="failed"], [data-is="unconfirmed"]');
    if (bad) throw new Error(bad.innerText);
    const legs = [...el.querySelectorAll("li > strong")].map(x => x.innerText.replaceAll(",", ""));
    const winning = legs.find(t => t.endsWith(" of It is not"));
    if (winning) return Number(winning.split(" ")[0]);
    // This wallet still holds the losing leg after the last payment.
    if (legs.some(t => t.endsWith(" of It is"))) return 0;
  });
  const redeem = own.getByRole("button", { name: /^Redeem [1-9]\d*$/ }).first();
  let left = await until("a winning claim after give-backs", async () => {
    const n = await balance();
    return n > 0 && await redeem.isEnabled().catch(() => false) && n;
  });
  while (left > 0) {
    const amount = Number((await redeem.innerText()).split(" ")[1]);
    assert(amount > 0 && amount <= left);
    const [receipt] = await Promise.all([
      page.waitForResponse(r => r.url() === NODE + "/market" && r.request().method() === "POST" &&
        r.request().postDataJSON()?.of?.do === "redeem" && r.ok()),
      redeem.click(),
    ]);
    assert(BigInt((await receipt.json()).ok.lamports) > 0n, "the node paid this claim");
    const next = left - amount;
    await until("winning balance falls from " + left + " to " + next, async () => await balance() === next);
    left = next;
  }
  await waitForSettlement(NODE, (await ask("/state")).batches);
  await shot("claims-over");
  step(`${sets} sets came back, the ledger ended the market with nobody's word, and the leg was paid`);
 },
};

try {
  const only = arg("--only")?.split(",") ?? Object.keys(VISITS), ends = await Promise.allSettled(only.map(who => visitor(who, VISITS[who]).catch(e => { say(who + ": FAILED " + (e?.message ?? e)); throw e; })));
  const wrong = ends.flatMap((e, i) => e.status === "rejected" ? [`${only[i]}: ${e.reason?.stack ?? e.reason}`] : []);
  if (wrong.length) throw new Error(wrong.join("\n\n"));
} finally {
  await browser.close();
  if (server) await new Promise(r => server.httpServer.close(r));
}
