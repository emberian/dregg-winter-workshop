// SPDX-License-Identifier: AGPL-3.0-or-later
// The markets of a network that runs which its proofs cover, in the built app in Chromium, by one visitor per venue, each with an account and test SOL of its own:
//   pool    an order to the pool.
//   hall    a public bid at a registered binary hall (only when explicitly requested).
//   claims  a purchase and sale of a bearer claim with a proof-settled dealer.
//   books   an order to a book, and a form for a book of one's own where the node proves it.
// What the page says is held against what the node says to this script. `--only pool` has one of them.
//   NODE_PATH=~/tools/playwright/node_modules node scripts/markets-check.mjs --node URL [--site URL | --dist DIR] [--shots DIR] [--browser webkit|firefox] [--width 390]
// The network is one of `solana-squared localnet up`, whose light client is at URL. With --site it is the app that is served there, and else the one built in DIR.
import assert from "node:assert/strict";
import { marketReceipt, signedAction } from "./settled-action.mjs";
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
/** One visitor: a browser with nothing in it, test SOL from the faucet, and what `does` does with it. */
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
  // On a proof-settled one-time-key network, open an account and receive SOL from the faucet.
  await page.goto(SITE + "/#/you");
  await page.getByRole("button", { name: "Open an account here", exact: true }).click();
  await page.getByRole("link", { name: "Your wallet", exact: true }).waitFor();
  await page.locator("dt", { hasText: /^Public account$/ }).waitFor({ timeout: 300_000 });
  const initial = BigInt((await ask("/faucet")).lamports);
  assert.ok(initial > 0n, "the public faucet offers SOL");
  const want = sol(initial);
  await until(who + ": receives " + want, async () => await page.locator("p.balance").first().innerText({ timeout: 1_000 }).catch(() => "") === want);
  step("a one-time account funded with " + want + " from the faucet");
  await does({ page, panel, said, press, step, shot, venue, initial });
  const pages = [["clmm", "Trade with the pool"], ["book", "Trade with this book"]];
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

const sol = n => `${n / 1_000_000_000n}.${String(n % 1_000_000_000n).padStart(9, "0")}`.replace(/\.?0+$/, "") + " SOL";
// The old page can still have an optimistic toast. Only a fresh rendering
// of the persisted journal can confirm that the receipt survived a restart.
async function checkActivity(page, receipts) {
  let posts = 0;
  const posted = r => { if (r.method() === "POST" && r.url().endsWith("/market")) posts++; };
  page.on("request", posted);
  try {
    await page.goto(SITE + "/#/you");
    await page.reload();
    for (const { title, seq, delta } of receipts) {
      const item = page.locator(".activity > li").filter({ has: page.getByText(title, { exact: true }) });
      await item.getByRole("link", { name: "batch " + seq, exact: true }).waitFor();
      await item.locator("small").filter({ hasText: /^Settled on Solana,/ }).waitFor();
      const amount = BigInt(delta);
      await item.getByText((amount < 0n ? "−" : "+") + sol(amount < 0n ? -amount : amount), { exact: true }).waitFor();
    }
    assert.equal(posts, 0, "reopening the wallet must not submit another order");
  } finally {
    page.off("request", posted);
  }
}

const VISITS = {
 async hall({ page, panel, step, shot, initial }) {
    const m = await ask("/markets"), listing = m.bearerPartitions?.find(p =>
      p.proofMode === "l1_proof" && p.hall?.proofMode === "l1_proof" && !p.hall.cleared &&
      p.hall.orders.length < p.hall.maxOrders && BigInt(m.slot) + 1n < BigInt(p.hall.closes));
    assert.ok(listing, "no registered public partition hall open for bids");
    const h = listing.hall;
    assert.ok(m.venueProofs.some(v => v.venue === "hall" && v.address === h.address && v.proofMode === "l1_proof"));
    await page.goto(SITE + "/#/markets/claims/" + base58(listing.basisOf));
    const form = panel("Public partition hall").filter({ hasText: base58(h.address) });
    await form.getByLabel("Claims to buy").selectOption("2");
    await form.getByLabel("Lots to bid").fill("1");
    await form.getByLabel("SOL per lot").fill("0.01");
    const from = BigInt((await ask("/state")).batches);
    const posted = page.waitForResponse(r => r.url().endsWith("/market") && r.request().method() === "POST" && r.request().postDataJSON()?.act === "venue_order");
    await form.getByRole("button", { name: "Place public bid", exact: true }).click();
    const response = await posted, sent = response.request().postDataJSON(), { ok, error } = await response.json();
    assert.equal(ok?.address, h.address, JSON.stringify(error));
    assert.equal(ok.proofMode, "l1_proof");
    const bid = signedAction(response);
    assert.match(ok.tx, /^[0-9a-f]{64}$/);
    assert.equal(sent.order.address, h.address);
    assert.deepEqual(sent.order.action, { do: "bid", mask: 2, lots: 1, limit: 10_000_000 });
    const q = await until("new cash deposit in the public hall", async () => {
      const v = (await ask("/markets")).bearerPartitions.find(v => v.hall?.address === h.address);
      return v?.hall?.orders.length === h.orders.length + 1 && v.hall.orders.at(-1);
    });
    assert.equal(q.owner, bid.owner);
    assert.deepEqual([q.mask, q.sell, q.lots, q.limit, q.cash, q.units], [2, false, "1", "10000000", "10000000", ["0", "0"]]);
    const batches = (await ask("/state")).batches;
    await waitForSettlement(NODE, batches);
    await panel("Your account").getByText(sol(initial - 10_005_000n), { exact: true }).waitFor();
    const paid = await marketReceipt(ask, from, bid, h.address, 10_000_000n, ok.tx);
    step(JSON.stringify(paid));
    await shot("public-hall-bid");
    await checkActivity(page, [{ title: "Bid in a partition hall", ...paid }]);
    await shot("public-hall-receipt");
    step("public bid for the second claim settled in batch " + paid.seq + " in " + h.address + ", confirmed after reload");
 },

 async claims({ page, panel, step, shot, initial }) {
    const m = await ask("/markets"), claim = m.claims.find(c => c.dealer?.proofMode === "l1_proof");
    assert.ok(claim, "no dealer with a registered proof");
    const before = claim.dealer, key = before.address;
    assert.ok(m.venueProofs.some(v => v.venue === "scoringDealer" && v.address === key && v.proofMode === "l1_proof"));
    await page.goto(SITE + "/#/markets/claims/" + base58(claim.of.address));
    await page.getByRole("button", { name: "Dealer", exact: true }).click();
    const form = panel("Scoring dealer");
    const receipts = [];
    let previous, balance = initial;
    for (const [i, buy] of [true, false].entries()) {
      await form.getByText(buy ? "Buy from dealer" : "Sell to dealer", { exact: true }).click();
      await form.getByLabel("Claim units").fill("100000");
      const from = BigInt((await ask("/state")).batches);
      const receipt = page.waitForResponse(r => r.url().endsWith("/market") && r.request().method() === "POST" && r.request().postDataJSON()?.act === "dealer_fill", { timeout: 300_000 });
      await form.getByRole("button", { name: buy ? "Buy from the dealer" : "Sell to the dealer", exact: true }).click();
      const response = await receipt, sent = response.request().postDataJSON(), body = await response.json();
      assert.equal(sent.signer_pubkey_hex, "");
      const payment = signedAction(response);
      if (previous) {
        assert.equal(payment.owner, previous.owner);
        assert.ok(payment.nonce > previous.nonce, "the sale needs a fresh one-time key");
      }
      previous = payment;
      assert.equal(sent.units, buy ? 100000 : -100000);
      assert.equal(body.ok?.dealer, key, JSON.stringify(body.error));
      const after = await until("the ledger shows the dealer trade", async () => {
        const now = (await ask("/markets")).claims.find(c => c.dealer?.address === key)?.dealer;
        return now && BigInt(now.trades) === BigInt(before.trades) + BigInt(i + 1) && now;
      });
      if (buy) assert.notDeepEqual(after.inventory, before.inventory);
      else assert.deepEqual(after.inventory, before.inventory, "selling every unit restores inventory");
      const batches = (await ask("/state")).batches;
      await waitForSettlement(NODE, batches);
      const paid = await marketReceipt(ask, from, payment, key, payment.action.cost);
      assert.equal(body.ok.netLamportsIntoDealer, String(payment.action.cost));
      balance += BigInt(paid.delta);
      await panel("Your account").getByText(sol(balance), { exact: true }).waitFor();
      receipts.push({ title: buy ? "Buy from the dealer" : "Sell to the dealer", ...paid });
      step(JSON.stringify({ ...paid, balance: String(balance) }));
      await shot(buy ? "claims-dealer-buy" : "claims-dealer-sell");
      step(`one-time ${buy ? "purchase" : "sale"} of 100000 bearer units at dealer ${key}, settled in batch ${paid.seq}`);
    }
    await checkActivity(page, receipts);
    await shot("claims-dealer-receipts");
    step("both settled orders confirmed after reload");
 },

 async pool({ page, panel, said, step, shot, venue }) {
  await venue("clmm");
  const trade = panel("Trade with the pool");
  assert.equal(await page.getByRole("region", { name: "Add liquidity", exact: true }).count(), 0, "takersOnly CLMM must not offer Add liquidity");
  await trade.getByLabel("Give", { exact: true }).fill("0.005");
  await trade.getByText(/^1 SOL = [\d.]+ tUSD$/).waitFor();
  const receipt = page.waitForResponse(r => r.ok() && r.url().endsWith("/market") && r.request().method() === "POST" && r.request().postDataJSON()?.act === "order");
  await said(trade, "Place the order", /^Filled: [\d,.]+ tUSD\.$/);
  const resp = await receipt;
  const sent = resp.request().postDataJSON(), ok = (await resp.json()).ok;
  assert.equal(sent.signer_pubkey_hex, "", "proof-settled CLMM taker must use one-time key signature");
  assert.equal(sent.limit, null, "proof-settled CLMM taker must omit price limit");
  assert.equal(ok.proofMode, "l1_proof", "CLMM taker response must report l1_proof");
  assert.ok(BigInt(ok.paid) > 0n, "CLMM taker must fill with positive payout");
  await waitForSettlement(NODE, (await ask("/state")).batches);
  await shot("pool-proof");
  step("a one-time-key CLMM taker swap filled and settled on the L1 proof vault");
 },
 async books({ page, panel, said, step, shot, venue }) {
  await venue("book");
  const take = panel("Trade with this book");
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
 },
};

try {
  const only = arg("--only")?.split(",") ?? Object.keys(VISITS).filter(who => who !== "hall"), ends = await Promise.allSettled(only.map(who => visitor(who, VISITS[who]).catch(e => { say(who + ": FAILED " + (e?.message ?? e)); throw e; })));
  const wrong = ends.flatMap((e, i) => e.status === "rejected" ? [`${only[i]}: ${e.reason?.stack ?? e.reason}`] : []);
  if (wrong.length) throw new Error(wrong.join("\n\n"));
} finally {
  await browser.close();
  if (server) await new Promise(r => server.httpServer.close(r));
}
