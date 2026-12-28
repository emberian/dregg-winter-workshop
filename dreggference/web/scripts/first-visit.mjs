// SPDX-License-Identifier: AGPL-3.0-or-later
// The first visit, as the overview leads through it: open an account, deposit from Solana, take a name, make a private note, swap it, withdraw. One browser with nothing in it, from the
// first page to the last, each step held against the page's own word and, where SOL moves on Solana, against its RPC. A step that the overview does not offer is not walked, and is said.
//   NODE_PATH=~/tools/playwright/node_modules node scripts/first-visit.mjs --site http://localhost:4393 [--shots DIR] [--minutes 5]
// The standalone demo funds both sides. browser-network.mjs supplies a separate, local Solana faucet.
import assert from "node:assert/strict";
import { mkdirSync } from "node:fs";
import { createRequire } from "node:module";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { visitDeposit } from "./first-visit-funding.mjs";
import { getJson, openDialogs, optionalLine } from "./demo-checks.mjs";

const { chromium } = process.env.PLAYWRIGHT ? await import(pathToFileURL(process.env.PLAYWRIGHT).href) : createRequire(import.meta.url)("playwright");
const arg = n => process.argv.includes(n) ? process.argv[process.argv.indexOf(n) + 1] : undefined;
const SITE = arg("--site")?.replace(/\/+$/, ""), shots = arg("--shots"), T = Number(arg("--minutes") ?? 5) * 60_000;
if (!SITE) throw new Error("Name the site with --site.");
if (shots) mkdirSync(shots, { recursive: true });
const net = await getJson(SITE + "/node/network");
assert.ok(net.settledBy === "proof" && net.oneTime && net.notes, "the first visit needs a proof-settled network with one-time keys and private notes");
const lamports = async who => (await getJson(net.rpc, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "getBalance", params: [who, { commitment: "confirmed" }] }) })).value;

const browser = await chromium.launch(), context = await browser.newContext({ viewport: { width: 1280, height: 900 } }), page = await context.newPage(), errors = [];
context.setDefaultTimeout(30_000);
await context.addInitScript(openDialogs);
page.on("pageerror", e => errors.push(String(e)));
page.on("console", m => { if (m.type() === "error" && !optionalLine(m) && !/status of (400|429|503)/.test(m.text())) errors.push(m.text()); });
const main = page.locator("main").first(), go = hash => page.goto(SITE + "/#/" + hash), button = name => page.getByRole("button", { name, exact: true });
/** What `look` finds once it is there. The page's own word of a failure ends the wait. */
const until = async (what, look) => {
  for (const end = Date.now() + T; Date.now() < end; await page.waitForTimeout(250)) {
    const x = await look();
    if (x) return x;
    const failed = page.locator("main .outcome[data-is=failed]");
    if (await failed.count()) throw new Error(`${what}: the page says: ${await failed.first().innerText()}`);
  }
  throw new Error(`${what}: not within ${T / 60_000} minutes`);
};
/** The wallet's private balance, as the page of notes shows it. */
const notes = async () => {
  const show = page.getByRole("button", { name: /^Show my notes/ });
  if (await show.isVisible().catch(() => false)) await show.click();
  const m = (await main.innerText()).replaceAll(",", "").match(/Private balance\s+([\d.]+)\s*SOL(?:\s*\+?\s*([\d.]+)\s*tUSD)?/);
  return m && { sol: Number(m[1]), token: Number(m[2] ?? 0) };
};
const walk = page.getByRole("region", { name: "Six steps through the network" }), done = [];
let solana, held, n = 0;

const STEPS = {
  async "Open an account"() {
    await button("Open an account here").click();
    await until("the account has SOL", async () => /[1-9]/.test(await page.locator("p.balance").first().innerText().catch(() => "")));
    solana = await page.getByRole("heading", { name: "On Solana", exact: true }).locator("xpath=following-sibling::dl[1]").locator("button[title]").first().getAttribute("title");
    return await page.locator("p.balance").first().innerText();
  },
  async "Deposit from Solana"() {
    return visitDeposit({ page, site: SITE, net, address: solana, lamports, until });
  },
  async "Take a name"() {
    const name = "visit" + Date.now().toString(36), form = page.getByRole("region", { name: "Take a name", exact: true });
    await form.locator("input:not([type=checkbox])").first().fill(name);
    const register = form.getByRole("button", { name: "Register @" + name, exact: true });
    await until("the page can register @" + name, () => register.isEnabled());
    await register.click();
    await until("the name is the visitor's", () => page.getByRole("region", { name: "Your name", exact: true }).getByText("@" + name, { exact: true }).isVisible());
    return "@" + name;
  },
  async "Make a private note"() {
    await page.getByLabel("Amount").first().fill("0.05");
    await button("Add to your private balance").click();
    held = await until("the private balance has it", async () => { const x = await notes(); return x && x.sol > 0 && x; });
    return `${held.sol} SOL`;
  },
  async "Swap privately"() {
    await page.getByLabel("Give").first().fill("0.02");
    // A vault that cannot let the wallet settle by itself says so, and asks the visitor to let somebody else.
    if ((await getJson(SITE + "/node/state")).of.exit?.legs) await page.getByLabel("Let a keeper collect for me").check();
    const lone = page.getByRole("group", { name: "When to trade" }).getByRole("button", { name: "Trade now", exact: true });
    if (await lone.isVisible()) await lone.click();
    await page.locator("main .go button", { hasText: /^Swap$/ }).click();
    await button("Approve").click();
    await until("the page says what came of the order", () => page.locator("main .outcome[data-is=done], main .outcome[data-is=unconfirmed]").count());
    await go("you/notes");
    const tradeNow = button("Trade now (others may work out your order)"), bought = async () => { const x = await notes(); return x && x.token > held.token && x; };
    // Nobody else trades here. After its wait a lone order goes when its owner says so.
    if (await until("the payout, or the end of the order's wait", async () => await bought() ? "bought" : await tradeNow.isVisible() ? "lone" : undefined) === "lone") {
      await tradeNow.click();
      await button("Approve").click();
    }
    const now = await until("what was bought is in the private balance", bought);
    assert.ok(now.sol < held.sol && now.sol >= held.sol - 0.0201, `the swap took no more than was offered: ${JSON.stringify({ held, now })}`);
    return `${(held.sol - now.sol).toFixed(4)} SOL for ${(now.token - held.token).toFixed(2)} tUSD`;
  },
  async "Withdraw to Solana"() {
    const had = await lamports(solana);
    await button("Withdraw").first().click();
    await page.getByLabel("Amount").first().fill("0.03");
    await page.getByLabel("Solana address").first().fill(solana);
    await page.locator("main .go button", { hasText: "Withdraw" }).first().click();
    await until("Solana paid it out", async () => await lamports(solana) >= had + 29_000_000);
    return "0.03 SOL";
  },
};

try {
  await go("");
  await walk.waitFor();
  const offered = (await walk.locator("li b").allInnerTexts()).map(x => x.trim());
  for (const [name, step] of Object.entries(STEPS)) {
    if (!offered.includes(name)) { console.log(`        ${name}: not offered on this network`); continue; }
    const began = Date.now();
    await go("");
    await walk.getByRole("link", { name: new RegExp("^" + name) }).click();
    const came = await step();
    if (shots) await page.screenshot({ path: join(shots, `${++n}-${name.toLowerCase().replaceAll(" ", "-")}.png`), fullPage: true });
    done.push(name);
    console.log(`${((Date.now() - began) / 1000).toFixed(1).padStart(6)} s  ${name}: ${came}`);
  }
  await go("");
  await until("the overview shows every step as done", async () => await walk.locator('li[data-is="done"]').count() === offered.length);
  assert.deepEqual(errors, [], "the page said this on the console");
  console.log(`the first visit: ${done.length} of ${offered.length} steps, all done`);
} catch (e) {
  if (shots) await page.screenshot({ path: join(shots, "failed.png"), fullPage: true }).catch(() => undefined);
  e.message += `\n--- after ${done.join(", ") || "nothing"}, at ${page.url().replace(SITE, "")}: ${(await main.innerText().catch(() => "")).replace(/\s*\n\s*/g, " | ").slice(0, 900)}`;
  throw e;
} finally { await browser.close(); }
