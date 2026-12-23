// SPDX-License-Identifier: AGPL-3.0-or-later
// What a stranger does with a site whose network Solana checks by proof, in Chromium, against the site as it is served: a wallet and an account, test SOL,
// a payment by a link that somebody with nothing takes, and SOL out to Solana, claimed there when its batch has settled. What the page says is held
// against Solana's RPC, and every transaction on Solana is printed.
//   NODE_PATH=~/tools/playwright/node_modules node scripts/journey-check.mjs --site https://HOST/ [--shots DIR] [--minutes 40]
import assert from "node:assert/strict";
import { mkdir } from "node:fs/promises";
import { createRequire } from "node:module";

const { chromium } = createRequire(import.meta.url)("playwright");
const arg = n => process.argv.includes(n) ? process.argv[process.argv.indexOf(n) + 1] : undefined;
const SITE = arg("--site")?.replace(/\/$/, ""), shots = arg("--shots"), PATIENCE = Number(arg("--minutes") ?? 40) * 60_000, PASS = "correct horse battery";
if (!SITE) throw new Error("Name the site with --site.");
if (shots) await mkdir(shots, { recursive: true });
const began = Date.now(), step = s => console.log(((Date.now() - began) / 1000).toFixed(1).padStart(7) + " s  " + s);
const until = async (what, f, within = 90_000, every = 250) => { for (const end = Date.now() + within; Date.now() < end; await new Promise(r => setTimeout(r, every))) { const x = await f(); if (x) return x; } throw new Error(what + ": not in " + within / 1000 + " s"); };
const answer = async r => { const v = await r.json(); if (v.error) throw new Error(typeof v.error === "string" ? v.error : v.error.message); return v.ok ?? v.result; };
const ask = path => fetch(SITE + "/node" + path).then(answer);
const network = await ask("/network");
assert.equal(network.oneTime, true, "a network that Solana checks by proof");
const rpc = async (method, ...params) => { for (let i = 0; ; i++) try { return await fetch(network.rpc, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) }).then(answer); } catch (e) { if (i === 5) throw e; await new Promise(r => setTimeout(r, 2000)); } };
const balance = async a => BigInt((await rpc("getBalance", a, { commitment: "confirmed" })).value);

const browser = await chromium.launch(), errors = [];
/** Somebody with a browser and nothing in it. The wallet's dialog is in a closed shadow root: this script, and not the page, opens it. */
async function stranger(who, at) {
  const context = await browser.newContext({ viewport: { width: 1280, height: 900 } });
  context.setDefaultTimeout(90_000);
  await context.addInitScript(() => {
    const f = Element.prototype.attachShadow; Element.prototype.attachShadow = function (o) { return f.call(this, { ...o, mode: "open" }); };
    if (navigator.clipboard) navigator.clipboard.writeText = async t => { window.copied = t; };
  });
  const page = await context.newPage();
  page.on("console", m => { if (m.type() === "error" || m.type() === "warning") errors.push(who + ": " + m.text()); });
  page.on("pageerror", e => errors.push(who + ": " + e));
  const press = (name, in_ = page) => in_.getByRole("button", { name, exact: true }).click();
  const wallet = async (title, name) => {
    const d = page.locator("dialog[open]").filter({ has: page.getByRole("heading", { name: title }) });
    await d.waitFor();
    if (shots && title !== "Allow a site to ask") await d.screenshot({ path: `${shots}/${who}-asks-${title.toLowerCase().replaceAll(" ", "-")}.png` });
    const text = await d.innerText();
    await press(name, d); await d.waitFor({ state: "detached" });
    return text;
  };
  const said = async (button, says, within = 180_000) => {
    const out = page.locator(".go", { has: page.getByRole("button", { name: button, exact: true }) }).locator(".outcome");
    const text = await until(`${who}: ${button}`, async () => { const is = await out.getAttribute("data-is").catch(() => null); return (is === "done" || is === "failed") && out.innerText(); }, within);
    assert.match(text, says);
    return text;
  };
  const shot = async name => { if (shots) await page.screenshot({ path: `${shots}/${who}-${name}.png`, fullPage: true }); };
  /** What the wallet noted, from the page's store. */
  const activity = () => page.evaluate(() => Object.entries(localStorage).filter(([k]) => k.endsWith("/activity")).flatMap(([, v]) => JSON.parse(v)));
  const makes = async () => {
    const box = page.locator("dialog[open]"), code = await box.locator(".backup").textContent();
    await box.locator("input[name=code]").fill(code.split("-").at(-1));
    for (const n of ["passphrase", "again"]) await box.locator(`input[name=${n}]`).fill(PASS);
    await press("Create vault", box);
    await wallet("Pin this network", "Pin it");
    await wallet("Connect", "Allow");
  };
  await page.goto(at);
  return { who, page, press, wallet, said, shot, activity, makes, me: () => page.locator(".top button.chip").getAttribute("title").then(t => t.split(".")[0]) };
}
/** The number of the batch of the last thing somebody did. */
const batchOf = async (u, title) => { const e = (await u.activity()).find(e => e.title === title && e.status === "done"); assert(e?.seq !== undefined, title); return Number(e.seq); };
const did = [];

try {
  const ana = await stranger("ana", SITE + "/");
  await ana.page.getByRole("heading", { level: 1, name: "Accounts and payments that Solana checks by proof" }).waitFor();
  if ((await ask("/state")).batches !== "0") await until("the last batch, checked by the page", async () => /checked here in/.test(await ana.page.locator(".plates").innerText()));
  await ana.shot("1-arrives");
  await ana.press("Open a wallet"); await ana.makes();
  const me = await ana.me();
  step("ana has a wallet at " + me);
  await ana.press("Open it and get test SOL");
  await ana.page.getByRole("heading", { level: 2, name: "Pay", exact: true }).waitFor({ timeout: 240_000 });
  const first = await until("the faucet's SOL", async () => (await ana.activity()).find(e => e.title === "From the faucet" && e.status !== "working"), 240_000);
  assert.equal(first.status, "done", first.detail);
  did.push(["the faucet's payment into the vault", first.detail.match(/[1-9A-HJ-NP-Za-km-z]{80,90}/)[0]]);
  assert((await balance(me)) > 0n, "and lamports for fees on Solana");
  await until("the page to show it", async () => !/no account yet|–/.test(await ana.page.locator(".plate").first().innerText()));
  await ana.shot("2-has-sol");
  step("ana has an account in batch " + await batchOf(ana, "Public account") + ", and the faucet's SOL in batch " + first.seq);

  await ana.page.getByLabel("Amount").fill("0.005");
  await ana.press("Make the payment");
  await ana.wallet("Allow a site to ask", "Allow");
  assert.match(await ana.wallet("Pay by a link", "Approve"), /Pays\s+0\.005 SOL[^]*whoever opens the link/i);
  await ana.said("Make the payment", /0\.005 SOL wait for whoever opens the link/);
  const link = await until("the link", async () => { await ana.page.getByRole("region", { name: "Payments by a link" }).locator(".copy").first().click(); const t = await ana.page.evaluate(() => window.copied); return /#\/take\/[0-9a-f]{64}$/.test(t ?? "") && t; });
  assert(link.startsWith(SITE + "/#/take/"));
  await ana.shot("3-paid");
  step("ana paid 0.005 SOL into a link in batch " + await batchOf(ana, "Payment by a link"));

  const ben = await stranger("ben", link);
  await ben.page.getByRole("heading", { level: 1, name: "Somebody sent you test SOL" }).waitFor();
  await ben.page.locator(".amount", { hasText: "0.005 SOL" }).waitFor();
  await ben.shot("1-opens-the-link");
  await ben.press("Take it"); await ben.makes();
  await ben.wallet("Allow a site to ask", "Allow");
  assert.match(await ben.wallet("Take a payment", "Approve"), /Receives\s+0\.005 SOL/);
  await ben.page.getByRole("heading", { level: 1, name: "It is yours" }).waitFor({ timeout: 180_000 });
  await ben.shot("2-has-it");
  step("ben, who had nothing, took it in batch " + await batchOf(ben, "Payment taken"));
  await ana.page.getByRole("region", { name: "Payments by a link" }).getByText("taken", { exact: true }).waitFor();

  await ana.press("Pay to a Solana address");
  await ana.page.getByLabel("Amount").fill("0.003");
  await ana.press("Send to Solana");
  assert.match(await ana.wallet("Pay to a Solana address", "Approve"), /Pays\s+0\.003 SOL/);
  await ana.said("Send to Solana", /certified batch/);
  const last = await batchOf(ana, "Withdrawal to Solana");
  await ana.shot("4-on-the-way");
  step(`ana sent 0.003 SOL out in batch ${last}; Solana has settled ${(await ask("/status")).vault.seq}`);

  let settled = (await ask("/status")).vault.seq;
  await until("Solana to settle batch " + last, async () => { const n = (await ask("/status")).vault.seq; if (n > settled) { settled = n; step(`Solana settled batch ${n - 1}`); } return n > last; }, PATIENCE, 5_000);
  const row = ana.page.getByRole("region", { name: "On the way to Solana" }).locator("li", { hasText: "0.003 SOL" }).first();
  const before = await balance(me);
  await ana.page.bringToFront(); await ana.page.mouse.click(5, 5);
  await row.getByRole("button", { name: "Claim" }).click({ timeout: 120_000 });
  // The wallet locked itself meanwhile, if this took ten minutes.
  const unlock = ana.page.locator("dialog[open]").filter({ has: ana.page.locator("input[name=passphrase]") });
  if (await unlock.waitFor({ timeout: 4_000 }).then(() => true, () => false)) { await unlock.locator("input[name=passphrase]").fill(PASS); await ana.press("Unlock", unlock); await unlock.waitFor({ state: "detached" }); }
  await ana.wallet("Allow a site to ask", "Allow");
  await ana.wallet("Sign a transaction", "Approve");
  await row.locator("[data-done]", { hasText: "claimed" }).waitFor({ timeout: 180_000 });
  const claim = (await ana.activity()).find(e => e.title === "Claim on Solana" && e.status === "done");
  did.push(["the exit, claimed", claim.detail.match(/[1-9A-HJ-NP-Za-km-z]{80,90}/)[0]]);
  assert.equal(await balance(me), before + 3_000_000n - 5_000n, "Solana paid it, less the fee of the claim");
  await ana.shot("5-claimed");
  step("Solana paid the exit");
  await ana.page.goto(SITE + "/#/ledger"); await ana.page.getByRole("heading", { level: 1 }).waitFor();
  await until("every batch of the table to check", async () => await ana.page.locator("table tbody tr").count() > 4 && !(await ana.page.locator("tr[data-bad]").count()));
  await ana.shot("6-ledger");
  await ana.page.setViewportSize({ width: 390, height: 844 }); await ana.page.goto(SITE + "/#/pay"); await ana.page.getByRole("heading", { level: 1 }).waitFor(); await ana.shot("7-phone");
  for (const [what, s] of did) {
    const [is] = (await rpc("getSignatureStatuses", [s], { searchTransactionHistory: true })).value;
    assert(is && !is.err, what);
    console.log(what.padStart(40) + "  " + s);
  }
  assert.deepEqual(errors, [], "the console has nothing to say");
  step("all of it");
} catch (e) {
  for (const [i, p] of browser.contexts().flatMap(c => c.pages()).entries()) if (shots) await p.screenshot({ path: `${shots}/failed-${i}.png`, fullPage: true }).catch(() => {});
  if (errors.length) console.error(errors.join("\n"));
  throw e;
} finally { await browser.close(); }
