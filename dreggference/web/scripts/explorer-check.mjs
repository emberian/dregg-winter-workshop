// SPDX-License-Identifier: AGPL-3.0-or-later
// The explorer as a visitor uses it, in Chromium, of a site that is served with a network that has settled batches:
//   node scripts/explorer-check.mjs http://127.0.0.1:8080 [directory for screenshots]
// $PLAYWRIGHT_BROWSER names another browser: webkit or firefox.
import assert from "node:assert/strict";
import { join } from "node:path";
const playwright = await import(process.env.PLAYWRIGHT ?? "playwright");

const [at, shots] = process.argv.slice(2);
if (!at) throw new Error("Name the address of the app.");
const read = async path => { const r = await fetch(at + "/node/explore" + path), v = await r.json(); if (!r.ok) throw new Error(path + ": " + v.error); return v.ok; };
const begun = Date.now(), say = what => console.log(((Date.now() - begun) / 1000).toFixed(1).padStart(6) + " s  " + what);
const browser = await playwright[process.env.PLAYWRIGHT_BROWSER ?? "chromium"].launch();

async function visit(name, viewport) {
  const page = await (await browser.newContext({ viewport })).newPage(), errors = [];
  page.on("pageerror", e => errors.push(String(e)));
  page.on("console", m => { if (m.type() === "error" && !m.location().url.includes("solana.com")) errors.push(m.text() + " " + m.location().url); });
  const panel = title => page.getByRole("region", { name: title, exact: true });
  const go = async (hash, heading) => { await page.goto(at + "/#/" + hash); await page.getByRole("heading", { name: heading, exact: true }).waitFor(); };
  const fits = async what => { assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), what + " is wider than the screen"); if (shots) await page.screenshot({ path: join(shots, `${what}-${name}.png`), fullPage: true }); };
  const search = async text => { const box = page.getByRole("search").getByRole("textbox"); await box.fill(text); await box.press("Enter"); };

  const home = await read(""), settled = home.newest.find(b => b.settled && b.did.exits && b.did.payments) ?? home.newest.find(b => b.settled), b = await read("/batch/" + settled.seq);
  await go("ledger", "Explorer");
  await page.locator(".batches tbody tr").first().waitFor();
  assert.ok(await page.locator(".batches tbody tr").count() >= home.newest.length);
  if (home.newest.at(-1).seq > 0) { const n = await page.locator(".batches tbody tr").count(); await page.getByRole("button", { name: "Show older batches" }).click(); await page.waitForFunction(n => document.querySelectorAll(".batches tbody tr").length > n, n); }
  await fits("batches");

  await search(String(b.seq));
  await page.getByRole("heading", { name: "Batch " + b.seq.toLocaleString("en-US"), exact: true }).waitFor();
  await page.getByText("Your browser checked its signatures and all").waitFor();
  // Solana's own answer, and not the index's.
  if (b.settled.by === "proof") await panel("How it settled").getByText("Your browser read it from Solana").waitFor({ timeout: 60_000 });
  await fits("batch");
  if (b.solana.length > 1) { await panel("How it settled").getByText(/^All .* on Solana$/).click(); assert.equal(await panel("How it settled").locator("tbody tr").count(), b.solana.length); }
  say(`${name}: batch ${b.seq}, checked here and by Solana's own answer`);

  const digest = await page.locator('a[href^="#/ledger/tx/"]').first().getAttribute("href", { timeout: 2_000 }).catch(() => null);
  if (digest) {
    await search(digest.split("/").at(-1));
    await page.getByRole("heading", { name: "Transaction", exact: true }).waitFor(); await panel("What it did").waitFor(); await fits("transaction");
    await panel("What it did").locator('a[href^="#/ledger/account/"]').first().click();
    await page.getByRole("heading", { name: "Account", exact: true }).waitFor(); await panel("History").locator("tbody tr").first().waitFor();
    await panel("Balance").getByText("Your browser checked this").waitFor(); await panel("Where it lives").getByText("On Solana").waitFor(); await fits("account");
    say(name + ": a transaction by its digest, and the account it moved");
  }
  await search(b.settled.signature);
  await page.getByRole("search").getByText("That is a transaction on Solana").waitFor();
  await search("no such thing!"); await page.getByText("Enter a batch number, an address, or a transaction").waitFor();
  await search("99999999"); await page.getByText("There is no batch 99999999 yet.").waitFor();
  say(name + ": a transaction on Solana, and searches that find nothing");

  // A page that is only open asks for nothing but its look every quarter of a minute, and keeps what it shows, so that a visitor can select it.
  for (const [hash, row] of [["ledger", ".batches tbody tr"], ["ledger/" + b.seq, ".stages li"], ["ledger/vault", ".rights dd"]]) {
    await page.goto(at + "/#/" + hash); const first = await page.locator(row).first().elementHandle(), moved = async () => { const s = await (await fetch(at + "/node/status")).json(); return s.ok.certified_seq + "/" + s.ok.vault.seq; };
    await page.waitForTimeout(3_000);
    const was = await moved(), told = JSON.stringify(await read(hash === "ledger" ? "" : hash.slice(6).replace(/^\/(\d)/, "/batch/$1"))); let asks = 0; const count = q => { if (q.url().includes("/explore")) asks++; }; page.on("request", count);
    await page.waitForTimeout(20_000); page.off("request", count);
    if (was === await moved()) assert.ok(asks <= 2, `${hash}: ${asks} questions in 20 s with nothing new`); else say(`${name}: ${hash} moved meanwhile`);
    if (told === JSON.stringify(await read(hash === "ledger" ? "" : hash.slice(6).replace(/^\/(\d)/, "/batch/$1")))) assert.ok(await first.evaluate(e => e.isConnected), hash + ": what was shown is still the same row");
  }
  say(name + ": an idle page keeps still");

  await go("ledger/moves", "Explorer"); await page.getByRole("region", { name: "Deposits and withdrawals" }).locator("tbody tr").first().waitFor(); await fits("moves");
  await go("ledger/vault", "Explorer"); await panel("If the network stops").getByText("Freeze the vault").waitFor(); await fits("vault");
  assert.deepEqual(errors, [], "nothing on the console");
  say(name + ": deposits, payouts and the vault");
}

try { await Promise.all([visit("desktop", { width: 1280, height: 800 }), visit("phone", { width: 390, height: 820 })]); say("good"); } finally { await browser.close(); }
