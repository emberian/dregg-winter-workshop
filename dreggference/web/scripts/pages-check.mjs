// SPDX-License-Identifier: AGPL-3.0-or-later
// Every page of the app on a running site, in Chromium, at the width of a desk and of a phone: it has a heading, says nothing on the console, asks for nothing that is not there,
// and is no wider than its window.
//   node scripts/pages-check.mjs <site> [<directory for pictures>] [<name of a network of the site>]
// Playwright is where $PLAYWRIGHT names it (its index.mjs), or installed. The browser is Chromium, or the one that $PLAYWRIGHT_BROWSER names (webkit, firefox).
import { mkdirSync } from "node:fs";

const [site = "http://127.0.0.1:5173", pictures, network] = process.argv.slice(2);
const playwright = await import(process.env.PLAYWRIGHT ?? "playwright");
// The places that the pages link to by a fixed name (`git grep '"#/'` in src).
const PAGES = ["", "you", "you/pay", "you/notes", "you/keys", "you/crossing", "markets", "markets/new", "markets/notes", "markets/interchain", "apps", "apps/names", "apps/studio", "apps/credentials", "apps/gate", "apps/ledgers",
  "network", "network/node", "network/vault", "network/participants", "network/batches", "network/batch/0", "network/accounts", "network/moves", "network/sealed", "network/provers", "network/chains", "docs", "docs/about", "docs/user-manual", "docs/architecture", "docs/http-api"];
if (pictures) mkdirSync(pictures, { recursive: true });

const browser = await playwright[process.env.PLAYWRIGHT_BROWSER ?? "chromium"].launch(), wrong = [];
for (const [name, viewport] of [["desk", { width: 1280, height: 900 }], ["phone", { width: 390, height: 844 }]]) {
  const context = await browser.newContext({ viewport, deviceScaleFactor: 1 }), page = await context.newPage();
  let at = "";
  const note = what => wrong.push(`${name} #/${at}: ${what}`);
  // The wallet asks a node on this machine whether it is the gateway of two relays. A node that is none says 404, by which the wallet knows it, and Chromium writes that to the console.
  const alone = url => new URL(url, site).pathname.endsWith("/relays");
  page.on("console", m => { if ((m.type() === "error" || m.type() === "warning") && !(/status of 404/.test(m.text()) && alone(m.location().url))) note(`console: ${m.text()}`); });
  page.on("pageerror", e => note(`threw: ${e.message}`));
  page.on("requestfailed", r => { if (!/ERR_ABORTED/.test(r.failure()?.errorText ?? "")) note(`${r.url()}: ${r.failure()?.errorText}`); });
  page.on("response", r => { if (r.status() >= 400 && !(r.status() === 404 && alone(r.url()))) note(`${r.status()} ${r.url()}`); });
  await page.goto(site);
  if (network) {
    const which = page.locator(".which select");
    await which.waitFor({ timeout: 30_000 });
    const url = await which.locator("option", { hasText: network }).getAttribute("value");
    await Promise.all([page.waitForEvent("load"), which.selectOption(url)]);
  }
  for (at of PAGES) {
    await page.goto(site + "/#/" + at);
    const h1 = page.locator("main h1").first();
    await h1.waitFor({ timeout: 45_000 }).catch(() => note("no heading"));
    await page.waitForTimeout(1_500);
    const [title, wide] = await page.evaluate(() => [document.querySelector("main h1")?.textContent ?? "", document.documentElement.scrollWidth - innerWidth]);
    if (/not found/i.test(title)) note(title);
    if (wide > 0) note(`${wide} px wider than the window`);
    if (pictures) await page.screenshot({ path: `${pictures}/${name}-${at.replace(/\W/g, "-") || "first"}.png`, fullPage: true });
    console.log(`${name.padEnd(6)} #/${at.padEnd(18)} ${title}`);
  }
  await context.close();
}
await browser.close();
for (const w of new Set(wrong)) console.log("WRONG", w);
console.log(wrong.length ? `${new Set(wrong).size} things wrong` : "nothing wrong");
process.exit(wrong.length ? 1 : 0);
