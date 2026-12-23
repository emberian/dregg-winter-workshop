// SPDX-License-Identifier: AGPL-3.0-or-later
// The Solana² page in Chromium against a running `solana-squared-desk`: with the wallet in the page, and with the extension. A swap is
// approved in the wallet, proved in the browser, and checked, cleared and settled by the engine.
//   npm run build:wallet
//   cargo run --profile measure -p panzk-zkvm --bin solana-squared-desk        (in another terminal)
//   NODE_PATH=~/tools/playwright/node_modules node scripts/check-solana2.mjs [--ledger URL] [--shots DIR] [--dist DIR]
// `--dist` serves a build of the site instead of its sources.
import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { createServer, preview } from "vite";
import { buildExtension } from "../wallet-ext/build.mjs";

const { chromium } = createRequire(import.meta.url)("playwright");
const root = fileURLToPath(new URL("..", import.meta.url)), arg = n => process.argv.includes(n) ? process.argv[process.argv.indexOf(n) + 1] : undefined;
const LEDGER = (arg("--ledger") ?? "http://127.0.0.1:8752").replace(/\/$/, ""), shots = arg("--shots"), PASS = "correct horse battery";
process.env.VITE_SOLANA2_LEDGER = LEDGER;
const network = await fetch(LEDGER + "/network").then(r => r.json()).then(r => r.ok, () => { throw new Error("No ledger at " + LEDGER + ". Start solana-squared-desk."); });

const tmp = await mkdtemp(join(tmpdir(), "solana2-")), extension = (await buildExtension(join(tmp, "ext"), root + "public/solana2")).chrome;
const common = { root, configFile: root + "vite.config.ts", logLevel: "error" }, dist = arg("--dist");
const server = dist ? await preview({ ...common, build: { outDir: dist }, preview: { port: 0, strictPort: false } })
  : await createServer({ ...common, server: { port: 0, strictPort: false, hmr: false } });
if (!dist) await server.listen();
const site = "http://127.0.0.1:" + server.httpServer.address().port;
const began = Date.now(), step = s => console.log(((Date.now() - began) / 1000).toFixed(1).padStart(6) + " s  " + s);

/** A page, with what it logs and what it sends. */
async function watched(context) {
  const page = await context.newPage(), errors = [], sent = [];
  page.setDefaultTimeout(60_000);
  page.on("console", m => { if (m.type() === "error") errors.push(m.text()); });
  page.on("pageerror", e => errors.push(String(e)));
  page.on("request", r => { if (!r.url().startsWith(site) && !/^(data|blob|chrome-extension):/.test(r.url())) sent.push([r.method(), r.url(), r.postData()]); });
  // Services of the other pages do not run here. This page asks none of them.
  await page.goto(site + "/#solana2");
  await page.getByRole("heading", { name: "Solana²", level: 1 }).waitFor();
  return { page, errors, sent };
}
const shot = async (page, name) => { if (shots) await page.screenshot({ path: join(shots, name + ".png"), fullPage: true }); };
const row = (page, text) => page.locator(".bn-log li", { hasText: text }).first();

/** What both wallets are asked. `answer(title, button)` answers the wallet's next question, and gives its text. */
async function use({ page, sent }, answer) {
  await page.getByRole("button", { name: "Check the last batch" }).click();
  await row(page, "is certified and its data was published").waitFor();
  step("light client: " + (await row(page, "is certified").innerText()).replaceAll("\n", " "));

  await page.getByRole("button", { name: "Get test notes" }).click();
  await answer("Allow a site to ask", "Allow");
  await answer("Allow a site to ask", "Allow");
  await row(page, "Received 5 SOL and 1,000 test USD").waitFor();
  assert.equal(await page.locator(".s2-notes li").count(), 2);
  step("notes received and found");

  await page.getByLabel("Amount to give").fill("2");
  await page.getByText(/The pool pays [\d.,]+ test USD now/).waitFor();
  await page.getByRole("button", { name: "Offer the swap" }).click();
  await answer("Allow a site to ask", "Allow");
  const shown = await answer("Swap a shielded note", "Approve"), t = performance.now();
  assert.match(shown, /Gives\s+2 SOL, of a shielded note/);
  assert.match(shown, /a note of 5 SOL; 3 SOL comes back/);
  await row(page, "Your wallet proved the spend here").waitFor();
  step(`proved ${(performance.now() - t).toFixed(0)} ms after the click on Approve`);
  await row(page, "Swapped 2 SOL for").waitFor();
  step(`settled ${(performance.now() - t).toFixed(0)} ms after the click: ${(await row(page, "Swapped 2 SOL").innerText()).replaceAll("\n", " ")}`);
  assert.deepEqual(await page.locator(".s2-notes li[data-spent] strong").allInnerTexts(), ["5 SOL"]);
  assert(await page.locator(".s2-notes li:not([data-spent]) strong").allInnerTexts().then(l => l.includes("3 SOL") && l.filter(x => x.endsWith("test USD")).length === 2), "the payout and the change are the wallet's");

  // All that left the browser: the offer's terms, the proof and two ciphertexts.
  const swaps = sent.filter(r => r[1] === LEDGER + "/swap");
  assert.equal(swaps.length, 1);
  assert.deepEqual(Object.keys(JSON.parse(swaps[0][2])).sort(), ["change", "offer", "payout", "spend", "until"]);
  assert(sent.every(r => r[1].startsWith(LEDGER + "/")), "nobody else is sent anything: " + sent.filter(r => !r[1].startsWith(LEDGER)).map(r => r[1]));

  // Changed on the way, the engine takes none of it, and the wallet still has its notes.
  const state = async () => (await fetch(LEDGER + "/state").then(r => r.json())).ok.batches, before = await state();
  const flip = h => h.slice(0, -40) + (h.at(-40) === "0" ? "1" : "0") + h.slice(-39);
  for (const [what, change, why] of [["a byte of the proof", b => { b.spend = flip(b.spend); }, /not a spend|not of this spend/], ["the limit", b => { b.offer.least = "1"; }, /another offer's note/],
    ["the payee", b => { b.offer.owner = "11".repeat(32); }, /another offer's note/], ["the last slot", b => { b.until = String(BigInt(b.until) + 1n); }, /not of this spend/], ["the nullifier", b => { b.spend = b.spend.slice(0, 64) + "22".repeat(32) + b.spend.slice(128); }, /not of this spend/]]) {
    await page.route(LEDGER + "/swap", (route, r) => { const b = JSON.parse(r.postData()); change(b); return route.continue({ postData: JSON.stringify(b) }); }, { times: 1 });
    const refusals = page.locator(".bn-log li[data-kind=refused]"), n = await refusals.count();
    await page.getByRole("button", { name: "Offer the swap" }).click();
    await answer("Swap a shielded note", "Approve");
    await page.waitForFunction(n => document.querySelectorAll(".bn-log li[data-kind=refused]").length > n, n);
    assert.match(await refusals.first().innerText(), why, what);
  }
  assert.equal(await state(), before, "no batch was made of a changed offer");
  step("five changed offers refused");
  await page.getByRole("button", { name: "Offer the swap" }).click();
  await answer("Swap a shielded note", "Decline");
  await page.locator(".bn-log li[data-kind=refused]", { hasText: "declined" }).waitFor();
}

const benign = e => /Failed to load resource: the server responded with a status of 400/.test(e);
let browser, context;
try {
  step("the wallet in the page");
  browser = await chromium.launch();
  context = await browser.newContext({ viewport: { width: 1280, height: 1000 } });
  // The wallet's dialog is in a closed shadow root. The test, not the page, opens it.
  await context.addInitScript(() => { const f = Element.prototype.attachShadow; Element.prototype.attachShadow = function (o) { return f.call(this, { ...o, mode: "open" }); }; });
  const inPage = await watched(context), { page } = inPage, box = page.locator("dialog[open]");
  const inDialog = async (title, name) => {
    const d = box.filter({ has: page.getByRole("heading", { name: title }) });
    await d.waitFor();
    const text = await d.innerText();
    if (title.startsWith("Swap")) await shot(page, "approve");
    await d.getByRole("button", { name, exact: true }).click();
    await d.waitFor({ state: "detached" });
    return text;
  };
  await page.getByRole("button", { name: "Connect the wallet" }).click();
  const code = await box.locator(".backup").textContent();
  assert.equal(await box.evaluate(d => getComputedStyle(d.querySelector(".backup")).display !== "inline"), true, "the dialog has its style under this page's policy");
  await box.locator("input[name=code]").fill(code.split("-").at(-1));
  for (const n of ["passphrase", "again"]) await box.locator(`input[name=${n}]`).fill(PASS);
  await box.getByRole("button", { name: "Create vault" }).click();
  await inDialog("Change the pinned network", "Pin the new one");
  await inDialog("Connect", "Allow");
  await page.getByText("Pinned network").waitFor();
  await use(inPage, inDialog);
  await shot(page, "desk");
  assert.deepEqual(inPage.errors.filter(e => !benign(e)), []);
  assert.equal(inPage.errors.length, 5, "the five refusals, which the browser logs, and nothing else");
  await browser.close();

  step("the extension");
  context = await chromium.launchPersistentContext(join(tmp, "profile"), { channel: "chromium", headless: true, viewport: null, args: ["--disable-extensions-except=" + extension, "--load-extension=" + extension] });
  const [worker] = context.serviceWorkers().length ? context.serviceWorkers() : [await context.waitForEvent("serviceworker")], toolbar = await context.newPage();
  // Windows of the wallet, in the order they open.
  const opened = [];
  context.on("page", p => { if (p.url().includes("request=") || p.url() === "about:blank" || p.url() === "") opened.push(p); });
  const inWindow = async (title, name) => {
    for (const until = Date.now() + 60_000; ;) {
      for (const p of opened) if (!p.isClosed() && await p.locator("h1", { hasText: title }).count().catch(() => 0)) {
        opened.splice(opened.indexOf(p), 1);
        const text = await p.locator("main").innerText();
        await p.getByRole("button", { name, exact: true }).click();
        return text;
      }
      if (Date.now() > until) throw new Error("The wallet did not ask: " + title);
      await new Promise(r => setTimeout(r, 50));
    }
  };
  await toolbar.goto(new URL("/popup.html", worker.url()).href);
  const backup = await toolbar.locator(".backup").textContent();
  await toolbar.locator("input[name=code]").fill(backup.split("-").at(-1));
  for (const n of ["passphrase", "again"]) await toolbar.locator(`input[name=${n}]`).fill(PASS);
  await toolbar.getByRole("button", { name: "Create vault" }).click();
  await toolbar.locator(".address").waitFor();
  await toolbar.getByText("Network", { exact: true }).click();
  await toolbar.locator("textarea[name=network]").fill(JSON.stringify(network));
  await toolbar.getByRole("button", { name: "Review the change" }).click();
  await inWindow("Change the pinned network", "Pin the new one");
  await toolbar.getByText("Pinned.").waitFor();
  const outside = await watched(context);
  await outside.page.getByRole("button", { name: "Connect the wallet" }).click();
  await inWindow("Connect", "Allow");
  await outside.page.getByText("Pinned network").waitFor();
  assert.equal(await outside.page.evaluate(() => localStorage.getItem("solana2-cipherclerk/2/vault")), null, "the wallet in the page steps aside");
  await use(outside, inWindow);
  assert.deepEqual(outside.errors.filter(e => !benign(e)), []);
  assert.equal(outside.errors.length, 5);
  step("ok");
} finally {
  await Promise.race([Promise.allSettled([context?.close(), browser?.close(), server.close()]), new Promise(r => setTimeout(r, 5000))]);
  await rm(tmp, { recursive: true, force: true, maxRetries: 5 });
}
process.exit(0);
