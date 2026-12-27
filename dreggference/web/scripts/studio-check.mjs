// SPDX-License-Identifier: AGPL-3.0-or-later
// Names and the studio, in Chromium or another of Playwright's browsers, against a site as it is served (`solana-squared front`):
//   ana  opens an account and takes a name.
//   ben  looks her up by it, saves her, makes a piece only its holder sees, checks its proof, proves one trait of it to a gallery, and gives it to her by her name.
//   eve  has no wallet. She looks names up, sees no picture, and checks the proof of the piece and the gallery's file.
// Every request that leaves ben's and eve's pages is kept. No name that was looked up, and no seed is in any of them.
//   NODE_PATH=~/tools/playwright/node_modules node scripts/studio-check.mjs --site https://HOST [--node https://HOST/play/node] [--shots DIR] [--chrome | --browser webkit|firefox] [--width 390] [--minutes 10]
// `--gallery-only` checks a live gallery without opening a wallet or posting anything.
// `--node` is the network that they look at, where the site has several.
// `--chrome` is the installed Chrome, which has the machine's GPU.
import { readyNode } from "./demo-checks.mjs";
import { watchChange } from "./kept-settlement.mjs";
import assert from "node:assert/strict";
import { mkdir, readFile } from "node:fs/promises";
import { createRequire } from "node:module";

const playwright = createRequire(import.meta.url)("playwright");
const arg = n => process.argv.includes(n) ? process.argv[process.argv.indexOf(n) + 1] : undefined;
const SITE = arg("--site")?.replace(/\/$/, ""), shots = arg("--shots"), PATIENCE = Number(arg("--minutes") ?? 10) * 60_000;
if (!SITE) throw new Error("Name the site with --site.");
if (shots) await mkdir(shots, { recursive: true });
const began = Date.now(), step = s => console.log(((Date.now() - began) / 1000).toFixed(1).padStart(7) + " s  " + s);
const until = async (what, f, within = PATIENCE) => { for (const end = Date.now() + within; Date.now() < end; await new Promise(r => setTimeout(r, 250))) { const x = await f(); if (x) return x; } throw new Error(what + ": not in " + within / 1000 + " s"); };

const list = await fetch(SITE + "/networks").then(r => r.json()).catch(() => undefined);
const path = list?.ok?.find(n => n.network.studio)?.at;
const selected = arg("--node") || (path && SITE + path);
const NODE = process.argv.includes("--gallery-only") ? selected : await readyNode(SITE, selected, PATIENCE);
const browser = await playwright[arg("--browser") ?? "chromium"].launch(process.argv.includes("--chrome") ? { channel: "chrome", args: ["--enable-unsafe-webgpu"] } : {}), errors = [];
async function person(who, at, phone = false) {
  const context = await browser.newContext({ viewport: phone ? { width: 390, height: 820 } : { width: Number(arg("--width") ?? 1280), height: 900 }, acceptDownloads: true });
  context.setDefaultTimeout(60_000);
  await context.addInitScript(() => { if (navigator.clipboard) navigator.clipboard.writeText = async t => { window.copied = t; }; });
  if (NODE) await context.addInitScript(n => { if (location.protocol !== "about:") localStorage.setItem("solana2/node", n); }, NODE);
  const page = await context.newPage(), sent = [];
  // Those of a worker too.
  context.on("request", r => sent.push({ what: r.method() + " " + new URL(r.url()).pathname, body: r.postDataBuffer() ?? Buffer.alloc(0) }));
  page.on("console", m => {
    // Loopback nodes without onion relays answer the optional discovery probe with 404.
    if (m.location().url.endsWith("/relays") && m.text().includes("404")) return;
    if (m.type() === "error" || m.type() === "warning") errors.push(who + ": " + m.text() + " " + m.location().url);
  });
  page.on("pageerror", e => errors.push(who + ": " + e));
  const press = (name, in_ = page) => in_.getByRole("button", { name, exact: true }).first().click();
  const go = path => page.goto(SITE + "/#/" + path);
  const shot = async name => { if (shots) await page.screenshot({ path: `${shots}/${who}-${name}.png`, fullPage: true }); };
  /** Until the page shows it, or says why not. */
  const shows = (locator, what) => until(`${who}: ${what}`, async () => {
    if (await locator.first().isVisible()) return true;
    const no = page.locator(".outcome[data-is=failed]:not(:empty)"); if (await no.count()) { await shot("fails"); throw new Error(`${who}: ${what}: the page says: ${await no.first().innerText()}`); }
  });
  // Where notes hold the money, the page of the markets makes the public account and puts test money into it.
  const opens = async () => {
    await go("you");
    const wallet = page.locator("header.top").getByRole("button", { name: "Open wallet", exact: true });
    await page.getByRole("button", { name: "Open an account here", exact: true }).waitFor();
    if (!await wallet.count()) {
      await press("Open an account here");
      return shows(page.locator(".balance"), "an account");
    }
    await go("markets");
    await page.locator('.object-list a[href^="#/markets/hall/"]').first().click();
    const account = page.getByRole("region", { name: "Your account", exact: true });
    await press("Get test money", account);
    await shows(account.getByText("3 SOL", { exact: true }), "test money");
  };
  return { who, page, sent, press, go, shot, shows, opens };
}
/** Neither as text, nor in hex, nor as the bytes themselves. */
const nowhere = (u, secrets) => { for (const s of secrets) for (const x of [Buffer.from(s), Buffer.from(Buffer.from(s).toString("hex")), /^[0-9a-f]{64}$/.test(s) ? Buffer.from(s, "hex") : Buffer.from(s)]) {
  const r = u.sent.find(r => r.body.includes(x) || Buffer.from(r.what).includes(x)); assert(!r, `${u.who}'s request ${r?.what} has ${s.slice(0, 12)}`); } };
/** What a canvas has. Firefox lets a page read it with a little noise in private windows, another for each visitor. */
const pixels = c => [...c.getContext("2d").getImageData(0, 0, c.width, c.height).data], alike = (a, b) => a.length === b.length && a.every((x, i) => Math.abs(x - b[i]) <= 3);
const looks = u => u.page.locator(".answer tbody tr").evaluateAll(l => l.map(r => [...r.cells].map(c => c.innerText)));

async function gallery({ page, go }) {
  await go("apps/studio");
  const wall = page.getByRole("region", { name: "Gallery" });
  const outcome = wall.locator(".wall li").first().or(wall.getByText("No pieces minted yet.", { exact: true })).or(wall.getByRole("alert"));
  await outcome.waitFor();
  assert.equal(await wall.getByRole("alert").count(), 0, await wall.innerText());
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true);
  step("Studio gallery: " + (await outcome.innerText()).split("\n")[0]);
}

if (process.argv.includes("--gallery-only")) {
  try {
    const visitor = await person("visitor", SITE);
    await gallery(visitor);
    // Simulate an older gateway with no compact evidence. Keep the live
    // account opening, batch and book, and require the same visible result.
    if (await visitor.page.locator(".wall li").count()) {
      let reconstructed = false;
      await visitor.page.route("**/studio", async route => {
        const response = await route.fetch(), json = await response.json();
        if (json.ok?.account) json.ok.account.package_hex = "";
        await route.fulfill({ response, json });
      });
      visitor.page.on("response", r => { if (r.ok() && /\/light\/batch\/\d+$/.test(r.url())) reconstructed = true; });
      await visitor.page.reload();
      await gallery(visitor);
      assert.ok(reconstructed && await visitor.page.locator(".wall li").count(), "recovered via the batch route");
    }
    await visitor.page.unroute("**/studio");
    await visitor.page.route("**/studio", route => route.fulfill({ json: { ok: { account: null, pieces: 0, room: 16 } } }));
    await visitor.page.reload();
    await gallery(visitor);
    assert.ok(await visitor.page.getByText("No pieces minted yet.", { exact: true }).isVisible());
    await visitor.page.unroute("**/studio");
    await visitor.page.route("**/studio", route => route.fulfill({ json: { ok: { account: null, pieces: 1, room: 16 } } }));
    await visitor.page.reload();
    await visitor.page.getByRole("region", { name: "Gallery" }).getByRole("alert").waitFor();
    assert.ok(await visitor.page.getByRole("button", { name: "Open wallet and mint" }).isDisabled());
    assert.deepEqual(errors, []);
  } finally { await browser.close(); }
  process.exit(0);
}

const name = "ana-" + Date.now().toString(36).slice(-6), other = "zed-" + Date.now().toString(36).slice(-6);
try {
  const [ana, ben, eve] = await Promise.all([person("ana", SITE + "/"), person("ben", SITE + "/"), person("eve", SITE + "/", true)]);
  await Promise.all([ana.opens(), ben.opens()]);
  step("ana and ben have accounts");

  await ana.go("apps/names");
  const named = await watchChange(NODE, "directoryV2", PATIENCE);
  await ana.page.locator("section[aria-label=\"Take a name\"] input").first().fill(name); await ana.press("Take it");
  await ana.shows(ana.page.getByText("It is yours."), "her name"); await ana.shot("1-has-a-name");
  await named();
  step(`ana is @${name}`);

  // --- Looking her up ---
  await eve.go("apps/names");
  const ask = async (u, who) => { await u.page.locator("section[aria-label=\"Look somebody up\"] input").first().fill("@" + who); await u.press("Look it up"); await u.shows(u.page.locator(".answer"), "an answer"); return looks(u); };
  await ask(eve, name); await eve.shows(eve.page.locator(".somebody strong", { hasText: "@" + name }), "ana"); await eve.shot("1-finds-ana");
  // The same requests, for a name that is there and for one that is not.
  await eve.page.reload(); const there = await ask(eve, name); await eve.page.reload(); const gone = await ask(eve, other);
  await eve.shows(eve.page.getByText(`Nobody has @${other}`), "that nobody has it"); await eve.shot("2-finds-nobody");
  assert.deepEqual(there, gone, "the node cannot tell the two look-ups apart");
  nowhere(eve, [name, other]);
  step("eve looked two names up, and the node was asked the same both times:\n" + there.map(r => "             " + r.join("  ")).join("\n"));
  await ben.go("apps/names"); await ask(ben, name); await ben.page.getByLabel("Save as").fill("Ana K"); await ben.press("Save");
  await ben.shows(ben.page.locator(".somebody .saved"), "her in his book");
  await ben.page.reload();
  await ben.page.locator('section[aria-label="Look somebody up"] input').first().fill("~Ana K");
  await ben.press("Look it up");
  await ben.shows(ben.page.locator(".somebody strong", { hasText: "@" + name }), "her private name resolves after reload");
  assert.equal(await ben.page.getByText("Ana K", { exact: false }).count(), 0, "private labels stay in the worker");
  assert.equal(await ben.page.evaluate(() => Object.values(localStorage).some(value => value.includes("Ana K"))), false);
  await ben.shot("1-saved-ana");

  // --- A piece ---
  await gallery(ben); await ben.press("Draw a piece"); await until("a picture", async () => await ben.page.locator(".kinds canvas").count() === 3);
  await ben.press("Bloom"); await ben.press("Reef"); await ben.page.getByRole("slider").fill("9");
  await ben.page.getByLabel(/^Keep the picture private/).check();
  await ben.press("Show the seed");
  const seed = await ben.page.getByLabel("Secret seed").inputValue();
  assert.match(seed, /^[0-9a-f]{64}$/);
  await new Promise(r => setTimeout(r, 500));
  const drawn = await ben.page.locator(".easel-picture canvas").evaluate(pixels);
  await ben.shot("2-draws");
  const minted = await watchChange(NODE, "studio", PATIENCE);
  await ben.press("Mint it");
  await ben.shows(ben.page.getByRole("heading", { name: /^Bloom \d+ is yours$/ }), "his piece"); await ben.shot("3-minted");
  await minted();
  step("ben minted a piece: " + await ben.page.locator(".minted p").first().innerText());
  await ben.press("Copy them");
  assert.equal(JSON.parse(await ben.page.evaluate(() => window.copied)).seed, seed);
  nowhere(ben, [seed, name]);
  await ben.press("Copy the link"); const link = await ben.page.evaluate(() => window.copied);
  await ben.page.getByRole("link", { name: "See its page" }).click(); await ben.shows(ben.page.locator(".piece"), "his piece's page");
  await until("the picture", async () => alike(await ben.page.locator(".piece canvas").evaluate(pixels), drawn));
  const number = /studio\/(\d+)$/.exec(ben.page.url())[1];
  assert.match(link, new RegExp(`#/apps/studio/${number}/[0-9a-f]{8}$`));
  await ben.press("Check the proof"); await ben.shows(ben.page.getByRole("heading", { name: "The proof holds" }), "the proof");
  step(`piece ${number}: ` + await ben.page.locator(".proof h2 + p").innerText());

  // --- One trait of it ---
  await ben.page.getByLabel("Its palette is Reef").check(); await ben.page.getByLabel("For whom").fill("the gallery on Main Street");
  let file; ben.page.once("download", d => { file = d; }); await ben.press("Prove it");
  await ben.shows(ben.page.getByText(/^Proved in .* Send the file/), "the file"); await ben.shot("4-proved-a-trait");
  const claim = await (await until("the download", () => file)).path();
  const text = await readFile(claim, "utf8"); assert(!text.includes(seed));
  // Eve has the link that ben copied, on a phone that has looked at the site's first network.
  await eve.page.evaluate(() => localStorage.clear()); await eve.page.goto("about:blank"); await eve.page.goto(link);
  await eve.shows(eve.page.getByText("Kept private"), "no picture");
  await eve.press("Check the proof"); await eve.shows(eve.page.getByRole("heading", { name: "The proof holds" }), "the proof");
  const choose = body => eve.page.locator("input[type=file]").setInputFiles({ name: "claim.json", mimeType: "application/json", buffer: Buffer.from(body) });
  await choose(text); await eve.shows(eve.page.getByText(/^It is true that its palette is Reef/), "the trait"); await eve.shot("3-checked-a-trait");
  const c = JSON.parse(text); await choose(JSON.stringify({ ...c, least: 6, most: 6 })); await eve.page.getByText("The proof does not show that.").waitFor();
  step("eve sees no picture, and checked its proof and the gallery's file; another palette does not check");

  // --- To ana, by her name ---
  const moved = await watchChange(NODE, "studio", PATIENCE);
  await ben.page.getByLabel("To", { exact: true }).fill("@" + name); await ben.press("Look it up"); await ben.press(`Give it to @${name}`);
  await until("the piece to be hers", async () => await ben.page.getByText("Kept private").count()); await ben.shot("5-gave-it");
  await ana.go("apps/studio/" + number); await until("ana's picture", async () => await ana.page.locator("canvas").count() && alike(await ana.page.locator("canvas").first().evaluate(pixels), drawn)); await ana.shot("2-has-the-piece");
  nowhere(ben, [seed, name]);
  await moved();
  step(`ana has piece ${number}, and sees the picture that ben drew`);
  await ana.go("apps/studio"); await ana.shows(ana.page.locator(".wall li"), "the wall"); await ana.shot("3-studio");
  assert.deepEqual(errors.filter(e => !/WebSocket.*response code: 429|status of 400|WebGPU|powerPreference/.test(e)), [], "no error in any console");
  step("done");
} catch (e) {
  for (const p of browser.contexts().flatMap(c => c.pages())) console.error("--- " + p.url().slice(0, 90) + "\n" + await p.locator("main").innerText({ timeout: 1000 }).catch(() => ""));
  console.error(errors.join("\n"));
  throw e;
} finally { await browser.close(); }
