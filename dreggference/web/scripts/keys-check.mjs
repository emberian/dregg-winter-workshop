// SPDX-License-Identifier: AGPL-3.0-or-later
// Nobody loses the key of their wallet, in Chromium, on a site with two networks, at / and at /play (the first is one whose accounts are under one-time keys, as Devnet is):
//   no page takes it out of the browser before it has shown its recovery code and was told that the visitor has it; the code brings the account back; and a wallet that does not open
//   is not written over by a new one. Signing out removes the key, lists and link seeds. The browser retains the record of one-time keys already used.
//   node scripts/keys-check.mjs https://HOST [directory for screenshots]
// Playwright is where $PLAYWRIGHT names it (its index.mjs), or installed. It opens an account at each of two widths, so it takes two of the three requests to the faucet that an address has in a day.
import assert from "node:assert/strict";
import { optionalLine, readyNode } from "./demo-checks.mjs";
import { mkdir } from "node:fs/promises";
import { join } from "node:path";
const { chromium } = await import(process.env.PLAYWRIGHT ?? "playwright");

const [site, shots] = process.argv.slice(2);
if (!site) throw new Error("Name the site.");
const SITE = site.replace(/\/$/, "");
await Promise.all([readyNode(SITE), readyNode(SITE + "/play")]);
if (shots) await mkdir(shots, { recursive: true });
const called = async at => (await (await fetch(SITE + at + "/node/network")).json()).ok.name, FIRST = await called(""), SECOND = await called("/play");
assert.notEqual(FIRST, SECOND, "two networks, by two names");
const b = await chromium.launch(), t0 = Date.now();
const until = async (what, f) => { for (const end = Date.now() + 40_000; Date.now() < end; await new Promise(r => setTimeout(r, 200))) { const x = await f(); if (x) return x; } throw new Error("not in time: " + what); };
try { await Promise.all([390, 1280].map(async w => { const c = await b.newContext({ viewport: { width: w, height: 820 } }); c.setDefaultTimeout(15000);
  const p = await c.newPage(), say = s => console.log(((Date.now() - t0) / 1000).toFixed(1).padStart(5), w, s), errors = [];
  p.on("pageerror", e => errors.push("thrown: " + e));
  // The wallet's module is refused below on purpose.
  p.on("console", m => { const at = m.location().url; if (m.type() === "error" && !/WebSocket/.test(m.text()) && !optionalLine(m) && !/\/assets\/wallet[^/]*\.wasm$/.test(at)) errors.push(m.text() + " " + at); });
  const key = () => p.evaluate(() => localStorage["solana2-cipherclerk/2/vault"]), press = n => p.getByRole("button", { name: n, exact: true }).click();
  const wallet = p.getByRole("link", { name: "Your wallet", exact: true });
  const on = async name => {
    await p.locator('header .network[data-link="up"][title="' + name + '"]').waitFor();
    await wallet.waitFor({ timeout: 40000 });
    return wallet.getAttribute("title");
  };
  await p.goto(SITE + "/#/you/pay");
  await press("Open an account"); await press("Open an account here");
  const address = await on(FIRST), mine = await key();
  assert(address && mine);
  await p.locator(".balance").filter({ hasText: /[1-9]/ }).waitFor({ timeout: 120000 });
  say("an account on " + FIRST + ", without a Solana wallet");
  const lists = await until("a list of what the wallet did", () => p.evaluate(() => { const l = Object.entries(localStorage).filter(([k]) => /^solana2\/[0-9a-f]{16}\//.test(k)); return l.some(([k]) => k.endsWith("/activity")) && l; }));
  for (const [k, v] of lists) assert.deepEqual(Object.keys(JSON.parse(v)), ["iv", "ciphertext"], k + " is sealed: whoever copies the store reads no payment and no seed of a link");
  await p.goto(SITE + "/play/#/you/keys");
  assert.equal(await on(SECOND), address);
  assert.equal(await p.locator("header").getByRole("button", { name: /sign out|forget|remove|disconnect/i }).count(), 0, "nothing in the header takes a key away");
  await p.getByRole("heading", { level: 1, name: "Keys and recovery" }).waitFor();
  await press("Sign out of this browser"); await p.locator("p.code").waitFor(); const code = (await p.locator("p.code").innerText()).trim(); assert.match(code, /^([0-9a-f]{6}-){11}[0-9a-f]{6}$/);
  await p.getByText("for " + FIRST + " and " + SECOND).waitFor(); assert(await p.getByRole("button", { name: "Sign out", exact: true }).isDisabled()); if (shots) await p.screenshot({ path: join(shots, `${w}-asks.png`), fullPage: true, mask: [p.locator("p.code")] }); assert.equal(await key(), mine); say("it names both networks, shows the code, and waits for a yes");
  await p.getByLabel("I have saved the recovery code").check(); await press("Sign out"); await p.getByText("No wallet is open").waitFor(); assert.equal(await key(), undefined);
  await p.waitForTimeout(3000); const left = await p.evaluate(() => Object.keys(localStorage)); assert.deepEqual(left.filter(k => !/^solana2\/(pins|node|restarted\/)|^solana2-cipherclerk\/2\/(signed|oneTime)$/.test(k)), [], "only site settings and the signing record stay"); say("out");
  await p.goto(SITE + "/#/you"); await press("I have a recovery code"); await p.getByLabel("Recovery code").fill(code); await press("Open it"); assert.equal(await on(FIRST), address); say("the code brings the account back");
  // A key made by a Solana wallet for the first network opens on the second as it is.
  await p.evaluate(async () => { const v = (await (await fetch("/node/network")).json()).ok.vault; localStorage["solana2/signed-for"] = JSON.stringify({ at: location.origin + "/node", vault: v }); });
  const now = await key(); await p.goto(SITE + "/play/#/you/keys"); assert.equal(await on(SECOND), address); say("a key that a Solana wallet made for one network is open on the other too");
  // A module that did not come is asked for again at the next press, and the wallet is as it was.
  let asked = 0; await p.route(/\/assets\/wallet[^/]*\.wasm$/, r => asked++ < 2 ? r.abort() : r.continue()); await p.reload(); await until("the module was asked for three times", async () => asked > 2);
  const again = p.locator("header").getByRole("button", { name: "Open wallet" }); await until("the wallet, or a way to open it", async () => await again.count() || await p.getByRole("link", { name: /^Your wallet/ }).count()); if (await again.count()) await again.click();
  await p.getByRole("link", { name: /^Your wallet/ }).waitFor(); assert.equal(await key(), now); await p.unrouteAll(); say("the wallet's module did not load at first, and the wallet opened without a reload");
  // A wallet that does not open is not replaced.
  await p.evaluate(() => { localStorage["solana2-cipherclerk/2/network"] = "{"; localStorage.removeItem("solana2/signed-for"); }); await p.goto(SITE + "/#/you/pay"); await p.getByText("Its key is still here").first().waitFor(); await press("Open an account"); await p.getByRole("button", { name: "Open an account here" }).click(); await p.waitForTimeout(1500); assert.equal(await key(), now, "the key that was here is here"); assert(await p.getByText("Its key is still here").count() > 0); say("a wallet that does not open keeps its key");
  assert.deepEqual(errors, [], w + ": the page said this on the console");
  say("ok"); })); } finally { await b.close(); }
