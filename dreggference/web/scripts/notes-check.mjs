// SPDX-License-Identifier: AGPL-3.0-or-later
// Private notes in the page, on a network that has them and that Solana checks by proof, in Chromium: somebody opens an account, pays SOL into notes, swaps some of them for test dollars, sends some to a
// Solana address, and finds what is left again in another browser by the recovery code. Every proof is made in the page. What it says is held against the node's own answers and Solana's.
//   NODE_PATH=~/tools/playwright/node_modules node scripts/notes-check.mjs --site https://HOST [--shots DIR] [--minutes 10] [--keep FILE] [--browser webkit|firefox]
// --keep writes the recovery code to a file of a test network's, for `solana-squared escape --notes`.
import assert from "node:assert/strict";
import { flowProof } from "../src/lib/settlement.ts";
import { DEMO_BUY_SOL, noteTotal, reviewPrivateBuy, openDialogs, optionalLine, readyNode } from "./demo-checks.mjs";
import { generateKeyPairSync } from "node:crypto";
import { mkdir, writeFile } from "node:fs/promises";
import { createRequire } from "node:module";

const playwright = createRequire(import.meta.url)("playwright");
const arg = n => process.argv.includes(n) ? process.argv[process.argv.indexOf(n) + 1] : undefined;
const SITE = arg("--site")?.replace(/\/$/, ""), shots = arg("--shots"), PATIENCE = Number(arg("--minutes") ?? 10) * 60_000;
if (!SITE) throw new Error("Name the site with --site.");
await readyNode(SITE, undefined, PATIENCE);
if (shots) await mkdir(shots, { recursive: true });
const began = Date.now(), step = s => console.log(((Date.now() - began) / 1000).toFixed(1).padStart(7) + " s  " + s);
const until = async (what, f, within = PATIENCE) => { for (const end = Date.now() + within; Date.now() < end; await new Promise(r => setTimeout(r, 300))) { const x = await f(); if (x) return x; } throw new Error(what + ": not in " + within / 1000 + " s"); };
const answer = async r => { const v = await r.json(); if (v.error) throw new Error(typeof v.error === "string" ? v.error : v.error.message); return v.ok ?? v.result; };
const ask = path => fetch(SITE + "/node" + path).then(answer), network = await ask("/network");
assert(network.notes && network.settledBy === "proof", "a network with private notes that Solana checks by proof");
assert.ok(network.flow && flowProof(await ask("/state")), "private swaps require L1 proof coverage for this notes account");
const rpc = (method, ...params) => fetch(network.rpc, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) }).then(answer);
const DIGITS = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
const base58 = b => { let n = BigInt("0x" + b.toString("hex")), s = ""; for (; n; n /= 58n) s = DIGITS[Number(n % 58n)] + s; return "1".repeat(b.findIndex(x => x)) + s; };

const browser = await playwright[arg("--browser") ?? "chromium"].launch(), errors = [];
async function person(who) {
  const page = await (await browser.newContext({ viewport: { width: 1280, height: 900 } })).newPage();
  page.setDefaultTimeout(60_000);
  await page.addInitScript(openDialogs);
  page.on("pageerror", e => errors.push(who + ": " + e));
  page.on("console", m => {
    if (m.type() === "error" && !optionalLine(m)) errors.push(who + ": " + m.text());
  });
  const press = name => page.getByRole("button", { name, exact: true }).first().click();
  const go = view => page.goto(SITE + "/#/you/" + view);
  /** What the page says failed, whenever it says so. */
  const well = async () => { const no = page.locator(".outcome[data-is=failed]:not(:empty)"); if (await no.count()) throw new Error(`${who}: the page says: ${await no.first().innerText()}`); };
  const shot = async name => { if (shots) await page.screenshot({ path: `${shots}/notes-${who}-${name}.png`, fullPage: true }); };
  await page.goto(SITE + "/#/you/pay");
  await press("Open an account");
  /** Her unspent notes, as the page lists them. */
  const notes = () => page.locator("ul.notes > li:not([data-spent]) strong").allInnerTexts();
  const has = (what, f) => until(`${who} to have ${what}`, async () => { await well(); return f(await notes()); });
  return { page, press, go, well, shot, notes, has };
}
const sum = noteTotal;

try {
  const ana = await person("ana");
  await ana.press("Open an account here");
  await until("the faucet", async () => (await ana.page.locator(".balance").innerText().catch(() => "")).startsWith("0.02"));
  await ana.go("keys"); await ana.press("Show the recovery code");
  const code = await until("a recovery code", async () => (await ana.page.locator("main").innerText()).match(/\b(?:[0-9a-f]{6}[-\s]){11}[0-9a-f]{6}\b/)?.[0]);
  if (arg("--keep")) await writeFile(arg("--keep"), code + "\n", { mode: 0o600 });
  step("ana has an account and its recovery code");

  await ana.go("notes"); await ana.press("Add SOL"); await ana.page.getByLabel("Amount").first().fill("0.015"); await ana.press("Add to your private balance");
  await ana.has("a note of what she paid in", all => sum(all, "SOL") === 15_000_000n);
  await ana.shot("1-paid-in"); step("ana paid 0.015 SOL into a note, which her wallet found");
  assert.equal((await ask("/state")).of.recordsWhole, true, "the node has every payment");

  await ana.page.getByRole("link", { name: "Trade with private notes" }).click();
  const trade = ana.page.getByRole("region", { name: "Private order" });
  await trade.getByLabel("Give", { exact: true }).fill(DEMO_BUY_SOL);
  await until("a price", async () => { await ana.well(); return (await ana.page.getByText(/^1 SOL = /).count()) > 0; });
  const minimumLine = await trade.locator("dt", { hasText: /^Minimum if filled whole$/ }).locator("xpath=following-sibling::dd[1]").innerText();
  const { of } = await ask("/state");
  if (of.exit?.legs) await trade.getByLabel("Let a keeper collect for me").check();
  // Whoever trades beside us decides whether the page asks.
  const alone = trade.getByRole("group", { name: "When to trade" }).getByRole("button", { name: "Trade now", exact: true });
  if (await alone.isVisible()) await alone.click();
  await trade.locator(".go").getByRole("button", { name: "Swap", exact: true }).click();
  const dialog = ana.page.locator("dialog main");
  await until("the wallet to show the order", async () => { await ana.well(); return dialog.isVisible(); });
  const minimum = reviewPrivateBuy(await dialog.innerText(), minimumLine, of.asset);
  await ana.press("Approve");
  await until("the private order receipt", async () => {
    await ana.well();
    return trade.locator(".outcome[data-is=done], .outcome[data-is=unconfirmed]").count();
  });
  await ana.go("notes");
  const collect = ana.page.getByRole("button", { name: "Collect payout", exact: true });
  const tradeNow = ana.page.getByRole("button", { name: "Trade now (others may work out your order)", exact: true });
  const ready = await until("the payout, a ready collection, or wait-expired owner choice", async () => {
    await ana.well();
    if (sum(await ana.notes(), "tUSD") > 0) return "paid";
    if (await collect.isVisible()) return "collect";
    if (await tradeNow.isVisible()) return "tradeNow";
    return undefined;
  });
  if (ready === "tradeNow") {
    await tradeNow.click();
    await until("the wallet to show the smaller-batch order warning", async () => { await ana.well(); return dialog.isVisible(); });
    assert.match(await dialog.innerText(), /others in the batch may work out your order/i);
    await ana.press("Approve");
    await until("the payout or an offer ready to collect", async () => {
      await ana.well();
      return sum(await ana.notes(), "tUSD") > 0 || await collect.isVisible();
    });
  }
  if (await collect.isVisible()) await collect.click();
  await ana.has("the quoted minimum and SOL change", all => sum(all, "tUSD") >= minimum && sum(all, "SOL") >= 10_000_000n && sum(all, "SOL") < 15_000_000n);
  await ana.shot("2-swapped"); step(`ana swapped up to ${DEMO_BUY_SOL} SOL in private for ${(await ana.notes()).find(t => t.endsWith("tUSD"))}`);

  const to = base58(Buffer.from(generateKeyPairSync("ed25519").publicKey.export({ format: "jwk" }).x, "base64url")), before = sum(await ana.notes(), "SOL");
  await ana.press("Send to Solana"); await ana.page.getByLabel("Amount").first().fill("0.003"); await ana.page.getByLabel("To the Solana address").fill(to); await ana.page.locator(".card .go").getByRole("button", { name: "Send to Solana", exact: true }).click();
  await ana.has("less", all => sum(all, "SOL") <= before - 3_000_000n);
  await until("Solana to pay the address", async () => { await ana.well(); return (await rpc("getBalance", to, { commitment: "confirmed" })).value === 3_000_000; });
  await ana.shot("3-sent"); step("an address on Solana has 0.003 SOL out of ana's notes, and nobody asked for it");

  const left = await ana.notes(), again = await person("ana-elsewhere");
  await again.press("I have a recovery code"); await again.page.getByLabel("Recovery code").fill(code); await again.press("Open it");
  await until("her account", async () => (await again.page.locator(".balance").count()) > 0);
  await again.go("notes");
  await again.has("the same notes", all => all.length === left.length && sum(all, "SOL") === sum(left, "SOL") && sum(all, "tUSD") === sum(left, "tUSD"));
  await again.shot("1-found"); step(`another browser with the recovery code found the same: ${left.join(", ")}`);
} finally { await browser.close(); }
assert.deepEqual(errors, [], "no error in either page");
step("good");
