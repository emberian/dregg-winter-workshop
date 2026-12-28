// SPDX-License-Identifier: AGPL-3.0-or-later
// A token launch in Chromium, on a network that settles by proof. One person launches a token. Two others buy it from private notes, one of them sells some back, and a last buy takes the curve to its
// goal, where the pool opens. One sells to the pool and takes the SOL out into private notes. Then somebody with an empty browser finds the launch.
// After each act the page has to show what this script reckons by itself from the curve, and Solana has to have taken a proof of the batch.
//   node scripts/browser-network.mjs node scripts/launch-walk.mjs                        (from a built page, see browser-gate.sh)
//   DEMO_SITE=... DEMO_NODE=... node scripts/launch-walk.mjs                             (a network that runs)
// The wallet in the page takes the press of a button for the approval, as with a payment. It asks in a window of its own where another site or the extension has the page.
// WALK_SHOTS=<dir> keeps pictures and walk.json.
import assert from "node:assert/strict";
import { mkdirSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { doneAgain, getJson, noteTotal, openDialogs, optionalLine, optionalLook, readyNode, waitForSettlement } from "./demo-checks.mjs";
import { base58, unbase58 } from "./l1-fault.mjs";

const env = process.env, { chromium } = env.PLAYWRIGHT ? await import(pathToFileURL(env.PLAYWRIGHT).href) : createRequire(import.meta.url)("playwright");
const SITE = env.DEMO_SITE?.replace(/\/+$/, ""), T = Number(env.DEMO_PATIENCE_MS ?? 300_000), shots = env.WALK_SHOTS;
assert.ok(SITE, "DEMO_SITE names the network's front");
if (shots) mkdirSync(shots, { recursive: true });
const NODE = await readyNode(SITE, env.DEMO_NODE, T), began = Date.now(), walked = [], people = [];
const seconds = () => Number(((Date.now() - began) / 1000).toFixed(1)), sleep = ms => new Promise(r => setTimeout(r, ms));
const until = async (what, f, within = T) => { for (const end = Date.now() + within; Date.now() < end; await sleep(150)) { const x = await f(); if (x) return x; } throw new Error(`${what}: not within ${within / 1000} s`); };
const ask = async path => { for (let tries = 1; ; tries++) try { return await getJson(NODE + path); } catch (e) { if (tries === 20 || !/ask again|fetch failed/.test(e.message)) throw e; await sleep(400); } };
const SYMBOL = "W" + Date.now().toString(36).slice(-6).toUpperCase(), SUPPLY = 1_000_000n, GOAL = 10_000_000n;
const launch = async () => (await ask("/v1/launchpad/venues")).venues.find(v => v.symbol === SYMBOL);

// --- What Solana itself says ---
const net = await ask("/network"), manifest = await ask("/manifest"), program = base58(Buffer.from(manifest.program_id_hex, "hex")), vault = base58(Buffer.from(net.vault, "hex"));
assert.equal(manifest.execution.mode, "l1-zk-proof");
const rpc = async (method, params) => {
  const r = await (await fetch(net.rpc, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) })).json();
  if (r.error) throw new Error(method + ": " + r.error.message);
  return r.result;
};
const SETTLE = 34, CHECK_SETTLE = 50;       // dsig_solana_wire::bridge_vault
/** The settlements that the vault took, from its transactions: each has the check of a proof beside it. */
async function settlements() {
  let settled = 0;
  for (let before; ;) {
    const page = await rpc("getSignaturesForAddress", [vault, { limit: 1000, commitment: "confirmed", ...(before && { before }) }]);
    for (const { signature, err } of page) {
      if (err) continue;
      const { message: m } = (await rpc("getTransaction", [signature, { encoding: "json", commitment: "confirmed", maxSupportedTransactionVersion: 1 }])).transaction;
      const ops = m.instructions.filter(i => m.accountKeys[i.programIdIndex] === program).map(i => unbase58(i.data)[0]);
      if (!ops.includes(SETTLE)) continue;
      assert.ok(ops.includes(CHECK_SETTLE), "Solana settled a batch without a proof: " + signature);
      settled++;
    }
    if (page.length < 1000) return settled;
    before = page.at(-1).signature;
  }
}
/** The act that was just made is in a batch that Solana took. */
async function step(name, told) {
  const batches = (await ask("/state")).batches, from = Date.now();
  await waitForSettlement(NODE, batches, T);
  told = { ...told, batches: Number(batches), provedAfter: Number(((Date.now() - from) / 1000).toFixed(1)) };
  walked.push({ name, at: seconds(), ...told });
  console.log(`${String(seconds()).padStart(6)} s  ${name}: ${JSON.stringify(told)}`);
}

const browser = await chromium.launch(), version = browser.version();
async function person(who) {
  const context = await browser.newContext({ viewport: { width: 1280, height: 900 } });
  context.setDefaultTimeout(60_000);
  await context.addInitScript(node => localStorage.setItem("solana2/node", node), NODE);
  await context.addInitScript(openDialogs);
  const page = await context.newPage(), wrong = [], main = page.locator("main");
  page.on("pageerror", e => wrong.push(String(e)));
  page.on("console", m => { if (m.type() === "error" && !optionalLine(m) && !/status of 4(00|29)|status of 503|WebSocket connection to /.test(m.text())) wrong.push(m.text()); });
  page.on("response", async r => {
    if (r.status() < 400 || (r.status() === 404 && optionalLook(r.url()))) return;
    const line = `${new URL(r.url()).pathname} ${r.status()}: ${(await r.text().catch(() => "")).slice(0, 300)}`;
    if (!doneAgain(line)) wrong.push(line);
  });
  const p = { who, page, main, wrong, go: hash => page.goto(SITE + "/#/" + hash) };
  p.well = async () => {
    const no = main.locator(".outcome[data-is=failed]:not(:empty), .outcome[data-is=unconfirmed]:not(:empty)");
    if (await no.count()) throw new Error(`${who}: the page says: ${await no.first().innerText()}`);
  };
  /** A field by the beginning of its label, which its unit follows. */
  p.field = name => main.getByRole("textbox", { name: new RegExp("^" + name) }).first();
  p.press = name => main.getByRole("button", { name, exact: true }).first().click();
  p.shot = async name => { if (shots) await page.screenshot({ path: join(shots, name + ".png"), fullPage: true }); };
  p.open = async () => {
    await p.go("you");
    await p.press("Open an account here");
    await until(`${who} has the faucet's SOL`, async () => (await page.locator("p.balance").first().innerText({ timeout: 1_000 }).catch(() => "")).startsWith("0.02"));
  };
  p.notes = async () => noteTotal(await page.locator("ul.notes > li:not([data-spent]) strong").allInnerTexts(), "SOL");
  p.shield = async (text, lamports) => {
    await p.go("you/notes");
    await p.press("Add SOL");
    await page.getByLabel("Amount").first().fill(text);
    await p.press("Add to your private balance");
    await until(`${who} has a private note`, async () => { await p.well(); return await p.notes() === lamports; });
  };
  p.pocket = async () => {
    const cash = main.locator("[data-cash]"), tokens = main.locator("[data-tokens]");
    return await cash.count() ? { cash: BigInt(await cash.first().getAttribute("data-cash")), tokens: BigInt(await tokens.first().getAttribute("data-tokens")) } : undefined;
  };
  p.has = (cash, tokens) => until(`${who} has ${cash} lamports and ${tokens} ${SYMBOL}`, async () => { await p.well(); const q = await p.pocket(); return q?.cash === cash && q.tokens === tokens; });
  p.fund = async (text, lamports) => {
    await p.go("markets/launches/" + SYMBOL);
    await p.field("From your private notes").fill(text);
    await p.press("Put in");
    await p.has(lamports, 0n);
  };
  /** By the page, and what it has to come to by the curve or the pool. */
  p.trade = async (tokens, expected) => {
    const had = await p.pocket(), v = await launch(), paid = expected(v), from = Date.now();
    await p.press(tokens > 0n ? "Buy" : "Sell");
    await p.field(tokens > 0n ? "Tokens to buy" : "Tokens to sell").fill(String(tokens > 0n ? tokens : -tokens));
    await p.press((tokens > 0n ? "Buy " : "Sell ") + SYMBOL);
    await p.has(had.cash - paid, had.tokens + tokens);
    const now = await launch();
    assert.equal(BigInt(now.sol) - BigInt(v.sol), paid, "the launch has what the trader paid");
    assert.equal(BigInt(v.tokens) - BigInt(now.tokens), tokens);
    return { lamports: String(paid), tokens: String(tokens), seconds: (Date.now() - from) / 1000, raised: now.sol };
  };
  /** A buy beside somebody else's: what it cost. */
  p.quick = async tokens => {
    const had = await p.pocket();
    await p.press("Buy");
    await p.field("Tokens to buy").fill(String(tokens));
    await p.press("Buy " + SYMBOL);
    const now = await until(`${who} has ${tokens} more`, async () => { await p.well(); const q = await p.pocket(); return q.tokens === had.tokens + tokens && q; });
    return had.cash - now.cash;
  };
  people.push(p);
  return p;
}

const up = (a, b) => (a + b - 1n) / b;
/** Lamports for `tokens` on the curve, by the rule that the product of both sides never falls. */
const onCurve = tokens => v => {
  const vs = up(GOAL, 3n), vt = up(SUPPLY, 15n), x = vs + BigInt(v.sol), y = vt + BigInt(v.tokens);
  return up(x * y, y - tokens) - x;
};

try {
  const creator = await person("creator");
  await creator.open();
  await creator.shield("0.015", 15_000_000n);
  await creator.go("markets/launches");
  for (const [label, text] of [["Symbol", SYMBOL], ["Supply", String(SUPPLY)], ["Goal", "0.01"], ["You keep", "0"], ["Your first pocket", "0.001"]]) await creator.field(label).fill(text);
  await creator.press("Launch");
  const born = await until("the launch is listed", async () => { await creator.well(); return launch(); });
  assert.deepEqual([born.sol, born.tokens, born.supply, born.goal], ["0", String(SUPPLY), String(SUPPLY), String(GOAL)]);
  await creator.shot("1-launched");
  await creator.go("markets/launches/" + SYMBOL);
  await creator.has(1_000_000n, 0n);
  await step("launch", { symbol: SYMBOL, fee: "1000000" });

  const [ann, bo] = [await person("ann"), await person("bo")];
  await Promise.all([ann, bo].map(async p => { await p.open(); await p.shield("0.015", 15_000_000n); }));
  await ann.fund("0.014", 14_000_000n);
  await bo.fund("0.012", 12_000_000n);
  await step("two pockets", { ann: "14000000", bo: "12000000" });
  // Both at once: one is first, and the other's wallet signs again at the price after that.
  const was = await launch(), paid = await Promise.all([ann.quick(5_000n), bo.quick(5_000n)]), one = onCurve(5_000n)(was);
  assert.equal(BigInt((await launch()).sol), paid[0] + paid[1]);
  const [less, more] = paid[0] < paid[1] ? paid : [paid[1], paid[0]];
  assert.deepEqual([less, more], [one, onCurve(5_000n)({ ...was, sol: String(BigInt(was.sol) + one), tokens: String(BigInt(was.tokens) - 5_000n) })]);
  await step("ann and bo buy in the same moment", { ann: String(paid[0]), bo: String(paid[1]) });
  await step("ann buys", await ann.trade(300_000n, onCurve(300_000n)));
  await ann.shot("2-ann-bought");
  await step("bo buys", await bo.trade(200_000n, onCurve(200_000n)));
  await step("ann sells", await ann.trade(-100_000n, onCurve(-100_000n)));
  await step("ann buys to the goal", await ann.trade(410_000n, onCurve(410_000n)));
  const grown = await launch();
  assert.ok(grown.pool && BigInt(grown.sol) >= GOAL, "the launch graduated");
  await ann.shot("3-graduated");

  // The pool has a price for a token, and keeps a lamport.
  await step("bo sells to the pool", await bo.trade(-50_000n, v => -(50_000n * BigInt(v.pool.bid) - 1n)));
  const left = await bo.pocket();
  await bo.press("Take the SOL out");
  await until("bo's tokens stay", async () => { await bo.well(); return await bo.main.locator("[data-cash]").count() === 0 && await bo.main.locator(`[data-tokens="${left.tokens}"]`).count() === 1; });
  await bo.go("you/notes");
  await until("bo has the SOL in private notes", async () => await bo.notes() === 3_000_000n + left.cash);
  await bo.shot("4-bo-left");
  await step("bo takes the SOL out", { lamports: String(left.cash), notes: String(3_000_000n + left.cash) });

  // The tokens that stayed come back, and are sold.
  await bo.go("markets/launches/" + SYMBOL);
  await bo.press("Bring back to sell");
  await bo.has(0n, left.tokens);
  await step("bo brings the tokens back", { tokens: String(left.tokens) });
  await step("bo sells again", await bo.trade(-50_000n, v => -(50_000n * BigInt(v.pool.bid) - 1n)));

  // Nothing came from nowhere and nothing is gone.
  const end = await launch(), sum = (k, from) => end.pockets.reduce((n, p) => n + BigInt(p[k]), from);
  assert.equal(sum("cash", BigInt(end.sol)) + left.cash, 27_000_000n);
  assert.equal(sum("tokens", BigInt(end.tokens)), SUPPLY);

  const visitor = await person("visitor");
  await visitor.go("");
  await visitor.page.getByRole("link", { name: /Token launches/ }).first().click();
  await visitor.main.getByRole("link", { name: new RegExp(SYMBOL) }).click();
  await until("the visitor sees the launch", async () => /in the pool/.test(await visitor.main.innerText()) && (await visitor.main.innerText()).includes(SYMBOL));
  await visitor.shot("5-visitor");
  await step("a visitor finds it", { raised: end.sol, trades: end.trades });

  // Of two trades in one moment the node refuses the second, whose wallet then signs again.
  for (const p of people) assert.deepEqual(p.wrong.filter(l => !/launchpad\/trade 400: .*stale venue or nonce/.test(l)), [], `${p.who}: what the page or the node said that it should not`);
  const status = await ask("/status"), settled = await settlements();
  assert.ok(settled > 0);
  if (shots) writeFileSync(join(shots, "walk.json"), JSON.stringify({ build: status.build, chromium: version, vault, settledByProof: settled, walked, seconds: seconds() }, null, 1));
  console.log(`Chromium ${version}. Solana took ${settled} batches, each with a proof.`);
  // The line that `scripts/integrator.py` counts.
  console.log("walk pass " + walked.length);
} catch (e) {
  for (const p of people) {
    const text = await p.main.innerText({ timeout: 2_000 }).catch(() => "(no page)");
    e.message += `\n--- ${p.who} at ${p.page.url().replace(SITE, "")}: ${text.replace(/\s*\n\s*/g, " | ").slice(0, 900)}\n    wrong: ${p.wrong.join("\n    ")}`;
    await p.shot("failed-" + p.who).catch(() => undefined);
  }
  console.error("✖ walk: " + e.message + "\n" + String(e.stack).split("\n").filter(l => /^\s+at .*scripts\//.test(l)).join("\n"));
  process.exitCode = 1;
} finally { await browser.close(); }
