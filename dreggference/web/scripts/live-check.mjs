// SPDX-License-Identifier: AGPL-3.0-or-later
// The built app in Chromium against a SolanaSquared network that runs: `solana-squared localnet` starts Solana with the vault program, a
// sequencer, four members, two provers, a watchtower and a light client, each a process. One user has the wallet in the page, another
// the extension. What the page says is held against what Solana and the node say to this script.
//   npm run build:wasm && npm run build
//   NODE_PATH=~/tools/playwright/node_modules node scripts/live-check.mjs --bin SOLANA_SQUARED [--program VAULT_SO] [--dist DIR] [--shots DIR]
// The binary is `cargo build -p solana-squared-node --bin solana-squared`, and the program `cargo build-sbf` in dsig-v2/crates/solana-squared-sbf.
import { checkClearing, observeCollection, observeSwap, openDialogs, optionalLine, readyNode, waitForSettlement, localProofEnv } from "./demo-checks.mjs";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdir, mkdtemp, readFile, rm } from "node:fs/promises";
import { createServer, request as httpRequest } from "node:http";
import { createRequire } from "node:module";
import { createServer as tcp } from "node:net";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { preview } from "vite";
import { buildExtension } from "../wallet-ext/build.mjs";

const { chromium } = createRequire(import.meta.url)("playwright");
const root = fileURLToPath(new URL("..", import.meta.url)), repo = join(root, "../.."), arg = n => process.argv.includes(n) ? process.argv[process.argv.indexOf(n) + 1] : undefined;
const BIN = arg("--bin") ?? process.env.SOLANA_SQUARED_BIN, PROGRAM = arg("--program") ?? process.env.SOLANA_SQUARED_SBF_SO ?? join(repo, "dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so");
if (!BIN) throw new Error("Name the solana-squared binary with --bin.");
const shots = arg("--shots"), dist = arg("--dist") ?? join(root, "dist"), PASS = "correct horse battery";
if (shots) await mkdir(shots, { recursive: true });
// The browser runner owns its localnet and stops it after the last script.
const shared = process.env.DEMO_NET_DIR;
const tmp = await mkdtemp(join(tmpdir(), "solana2-app-")), net = shared || join(tmp, "net");
const began = Date.now(), step = s => console.log(((Date.now() - began) / 1000).toFixed(1).padStart(6) + " s  " + s);

const run = (...args) => execFileSync(BIN, args, { env: args[1] === "up" ? localProofEnv(PROGRAM) : process.env, encoding: "utf8", stdio: ["ignore", "pipe", "pipe"], timeout: 240_000 });
const free = p => new Promise(r => { const s = tcp(); s.once("error", () => r(false)); s.listen(p, "127.0.0.1", () => s.close(() => r(true))); });
async function ports(n) {
  for (let base = 21_000 + process.pid % 320 * n; ; base = 21_000 + (base - 21_000 + n) % (320 * n)) if ((await Promise.all(Array.from({ length: n }, (_, i) => free(base + i)))).every(Boolean)) return base;
}
const answer = async r => { const v = await r.json(); if (v.error) throw new Error(typeof v.error === "string" ? v.error : v.error.message); return v.ok ?? v.result; };
// Long, for a machine that is busy with other work.
const until = async (what, f, within = 90_000) => { for (const end = Date.now() + within; Date.now() < end; await new Promise(r => setTimeout(r, 80))) { const x = await f(); if (x) return x; } throw new Error(what + ": not in " + within / 1000 + " s"); };

/** Between a page and its node. `lie` changes an answer on the way; `cut` leaves none. */
let to, lie, cut = false;
const between = createServer(async (q, s) => {
  if (cut) return q.socket.destroy();
  const body = Buffer.concat(await Array.fromAsync(q)), { host: _, "content-length": __, ...headers } = q.headers, u = new URL(to);
  const r = httpRequest({ host: u.hostname, port: u.port, path: q.url, method: q.method, headers: { ...headers, "content-length": body.length } }, async a => {
    let b = Buffer.concat(await Array.fromAsync(a)).toString();
    if (lie && q.method === "GET") b = lie(q.url, b);
    const { "content-length": _, "transfer-encoding": __, ...h } = a.headers;
    s.writeHead(a.statusCode, h).end(b);
  });
  r.on("error", () => s.writeHead(502).end()); r.end(body);
});
await new Promise(r => between.listen(0, "127.0.0.1", r));
const PROXY = "http://127.0.0.1:" + between.address().port;

const open = []; let up = false, server;
try {
  // --- The network and the site ---
  const extension = (await buildExtension(join(tmp, "ext"), join(root, "src/wasm"))).chrome;
  if (!shared) {
    run("keygen", "--out-dir", net, "--execution", "l1-proof", "--credentials", "--slot-orders", "--base-port", String(await ports(96)));
    up = true;
    run("localnet", "up", "--dir", net, "--execution", "l1-proof", "--program", PROGRAM);
  }
  const manifest = await readFile(join(net, "network.toml"), "utf8"), named = k => manifest.match(new RegExp(`^${k} = "(.*)"`, "m"))[1];
  const NODE = to = named("light_client_url").replace(/\/$/, ""), l1 = named("l1_rpc_url");
  const ask = (path, body) => fetch(NODE + path, body === undefined ? {} : { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify(body) }).then(answer);
  const rpc = (method, ...params) => fetch(l1, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) }).then(answer);
  const balance = async a => BigInt((await rpc("getBalance", a)).value);
  await readyNode("", NODE, 420_000, true);
  step("a network of processes has certified its first batch");
  server = await preview({ root, configFile: join(root, "vite.config.ts"), logLevel: "error", build: { outDir: dist }, preview: { port: 0, strictPort: false } });
  const SITE = "http://127.0.0.1:" + server.httpServer.address().port;

  const errors = [];
  function heard(who, page) {
    page.on("console", m => { if ((m.type() === "error" || m.type() === "warning") && !optionalLine(m)) errors.push(who + ": " + m.text()); });
    page.on("pageerror", e => errors.push(who + ": " + e));
  }
  /** What a user of the page does, whichever wallet answers. */
  async function user(who, context, inWallet) {
    context.setDefaultTimeout(90_000);
    // The system's clipboard is one for all windows, and answers the one in front.
    await context.addInitScript(() => { if (navigator.clipboard) navigator.clipboard.writeText = async t => { window.copied = t; }; });
    const page = await context.newPage(); heard(who, page);
    const go = async (view, title) => { await page.goto(SITE + "/#/" + view); await page.getByRole("heading", { level: 1, name: title }).waitFor(); };
    const panel = name => page.getByRole("region", { name, exact: true }), press = (name, at = page) => at.getByRole("button", { name, exact: true }).click();
    const said = async (button, says) => {
      const go = page.locator(".go", { has: page.getByRole("button", { name: button, exact: true }) }), out = go.locator(".outcome");
      const text = await until(`${who}: ${button}`, async () => { const is = await out.getAttribute("data-is"); return is === "done" || is === "failed" ? out.innerText() : undefined; });
      assert.match(text, says);
      return text;
    };
    const shot = async name => { if (shots) await page.screenshot({ path: join(shots, `${who}-${name}.png`), fullPage: true }); };
    const venue = async kind => {
      await go("markets", "Markets");
      await page.locator(`main a[href^="#/markets/${kind}/"]`).first().click();
    };
    const notes = async (...want) => until(who + "'s notes " + want, async () => { const l = await panel("Your notes").locator("li:not([data-spent]) strong").allInnerTexts(); return want.every(w => l.includes(w)) && l; });
    return { who, page, context, go, venue, panel, press, said, shot, notes, wallet: inWallet(page, context) };
  }

  /** The embedded wallet reviews shielded orders in its own dialog. */
  const shows = async (u, title, name, like) => {
    if (u.asks) assert.match(await u.wallet(title, name), like);
    else if (title === "Submit a shielded flow order") {
      const review = await u.page.locator("dialog main").innerText();
      assert.ok(review.startsWith(title));
      assert.match(review, like);
      await u.press(name);
    }
  };
  const connect = async u => {
    await u.go("you/crossing", "Move SOL");
    await u.press("Open a wallet");
    if (u.asks) await u.wallet("Connect", "Allow");
    await u.page.getByRole("link", { name: "Your wallet", exact: true }).waitFor();
    await u.page.goto(SITE + "/#/you/notes");
    await u.panel("Manage private notes").waitFor();
  };

  // --- The wallet in the page ---
  async function embedded(who) {
    const browser = await chromium.launch(); open.push(browser);
    const context = await browser.newContext({ viewport: { width: 1280, height: 900 } });
    await context.addInitScript(node => { localStorage.setItem("solana2/node", localStorage.getItem("solana2/node") ?? node); }, who === "ana" ? PROXY : NODE);
    const u = { ...await user(who, context, () => async () => ""), asks: false };
    await context.addInitScript(openDialogs);
    await connect(u);
    return u;
  }
  /** The extension, whose questions are windows. It is set up from its own page first. Chrome runs an extension without a window at the lowest
   *  priority, which on a busy machine is next to none: here it does not. */
  async function extended(who) {
    const context = await chromium.launchPersistentContext(join(tmp, "profile"), { channel: "chromium", headless: true, viewport: { width: 1280, height: 900 }, args: ["--disable-renderer-backgrounding", "--disable-extensions-except=" + extension, "--load-extension=" + extension]}); open.push(context);
    await context.addInitScript(node => { if (location.protocol === "http:") localStorage.setItem("solana2/node", node); }, NODE);
    const opened = [];
    context.on("page", p => { if (p.url().includes("request=") || !p.url() || p.url() === "about:blank") opened.push(p); });
    const [worker] = context.serviceWorkers().length ? context.serviceWorkers() : [await context.waitForEvent("serviceworker")], own = await context.newPage();
    const inWindow = async (title, press) => until(`${who}: the question ${title}`, async () => {
      for (const p of opened) if (!p.isClosed() && await p.locator("h1", { hasText: title }).count().catch(() => 0)) {
        opened.splice(opened.indexOf(p), 1);
        const text = await p.locator("main").innerText();
        // The window goes with its answer, sometimes before the click is done.
        await p.getByRole("button", { name: press, exact: true }).click().catch(e => { if (!p.isClosed()) throw e; });
        return text;
      }
    });
    await own.goto(new URL("/popup.html", worker.url()).href);
    const code = await own.locator(".backup").textContent();
    await own.locator("input[name=code]").fill(code.split("-").at(-1));
    for (const n of ["passphrase", "again"]) await own.locator(`input[name=${n}]`).fill(PASS);
    await own.getByRole("button", { name: "Create vault" }).click();
    await own.locator("input[name=node]").fill(NODE);
    await own.getByRole("button", { name: "Connect" }).click();
    await inWindow("Pin this network", "Pin it");
    const u = { ...await user(who, context, () => inWindow), asks: true };
    await connect(u);
    assert.equal(await u.page.evaluate(() => localStorage.getItem("solana2-cipherclerk/2/vault")), null, "the wallet in the page steps aside");
    return u;
  }

  /** Swap `give` SOL of a shielded note: for this wallet, or for the one at the address `pay`. */
  async function swaps(u, give, pay, asks) {
    await u.page.locator('main a[href^="#/markets/notes/"]').first().click();
    await u.panel("Private order").waitFor();
    if (shared) {
      // The runner already keeps a maker. Match its own escrow to a live
      // order instead of asking a second seeder to acquire the same lock.
      await until("a resting tUSD seller", async () => {
        const text = await readFile(join(net, "demo-maker.json"), "utf8").catch(e => { if (e.code !== "ENOENT") throw e; });
        const order = text && JSON.parse(text).order;
        if (!order || order.over || order.side !== "sell_tusd") return false;
        const state = await ask("/state");
        return BigInt(order.until) >= BigInt(state.slot) && state.window.some(o => o.intent === order.intent && o.shut == null);
      });
    } else {
      const seed = JSON.parse(run("seed-demo", "--dir", net, "--payer-key", join(net, "keys/payer.key"), "--no-agent"));
      assert(seed.flow_maker.maker_side === "sell_tusd" && seed.flow_maker.window_len > 0, "need a resting tUSD seller");
    }
    await u.panel("Private order").getByLabel("Give").fill(give);
    if (pay) { await u.press("Send proceeds to another wallet"); await u.page.getByLabel("Pay the result to").fill(pay); }
    await u.panel("Private order").getByText(/^1 SOL = [\d.]+ tUSD$/).waitFor();
    const before = await ask("/state"), t = Date.now();
    const url = u.asks ? NODE : PROXY;
    const perLeg = before.of.exit?.legs === true;
    if (perLeg) await u.panel("Private order").getByLabel("Let a keeper collect for me").check();
    const owner = perLeg ? undefined : observeCollection(u.context, url, 240_000, u.asks ? async () => {
      await u.press("Collect payout", u.panel("Waiting offers"));
      await shows(u, "Self-settle a cleared shielded flow order", "Approve", /Receives goods/);
    } : undefined);
    const swap = observeSwap(u.context, url);
    await u.press("Swap", u.page.locator(".card .go"));
    if (asks) await u.wallet("Allow a site to ask", "Allow");
    await shows(u, "Submit a shielded flow order", "Approve", new RegExp(`Gives at most\\s+${give} SOL, of a shielded note`));
    await u.said("Swap", /The order cleared|The keeper reports two payout notes at price|The wallet opened [\d.,]+ tUSD/);
    await checkClearing(await swap(), NODE, before, (await ask("/network")).flow.epochKey, 240_000, owner);
    step(`${u.who}: a private swap, proved in the browser and certified in ${((Date.now() - t) / 1000).toFixed(1)} s`);
  }
  /** Offer `give` SOL for more than the pool pays: it waits, its note stays, and its owner takes it back. */
  async function waits(u, give, want) {
    await u.press("Limit order", u.panel("Private order"));
    await u.panel("Private order").getByLabel("Give").fill(give);
    await u.page.getByLabel("You want at least").fill(want);
    const before = await ask("/state");
    if (before.of.exit?.legs) await u.panel("Private order").getByLabel("Let a keeper collect for me").check();
    await u.press("Leave the offer");
    await shows(u, "Submit a shielded flow order", "Approve", /If the price does not reach the limit/);
    await u.said("Leave the offer", /waiting for a clearing batch/i);
    const there = await ask("/state");
    assert(there.window.length === before.window.length + 1 && there.of.spent.length === before.of.spent.length, "the offer is in the window, and no nullifier is spent");
    const offers = u.panel("Waiting offers");
    await offers.getByText(`${give} SOL for at least`).waitFor();
    await u.shot("waiting-offer");
    await offers.getByRole("button", { name: "Take back" }).click();
    await shows(u, "Take back an offer", "Approve", /no batch can fill it after this/);
    await until("the offer to go", async () => await offers.count() === 0);
    assert.equal((await ask("/state")).window.length, before.window.length);
    step(`${u.who}: an offer above the price waited, and was taken back`);
  }
  async function addressFor(u) {
    await u.page.evaluate(() => { delete window.copied; });
    const label = u.panel("Manage private notes").locator("details .code");
    const previous = await label.allTextContents();
    await u.press("New address");
    await until("a fresh address", async () => (await label.allTextContents()).some(t => !previous.includes(t)));
    const copy = u.page.getByRole("button", { name: "Copy shielded address", exact: true });
    await copy.click();
    return until(u.who + " copies a payment address", () => u.page.evaluate(() => window.copied));
  }
  async function receives(u) {
    await u.press("Receive", u.panel("Manage private notes"));
    // Seed both private assets from the local node. The public SOL faucet
    // on a proof network cannot supply tUSD for this two-wallet test.
    const fresh = addressFor(u);
    if (u.asks) await u.wallet("Allow a site to ask", "Allow");
    const address = await fresh;
    assert.match(address, /^[a-f0-9]+$/);
    await ask("/faucet", { address });
    if (u.asks) {
      await u.press("Show my notes", u.panel("Your notes"));
      await u.wallet("Allow a site to ask", "Allow");
    }
    await u.notes("5 SOL", "1,000 tUSD");
    return address;
  }

  const [ana, ben] = await Promise.all([embedded("ana"), extended("ben")]);
  step("two users: one with the wallet in the page, one with the extension");
  const me = await ana.page.getByRole("link", { name: /^Your wallet/ }).getAttribute("title");
  // --- Ana trades in private, sends out a note, brings SOL in and takes it back ---
  async function works() {
    await receives(ana); await swaps(ana, "2", undefined, true);
    await waits(ana, "1", "900");
    await rpc("requestAirdrop", me, 10_000_000_000);
    const other = "9hSR6S7WPtxmTojgo6GG3k4yDPecgJY292j7xrsUGWBu";
    await rpc("requestAirdrop", other, 1_000_000_000);
    await ana.page.goto(SITE + "/#/you/notes");
    assert(!(await ana.notes("3 SOL")).includes("5 SOL"), "the note that was given is spent, and its change is here");
    await ana.press("Send to Solana", ana.panel("Manage private notes"));
    await ana.page.getByLabel("Amount").fill("0.5"); await ana.page.getByLabel("To the Solana address").fill(other);
    await ana.press("Send to Solana", ana.page.locator(".card .go"));
    await shows(ana, "Take a shielded note out", "Approve", new RegExp(`0\\.5 SOL to ${other}`));
    await ana.page.getByRole("region", { name: "Activity" }).getByText("Shielded exit").waitFor();
    await ana.go("you/crossing", "Move SOL");
    await ana.press("Open a public account");
    const here = ana.panel("On Solana²");
    await here.getByText("public account under your key").waitFor();
    await ana.page.getByLabel("Amount").fill("2");
    await ana.press("Deposit to Solana²");
    await ana.wallet("Allow a site to ask", "Allow");
    await shows(ana, "Sign a transaction", "Approve", /Deposit into SolanaSquared\s+2 SOL/);
    await here.getByText("2 SOL", { exact: true }).waitFor();
    step("SOL came from Solana into the public account");
    await ana.venue("pool");
    await ana.page.getByText("This pool only takes private orders.", { exact: false }).waitFor();
    assert.equal(await ana.page.getByRole("button", { name: "Place the order" }).count(), 0);
    await ana.go("you/crossing", "Move SOL");
    await ana.page.getByLabel("Amount").fill("0.75");
    await ana.press("Withdraw to Solana");
    await ana.wallet("Approve an update of an account", "Approve");
    await here.getByText("1.249995 SOL").waitFor();
    for (const [to, lamports, fee] of [[other, 500_000_000n, 0n], [me, 750_000_000n, 5_000n]]) {
      const row = ana.page.locator(".exits > li", { hasText: (Number(lamports) / 1e9) + " SOL" }), before = await balance(to);
      await row.getByRole("button", { name: to === other ? "Claim with my address visible" : "Pay it out", exact: true }).click();
      await ana.wallet("Sign a transaction", "Approve");
      await row.getByText("Paid out on Solana").waitFor();
      assert.equal(await balance(to), before + lamports - fee, "Solana paid the exit");
  }
  await ana.page.getByLabel("Address", { exact: true }).fill(me);
  await ana.press("Look up address"); await ana.page.locator(".found").getByText("On Solana.").waitFor();
  await ana.shot("crossing");
  step("a private-only pool, a withdrawal, and two exits claimed and paid on Solana");
  }

  // --- Ben gets notes and an address, and tries the gate ---
  async function tries() {
    const used = await receives(ben);
    const address = await addressFor(ben);
    assert.notEqual(address, used, "a new payer needs a fresh address");
    step("the extension: notes, and an address to be paid at");
    await ben.go("apps/gate", "Withdrawal policy demo");
    await ben.press("Judge and prove");
    await until("the rulings", async () => (await ben.page.locator("td[data-ruling]").allInnerTexts()).join() === "Pay now,Pay now,Hold for review,Hold for review");
    await ben.press("Check the receipt again"); await ben.said("Check the receipt again", /^Accepted/);
    await ben.press("Check it with one bit changed"); await ben.said("Check it with one bit changed", /^Refused/);
    const amount = ben.page.getByLabel("Amount of withdrawal 1"); await amount.fill("5"); await amount.blur();
    await ben.press("Check the receipt again"); await ben.said("Check the receipt again", /^Refused/);
    await ben.press("Check the receipt"); await ben.said("Check the receipt", /^Accepted\. The gate pays/);
    await ben.page.getByLabel("Amount in the gate").fill("3");
    await ben.press("Check the receipt"); await ben.said("Check the receipt", /^Refused/);
    await ben.shot("gate");
    step("a window of withdrawals judged, proved and checked in the browser; what was changed is refused");
    return address;
  }

  const [, address] = await Promise.all([works(), tries()]);
  // Ana pays Ben with a swap, and his wallet finds it.
  await Promise.all([ana, ben].map(u => u.page.goto(SITE + "/#/you/notes")));
  await swaps(ana, "1", address, false);
  assert.equal((await until("ana's payment, found by ben", async () => { const l = await ben.panel("Your notes").locator("li:not([data-spent]) strong").allInnerTexts(); return l.length === 3 && l; })).filter(t => t.endsWith("tUSD")).length, 2, "one from the faucet, and Ana's");
  await Promise.all([ana.shot("cash"), ben.shot("cash")]);
  step("a payment from one wallet to the other, found by its receiver");

  // --- The ledger, which any visitor's browser checks ---
  await ana.go("network/batches", "Batches");
  const total = Number((await ask("/state")).batches), rows = ana.page.locator(".batches tbody tr");
  await until("every batch", async () => await rows.count() === Math.min(total, 50));
  assert.match(await rows.last().innerText(), /2 deposits/);
  await waitForSettlement(NODE, total);
  await until("their settlement", async () => !(await ana.page.locator(".waits").count()));
  await ana.shot("ledger");
  await rows.filter({ hasText: "withdrawal" }).first().getByRole("link").first().click();
  await ana.page.getByText(/Your browser checked its signatures and all/).waitFor();
  assert.match(await ana.panel("What happened").innerText(), /Out\s+0\.75 SOL to \S+ on Solana/);
  await ana.shot("batch");
  // The signing key’s Solana address and its Solana² account address can differ.
  await ana.go("you", "Your accounts");
  const history = ana.page.getByRole("link", { name: "History", exact: true });
  const holder = (await history.getAttribute("href")).split("/").at(-1);
  await history.click();
  await ana.page.locator(`.address-line button.copy[title="${holder}"]`).waitFor();
  await ana.panel("Balance").getByText("1.249995 SOL").waitFor(); await ana.panel("Who can move it").waitFor();
  await ana.shot("account");
  step(`${total} batches in the list, one checked byte by byte, and an account opened under the last header`);

  assert.deepEqual(errors, [], "nothing on any console");

  // --- A node that lies, and one that is gone ---
  lie = (path, b) => path.startsWith("/light/batch/") ? b.replace(/("data_hex":"[0-9a-f]{900})(.)/, (_, a, c) => a + (c === "0" ? "1" : "0")) : b;
  await ana.go("network/batch/0", "Batch 0"); await ana.page.reload();
  await ana.page.getByRole("alert").filter({ hasText: "not what the header commits to" }).waitFor();
  await ana.go("network/batches", "Batches");
  lie = (path, b) => path === "/state" ? b.replace(/"commitment":"../, m => m.slice(0, -2) + (m.endsWith("00") ? "01" : "00")) : b;
  await ana.page.reload(); await ana.page.getByText("another state than the committee signed").first().waitFor();
  lie = undefined; cut = true;
  await ana.page.reload(); await ana.page.getByRole("heading", { name: "Node unavailable" }).waitFor(); await ana.shot("offline");
  cut = false;
  await ana.page.getByRole("heading", { name: "Batches", level: 1 }).waitFor();
  assert.deepEqual(errors.filter(e => !/ERR_|WebSocket/.test(e)), [], "a browser logs the connections it lost, and nothing else");
  step("changed data and a changed state are refused, and the page comes back when its node does");

  if (shots) for (const [name, size, scheme] of [["phone", { width: 390, height: 844 }, "light"], ["dark", { width: 1280, height: 900 }, "dark"]]) {
    await ana.page.setViewportSize(size); await ana.page.emulateMedia({ colorScheme: scheme });
    for (const v of ["", "you/notes", "you/crossing", "network/batches", "apps/gate", "network/node"]) {
      await ana.page.goto(SITE + "/#/" + v);
      await (v === "you/notes" ? ana.panel("Manage private notes") : ana.page.locator("main h1")).waitFor();
      assert(await ana.page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), `${name}: ${v} is wider than the screen`);
      await ana.shot(`${name}-${v.replaceAll("/", "-") || "overview"}`);
    }
  }
  console.log("The app, two wallets, a live network and Solana agree: ok");
} catch (e) {
  // What the users saw.
  for (const [i, p] of open.flatMap(c => "contexts" in c ? c.contexts() : [c]).flatMap(c => c.pages()).filter(p => p.url().startsWith("http")).entries()) {
    console.error(p.url() + "\n" + await p.locator("main").first().innerText({ timeout: 1000 }).catch(() => "")); if (shots) await p.screenshot({ path: join(shots, `failed-${i}.png`), fullPage: true }).catch(() => {});
  }
  throw e;
} finally {
  await Promise.race([Promise.allSettled([...open.map(c => c.close()), server?.close()]), new Promise(r => setTimeout(r, 5000))]);
  if (up) try { run("localnet", "down", "--dir", net); } catch (e) { console.error("the network was not stopped: " + e.message); }
  await rm(tmp, { recursive: true, force: true, maxRetries: 5 });
}
process.exit(process.exitCode ?? 0);
