// SPDX-License-Identifier: AGPL-3.0-or-later
// What a visitor can do on the demo, each act a test, in Chromium against a network that runs. A row is red where the page offers an act and the node refuses it, where the
// page does not show what came of it, or where it says something on the console. What the page says is held against what the node and Solana's RPC say to this script.
//   against a network that runs:   DEMO_SITE=http://127.0.0.1:4392 DEMO_NODE=http://127.0.0.1:18902 node --test scripts/demo-journeys.test.mjs
//   starting one (`localnet up --demo`): SOLANA_SQUARED_BIN=<solana-squared> SOLANA_SQUARED_SBF_SO=<vault program> [DIST=dist] node --test scripts/demo-journeys.test.mjs
//   two issuers on an isolated proof localnet: DEMO_ONLY=portfolio with the two binary paths above. See portfolio-walk.mjs.
// Put dsig_solana_sbf.so beside the vault or set DSIG_SOLANA_SBF_SO to the private-note verifier.
// All rows on one network take longer than the 90 minutes that a gate has, so `scripts/gates.d` runs them in parts by DEMO_ONLY, each on a network of its own. A new row goes into one of those.
// PLAYWRIGHT names Playwright's index.mjs where it is not installed. DEMO_ONLY=account,link runs some rows; DEMO_SHOTS=<dir> keeps a picture of the page where a row ends.
// The row "tree" gives its receipt to the program at CHECK_NAME_RECEIPT (`cargo build -p oblivious-naming --bin check-name-receipt`), if it is set.
// The rows: account, tree, apps, private, credential, link, withdraw, name, citizen, agent, passkey, request, crossing, spl_crossing, forced, pool, ladder, liquidity, markets (hall, pool, books, claims: `markets-check.mjs`), pages, bridge, gauge, studio, senders; and where the network has one-time
// keys, notes, payments and keys. For those DEMO_SITE is a front with the network at /node, by a name, since a passkey is of no numeric address; for keys it has a second network at /play. A row whose part the network does not run is skipped, and says so.
import assert from "node:assert/strict";
import { observeClaim } from "./credential-credit.mjs";
import { flowProof, venueTakesActs } from "../src/lib/settlement.ts";
import { agentProof } from "../src/lib/agent_proof.ts";
import { directoryProof } from "../src/lib/directory_proof.ts";
import { paidName, waitForProof, watchChange } from "./kept-settlement.mjs";
import { execFileSync, spawn } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { preview } from "vite";
import { createRequire } from "node:module";
import { createServer as tcp } from "node:net";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { after, before, test } from "node:test";
import { fileURLToPath, pathToFileURL } from "node:url";
import { address32, base58 } from "../wallet-ext/src/wire.ts";
import { announce, solanaKey, DEMO_BUY_SOL, noteTotal, reviewPrivateBuy, checkClearing, swapAnswer, doneAgain, localProxy, observeCollection, observeSwap, openDialogs, optionalLook, proofNetwork, readyNode, waitForSettlement, failedJourneyCleanup, localProofEnv } from "./demo-checks.mjs";

const web = fileURLToPath(new URL("..", import.meta.url)), env = process.env;
const { chromium } = env.PLAYWRIGHT ? await import(pathToFileURL(env.PLAYWRIGHT).href) : createRequire(import.meta.url)("playwright");
const only = env.DEMO_ONLY?.split(","), rows = new Set();
/** Whether the row `id` runs. Every row asks, so its name is known from then on. */
const runs = id => { rows.add(id); return !only || only.includes(id); };
/** A gate names the rows that it is for. One that the network lacks is red there: a row that did not run would pass for a green one. */
const asked = t => { if (only) t.skip = why => { throw new Error("asked for by name, and not run: " + why); }; return t; };
const T = Number(env.DEMO_PATIENCE_MS ?? (only?.includes("spl_crossing") || only?.includes("forced") || only?.includes("solana_programs") ? 2_400_000 : 300_000)), shots = env.DEMO_SHOTS;
const afterFailure = failedJourneyCleanup(env, T);
if (shots) mkdirSync(shots, { recursive: true });
// Run spl_crossing alone with the custody verifier. The normal venues vault has no SPL reserve.
const spl = only?.length === 1 && only[0] === "spl_crossing" && !env.DEMO_NODE && !env.DEMO_SITE ? solanaKey() : undefined;
// The same for forced: the queue of a vault beside a verifier takes sealed entries.
const forced = only?.length === 1 && only[0] === "forced" && !env.DEMO_NODE && !env.DEMO_SITE;
// And for solana_programs: the ledger of a custody vault takes the programs that anybody deploys.
const programs = only?.length === 1 && only[0] === "solana_programs" && !env.DEMO_NODE && !env.DEMO_SITE, custody = !!spl || forced || programs;
const portfolio = only?.includes("portfolio");
const restartHolder = only?.length === 1 && only[0] === "credential";
const batch = { timeout: T };
const sleep = ms => new Promise(r => setTimeout(r, ms));
const until = async (what, f, within = T) => { for (const end = Date.now() + within; Date.now() < end; await sleep(250)) { const x = await f(); if (x) return x; } throw new Error(what + ": not within " + within / 1000 + " s"); };

let SITE = env.DEMO_SITE?.replace(/\/+$/, ""), NODE = env.DEMO_NODE?.replace(/\/+$/, ""), browser, net, server, down, localLight;
/** What the node says. While it takes in the batch that L1 has just settled it says to ask again, and a look that got no answer is made again as the page makes it. */
const ask = async (path, at = NODE) => { for (let asks = 1; ; asks++) { let v; try { v = await (await fetch(at + path, { cache: "no-store" })).json(); } catch (e) { if (asks === 20) throw e; await sleep(500); continue; } if (!v.error) return v.ok; if (asks === 20 || !/ask again/.test(v.error)) throw new Error(path + ": " + v.error); await sleep(500); } };
const solAmount = n => `${n / 1_000_000_000n}.${String(n % 1_000_000_000n).padStart(9, "0")}`.replace(/\.?0+$/, "");
const sol = n => solAmount(n) + " SOL";
const lamportsOnSolana = async address => (await (await fetch(net.rpc, { method: "POST", headers: { "content-type": "application/json" },
  body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "getBalance", params: [address, { commitment: "confirmed" }] }) })).json()).result.value;

const free = port => new Promise(done => { const s = tcp(); s.once("error", () => done(false)); s.listen(port, "127.0.0.1", () => s.close(() => done(true))); });
before(async () => {
  if (portfolio) {
    assert.deepEqual(only, ["portfolio"]);
    assert.ok(!SITE && !NODE, "the portfolio journey creates its own local proof network");
  }
  if (SITE) NODE ??= SITE + "/node";
  let proxy;
  if (!NODE) {
    const bin = env.SOLANA_SQUARED_BIN, program = env.SOLANA_SQUARED_SBF_SO;
    assert.ok(bin && program, "Name a network that runs (DEMO_SITE, DEMO_NODE), or the node and the vault program to start one (SOLANA_SQUARED_BIN, SOLANA_SQUARED_SBF_SO).");
    const dir = mkdtempSync(join(tmpdir(), "demo-journeys-"));
    const feeds = !custody && env.DEMO_BEARER_FEEDS;
    let base = custody || feeds ? 28400 : 23_000 + (process.pid % 250) * 96;
    if (custody || feeds) assert.ok((await Promise.all(Array.from({ length: 96 }, (_, i) => free(base + i)))).every(Boolean), "Localnet ports are in use");
    while (!(await Promise.all(Array.from({ length: 96 }, (_, i) => free(base + i)))).every(Boolean)) base = 23_000 + ((base - 23_000 + 96) % 28_000);
    let faucet;
    down = () => { faucet?.kill(); try { execFileSync(bin, ["localnet", "down", "--dir", join(dir, "net")], { stdio: "ignore", timeout: 60_000 }); } finally { rmSync(dir, { recursive: true, force: true, maxRetries: 5 }); } };
    const offers = env.DEMO_OFFERS ? ["--offers", resolve(env.DEMO_OFFERS)] : [];
    // No seed orders, reporter process or background market maker. Only
    // this walk advances the enrolled feed to the two distinct deadlines.
    const mode = custody ? [...(spl ? ["--bridge-mint", spl.address + ":6"] : []), "--no-pool", "--no-agent", "--relays", "0", "--max-seqs", "32"] : ["--slot-orders"];
    let feedFile = feeds;
    if (portfolio) {
      const { feed } = await import("./portfolio-walk.mjs");
      feedFile = join(dir, "portfolio-feed.json");
      writeFileSync(feedFile, JSON.stringify([feed]));
    }
    if (feedFile) mode.push("--bearer-feeds", resolve(feedFile), "--no-agent", "--relays", "0", "--max-seqs", "64");
    execFileSync(bin, ["localnet", "up", "--dir", join(dir, "net"), "--base-port", String(base), "--profile", env.DEMO_PROFILE ?? "one-sequencer", ...(forced || programs || portfolio ? [] : ["--demo"]), ...mode, "--slot-len", "1", "--provers", "1", "--program", resolve(program), ...offers],
      { env: localProofEnv(program), stdio: ["ignore", "inherit", "inherit"], timeout: 600_000 });
    NODE = readFileSync(join(dir, "net/network.toml"), "utf8").match(/^light_client_url = "(.*)"/m)[1].replace(/\/+$/, "");
    // Keep the public opening grant separate from the credential issuer's daily claim when present.
    const port = base + 87;
    const faucetKey = existsSync(join(dir, "net/keys/credential-faucet.key"))
      ? join(dir, "net/keys/credential-faucet.key")
      : join(dir, "net/keys/faucet.key");
    faucet = spawn(bin, ["faucet", "--network", join(dir, "net/network.toml"), "--key-file", faucetKey,
      "--ledger", join(dir, "public-payments"), "--bind-addr", "127.0.0.1:" + port, "--here", programs ? "400000000" : "20000000", "--above", "0", "--daily", "100",
      // What it gives goes through the treasury that `--demo` opened for it (the row "bounty").
      "--purse-key", join(dir, "net/keys/user-faucet-purse.key")], { stdio: "inherit" });
    localLight = NODE;
    proxy = localProxy(NODE, port);
  }
  if (!SITE) {
    server = await preview({ root: web, configFile: join(web, "vite.config.ts"), logLevel: "error",
      build: { outDir: resolve(env.DIST ?? join(web, "dist")) }, preview: { host: "127.0.0.1", port: 0, proxy } });
    SITE = "http://localhost:" + server.httpServer.address().port;
    if (proxy) NODE = SITE + "/node";
  }
  // An unfunded custody network can wait for its first payment before making any batch.
  if (!custody) NODE = await readyNode(SITE, NODE, T);
  net = await ask("/network");
  if (custody) {
    assert.ok(env.SOLANA_SQUARED_BATCH_CIRCUIT);
    proofNetwork(net, await ask("/manifest"), await ask("/status"), env.SOLANA_SQUARED_BATCH_CIRCUIT);
    if (spl) assert.equal(net.bridgedMints[0].mint, spl.publicKey.toString("hex"));
  }
  if (!restartHolder) browser = await chromium.launch();
});
after(async () => { await browser?.close(); server?.close(); down?.(); });

/** A row of the table: what its visitors do. Where it fails, what each of their pages showed is in the failure, with what the node refused them, and a picture is kept. */
function row(name, does, options = {}) {
  const id = name.split(":")[0];
  test(name, { skip: !runs(id), ...options }, async t => {
    asked(t);
    const all = [];
    let completed = false;
    try {
      await does(t, (who, has) => visitor(t, who, all, has));
      completed = true;
      if (all.length) await waitForSettlement(NODE, (await ask("/state")).batches, T);
    } catch (e) {
      if (!completed && all.length) afterFailure(t);
      for (const v of all) {
        const text = await v.page.locator("main").innerText({ timeout: 2_000 }).catch(() => "(the page was closed)");
        if (shots) await v.page.screenshot({ path: join(shots, `${id}-${v.who}-failed.png`), fullPage: true }).catch(() => undefined);
        // An assertion is shown as it was made, so what is added to it here is not.
        for (const r of v.refused) t.diagnostic(`${v.who} was refused: ${r.replace(/[^\x20-\x7e]+/g, ".")}`);
        e.message += `\n--- ${v.who} at ${v.page.url().replace(SITE, "")}: ${text.replace(/\s*\n\s*/g, " | ").slice(0, 900)}${v.refused.length ? "\n    refused: " + v.refused.join("\n    ") : ""}`;
      }
      throw e;
    } finally { for (const v of all) await v.context.close().catch(() => undefined); }
  });
}

const airdrop = async (address, lamports) => {
  const had = await lamportsOnSolana(address);
  const v = await (await fetch(net.rpc, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "requestAirdrop", params: [address, lamports] }) })).json();
  assert.ok(!v.error, "Solana's faucet: " + JSON.stringify(v.error));
  await until("Solana has the airdrop", async () => await lamportsOnSolana(address) >= had + lamports, 60_000);
};
/** One visitor: a browser with nothing in it, or with the Solana wallet of `key`. `end` is what the row ends with: nothing was refused that the wallet does not do again, and the page said nothing on the console. */
async function visitor(t, who, all, { key, profile, engine = browser } = {}) {
  const options = { viewport: { width: 1280, height: 900 } };
  const context = profile ? await chromium.launchPersistentContext(profile, options) : await engine.newContext(options);
  // Each visitor has a share of the faucet's limits. A front on this machine that has it in `behind` takes this for the visitor's address.
  const from = `10.${[0, 0, 0].map(() => Math.floor(Math.random() * 250) + 1).join(".")}`;
  if (/^http:\/\/127\./.test(SITE)) await context.route(SITE + "/**", r => r.continue({ headers: { ...r.request().headers(), "x-forwarded-for": from } }));
  // What is on a page is there at once or not at all. What waits for a batch says so with `batch`.
  context.setDefaultTimeout(45_000);
  await context.addInitScript(node => {
    if (location.href === "about:blank") return;
    localStorage.setItem("solana2/node", node);
    if (navigator.clipboard) navigator.clipboard.writeText = async text => { window.__copied = text; };
    // The console says that the page's policy refused something, and this says what and where.
    addEventListener("securitypolicyviolation", e => (window.__refusedByPolicy ??= []).push(`${e.violatedDirective}: ${e.blockedURI} at ${e.sourceFile}:${e.lineNumber}:${e.columnNumber} ${e.sample}`));
  }, NODE);
  if (key) {
    await context.exposeFunction("standInSigns", h => key.sign(Buffer.from(h, "hex")).toString("hex"));
    await context.addInitScript(announce, { address: key.address, publicKey: key.publicKey.toString("hex") });
  }
  const page = await context.newPage(), errors = [], refused = [];
  // A node that stands alone has no list of relays, and the page asks every node on this machine for one.
  page.on("console", m => { if (m.type() === "error" && !/status of 4(00|29)/.test(m.text()) && !(/status of 404/.test(m.text()) && optionalLook(m.location().url))) errors.push(m.text()); });
  page.on("pageerror", e => errors.push(String(e)));
  page.on("response", async r => { if (r.status() >= 400 && !(r.status() === 404 && optionalLook(r.url()))) refused.push(`${new URL(r.url()).pathname} ${r.status()}: ${(await r.text().catch(() => "")).slice(0, 300)} <- ${(r.request().postData() ?? "").slice(0, 60)}`); });
  const panel = name => page.getByRole("region", { name, exact: true });
  const go = async hash => { await page.goto(SITE + "/#/" + hash); };
  /** Press, and what the page says came of it beside the button. A failure is the row's. */
  const said = async (at, button, says) => {
    // The place of the button is kept, for its name is another while it works.
    const b = at.getByRole("button", { name: button, exact: typeof button === "string" }).first();
    await b.waitFor();
    const out = await b.locator("xpath=..").locator(".outcome").elementHandle();
    await b.click();
    const text = await until(`${who}: ${button}`, async () => {
      const now = await out.evaluate(e => ({ is: e.dataset.is, text: e.innerText.trim(), here: e.isConnected }));
      if (["done", "failed", "unconfirmed"].includes(now.is)) return now.text || now.is;
      if (!now.here) throw new Error(`${who}: ${button}: the page dropped the form before it said what came of it`);
    });
    assert.match(text, says, `${who}: ${button}`);
    return text;
  };
  /** What the wallet did last under `title`, once it is settled: the line of the list of what it did, on any page that has one. */
  const settled = title => until(`${who}: ${title} settles`, async () => {
    const bad = page.locator("main .outcome[data-is=failed]");
    if (await bad.count()) throw new Error(`${who}: ${title}: ${await bad.first().innerText()}`);
    const line = page.locator(".toasts li, .toast").filter({ hasText: title }).filter({ hasText: /Settled|Done|Arrived/ });
    return await line.count() ? (await line.first().innerText()).replace(/\s+/g, " ") : undefined;
  });
  const balance = page.locator("p.balance").first();
  const holds = async n => await balance.innerText({ timeout: 1_000 }).catch(() => "") === sol(n);
  /** An account that the visitor opens, with the SOL that the faucet gives it. */
  const account = async () => {
    await go("you");
    const open = page.getByRole("button", { name: "Open an account here", exact: true });
    // Measure from the click in the renderer, excluding automation and navigation time.
    await open.evaluate(b => b.addEventListener("click", () => {
      const start = performance.now();
      const observer = new MutationObserver(() => {
        const address = document.querySelector("a.account-link")?.title;
        const copy = document.querySelector('main button[aria-label^="Copy your Solana address"]');
        const keys = document.querySelector('main a[href="#/you/keys"]');
        if (address && copy?.title === address && copy.checkVisibility() && keys?.checkVisibility()) {
          window.walletVisibleMs = performance.now() - start;
          observer.disconnect();
        }
      });
      observer.observe(document.body, { childList: true, subtree: true, attributes: true });
    }, { once: true, capture: true }));
    const began = Date.now();
    await open.click();
    await page.waitForFunction(() => Number.isFinite(window.walletVisibleMs), null, { timeout: 10_000 });
    const visible = await page.evaluate(() => window.walletVisibleMs);
    t.diagnostic(who + " could copy the address and reach recovery in " + Math.round(visible) + " ms");
    if (t.name.startsWith("account:")) assert.ok(visible < 1000, "address and recovery took " + visible + " ms");
    await page.locator("dt", { hasText: /^Public account$/ }).waitFor(batch);
    const opened = Date.now() - began;
    let reopened = false;
    const initial = BigInt((await ask("/faucet")).lamports);
    assert.ok(initial > 0n, "the public faucet offers SOL");
    await until(who + " receives " + sol(initial), async () => {
        if (await holds(initial)) return true;
        if (custody && Date.now() - began > 120_000 && !reopened && BigInt((await ask("/status")).vault?.inbox ?? 0) > 0n) {
          // A cold prover may keep the first payment pending for several minutes.
          // The recovery path must also show the grant after a reload.
          reopened = true;
          await page.reload();
        }
        return false;
      });
    assert.ok(await page.evaluate(() => localStorage.getItem("solana2-cipherclerk/2/vault") !== null), "the wallet is kept in this browser");
    t.diagnostic(`${who}: the account was there ${(opened / 1000).toFixed(1)} s after the press${net.notes ? `, the faucet paid ${((Date.now() - began) / 1000).toFixed(1)} s after it` : ""}`);
    return initial;
  };
  /** The visitor's address on Solana, as the accounts page shows it. */
  const addresses = async () => {
    await go("you");
    const own = page.getByRole("heading", { name: "On Solana", exact: true }).locator("xpath=following-sibling::dl[1]").locator("button[title]").first();
    return { solana: await own.getAttribute("title") };
  };
  const end = async () => {
    // What was said until now: for a picture of the whole page Playwright gives it a style of its own, which the page's policy refuses, and says so.
    const others = refused.filter(r => !doneAgain(r)), told = [...errors];
    if (shots) await page.screenshot({ path: join(shots, `${t.name.split(":")[0]}-${who}.png`), fullPage: true }).catch(() => undefined);
    assert.deepEqual(others, [], `${who}: the node refused what the page sent`);
    const policy = told.length ? await page.evaluate(() => window.__refusedByPolicy ?? []).catch(() => []) : [];
    assert.deepEqual(told, [], `${who}: the page said this on the console${policy.length ? " (its policy refused: " + policy.join("; ") + ")" : ""}`);
  };
  /** Something the visitor pressed did not work: the row says what the page says. */
  const noFailure = async () => { const bad = page.locator("main .outcome[data-is=failed]:not(:empty)"); if (await bad.count()) throw new Error(`${who}: ${await bad.first().innerText()}`); };
  const v = { holds, noFailure, who, page, context, panel, go, said, settled, account, addresses, end, refused };
  all.push(v);
  return v;
}

row("account: a stranger opens an account in the page", async (t, visitor) => {
  const v = await visitor("stranger");
  await v.account();
  await v.page.locator('main a[href="#/you/keys"]').first().click();
  await v.page.getByRole("button", { name: "Show the recovery code", exact: true }).waitFor();
  await v.end();
});

async function supports(venue) {
  const state = await ask("/state");
  if (venue === "credentials") {
    const cred = await ask("/credentials").catch(() => null);
    return Boolean(cred?.account && directoryProof(state, cred.account, "credentials"));
  }
  return directoryProof(state, (await ask("/names")).key_hex, venue);
}

row("treasury: open through the public gateway and wait for L1", async (t, visitor) => {
  if (!net.provenTreasuries && !only?.includes("treasury")) return t.skip("no treasury verifier pins");
  assert.equal(net.settledBy, "proof");
  assert.equal(net.provenContracts, true);
  assert.equal(net.provenTreasuries, true);
  const v = await visitor("owner"), { page } = v;
  await v.account();
  const owner = await page.locator("a.account-link").first().getAttribute("title");
  assert.ok(owner);
  await v.go("apps/treasury/new");
  const form = page.locator('[data-action="treasury_open"]');
  await form.getByLabel(/Owner account/).fill(owner);
  await form.getByLabel(/Treasury number/).fill("18446744073709551615");
  await form.getByRole("button", { name: "Review request" }).click();
  await form.getByText(/Exactly 0.02 SOL per payment/).waitFor();
  assert.equal(await form.getByText(/direct node/).count(), 0);
  const sent = page.waitForResponse(r => r.request().method() === "POST" && new URL(r.url()).pathname.endsWith("/node/submit"));
  await form.getByRole("button", { name: "Send to node" }).click();
  const response = await sent;
  assert.equal(response.ok(), true);
  assert.match(response.request().postData(), /"number":18446744073709551615/);
  const wire = JSON.parse(response.request().postData());
  assert.equal(wire.kind, "treasury_open");
  await form.getByText(/queued this request for batch/).waitFor();
  const opened = await until("the node publishes the treasury", async () =>
    (await ask("/state")).provenContracts?.find(c => c.owner === wire.owner && c.number === "18446744073709551615"));
  const pins = await ask("/manifest");
  assert.deepEqual(opened.shapes, pins.contract_shapes_hex);
  assert.equal(opened.shapes.length, 2);
  const words = [...opened.statement.root, opened.statement.depth];
  assert.equal(words.length, 7);
  const encoded = Buffer.alloc(56);
  words.forEach((n, i) => encoded.writeBigUInt64LE(BigInt(n), i * 8));
  assert.equal(encoded.toString("hex"), pins.contract_ratchet_hex);
  assert.equal(opened.reward, String(wire.reward));
  assert.equal(opened.first, opened.circuit);
  assert.equal(opened.nonce, "0");
  assert.equal(opened.released, "0");
  assert.deepEqual(opened.treasury, { cap: "20000000", flexible: false, unit: "1000000", share: "5", rows: "4" });
  assert.equal(opened.l1Proved, true);
  assert.equal(opened.proofMode, "l1_proof");
  assert.equal(opened.principal, "0");
  assert.equal(opened.bounty, "0");
  await waitForSettlement(NODE, (await ask("/state")).batches, T);
  t.diagnostic("Treasury " + opened.address + " settled through the public front");
  await v.end();
});

// A network is begun with a bounty in it (`seed-demo`, the `bounty` step of the staging script): a treasury whose payments run its circuit inside their
// proofs, and which pays whoever proves a cheaper one.
row("bounty: a new network pays whoever proves a cheaper circuit for its payments", async (t, visitor) => {
  assert.equal(net.provenTreasuries, true);
  const open = await until("a treasury with a bounty", async () => (await ask("/state")).provenContracts?.find(c => c.treasury && BigInt(c.bounty) > 0n));
  assert.deepEqual(open.treasury, { cap: "20000000", flexible: false, unit: "1000000", share: "5", rows: "4" });
  assert.equal(open.circuit, open.first);
  assert.equal(open.cost, "12");
  // Whole payments for the faucet, which draws one for each visitor that it pays.
  assert.ok(BigInt(open.principal) > 0n && BigInt(open.principal) % BigInt(open.treasury.cap) === 0n);
  // The four rows weigh 12 and fold to one of weight 3: the bounty is all that the prizes for it come to.
  assert.equal(open.bounty, String(9n * BigInt(open.reward)));
  assert.equal(open.proofMode, "l1_proof");
  const v = await visitor("finder"), { page } = v;
  const treasury = async () => (await ask("/state")).provenContracts.find(c => c.address === open.address);
  const initial = await v.account();
  // The faucet draws a payment of the treasury for the coins it gave, which moves the contract: an improvement proved before that move would be of a state gone.
  await until("the faucet draws the treasury's payment for the finder's coins", async () => BigInt((await treasury()).released) > BigInt(open.released));
  // From the overview, where the tile says what is in the pot and leads to the treasury.
  await v.go("");
  const tile = page.getByRole("link", { name: /^Make a contract cheaper/ });
  await tile.getByText(sol(BigInt(open.bounty)) + " in the pot").waitFor();
  await tile.click();
  await page.getByText("multiply 1,000,000 by 5, and add it to what was paid out so far").first().waitFor();
  const tries = v.panel("Try it"), offer = title => tries.locator("li").filter({ has: page.getByRole("heading", { name: title, exact: true }) });
  // Half the passes: fewer rows, and half of each payment, which the browser shows before anything is sent. The network takes no proof of it.
  const wrong = offer("A mistake that is easy to miss");
  await wrong.getByText(sol(10_000_000n) + ", where the circuit in force pays " + sol(20_000_000n)).waitFor();
  await v.said(wrong, "Send it anyway", /Lean's kernel takes no proof that the two circuits make the same payments/);
  const refusal = v.refused.findIndex(r => /\/praod\/prepare 4\d\d: .*Lean's kernel takes no proof/.test(r));
  assert.ok(refusal >= 0, "the node said why: " + v.refused.join("; "));
  v.refused.splice(refusal, 1);
  assert.equal((await treasury()).circuit, open.circuit, "the refused circuit is not in force");
  // One pass of the sum: the network proves it under a derivation that names the visitor's account, and the treasury pays the prize into it.
  const prize = 9n * BigInt(open.reward), cheaper = offer("A cheaper circuit");
  await cheaper.getByText(sol(prize)).waitFor();
  await v.said(cheaper, "Send it to the network", new RegExp("The treasury paid " + sol(prize).replace(".", "\\.") + " into your account"));
  const now = await until("the circuit in force is the finder's", async () => { const c = await treasury(); return c.rows === "1" ? c : undefined; });
  assert.equal(now.cost, "3");
  assert.equal(now.bounty, "0");
  assert.equal(now.lastUpgrade.paid, String(prize));
  await v.panel("Somebody made it cheaper").getByText("12 rows to 3").waitFor();
  await v.go("you");
  await until("the finder holds the prize", () => v.holds(initial + prize));
  await v.end();
  // The faucet's money goes through the treasury: it draws one payment for each visitor that it pays. The next visitor's is paid by the finder's circuit.
  const drawn = BigInt((await treasury()).released);
  const next = await visitor("next visitor");
  await next.account();
  const paid = await until("the treasury pays the faucet by the finder's circuit", async () => { const c = await treasury(); return BigInt(c.released) > drawn ? c : undefined; });
  assert.equal(paid.circuit, now.circuit);
  assert.equal(BigInt(paid.released) - drawn, BigInt(open.treasury.cap));
  await next.end();
});

row("apps: creation links and directory actions agree with this proof network", async (t, visitor) => {
  const v = await visitor("reader"), { page } = v;
  await v.go("apps");
  await page.getByRole("heading", { name: "Apps", level: 1, exact: true }).waitFor();
  const link = async (path, enabled) => {
    assert.equal(await page.locator('main a[href="#/apps/' + path + '"]').count() > 0, !!enabled, path);
  };
  const proofApps = net.provenContracts || net.provenTreasuries;
  await link("new", proofApps || net.contracts || net.agents);
  await link("programs", net.programCalls);
  await link("kernel/new", net.contracts);
  await link("across/new", proofApps || net.contracts);
  await link("treasury/open", !net.provenTreasuries && (proofApps || net.contracts));
  await link("treasury/new", net.provenTreasuries);
  await v.go("apps/new");
  await page.locator('header.top .network[data-link="up"]').waitFor();
  await page.getByRole("heading", { name: proofApps || net.contracts || net.agents ? /Create an app account/ : /App accounts are unavailable/ }).waitFor();
  for (const kind of ["contract", "identity", "treasury", "agent"]) await link(kind + "/new", kind === "agent" ? net.agents : kind === "treasury" ? net.provenTreasuries || net.contracts : !net.provenContracts && net.contracts);
  for (const [part, supported, reason, action] of [
    ["names", ["directoryV2"], /Registration requires a proof/, /^Register /],
    ["credentials", ["credentials"], /require a credential proof/, /Get a test credential|Vote for this|Claim for my account/],
    ["studio", ["studio"], /Minting and transfers require a Studio proof/, /Mint it|Open wallet and mint/],
  ]) {
    if (!net[part] || (await Promise.all(supported.map(supports))).some(Boolean)) continue;
    await v.go("apps/" + part);
    await page.getByText(reason).first().waitFor();
    assert.equal(await page.getByRole("button", { name: action }).count(), 0, part);
    t.diagnostic(part + " is readable and offers no unproved writes");
  }
  await v.end();
});

/** The visitor `v` gets a test credential and votes for the first option of the poll, and the node counts it: the panel of the credential. */
async function enrolledAndVoted(v) {
  const { panel } = v;
  await v.go("apps/credentials");
  const mine = panel("Your credential");
  await mine.getByRole("button", { name: "Get a test credential", exact: true }).click();
  await mine.getByText(/in the issuer's list of day \d+, one of \d+/).waitFor(batch);
  await panel("What a venue would get").getByText("proved to be from 18 to 150, and not shown").waitFor();
  await mine.getByRole("button", { name: "The poll", exact: true }).click();
  const poll = panel("A poll, one vote for each credential"), before = (await ask("/credentials")).poll;
  await v.said(poll.locator("li").first(), "Vote for this", /^Counted\./);
  await panel("What left this device").getByText("Hidden, proved within 18 to 150").waitFor();
  const now = (await ask("/credentials")).poll;
  assert.equal(Number(now.tally[0]), Number(before.tally[0]) + 1, "the node counted the vote for option 0");
  return mine;
}

row("credential: a test credential, a vote that is counted, and a claim that is paid", async (t, visitor) => {
  const must = only?.includes("credential");
  if (!net.credentials && !must) return t.skip("this network has no issuer of credentials");
  assert.equal(net.credentials, true, "this network has no issuer of credentials");
  const credProved = await supports("credentials");
  if (!credProved && !must) return t.skip("no L1 proof for credential changes");
  assert.equal(credProved, true, "no L1 proof for credential changes");
  // The wallet's browser key is non-exportable. Reopen the same profile
  // in a new Chromium process for the isolated credential walk.
  const profile = restartHolder && mkdtempSync(join(tmpdir(), "credential-"));
  if (profile) t.after(() => rmSync(profile, { recursive: true, force: true, maxRetries: 5 }));
  let claims = 0;
  const countClaim = r => { if (r.method() === "POST" && r.url() === NODE + "/credentials/claim") claims++; };
  const v = await visitor("holder", { profile }), { page, panel } = v;
  v.context.on("request", countClaim);
  let grant;
  page.on("response", r => {
    if (r.ok() && r.request().method() === "POST" && r.url() === NODE + "/faucet") grant = r;
  });
  const initial = await v.account();
  const address = async p => address32(await p.locator('main button[aria-label^="Copy your Solana² address"]').first().getAttribute("title"));
  const holder = await address(page);
  assert.ok(grant, "no public opening grant reply");
  assert.equal(grant.request().postDataJSON().address, holder);
  const { ok: opened } = await grant.json();
  assert.equal(BigInt(opened.lamports), initial);
  const voted = await watchChange(NODE, "credentials", T);
  const mine = await enrolledAndVoted(v);
  await voted();
  let receipt;
  const beforeFaucet = (await ask("/credentials")).faucet;
  if (must) assert.ok(beforeFaucet?.lamports != null, "DEMO_ONLY=credential requires a live credential faucet");
  if (beforeFaucet?.lamports != null) {
    await mine.getByRole("button", { name: "The faucet", exact: true }).click();
    const credited = await observeClaim(page, NODE, beforeFaucet, T, { holder, localLight });
    const faucet = panel("The faucet, once a day for each credential");
    const text = await v.said(faucet, "Claim for my account", /^The faucet reports sending /);
    receipt = await credited();
    assert.ok(opened.signature && receipt.signature !== opened.signature, "reused the account opening grant");
    assert.ok(text.startsWith("The faucet reports sending " + sol(BigInt(beforeFaucet.lamports)) + " to " + base58(holder).slice(0, 8) + "…"));
    assert.equal(await faucet.locator('button[aria-label^="Copy the tag:"]').getAttribute("title"), receipt.tag);
    assert.equal(BigInt(receipt.balance), initial + BigInt(beforeFaucet.lamports));
    t.diagnostic("Daily claim window " + receipt.window + ", inbox " + receipt.index + ", settled batch " + receipt.seq + ", holder " + receipt.balance + " lamports");
  }
  // The node may fail to say how the issuer stands, for as long as it takes in a batch. What came of the visitor's act stays on the page.
  const last = page.locator("main .outcome[data-is=done]").last(), told = await last.innerText();
  let failed = 0;
  await page.route(NODE + "/credentials", r => { failed++; return r.fulfill({ status: 400, contentType: "application/json", headers: { "access-control-allow-origin": "*" }, body: '{"error":"it does not have the state of this ledger yet: ask again"}' }); });
  const refresh = page.getByRole("button", { name: "Refresh issuer", exact: true });
  const action = page.getByRole("button", { name: receipt ? "Claim for my account" : "Vote for this", exact: true }).first();
  await until("the page reads the issuer again", () => failed > 0, 90_000);
  // On a quiet ledger only the periodic read is automatic. Ask again
  // through the same page, with the issuer still unavailable.
  while (failed < 10) {
    const n = failed;
    await refresh.click();
    await until("the issuer was asked again", () => failed > n, 10_000);
  }
  await sleep(1_000);
  assert.equal(await action.isDisabled(), true, "a stale issuer enabled another submission");
  assert.equal(await last.innerText({ timeout: 2_000 }).catch(() => "(gone)"), told, "a reading that failed took away what came of the act");
  // The in-flight retry or the next periodic read can restore the form
  // before a manual refresh can be clicked. Observe the real issuer reply.
  const current = page.waitForResponse(r => r.url() === NODE + "/credentials" && r.request().method() === "GET" && r.ok(), { timeout: 90_000 });
  await page.unroute(NODE + "/credentials");
  await current;
  await until("the issuer is current again", () => action.isEnabled(), 90_000);
  assert.equal(await last.innerText(), told);
  if (!receipt) return v.end();
  const submitted = claims;
  assert.ok(submitted > 0);
  let reopened = v;
  if (profile) {
    await v.end();
    await v.context.close();
    reopened = await visitor("reopened", { profile });
    reopened.context.on("request", countClaim);
    await reopened.go("apps/credentials");
  } else await page.reload();
  await reopened.panel("Your credential").getByText(/in the issuer's list of day \d+, one of \d+/).waitFor(batch);
  await reopened.panel("What a venue would get").getByText("proved to be from 18 to 150, and not shown").waitFor(batch);
  await reopened.go("you");
  await until("the credited wallet reopens", () => reopened.holds(BigInt(receipt.balance)));
  assert.equal(await address(reopened.page), holder);
  const now = (await ask("/credentials")).faucet;
  assert.deepEqual([now.window, now.acted], [receipt.window, beforeFaucet.acted + 1]);
  assert.equal(claims, submitted, "reopening the wallet resubmitted a claim");
  t.diagnostic("Daily claim survived " + (profile ? "Chromium restart" : "reload") + " with " + submitted + " submission(s) and no resubmission");
  await reopened.end();
});

row("link: SOL sent by a link, taken by a browser that has nothing, seen on its accounts page, and sent to Solana", async (t, visitor) => {
  const a = await visitor("sender"), b = await visitor("receiver");
  await a.account();
  await a.go("you/pay");
  const amount = "0.005";
  await a.page.getByLabel("Amount").first().fill(amount);
  await a.page.getByRole("button", { name: "Make the link", exact: true }).click();
  await a.page.getByText("Your link is ready").waitFor(batch);
  await a.page.getByRole("button", { name: "Copy the link", exact: true }).first().click();
  const link = await until("the link is copied", () => a.page.evaluate(() => window.__copied), 10_000);
  assert.match(link, /#\/take\//);
  // Every title that the page shows while the link is looked up and taken.
  await b.page.addInitScript(() => { window.__titles = []; new MutationObserver(() => { const h = document.querySelector("main h1")?.textContent; if (h && window.__titles.at(-1) !== h) window.__titles.push(h); }).observe(document, { subtree: true, childList: true, characterData: true }); });
  await b.page.goto(SITE + "/" + link.slice(link.indexOf("#")));
  await b.page.getByRole("heading", { level: 1, name: `Somebody sent you ${amount} SOL` }).waitFor();
  await b.page.getByRole("button", { name: `Take ${amount} SOL`, exact: true }).click();
  await b.page.getByRole("heading", { level: 1, name: `You received ${amount} SOL` }).waitFor(batch);
  assert.deepEqual((await b.page.evaluate(() => window.__titles)).filter(h => /empty|Nothing|cannot/.test(h)), [], "a link that holds SOL is never called empty on the way");
  await b.go("you");
  await until("receiver holds the link amount", () => b.holds(5_000_000n));
  const sent = 2_000_000n;
  await withdrawToSolana(t, b, sent);
  await b.go("you");
  await until("receiver keeps the rest after the withdrawal and fee", () => b.holds(5_000_000n - sent - 5_000n));
  await a.end(); await b.end();
});

async function withdrawToSolana(t, v, amount) {
  const { page } = v, { solana } = await v.addresses(), had = BigInt(await lamportsOnSolana(solana));
  await v.go("you/pay");
  await page.getByRole("button", { name: "Withdraw", exact: true }).first().click();
  await page.getByLabel("Amount").first().fill(solAmount(amount));
  await page.getByLabel("Solana address").first().fill(solana);
  await page.locator("main .go button", { hasText: "Withdraw" }).first().click();
  const paid = await until("Solana has what was withdrawn", async () => {
    await v.noFailure();
    const now = BigInt(await lamportsOnSolana(solana));
    return now - had === amount && now;
  });
  await v.settled("Sent to Solana");
  t.diagnostic(`${v.who} withdrew ${paid - had} lamports to ${solana} on Solana (${had} to ${paid})`);
}

row("withdraw: SOL from the public account to an address on Solana", async (t, visitor) => {
  const v = await visitor("owner");
  await v.account();
  await withdrawToSolana(t, v, 10_000_000n);
  await v.end();
});

const handleField = at => at.locator("input:not([type=checkbox])").first();
/** The visitor `v`, who has an account, registers `name`: a wait until its batch is settled. */
async function takesName(v, name) {
  await v.go("apps/names");
  const own = v.panel("Take a name"), register = own.getByRole("button", { name: "Register @" + name, exact: true });
  await handleField(own).fill(name);
  const names = await ask("/names"), state = await ask("/state");
  assert.ok(names.v2, "directoryV2 l1_proof requires live v2 directory setup");
  const policy = state.venueProofs?.find(p => p.venue === "directoryV2" && p.address === names.key_hex);
  assert.equal(policy?.proofMode, "l1_proof", "directoryV2 must settle under l1_proof");
  const settled = await watchChange(NODE, "directoryV2", T);
  await until("the page can register @" + name, () => register.isEnabled());
  const price = sol(BigInt(names.v2.lease.lamports));
  const panel = v.panel("Your name");
  let posts = 0;
  const posted = r => { if (r.method() === "POST" && new URL(r.url()).pathname.endsWith("/names/v2/submit")) posts++; };
  v.page.on("request", posted);
  try {
    await register.click();
    const seq = await until(v.who + ": paid lease for @" + name, async () => {
      await v.noFailure();
      if (await panel.isVisible()) return panel.evaluate(paidName, { handle: name, price });
    });
    assert.equal(posts, 1, "the checked lease must come from one registration request");
    return () => settled(BigInt(seq));
  } finally { v.page.off("request", posted); }
}

row("name: a name is taken, and somebody with no wallet finds its account by it", async (t, visitor) => {
  const forced = only?.includes("name");
  if (!net.names) {
    if (forced) assert.fail("this network has no names");
    return t.skip("this network has no names");
  }
  if (!await supports("directoryV2")) {
    if (forced) assert.fail("no L1 proof for wallet name registration (expected directoryV2 l1_proof)");
    return t.skip("no L1 proof for wallet name registration");
  }
  const a = await visitor("owner"), c = await visitor("reader"), name = "gate" + Date.now().toString(36);
  await a.account();
  const settled = await takesName(a, name);
  await settled();
  const { solana } = await a.addresses();
  assert.match(solana, /^[1-9A-HJ-NP-Za-km-z]{32,44}$/);
  await c.go("apps/names");
  const lookup = c.panel("Look somebody up");
  await handleField(lookup).fill("@" + name);
  const started = Date.now();
  await lookup.getByRole("button", { name: "Look it up", exact: true }).click();
  // A message that nobody owns @name also contains its text. Require
  // the exact handle and the owner's full Solana address on the same card.
  const card = lookup.locator(".somebody").filter({ has: c.page.getByText("@" + name, { exact: true }) });
  await until("checked address for @" + name, async () => {
    await c.noFailure();
    return card.locator(`button[title="${solana}"]`).isVisible();
  });
  t.diagnostic("Independent verified lookup took " + (Date.now() - started) + " ms");
  await a.end(); await c.end();
});

row("tree: a delegated name pays Alice once and a fresh browser checks its receipt after revocation", async (t, visitor) => {
  const proved = net.names && await supports("directoryV2");
  if (!proved && !only?.includes("tree")) return t.skip("this network has no proved directory");
  assert.ok(proved, "tree requires directoryV2 with an L1 proof");
  const { execution } = await ask("/manifest");
  const org = await visitor("org"), team = await visitor("team"), alice = await visitor("alice"), payer = await visitor("payer"), all = [org, team, alice, payer];
  await Promise.all(all.map(v => v.account()));
  const handle = "org" + Date.now().toString(36);
  // A certified write can be visible while its proof is still pending. Do not
  // start the next edit against a directory waiting to settle. Bound the L1
  // proof separately from the form (one edit can outlast the whole UI wait).
  let lastProof;
  const settleEdit = async (before, action, pressed, added = 0) => {
    const accepted = Date.now();
    const after = await until(action + " in the certified directory", async () => {
      const now = await ask("/names");
      return now.v2.dirStateCommit !== before.v2.dirStateCommit && BigInt(now.account.seq) > BigInt(before.account.seq) && now;
    });
    assert.equal(Number(after.v2.count), Number(before.v2.count) + added);
    assert.match(after.account.commitment_hex, /^(?!0{64}$)[0-9a-f]{64}$/);
    assert.equal(after.key_hex, before.key_hex);
    assert.equal(after.account.key_hex, after.key_hex);
    assert.notEqual(after.account.commitment_hex, before.account.commitment_hex);
    assert.ok(after.v2.dirStateCommit);
    assert.ok(directoryProof(await ask("/state"), after.key_hex, "directoryV2"));
    const seq = BigInt(after.account.seq);
    await waitForProof(NODE, seq, execution, Number(env.DEMO_PATIENCE_MS ?? 600_000));
    const settled = Date.now();
    t.diagnostic(`${action}, batch ${seq}: click to UI ${accepted - pressed} ms, UI to proof ${settled - accepted} ms`
      + (lastProof ? `, prior proof to UI ${accepted - lastProof} ms` : ""));
    lastProof = settled;
    return seq;
  };
  /** Register `name`, and what the page then calls it. */
  const register = async (v, name, shown) => {
    await v.go("apps/names");
    const own = v.panel("Take a name");
    await handleField(own).fill(name);
    const before = await ask("/names"), pressed = Date.now();
    await own.getByRole("button", { name: /^Register / }).click();
    const line = v.panel("Your name").locator(".rows strong").filter({ hasText: shown }).first();
    const check = own.getByRole("button", { name: "Check registration for @" + name, exact: true });
    const pending = await until(v.who + " registered " + name, async () => {
      await v.noFailure();
      if (await line.isVisible()) return "registered";
      if (v === org && await check.isVisible()) return "unconfirmed";
    });
    // A pending lease can already be paid. Check the original only, after
    // its proof, and require the same visible name as in the direct case.
    const writes = [];
    const submitted = r => {
      if (r.method() === "POST" && new URL(r.url()).pathname.endsWith("/submit")) writes.push(r.url());
    };
    v.context.on("request", submitted);
    try {
      const seq = await settleEdit(before, v.who + " " + pending + " " + name, pressed, 1);
      if (pending === "unconfirmed" && !await line.isVisible()) {
        await check.click();
        t.diagnostic("checked the original lease after settlement");
      }
      await line.waitFor(batch);
      assert.deepEqual(writes, [], "checking a registration submitted another request");
      if (v === org) {
        const bill = v.panel("Your name").getByText(/Lease payment of .* in batch [0-9]+\./);
        await bill.waitFor();
        t.diagnostic((await bill.innerText()) + " Directory checked at batch " + seq);
      }
    } finally { v.context.off("request", submitted); }
    return (await line.innerText()).slice(1);
  };
  const [teamAt, aliceAt] = [await register(team, "team/hq", /^@[0-9a-f]{64}\/team\/hq$/), await register(alice, "me/alice", /^@[0-9a-f]{64}\/me\/alice$/)];
  await register(org, handle, "@" + handle);
  const manage = async (v, at) => {
    const own = v.panel("Your name");
    if (!await own.getByRole("button", { name: "Close @" + at, exact: true }).count())
      await own.getByRole("button", { name: "Manage @" + at, exact: true }).click();
    return v.panel("Names under @" + at);
  };
  /** `v`, who has `at`, gives the name `below` to the owner path `to`. */
  const give = async (v, at, below, to, delegate) => {
    const names = await manage(v, at);
    await names.getByLabel("Name below", { exact: true }).fill(below);
    await names.getByLabel(/^Owner path/).fill("@" + to);
    // Reaching Alice through the team requires permission for a second hop.
    await names.getByRole("checkbox", { name: "Names below" }).setChecked(delegate);
    // Refreshing the record re-creates its form. Check the visible outcome on the new form.
    const before = await ask("/names"), pressed = Date.now();
    await names.getByRole("button", { name: "Add the name", exact: true }).click();
    const outcome = names.locator('.outcome[data-is="done"]').filter({ hasText: "is there once the batch settles" });
    await until(v.who + " added " + below, async () => { await v.noFailure(); return outcome.isVisible(); });
    assert.equal(await outcome.innerText(), `@${at}/${below} is there once the batch settles.`);
    await names.locator(".rows strong").filter({ hasText: "/" + below }).waitFor(batch);
    await settleEdit(before, v.who + " delegated " + below, pressed);
  };
  await give(org, handle, "team", teamAt, true);
  // The team has waited through several proofs. Reopen its saved wallet.
  await team.page.reload();
  await give(team, teamAt, "alice", aliceAt, false);

  const { solana } = await alice.addresses(), path = `@${handle}/team/alice`, amount = 10_000_000n;
  const pay = async () => {
    await payer.go("you/pay");
    await payer.page.reload();
    await payer.page.getByRole("button", { name: "Withdraw", exact: true }).first().click();
    await payer.page.getByLabel("Amount").first().fill("0.01");
    await payer.page.getByLabel("Solana address").first().fill(path);
    await payer.page.getByRole("button", { name: "Look it up", exact: true }).first().click();
  };
  const had = await lamportsOnSolana(solana), asked = [];
  payer.page.on("request", r => { if (r.url().includes("/names")) asked.push(new URL(r.url()).pathname + " " + (r.postDataBuffer()?.length ?? 0)); });
  await pay();
  await payer.page.locator(`button[title="${solana}"]`).first().waitFor();
  assert.ok(!asked.some(a => a.includes("/ask")), "the way down a path is not asked of the node: " + asked);
  await payer.page.locator("main .go button", { hasText: "Withdraw" }).first().click();
  await until("alice has what was sent to " + path, async () => { await payer.noFailure(); return BigInt(await lamportsOnSolana(solana) - had) === amount; });

  t.diagnostic(`${path} paid ${amount} lamports to ${solana} on Solana`);

  // Keep the exact download. Its batch is the lookup's, before the withdrawal.
  await payer.go("network/receipts");
  await payer.panel("Your receipts").getByRole("button", { name: "Check", exact: true }).first().click();
  await payer.page.locator(".receipt").getByText(path, { exact: true }).waitFor(batch);
  await payer.page.locator('.receipt[data-settled="solana"], .receipt[data-settled="vault"]').waitFor(batch);
  const [file] = await Promise.all([payer.page.waitForEvent("download"), payer.panel("Your receipts").getByRole("button", { name: "Save file", exact: true }).first().click()]);
  const bytes = readFileSync(await file.path()), seq = bytes.readBigUInt64LE(40), { header_hex } = await ask("/light/batch/" + seq);
  assert.match(file.suggestedFilename(), /\.receipt$/);
  await waitForProof(NODE, seq, execution, T);

  const compare = async (v, result) => {
    const checked = v.panel("Check a receipt");
    await checked.getByRole("button", { name: "Look up now", exact: true }).click();
    const answer = checked.locator(`[data-comparison="${result}"]`);
    await until(v.who + " compares the directory with the receipt", async () => { await v.noFailure(); return answer.isVisible(); });
    return answer;
  };
  const same = await compare(payer, "same");
  await same.locator(`button[title="${solana}"]`).waitFor();
  assert.equal(await same.getAttribute("data-mounts"), "checked");
  t.diagnostic("before removal the destination and both delegations match");

  // The organization takes the team out, and Alice is gone from under it too.
  // The organization's clerk can lock while the other visitors act. A hash
  // change alone would leave that same clerk and editor on the page.
  await org.page.reload();
  const names = await manage(org, handle), before = await ask("/names"), pressed = Date.now();
  await names.getByRole("button", { name: "Remove", exact: true }).click();
  await until("team removed from the organization", async () => {
    await org.noFailure();
    return names.getByText("Nobody has a name under this one.").isVisible();
  });
  const revoked = await settleEdit(before, "org removed team", pressed);
  assert.ok(revoked > seq);
  const absent = `@${handle} has nobody at “team”.`;
  await pay();
  await payer.page.getByText(absent, { exact: true }).waitFor();
  assert.equal(await lamportsOnSolana(solana) - had, Number(amount), "nothing more was sent");
  t.diagnostic(`lookup batch ${seq} and later directory batch ${revoked} settled by proof, ${absent}`);

  // No payer profile, wallet, or saved lookups. Only the exported bytes cross over.
  const engine = await chromium.launch();
  t.after(() => engine.close());
  const reader = await visitor("reader", { engine });
  const queries = [];
  reader.context.on("request", r => { if (r.url().includes("/names/v2/")) queries.push(new URL(r.url()).pathname); });
  await reader.go("network/receipts");
  await reader.panel("Your receipts").getByText("Pay or write to an agent by name to keep a receipt here.").waitFor();
  assert.equal(await reader.page.evaluate(() => localStorage.getItem("solana2-cipherclerk/2/vault")), null);
  const verify = reader.panel("Check a receipt");
  await verify.getByLabel("Receipt file").setInputFiles({ name: file.suggestedFilename(), mimeType: "application/octet-stream", buffer: bytes });
  const historical = verify.locator('.receipt[data-settled="solana"], .receipt[data-settled="vault"]');
  await historical.getByText(path, { exact: true }).waitFor(batch);
  await historical.locator(`a[href="#/network/batch/${seq}"]`).waitFor();
  const owner = aliceAt.split("/")[0];
  await historical.locator(`button[title="${owner}"]`).waitFor();
  await historical.locator(`button[title="${solana}"]`).waitFor();
  t.diagnostic(`fresh browser verified ${bytes.length} bytes from batch ${seq}, owner ${owner}, settlement ${await historical.getAttribute("data-settled")}`);
  await historical.getByText("Checked delegations", { exact: true }).click();
  for (const child of [teamAt, aliceAt]) await historical.locator(`button[title="@${child}"]`).waitFor();
  assert.deepEqual(queries, [], "checking the historical file queried the current directory");
  const lost = await compare(reader, "lost");
  await lost.getByText(absent, { exact: true }).waitFor();
  const current = BigInt((await lost.locator('a[href^="#/network/batch/"]').getAttribute("href")).split("/").at(-1));
  assert.ok(current >= revoked && current > seq);
  assert.ok(queries.some(p => p.endsWith("/names/v2/snapshot")), "the reader must fetch a new snapshot");
  await historical.locator(`button[title="${solana}"]`).waitFor();
  assert.equal(await lost.locator(`button[title="${solana}"]`).count(), 0);
  t.diagnostic(`fresh lookup after batch ${current} showed no team, while the receipt still shows Alice`);
  await reader.end();

  if (env.CHECK_NAME_RECEIPT) {
    const at = mkdtempSync(join(tmpdir(), "receipt-")), header = join(at, "header"), receipt = join(at, "receipt"), check = () => execFileSync(env.CHECK_NAME_RECEIPT, [header, receipt], { encoding: "utf8", env: {}, stdio: "pipe" });
    try {
      writeFileSync(header, header_hex); writeFileSync(receipt, bytes);
      const checked = check();
      assert.match(checked, new RegExp(`^name +${path}$`, "m"));
      assert.match(checked, new RegExp(`^owner +${owner}$`, "m"));
      assert.match(checked, new RegExp(`^batch +${seq}$`, "m"));
      writeFileSync(header, (await ask("/light/batch/" + (seq - 1n))).header_hex);
      assert.throws(check, /another batch/);
      writeFileSync(header, (await ask("/light/batch/" + revoked)).header_hex);
      assert.throws(check, /another batch/);
      t.diagnostic("check-name-receipt verified the same path, owner and batch and refused both earlier and later headers");
    } finally { rmSync(at, { recursive: true, force: true }); }
  } else t.diagnostic("CHECK_NAME_RECEIPT names no program: the page alone checked the receipt");

  for (const v of all) await v.end();
});

row("citizen: one browser takes a name, gets a credential and votes, and Solana has the proofs of all of it", async (t, visitor) => {
  const must = only?.includes("citizen");
  const lacks = !net.names || !await supports("directoryV2") ? "names" : !net.credentials || !await supports("credentials") ? "credentials" : undefined;
  if (lacks && !must) return t.skip("this network proves no " + lacks);
  assert.equal(lacks, undefined, "this network proves no " + lacks);
  const v = await visitor("citizen"), name = "voter" + Date.now().toString(36);
  await v.account();
  await (await takesName(v, name))();
  const voted = await watchChange(NODE, "credentials", T);
  await enrolledAndVoted(v);
  await voted();
  // The name is still the visitor's, on the network where they voted.
  await v.go("apps/names");
  await v.panel("Your name").getByText("@" + name).first().waitFor();
  await v.end();
});

row("agent: a letter to an agent that nobody has the key of, its inbox closed, and its episode run", async (t, visitor) => {
  if (!net.agents) return t.skip("this network has no agents");
  const state0 = await ask("/state");
  const agents = state0?.agents ?? await ask("/agents");
  const funded = agents.filter(a => BigInt(a.treasury) > BigInt(a.reserve));
  const isProofNet = state0?.l1Proved === true || net.settledBy === "proof";
  let agent;
  if (isProofNet) {
    // On a proof-settled network advertising agents=true, a missing or lost L1 proof policy must fail, never skip.
    const grantReflex = funded.filter(a => a.mind?.is === "reflex" && a.mind.rules?.some(r => r.tag === "1" && r.odds === 256));
    assert.ok(grantReflex.length > 0, "this proof network advertises agents=true but has no funded reflex grant agent");
    agent = grantReflex.find(a => agentProof(state0, a.address));
    assert.ok(agent, "funded reflex agent lost its l1_proof policy in /state venueProofs");
  } else {
    agent = funded.find(a => a.mind?.is === "brain" && a.mind.name === "letters");
    if (!agent) return t.skip("this network has no funded agent that reads letters");
  }
  const isProvedReflex = agent.mind?.is === "reflex";
  const v = await visitor("writer"), { page, panel } = v, now = async () => (await ask("/agents")).find(a => a.address === agent.address);
  await v.account();
  await v.go("apps");
  await page.locator(`.object-list a[href="#/apps/agent/${base58(agent.address)}"]`).click();
  await panel("Spending limits").waitFor();
  if (isProvedReflex) await page.locator('[data-agent-settlement="l1_proof"]').waitFor(batch);
  await panel("Write a letter").getByRole("button", { name: "Ask for a little", exact: true }).click();
  await v.said(panel("Write a letter"), /^Send for /, /Your letter waits for the next episode/);
  // Others write to it at the same time, and may close its inbox or run its episode first. The row is about this letter, which goes by its sender.
  const has = (letters, from) => (letters ?? []).some(l => l.from === from), known = new Set([...agent.inbox, ...(agent.cut?.letters ?? []), ...(agent.last?.letters ?? [])].map(l => l.from));
  await v.go("you");
  const me = await until("the writer's second account", async () => {
    const at = await page.locator("main a", { hasText: /^History$/ }).last().getAttribute("href").catch(() => undefined), a = await now();
    return at && [...a.inbox, ...(a.cut?.letters ?? []), ...(a.last?.letters ?? [])].map(l => l.from).find(f => !known.has(f) && at.endsWith("/" + base58(f)));
  });
  await v.go("apps/agent/" + base58(agent.address));
  const close = page.getByRole("button", { name: "Cut off the letters", exact: true }), run = page.getByRole("button", { name: /^Run the episode/ });
  const press = b => b.click({ timeout: 2_000 }).catch(() => undefined);
  const after = await until("the episode with the letter ran", async () => {
    const a = await now();
    if (has(a.last?.letters, me)) return a;
    // The page is a moment behind the node, and what somebody has done meanwhile is refused.
    const step = a.next === "cut" ? close : a.next === "crank" ? run : undefined;
    if (!step || !await step.isEnabled({ timeout: 500 }).catch(() => false)) return;
    await press(step);
    await until("the agent goes on", async () => { const b = await now(); return b.next !== a.next || b.episodes !== a.episodes; });
  });
  assert.ok(BigInt(after.treasury) >= BigInt(after.reserve), "the episode left the reserve");
  if (after.mind?.is === "brain") assert.ok(after.last.proof_bytes > 0, "the episode has a proof");
  else assert.ok(agentProof(await ask("/state"), agent.address), "the reflex agent lost its L1 proof policy");
  await page.locator(`section[aria-label="Episode ${after.episodes}"]`).waitFor(batch);
  // What the agent granted waits for its recipient, who takes it from the same page.
  const mine = after.dues.filter(d => d.way === "here" && d.to === me);
  assert.equal(mine.length, 1, "the agent granted the small request");
  const owed = panel("Payments to collect"), holds = async () => BigInt((await ask("/light/account/" + mine[0].to)).lamports), had = await holds();
  const find = owed.getByRole("button", { name: "Find my payments", exact: true }), take = owed.getByRole("button", { name: /^Collect / });
  await find.or(take).first().waitFor(batch);
  if (await find.count()) await find.click();
  await take.click();
  await until("the recipient has the payment", async () => await holds() === had + BigInt(mine[0].lamports));
  await until("the agent owes it no more", async () => !(await now()).dues.some(d => d.to === mine[0].to));
  await v.end();
});

row("passkey: an account that a passkey opens, again after a reload, and by the same passkey in a browser that forgot it", async (t, visitor) => {
  const at = new URL(SITE);
  // A passkey belongs to a name. At a bare address the page offers none.
  if (/^[\d.]+$/.test(at.hostname)) {
    const n = await visitor("at-an-address");
    await n.go("you");
    await n.page.getByRole("button", { name: "Open an account here", exact: true }).waitFor();
    assert.equal(await n.page.getByRole("button", { name: /passkey/ }).count(), 0, "no passkey is offered at a bare address");
    await n.end();
    if (at.hostname !== "127.0.0.1") return t.skip("this site has no name");
    at.hostname = "localhost";
  }
  const v = await visitor("holder"), { page } = v, site = at.href.replace(/\/$/, ""), dev = await v.context.newCDPSession(page);
  await dev.send("WebAuthn.enable");
  await dev.send("WebAuthn.addVirtualAuthenticator", { options: { protocol: "ctap2", ctap2Version: "ctap2_1", transport: "internal", hasResidentKey: true, hasUserVerification: true, isUserVerified: true, hasPrf: true, automaticPresenceSimulation: true } });
  const own = page.getByRole("heading", { name: "On Solana", exact: true }).locator("xpath=following-sibling::dl[1]").locator("button[title]").first(), address = () => own.getAttribute("title");
  await page.goto(site + "/#/you");
  await page.getByRole("button", { name: "Open an account with a passkey", exact: true }).click();
  await page.locator("dt", { hasText: /^Public account$/ }).waitFor(batch);
  const first = await address();
  await page.reload();
  const again = page.getByRole("region", { name: "Reopen your account", exact: true });
  await again.getByRole("button", { name: "Open my account", exact: true }).waitFor();
  assert.doesNotMatch(await again.innerText(), /new account|test notes|Open an account here/i, "whoever comes back is not offered a new account in its place");
  await again.getByRole("button", { name: "Open my account", exact: true }).click();
  await page.locator("dt", { hasText: /^Public account$/ }).waitFor(batch);
  assert.equal(await address(), first, "the same account");
  await page.evaluate(() => { for (const k of Object.keys(localStorage)) if (k !== "solana2/node") localStorage.removeItem(k); });
  await page.reload();
  await page.getByRole("button", { name: "I have a passkey here", exact: true }).click();
  await page.locator("dt", { hasText: /^Public account$/ }).waitFor(batch);
  assert.equal(await address(), first, "the passkey alone finds the account again");
  await v.end();
});

row("request: one visitor asks for SOL by a link, another pays it from a Solana wallet, and the first has it", async (t, visitor) => {
  const key = solanaKey();
  await airdrop(key.address, 1_000_000_000);
  const a = await visitor("asker"), b = await visitor("payer", { key });
  const initial = await a.account();
  await a.go("you/pay");
  await a.page.getByRole("button", { name: "Request", exact: true }).first().click();
  await a.page.getByLabel("Amount, if you want to set one").fill("0.02");
  // Its address is given out once Solana has settled the batch that made the account.
  await a.page.getByRole("button", { name: "Copy the link", exact: true }).first().click(batch);
  const link = await until("the request is copied", () => a.page.evaluate(() => window.__copied), 10_000);
  assert.match(link, /#\/ask\/[1-9A-HJ-NP-Za-km-z]{32,44}\/0\.02\//);
  await b.page.goto(SITE + "/" + link.slice(link.indexOf("#")));
  await b.page.getByRole("heading", { level: 1, name: /^Pay 0\.02 SOL to / }).waitFor();
  await b.page.getByRole("button", { name: "Connect Stand-in", exact: true }).click();
  await b.page.getByRole("button", { name: "Pay 0.02 SOL", exact: true }).click();
  await b.page.getByRole("heading", { level: 1, name: "You paid 0.02 SOL" }).waitFor(batch);
  await a.go("you");
  await until("asker received the requested amount", () => a.holds(initial + 20_000_000n));
  await a.end(); await b.end();
});

row("spl_crossing: Solana SPL deposit, token link between two accounts and proof vault payout", async (t, visitor) => {
  if (!spl) return t.skip("run DEMO_ONLY=spl_crossing on a fresh localnet with its V3 custody verifier");
  const { issue } = await import("./spl-issuance.mjs");
  const { custodyPoint, tokenReceipt, signedAction } = await import("./settled-action.mjs");
  const a = await visitor("sender"), b = await visitor("receiver");
  t.diagnostic(JSON.stringify({ time: new Date().toISOString(), site: SITE, rpc: net.rpc, vault: base58(net.vault), room: net.l1Proofs.room, mint: spl.address, chromium: browser.version() }));
  console.log("Opening the sender wallet", new Date().toISOString());
  await a.account();
  console.log("Opening grant received", new Date().toISOString());
  const { solana } = await a.addresses();
  await airdrop(solana, 1_000_000_000);
  const token = await issue(net, spl, solana, 1_000_000n);
  console.log("SPL issuance", token.issuance, "mint", spl.address, "ATA", token.ata);
  const panel = v => v.panel("SPL tokens");
  const held = (v, value) => until(v.who + " holds " + value + " SPL", async () => {
    await v.noFailure();
    return await panel(v).getByText(value + " SPL", { exact: true }).isVisible();
  });
  const press = (v, name) => panel(v).getByRole("button", { name, exact: true }).click(batch);
  await a.go("you/move");
  await held(a, "0");
  console.log("SPL deposit form visible");
  await panel(a).getByLabel("Token amount").fill("0.700001");
  await press(a, "Deposit tokens");
  await held(a, "0.700001");
  console.log("SPL credited on Solana²", (await ask("/state")).batches);
  await waitForSettlement(NODE, (await ask("/state")).batches, T);
  assert.equal(await token.balance(), 299_999n);
  const deposit = await token.deposited(700_001n);
  t.diagnostic(JSON.stringify({ ...deposit, owner: solana, ata: token.ata, issuance: token.issuance, before: "1000000", afterDeposit: "299999" }));
  await panel(a).getByLabel("Token amount").fill("0.300001");
  await press(a, "Make a token link");
  await held(a, "0.4");
  console.log("SPL payment in the link", (await ask("/state")).batches);
  await press(a, "Copy token link");
  const link = await until("token link copied", () => a.page.evaluate(() => window.__copied));
  assert.match(link, /#\/take\//);
  await b.page.goto(SITE + "/" + link.slice(link.indexOf("#")));
  await b.page.getByText("0.300001 SPL · " + spl.address, { exact: true }).waitFor(batch);
  await b.page.getByRole("button", { name: /^Take .*300,001 of asset [0-9]+$/ }).click(batch);
  await b.page.getByRole("heading", { name: /^You received .*300,001 of asset/ }).waitFor(batch);
  const receiver = await b.addresses();
  await airdrop(receiver.solana, 100_000_000);
  await b.go("you/move");
  await held(b, "0.300001");
  console.log("SPL in recipient account", (await ask("/state")).batches);
  assert.equal(await token.balance(), 299_999n);
  const start = (await ask("/state")).batches;
  await waitForSettlement(NODE, start, T);
  const beforeExit = await custodyPoint(ask, net, start);
  await panel(b).getByLabel("Token amount").fill("0.200001");
  await panel(b).getByLabel("Solana recipient").fill(solana);
  const submitted = b.page.waitForResponse(r => {
    if (!r.ok() || !r.url().endsWith("/submit") || r.request().method() !== "POST") return false;
    const act = r.request().postDataJSON();
    return (act.then ?? act).kind === "tokens_out";
  }, batch);
  await press(b, "Withdraw tokens");
  const payment = signedAction(await submitted);
  await held(b, "0.1");
  const end = (await ask("/state")).batches;
  await waitForSettlement(NODE, end, T);
  const afterExit = await custodyPoint(ask, net, end);
  await until("the settled withdrawal reaches the original ATA", async () => { await b.noFailure(); return await token.balance() === 500_000n; });
  const receipt = await token.receipt(200_001n);
  assert.equal(payment.action.mint_hex, spl.publicKey.toString("hex"));
  assert.equal(payment.action.amount, 200_001n);
  assert.equal(payment.action.decimals, 6n);
  assert.equal(base58(payment.action.to_hex), solana);
  const evidence = await tokenReceipt(ask, net, receipt, payment, beforeExit, afterExit);
  const { pathHex, ...claim } = receipt;
  t.diagnostic(JSON.stringify({ ...claim, ...evidence, afterClaim: "500000", delta: "200001", senderL2: "400000", receiverL2: "100000", time: new Date().toISOString() }));
  await a.end(); await b.end();
});

row("forced: a withdrawal that the operators refuse, sealed and posted on Solana, with a stranger's junk beside it", async (t, visitor) => {
  if (!forced) return t.skip("run DEMO_ONLY=forced on a fresh localnet with its custody verifier");
  const { post } = await import("./queue-junk.mjs"), say = (...what) => console.log(new Date().toISOString(), ...what);
  const v = await visitor("ignored"), { page } = v, stranger = solanaKey(), payee = solanaKey().address;
  const initial = await v.account();
  say("account open with", sol(initial));
  const { solana } = await v.addresses();
  await airdrop(solana, 1_000_000_000);
  await airdrop(stranger.address, 1_000_000_000);
  // From here on the operators refuse whatever this visitor sends them.
  const turned = [];
  await page.route(NODE + "/submit*", r => { turned.push(r.request().postData()?.slice(0, 80)); return r.fulfill({ status: 400, contentType: "application/json", body: JSON.stringify({ error: "the operators take nothing of yours" }) }); });
  const amount = 5_000_000n, left = initial - amount - 5_000n;
  await v.go("you/pay");
  await page.getByRole("button", { name: "Withdraw", exact: true }).first().click();
  await page.getByLabel("Amount").first().fill(sol(amount).replace(" SOL", ""));
  await page.getByLabel("Solana address").first().fill(payee);
  await v.said(page.locator("main form"), "Withdraw", /the operators take nothing of yours/);
  assert.ok(turned.length, "the page asked the operators first");
  say("the operators refused it");
  const junk = async what => say("junk", what, await post(net, stranger, Buffer.alloc(2_000, 0xff), what));
  await junk("before");
  await page.locator("#force summary").click();
  await until("the page sees the wallet's SOL on Solana", () => page.getByRole("button", { name: "Send it through Solana", exact: true }).isEnabled());
  const asked = turned.length, before = BigInt((await ask("/state")).batches);
  const outcome = v.said(page.locator("#force"), "Send it through Solana", /The network ran your withdrawal/);
  outcome.catch(() => undefined);
  await until("the stranger posts when the message is on its way", async () => /Posted on Solana/.test(await page.locator("#force").innerText()));
  await junk("after");
  await outcome;
  say("it ran:", await page.locator("#force").innerText());
  assert.equal(turned.length, asked, "nothing of it went to the operators");
  // The page's word against the node's: the batch that has it, the balance after it, and what Solana pays.
  await v.go("you");
  await until("the balance is what is left", () => v.holds(left));
  const at = await until("the batch that pays it", async () => {
    for (let seq = before, end = BigInt((await ask("/state")).batches); seq < end; seq++) if ((await ask("/light/batch/" + seq)).exits.some(x => base58(x.recipient_hex) === payee && x.lamports === String(amount))) return seq;
  }, 60_000);
  say("in batch", at, "balance", sol(left));
  await waitForSettlement(NODE, at + 1n, T);
  await until("Solana paid the address", async () => await lamportsOnSolana(payee) === Number(amount));
  say("Solana paid", payee, sol(amount));
  const q = await ask("/status");
  t.diagnostic(JSON.stringify({ batch: String(at), settled: q.l1_seq, sealed: q.sealed_entries, time: new Date().toISOString() }));
  v.refused.length = 0;
  await v.end();
});

row("crossing: SOL of the wallet's own address on Solana moved in, and moved back out", async (t, visitor) => {
  const v = await visitor("mover"), { page } = v;
  const initial = await v.account();
  const { solana } = await v.addresses();
  await airdrop(solana, 1_000_000_000);
  await v.go("you/crossing");
  // The page lets in what it has seen on Solana, and looks there every few seconds.
  await until("the page sees the SOL on Solana", async () => await v.panel("On Solana").locator("p.amount").innerText().catch(() => "") === "1 SOL");
  await page.getByLabel("Amount").first().fill("0.3");
  const moves = page.locator("main .moves");
  await moves.getByRole("button", { name: "Deposit to Solana²", exact: true }).click();
  const here = v.panel("On Solana²").locator("p.amount");
  await until("the deposit is in the account", async () => { await v.noFailure(); return await here.innerText().catch(() => "") === sol(initial + 300_000_000n); });
  const had = await lamportsOnSolana(solana);
  await page.getByLabel("Amount").first().fill("0.1");
  await moves.getByRole("button", { name: "Withdraw to Solana", exact: true }).click();
  await until("Solana has what was moved back", async () => { await v.noFailure(); return await lamportsOnSolana(solana) - had >= 100_000_000; });
  await until("the account has the rest", async () => await here.innerText() === sol(initial + 199_995_000n));
  await v.end();
});

row("portfolio: fund two issuers and collect independently after restoring both wallets", async (t, visitor) => {
  assert.equal(portfolio, true);
  for (const url of [SITE, NODE, net.rpc]) {
    assert.ok(["127.0.0.1", "localhost", "[::1]"].includes(new URL(url).hostname), "portfolio requires loopback");
  }
  proofNetwork(net, await ask("/manifest"), await ask("/status"));
  const { walkPortfolio } = await import("./portfolio-walk.mjs");
  await walkPortfolio({ t, visitor, ask, until, net, sol, site: SITE, node: NODE,
    settle: async () => waitForSettlement(NODE, (await ask("/state")).batches, T) });
}, { skip: !portfolio });

// This row consumes the first slot of an empty book and makes real withdrawals on localnet.
// Run it alone with DEMO_ONLY=shared_book. The general walk can visit an already active network.
row("shared_book: two makers, one sweep, three withdrawals", async (t, visitor) => {
  if (!only) return t.skip("select shared_book alone on a fresh localnet");
  assert.equal(only.length, 1);
  for (const url of [SITE, NODE, net.rpc]) {
    assert.ok(["127.0.0.1", "localhost", "[::1]"].includes(new URL(url).hostname), "shared_book needs an isolated localnet");
  }
  proofNetwork(net, await ask("/manifest"), await ask("/status"));
  const { walkSharedBook } = await import("./shared-book-check.mjs");
  await walkSharedBook({ t, visitor, ask, until, net, sol, airdrop, lamportsOnSolana, solanaKey, base58,
    settle: async () => waitForSettlement(NODE, (await ask("/state")).batches, T) });
});

row("ladder: a lot bought from the price ladder at the price quoted, and sold back to it", async (t, visitor) => {
  const m0 = net.markets ? await ask("/markets") : undefined, before = m0?.darkLadder;
  if (!before?.backed || before.cursor >= before.totalLots) return t.skip("this network has no price ladder with an open lot");
  if (!venueTakesActs(net.settledBy === "proof", before.proofMode, m0?.venueProofs, before.address, "darkLadder", before.l1Proved)) {
    const v = await visitor("reader"), { page } = v;
    await v.go("markets/dark-ladder/" + base58(before.address));
    await page.getByText(/requires an L1 proof/).first().waitFor();
    assert.equal(
      await page.getByRole("button", { name: /^(Post limit|Tap out|Tap out one|Exit all|Buy base|Sell base|Quote sweep|Buy these lots|Sell these lots|Submit signed action)$/ }).count(),
      0,
      "darkLadder offers no unproved writes",
    );
    await v.end();
    t.diagnostic("darkLadder is readable and offers no unproved writes");
    return t.skip("no L1 proof for darkLadder");
  }
  const v = await visitor("trader");
  const { walkLadder } = await import("./venue-journeys.mjs");
  await walkLadder({ t, v, ask, until, net, node: NODE, timeout: T }, before);
  await v.end();
});

row("liquidity: a share of a venue's liquidity bought with the page's wallet, and held by its account", async (t, visitor) => {
  const m0 = net.markets ? await ask("/markets") : undefined, before = m0?.autopoieticVenues?.[0];
  if (!before) return t.skip("this network has no venue with shares of liquidity");
  if (!venueTakesActs(net.settledBy === "proof", before.proofMode, m0?.venueProofs, before.address, "autopoieticVenue", before.l1Proved)) {
    const v = await visitor("reader"), { page } = v;
    await v.go("markets/autopoietic-venue/" + base58(before.address));
    await page.getByText(/trading LP shares on this venue requires an L1 proof/i).first().waitFor();
    assert.equal(
      await page.getByRole("button", { name: /^(Buy these shares|Exit these shares|Submit signed order)$/ }).count(),
      0,
      "liquidity shares offer no unproved writes",
    );
    await v.end();
    t.diagnostic("liquidity is readable and offers no unproved writes");
    return t.skip("no L1 proof for liquidity shares");
  }
  const v = await visitor("provider");
  const { walkLiquidity } = await import("./venue-journeys.mjs");
  await walkLiquidity({ t, v, ask, until, net, node: NODE, timeout: T }, before);
  await v.end();
});

/** A journey that has a script of its own, which is red by its exit. */
const check = (script, ...args) => new Promise((done, failed) => {
  const out = [], p = spawn(process.execPath, [join(web, "scripts", script), ...args], { cwd: web, env, stdio: ["ignore", "pipe", "pipe"] });
  p.stdout.on("data", d => out.push(d)); p.stderr.on("data", d => out.push(d));
  if (script === "markets-check.mjs" || (script === "studio-check.mjs" && env.DEMO_ONLY === "studio")) p.stdout.pipe(process.stdout);
  p.on("close", code => code === 0 ? done() : failed(new Error(`${script} ${args.join(" ")}:\n` + Buffer.concat(out).toString().split("\n").filter(l => !/^\s+at /.test(l)).slice(-30).join("\n"))));
});
const pictures = (...before) => shots ? [...before, shots] : [], minutes = ["--minutes", String(T / 60_000)];
/** `lacks` says what this network or site has not, and then the row is skipped. */
const script = (name, lacks, run) => test(name, { skip: !runs(name.split(":")[0]), timeout: 4 * T }, async t => {
  const no = await lacks();
  if (no) return asked(t).skip(no);
  try { await run(); }
  catch (e) { afterFailure(t); throw e; }
});
/** The network that the site itself has under `at`. */
const served = async at => (await fetch(SITE + at + "/node/network").then(r => r.json()).catch(() => undefined))?.ok;
const elsewhere = async () => (await served(""))?.vault !== net.vault && "the site does not have this network at /node";

row("private: SOL swapped for the token out of private notes, and what came of it is in the wallet's private balance", async (t, visitor) => {
  if (!net.notes || !net.flow) {
    assert.notEqual(env.DEMO_ONLY, "private", "selected network has no private orders");
    return t.skip("this network has no private orders");
  }
  const state = await ask("/state");
  if (!flowProof(state)) {
    const v = await visitor("reader"), { page } = v;
    await v.go("markets/notes/" + base58(state.of.account));
    await page.getByText(/Private orders are unavailable/).waitFor();
    assert.equal(await page.locator('[aria-label="Order type"], [aria-label="Private order"] .go').count(), 0);
    assert.equal(await page.getByText("Split a private order across prices").count(), 0);
    await v.end();
    assert.notEqual(env.DEMO_ONLY, "private", "the notes account lacks an L1 proof for private orders");
    return t.skip("checked that swap and split are unavailable without an L1 proof");
  }
  await readyNode(SITE, NODE, T, true);
  const v = await visitor("trader"), { page, context } = v;
  await context.addInitScript(openDialogs);
  await v.account();
  await v.go("you/notes");
  const balance = async () => {
    await v.noFailure();
    const notes = await page.locator("ul.notes > li:not([data-spent]) strong").allInnerTexts();
    return { sol: noteTotal(notes, "SOL"), token: noteTotal(notes, "tUSD") };
  };
  await page.getByRole("button", { name: "Add SOL", exact: true }).click();
  await page.getByLabel("Amount").first().fill("0.015");
  await page.getByRole("button", { name: "Add to your private balance" }).click();
  const had = await until("a private SOL note", async () => { const b = await balance(); return b.sol >= 15_000_000n && b; });
  await page.getByRole("link", { name: "Trade with private notes" }).click();
  const trade = v.panel("Private order");
  await trade.getByLabel("Give", { exact: true }).fill(DEMO_BUY_SOL);
  await until("a private order price", async () => { await v.noFailure(); return trade.getByText(/^1 SOL = /).count(); });
  const before = await ask("/state"), swap = observeSwap(context, NODE);
  if (before.of.exit?.legs) await trade.getByLabel("Let a keeper collect for me").check();
  const owner = before.of.exit?.legs ? undefined : observeCollection(context, NODE, T);
  const minimumLine = await trade.locator("dt", { hasText: /^Minimum if filled whole$/ }).locator("xpath=following-sibling::dd[1]").innerText();
  // Nobody else trades here. Said before the proof, one proof is enough.
  await trade.getByRole("group", { name: "When to trade" }).getByRole("button", { name: "Trade now", exact: true }).click();
  await trade.locator(".go").getByRole("button", { name: "Swap", exact: true }).click();
  const dialog = page.locator("dialog main");
  await until("private order review", async () => { await v.noFailure(); return dialog.isVisible(); });
  const minimum = reviewPrivateBuy(await dialog.innerText(), minimumLine, before.of.asset);
  await page.getByRole("button", { name: "Approve", exact: true }).click();
  await until("private order receipt", async () => { await v.noFailure(); return trade.locator(".outcome[data-is=done], .outcome[data-is=unconfirmed]").count(); });
  let response = await swap();
  const firstBody = await swapAnswer(response, NODE, net.vault, T);
  await v.go("you/notes");
  const collect = page.getByRole("button", { name: "Collect payout", exact: true });
  const tradeNow = page.getByRole("button", { name: "Trade now (others may work out your order)", exact: true });
  if (firstBody.ok.waits) {
    const next = await until("private payout, collection, or wait-expired owner choice", async () =>
      (await balance()).token > had.token ? "paid" : await collect.isVisible() ? "collect" : await tradeNow.isVisible() ? "tradeNow" : undefined);
    if (next === "tradeNow") {
      const retrySwap = observeSwap(context, NODE);
      await tradeNow.click();
      await until("smaller-batch privacy review", async () => { await v.noFailure(); return dialog.isVisible(); });
      assert.match(await dialog.innerText(), /others in the batch may work out your order/i);
      await page.getByRole("button", { name: "Approve", exact: true }).click();
      // The wallet proves the order again before it sends it.
      response = await retrySwap(T);
    }
  }
  await until("private payout or collection", async () => (await balance()).token > had.token || await collect.isVisible());
  if (await collect.isVisible()) await collect.click();
  await checkClearing(response, NODE, before, net, T, owner);
  const has = await until("the wallet shows the private payout and SOL change", async () => {
    const b = await balance();
    return b.token > had.token && b.sol < had.sol && b.sol >= had.sol - 5_000_000n && b;
  });
  assert.ok(has.token - had.token >= minimum, "the payout fell below the quoted minimum");
  await v.end();
});

// Select either public venue directly. Only an explicitly requested hall needs a bearer feed.
for (const which of ["hall", "claims"]) {
  rows.add(which);
  test(which + ": one-time orders settle in the L1 proof", { skip: !only?.includes(which), timeout: 4 * T }, async t => {
    const manifest = await ask("/manifest");
    proofNetwork(net, manifest, await ask("/status"));
    assert.ok(net.oneTime);
    t.diagnostic(JSON.stringify({ site: SITE, vault: base58(net.vault), room: manifest.execution.room, chromium: browser.version() }));
    await check("markets-check.mjs", "--node", NODE, "--site", SITE, "--only", which, ...pictures("--shots"));
  });
}

test("markets: the hall, the concentrated pool, the order books and the markets of claims", { skip: !runs("markets"), timeout: 4 * T, concurrency: 4 }, async t => {
  asked(t);
  if (!net.markets) return t.skip("this network has no markets");
  const m = await ask("/markets");
  const venues = [m.clmm?.proofMode === "l1_proof" && "pool", m.books?.some(b => b.proofMode === "l1_proof") && "books",
    m.bearerPartitions?.some(p => p.proofMode === "l1_proof" && p.hall?.proofMode === "l1_proof" &&
      !p.hall.cleared && p.hall.orders.length < p.hall.maxOrders && BigInt(m.slot) + 1n < BigInt(p.hall.closes)) && "hall",
    m.claims?.some(c => c.dealer?.proofMode === "l1_proof") && "claims"].filter(Boolean);
  if (!venues.length) return t.skip("no proof-settled markets on this network");
  // One visitor for each venue, at once, as `markets-check.mjs` has them: a row for each.
  const ends = await Promise.allSettled(venues.map(which => t.test(which, () => check("markets-check.mjs", "--node", NODE, "--site", SITE, "--only", which, ...pictures("--shots")))));
  assert.deepEqual(ends.filter(e => e.status === "rejected").map(e => String(e.reason)), []);
});

script("pages: every page has its heading, fits a desk and a phone, and says nothing on the console", () => undefined, () => check("pages-check.mjs", SITE, shots ?? "", NODE));
script("solana_programs: a visitor deploys a Solana program from the page, and Solana takes the batch by its proof", () => !programs && "run DEMO_ONLY=solana_programs on a fresh localnet with its custody verifier",
  () => check("solana-programs-check.mjs", SITE, env.DEMO_PROGRAM ?? join(web, "../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so"), ...pictures()));
script("bridge: a funding order for each chain and asset, and the least that the way back pays", () => !net.notes && "this network has no notes", () => check("bridge-check.mjs", SITE, NODE));
script("gauge: what shares of a funded venue redeem for, as the node quotes it", async () => !(net.markets && (await ask("/markets")).autopoieticVenues?.some(v => BigInt(v.totalShares) > 0n)) && "this network has no funded venue",
  () => check("lp-check.mjs", SITE, NODE));
script("studio: a piece is minted, checked, one trait of it shown, and given away by a name", async () => {
  const forced = only?.includes("studio");
  const available = net.studio && net.names && await supports("studio") &&
    await supports("studioMove") && await supports("directoryV2");
  if (forced) {
    assert.equal(net.settledBy, "proof", "Studio requires a proof-settled network");
    assert.ok(available, "no L1 proof for Studio and name registration");
    const key = (await ask("/studio")).key_hex, names = await ask("/names");
    assert.equal(key, names.key_hex);
    assert.ok(names.v2, "Studio handover requires a live directory for the recipient’s paid name");
    for (const venue of ["studio", "studioMove", "directoryV2"]) {
      const policies = (await ask("/state")).venueProofs?.filter(p => p.address === key && p.venue === venue);
      assert.equal(policies?.length, 1, venue);
      assert.equal(policies[0].proofMode, "l1_proof", venue);
      assert.equal(policies[0].l1Proved, true, venue);
    }
  }
  return !available && "no L1 proof for minting and wallet name registration";
}, () => check("studio-check.mjs", "--site", SITE, "--node", NODE, ...minutes, ...pictures("--shots")));
script("notes: SOL paid into notes, swapped, sent to Solana, and found again by the recovery code", async () => await elsewhere() || !flowProof(await ask("/state")) && "the notes account lacks an L1 proof for swaps", () => check("notes-check.mjs", "--site", SITE, ...minutes, ...pictures("--shots")));
script("payments: links, requests, withdrawals and a passkey's account, among five visitors", elsewhere, () => check("journey-check.mjs", "--site", SITE, ...minutes, ...pictures("--shots")));
script("keys: no page takes a wallet's key away before its owner has the recovery code", async () => await elsewhere() || !await served("/play") && "the site has no second network at /play", () => check("keys-check.mjs", SITE, ...pictures()));

test("senders: the node reads each request that the pages of treasuries, bounties, agents, verifiers and ledgers below make", { skip: !runs("senders") }, async () => {
  const { prepare } = await import("../src/lib/protocol_actions.ts"), { vaultDescriptor } = await import("../src/lib/ledger_objects.ts");
  const zero = n => "00".repeat(n), addr = "ff".repeat(32), floor = "ab".repeat(50), sig = "77".repeat(64), max = "18446744073709551615";
  const le = x => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(x)); return b.toString("hex"); };
  const admission = { circuit_code_hex: "0001", statement_words: "1 " + max, zolean_cert_hex: "1234" }, treasury = { ...admission, owner_pubkey_hex: addr, floor_hex: floor };
  const descriptor = vaultDescriptor(treasury), target = { address: addr, descriptor, available: "22" }, proof = "01000000ab";
  const leg = { account: addr, commitment: zero(32), lamports: "-5", asset: "0", amount: "0", shown: { Signed: { signer_pubkey_hex: addr, signature_hex: sig } } };
  // Each is framed as its page frames it, with a proof that is none. So the node has to refuse each, and for its proof or for what is not there, and never for how it is written.
  const cases = {
    agile_create: [{ first_hex: zero(256) }], bounty_create: [{ ...admission, terms_hex: zero(214) }], bounty_pay: [{ signature_hex: sig, to_hex: addr, lamports: "20" }, target], treasury_create: [treasury],
    treasury_pay: [{ payouts: JSON.stringify([[addr, "7"], [addr, "5"]]), wires: "0 11", vault_proof_wire_hex: "01" + descriptor.slice(2) + le(1) + le(13) + proof + sig }, target],
    treasury_upgrade: [{ owner_pubkey_hex: addr, next_floor_hex: floor, next_circuit_code_hex: "01", consent_signature_hex: sig }, target],
    across_instances: [{ salt: addr, fee: "5000", legs: JSON.stringify([leg]) }],
    settle_child: [{ child: "3", message_hex: "1234", signatures_hex: JSON.stringify([sig]), arrivals: JSON.stringify([[addr, ""]]), calls: JSON.stringify([{ message_hex: "01", signatures_hex: [sig] }]), batch_hex: zero(60) + proof }],
    settle_below: [{ account: addr, number: "0", entries: "[]", acts: "[]", with: "[]", at: "0", fee: "200000", proof_hex: zero(18) }],
  };
  const shape = /unknown (field|variant)|missing field|invalid (type|value|length)|expected .* at line|EOF while parsing|trailing characters|not JSON|no such (kind|thing)|odd number of digits|not hex/i, wrong = [];
  for (const [kind, [draft, at]] of Object.entries(cases)) {
    const r = prepare(kind, draft, at), a = await fetch(NODE + r.path, { method: "POST", body: r.body, headers: { "content-type": "application/json" } }), v = await a.json().catch(() => ({}));
    if (a.ok || typeof v.error !== "string") wrong.push(`${kind}: a proof that is none was not refused: ${a.status} ${JSON.stringify(v).slice(0, 200)}`);
    else if (shape.test(v.error) || a.status === 404) wrong.push(`${kind}: the node does not read the request: ${a.status} ${v.error.slice(0, 200)}`);
  }
  assert.deepEqual(wrong, []);
});

test("asked: every name in DEMO_ONLY is a row", { skip: !only }, () => assert.deepEqual(only.filter(id => !rows.has(id)), []));
