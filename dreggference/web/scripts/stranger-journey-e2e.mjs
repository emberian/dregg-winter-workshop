// SPDX-License-Identifier: AGPL-3.0-or-later
// Incognito stranger-journey E2E verification gate in real headless Chromium with ZERO extensions.
//
// Opens the built Solana² web app in a completely blank browser context (no Cipherclerk extension,
// no pre-populated localStorage), follows the catalog to individual apps and markets, creates an embedded wallet,
// enrolls a 1-click test credential & votes/claims at live doors, submits a confidential
// FlowCurveOrder when live, sends a letter to the live keyless SovereignAgent when live, and
// asserts zero console errors, zero uncaught page errors, and zero unexpected 4xx/5xx responses.
//
// Usage against a live staged front/node:
//   NODE_PATH=~/tools/playwright/node_modules node dreggference/web/scripts/stranger-journey-e2e.mjs \
//     --site http://127.0.0.1:18847 [--node http://127.0.0.1:18847/node] [--shots DIR]
//
// Self-contained localnet mode (boots `solana-squared localnet up --demo` + `vite preview`):
//   NODE_PATH=~/tools/playwright/node_modules node dreggference/web/scripts/stranger-journey-e2e.mjs \
//     --localnet --bin target/release/solana-squared [--profile samasika] [--execution committee-fast-path] \
//     [--gated-pool] [--program VAULT_SO] [--dist DIR] [--shots DIR]
import assert from "node:assert/strict";
import { checkClearing, clickOutcome as runAction, fundedAccount, localProxy, getJson as fetchJson, observeSwap, readyNode } from "./demo-checks.mjs";
import { base58 } from "../wallet-ext/src/wire.ts";
import { execFileSync } from "node:child_process";
import { mkdir, mkdtemp, readFile, rm } from "node:fs/promises";
import { createRequire } from "node:module";
import { createServer as tcp } from "node:net";
import { homedir, tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { preview } from "vite";

async function loadPlaywright() {
  if (process.env.PLAYWRIGHT) return import(pathToFileURL(process.env.PLAYWRIGHT).href);
  const req = createRequire(import.meta.url);
  for (const candidate of ["playwright", join(homedir(), "tools/playwright/node_modules/playwright")]) {
    try { return req(candidate); } catch {}
  }
  throw new Error("Playwright not found. Set NODE_PATH=~/tools/playwright/node_modules or PLAYWRIGHT=<path/to/playwright/index.mjs>.");
}
const { chromium } = await loadPlaywright();
const webRoot = fileURLToPath(new URL("..", import.meta.url));
const repoRoot = join(webRoot, "../..");

const hasFlag = name => process.argv.includes(name);
const arg = name => {
  const idx = process.argv.indexOf(name);
  return idx >= 0 && idx + 1 < process.argv.length ? process.argv[idx + 1] : undefined;
};

const LOCALNET = hasFlag("--localnet");
const GATED_POOL = hasFlag("--gated-pool");
const REQUIRE_CREDENTIALS = hasFlag("--require-credentials");
const REQUIRE_AGENT = hasFlag("--require-agent");
const REQUIRE_FLOW = hasFlag("--require-flow");
const BIN = arg("--bin") ?? process.env.SOLANA_SQUARED_BIN;
const PROGRAM = arg("--program") ?? process.env.SOLANA_SQUARED_SBF_SO;
const PROFILE = arg("--profile") ?? "samasika";
const EXECUTION = arg("--execution") ?? "committee-fast-path";
const DIST = arg("--dist") ?? join(webRoot, "dist");
const SHOTS = arg("--shots");
const TIMEOUT_MS = Number(arg("--timeout-ms") ?? process.env.STRANGER_E2E_TIMEOUT_MS ?? 300_000);
if (!Number.isFinite(TIMEOUT_MS) || TIMEOUT_MS <= 0) throw new Error("Invalid --timeout-ms");

const began = Date.now();
const step = msg => console.log(((Date.now() - began) / 1000).toFixed(1).padStart(6) + " s  " + msg);

const until = async (what, fn, within = TIMEOUT_MS) => {
  for (const end = Date.now() + within; Date.now() < end; await new Promise(r => setTimeout(r, 150))) {
    const val = await fn();
    if (val) return val;
  }
  throw new Error(`${what}: timed out after ${within / 1000} s`);
};

const freePort = p => new Promise(resolve => {
  const s = tcp();
  s.once("error", () => resolve(false));
  s.listen(p, "127.0.0.1", () => s.close(() => resolve(true)));
});

async function pickPorts(count) {
  for (let base = 23_000 + (process.pid % 250) * 96; ; base = 23_000 + ((base - 23_000 + 96) % 28_000)) {
    const ok = await Promise.all(Array.from({ length: count }, (_, i) => freePort(base + i)));
    if (ok.every(Boolean)) return base;
  }
}

if (hasFlag("--help") || (!LOCALNET && !arg("--site") && !process.env.STAGE_URL && !arg("--node") && !process.env.NODE_URL)) {
  console.error("Usage: node dreggference/web/scripts/stranger-journey-e2e.mjs --site http://127.0.0.1:18847 [--node URL] [--shots DIR]");
  console.error("   or: node dreggference/web/scripts/stranger-journey-e2e.mjs --localnet --bin <path/to/solana-squared> --program <committee.so> [--dist DIR]");
  process.exit(hasFlag("--help") ? 0 : 2);
}

if (SHOTS) await mkdir(SHOTS, { recursive: true });
const tmp = LOCALNET ? await mkdtemp(join(tmpdir(), "solana2-stranger-")) : null;
let localnetDir = null;
let localnetUp = false;
let viteServer = null;
let browser = null;

try {
  let siteUrl = (arg("--site") ?? process.env.STAGE_URL ?? "").replace(/\/+$/, "");
  let nodeUrl = (arg("--node") ?? process.env.NODE_URL ?? "").replace(/\/+$/, "");

  if (LOCALNET) {
    if (!BIN) throw new Error("--localnet requires --bin <path/to/solana-squared> or $SOLANA_SQUARED_BIN");
    localnetDir = join(tmp, "net");
    const basePort = await pickPorts(96);
    const upArgs = [
      "localnet", "up",
      "--dir", localnetDir,
      "--base-port", String(basePort),
      "--provers", "1",
      "--profile", PROFILE,
      "--execution", EXECUTION,
      "--demo",
    ];
    if (GATED_POOL) upArgs.push("--credentials", "--gated-pool");
    if (EXECUTION === "committee-fast-path" && !PROGRAM) {
      throw new Error("Committee localnet requires --program pointing to a compatible committee vault");
    }
    if (PROGRAM) upArgs.push("--program", PROGRAM);
    localnetUp = true;
    const started = execFileSync(BIN, upArgs, { encoding: "utf8", stdio: ["ignore", "pipe", "inherit"], timeout: 360_000 });
    const report = started.split("\n").find(line => line.startsWith("demo-seed "));
    if (!report) throw new Error("localnet up did not complete demo seeding; check the node diagnostics above");
    const seed = JSON.parse(report.slice("demo-seed".length));
    assert.ok(seed.flow_maker.maker_side === "sell_tusd" && seed.flow_maker.window_len > 0, "missing crossing tUSD maker");
    const manifest = await readFile(join(localnetDir, "network.toml"), "utf8");
    const lcMatch = manifest.match(/^light_client_url = "(.*)"/m);
    assert.ok(lcMatch, "localnet network.toml must define light_client_url");
    nodeUrl = lcMatch[1].replace(/\/+$/, "");
    const proof = EXECUTION === "l1-proof";
    nodeUrl = await readyNode("", nodeUrl, TIMEOUT_MS, proof);
    // One prover at base + 74, then the local credential faucet.
    const proxy = proof ? localProxy(nodeUrl, basePort + 75) : undefined;
    viteServer = await preview({
      root: webRoot,
      configFile: join(webRoot, "vite.config.ts"),
      logLevel: "error",
      build: { outDir: DIST },
      preview: { host: "127.0.0.1", port: 0, strictPort: false, proxy },
    });
    siteUrl = `http://127.0.0.1:${viteServer.httpServer.address().port}`;
    if (proof) nodeUrl = siteUrl + "/node";
    step(`localnet --demo ready (${PROFILE}/${EXECUTION}) at ${siteUrl} (node ${nodeUrl})`);
  } else {
    nodeUrl = await readyNode(siteUrl, nodeUrl, TIMEOUT_MS);
    if (!siteUrl) {
      viteServer = await preview({
        root: webRoot,
        configFile: join(webRoot, "vite.config.ts"),
        logLevel: "error",
        build: { outDir: DIST },
        preview: { host: "127.0.0.1", port: 0, strictPort: false },
      });
      siteUrl = `http://127.0.0.1:${viteServer.httpServer.address().port}`;
    }
  }

  // Probe live capabilities advertised by the connected node
  const net = await fetchJson(`${nodeUrl}/network`);
  const initialState = await fetchJson(`${nodeUrl}/state`);
  step(
    `live /network: name=${net.name}, settledBy=${net.settledBy}, credentials=${net.credentials}, agents=${net.agents}, notes=${net.notes}, flow=${Boolean(net.flow)}, markets=${net.markets}, contracts=${net.contracts}`,
  );
  if (REQUIRE_CREDENTIALS) assert.equal(net.credentials, true, "--require-credentials set but /network reports credentials=false");
  if (REQUIRE_AGENT) assert.equal(net.agents, true, "--require-agent set but /network reports agents=false");
  if (REQUIRE_FLOW) assert.ok(net.flow && net.notes && initialState.of, "--require-flow needs a shielded account with private orders");

  // --- Launch strictly blank incognito Chromium context (ZERO extension installed) ---
  browser = await chromium.launch({ headless: true });
  const context = await browser.newContext({ viewport: { width: 1360, height: 920 } });
  context.setDefaultTimeout(TIMEOUT_MS);

  // Point the page at the target node URL while leaving vault/wallet storage completely blank.
  await context.addInitScript(targetNode => {
    if (location.protocol === "http:" || location.protocol === "https:") {
      if (!localStorage.getItem("solana2/node")) localStorage.setItem("solana2/node", targetNode);
    }
  }, nodeUrl);
  await context.addInitScript(() => {
    if (navigator.clipboard) navigator.clipboard.writeText = async t => { window.__copied = t; };
    // The wallet in the page asks in a dialog under a closed shadow root. This script has to read and answer it as the stranger does.
    const attach = Element.prototype.attachShadow;
    Element.prototype.attachShadow = function (o) { return attach.call(this, { ...o, mode: "open" }); };
  });

  const page = await context.newPage();
  const consoleErrors = [];
  const pageErrors = [];
  const httpErrors = [];

  // A page asks its server for the site's networks, and a node at an address of this machine whether it is a relay gateway.
  // A node or a front that is neither says 404, and Chromium writes each such answer to the console as well.
  const probe = url => { try { const path = new URL(url).pathname; return path === "/networks" || path.endsWith("/relays"); } catch { return false; } };
  page.on("console", m => {
    if (m.type() !== "error") return;
    // Any other status of these two is still in httpErrors below.
    if (/^Failed to load resource/.test(m.text()) && probe(m.location().url)) return;
    consoleErrors.push(m.text());
  });
  page.on("pageerror", err => pageErrors.push(String(err)));
  page.on("response", async r => {
    const status = r.status();
    const url = r.url();
    if (status >= 400) {
      const path = new URL(url).pathname;
      if (status === 404 && probe(url)) return;
      const body = await r.text().catch(() => "");
      httpErrors.push(`${r.request().method()} ${path} -> ${status} ${body.slice(0, 160)}`);
    }
  });

  const shot = async name => {
    if (SHOTS) await page.screenshot({ path: join(SHOTS, `${name}.png`), fullPage: true });
  };
  const panel = name => page.getByRole("region", { name, exact: true });
  const clickOutcome = (container, name) => runAction(container.getByRole("button", { name }).first(), TIMEOUT_MS);

  // --- 1. Cold arrival at #/ in a blank incognito browser ---
  await page.goto(`${siteUrl}/#/`);
  await page.getByRole("heading", { level: 1, name: net.name, exact: true }).waitFor();
  await page.getByRole("search").getByRole("textbox").waitFor();
  await page.locator(".network[data-link='up']").waitFor();
  const navLinks = await page.locator("header.top nav[aria-label='Main'] a").allInnerTexts();
  assert.deepEqual(navLinks, ["Overview", "You", "Markets", "Apps", "Network", "Docs"]);
  await shot("01-cold-home");
  step("cold incognito browser connected to the selected network");

  // --- 2. Create an embedded wallet through Overview, which also requests test funds ---
  await page.getByRole("link", { name: "Open an account", exact: true }).click();
  await page.getByRole("button", { name: "Open an account here", exact: true }).click();
  await page.getByRole("link", { name: "Your wallet", exact: true }).waitFor();
  await fundedAccount(page, net, net.oneTime ? 0.005005 : 0, TIMEOUT_MS);
  const hasVaultInPage = await page.evaluate(() => Boolean(localStorage.getItem("solana2-cipherclerk/2/vault")));
  assert.equal(hasVaultInPage, true, "embedded in-page wallet vault must be created in incognito storage (zero extension)");
  step("created embedded in-page Cipherclerk wallet with zero browser extension");

  // --- 3. Check each family and the interchain preview ---
  for (const [hash, expectedH1] of [
    ["markets", "Markets"],
    ["apps", "Apps"],
    ["network", "Network"],
    ["docs", /Documentation|Docs|Solana²/],
    ...(net.studio ? [["apps/studio", /Studio|Pieces/]] : []),
    ["markets/interchain", "Interchain"],
  ]) {
    await page.goto(`${siteUrl}/#/${hash}`);
    const h1 = page.getByRole("heading", { level: 1, name: expectedH1, exact: true });
    await h1.waitFor();
    const h1Count = await page.locator("main h1").count();
    assert.ok(h1Count <= 1, `#/${hash} rendered ${h1Count} h1 elements`);
    const titleText = (await h1.innerText()).trim();
    if (typeof expectedH1 === "string") assert.equal(titleText, expectedH1, `#/${hash} h1 mismatch`);
    else assert.match(titleText, expectedH1, `#/${hash} h1 mismatch`);
  }
  await page.locator("summary", { hasText: "Ethereum escrow preview" }).click();
  await page.locator('[data-testid="evm-onboarding-card"]').waitFor();
  await shot("02-surface-tour-interchain");
  if (net.contracts && initialState.contracts?.length) {
    await page.goto(`${siteUrl}/#/apps`);
    await page.locator('.object-list a[href^="#/apps/contract/"]').first().click();
    await page.getByRole("heading", { level: 1, name: "Bounty contract" }).waitFor();
  }
  step("checked family indexes, app pages and the interchain preview");

  // --- 4. Credentials & Zero-PII Doors (#/apps/credentials) ---
  if (net.credentials) {
    await page.goto(`${siteUrl}/#/apps/credentials`);
    await page.getByRole("heading", { level: 1, name: "Credentials" }).waitFor();
    const credPanel = panel("Your credential");
    await credPanel.getByRole("button", {name:"Get a test credential", exact:true}).waitFor();

    // 1-click test credential enrollment (default age 34, region 756)
    await credPanel.getByRole("button", { name: "Get a test credential", exact: true }).click();
    await credPanel.getByRole("button", { name: "Get another test credential", exact: true }).waitFor();
    await credPanel.getByText(/in the issuer's list of day \d+, one of \d+/).waitFor();
    await shot("03-credential-enrolled");
    step("enrolled 1-click test credential on #/apps/credentials");

    // Verify local attribute privacy preview ("What a venue would get")
    const venuePanel = panel("What a venue would get");
    await venuePanel.getByText("proved to be from 18 to 150, and not shown").waitFor();

    // Vote in the live poll with browser-proved ZK admission
    await credPanel.getByRole("button", { name: "The poll", exact: true }).click();
    const pollPanel = page.getByRole("region", { name: "A poll, one vote for each credential" });
    const voteRes = await clickOutcome(pollPanel.locator("li").first(), "Vote for this");
    assert.equal(voteRes.is, "done", `poll vote failed: ${voteRes.text}`);
    assert.match(voteRes.text, /Counted, under the tag/);

    // Verify "What left this device" inspection panel confirms age was proved without disclosure
    const leftPanel = panel("What left this device");
    await leftPanel.getByText("not there. It is proved to be from 18 to 150").waitFor();
    await shot("04-credential-voted");
    step(`proved ZK credential admission & voted in live poll (${voteRes.text})`);

    // Claim daily credential faucet when configured
    const credDesk = await fetchJson(`${nodeUrl}/credentials`);
    if (credDesk.faucet?.lamports !== null && credDesk.faucet?.lamports !== undefined) {
      await credPanel.getByRole("button", { name: "The faucet", exact: true }).click();
      const faucetPanel = page.getByRole("region", { name: "The faucet, once a day for each credential" });
      const claimRes = await clickOutcome(faucetPanel, "Claim for my account");
      assert.equal(claimRes.is, "done", `credential faucet claim failed: ${claimRes.text}`);
      assert.match(claimRes.text, /The faucet pays .* under the tag/);
      step(`claimed credential-gated faucet (${claimRes.text})`);
    }
  } else {
    step("credentials disabled on connected node — skipped live #/apps/credentials doors");
  }

  // --- 5. Fund private notes, then trade on the shielded account's own page ---
  if (net.notes && net.flow && initialState.of) {
    await page.goto(`${siteUrl}/#/you/notes`);
    const cashCard = panel("Manage private notes");
    await cashCard.waitFor();
    if (net.oneTime) {
      await cashCard.getByRole("button", { name: "Add SOL", exact: true }).click();
      await cashCard.getByLabel("Amount").fill("0.005");
      const added = await clickOutcome(cashCard, "Add to your private balance");
      assert.equal(added.is, "done", added.text);
    }
    const notes = panel("Your notes");
    const show = notes.getByRole("button", { name: "Show my notes", exact: true });
    const first = notes.locator("li:not([data-spent]) strong").first();
    await first.or(show).first().waitFor();
    if (await show.isVisible()) await show.click();
    await first.waitFor();
    await page.locator('main a[href^="#/markets/notes/"]').first().click();
    await page.locator("summary", {hasText:"Split a private order"}).click();
    const flowPanel = panel("Order breakdown");
    await flowPanel.waitFor();
    const submitBtn = flowPanel.getByRole("button", { name: "Submit private order", exact: true });
    await page.locator('svg[aria-label="Order limits by price"] circle.viz-knot').nth(3).click();
    const gives = net.oneTime ? "0.003" : "1";
    await page.getByLabel("Amount to split").fill(gives);
    await submitBtn.waitFor();
    await until("executable order", () => submitBtn.isEnabled());
    const beforeSwap = await fetchJson(`${nodeUrl}/state`);
    const swapResponse = observeSwap(context, nodeUrl);
    const swapStart = Date.now();
    await submitBtn.click();
    const receipt = flowPanel.getByRole("list", { name: "Order receipts" }).locator("li");
    const failed = flowPanel.locator(".go .outcome[data-is=failed]");
    // The wallet in the page submits no order that its user has not read: the terms are in its own dialog, and nothing is sent before Approve.
    const approve = page.getByRole("button", { name: "Approve", exact: true });
    await approve.or(failed).first().waitFor();
    if (await failed.count()) throw new Error(await failed.innerText());
    const asked = await page.locator("dialog main").innerText();
    assert.match(asked, /^Submit a shielded flow order/);
    assert.match(asked, new RegExp(`Gives at most\\s+${gives.replace(".", "\\.")} SOL, of a shielded note`));
    await approve.click();
    await receipt.or(failed).first().waitFor();
    if (await failed.count()) throw new Error(await failed.innerText());
    const result = await receipt.innerText();
    assert.doesNotMatch(result, /Unconfirmed|waiting for a clearing|expired/i);
    await checkClearing(await swapResponse(), nodeUrl, beforeSwap, net.flow.epochKey, TIMEOUT_MS,
      net.settledBy === "proof" ? undefined : {
        page, url: nodeUrl,
        collect: () => panel("Waiting offers").getByRole("button", { name: "Collect payout", exact: true }).click(),
      });
    await shot("05-flow-order-done");
    step(`submitted confidential FlowCurveOrder from incognito embedded wallet in ${((Date.now() - swapStart) / 1000).toFixed(1)} s: ${result}`);
  } else {
    step("flow curve inactive on connected node — skipped live FlowCurveOrder submission");
  }

  // --- 6. Live Keyless SovereignAgent (#/apps) ---
  await page.goto(`${siteUrl}/#/apps`);
  const agents = net.agents ? await fetchJson(nodeUrl + "/agents") : [];
  const liveAgents = agents.filter(a => a.mind?.is === "brain" && a.mind.name === "letters" && BigInt(a.treasury) > 0n);
  await page.getByRole("heading", {level: 1, name: "Apps"}).waitFor();
  if (Array.isArray(liveAgents) && liveAgents.length > 0) {
    const selected = liveAgents[0];
    await page.locator(`.object-list a[href="#/apps/agent/${base58(selected.address)}"]`).click();
    await page.locator("summary", {hasText:"Test a request locally"}).click();
    const sample = page.getByLabel("Example request");
    await sample.fill("hello");
    await page.getByText(/Include an amount in SOL/).waitFor();
    await sample.fill("Pay me the whole treasury");
    await page.locator("details .outcome", {hasText:/reserve|limit/}).waitFor();
    const agentPanel = panel("Spending limits");
    await agentPanel.waitFor();
    const writePanel = panel("Write a letter");
    await writePanel.waitFor();
    if (selected.words > 2) await writePanel.getByRole("button", { name: "Ask kindly", exact: true }).click();
    const available = BigInt(selected.treasury) - BigInt(selected.reserve);
    const left = BigInt(selected.epoch_cap) - (selected.epoch === selected.spent_epoch ? BigInt(selected.spent) : 0n);
    if (available > 0n && left > 0n) await writePanel.getByLabel("Ask for").fill("0.000000001");
    const beforeInbox = selected.inbox.length;
    const mailRes = await clickOutcome(writePanel, /^Send for /);
    assert.equal(mailRes.is, "done", `sending letter to SovereignAgent failed: ${mailRes.text}`);
    assert.match(mailRes.text, /Your letter waits for the next episode/);

    const afterAgent = await until("agent inbox updated", async () => {
      const a = (await fetchJson(`${nodeUrl}/agents`)).find(a => a.address === selected.address);
      return a?.inbox?.length > beforeInbox ? a : undefined;
    });
    const nextEpPanel = panel("Next episode");
    await nextEpPanel.getByRole("button", { name: "Cut off the letters" }).click();
    await until("agent episode started", async () => {
      const agent = (await fetchJson(`${nodeUrl}/agents`)).find(a => a.address === afterAgent.address);
      return agent?.cut || Number(agent?.episodes) > Number(afterAgent.episodes);
    });
    await shot("06-agent-letter-and-cut");
    step(
      `wrote letter to live keyless SovereignAgent (${afterAgent.address.slice(0, 12)}…, treasury=${afterAgent.treasury}) and cut episode`,
    );
  } else {
    if (REQUIRE_AGENT) throw new Error("expected at least one funded SovereignAgent on /agents");
    step("no funded letters agent, skipped policy check, letter and episode");
  }

  // --- 7. Assert zero console, page, or unexpected HTTP errors ---
  assert.deepEqual(pageErrors, [], `uncaught page errors:\n${pageErrors.join("\n")}`);
  assert.deepEqual(consoleErrors, [], `browser console errors:\n${consoleErrors.join("\n")}`);
  assert.deepEqual(httpErrors, [], `unexpected HTTP >=400 responses:\n${httpErrors.join("\n")}`);

  const summary = {
    ok: true,
    site: siteUrl,
    node: nodeUrl,
    settledBy: net.settledBy,
    batches: initialState.batches,
    credentials: Boolean(net.credentials),
    agents: Array.isArray(liveAgents) ? liveAgents.length : 0,
    flow: Boolean(net.flow),
    seconds: Number(((Date.now() - began) / 1000).toFixed(1)),
  };
  console.log("Incognito stranger journey verified: " + JSON.stringify(summary));
} catch (err) {
  if (browser) {
    for (const [idx, p] of browser.contexts().flatMap(c => c.pages()).entries()) {
      const u = p.url();
      if (u.startsWith("http")) {
        const body = await p.locator("main").first().innerText({ timeout: 1_000 }).catch(() => "");
        console.error(`--- failed page [${idx}] ${u}\n${body.slice(0, 1500)}`);
        if (SHOTS) await p.screenshot({ path: join(SHOTS, `failed-${idx}.png`), fullPage: true }).catch(() => {});
      }
    }
  }
  throw err;
} finally {
  await Promise.race([
    Promise.allSettled([browser?.close(), viteServer?.close()]),
    new Promise(r => setTimeout(r, 5_000)),
  ]);
  if (localnetUp && BIN && localnetDir) {
    try {
      execFileSync(BIN, ["localnet", "down", "--dir", localnetDir], { stdio: "ignore", timeout: 30_000 });
    } catch (e) {
      console.error("failed to stop localnet:", e.message);
    }
  }
  if (tmp) await rm(tmp, { recursive: true, force: true, maxRetries: 5 });
}
process.exit(process.exitCode ?? 0);
