// SPDX-License-Identifier: AGPL-3.0-or-later
// Real headless Chromium + unpacked `wallet-ext` end-to-end verification gate for a
// staged proof-settled Solana² network (or optional localnet).
//
// Zero source-grep checks: connects over HTTP to a live staged front/node (`STAGE_URL`),
// asserts `/network` and `/manifest` advertise `settledBy: "proof"`, `DRGPOOL5` notes,
// Hint-MLWE `flow` epoch key, GGM single-use `tickets`, and 2 seat-vouched HORNET
// `relays` (plus unified `/play/node` parity when served by `solana-squared front`),
// installs the unpacked Cipherclerk Chrome extension in Chromium, opens `<FlowCurveInstrument />`
// on Markets, shapes the interactive curve, proves & submits a real confidential
// `FlowCurveOrder` swap (`POST /swap`), and, where registration is proved, submits a single-use GGM sealed envelope
// (`GET /ggm/ticket` -> `submitSealedEnvelope` -> `POST /submit` `sealed_gg_envelope`).
//
// Usage:
//   NODE_PATH=~/tools/playwright/node_modules STAGE_URL=http://127.0.0.1:18847 \
//     node dreggference/web/scripts/demo-flow-e2e.mjs [--onion-url http://127.0.0.1:18895] [--shots DIR]
//
// Optional self-contained localnet mode:
//   NODE_PATH=~/tools/playwright/node_modules \
//     node dreggference/web/scripts/demo-flow-e2e.mjs --localnet --bin <path/to/solana-squared> [--dist DIR]
import assert from "node:assert/strict";
import { flowProof } from "../src/lib/settlement.ts";
import { directoryProof } from "../src/lib/directory_proof.ts";
import { DEMO_BUY_SOL, checkClearing, clickOutcome as runAction, fundedAccount, localProxy, getJson as fetchJson, observeCollection, observeSwap, optionalLine, readyNode, waitForSettlement, localProofEnv } from "./demo-checks.mjs";
import { execFileSync, spawn } from "node:child_process";
import { mkdir, mkdtemp, readFile, rm } from "node:fs/promises";
import { createRequire } from "node:module";
import { createServer as tcp } from "node:net";
import { homedir, tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { preview } from "vite";
import { buildExtension } from "../wallet-ext/build.mjs";

const require = createRequire(import.meta.url);
function loadPlaywright() {
  for (const candidate of ["playwright", join(homedir(), "tools/playwright/node_modules/playwright")]) {
    try {
      return require(candidate);
    } catch {}
  }
  throw new Error("Could not load 'playwright'; pass NODE_PATH=~/tools/playwright/node_modules");
}
const webRoot = fileURLToPath(new URL("..", import.meta.url));
const repoRoot = join(webRoot, "../..");

const hasFlag = name => process.argv.includes(name);
const arg = name => {
  const idx = process.argv.indexOf(name);
  return idx >= 0 && idx + 1 < process.argv.length ? process.argv[idx + 1] : undefined;
};

const LOCALNET = hasFlag("--localnet");
const ALLOW_NO_RELAYS = hasFlag("--allow-no-relays");
const SKIP_ENVELOPE = hasFlag("--skip-sealed-envelope");
const BIN = arg("--bin") ?? process.env.SOLANA_SQUARED_BIN;
const PROGRAM = arg("--program") ?? process.env.SOLANA_SQUARED_SBF_SO ?? process.env.VAULT_NODE_SO ?? join(repoRoot, "dsig-v2/crates/crossing-counter-sbf/artifacts/vault_node.so");
const DIST = arg("--dist") ?? join(webRoot, "dist");
const WASM_DIR = arg("--wasm") ?? join(webRoot, "src/wasm");
const SHOTS = arg("--shots");
const TIMEOUT_MS = Number(arg("--timeout-ms") ?? process.env.DEMO_FLOW_TIMEOUT_MS ?? 300_000);
if (!Number.isFinite(TIMEOUT_MS) || TIMEOUT_MS <= 0) throw new Error("Invalid --timeout-ms");
const SWAP_AMOUNT_SOL = arg("--swap-sol") ?? process.env.DEMO_FLOW_SWAP_SOL ?? DEMO_BUY_SOL;
const SHIELD_AMOUNT_SOL = arg("--shield-sol") ?? process.env.DEMO_FLOW_SHIELD_SOL ?? "0.012";
const PASS = "correct horse battery";

const began = Date.now();
const step = msg => console.log(((Date.now() - began) / 1000).toFixed(1).padStart(6) + " s  " + msg);

const until = async (what, fn, within = TIMEOUT_MS) => {
  for (const end = Date.now() + within; Date.now() < end; await new Promise(r => setTimeout(r, 120))) {
    const value = await fn();
    if (value) return value;
  }
  throw new Error(`${what}: timed out after ${within / 1000} s`);
};

const freePort = p => new Promise(resolve => {
  const s = tcp();
  s.once("error", () => resolve(false));
  s.listen(p, "127.0.0.1", () => s.close(() => resolve(true)));
});

async function pickPorts(count) {
  for (let base = 22_000 + (process.pid % 300) * 96; ; base = 22_000 + ((base - 22_000 + 96) % 30_000)) {
    const ok = await Promise.all(Array.from({ length: count }, (_, i) => freePort(base + i)));
    if (ok.every(Boolean)) return base;
  }
}

/** Verify all proof-settled capability invariants on `/network`, `/manifest`, `/status`, `/state`, `/ggm/ticket`, `/play/node`, and optional onion gateway. */
async function verifyNetworkInvariants({ stageUrl, nodeUrl, onionUrl }) {
  const net = await fetchJson(`${nodeUrl}/network`);
  assert.equal(net.settledBy, "proof", `GET ${nodeUrl}/network must advertise settledBy="proof" (got ${JSON.stringify(net.settledBy)})`);
  assert.equal(net.notes, true, `GET ${nodeUrl}/network must enable DRGPOOL5 shielded notes (notes=true, got ${JSON.stringify(net.notes)})`);
  assert.ok(net.flow && typeof net.flow === "object", `GET ${nodeUrl}/network must advertise a live flow epoch key (got ${JSON.stringify(net.flow)})`);
  assert.match(String(net.flow.epochKey ?? ""), /^464c4f574b455931(?:[0-9a-f]{2})+$/, "flow.epochKey must carry FLOWKEY1 header");
  for (const k of ["base", "step", "size"]) {
    assert.match(String(net.flow[k] ?? ""), /^[1-9][0-9]*$/, `flow.${k} must be a positive integer string`);
  }
  assert.match(String(net.tickets ?? ""), /^[0-9a-f]{64}$/, `GET ${nodeUrl}/network must advertise a 32-byte GGM ticket slab digest (got ${JSON.stringify(net.tickets)})`);
  {
    assert.match(String(net.trampoline), /^[0-9a-f]{64}$/, "trampoline must be a 32-byte hex program ID");
  }
  step(`/network verified: settledBy=proof, notes=true, flow.epochKey=${net.flow.epochKey.slice(0, 24)}…, tickets=${net.tickets.slice(0, 16)}…`);

  // A public manifest filters private relay addresses. Check the local
  // gateway separately and pin both responses to the same network.
  const manifest = await fetchJson(nodeUrl + "/manifest");
  assert.equal(manifest.vault_address_hex, net.vault, "wrong manifest vault");
  assert.equal(manifest.execution?.mode, "l1-zk-proof");
  assert.equal(manifest.trampoline_program_id_hex, net.trampoline);
  // Beside a verifier the vault names that program and its circuits. A vault that checks proofs itself has none of them, and names who checks the proofs of notes.
  if (manifest.custody) {
    for (const field of ["stake", "decider", "batch_circuit", "escape_circuit", "epoch_key_hash"]) {
      const bytes = manifest.custody[field];
      assert.ok(Array.isArray(bytes) && bytes.length === 32 && bytes.some(Boolean), "invalid custody." + field);
    }
  } else {
    assert.match(manifest.genesis_pool?.exit_verifier_hex ?? "", /^(?!0{64})[0-9a-f]{64}$/, "a vault that checks proofs itself needs an exit verifier");
  }
  const relays = manifest.relays;
  if (!ALLOW_NO_RELAYS) assert.ok(relays || onionUrl, "supply the local onion gateway for private relays");
  if (relays) {
    assert.ok(relays.first?.addr && relays.second?.addr && relays.door?.addr, "incomplete relay addresses");
    assert.ok(Number.isInteger(relays.first.seat) && Number.isInteger(relays.second.seat)
      && relays.first.seat !== relays.second.seat, "relays must be vouched by distinct seats");
  }

  if (onionUrl) {
    const gw = await fetchJson(`${onionUrl}/relays`);
    assert.equal(gw.relays, 2, `onion gateway ${onionUrl}/relays must report 2 relays`);
    const viaOnion = await fetchJson(`${onionUrl}/network`);
    assert.equal(viaOnion.vault, net.vault, "onion gateway /network vault must match direct node");
    assert.equal(viaOnion.anchor, net.anchor, "onion gateway /network anchor must match direct node");
    const quote = await fetchJson(onionUrl + "/quote", {
      method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ sell: false, amount: "100000000" }), // some lots, and the fee of each
    });
    assert.ok(BigInt(quote.pays) > 0n, "gateway quote did not reach a funded pool");
    step(`onion gateway verified over 2 HORNET relays (${onionUrl})`);
  }

  // A single-network front need not mount /play. Check any advertised alias.
  if (!LOCALNET && stageUrl && nodeUrl === stageUrl + "/node") {
    const networks = await fetchJson(stageUrl + "/networks");
    for (const entry of networks.filter(n => n.at === "/play/node")) {
      const play = await readyNode(stageUrl + "/play", undefined, TIMEOUT_MS);
      const playNet = await fetchJson(play + "/network");
      assert.equal(playNet.vault, entry.network?.vault, "different Playground vault");
      assert.equal(playNet.anchor, entry.network?.anchor, "different Playground anchor");
      step("proof settlement verified at /play/node");
    }
  }

  const status = await fetchJson(`${nodeUrl}/status`);
  if (status.settled_by !== undefined) {
    assert.equal(status.settled_by, "proof", `GET ${nodeUrl}/status must report settled_by="proof"`);
  }
  const state = await fetchJson(`${nodeUrl}/state`);
  assert.ok(flowProof(state), "the notes account must support L1-proved swaps");
  assert.ok(state.of && state.of.account, "GET /state must expose live DRGPOOL5 shielded account (`of`)");
  assert.ok(state.pool && BigInt(state.pool.lamports) > 0n && BigInt(state.pool.tokens) > 0n, "GET /state must expose funded pool reserves");

  // Issuance consumes a ticket. Observe the browser's request below.
  return { net, status, state };
}

// --- Entrypoint ---
if (hasFlag("--help") || hasFlag("-h")) {
  console.log("Usage: STAGE_URL=http://127.0.0.1:18847 node dreggference/web/scripts/demo-flow-e2e.mjs [--onion-url URL] [--shots DIR]");
  console.log("   or: node dreggference/web/scripts/demo-flow-e2e.mjs --localnet --bin <path/to/solana-squared>");
  process.exit(0);
}
if (!LOCALNET && !arg("--stage-url") && !process.env.STAGE_URL && !arg("--node-url") && !process.env.NODE_URL) {
  console.error("Usage: STAGE_URL=http://127.0.0.1:18847 node dreggference/web/scripts/demo-flow-e2e.mjs [--onion-url URL] [--shots DIR]");
  console.error("   or: node dreggference/web/scripts/demo-flow-e2e.mjs --localnet --bin <path/to/solana-squared>");
  process.exit(2);
}

const { chromium } = loadPlaywright();

if (SHOTS) await mkdir(SHOTS, { recursive: true });
const tmp = await mkdtemp(join(tmpdir(), "solana2-demo-flow-"));
const openHandles = [];
let localnetDir = null;
let localnetUp = false;
let viteServer = null, localGateway;

try {
  let stageUrl = (arg("--stage-url") ?? process.env.STAGE_URL ?? "").replace(/\/+$/, "");
  let nodeUrl = (arg("--node-url") ?? process.env.NODE_URL ?? "").replace(/\/+$/, "");
  let onionUrl = (arg("--onion-url") ?? process.env.ONION_URL ?? "").replace(/\/+$/, "") || undefined;

  if (!LOCALNET && stageUrl && nodeUrl && nodeUrl !== stageUrl + "/node") {
    throw new Error("The staged node must be the front's /node mount");
  }
  const extensionDir = (await buildExtension(join(tmp, "ext"), WASM_DIR)).chrome;
  step(`built unpacked wallet-ext Chrome extension at ${extensionDir}`);

  if (LOCALNET) {
    if (!BIN) throw new Error("--localnet requires --bin <path/to/solana-squared> or $SOLANA_SQUARED_BIN");
    localnetDir = join(tmp, "net");
    const basePort = await pickPorts(96);
    execFileSync(BIN, [
      "keygen",
      "--out-dir", localnetDir,
      "--execution", "l1-proof",
      "--credentials", "--credentials-faucet", "http://127.0.0.1:" + (basePort + 88),
      "--producers", "30,25,20,15,10",
      "--seats", "16",
      "--slot-orders",
      "--ticket-bits", "12",
      "--tickets", "4096",
      "--relays", "2",
      "--base-port", String(basePort),
      "--provers", "1",
    ], { encoding: "utf8", stdio: ["ignore", "pipe", "pipe"], timeout: 240_000 });
    localnetUp = true;
    execFileSync(BIN, ["localnet", "up", "--dir", localnetDir, "--execution", "l1-proof", "--program", PROGRAM], {
      env: localProofEnv(PROGRAM), encoding: "utf8",
      stdio: ["ignore", "pipe", "pipe"],
      timeout: 240_000,
    });
    const seed = JSON.parse(execFileSync(BIN, ["seed-demo", "--dir", localnetDir, "--payer-key", join(localnetDir, "keys/payer.key")],
      { encoding: "utf8", stdio: ["ignore", "pipe", "inherit"], timeout: 360_000 }));
    assert.ok(seed.flow_maker.maker_side === "sell_tusd" && seed.flow_maker.window_len > 0, "missing crossing tUSD maker");
    const manifest = await readFile(join(localnetDir, "network.toml"), "utf8");
    const lcMatch = manifest.match(/^light_client_url = "(.*)"/m);
    assert.ok(lcMatch, "localnet network.toml must define light_client_url");
    nodeUrl = lcMatch[1].replace(/\/+$/, "");
    nodeUrl = await readyNode("", nodeUrl, TIMEOUT_MS, true);
    const proxy = localProxy(nodeUrl, basePort + 88);
    if (!onionUrl && !ALLOW_NO_RELAYS) {
      const bind = "127.0.0.1:" + (basePort + 89);
      localGateway = spawn(BIN, ["onion-gateway", "--network", join(localnetDir, "network.toml"), "--bind-addr", bind], { stdio: "inherit" });
      onionUrl = "http://" + bind;
      await readyNode("", onionUrl, TIMEOUT_MS);
    }
    viteServer = await preview({
      root: webRoot,
      configFile: join(webRoot, "vite.config.ts"),
      logLevel: "error",
      build: { outDir: DIST },
      preview: { host: "127.0.0.1", port: 0, strictPort: false, proxy },
    });
    stageUrl = `http://127.0.0.1:${viteServer.httpServer.address().port}`;
    nodeUrl = stageUrl + "/node";
    step(`localnet proof-settled cluster + preview SPA ready at ${stageUrl} (node ${nodeUrl})`);
  } else {
    nodeUrl = await readyNode(stageUrl, nodeUrl, TIMEOUT_MS, true);
    if (!stageUrl) {
      viteServer = await preview({
        root: webRoot,
        configFile: join(webRoot, "vite.config.ts"),
        logLevel: "error",
        build: { outDir: DIST },
        preview: { host: "127.0.0.1", port: 0, strictPort: false },
      });
      stageUrl = `http://127.0.0.1:${viteServer.httpServer.address().port}`;
    }
  }

  // --- Phase 1: Proof-settled capability & invariant gate ---
  const { net } = await verifyNetworkInvariants({ stageUrl, nodeUrl, onionUrl });
  const walletNodeUrl = nodeUrl;

  // --- Phase 2: Real headless Chromium + unpacked wallet-ext extension ---
  const context = await chromium.launchPersistentContext(join(tmp, "chrome-profile"), {
    channel: "chromium",
    headless: true,
    viewport: { width: 1360, height: 920 },
    args: [
      "--disable-renderer-backgrounding",
      `--disable-extensions-except=${extensionDir}`,
      `--load-extension=${extensionDir}`,
    ],
  });
  context.setDefaultTimeout(TIMEOUT_MS);
  openHandles.push(context);

  const consoleErrors = [];
  const popupPages = [];
  const attachErrorListeners = (label, p) => {
    p.on("console", m => {
      if (m.type() === "error" && !optionalLine(m)) consoleErrors.push(`${label}: ${m.text()}`);
    });
    p.on("pageerror", err => consoleErrors.push(`${label}: ${String(err)}`));
  };

  context.on("page", p => {
    attachErrorListeners("popup", p);
    if (p.url().includes("request=") || !p.url() || p.url() === "about:blank") {
      popupPages.push(p);
    }
  });

  await context.addInitScript(targetNode => {
    if (location.protocol === "http:" || location.protocol === "https:") {
      localStorage.setItem("solana2/node", targetNode);
    }
  }, walletNodeUrl);

  const [worker] = context.serviceWorkers().length
    ? context.serviceWorkers()
    : [await context.waitForEvent("serviceworker")];

  const answerPopup = async (titlePattern, buttonLabel, assertBody) => until(`wallet popup ${titlePattern}`, async () => {
    for (const p of popupPages) {
      if (p.isClosed()) continue;
      const heading = p.locator("h1").first();
      const visible = await heading.isVisible().catch(() => false);
      if (!visible) continue;
      const title = (await heading.innerText().catch(() => "")).trim();
      const matched = titlePattern instanceof RegExp ? titlePattern.test(title) : title.includes(titlePattern);
      if (!matched) continue;
      popupPages.splice(popupPages.indexOf(p), 1);
      const body = await p.locator("main").innerText().catch(() => "");
      if (assertBody) assert.match(body, assertBody);
      await p.getByRole("button", { name: buttonLabel, exact: true }).click().catch(err => {
        if (!p.isClosed()) throw err;
      });
      return { title, body };
    }
    return undefined;
  });

  /** Drain permission ("Allow a site to ask") and approval popups while an async UI action completes. */
  async function approveAllWhile(actionPromise, expectedIntentRe) {
    let done = false;
    let outcome;
    let failure;
    const seenPopups = [];
    actionPromise.then(v => { done = true; outcome = v; }, e => { done = true; failure = e; });
    while (!done) {
      for (let i = popupPages.length - 1; i >= 0; i--) {
        const p = popupPages[i];
        if (p.isClosed()) { popupPages.splice(i, 1); continue; }
        if (!p.url().startsWith("chrome-extension:") || !p.url().includes("request=")) continue;
        const h1 = await p.locator("h1").first().innerText({ timeout: 500 }).catch(() => "");
        if (!h1) continue;
        const approve = p.getByRole("button", { name: /^(Allow|Approve)$/ });
        if (!await approve.isVisible().catch(() => false)) continue;
        popupPages.splice(i, 1);
        const body = await p.locator("main").innerText().catch(() => "");
        seenPopups.push({ title: h1, body });
        await approve.click().catch(e => { if (!p.isClosed()) throw e; });
      }
      if (!done) await new Promise(r => setTimeout(r, 120));
    }
    if (failure) throw failure;
    if (expectedIntentRe) {
      assert.ok(
        seenPopups.some(x => expectedIntentRe.test(x.title) || expectedIntentRe.test(x.body)),
        `expected wallet confirmation matching ${expectedIntentRe}, saw: ${seenPopups.map(x => x.title).join(", ")}`,
      );
    }
    return { outcome, seenPopups };
  }

  // Bootstrap real wallet-ext vault & pin staged proof-settled network
  const extPage = await context.newPage();
  attachErrorListeners("ext", extPage);
  await extPage.goto(new URL("/popup.html", worker.url()).href);
  const backupCode = await extPage.locator(".backup").textContent();
  assert.ok(backupCode && backupCode.includes("-"), "wallet-ext popup must generate a recovery code");
  await extPage.locator("input[name=code]").fill(backupCode.split("-").at(-1));
  await extPage.locator("input[name=passphrase]").fill(PASS);
  await extPage.locator("input[name=again]").fill(PASS);
  await extPage.getByRole("button", { name: "Create vault" }).click();
  await extPage.locator(".address").waitFor();
  await extPage.locator("input[name=node]").fill(walletNodeUrl);
  await extPage.getByRole("button", { name: "Connect" }).click();
  await answerPopup("Pin this network", "Pin it");
  await extPage.getByRole("heading", { level: 2, name: net.name, exact: true }).waitFor();
  await extPage.getByText("Another node", { exact: true }).waitFor();
  step(`wallet-ext vault created and pinned to ${walletNodeUrl}`);

  // --- Phase 3: Open Markets SPA, verify live FlowCurveInstrument & connect extension ---
  const page = await context.newPage();
  attachErrorListeners("app", page);

  const wireObserved = { sealedEnvelopeBodies: [], ticketRequests: 0 };
  context.on("request", req => {
    if (req.method() === "GET" && req.url().split("?")[0] === nodeUrl + "/ggm/ticket") wireObserved.ticketRequests++;
    if (req.method() === "POST" && req.url() === nodeUrl + "/submit") {
      const body = req.postDataJSON();
      if (body?.kind === "sealed_gg_envelope") wireObserved.sealedEnvelopeBodies.push(body);
    }
  });

  await page.goto(`${stageUrl}/#/`);
  await page.getByRole("heading", { level: 1, name: "Network overview", exact: true }).waitFor();
  await page.locator("header.top .network[data-link='up']", { hasText: net.name }).waitFor();
  await page.getByRole("region", { name: "Network activity" }).getByRole("link", { name: "Proof settlement", exact: true }).waitFor();

  // Opening a one-time account also requests public test funds from the faucet.
  if (net.oneTime) {
    await page.goto(`${stageUrl}/#/you`);
    await approveAllWhile((async () => {
      await page.getByRole("button", { name: "Connect the extension", exact: true }).click();
      await fundedAccount(page, net, Number(SHIELD_AMOUNT_SOL) + 0.000005, TIMEOUT_MS);
    })());
  } else {
    await page.goto(`${stageUrl}/#/you/notes`);
    await approveAllWhile((async () => {
      await page.getByRole("button", { name: "Open a wallet to start", exact: true }).click();
      await page.getByRole("button", { name: "Get test notes", exact: true }).waitFor();
    })());
  }
  assert.equal(await page.evaluate(() => localStorage.getItem("solana2-cipherclerk/2/vault")), null, "real Chrome extension must take precedence over embedded wallet");
  step("connected unpacked wallet-ext extension to Markets");

  // Only a funded pool offers the price editor. Check the split and the submitted order against this network.
  await page.goto(`${stageUrl}/#/markets`);
  await page.locator('.object-list a[href^="#/markets/notes/"]').first().click();
  const tool = page.locator("details.chapter").filter({has:page.locator("summary",{hasText:"Split a private order"})});
  const openLimits = async () => {
    await tool.waitFor();
    if (!(await tool.evaluate(d => d.open))) await tool.locator("summary").first().click();
    await tool.locator('svg[aria-label="Order limits by price"] circle.viz-knot').nth(1).click();
  };
  await openLimits();
  const flowPanel = page.getByRole("region", { name: "Order breakdown" });
  await tool.getByLabel("Amount to split").fill(SWAP_AMOUNT_SOL);
  await flowPanel.getByText("Total to send", {exact:false}).waitFor();
  const submitFlowBtn = flowPanel.getByRole("button", { name: "Submit private order", exact: true });
  await submitFlowBtn.waitFor();
  await until("executable order split", () => submitFlowBtn.isEnabled());
  if (SHOTS) await page.screenshot({ path: join(SHOTS, "01-flow-curve-ready.png"), fullPage: true });
  step("Verified a live pool, interactive order limits and an executable split");

  // --- Phase 4A: Fund shielded DRGPOOL5 notes ---
  await page.goto(`${stageUrl}/#/you/notes`);
  const cashCard = page.getByRole("region", { name: "Manage private notes", exact: true });
  await cashCard.waitFor();
  if (net.oneTime) {
    await cashCard.getByRole("button", { name: "Add SOL", exact: true }).click();
    await cashCard.getByLabel("Amount").fill(SHIELD_AMOUNT_SOL);
    const shieldBtn = cashCard.getByRole("button", { name: "Add to your private balance", exact: true });
    await approveAllWhile((async () => {
      const result = await runAction(shieldBtn, TIMEOUT_MS);
      assert.equal(result.is, "done", "shield failed: " + result.text);
    })());
    step(`funded public account & shielded ${SHIELD_AMOUNT_SOL} SOL into DRGPOOL5 private note`);
  } else {
    await cashCard.getByRole("button", { name: "Receive", exact: true }).click();
    const getTestBtn = cashCard.getByRole("button", { name: "Get test notes", exact: true });
    await approveAllWhile((async () => {
      const result = await runAction(getTestBtn, TIMEOUT_MS);
      assert.equal(result.is, "done", result.text);
      assert.match(result.text, /Two notes were paid/i);
    })());
    step("funded shielded notes via faucet");
  }

  // Wait until Your notes reflects at least one live unspent shielded note
  await until("live shielded note in wallet", async () => {
    const showBtn = page.getByRole("button", { name: "Show my notes", exact: true });
    if (await showBtn.isVisible().catch(() => false)) {
      await approveAllWhile(showBtn.click().then(() => showBtn.waitFor({ state: "hidden" })));
    }
    const items = await page.getByRole("region", { name: "Your notes", exact: true }).locator("li:not([data-spent]) strong").allInnerTexts().catch(() => []);
    return items.length > 0 && items;
  });

  // --- Phase 4B: Drive confidential FlowCurveOrder swap end-to-end ---
  await page.locator('main a[href^="#/markets/notes/"]').first().click();
  const beforeSwap = await fetchJson(`${nodeUrl}/state`);
  await openLimits();
  await tool.getByLabel("Amount to split").fill(SWAP_AMOUNT_SOL);
  const perLeg = beforeSwap.of.exit?.legs === true;
  if (perLeg) await flowPanel.getByLabel("Let a keeper collect for me").check();
  const owner = perLeg ? undefined : observeCollection(context, nodeUrl, TIMEOUT_MS, async () => {
    const collect = page.getByRole("button", { name: "Collect payout", exact: true }).first();
    await approveAllWhile((async () => { await collect.click(); await collect.waitFor({ state: "hidden" }); })(), /Self-settle a cleared shielded flow order/);
  });
  const swapResponse = observeSwap(context, nodeUrl);
  const swapStart = Date.now();
  const { outcome: swapOutcomeText } = await approveAllWhile((async () => {
    await submitFlowBtn.click();
    const receipt = flowPanel.getByRole("list", { name: "Order receipts" }).locator("li");
    const failed = flowPanel.locator(".go .outcome[data-is=failed]");
    await receipt.or(failed).first().waitFor();
    if (await failed.count()) throw new Error(await failed.innerText());
    const text = await receipt.innerText();
    assert.doesNotMatch(text, /Unconfirmed|expired/i);
    return text;
  })(), /Submit a shielded flow order/i);

  let settledResponse = await swapResponse();
  const firstBody = await settledResponse.json();
  if (settledResponse.ok() && firstBody?.ok?.waits) {
    // K = 3 non-public orders (standing maker not counted): wait runs out, then owner explicitly signs trade_now.
    const tradeNowBtn = page.getByRole("button", { name: "Trade now (others may work out your order)", exact: true });
    await tradeNowBtn.waitFor();
    const retryResponse = observeSwap(context, nodeUrl);
    await approveAllWhile((async () => {
      await tradeNowBtn.click();
      await tradeNowBtn.waitFor({ state: "hidden" });
    })(), /others in the batch may work out your order/i);
    settledResponse = await retryResponse();
  }

  await checkClearing(settledResponse, nodeUrl, beforeSwap, net.flow.epochKey, TIMEOUT_MS, owner);
  if (SHOTS) await page.screenshot({ path: join(SHOTS, "02-after-flow-swap.png"), fullPage: true });
  step(`confidential FlowCurveOrder proved in browser & accepted in ${((Date.now() - swapStart) / 1000).toFixed(1)} s: ${swapOutcomeText.replace(/\s+/g, " ").trim()}`);

  // --- Phase 4C: Drive real single-use GGM sealed envelope (`sealed_gg_envelope`) via @name registration ---
  const canRegister = !SKIP_ENVELOPE && net.names && directoryProof(await fetchJson(nodeUrl + "/state"), (await fetchJson(nodeUrl + "/names")).key_hex, "directory");
  if (canRegister) {
    const demoHandle = `flowdemo${Date.now().toString(36).slice(-6)}`;
    await page.goto(`${stageUrl}/#/apps/names`);
    const takePanel = page.getByRole("region", { name: /Take a name|Your name/ });
    await takePanel.waitFor();
    await takePanel.getByLabel(/Name|Another name/).fill(demoHandle);
    const takeBtn = takePanel.getByRole("button", { name: "Take it", exact: true });
    const envStart = Date.now();

    await approveAllWhile((async () => {
      const result = await runAction(takeBtn, TIMEOUT_MS);
      assert.equal(result.is, "done", "sealed name failed: " + result.text);
    })(), /Take a name/i);

    assert.ok(wireObserved.ticketRequests > 0, "expected browser/wallet to fetch GET /ggm/ticket for single-use GGM envelope");
    assert.ok(
      wireObserved.sealedEnvelopeBodies.some(b => b.kind === "sealed_gg_envelope" && typeof b.envelope_wire_hex === "string" && b.envelope_wire_hex.length > 64),
      "expected POST /submit with kind='sealed_gg_envelope' and non-empty envelope_wire_hex",
    );
    await takePanel.getByText(`@${demoHandle}`).waitFor();
    await waitForSettlement(nodeUrl, (await fetchJson(nodeUrl + "/state")).batches, TIMEOUT_MS);
    if (SHOTS) await page.screenshot({ path: join(SHOTS, "03-sealed-envelope-name.png"), fullPage: true });
    step(`single-use GGM sealed_gg_envelope submitted & settled (@${demoHandle}) in ${((Date.now() - envStart) / 1000).toFixed(1)} s`);
  }

  if (!SKIP_ENVELOPE && !canRegister) {
    await page.goto(stageUrl + "/#/apps/names");
    await page.getByText(/Registration requires a proof|Names are unavailable/).first().waitFor();
    assert.equal(await page.getByRole("button", { name: "Take it", exact: true }).count(), 0);
    step("no proof for name registration on this network, verified read-only directory");
  }
  assert.deepEqual(consoleErrors, [], `unexpected browser/extension console errors:\n${consoleErrors.join("\n")}`);
  console.log("Flow order settled on L1", { envelope: !!canRegister, onionGateway: Boolean(onionUrl) });
} catch (err) {
  for (const [idx, p] of openHandles.flatMap(c => c.pages()).entries()) {
    const url = p.url();
    if (url.startsWith("http")) {
      const text = await p.locator("main").first().innerText({ timeout: 1000 }).catch(() => "");
      console.error(`--- failed page [${idx}] ${url}\n${text}`);
      if (SHOTS) await p.screenshot({ path: join(SHOTS, `failed-${idx}.png`), fullPage: true }).catch(() => {});
    }
  }
  throw err;
} finally {
  await Promise.race([
    Promise.allSettled([...openHandles.map(c => c.close()), viteServer?.close()]),
    new Promise(r => setTimeout(r, 5_000)),
  ]);
  localGateway?.kill();
  if (localnetUp && BIN && localnetDir) {
    try {
      execFileSync(BIN, ["localnet", "down", "--dir", localnetDir], { stdio: "ignore", timeout: 30_000 });
    } catch (e) {
      console.error("failed to stop localnet:", e.message);
    }
  }
  await rm(tmp, { recursive: true, force: true, maxRetries: 5 });
}
process.exit(process.exitCode ?? 0);
