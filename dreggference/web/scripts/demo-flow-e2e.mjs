// SPDX-License-Identifier: AGPL-3.0-or-later
// Real headless Chromium + unpacked `wallet-ext` end-to-end verification gate for a
// staged proof-settled Solana² network (or optional localnet).
//
// Zero source-grep checks: connects over HTTP to a live staged front/node (`STAGE_URL`),
// asserts `/network` and `/manifest` advertise `settledBy: "proof"`, `DRGPOOL5` notes,
// Hint-MLWE `flow` epoch key, GGM single-use `tickets`, and 2 seat-vouched HORNET
// `relays` (plus unified `/play/node` parity when served by `solana-squared front`),
// installs the unpacked Cipherclerk Chrome extension in Chromium, opens `<FlowCurveInstrument />`
// on Trade & Cash, shapes the interactive curve, proves & submits a real confidential
// `FlowCurveOrder` swap (`POST /swap`), and submits a real single-use GGM sealed envelope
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
import { execFileSync } from "node:child_process";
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
const PROGRAM = arg("--program") ?? process.env.VAULT_NODE_SO ?? join(repoRoot, "dsig-v2/crates/crossing-counter-sbf/artifacts/vault_node.so");
const DIST = arg("--dist") ?? join(webRoot, "dist");
const WASM_DIR = arg("--wasm") ?? join(webRoot, "src/wasm");
const SHOTS = arg("--shots");
const TIMEOUT_MS = Number(arg("--timeout-ms") ?? process.env.DEMO_FLOW_TIMEOUT_MS ?? 120_000);
const SWAP_AMOUNT_SOL = arg("--swap-sol") ?? process.env.DEMO_FLOW_SWAP_SOL ?? "0.005";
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

async function fetchJson(url, init) {
  const res = await fetch(url, { cache: "no-store", signal: AbortSignal.timeout(25_000), ...init });
  const text = await res.text();
  let parsed;
  try {
    parsed = JSON.parse(text);
  } catch {
    throw new Error(`${url}: HTTP ${res.status} non-JSON body: ${text.slice(0, 240)}`);
  }
  if (!res.ok || parsed.error) {
    const err = typeof parsed.error === "string" ? parsed.error : parsed.error?.message ?? `HTTP ${res.status}`;
    throw new Error(`${url}: ${err}`);
  }
  return parsed.ok ?? parsed.result ?? parsed;
}

/** Extract `[relays]` fields from either JSON `/network` or TOML/JSON `/manifest`. */
function parseRelaysFromManifest(raw) {
  if (raw && typeof raw === "object") {
    const r = raw.relays;
    if (r && typeof r === "object" && r.first && r.second && r.door) {
      return {
        firstSeat: Number(r.first.seat),
        firstAddr: String(r.first.addr ?? ""),
        secondSeat: Number(r.second.seat),
        secondAddr: String(r.second.addr ?? ""),
        doorAddr: String(r.door.addr ?? ""),
      };
    }
    if (typeof raw.manifest_toml === "string") return parseRelaysFromToml(raw.manifest_toml);
    if (typeof raw.toml === "string") return parseRelaysFromToml(raw.toml);
  }
  if (typeof raw === "string") return parseRelaysFromToml(raw);
  return null;
}

function parseRelaysFromToml(tomlText) {
  const section = name => {
    const m = tomlText.match(new RegExp(`^\\[${name.replace(".", "\\.")}\\][^\\[]*`, "m"));
    return m ? m[0] : null;
  };
  const field = (block, key) => {
    if (!block) return null;
    const m = block.match(new RegExp(`^${key}\\s*=\\s*"?([^"\\r\\n]+)"?`, "m"));
    return m ? m[1].trim() : null;
  };
  const first = section("relays.first");
  const second = section("relays.second");
  const door = section("relays.door");
  if (!first || !second || !door) return null;
  return {
    firstSeat: Number(field(first, "seat")),
    firstAddr: field(first, "addr") ?? "",
    secondSeat: Number(field(second, "seat")),
    secondAddr: field(second, "addr") ?? "",
    doorAddr: field(door, "addr") ?? "",
  };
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
  if (net.trampoline !== undefined && net.trampoline !== null) {
    assert.match(String(net.trampoline), /^[0-9a-f]{64}$/, "trampoline must be a 32-byte hex program ID");
  }
  step(`/network verified: settledBy=proof, notes=true, flow.epochKey=${net.flow.epochKey.slice(0, 24)}…, tickets=${net.tickets.slice(0, 16)}…`);

  // Verify 2 seat-vouched HORNET relays (on /network or canonical /manifest, plus live onion-gateway /relays if given)
  let relays = parseRelaysFromManifest(net);
  if (!relays) {
    const manifestRes = await fetch(`${nodeUrl}/manifest`, { cache: "no-store", signal: AbortSignal.timeout(20_000) });
    if (manifestRes.ok) {
      const text = await manifestRes.text();
      let maybeJson;
      try { maybeJson = JSON.parse(text); } catch { maybeJson = null; }
      relays = parseRelaysFromManifest(maybeJson ? (maybeJson.ok ?? maybeJson) : text);
    }
  }
  if (!ALLOW_NO_RELAYS) {
    assert.ok(relays, `expected 2 HORNET relays advertised on ${nodeUrl}/network or ${nodeUrl}/manifest`);
    assert.ok(relays.firstAddr && relays.secondAddr && relays.doorAddr, `incomplete relay addresses: ${JSON.stringify(relays)}`);
    assert.notEqual(relays.firstSeat, relays.secondSeat, `HORNET relays must be vouched by two distinct seats (both seat ${relays.firstSeat})`);
    step(`relays verified: first=seat ${relays.firstSeat} (${relays.firstAddr}), second=seat ${relays.secondSeat} (${relays.secondAddr}) -> door ${relays.doorAddr}`);
  }

  if (onionUrl) {
    const gw = await fetchJson(`${onionUrl}/relays`);
    assert.equal(gw.relays, 2, `onion gateway ${onionUrl}/relays must report 2 relays`);
    const viaOnion = await fetchJson(`${onionUrl}/network`);
    assert.equal(viaOnion.vault, net.vault, "onion gateway /network vault must match direct node");
    assert.equal(viaOnion.anchor, net.anchor, "onion gateway /network anchor must match direct node");
    step(`onion gateway verified over 2 HORNET relays (${onionUrl})`);
  }

  // Verify unified /play/node parity if staged front mounts /play
  if (stageUrl && nodeUrl === `${stageUrl}/node`) {
    const playRes = await fetch(`${stageUrl}/play/node/network`, { cache: "no-store", signal: AbortSignal.timeout(15_000) }).catch(() => null);
    if (playRes?.ok) {
      const playBody = await playRes.json();
      const playNet = playBody.ok ?? playBody;
      assert.equal(playNet.settledBy, "proof", "/play/node must be proof-settled (no legacy committee playground split)");
      assert.equal(playNet.vault, net.vault, "/play/node and /node must share the exact same vault");
      assert.equal(playNet.anchor, net.anchor, "/play/node and /node must share the exact same committee anchor");
      step("unified /play/node parity verified (identical proof-settled vault & anchor as /node)");
    }
  }

  const status = await fetchJson(`${nodeUrl}/status`);
  if (status.settled_by !== undefined) {
    assert.equal(status.settled_by, "proof", `GET ${nodeUrl}/status must report settled_by="proof"`);
  }
  const state = await fetchJson(`${nodeUrl}/state`);
  assert.ok(state.of && state.of.account, "GET /state must expose live DRGPOOL5 shielded account (`of`)");
  assert.ok(state.pool && BigInt(state.pool.lamports) > 0n && BigInt(state.pool.tokens) > 0n, "GET /state must expose funded pool reserves");

  // Verify single-use GGM ticket issuance endpoint is live
  const ticket = await fetchJson(`${nodeUrl}/ggm/ticket`);
  assert.ok(ticket.slab && Array.isArray(ticket.columns) && ticket.columns.length > 0, "GET /ggm/ticket must issue a valid GGM ticket with committee columns");
  step(`/status, /state (pool=${state.pool.lamports} lamports, ${state.pool.tokens} tokens), and /ggm/ticket (ticket #${ticket.ticket}) live`);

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
let viteServer = null;

try {
  let stageUrl = (arg("--stage-url") ?? process.env.STAGE_URL ?? "").replace(/\/+$/, "");
  let nodeUrl = (arg("--node-url") ?? process.env.NODE_URL ?? "").replace(/\/+$/, "");
  const onionUrl = (arg("--onion-url") ?? process.env.ONION_URL ?? "").replace(/\/+$/, "") || undefined;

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
    execFileSync(BIN, ["localnet", "up", "--dir", localnetDir, "--program", PROGRAM], {
      encoding: "utf8",
      stdio: ["ignore", "pipe", "pipe"],
      timeout: 240_000,
    });
    const manifest = await readFile(join(localnetDir, "network.toml"), "utf8");
    const lcMatch = manifest.match(/^light_client_url = "(.*)"/m);
    assert.ok(lcMatch, "localnet network.toml must define light_client_url");
    nodeUrl = lcMatch[1].replace(/\/+$/, "");
    await until("first localnet batch", async () => {
      const s = await fetchJson(`${nodeUrl}/state`).catch(() => null);
      return s && s.batches !== "0";
    });
    viteServer = await preview({
      root: webRoot,
      configFile: join(webRoot, "vite.config.ts"),
      logLevel: "error",
      build: { outDir: DIST },
      preview: { port: 0, strictPort: false },
    });
    stageUrl = `http://127.0.0.1:${viteServer.httpServer.address().port}`;
    step(`localnet proof-settled cluster + preview SPA ready at ${stageUrl} (node ${nodeUrl})`);
  } else {
    if (!nodeUrl) {
      // Auto-detect whether STAGE_URL serves /node/network (`solana-squared front`) or /network directly
      const frontProbe = await fetch(`${stageUrl}/node/network`, { cache: "no-store", signal: AbortSignal.timeout(10_000) }).catch(() => null);
      nodeUrl = frontProbe?.ok ? `${stageUrl}/node` : stageUrl;
    }
    if (!stageUrl) {
      viteServer = await preview({
        root: webRoot,
        configFile: join(webRoot, "vite.config.ts"),
        logLevel: "error",
        build: { outDir: DIST },
        preview: { port: 0, strictPort: false },
      });
      stageUrl = `http://127.0.0.1:${viteServer.httpServer.address().port}`;
    }
  }

  // --- Phase 1: Proof-settled capability & invariant gate ---
  const { net } = await verifyNetworkInvariants({ stageUrl, nodeUrl, onionUrl });
  const walletNodeUrl = onionUrl ?? nodeUrl;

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
      if (m.type() === "error") consoleErrors.push(`${label}: ${m.text()}`);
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
        const h1 = await p.locator("h1").first().innerText().catch(() => "");
        if (!h1) continue;
        popupPages.splice(i, 1);
        const body = await p.locator("main").innerText().catch(() => "");
        seenPopups.push({ title: h1, body });
        if (/Allow a site to ask|Connect/.test(h1)) {
          await p.getByRole("button", { name: "Allow", exact: true }).click().catch(() => {});
        } else if (await p.getByRole("button", { name: "Approve", exact: true }).count().catch(() => 0)) {
          await p.getByRole("button", { name: "Approve", exact: true }).click().catch(() => {});
        }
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
  await extPage.getByText("Pinned.").waitFor();
  step(`wallet-ext vault created and pinned to ${walletNodeUrl}`);

  // --- Phase 3: Open Trade & Cash SPA, verify live FlowCurveInstrument & connect extension ---
  const page = await context.newPage();
  attachErrorListeners("app", page);

  const wireObserved = { swapBodies: [], sealedEnvelopeBodies: [], ticketRequests: 0 };
  page.on("request", req => {
    const u = req.url();
    if (req.method() === "GET" && u.includes("/ggm/ticket")) wireObserved.ticketRequests += 1;
    if (req.method() === "POST" && u.endsWith("/swap")) {
      try { wireObserved.swapBodies.push(JSON.parse(req.postData() ?? "{}")); } catch {}
    }
    if (req.method() === "POST" && u.endsWith("/submit")) {
      try {
        const body = JSON.parse(req.postData() ?? "{}");
        if (body.kind === "sealed_gg_envelope") wireObserved.sealedEnvelopeBodies.push(body);
      } catch {}
    }
  });
  // Extension background worker sends POST /swap directly from extension origin; monitor service worker / context too
  context.on("request", req => {
    const u = req.url();
    if (req.method() === "GET" && u.includes("/ggm/ticket")) wireObserved.ticketRequests += 1;
    if (req.method() === "POST" && u.endsWith("/swap")) {
      try { wireObserved.swapBodies.push(JSON.parse(req.postData() ?? "{}")); } catch {}
    }
    if (req.method() === "POST" && u.endsWith("/submit")) {
      try {
        const body = JSON.parse(req.postData() ?? "{}");
        if (body.kind === "sealed_gg_envelope") wireObserved.sealedEnvelopeBodies.push(body);
      } catch {}
    }
  });

  await page.goto(`${stageUrl}/#/cash`);
  await page.getByRole("heading", { level: 1, name: "Trade & Cash" }).waitFor();
  await until("telemetry link up", () => page.locator(".bn-metronome[data-link='up']").count().then(c => c > 0));

  const telemetryText = await page.locator(".bn-telemetry").innerText();
  assert.match(telemetryText, /settled by proof|final by/i, `telemetry strip must reflect proof-settled/multi-seat network (got: ${telemetryText})`);

  // Connect real wallet-ext extension
  const openBtn = page.getByRole("button", { name: /Open wallet|Open a wallet to start/ }).first();
  if (await openBtn.isVisible().catch(() => false)) {
    const connecting = openBtn.click();
    await approveAllWhile(connecting.then(() => page.getByRole("link", { name: /^Your wallet/ }).waitFor()));
  } else {
    await page.goto(`${stageUrl}/#/wallet`);
    const beginBtn = page.getByRole("button", { name: /Open an account|Open it and get test SOL/ }).first();
    await beginBtn.waitFor();
    await approveAllWhile(beginBtn.click().then(() => page.getByRole("link", { name: /^Your wallet/ }).waitFor()));
    await page.goto(`${stageUrl}/#/cash`);
  }
  assert.equal(await page.evaluate(() => localStorage.getItem("solana2-cipherclerk/2/vault")), null, "real Chrome extension must take precedence over embedded wallet");
  step("connected unpacked wallet-ext extension to Trade & Cash");

  // Verify <FlowCurveInstrument /> is LIVE (never local-quoting fallback!)
  const flowPanel = page.getByRole("region", { name: "Dark Swap & Hint-MLWE Flow Curve" });
  await flowPanel.waitFor();
  const badgeText = await flowPanel.innerText();
  assert.match(badgeText, /Live Flow/i, "FlowCurveInstrument must show live flow badge, not Local Quoting Preview");
  assert.doesNotMatch(badgeText, /Local Quoting Preview/i, "FlowCurveInstrument must not fall back to sample reserves");

  // Shape the interactive Hint-MLWE step-demand curve SVG and verify local Q62 quote updates
  const svgCurve = flowPanel.locator('svg[aria-label="Hint-MLWE encrypted flow curve"]');
  await svgCurve.waitFor();
  await svgCurve.locator("circle.viz-knot").nth(4).click();
  const quotePlate = await page.getByRole("region", { name: "Unified balances and quoter" }).innerText();
  assert.match(quotePlate, /\d+\.\d+\s*ms/, "local Q62 quoter latency plate must report measured sub-ms quote time");

  const submitFlowBtn = flowPanel.getByRole("button", { name: "Submit Flow Order", exact: true });
  await submitFlowBtn.waitFor();
  assert.equal(await submitFlowBtn.isDisabled(), false, "Submit Flow Order button must be enabled on flow-enabled proof-settled network");
  if (SHOTS) await page.screenshot({ path: join(SHOTS, "01-flow-curve-ready.png"), fullPage: true });
  step("FlowCurveInstrument verified live with interactive Hint-MLWE curve & enabled Submit Flow Order");

  // --- Phase 4A: Fund shielded DRGPOOL5 notes ---
  const cashCard = page.locator("section.card[aria-label='Trade and pay']");
  await cashCard.waitFor();
  if (net.oneTime) {
    // Proof-settled oneTime network: fund public account via faucet, then shield into a DRGPOOL5 note via Add tab
    await page.goto(`${stageUrl}/#/wallet`);
    const openAndFund = page.getByRole("button", { name: /Open it and get test SOL|Open an account/ }).first();
    if (await openAndFund.isVisible().catch(() => false)) {
      await approveAllWhile((async () => {
        await openAndFund.click();
        await until("public account funded", async () => {
          const text = await page.locator("main").innerText();
          return /0\.\d+\s+SOL/.test(text) && !/Your account is not open yet/.test(text);
        });
      })());
    }
    await page.goto(`${stageUrl}/#/cash`);
    await cashCard.getByRole("group", { name: "What to do" }).getByRole("button", { name: "Add", exact: true }).click();
    await cashCard.getByLabel("Amount").fill(SHIELD_AMOUNT_SOL);
    const shieldBtn = cashCard.getByRole("button", { name: "Add to your private balance", exact: true });
    await approveAllWhile((async () => {
      await shieldBtn.click();
      const goBox = cashCard.locator(".go", { has: shieldBtn });
      const out = goBox.locator(".outcome");
      const text = await until("shield into DRGPOOL5 note", async () => {
        const is = await out.getAttribute("data-is");
        return is === "done" || is === "failed" ? out.innerText() : undefined;
      });
      assert.doesNotMatch(text, /error|failed|refused/i, `shield failed: ${text}`);
    })());
    step(`funded public account & shielded ${SHIELD_AMOUNT_SOL} SOL into DRGPOOL5 private note`);
  } else {
    await cashCard.getByRole("group", { name: "What to do" }).getByRole("button", { name: "Receive", exact: true }).click();
    const getTestBtn = cashCard.getByRole("button", { name: "Get test notes", exact: true });
    await approveAllWhile((async () => {
      await getTestBtn.click();
      const goBox = cashCard.locator(".go", { has: getTestBtn });
      const out = goBox.locator(".outcome");
      const text = await until("faucet test notes", async () => {
        const is = await out.getAttribute("data-is");
        return is === "done" || is === "failed" ? out.innerText() : undefined;
      });
      assert.match(text, /Two notes were paid/i);
    })());
    step("funded shielded notes via faucet");
  }

  // Wait until Your notes reflects at least one live unspent shielded note
  await until("live shielded note in wallet", async () => {
    const showBtn = page.getByRole("button", { name: "Show my notes", exact: true });
    if (await showBtn.isVisible().catch(() => false)) {
      await approveAllWhile(showBtn.click().then(() => new Promise(r => setTimeout(r, 800))));
    }
    const items = await page.getByRole("region", { name: "Your notes", exact: true }).locator("li:not([data-spent]) strong").allInnerTexts().catch(() => []);
    return items.length > 0 && items;
  });

  // --- Phase 4B: Drive confidential FlowCurveOrder swap end-to-end ---
  const beforeSwap = await fetchJson(`${nodeUrl}/state`);
  await flowPanel.getByLabel("Escrowed note size").fill(SWAP_AMOUNT_SOL);
  const flowGo = flowPanel.locator(".go", { has: submitFlowBtn });
  const flowOut = flowGo.locator(".outcome");
  const swapStart = Date.now();

  const { outcome: swapOutcomeText } = await approveAllWhile((async () => {
    await submitFlowBtn.click();
    const text = await until("FlowCurveOrder swap settlement", async () => {
      const is = await flowOut.getAttribute("data-is");
      return is === "done" || is === "failed" ? flowOut.innerText() : undefined;
    });
    assert.equal(await flowOut.getAttribute("data-is"), "done", `FlowCurveOrder swap failed: ${text}`);
    return text;
  })(), /Submit a shielded flow order/i);

  const afterSwap = await fetchJson(`${nodeUrl}/state`);
  const spentAdvanced = (afterSwap.of?.spent?.length ?? 0) > (beforeSwap.of?.spent?.length ?? 0);
  const windowAdvanced = (afterSwap.window?.length ?? 0) > (beforeSwap.window?.length ?? 0);
  const poolChanged = BigInt(afterSwap.pool.lamports) !== BigInt(beforeSwap.pool.lamports);
  assert.ok(
    spentAdvanced || windowAdvanced || poolChanged,
    `expected node /state to record confidential FlowCurve swap (spentAdvanced=${spentAdvanced}, windowAdvanced=${windowAdvanced}, poolChanged=${poolChanged})`,
  );
  if (wireObserved.swapBodies.length > 0) {
    const pkt = wireObserved.swapBodies.at(-1);
    assert.ok(pkt.flowCiphertext && pkt.spend && pkt.epochKey && pkt.keeperCap, "POST /swap payload must contain flowCiphertext, spend proof, epochKey, and keeperCap");
  }
  if (SHOTS) await page.screenshot({ path: join(SHOTS, "02-after-flow-swap.png"), fullPage: true });
  step(`confidential FlowCurveOrder proved in browser & accepted in ${((Date.now() - swapStart) / 1000).toFixed(1)} s: ${swapOutcomeText.replace(/\s+/g, " ").trim()}`);

  // --- Phase 4C: Drive real single-use GGM sealed envelope (`sealed_gg_envelope`) via @name registration ---
  if (!SKIP_ENVELOPE) {
    const demoHandle = `flowdemo${Date.now().toString(36).slice(-6)}`;
    await page.goto(`${stageUrl}/#/names`);
    const takePanel = page.getByRole("region", { name: /Take a name|Your name/ });
    await takePanel.waitFor();
    await takePanel.getByLabel(/Name|Another name/).fill(demoHandle);
    const takeBtn = takePanel.getByRole("button", { name: "Take it", exact: true });
    const nameGo = takePanel.locator(".go", { has: takeBtn });
    const nameOut = nameGo.locator(".outcome");
    const envStart = Date.now();

    await approveAllWhile((async () => {
      await takeBtn.click();
      const text = await until("GGM sealed envelope @name settlement", async () => {
        const is = await nameOut.getAttribute("data-is");
        return is === "done" || is === "failed" ? nameOut.innerText() : undefined;
      });
      assert.equal(await nameOut.getAttribute("data-is"), "done", `sealed envelope @name failed: ${text}`);
      return text;
    })(), /Take a name/i);

    assert.ok(wireObserved.ticketRequests > 0, "expected browser/wallet to fetch GET /ggm/ticket for single-use GGM envelope");
    assert.ok(
      wireObserved.sealedEnvelopeBodies.some(b => b.kind === "sealed_gg_envelope" && typeof b.envelope_wire_hex === "string" && b.envelope_wire_hex.length > 64),
      "expected POST /submit with kind='sealed_gg_envelope' and non-empty envelope_wire_hex",
    );
    await takePanel.getByText(`@${demoHandle}`).waitFor();
    if (SHOTS) await page.screenshot({ path: join(SHOTS, "03-sealed-envelope-name.png"), fullPage: true });
    step(`single-use GGM sealed_gg_envelope submitted & settled (@${demoHandle}) in ${((Date.now() - envStart) / 1000).toFixed(1)} s`);
  }

  assert.deepEqual(consoleErrors, [], `unexpected browser/extension console errors:\n${consoleErrors.join("\n")}`);
  console.log("Proof-settled FlowCurve swap, GGM sealed envelope, HORNET relays & wallet-ext browser gate: ok");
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
