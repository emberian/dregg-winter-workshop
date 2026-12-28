// SPDX-License-Identifier: AGPL-3.0-or-later
// End-to-end Playwright browser journey for frozen-vault recovery (`#/you/escape`):
//   1. Passkey wallet (Chromium CDP WebAuthn CTAP2_1 virtual authenticator with hmac-secret PRF)
//      with SOL + bridged SPL tokens + private notes + un-opened payment link, on two networks.
//      On the first one light client is left, and one button takes everything out by what it
//      says. On the second that stops too, the page is loaded again, and one button takes
//      everything out by the last state that a follower left and Solana alone.
//   2. Recovery-code wallet with an unopened SOL + SPL payment, with ALL nodes
//      stopped (SSQZODA1 with an SSQEXIT1 trailer replayed inside escape.wasm).
//   3. Verifies `escape.wasm` is lazy-loaded only on `#/you/escape`, verifies preview & cost
//      display, presses the one-click withdraw button, asserts SOL + bridged tokens arrive at
//      the destination Solana address & ATA on real L1 SBF programs, asserts a second try is
//      refused, and verifies zero-secret passkey bundle export for `solana-squared escape --bundle`.
//
// The custody fixture stages the initial batch with settle_unproved. The
// five-producer proof-settled walk is frozen-network.mjs.
//
// Usage:
//   NODE_PATH=~/tools/playwright/node_modules node dreggference/web/scripts/frozen-escape-journey.mjs \
//     --stage-bin <path/to/frozen_escape_stage> --cli-bin <path/to/solana-squared> [--dist DIR]
import assert from "node:assert/strict";
import { execFileSync, spawn } from "node:child_process";
import { createRequire } from "node:module";
import { mkdir, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { preview } from "vite";

const { chromium } = createRequire(import.meta.url)("playwright");
const here = fileURLToPath(new URL(".", import.meta.url));
const webRoot = resolve(here, "..");
const arg = name => {
  const i = process.argv.indexOf(name);
  return i >= 0 ? process.argv[i + 1] : undefined;
};

const STAGE_BIN = arg("--stage-bin") ?? process.env.FROZEN_STAGE_BIN;
const CLI_BIN = arg("--cli-bin") ?? process.env.SOLANA_SQUARED_BIN;
const DIST = arg("--dist") ?? join(webRoot, "dist");
const RECORD_DIR = arg("--record") ?? process.env.FROZEN_RECORD_DIR;
if (RECORD_DIR) await mkdir(RECORD_DIR, { recursive: true });
let shotSeq = 0;
const snap = async (page, name) => {
  if (RECORD_DIR) {
    const file = join(RECORD_DIR, `${String(++shotSeq).padStart(2, "0")}-${name}.png`);
    await page.screenshot({ path: file, fullPage: true }).catch(() => {});
  }
};
if (!STAGE_BIN) {
  console.error("Usage: node dreggference/web/scripts/frozen-escape-journey.mjs --stage-bin <bin> [--cli-bin <solana-squared>] [--dist DIR]");
  process.exit(2);
}

const began = Date.now();
const step = msg => console.log(((Date.now() - began) / 1000).toFixed(1).padStart(6) + " s  " + msg);

async function postJson(url, body) {
  const r = await fetch(url, {
    method: "POST",
    headers: { "content-type": "application/json" },
    body: JSON.stringify(body),
  });
  const j = await r.json();
  if (!r.ok || j.error) throw new Error(`${url}: ${j.error ?? "HTTP " + r.status}`);
  return j;
}

async function rpcBalance(rpcUrl, addr) {
  const j = await postJson(rpcUrl, { jsonrpc: "2.0", id: 1, method: "getBalance", params: [addr, { commitment: "confirmed" }] });
  return BigInt(j.result.value);
}

async function rpcTokenBalance(rpcUrl, ata) {
  const j = await postJson(rpcUrl, { jsonrpc: "2.0", id: 1, method: "getAccountInfo", params: [ata, { encoding: "base64", commitment: "confirmed" }] });
  if (!j.result.value) return 0n;
  const buf = Buffer.from(j.result.value.data[0], "base64");
  if (buf.length < 72) return 0n;
  return buf.readBigUInt64LE(64);
}

const soFar = async (rpcUrl, to, ata) => {
  const [lamports, units] = await Promise.all([rpcBalance(rpcUrl, to), rpcTokenBalance(rpcUrl, ata)]);
  return { lamports, units, text: `${Number(lamports) / 1e9} SOL and ${Number(units) / 1e6} bridged tokens` };
};

/** A strip under the page that says what the recording shows. Only a recording has it. */
async function caption(page, text) {
  step(`[recording] ${text}`);
  if (!RECORD_DIR) return;
  await page.evaluate(t => {
    let el = document.getElementById("recording-caption");
    if (!el) {
      el = document.createElement("div");
      el.id = "recording-caption";
      el.style.cssText = "position:fixed;left:0;right:0;bottom:0;z-index:99999;background:#111;color:#fff;font:15px/1.45 system-ui,sans-serif;padding:10px 18px;pointer-events:none";
      document.body.append(el);
      document.body.style.paddingBottom = "90px";
    }
    el.textContent = t;
  }, text);
  await page.waitForTimeout(2_500);
}

/** Say each change of what the destination holds on Solana, until `stop()`. */
function watch(rpcUrl, to, ata, page) {
  let on = true;
  const changes = [];
  const done = (async () => {
    let last = await soFar(rpcUrl, to, ata);
    while (on) {
      await new Promise(r => setTimeout(r, 300));
      const now = await soFar(rpcUrl, to, ata);
      if (now.lamports !== last.lamports || now.units !== last.units) {
        changes.push({ lamports: now.lamports - last.lamports, units: now.units - last.units });
        step(`Solana: the destination has ${now.text} (+${now.lamports - last.lamports} lamports, +${now.units - last.units} token units)`);
        if (RECORD_DIR && page) await page.evaluate(t => { const el = document.getElementById("recording-caption"); if (el) el.textContent = t; }, `Solana now shows ${now.text} at the destination.`).catch(() => {});
        last = now;
      }
    }
  })();
  return async () => { on = false; await done; return changes; };
}

/** Go to the door and open the wallet by its passkey where it has locked. */
async function openDoor(page, siteUrl) {
  const field = page.getByLabel(/Solana destination address/i);
  const opens = page.getByRole("button", { name: /Open it with your passkey|Open my account/i });
  await page.goto(`${siteUrl}/#/you/escape`);
  await field.or(opens).first().waitFor({ timeout: 30_000 });
  if (!await field.isVisible()) await opens.first().click();
  await field.waitFor({ timeout: 60_000 });
}

/** Close the context and give its recording a name. */
async function keepVideo(ctx, page, name) {
  const video = page.video();
  await ctx.close();
  if (RECORD_DIR && video) await video.saveAs(join(RECORD_DIR, `${name}.webm`));
}

async function enablePasskey(context, page) {
  const cdp = await context.newCDPSession(page);
  await cdp.send("WebAuthn.enable", { enableUI: false });
  await cdp.send("WebAuthn.addVirtualAuthenticator", {
    options: {
      protocol: "ctap2",
      ctap2Version: "ctap2_1",
      transport: "internal",
      hasResidentKey: true,
      hasUserVerification: true,
      isUserVerified: true,
      automaticPresenceSimulation: true,
      hasPrf: true,
    },
  });
}

let tmp = null;
let stageProc = null;
let viteServer = null;
let browser = null;

async function close() {
  if (browser) await browser.close().catch(() => {});
  if (viteServer) await viteServer.httpServer?.close?.();
  if (stageProc) stageProc.kill("SIGTERM");
  if (tmp) await rm(tmp, { recursive: true, force: true }).catch(() => {});
  browser = viteServer = stageProc = tmp = null;
}

/** The journeys of one network. `light`: whether its last light client goes on. */
async function journeys(light) {
  tmp = await mkdtemp(join(tmpdir(), "solana2-frozen-journey-"));
  // 1. Launch staged localnet harness (real LiteSVM L1 RPC + vault_node.so + escape_item.so + dsig_solana_sbf.so + SPL mint).
  stageProc = spawn(STAGE_BIN, ["--dir", tmp], { stdio: ["ignore", "pipe", "inherit"] });
  const readyLine = await new Promise((resolveReady, rejectReady) => {
    let buf = "";
    function ready(chunk) {
      buf += chunk.toString("utf8");
      const nl = buf.indexOf("\n");
      if (nl < 0) return;
      stageProc.stdout.off("data", ready);
      resolveReady(buf.slice(0, nl));
    }
    stageProc.stdout.on("data", ready);
    stageProc.once("exit", code => rejectReady(new Error(`stage harness exited early (${code})`)));
  });
  const stage = JSON.parse(readyLine);
  step(`staged L1 RPC at ${stage.rpcUrl}, light client at ${stage.lightUrl}, control at ${stage.controlUrl}`);

  // 2. Serve built web app via Vite preview proxying /node to the staged light client.
  viteServer = await preview({
    root: webRoot,
    configFile: join(webRoot, "vite.config.ts"),
    logLevel: "error",
    build: { outDir: DIST },
    preview: {
      host: "127.0.0.1",
      port: 0,
      strictPort: false,
      proxy: {
        "/node": { target: stage.lightUrl, changeOrigin: true, rewrite: p => p.replace(/^\/node/, "") },
      },
    },
  });
  // A passkey is for a name, and an address is none.
  const siteUrl = `http://localhost:${viteServer.httpServer.address().port}`;
  step(`web app at ${siteUrl}`);

  browser = await chromium.launch({ headless: true });

  // =========================================================================
  // JOURNEY A: Passkey wallet + ONE surviving light client (all producers OFF)
  // =========================================================================
  {
    const ctxOpts = { viewport: { width: 1280, height: 900 } };
    if (RECORD_DIR) ctxOpts.recordVideo = { dir: RECORD_DIR, size: { width: 1280, height: 900 } };
    const ctx = await browser.newContext(ctxOpts);
    const page = await ctx.newPage();
    await enablePasskey(ctx, page);

    page.on("pageerror", e => console.error(`page error: ${e.message}`));
    page.on("console", m => { if (m.type() === "error" && !/Failed to load resource/.test(m.text())) console.error(`console: ${m.text().slice(0, 400)}`); });
    const wasmFetches = [];
    page.on("request", req => {
      if (req.url().includes(".wasm")) wasmFetches.push(req.url());
    });

    await page.goto(`${siteUrl}/#/you`, { waitUntil: "networkidle" });
    await page.getByRole("button", { name: /passkey/i }).first().click();
    await page.waitForSelector('a[href="#/you/keys"], [data-way-out]', { timeout: 30_000 });
    assert.ok(
      !wasmFetches.some(u => u.includes("escape")),
      `escape.wasm must stay lazy until #/you/escape is opened; saw ${wasmFetches.join(", ")}`,
    );
    step("passkey wallet created; confirmed escape.wasm NOT fetched during normal wallet open");

    // Read the passkey wallet's public addresses directly from the page and ask the harness to fund + freeze it.
    await page.goto(`${siteUrl}/#/you/keys`, { waitUntil: "networkidle" });
    await page.waitForSelector("[data-wallet-solana-address]", { timeout: 20_000 });
    const passkeySolAddr = (await page.locator("[data-wallet-solana-address]").getAttribute("data-wallet-solana-address"))?.trim() ?? "";
    assert.ok(passkeySolAddr.length >= 32, "expected passkey wallet Solana address");

    await page.goto(`${siteUrl}/#/you/escape`, { waitUntil: "networkidle" });
    await page.locator("[data-escape-l2-addr]:not([data-escape-otk-vk=\"\"]):not([data-escape-note-addr=\"\"])").waitFor({ timeout: 20_000 });
    const l2El = page.locator("[data-escape-l2-addr]");
    const passkeyL2Hex = await l2El.getAttribute("data-escape-l2-addr");
    const passkeyVkHex = await l2El.getAttribute("data-escape-otk-vk");
    const passkeyNoteAddrHex = await l2El.getAttribute("data-escape-note-addr");
    assert.match(passkeyL2Hex ?? "", /^[0-9a-f]{64}$/, "expected passkey L2 address hex");
    assert.ok((passkeyNoteAddrHex?.length ?? 0) >= 2048, "expected passkey diversified note address hex");

    const funded = await postJson(`${stage.controlUrl}/fund-and-freeze`, {
      mode: "passkey",
      solanaAddress: passkeySolAddr,
      l2AddressHex: passkeyL2Hex,
      oneTimeVkHex: passkeyVkHex,
      noteAddressHex: passkeyNoteAddrHex,
      stopSequencers: true,
    });
    step(`passkey funded & vault frozen (SOL=${funded.sol}, token=${funded.tokens}, notes=${funded.notesCount}, link=${funded.linkSeed.slice(0, 12)}…); all producers OFF, 1 light client left`);

    // Load the page again: the vault is frozen and no producer answers.
    await page.reload();
    await openDoor(page, siteUrl);
    await caption(page, "The vault is frozen. Every producer and prover is off. One light client is left, and it says what this wallet has.");

    // Paste the un-opened payment link and set destination to a fresh Solana address.
    await page.getByLabel(/Solana destination address/i).fill(funded.destination);
    await page.getByLabel(/Extra payment link seeds/i).fill(funded.linkSeed);
    await page.getByRole("button", { name: /Inspect recoverable balances/i }).click();

    await page.waitForSelector('[data-escape-account="true"]', { timeout: 30_000 });
    assert.equal(await page.locator("[data-escape-source]").getAttribute("data-escape-source"), "light");
    await snap(page, "passkey-preview");
    assert.ok(
      wasmFetches.some(u => u.includes("escape")),
      "escape.wasm must be loaded on demand when #/you/escape inspects balances",
    );
    const doorText = await page.locator('[data-escape-door="true"]').innerText();
    assert.match(doorText, /Vault frozen/i);
    assert.match(doorText, /Estimated L1 fees/i);
    assert.match(doorText, /Temporary refundable rent/i);
    assert.match(doorText, /Bridged token/i);
    step("passkey preview verified: SOL + bridged tokens + private notes + payment link + L1 cost");

    // Export zero-secret signed bundle first and verify no secret fields exist!
    const [download] = await Promise.all([
      page.waitForEvent("download"),
      page.getByRole("button", { name: /Export signed bundle for CLI/i }).click(),
    ]);
    const bundlePath = join(tmp, "passkey-bundle.json");
    await download.saveAs(bundlePath);
    const bundle = JSON.parse(await readFile(bundlePath, "utf8"));
    assert.equal(bundle.version, "ssq-frozen-escape/v1");
    assert.ok(bundle.accounts.length >= 1, "bundle includes signed account escape");
    assert.ok(bundle.links.length >= 1, "bundle includes signed payment link escape");
    assert.equal(bundle.links[0].unmade_hex?.length, 210, "unmade link carries 105-byte unmade_hex (W4)");
    assert.equal(bundle.notes.length, 2, "bundle includes both SOL and bridged-token proved note escapes");
    const rawBundle = JSON.stringify(bundle);
    assert.ok(
      !rawBundle.includes("spend_key")
      && !rawBundle.includes("secret")
      && !rawBundle.includes("prf")
      && !rawBundle.includes(funded.linkSeed),
      "bundle must never leak secrets or raw link seed",
    );
    step(`passkey zero-secret bundle exported (${bundle.accounts.length} acct, ${bundle.links.length} unmade link, ${bundle.notes.length} notes)`);

    if (!light) {
      // Reload with the passkey, the follower's exit.ssq file and Solana.
      await postJson(`${stage.controlUrl}/stop-all-nodes`, {});
      assert.equal((await fetch(`${stage.lightUrl}/light/notes`)).status, 503, "the light client has stopped");
      await page.reload();
      await openDoor(page, siteUrl);
      await caption(page, "Now the last node is off too. Left are this browser, its passkey, the last state of the network that a follower left, and Solana.");
      await page.getByLabel(/Solana destination address/i).fill(funded.destination);
      await page.getByLabel(/Surviving light client URL/i).fill("");
      await page.getByLabel(/Extra payment link seeds/i).fill(funded.linkSeed);
      await page.locator('input[data-zoda-input="true"]').setInputFiles(funded.exitFilePath);
      await page.getByRole("button", { name: /Inspect recoverable balances/i }).click();
      await page.waitForSelector('[data-escape-notes="true"]', { timeout: 60_000 });
      assert.equal(await page.locator("[data-escape-source]").getAttribute("data-escape-source"), "file");
      await page.locator('[data-escape-account="true"]').scrollIntoViewIfNeeded();
      await snap(page, "passkey-no-node-preview");
      const alone = await page.locator('[data-escape-door="true"]').innerText();
      assert.match(alone, /The network’s last state \(exit\.ssq/);
      assert.match(alone, /Bridged token/i);
      assert.equal(await page.locator('[data-escape-notes="true"] li').count(), 2, "the private notes of SOL and of the token are read without a node");
    }

    // One button takes everything out.
    const before = await soFar(stage.rpcUrl, funded.destination, funded.destinationAta), solBefore = before.lamports;
    assert.equal(before.units, 0n);
    await caption(page, `Before: Solana shows ${before.text} at the destination. One button takes out the account, the payment link and both private notes.`);
    const stopWatching = watch(stage.rpcUrl, funded.destination, funded.destinationAta, page);
    let changes;
    try {
      await page.getByRole("button", { name: /Sign and withdraw all to Solana/i }).click();
      await page.waitForSelector('[data-escape-done="true"], [data-escape-failures="true"]', { timeout: 600_000 });
    } finally {
      changes = await stopWatching();
      await snap(page, "passkey-withdrawn");
      step(`the page's word: ${(await page.locator('[data-escape-failures="true"], [data-escape-done="true"]').allInnerTexts()).join(" | ").slice(0, 1_500)}`);
    }
    assert.equal(await page.locator('[data-escape-failures="true"]').count(), 0, "nothing of the withdrawal failed");

    const solAfter = await rpcBalance(stage.rpcUrl, funded.destination);
    const tokAfter = await rpcTokenBalance(stage.rpcUrl, funded.destinationAta);
    assert.equal(
      solAfter - solBefore,
      BigInt(funded.expectedTotalSol),
      `destination SOL must match exact sum of account + link + SOL note (${funded.expectedTotalSol})`,
    );
    assert.equal(
      tokAfter,
      BigInt(funded.expectedTotalTokens),
      `destination ATA must receive exact bridged tokens (${funded.expectedTotalTokens})`,
    );
    step(`with a passkey and ${light ? "one light client" : "no node"}: SOL +${solAfter - solBefore}, bridged tokens=${tokAfter}, in ${changes.length} payments`);
    await page.locator('[data-escape-done="true"]').scrollIntoViewIfNeeded();
    await caption(page, `After: Solana shows ${Number(solAfter) / 1e9} SOL and ${Number(tokAfter) / 1e6} bridged tokens at the destination. Before: ${before.text}.`);

    // Second attempt must show everything already withdrawn.
    const afterText = await page.locator('[data-escape-door="true"]').innerText();
    assert.match(afterText, /Already withdrawn|No unpaid items remain/i);

    // Verify CLI --bundle is idempotent (U5): second run succeeds cleanly (exit 0) and pays 0 additional SOL or tokens!
    if (CLI_BIN && funded.manifestPath && funded.payerKeyPath) {
      const cliOut = execFileSync(CLI_BIN, [
        "escape",
        "--manifest", funded.manifestPath,
        "--payer-key", funded.payerKeyPath,
        "--bundle", bundlePath,
      ], { encoding: "utf8", stdio: "pipe" });
      const solAfterCli = await rpcBalance(stage.rpcUrl, funded.destination);
      const tokAfterCli = await rpcTokenBalance(stage.rpcUrl, funded.destinationAta);
      assert.equal(solAfterCli, solAfter, "idempotent CLI --bundle retry must pay 0 additional SOL");
      assert.equal(tokAfterCli, tokAfter, "idempotent CLI --bundle retry must pay 0 additional tokens");
      step(`verified idempotent CLI --bundle replay (exit 0, 0 extra paid): ${cliOut.trim().slice(0, 80)}`);
    }
    await keepVideo(ctx, page, light ? "frozen-exit-light-client" : "frozen-exit");
  }

  if (light) return;

  // =========================================================================
  // JOURNEY B: Recovery-code wallet + ZERO NODES (coded ZODA stripes file!)
  // =========================================================================
  {
    const ctxOpts = { viewport: { width: 1280, height: 900 } };
    if (RECORD_DIR) ctxOpts.recordVideo = { dir: RECORD_DIR, size: { width: 1280, height: 900 } };
    const ctx = await browser.newContext(ctxOpts);
    const page = await ctx.newPage();
    await postJson(`${stage.controlUrl}/start-light`, {});
    await page.goto(`${siteUrl}/#/you`, { waitUntil: "networkidle" });
    // This browser has seen the network once, and keeps what it pinned. Then every node stops, the page is loaded again, and the recovery code is given at the door.
    await page.waitForFunction(() => Object.keys(localStorage).some(k => k.startsWith("solana2/last-network/")), undefined, { timeout: 20_000 });
    const seeded = await postJson(`${stage.controlUrl}/prepare-zoda-recovery`, {});
    await postJson(`${stage.controlUrl}/stop-all-nodes`, {});
    assert.equal((await fetch(`${stage.lightUrl}/network`)).status, 503, "no node answers");
    await page.goto(`${siteUrl}/#/you/escape`);
    await page.reload();
    await page.getByLabel(/Recovery code/i).fill(seeded.recoveryCode);
    await page.getByRole("button", { name: /Open the account of this code/i }).click();
    await page.getByLabel(/Solana destination address/i).waitFor({ timeout: 60_000 });
    step("every node is off, and the recovery code opened the wallet at the door");
    await caption(page, "Another wallet, by its recovery code, with every node off. This time the connection to Solana drops in the middle.");
    await page.getByLabel(/Solana destination address/i).fill(seeded.destination);
    await page.getByLabel(/Surviving light client URL/i).fill("");
    await page.locator('input[data-zoda-input="true"]').setInputFiles(seeded.zodaFilePath);
    await page.getByRole("button", { name: /Inspect recoverable balances/i }).click();

    await page.waitForSelector('[data-escape-account="true"]', { timeout: 30_000 });
    assert.equal(await page.locator("[data-escape-source]").getAttribute("data-escape-source"), "file");
    await snap(page, "zoda-preview");
    const txt = await page.locator('[data-escape-door="true"]').innerText();
    assert.match(txt, /Coded ZODA stripes/i);
    assert.match(txt, /Bridged token/i);

    // Z1 live resume test: interrupt the 2nd sendTransaction (right after Open one-time consent run lands!),
    // confirm Resume + Reclaim buttons appear, clear fault, and Resume cleanly with zero leaked temp rent!
    let sendCount = 0;
    let injectedFault = false;
    const toSolana = u => u.href.startsWith(stage.rpcUrl);
    await page.route(toSolana, async route => {
      const post = route.request().postData() ?? "";
      if (post.includes('"sendTransaction"')) {
        sendCount++;
        if (sendCount === 2 && !injectedFault) {
          injectedFault = true;
          await route.fulfill({
            status: 200,
            contentType: "application/json",
            body: JSON.stringify({ jsonrpc: "2.0", id: 1, error: { code: -32000, message: "simulated dropped tx after consent open" } }),
          });
          return;
        }
      }
      await route.continue();
    });

    const solBefore = await rpcBalance(stage.rpcUrl, seeded.destination);
    assert.equal(await rpcTokenBalance(stage.rpcUrl, seeded.destinationAta), 0n);
    await page.getByRole("button", { name: /Sign and withdraw all to Solana/i }).click();
    await page.waitForSelector('[data-escape-failures="true"]', { timeout: 60_000 });
    assert.ok(injectedFault, "expected simulated RPC fault on 2nd tx");
    await page.unroute(toSolana);
    await caption(page, "One transaction was dropped after the one-time key was opened on Solana. The page keeps what it signed, and goes on from there.");
    await page.getByRole("button", { name: /Resume withdrawal to Solana/i }).click();
    await page.waitForSelector('[data-escape-done="true"]', { timeout: 120_000 });
    await snap(page, "zoda-withdrawn");

    const solAfter = await rpcBalance(stage.rpcUrl, seeded.destination);
    const tokAfter = await rpcTokenBalance(stage.rpcUrl, seeded.destinationAta);
    assert.equal(
      solAfter - solBefore,
      BigInt(seeded.expectedTotalSol),
      `ZODA unmade account SOL must match exact funded amount (${seeded.expectedTotalSol})`,
    );
    assert.equal(
      tokAfter,
      BigInt(seeded.expectedTotalTokens),
      `ZODA destination ATA must receive exact bridged tokens (${seeded.expectedTotalTokens})`,
    );
    step(`recovery-code zero-node ZODA browser withdrawal landed on L1! SOL +${solAfter - solBefore}, bridged tokens=${tokAfter}`);
    await keepVideo(ctx, page, "frozen-exit-interrupted");
  }

}

try {
  await journeys(true);
  await close();
  await journeys(false);
  step("every way out of the frozen vaults paid what it should");
} catch (e) {
  for (const p of browser?.contexts().flatMap(c => c.pages()) ?? []) {
    console.error(`the page at ${p.url()} says:\n${(await p.locator("body").innerText().catch(() => "")).slice(0, 3_000)}`);
    await snap(p, "failed");
  }
  throw e;
} finally {
  await close();
}
