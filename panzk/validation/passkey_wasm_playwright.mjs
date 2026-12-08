// Live end-to-end check: a real Chromium CTAP2 virtual authenticator (`hasPrf: true`) signs, and
// panzk_passkey.wasm proves, verifies, seals/recovers structured DRGSNAP1 session snapshots, and
// packs/verifies DRGDEL02 DelegationBundles with 184 B DRGTAB01 (DVCH0001 PayWord) vouchers inside
// a Web Worker, plus inspects live Solana Devnet accounts on Dn9oFTTPeNFbHBmgBUZPr97NPVv3XkcfAFrKPUN9u3En.
//
// Run:
//   PLAYWRIGHT_PATH=/path/to/playwright node validation/passkey_wasm_playwright.mjs [Everyday80|Standard128|both]
import http from "node:http";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const playwrightSpec = process.env.PLAYWRIGHT_PATH || "playwright";
async function loadPlaywright(spec) {
  if (!path.isAbsolute(spec)) return import(spec);
  const file = fs.statSync(spec).isDirectory() ? path.join(spec, "node_modules", "playwright", "index.mjs") : spec;
  return import(pathToFileURL(file).href);
}
const { chromium } = await loadPlaywright(playwrightSpec);

const docs = path.join(path.dirname(fileURLToPath(import.meta.url)), "..", "docs");
const types = { ".html": "text/html", ".js": "text/javascript", ".css": "text/css", ".wasm": "application/wasm" };
const server = http.createServer((req, res) => {
  const file = path.join(docs, req.url === "/" ? "index.html" : decodeURIComponent(req.url.split("?")[0]));
  if (!file.startsWith(docs) || !fs.existsSync(file)) { res.writeHead(404).end(); return; }
  res.writeHead(200, { "content-type": types[path.extname(file)] ?? "application/octet-stream" });
  fs.createReadStream(file).pipe(res);
});
await new Promise((r) => server.listen(0, "127.0.0.1", r));
const port = server.address().port;

const runs = Number(process.env.RUNS ?? 1);
const tiers = process.argv[2] === "both" ? ["Everyday80", "Standard128"] : [process.argv[2] ?? "Everyday80"];
const browser = await chromium.launch({ args: ["--host-resolver-rules=MAP localhost 127.0.0.1"] });
const page = await browser.newPage();
const consoleErrors = [];
page.on("console", (m) => { if (m.type() === "error") consoleErrors.push(m.text()); });
page.on("pageerror", (e) => consoleErrors.push(String(e)));
const client = await page.context().newCDPSession(page);
await client.send("WebAuthn.enable");
await client.send("WebAuthn.addVirtualAuthenticator", {
  options: { protocol: "ctap2", transport: "internal", hasResidentKey: true, hasUserVerification: true, isUserVerified: true, hasPrf: true },
});

// WebAuthn RP IDs cannot be IP addresses; `localhost` is mapped to the 127.0.0.1 server above.
await page.goto(`http://localhost:${port}/#studio`);
await page.waitForFunction(() => window.passkeyStudio && window.passkeyStudio.maxClientDataJSON, null, { timeout: 60000 });
const check = (cond, msg) => { if (!cond) { console.error("FAIL:", msg); process.exitCode = 1; } else console.log("ok:", msg); };

await page.click("#studio-create");
await page.waitForFunction(() => window.passkeyStudio.credential || window.passkeyStudio.errors.length, null, { timeout: 30000 });

const results = [];
for (const tier of tiers) {
  await page.selectOption("#studio-tier", tier);
  for (let run = 1; run <= runs; run++) {
    await page.evaluate(() => { window.passkeyStudio.last = null; });
    await page.click("#studio-prove");
    await page.waitForFunction((t) => window.passkeyStudio.errors.length || (window.passkeyStudio.last && window.passkeyStudio.last.tier === t && window.passkeyStudio.last.verified !== undefined), tier, { timeout: 600000 });
    const m = await page.evaluate(() => { const l = window.passkeyStudio.last; return l && { proveMs: Math.round(l.proveMs), verifyMs: Math.round(l.verifyMs), kb: +(l.proof.length / 1024).toFixed(1), cdjLen: l.cdjLen, verified: l.verified }; });
    console.log(`${tier} run ${run}/${runs}:`, JSON.stringify(m));
  }
  const errs = await page.evaluate(() => window.passkeyStudio.errors);
  if (errs.length) { console.error("FAIL: studio errors:", errs, await page.textContent("#studio-log")); process.exit(1); }
  await page.click("#studio-tamper-proof");
  await page.waitForFunction(() => window.passkeyStudio.last.tampered_proof !== undefined, null, { timeout: 120000 });
  await page.click("#studio-tamper-challenge");
  await page.waitForFunction(() => window.passkeyStudio.last.tampered_challenge !== undefined, null, { timeout: 120000 });
  const r = await page.evaluate(() => {
    const l = window.passkeyStudio.last;
    return { tier: l.tier, proofBytes: l.proof.length, proveMs: l.proveMs, verifyMs: l.verifyMs, verified: l.verified,
      cdjLen: l.cdjLen, tamperedProof: l.tampered_proof, tamperedChallenge: l.tampered_challenge, errors: window.passkeyStudio.errors };
  });
  results.push(r);
  console.log(JSON.stringify(r));
  check(r.verified === true, `${tier} proof verifies in wasm`);
  check(r.tamperedProof === false, `${tier} proof with one flipped bit is rejected`);
  check(r.tamperedChallenge === false, `${tier} proof against a flipped challenge is rejected`);
  check(r.errors.length === 0, `${tier} studio reported no errors`);
  if (tier === "Everyday80") check(r.proofBytes > 150_000 && r.proofBytes < 260_000, `Everyday80 proof is ~194 KB (${(r.proofBytes / 1024).toFixed(1)} KB)`);
  if (tier === "Standard128") check(r.proofBytes > 280_000 && r.proofBytes < 400_000, `Standard128 proof is ~328 KB (${(r.proofBytes / 1024).toFixed(1)} KB)`);
}

// Configure custom residual-steering vector + conversation prefix before Tap #1:
await page.fill("#studio-steer-layer", "20");
await page.fill("#studio-steer-gain", "1.50");
await page.fill("#studio-steer-label", "aurora-proof-steer-v1");
await page.fill("#studio-steer-coords", "320,-192,128,-64,512,-256,48,-16");
await page.fill("#studio-kv-prefix", "system: dreggference devnet session\nuser: explain circle-p256");
await page.fill("#studio-kv-tokens", "2048");

const tapOnce = async (n, tierName) => {
  await page.selectOption("#studio-tier", tierName);
  await page.evaluate(() => { window.passkeyStudio.tap = null; });
  await page.click("#studio-tap");
  await page.waitForFunction(() => window.passkeyStudio.tap || window.passkeyStudio.errors.length, null, { timeout: 600000 });
  const errs = await page.evaluate(() => window.passkeyStudio.errors);
  if (errs.length) { console.error("FAIL: studio errors:", errs, await page.textContent("#studio-log")); process.exit(1); }
  const t = await page.evaluate(() => window.passkeyStudio.tap);
  console.log(`one tap #${n} (${tierName}):`, JSON.stringify(t));
  return t;
};

const tap1Tier = tiers[0];
const tap2Tier = tiers[tiers.length - 1];

// Tap #1: delegate pk_chan, emit monotonic DRGTAB01 ticks (tick 1..3, cum_fee 7500), seal DRGSNAP1, export DRGDEL02.
const first = await tapOnce(1, tap1Tier);
check(first.returning === false, "Tap #1 opens a fresh delegation epoch");
check(first.prfBytes === 32, "CTAP2 virtual authenticator returned a 32-byte prf output");
check(first.tick === 3 && first.cumFee === 7500 && first.rollbackRejected === true, "Tap #1 emitted monotonic DRGTAB01 tick=1..3 (cum_fee=7500) and refused tick replay");
check(first.frameBytes === 108 && first.voucherBindingBytes === 184 && first.voucherVerified === true && first.voucherWrongRootAccepted === false, "108 B DTIK0001 / 184 B DVCH0001 DRGTAB01 PayWord voucher verifies against pay_root");
check(first.emitUsEach < 1000, `10,000 DRGTAB01 PayWord ticks emitted in WASM at ${first.emitUsEach.toFixed(1)} µs/tick`);
check(first.vaultRoundtrip === true && first.vaultTamperRejected === true && first.snapshotRevision === 1, "DRGSNAP1 v1 snapshot seals, reopens, and rejects bit-flip tampering");
check(first.delegationVerified === true && first.bundleVerified === true, `Tap #1 ${tap1Tier} DRGDEL02 DelegationBundle (${(first.bundleBytes / 1024).toFixed(1)} KB) verifies`);
check(first.bundleEpochTamperRejected === true && first.bundleVoucherTamperRejected === true, "DRGDEL02 rejects epoch splicing and PayWord voucher tampering");

// Simulate browser close / device switch: wipe WASM linear memory AND overwrite UI steering fields
// so Tap #2 must genuinely recover steering + tab checkpoint from the PRF-sealed ciphertext!
await page.click("#studio-clear-mem");
await page.waitForFunction(() => window.passkeyStudio.memoryCleared === true, null, { timeout: 30000 });
const cleared = await page.evaluate(() => ({
  memoryCleared: window.passkeyStudio.memoryCleared,
  lockedWhileCleared: window.passkeyStudio.lockedWhileCleared,
  storedRaw: localStorage.getItem("panzk.session.v2"),
}));
check(cleared.memoryCleared === true && cleared.lockedWhileCleared === true, "chan_clear zeroized WASM session and locked snapshot vault");
check(!/prf|aurora-proof-steer|explain circle-p256/i.test(cleared.storedRaw), "persisted ciphertext envelope leaks zero prf, steering, or prompt bytes");

await page.fill("#studio-steer-layer", "1");
await page.fill("#studio-steer-gain", "0.10");
await page.fill("#studio-steer-label", "overwritten-dom-value");
await page.fill("#studio-steer-coords", "1,2");

// Tap #2: recover exact (tab_id, tick=3, cum_fee=7500) + steering vector + KV prefix HMAC hit, advance to tick=4, prove ZK!
const second = await tapOnce(2, tap2Tier);
check(second.returning === true && second.pk === first.pk && second.epoch === first.epoch, "Tap #2 restores the exact delegated session key from wrapped ciphertext");
check(second.recoveredTabIdHex === first.tabIdHex && second.recoveredTick === 3 && second.recoveredCumFee === 7500, "Tap #2 recovers exact unpaid/open DRGTAB01 (tab_id, tick=3, cum_fee=7500)");
check(second.rollbackRejected === true && second.tick === 4 && second.cumFee === 10000, "Tap #2 enforces monotonic anti-rollback and advances tab to tick=4, cum_fee=10000");
check(
  second.recoveredSteering &&
    second.recoveredSteering.layerIdx === 20 &&
    second.recoveredSteering.scaleMilli === 1500 &&
    second.recoveredSteering.label === "aurora-proof-steer-v1" &&
    JSON.stringify(second.recoveredSteering.coordsQ7) === JSON.stringify([320, -192, 128, -64, 512, -256, 48, -16]),
  "Tap #2 recovers exact private Q8.7 residual-steering vector from DRGSNAP1 ciphertext"
);
check(second.kvPrefixHit === true && second.kvPrefixHmacHex === first.kvPrefixHmacHex && second.recoveredTokenCount === 2048, "Tap #2 matches blinded conversation-prefix HMAC (2,048 cached tokens, 0 re-prefill)");
check(second.delegationVerified === true && second.bundleVerified === true && second.snapshotRevision === 2, `Tap #2 proves ${tap2Tier} delegation (${(second.proofBytes / 1024).toFixed(1)} KB) and advances DRGSNAP1 to rev 2`);

await page.click("#studio-verify-bundle");
const reVerified = await page.evaluate(() => window.passkeyStudio.bundle && window.passkeyStudio.bundle.verified);
check(reVerified === true, "Exported DRGDEL02 DelegationBundle re-verifies in WASM");

// Read-only Solana Devnet inspector checks (Mainnet-Beta block + live Devnet Dn9oFTTPeNFbHBmgBUZPr97NPVv3XkcfAFrKPUN9u3En sync):
await page.fill("#devnet-rpc-url", "https://api.mainnet-beta.solana.com");
await page.click("#devnet-sync-btn");
const mainnetBlocked = await page.evaluate(() => window.passkeyStudio.devnet);
check(mainnetBlocked.synced === false && /Mainnet-Beta/i.test(mainnetBlocked.error), "Mainnet-Beta RPC URL is strictly blocked");

await page.fill("#devnet-rpc-url", "https://api.devnet.solana.com");
await page.click("#devnet-use-studio-pda");
await page.click("#devnet-sync-btn");
await page.waitForFunction(() => window.passkeyStudio.devnet.synced || window.passkeyStudio.devnet.error, null, { timeout: 30000 });
const devnet = await page.evaluate(() => window.passkeyStudio.devnet);
console.log("solana devnet inspector:", JSON.stringify({
  synced: devnet.synced,
  slot: devnet.slot,
  genesis: devnet.genesis,
  counts: devnet.counts,
  channelLookup: devnet.channelLookup,
  error: devnet.error,
}));
check(devnet.synced === true && devnet.slot > 0, `Live Solana Devnet synced at slot ${devnet.slot}`);
check(devnet.counts && devnet.counts.ProtocolConfig >= 1 && devnet.counts.ModelRecord >= 1 && devnet.counts.OperatorBond >= 1, "Decoded live DRGCONF4, DRGMODL2 ModelManifest, and DRGOPBD4 accounts on Dn9oFTTPeNFbHBmgBUZPr97NPVv3XkcfAFrKPUN9u3En");
check(devnet.channelLookup && devnet.channelLookup.pubkey === second.channelPdaBase58, "Studio channel PDA inspected against live Solana Devnet");

check(consoleErrors.length === 0, `0 console errors${consoleErrors.length ? ": " + consoleErrors.join(" | ") : ""}`);
await browser.close();
server.close();
