// Live check: a real Chromium CTAP2 virtual authenticator signs, panzk_passkey.wasm proves and
// verifies in a worker. Serves docs/ from 127.0.0.1 only. Run:
//   node validation/passkey_wasm_playwright.mjs [Everyday80|Standard128|both]
import http from "node:http";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import os from "node:os";
import { pathToFileURL } from "node:url";

// Playwright is installed once per machine; point PLAYWRIGHT_DIR at that install (a directory holding node_modules/playwright).
const playwrightDir = process.env.PLAYWRIGHT_DIR ?? path.join(os.homedir(), "tools", "playwright");
const { chromium } = await import(pathToFileURL(path.join(playwrightDir, "node_modules", "playwright", "index.mjs")).href);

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
  options: { protocol: "ctap2", transport: "internal", hasResidentKey: true, hasUserVerification: true, isUserVerified: true },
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
  if (tier === "Everyday80") check(r.proofBytes > 150_000 && r.proofBytes < 260_000, `Everyday80 proof is ~200 KB (${(r.proofBytes / 1024).toFixed(1)} KB)`);
}
check(consoleErrors.length === 0, `0 console errors${consoleErrors.length ? ": " + consoleErrors.join(" | ") : ""}`);
await browser.close();
server.close();
