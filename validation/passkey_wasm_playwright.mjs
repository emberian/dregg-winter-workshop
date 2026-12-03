// Live check: a real Chromium CTAP2 virtual authenticator (with the hmac-secret / `prf`
// extension) signs, and panzk_passkey.wasm proves and verifies in a worker. One tap yields the
// DRGCHN01 channel voucher, the sealed memory vault and the zero-knowledge delegation proof.
// Serves docs/ from 127.0.0.1 only. Run:
//   PLAYWRIGHT_PATH=<dir with node_modules/playwright, or playwright's index.mjs> \
//     node validation/passkey_wasm_playwright.mjs [Everyday80|Standard128|both]
// Without PLAYWRIGHT_PATH the bare module name `playwright` is resolved by Node.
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
  if (tier === "Everyday80") check(r.proofBytes > 150_000 && r.proofBytes < 260_000, `Everyday80 proof is ~200 KB (${(r.proofBytes / 1024).toFixed(1)} KB)`);
}
// One tap: PRF-derived vault and channel key, a 127 B DRGCHN/STATE/v1 voucher, and the ZK delegation proof.
const tapTier = tiers[0];
await page.selectOption("#studio-tier", tapTier);
const tapOnce = async (n) => {
  await page.evaluate(() => { window.passkeyStudio.tap = null; });
  await page.click("#studio-tap");
  await page.waitForFunction(() => window.passkeyStudio.tap || window.passkeyStudio.errors.length, null, { timeout: 600000 });
  const errs = await page.evaluate(() => window.passkeyStudio.errors);
  if (errs.length) { console.error("FAIL: studio errors:", errs, await page.textContent("#studio-log")); process.exit(1); }
  const t = await page.evaluate(() => window.passkeyStudio.tap);
  console.log(`one tap #${n}:`, JSON.stringify(t));
  return t;
};
const first = await tapOnce(1);
check(first.returning === false, "first tap opens a new epoch");
check(first.prfBytes === 32, "the authenticator returned a 32-byte prf output");
check(first.voucherMessageBytes === 127 && first.voucherVerified === true, "DRGCHN/STATE/v1 voucher is 127 B and verifies under the delegated key");
check(first.voucherWrongKeyAccepted === false, "the voucher does not verify under another key");
check(first.signUsEach < 1000, `10,000 vouchers signed in-module at ${first.signUsEach.toFixed(1)} µs each`);
check(first.vaultRoundtrip === true && first.vaultTamperRejected === true, "vault episode seals, reopens, and a flipped bit is rejected");
check(first.delegationVerified === true, `ZK delegation of pk_chan verifies (${(first.proofBytes / 1024).toFixed(1)} KB, prove ${Math.round(first.proveMs)} ms)`);
if (tapTier === "Everyday80") check(first.proofBytes > 150_000 && first.proofBytes < 260_000, "delegation proof is about 194 KB");
const second = await tapOnce(2);
check(second.returning === true && second.pk === first.pk && second.epoch === first.epoch, "second tap restores the same channel key from the wrapped blob");
check(second.vaultRecovered && JSON.parse(second.vaultRecovered).n === 1, "second tap reads the episode sealed by the first");
check(second.delegationVerified === true && second.voucherVerified === true, "second tap proves delegation and signs again");
const stored = await page.evaluate(() => localStorage.getItem("panzk.session.v1"));
check(!/prf/i.test(stored), "stored session holds no prf output");

check(consoleErrors.length === 0, `0 console errors${consoleErrors.length ? ": " + consoleErrors.join(" | ") : ""}`);
await browser.close();
server.close();
