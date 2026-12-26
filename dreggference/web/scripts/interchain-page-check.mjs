// SPDX-License-Identifier: AGPL-3.0-or-later
// `#/interchain` in a browser, with no node behind it: both chains, the three lenses, both themes, a phone's width, and what is refused when a byte or a leg is changed.
//   npm run build && node scripts/interchain-page-check.mjs [<directory for pictures>]
// Playwright is where $PLAYWRIGHT names it (its index.mjs), or installed. $DIST is another build than dist/.
import { createServer } from "node:http";
import { existsSync, mkdirSync, readFileSync } from "node:fs";
import { extname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const { chromium } = await import(process.env.PLAYWRIGHT ?? "playwright");
const DIST = resolve(process.env.DIST ?? fileURLToPath(new URL("../dist", import.meta.url))), SHOTS = process.argv[2]?.replace(/\/?$/, "/");
if (SHOTS) mkdirSync(SHOTS, { recursive: true });
const MIME = { ".html": "text/html; charset=utf-8", ".js": "text/javascript", ".css": "text/css", ".svg": "image/svg+xml", ".wasm": "application/wasm", ".json": "application/json" };
const server = createServer((req, res) => {
  const path = decodeURIComponent(new URL(req.url, "http://x").pathname), file = join(DIST, path === "/" ? "index.html" : path);
  if (!file.startsWith(DIST) || !existsSync(file)) { res.writeHead(404); res.end(); return; }
  res.writeHead(200, { "content-type": MIME[extname(file)] ?? "application/octet-stream" }); res.end(readFileSync(file));
});
await new Promise(r => server.listen(0, "127.0.0.1", r));
const origin = `http://127.0.0.1:${server.address().port}`, browser = await chromium.launch(), errors = [];
let failed = 0, checks = 0;
const check = (name, ok, detail = "") => { checks++; if (!ok) failed++; console.log(`${ok ? "ok  " : "FAIL"} ${name}${!ok && detail ? ": " + detail : ""}`); };

async function chain(id, symbol) {
  const context = await browser.newContext({ viewport: { width: 1320, height: 900 }, colorScheme: "light" }), page = await context.newPage();
  page.on("console", m => { if (m.type() === "error") errors.push(`${id}: ${m.text()}`); });
  page.on("pageerror", e => errors.push(`${id}: ${e.message}`));
  await page.route(u => u.origin !== origin, r => r.fulfill({ status: 200, contentType: "application/json", body: JSON.stringify({ error: "no node in this check" }) }));
  await page.goto(`${origin}/#/interchain/${id}`);
  await page.waitForSelector('[data-testid="ia-flow"]');
  const verdict = page.locator('[data-testid="ia-verdict"]:visible').first(), code = () => verdict.getAttribute("data-code"), state = () => page.locator('[data-testid="ia-state"]:visible').first().innerText();
  const lens = name => page.locator(".df-lens button", { hasText: name }).click(), theme = t => page.locator(".df-theme select").selectOption(t), group = name => page.locator('[aria-label="What to change"] button', { hasText: name }).click();
  const sums = async () => page.locator('[data-testid="ia-flow"] tfoot td.n').allInnerTexts(), shot = n => SHOTS && page.screenshot({ path: `${SHOTS}${id}-${n}.png`, fullPage: true });
  const wide = () => page.evaluate(() => document.documentElement.scrollWidth - innerWidth);

  check(`${id}: the page is there, of its surface`, (await page.locator("main h1").innerText()) === "Interchain" && (await page.locator("header.top nav a[aria-current=page]").innerText()) === "Trade & Cash" && /Interchain/.test(await page.title()));
  check(`${id}: the transaction holds, and every sum is nothing`, (await code()) === "ok" && (await sums()).length > 1 && (await sums()).every(s => s === "0"), `${await code()} ${await sums()}`);
  const hops = page.locator('[data-testid="ia-hops"] > li');
  check(`${id}: every step from the beacon block holds`, (await hops.count()) >= 7 && (await page.locator('[data-testid="ia-hops"] > li[data-is=holds]').count()) === (await hops.count()));
  check(`${id}: a price from the chain`, /\$[1-9][\d,.]+/.test(await page.locator(".bn-plate", { hasText: id === "base" ? "ETH, Uniswap" : "NVDA, Chainlink" }).innerText()));
  await page.locator(`input[aria-label="${id === "base" ? "Lots" : "NVDA"}"]`).focus();
  const flow = () => page.locator('[data-testid="ia-flow"]').innerText(), was = await flow();
  for (let k = 0; k < 6; k++) await page.keyboard.press("ArrowRight");
  check(`${id}: another size is another transaction, which holds`, (await flow()) !== was && (await code()) === "ok" && (await sums()).every(s => s === "0"));
  for (const t of ["light", "dark"]) {
    await theme(t);
    for (const [name, short] of [["Trade", "trade"], ["Verify / Math", "verify"], ["Wire / Agent", "wire"]]) {
      await lens(name);
      check(`${id}, ${t}, ${name}: holds`, (await code()) === "ok" && (await wide()) <= 0, `${await code()}, ${await wide()} px too wide`);
      await shot(`${short}-${t}`);
    }
  }
  const hook = page.locator("[data-intent]"), schema = JSON.parse(await hook.getAttribute("data-intent-schema"));
  check(`${id}: an intent with its schema`, schema.required.includes("chain") && schema.properties.chain.const === id);

  await lens("Verify / Math");
  const before = (await page.locator('[data-testid="ia-verdict"] .mono').first().innerText());
  for (const [where, part, byte, want] of [["L1", "beacon", 3, /^BeaconRootMismatch$/], ["L1", id === "base" ? "output" : "assertion.state", 40, id === "base" ? /^EvmOutputRootMismatch$/ : /^OrbitConfirmDataMismatch$/], ["L1", "l2.from[0]", 9, /^MptNodeHashMismatch$/], ["L1", "header[0]", 0, /^RlpNonCanonical$/],
    ["zkSVM", "svm", 40, /^AtomicFlow|^SvmWrite/], ["zkEVM", "evm", 100, /^EvmStateRoot/], ["pool", "pool", 170, /^PoolCommitment/], ["Market", "venue", 137, /^Venue/], ["Intent", "signature", 5, /^IntentSignature/]]) {
    await group(where); await page.locator('select[aria-label="Part"]').selectOption(part);
    for (let k = 0; k < Math.floor(byte / 64); k++) await page.locator('[data-testid="ia-lab"]').getByRole("button", { name: "Bytes after" }).click();
    await page.locator('[data-testid="ia-lab"] .byte-cell').nth(byte % 64).click();
    const got = await code(), kept = await state();
    check(`${id}: byte ${byte} of ${part} is refused by ${got}, and nothing is written`, want.test(got) && kept === before, `${got}, ${kept} for ${before}`);
    if (part === "l2.from[0]") { check(`${id}: the step it is of says so`, (await page.locator('[data-testid="ia-hops"] > li[data-is=refused]').innerText()).includes(symbol)); await shot("refused"); }
    await page.locator('[data-testid="ia-lab"]').getByRole("button", { name: "Reset" }).click();
    if ((await code()) !== "ok") check(`${id}: reset`, false, await code());
  }
  for (const [where, fault, want] of [["zkSVM", "svm.credit", "AtomicFlowUnbalanced"], ["zkEVM", "evm.overdraw", "EvmStorageUnderflow"], ["zkEVM", "evm.root", "EvmStateRootMismatch"], ["pool", "pool.inflate", "AtomicFlowUnbalanced"], ["Market", "venue.underpay", "VenueQuoteMismatch"],
    ...(id === "robinhood" ? [["pool", "vc.absent", "VcCompliancePortMissing"], ["pool", "vc.scope", "VcCompliancePortMissing"]] : [])]) {
    await group(where); await page.locator(`[data-fault="${fault}"]`).click();
    check(`${id}: ${fault} is refused by ${want}, and nothing is written`, (await code()) === want && (await state()) === before, `${await code()}`);
    await page.locator('[data-testid="ia-lab"]').getByRole("button", { name: "Reset" }).click();
  }
  await group("L1");
  let all = true; for (let k = 0; k < 12; k++) { await page.getByRole("button", { name: "Flip a random bit" }).click(); all &&= (await code()) !== "ok"; }
  check(`${id}: twelve random bits, each refused`, all);
  await page.locator('[data-testid="ia-lab"]').getByRole("button", { name: "Reset" }).click();
  if (id === "base") {
    const back = page.locator('section[aria-label="Settlement back on Base"]');
    check("base: the escrow would pay the solver", /pay [\d.]+ ETH/.test(await back.innerText()) && /not deployed/i.test(await back.innerText()));
    await back.getByRole("button").last().click();
    check("base: a changed path pays nobody", /refuse/.test(await back.innerText()));
  } else {
    const only = page.locator("input[type=checkbox]"), pending = /Pending/i.test(await page.locator(".bn-plate", { hasText: "On Ethereum" }).innerText());
    await only.check(); check(`robinhood: only a confirmed assertion, and this one is ${pending ? "pending" : "confirmed"}`, (await code()) === (pending ? "OrbitAssertionUnconfirmed" : "ok"), await code());
  }
  await page.setViewportSize({ width: 390, height: 844 }); await lens(/^Trade$/);
  check(`${id}: a phone's width`, (await wide()) <= 0, `${await wide()} px too wide`); await shot("phone");
  await context.close();
}
try {
  await Promise.all([chain("base", "WETH"), chain("robinhood", "NVDA")]);
  const page = await browser.newPage(); await page.route(u => u.origin !== origin, r => r.fulfill({ status: 200, contentType: "application/json", body: '{"error":"no node"}' }));
  await page.goto(origin + "/"); await page.locator('main a[href="#/interchain"]').click(); await page.waitForSelector('[data-testid="ia-flow"]');
  check("Trade & Cash leads here", (await page.locator("main h1").innerText()) === "Interchain");
  await page.getByRole("button", { name: "Robinhood Chain (4663)" }).click();
  check("and one chain leads to the other", (await page.locator(".bn-plate", { hasText: "NVDA, Chainlink" }).count()) === 1);
} finally { await browser.close(); server.close(); }
check("no error in the console", errors.length === 0, errors.slice(0, 5).join(" | "));
console.log(failed ? `${failed} of ${checks} failed` : `all ${checks} hold`);
process.exit(failed ? 1 : 0);
