// SPDX-License-Identifier: AGPL-3.0-or-later
// `#/markets/interchain` in a browser, with no node behind it: both chains, local proof and API disclosures, both themes, a phone's width, and what is refused when a byte or a leg is changed.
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
  await page.goto(`${origin}/#/markets/interchain/${id}`);
  await page.waitForSelector('[data-testid="ia-hops"]');
  const snapshot = page.getByRole("region", { name: id === "base" ? "ETH on Uniswap" : "NVDA on Chainlink" });
  const pending = /Pending/.test(await snapshot.innerText());
  check(`${id}: the first view shows a dated price without a simulated trade`,
    /\$[1-9][\d,.]+/.test(await snapshot.innerText()) && /UTC/.test(await snapshot.innerText()) &&
    !(await page.locator('[data-testid="ia-flow"], [data-testid="evm-onboarding-card"]').count()));
  await page.getByRole("button", { name: "Run simulation" }).click();
  await page.waitForSelector('[data-testid="ia-flow"]');
  const verdict = page.locator('[data-testid="ia-verdict"]:visible').first(), code = () => verdict.getAttribute("data-code"), state = () => page.locator('[data-testid="ia-state"]:visible').first().innerText();
  const disclose = name => page.locator("main summary", { hasText: name }).click();
  const group = name => page.locator('[aria-label="What to change"] button', { hasText: name }).click();
  const sums = async () => page.locator('[data-testid="ia-flow"] tfoot td.n').allInnerTexts(), shot = n => SHOTS && page.screenshot({ path: `${SHOTS}${id}-${n}.png`, fullPage: true });
  const wide = () => page.evaluate(() => document.documentElement.scrollWidth - innerWidth);

  check(`${id}: canonical chain page under Markets`,
    (await page.locator("main h1").innerText()) === (id === "base" ? "Base" : "Robinhood Chain") &&
    await page.locator('main a[href="#/markets/interchain"]').isVisible() &&
    await page.locator(`main a[href="#/markets/interchain/${id}"][aria-current=page]`).isVisible());
  check(`${id}: the transaction holds, and every sum is nothing`, (await code()) === "ok" && (await sums()).length > 1 && (await sums()).every(s => s === "0"), `${await code()} ${await sums()}`);
  const hops = page.locator('[data-testid="ia-hops"] > li');
  check(`${id}: every step from the beacon block holds`, (await hops.count()) >= 7 && (await page.locator('[data-testid="ia-hops"] > li[data-is=holds]').count()) === (await hops.count()));
  await page.locator(`input[aria-label="${id === "base" ? "Lots" : "NVDA"}"]`).focus();
  const flow = () => page.locator('[data-testid="ia-flow"]').innerText(), was = await flow();
  for (let k = 0; k < 6; k++) await page.keyboard.press("ArrowRight");
  check(`${id}: another size is another transaction, which holds`, (await flow()) !== was && (await code()) === "ok" && (await sums()).every(s => s === "0"));
  const amount = await flow();
  for (const t of ["light", "dark"]) {
    await page.emulateMedia({ colorScheme: t });
    for (const [name, short] of [["Proof rules for this block", "rules"], ["Proofs and limits of the simulation", "verify"], ["Transaction data and local API", "api"]]) {
      await disclose(name);
      const inside = page.locator("main details[open]").filter({ has: page.locator("summary", { hasText: name }) });
      const source = short === "api" ? inside.locator("[data-intent]") : inside.locator('a[href*=".lean"]').first();
      check(`${id}, ${t}, ${name}: controls remain local to the simulation`,
        await source.isVisible() && (await flow()) === amount && (await code()) === "ok" && (await wide()) <= 0);
      await shot(`${short}-${t}`);
      await disclose(name);
    }
  }
  const hook = page.locator("[data-intent]"), schema = JSON.parse(await hook.getAttribute("data-intent-schema"));
  check(`${id}: an intent with its schema`, schema.required.includes("chain") && schema.properties.chain.const === id);

  await disclose("Test a changed transaction");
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
    const only = page.getByRole("checkbox", { name: "Require a confirmed assertion" });
    await only.check(); check(`robinhood: only a confirmed assertion, and this one is ${pending ? "pending" : "confirmed"}`, (await code()) === (pending ? "OrbitAssertionUnconfirmed" : "ok"), await code());
  }
  await disclose("Test a changed transaction");
  await page.setViewportSize({ width: 390, height: 844 });
  check(`${id}: a phone's width`, (await wide()) <= 0, `${await wide()} px too wide`); await shot("phone");
  const readable = await page.locator('[data-testid="ia-flow"]').evaluate(table =>
    [...table.tBodies[0].rows].every(row => row.cells[0].clientHeight < 3 * parseFloat(getComputedStyle(row.cells[0]).lineHeight) &&
      [...row.cells].slice(1).every((cell, i) => !cell.clientWidth || getComputedStyle(cell, "::before").content.includes(table.tHead.rows[0].cells[i + 1].innerText))));
  check(`${id}: each phone transfer keeps its leg readable and names each visible asset`, readable);
  await page.getByRole("button", { name: "Close simulation" }).click();
  check(`${id}: closing the simulation restores the price`, await snapshot.isVisible() && !await page.locator('[data-testid="ia-flow"]').count());
  await context.close();
}
try {
  await Promise.all([chain("base", "WETH"), chain("robinhood", "NVDA")]);
  const page = await browser.newPage(); await page.route(u => u.origin !== origin, r => r.fulfill({ status: 200, contentType: "application/json", body: '{"error":"no node"}' }));
  const asked = [];
  await page.exposeFunction("asked", method => { asked.push(method); });
  await page.addInitScript(() => { window.ethereum = { request: async ({ method }) => { window.asked(method); return /ccounts$/.test(method) ? ["0x" + "11".repeat(20)] : method === "eth_chainId" ? "0x2105" : null; } }; });
  await page.goto(origin + "/#/markets/interchain");
  const prices = page.getByRole("region", { name: "Recorded prices" });
  await prices.waitFor();
  check("Market index lists both captures, without a simulated order or wallet", await prices.locator("tbody tr").count() === 2 &&
    await page.locator('main a[href="#/markets"]').isVisible() && !(await page.locator('[data-testid="ia-flow"], [data-testid="evm-onboarding-card"]').count()));
  await prices.getByRole("link", { name: "Base" }).click();
  await page.getByRole("heading", { name: "ETH on Uniswap" }).waitFor();
  check("The Base row opens its block", page.url().endsWith("#/markets/interchain/base"));
  await page.locator(".ia-chains").getByRole("link", { name: "Robinhood Chain" }).click();
  await page.getByRole("heading", { name: "NVDA on Chainlink" }).waitFor();
  check("The chain switch updates the URL", page.url().endsWith("#/markets/interchain/robinhood"));
  await page.locator('main a[href="#/markets/interchain"]').click();
  await prices.waitFor();
  await page.locator("summary", { hasText: "Ethereum escrow preview" }).click();
  await page.locator('[data-testid="evm-onboarding-card"]').waitFor();
  check("Escrow preview opens only on request", await prices.isVisible());
  // Its note and its vault are placeholders, so whatever address is entered and whatever wallet is there, nothing can be signed or paid.
  const card = page.locator('[data-testid="evm-onboarding-card"]');
  await card.getByRole("button", { name: /^Connect/ }).click();
  await card.getByText(/Connected Ethereum maker/).waitFor();
  await card.getByLabel(/escrow/i).fill("0x" + "ab".repeat(20));
  const acts = card.locator(".go button").filter({ hasText: /sign|fund|draft/i }), before = asked.length;
  check("The escrow preview never signs or pays", await acts.count() > 0 && (await acts.evaluateAll(l => l.every(b => b.disabled))) && !asked.some(m => /send|sign/i.test(m)) && asked.length === before);
  await page.setViewportSize({ width: 390, height: 820 });
  await page.evaluate(() => document.querySelectorAll("main details").forEach(d => { d.open = true; }));
  check("Opened to the last detail it fits a phone", await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
} finally { await browser.close(); server.close(); }
check("no error in the console", errors.length === 0, errors.slice(0, 5).join(" | "));
console.log(failed ? `${failed} of ${checks} failed` : `all ${checks} hold`);
process.exit(failed ? 1 : 0);
