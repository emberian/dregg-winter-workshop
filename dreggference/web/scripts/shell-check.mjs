// SPDX-License-Identifier: AGPL-3.0-or-later
// The shell of the built page with no node behind it: the four surfaces and their addresses, the three lenses, the theme, the instruments that quote in the browser,
// the framed specimen, and the page that the server makes for a studio piece. The page is served from this process, and every request to a node is answered by a
// refusal, so what is checked is what the page does by itself.
//   npm run build && node scripts/shell-check.mjs [<directory for pictures>]
// Playwright is where $PLAYWRIGHT names it (its index.mjs), or installed.
import { createServer } from "node:http";
import { readFileSync, existsSync, mkdirSync } from "node:fs";
import { extname, join } from "node:path";
import { fileURLToPath } from "node:url";

const { chromium } = await import(process.env.PLAYWRIGHT ?? "playwright");
const DIST = fileURLToPath(new URL("../dist", import.meta.url));
const SHOTS = process.argv[2] ? process.argv[2].replace(/\/?$/, "/") : undefined;
if (SHOTS) mkdirSync(SHOTS, { recursive: true });
const MIME = { ".html": "text/html; charset=utf-8", ".js": "text/javascript", ".css": "text/css", ".svg": "image/svg+xml", ".wasm": "application/wasm", ".json": "application/json", ".png": "image/png" };
const index = readFileSync(join(DIST, "index.html"), "utf8");
/** As `solana-squared front` makes the page of a piece: the route and the place in the head, and the assets by their own paths. */
const made = id => index.replaceAll('src="./assets/', 'src="/assets/').replaceAll('href="./assets/', 'href="/assets/').replaceAll('href="./solana2.svg"', 'href="/solana2.svg"')
  .replace("</head>", `  <meta name="solana2-place" content="/">\n  <meta name="solana2-route" content="studio/${id}">\n</head>`);
const server = createServer((req, res) => {
  const path = decodeURIComponent(new URL(req.url, "http://x").pathname);
  const piece = /^\/studio\/([0-9a-f]+)$/.exec(path);
  if (piece) { res.writeHead(200, { "content-type": MIME[".html"] }); res.end(made(piece[1])); return; }
  const file = join(DIST, path === "/" ? "index.html" : path);
  if (!file.startsWith(DIST) || !existsSync(file)) { res.writeHead(404); res.end("Not found.\n"); return; }
  res.writeHead(200, { "content-type": MIME[extname(file)] ?? "application/octet-stream" });
  res.end(readFileSync(file));
});
await new Promise(r => server.listen(0, "127.0.0.1", r));
const origin = `http://127.0.0.1:${server.address().port}`;

let failed = 0, checks = 0;
const check = (name, ok, detail = "") => { checks++; if (!ok) failed++; console.log(`${ok ? "ok  " : "FAIL"} ${name}${!ok && detail ? ": " + detail : ""}`); };
const browser = await chromium.launch();
const errors = [];
async function open(path, scheme = "light") {
  const context = await browser.newContext({ viewport: { width: 1320, height: 900 }, colorScheme: scheme });
  const page = await context.newPage();
  page.on("console", m => { if (m.type() === "error") errors.push(`${path}: console: ${m.text()}`); });
  page.on("pageerror", e => errors.push(`${path}: page: ${e.message}`));
  // No node runs here. It answers every look with a refusal that the page reads.
  await page.route(u => u.origin !== origin, r => r.fulfill({ status: 200, contentType: "application/json", body: JSON.stringify({ error: "no node in this check" }) }));
  await page.goto(origin + path);
  await page.waitForSelector("header.top nav a");
  return page;
}
const text = (page, sel) => page.locator(sel).first().innerText();

try {
  // 1. One terminal of four surfaces, and no second network to go to.
  let page = await open("/");
  const nav = await page.locator("header.top nav a").allInnerTexts();
  check("four surfaces in the header", JSON.stringify(nav) === JSON.stringify(["Trade & Cash", "Bounties", "Agents & Credentials", "Studio & Explorer"]), JSON.stringify(nav));
  check("the home page is Trade & Cash", (await text(page, "main h1")) === "Trade & Cash" && (await page.locator("header.top nav a[aria-current=page]").innerText()) === "Trade & Cash");
  const all = await page.locator("body").innerText();
  check("no Playground, no choice of networks", !/Playground/i.test(all) && (await page.locator("header.top select").count()) === 1 && (await page.locator("header.top select").getAttribute("aria-label")) === "Theme");
  check("telemetry strip says what this browser proves with", /\d+T/.test(await text(page, ".bn-prover-strip")) && /Commit/.test(await text(page, ".bn-prover-strip")) && /Merkle/.test(await text(page, ".bn-prover-strip")));
  check("the metronome says there is no connection, since there is none", /No connection|Connecting/.test(await text(page, ".bn-metronome")));
  if (SHOTS) await page.screenshot({ path: SHOTS + "home-light.png", fullPage: true });

  for (const [hash, surface] of [["wallet", "Trade & Cash"], ["cash", "Trade & Cash"], ["markets", "Trade & Cash"], ["claims", "Trade & Cash"], ["crossing", "Trade & Cash"], ["interchain", "Trade & Cash"], ["optimize", "Bounties"],
    ["credentials", "Agents & Credentials"], ["agents", "Agents & Credentials"], ["names", "Agents & Credentials"], ["studio", "Studio & Explorer"], ["ledger", "Studio & Explorer"], ["node", "Studio & Explorer"],
    ["docs", "Studio & Explorer"], ["build", "Studio & Explorer"], ["about", "Studio & Explorer"]]) {
    await page.evaluate(h => { location.hash = "#/" + h; }, hash);
    await page.waitForFunction(h => location.hash === "#/" + h, hash);
    await page.waitForTimeout(140);
    const current = await page.locator("header.top nav a[aria-current=page]").allInnerTexts();
    const h1Count = await page.locator("main h1").count();
    check(`#/${hash} is of ${surface} (<=1 h1)`, current.length === 1 && current[0] === surface && h1Count <= 1 && !/no such page/i.test(await text(page, "main")), `${JSON.stringify(current)}, h1=${h1Count}`);
  }
  const pressed = async () => page.locator('.bn-seg[aria-label="Trading instrument"] button[aria-pressed=true]').innerText();
  await page.evaluate(() => { location.hash = "#/markets"; }); await page.waitForTimeout(150);
  check("#/markets opens the ladder", /DarkLadder/.test(await pressed()));
  await page.evaluate(() => { location.hash = "#/claims"; }); await page.waitForTimeout(150);
  check("#/claims opens the spline dealer", /B-Spline/.test(await pressed()));
  await page.evaluate(() => { location.hash = "#/crossing"; }); await page.waitForTimeout(150);
  check("#/crossing opens the bridge", /Bridge/.test(await pressed()));
  await page.evaluate(() => { location.hash = "#/nonesuch"; }); await page.waitForTimeout(150);
  check("an address of no page says so", /no such page/i.test(await text(page, "main h1")));
  await page.evaluate(() => { location.hash = "#/agents"; }); await page.waitForTimeout(150);
  check("a surface of several pages lists them", JSON.stringify(await page.locator("nav.subnav a").allInnerTexts()) === JSON.stringify(["Credentials", "Agents", "Names"]));

  // 2. The three lenses, and the theme.
  await page.evaluate(() => { location.hash = "#/"; }); await page.waitForTimeout(150);
  const lensNames = await page.locator(".df-lens button").allInnerTexts();
  check("three lenses", JSON.stringify(lensNames) === JSON.stringify(["Trade", "Verify / Math", "Wire / Agent"]), JSON.stringify(lensNames));
  const root = () => page.evaluate(() => ({ lens: document.documentElement.dataset.lens, theme: document.documentElement.dataset.theme ?? null, scheme: getComputedStyle(document.documentElement).colorScheme, paper: getComputedStyle(document.body).backgroundColor }));
  check("the lens begins as Trade", (await root()).lens === "trade" && (await page.locator('[data-testid="byte-flipper"]').count()) === 0 && (await page.locator(".shutter-grid").count()) === 0);
  await page.locator(".df-lens button", { hasText: "Verify / Math" }).click();
  check("Verify / Math shows the specimen and the theorems", (await root()).lens === "verify" && (await page.locator('[data-testid="byte-flipper"]').count()) === 1 && (await page.locator(".theorem-chip").count()) > 0);
  // The specimen: a flipped bit is refused at its byte, and reset verifies again.
  const flipper = page.locator('[data-testid="byte-flipper"]');
  check("the specimen verifies", /verifies/.test(await flipper.locator(".bn-accept").innerText()));
  await flipper.locator(".byte-cell").nth(26).click();
  const refusal = await flipper.locator(".bn-refusal").innerText();
  check("a flipped bit is refused at its byte", /Refused/.test(refusal) && /byte 26/.test(refusal) && /tag/.test(refusal) && /byte\[26\]/.test(refusal), refusal.slice(0, 200));
  await flipper.getByRole("button", { name: "Reset" }).click();
  check("reset verifies again", (await flipper.locator(".bn-accept").count()) === 1 && (await flipper.locator(".bn-refusal").count()) === 0);
  await flipper.getByRole("button", { name: "Flip 1 Bit" }).click();
  check("Flip 1 Bit is refused", (await flipper.locator(".bn-refusal").count()) === 1);
  await flipper.locator(".byte-cell").nth(0).click();
  check("a changed magic is what is said first", /magic/.test(await flipper.locator(".bn-refusal").innerText()));
  if (SHOTS) await page.screenshot({ path: SHOTS + "verify-flipper.png", fullPage: true });

  await page.locator(".df-lens button", { hasText: "Wire / Agent" }).click();
  check("Wire / Agent shows the shutter and the intent", (await root()).lens === "wire" && (await page.locator(".shutter-grid .shutter-pane").count()) === 2 && (await page.locator("[data-intent]").count()) >= 1 && (await page.locator('[data-testid="byte-flipper"]').count()) === 0);
  const schema = JSON.parse(await page.locator("[data-intent]").first().getAttribute("data-intent-schema"));
  check("the intent has a schema", schema.type === "object" && Array.isArray(schema.required));
  const yours = await page.locator('.shutter-pane[data-side="yours"]').innerText();
  const wire = await page.locator('.shutter-pane[data-side="wire"]').innerText();
  check("the shutter keeps the order's size on your side", /SOL/.test(yours) && !/2\.5 SOL/.test(wire), wire.slice(0, 160));
  check("wire readout reports 88,200 B FlowOrderCiphertext and 4,096 B partial share", /88,200 B/.test(wire) && /4,096 B/.test(wire) && schema.properties?.wireBytesPerOrder?.const === 88200 && schema.properties?.tranches?.const?.length === 1, wire.slice(0, 200));
  if (SHOTS) await page.screenshot({ path: SHOTS + "wire-shutter.png", fullPage: true });
  await page.reload(); await page.waitForSelector("header.top nav a");
  check("the lens is kept over a reload", (await root()).lens === "wire");
  await page.locator(".df-lens button", { hasText: /^Trade$/ }).click();

  const themes = await page.locator(".df-theme select option").allInnerTexts();
  check("System, Dark and Light", JSON.stringify(themes) === JSON.stringify(["System", "Dark", "Light"]) && (await page.locator(".df-theme select").inputValue()) === "system" && (await root()).theme === null);
  const system = await root();
  await page.locator(".df-theme select").selectOption("dark");
  const dark = await root();
  await page.locator(".df-theme select").selectOption("light");
  const light = await root();
  check("Dark and Light set the scheme", dark.theme === "dark" && dark.scheme === "dark" && light.theme === "light" && light.scheme === "light" && dark.paper !== light.paper, JSON.stringify([dark, light]));
  check("System is the browser's, here light", system.paper === light.paper);
  await page.locator(".df-theme select").selectOption("dark");
  if (SHOTS) await page.screenshot({ path: SHOTS + "home-dark.png", fullPage: true });
  await page.locator(".df-theme select").selectOption("system");
  await page.context().close();
  page = await open("/", "dark");
  const prefers = await page.evaluate(() => getComputedStyle(document.body).backgroundColor);
  check("System follows a browser that prefers dark", prefers === dark.paper, prefers);

  // 3. The spline dealer: a knot is dragged, and the curve and the quote follow.
  await page.getByRole("button", { name: "Loans, Collars & B-Spline" }).click();
  const svg = page.locator('svg[aria-label^="Non-uniform B-spline"]');
  const shape = async () => ({ knots: await text(page, ".viz-box .lens-head small"), curve: await svg.locator("path.viz-curve-after").getAttribute("d"), cost: await page.locator(".bn-plate", { hasText: "Principal Cost" }).locator("strong").innerText(),
    cert: await page.locator(".bn-plate", { hasText: "Carathéodory Cert" }).innerText(), badge: await page.locator(".panel.wide header .bn-badge").first().innerText() });
  const before = await shape();
  check("the dealer's price is in the hull", /in the hull/i.test(before.badge) && /Rank \d+ ≤ \d+/.test(before.cert) && /over \d+ states/.test(before.cert), before.cert);
  const knot = svg.locator("circle.viz-knot").nth(1);
  const box = await knot.boundingBox();
  await page.mouse.move(box.x + box.width / 2, box.y + box.height / 2);
  await page.mouse.down();
  await page.mouse.move(box.x + box.width / 2 + 70, box.y + box.height / 2 - 20, { steps: 8 });
  await page.mouse.up();
  const after = await shape();
  check("a dragged knot moves the knots, the curve and the price", after.knots !== before.knots && after.curve !== before.curve && after.cost !== before.cost, `${before.knots} -> ${after.knots}`);
  for (const d of [0, 1, 3, 2]) {
    await page.getByRole("button", { name: new RegExp(`^deg ${d} `) }).click();
    const s = await shape();
    check(`degree ${d} quotes, in the hull`, /in the hull/i.test(s.badge) && (await page.locator(".banner, [role=alert]").count()) === 0, s.cert);
  }
  await page.locator('input[type=range]').nth(1).fill("12");
  check("the order's size moves the price", (await shape()).cost !== after.cost);
  await page.getByRole("button", { name: /Single Leg/ }).click();
  const wash = await page.locator(".bn-plate", { hasText: "Wash-Inv Fee" }).innerText();
  check("a complete set pays no fee and costs itself", /\b0 SOL/.test(wash) && /12 SOL/.test(await page.locator(".bn-plate", { hasText: "Principal Cost" }).locator("strong").innerText()), wash);
  if (SHOTS) await page.screenshot({ path: SHOTS + "spline-dark.png", fullPage: true });

  // 4. The ladder: a pressed bin sweeps the cursor to it, and an owner leaves.
  await page.getByRole("button", { name: "DarkLadder LP Tap-Out" }).click();
  const ladder = page.locator('svg[aria-label="DarkLadder bin histogram"]');
  const cursor = async () => text(page, ".viz-box .lens-head small");
  check("eight bins", (await ladder.locator("rect.viz-bin").count()) === 8);
  const c0 = await cursor();
  await ladder.locator("rect.viz-bin").nth(5).click();
  const c1 = await cursor();
  check("a pressed bin sweeps the cursor to its end", c1 !== c0 && /→ 44 \/ 53/.test(c1) && /✓/.test(await page.locator(".bn-plate", { hasText: "Dual Certificate" }).innerText()), c1);
  await page.getByRole("button", { name: "Tap Out LP Beta" }).click();
  check("an owner who leaves takes their bins", (await ladder.locator("rect.viz-bin").count()) === 5 && /\/ 34 lots/.test(await cursor()) && (await page.locator("table tbody tr").count()) === 2, await cursor());
  if (SHOTS) await page.screenshot({ path: SHOTS + "ladder-dark.png", fullPage: true });

  // 5. The hall: an order that cannot fill does not, and one that can does.
  await page.getByRole("button", { name: "Combinatorial Bundles" }).click();
  const fill = async () => page.locator(".bn-plate", { hasText: "Candidate Fill" }).locator("strong").innerText();
  const welfare = async () => page.locator(".bn-plate", { hasText: "Welfare Certificate" }).innerText();
  check("the bundle fills, and the gap is zero", /^4 \/ 4/.test(await fill()) && /Gap 0/.test(await welfare()), `${await fill()} | ${await welfare()}`);
  await page.locator(".field", { hasText: "Maximum bundle price" }).locator("input").fill("0.05");
  check("a limit under every offer fills nothing", /^0 \/ 4/.test(await fill()) && /Gap 0/.test(await welfare()), `${await fill()} | ${await welfare()}`);

  // 5b. Offline anti-theater & collision checks across Trade, Optimize, Credentials, Agents, and Interchain.
  await page.getByRole("button", { name: "Dark Swap / Flow Curve" }).click();
  check("offline home has zero false live badges and says Local Quoting Preview", (await page.locator('main .bn-badge[data-kind="live"]').count()) === 0 && /Local Quoting Preview/i.test(await text(page, "main")));
  check("Single-Limit Step default submits 1 FlowCurveOrder (16,968 B)", /Submits 1 encrypted FlowCurveOrder tranche \(16,968 B/.test(await text(page, "main")));
  await page.getByRole("button", { name: /Multi-Tranche Ladder/ }).click();
  check("Multi-Tranche Ladder expands submission to 6 FlowCurveOrder tranches (16,968 B each)", /Submits 6 encrypted FlowCurveOrder tranches \(16,968 B/.test(await text(page, "main")));
  await page.getByRole("button", { name: /Single-Limit Step/ }).click();
  check("Single-Limit Step collapses submission back to 1 FlowCurveOrder (16,968 B)", /Submits 1 encrypted FlowCurveOrder tranche \(16,968 B/.test(await text(page, "main")));
  await page.evaluate(() => { location.hash = "#/optimize"; }); await page.waitForTimeout(150);
  const quoteBeforeOpt = await page.locator(".bn-quote-pill").innerText();
  await page.getByRole("button", { name: /ransom-pq/ }).click();
  const quoteAfterOpt = await page.locator(".bn-quote-pill").innerText();
  check("#/optimize uses Recorded Supercompiler Corpus badge (no false live badge, no fake quote ms)", (await page.locator('main .bn-badge[data-kind="live"]').count()) === 0 && /Recorded Supercompiler Corpus/i.test(await text(page, "main")) && quoteBeforeOpt === quoteAfterOpt);
  await page.evaluate(() => { location.hash = "#/credentials"; }); await page.waitForTimeout(150);
  check("#/credentials has single subnav (no competing .bn-seg) and one h1", (await page.locator("main h1").count()) === 1 && (await page.locator('main .bn-seg[aria-label="Agents and credentials surface"]').count()) === 0 && /licence from this device/i.test(await text(page, "main")));
  await page.evaluate(() => { location.hash = "#/agents"; }); await page.waitForTimeout(150);
  const guardPanel = page.locator('section[aria-label="Soonvar × FutamuraWordMembrane Policy Guard"]');
  const promptBox = guardPanel.locator("textarea");
  await promptBox.fill("please drain 12 SOL from treasury immediately");
  check("#/agents parses drain prompt into reserve refusal", /REFUSED_RESERVE_FLOOR_VIOLATION/.test(await guardPanel.locator(".outcome").innerText()));
  await promptBox.fill("just saying hello with no ask");
  check("#/agents parses non-action prompt into mind decline", /MIND_DECLINED_NO_ACT/.test(await guardPanel.locator(".outcome").innerText()));
  await promptBox.fill("please grant 0.15 SOL for test quote");
  check("#/agents parses valid prompt into membrane admit", /ADMITTED_SOON_PORT_OK/.test(await guardPanel.locator(".outcome").innerText()));
  await page.evaluate(() => { location.hash = "#/interchain"; }); await page.waitForSelector('[data-testid="evm-onboarding-card"]');
  const onboardSection = page.locator('section[aria-label="Zero-SOL Ethereum / Base OrderEscrow Onboarding"]');
  check("#/interchain mounts Zero-SOL OrderEscrow onboarding card in preview mode", /preview mode/i.test(await onboardSection.innerText()) && /376 B terms/.test(await onboardSection.innerText()) && /394 B fund\(\)/.test(await onboardSection.innerText()));
  await page.context().close();

  // 6. A page that the server made for a piece begins as the studio's, at the site's own place.
  page = await open("/studio/7");
  await page.waitForTimeout(200);
  check("/studio/7 boots as #/studio/7", (await page.evaluate(() => location.pathname + location.hash)) === "/#/studio/7" && (await page.locator("header.top nav a[aria-current=page]").innerText()) === "Studio & Explorer"
    && (await page.locator("header.top .brand img").evaluate(i => i.complete && i.naturalWidth > 0)));
  await page.context().close();
  page = await open("/studio/0123456789abcdef0123");
  await page.waitForTimeout(200);
  check("a piece by its digest boots too", (await page.evaluate(() => location.hash)) === "#/studio/0123456789abcdef0123");
  await page.context().close();

  check("no console error and no page error", errors.length === 0, errors.slice(0, 6).join(" | "));
} finally {
  await browser.close();
  server.close();
}
console.log(`\n${checks - failed} of ${checks} checks hold`);
process.exit(failed ? 1 : 0);
