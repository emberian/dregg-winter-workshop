// SPDX-License-Identifier: AGPL-3.0-or-later
// Navigation, theming, responsive layout and unavailable states without a node.
// Run against a built site via DIST. Live instruments require real reserves and are checked by the journey scripts.
//   npm run build && node scripts/shell-check.mjs [<directory for pictures>]
// Playwright is where $PLAYWRIGHT names it (its index.mjs), or installed.
import { createServer } from "node:http";
import { readFileSync, existsSync, mkdirSync } from "node:fs";
import { extname, join } from "node:path";
import { fileURLToPath } from "node:url";

const { chromium } = await import(process.env.PLAYWRIGHT ?? "playwright");
const DIST = process.env.DIST ?? fileURLToPath(new URL("../dist", import.meta.url));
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
async function open(path, scheme = "light", viewport = { width: 1320, height: 900 }) {
  const context = await browser.newContext({ viewport, colorScheme: scheme });
  const page = await context.newPage();
  page.on("console", m => { if (m.type() === "error") errors.push(`${path}: console: ${m.text()}`); });
  page.on("pageerror", e => errors.push(`${path}: page: ${e.message}`));
  // No node runs here. It answers every look with a refusal that the page reads.
  await page.route(u => u.origin !== origin, r => r.fulfill({ status: 200, contentType: "application/json", body: JSON.stringify({ error: "no node in this check" }) }));
  page.setDefaultTimeout(6000);
  await page.goto(origin + path);
  await page.waitForSelector("header.top nav a");
  return page;
}
const text = (page, sel) => page.locator(sel).first().innerText();

try {
  let page = await open("/");
  const primary = page.locator('nav[aria-label="Main"]');
  check("direct destinations", (await primary.locator("a").allInnerTexts()).join("/") === "Overview/You/Markets/Apps/Network/Docs");
  await page.locator(".network[data-link=down]").waitFor();
  check("offline status links to recovery", await page.locator(".network").getAttribute("href") === "#/network/node");
  check("missing reserves produce no quotes", (await text(page,"main h1")) === "Node unavailable" && !await page.locator(".sum output,.viz-svg,.quote").count());
  if (SHOTS) await page.screenshot({ path: SHOTS + "offline.png", fullPage: true });

  const routes = await primary.locator("a").evaluateAll(as => as.map(a => a.hash));
  const theme = () => page.getByLabel("Theme", {exact:true});
  const paper = () => page.evaluate(() => getComputedStyle(document.documentElement).backgroundColor);
  const light = await paper();
  check("System is the default", await theme().inputValue() === "system");
  await theme().selectOption("dark");
  const dark = await paper();
  await theme().selectOption("light");
  check("theme overrides", dark !== light && (await paper()) === light);
  await theme().selectOption("system");
  await page.emulateMedia({colorScheme:"dark"});
  check("system changes without reload", (await paper()) === dark);
  await theme().selectOption("light");
  await page.reload();
  check("override survives reload", await theme().inputValue() === "light" && await paper() === light);
  for (const width of [1280,390]) {
    await page.setViewportSize({width,height:820});
    await primary.getByText("Network", {exact:true}).click();
    await page.getByRole("button", { name:"Search the network" }).click();
    check(width + " search focuses", await page.locator(".lookup input").evaluate(i=>i===document.activeElement));
    await page.keyboard.press("Escape");
    check(width + " dismissal returns focus", await page.locator(".search-trigger").evaluate(b=>b===document.activeElement));
    if (SHOTS) await page.screenshot({path: SHOTS + width + "-network.png"});
    for(const hash of routes) {
      await page.evaluate(h=>{location.hash=h},hash);
      await page.waitForFunction(h=>location.hash===h,hash);
      if (hash === "#/docs") await page.locator(".docs article h1").waitFor();
      else await page.waitForTimeout(100);
      const headings = page.locator("main h1:visible");
      check(width + " " + hash, (await headings.count()) === 1 && !/page not found/i.test(await text(page,"main")) &&
        await page.evaluate(()=>document.documentElement.scrollWidth <= innerWidth));
    }
  }
  await page.goto(origin + "/#/nonesuch");
  check("unknown routes recover", /page not found/i.test(await text(page,"main h1")));
  await page.goto(origin + "/#/markets/interchain");
  check("preview starts closed", !await page.locator('[data-testid="evm-onboarding-card"]').count());
  await page.locator("summary", {hasText:"Ethereum escrow preview"}).click();
  await page.locator('[data-testid="evm-onboarding-card"]').waitFor();
  check("Ethereum preview requires deliberate expansion", await page.locator('[data-testid="evm-onboarding-card"]').isVisible());
  await page.context().close();

  page = await open("/#/docs", "dark", { width: 390, height: 820 });
  const heading = page.locator(".docs article h1");
  await heading.waitFor();
  const visible = () => heading.evaluate(h => {
    const r = h.getBoundingClientRect();
    return r.top >= 0 && r.bottom < innerHeight && r.width > 0 && h.innerText.length > 0 &&
      document.elementFromPoint(r.x + 3, r.y + 3)?.closest("h1") === h && document.documentElement.scrollWidth <= innerWidth;
  });
  check("390 cold guide opens in the viewport", await visible());
  if (SHOTS) await page.screenshot({path: SHOTS + "390-docs.png"});
  await page.locator(".docs aside select").selectOption("architecture");
  await page.getByRole("heading", {name: "Architecture and trust", exact:true}).waitFor();
  check("390 guide picker opens the article", await visible());
  await page.setViewportSize({width:1280,height:820});
  check("resizing restores guide navigation", await page.locator('.docs nav[aria-label="Documentation"]').isVisible());
  await page.goto(origin + "/#/markets/pool");
  await page.getByRole("heading", { name: "Pool offline" }).waitFor();
  check("direct offline pool has no quotes", !await page.locator(".sum output,.viz-svg,.quote").count());
  await page.context().close();

  // A page that the server made for a piece begins as the studio's, at the site's own place.
  page = await open("/studio/7");
  await page.waitForTimeout(200);
  check("/studio/7 boots as #/apps/studio/7", (await page.evaluate(() => location.pathname + location.hash)) === "/#/apps/studio/7" && (await page.locator("header.top nav a[aria-current=page]").innerText()) === "Apps"
    && (await page.locator("header.top .brand img").evaluate(i => i.complete && i.naturalWidth > 0)));
  await page.context().close();
  page = await open("/studio/0123456789abcdef0123");
  await page.waitForTimeout(200);
  check("a piece by its digest boots too", (await page.evaluate(() => location.hash)) === "#/apps/studio/0123456789abcdef0123");
  await page.context().close();

  check("no console error and no page error", errors.length === 0, errors.slice(0, 6).join(" | "));
} finally {
  await browser.close();
  server.close();
}
console.log(`\n${checks - failed} of ${checks} checks hold`);
process.exit(failed ? 1 : 0);
