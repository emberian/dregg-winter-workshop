// SPDX-License-Identifier: AGPL-3.0-or-later
// Navigation, theming, responsive layout and unavailable states without a node.
// Run against a built site via DIST. Live instruments require real reserves and are checked by the journey scripts.
//   npm run build && node scripts/shell-check.mjs [<directory for pictures>]
// Playwright is where $PLAYWRIGHT names it (its index.mjs), or installed.
import { recordNode } from "./demo-checks.mjs";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { agentTerms, checkProtocolActions } from "./protocol-actions.mjs";
import { createServer } from "node:http";
import { generateKeyPairSync, sign as signRequest } from "node:crypto";
import { readFileSync, readdirSync, existsSync, mkdirSync } from "node:fs";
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
async function open(path, scheme = "light", viewport = { width: 1320, height: 900 }, node, gateway = false) {
  const context = await browser.newContext({ viewport, colorScheme: scheme });
  const page = await context.newPage();
  page.on("console", m => { if (m.type() === "error") errors.push(`${path}: console: ${m.text()}`); });
  page.on("pageerror", e => errors.push(`${path}: page: ${e.message}`));
  await recordNode(page, origin, node);
  // The signed kernel and ledger fixtures target a direct node. The public
  // /node mount deliberately does not carry those actions. Every request
  // to this other origin is still answered by the recording above.
  if (node && !gateway) await page.addInitScript(() => localStorage.setItem("solana2/node", "http://127.0.0.1:18902"));
  page.setDefaultTimeout(6000);
  await page.goto(origin + path);
  await page.waitForSelector("header.top nav a");
  return page;
}
const text = (page, sel) => page.locator(sel).first().innerText();

// The live-route tests use a recording node. No action can reach a network.
const word = n => n.toString(16).padStart(2, "0").repeat(32);
/** What `GET /network` says on a network of the kind that is opened. The node's own test makes it again (`the_page_is_tested_on_a_network_that_a_node_tells_of`). */
const NETWORK = JSON.parse(readFileSync(new URL("network.json", import.meta.url), "utf8"));
/** Pages that wait for a word which no such network says: no proof settles what they send. Their forms are tried below with the word added. A word that a node begins to say
 * is taken out here, and the check that they are not offered says so. */
const TO_COME = { contracts: true, agents: true };
/** A network that runs programs of Solana, and has public accounts in place of private notes. */
const OTHER_KIND = { solana: "00".repeat(50), notes: false };
function fixture() {
  return {
    "/network": { ...NETWORK, name: "Shell fixture", rpc: "http://127.0.0.1", bridge: word(1), instance: word(2), vault: word(3), provenContracts: false, provenTreasuries: false, ...OTHER_KIND, ...TO_COME },
    "/status": { certified_seq: null, settled_by: "proof", vault: null }, "/relays": { relays: 2 },
    "/state": { batches: "0", slot: "0", commitment: word(1), of: null, pool: null, window: [], contracts: [], agents: [], cells: [] },
    "/evm": { accounts: [], admittedCircuits: [] },
    "/markets": null,
  };
}

async function clearingChecks() {
  const data = fixture(), sent = [], receipt = { promised: false, seq: 7 };
  const node = (path, raw) => {
    if (path === "/markets/quote") {
      const req = JSON.parse(raw);
      if (req.venue === "dark_ladder") return { current: data["/markets"].darkLadder, cursorBefore: 1, cursorAfter: 0,
        netQuoteIntoVault: "-80", netBaseOut: "-1", certValid: true };
    }
    if (["/market", "/submit", "/programs/deploy", "/programs/call", "/evm/create", "/evm/step"].includes(path)) {
      sent.push({ path, raw, body: JSON.parse(raw) });
      return receipt;
    }
    if (path.startsWith("/explore/account/")) return { history: [], crossed: [] };
    return data[path] ?? null;
  };
  const page = await open("/#/markets/root-book", "dark", { width: 390, height: 820 }, node);
  const go = async (hash, title) => {
    await page.goto(origin + "/#/" + hash);
    await page.getByRole("heading", { level: 1, name: title, exact: true }).waitFor();
  };
  const fit = () => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth);
  const button = name => page.getByRole("button", { name, exact: true });
  const fill = async fields => {
    for (const [name, val] of Object.entries(fields)) await page.locator('[name="' + name + '"]').fill(val);
  };
  const dispatch = async name => {
    await button("Review " + name).click();
    await button("Send " + name).click();
    await page.getByText("Node receipt", { exact: true }).first().waitFor();
    return sent.at(-1);
  };
  try {
    for (const [route, title] of [["root-book", "RootBook"], ["dark-ladder", "DarkLadder"], ["scoring-dealer", "Scoring dealers"], ["polytope-margin", "Polytope margin escrows"]]) {
      await go("markets/" + route, title);
      await page.getByText("Inactive on this network.", { exact: true }).waitFor();
      check("inactive " + route + " has no order form", !await page.locator("main form,main .quote").count() && await fit());
    }
    const kernel = { kind: "kernel", address: word(9), owner: word(10), sponsor: word(11), weight: "3", reward: "10", given: "1",
      bounty: "80", principal: "100", maxNodes: "100", maxSteps: "50", number: "0", slbc: "01", slrn: "02",
      weights: { mul: "1", and: "2", shifted: "3", shout: "4" } };
    data["/state"].contracts.push(kernel);
    // A one-leaf Ethereum account trie. Only the path check uses real evidence.
    const hash = h => Buffer.from(keccak_256(Buffer.from(h, "hex"))).toString("hex");
    const leaf = "f86aa120" + hash("ab".repeat(20)) + "b846f8448080a0" + word(20) + "a0" + word(21);
    data["/evm"].accounts.push({ address: word(255), root: hash(leaf), asset: "0", seq: "0", chain: "1", token: "ab".repeat(20),
      reserve: "12".repeat(20), vk: "cd".repeat(50), port: [], unit: "1", law: "weth9", hasLocalVault: true });
    data["/markets"] = { slot: "1", asset: "1", books: [], clmm: { address: word(13), ranges: [], sqrtPrice: "18446744073709551616" },
      hall: { address: word(14), market: { goods: [] }, waiting: [], ended: [], resolved: [] },
      darkLadder: { address: word(4), asset: "1", lotSize: "10", cursor: 1, totalLots: 2, baseLots: "1", quoteLamports: "80",
        proofMode: "circuit_checked", backed: true, boundaryPrice: "80", lastClear: null, bins: [{ price: "80", filledLots: "1", openLots: "1", totalLots: "2" }] },
      rootBook: { venue: word(5), cash: word(6), assets: [word(7)], channels: 2, tiers: 4, queuedOrders: 1, indicative: true, lastClear: null },
      claims: [{ name: "Weather", proofMode: "unproved", of: { address: word(15), q: "100", shape: { ranges: { cuts: ["10"] } }, legs: ["Cold", "Warm"] },
        dealer: { address: word(8), proofMode: "circuit_checked", cash: "12", b: "4", subsidy: "9", inventory: ["2","3"], pricesQ62: [], nurbsDensity: [],
          trades: "1", feesCollected: "1", kappaBps: "2", kappaPrimeBps: "3" } }],
      polytopeCovers: [{ escrow: word(16), owner: word(17), proofMode: "unproved", posted: "120", lockedLamports: "120", settled: false,
        markets: [word(15)], separableCollateral: "130", savings: "10", certDigest: word(18), bands4Proven: false, needsOpening: true }] };
    await page.reload();
    await go("markets/scoring-dealer", "Scoring dealer");
    await page.getByText("Cash / subsidy", { exact: true }).waitFor();
    await page.getByText(/requires an L1 proof/).first().waitFor();
    check("dealer opens its canonical account and withholds unproved writes", page.url().includes("/scoring-dealer/") &&
      !await page.getByRole("button", { name: /^(Buy from the dealer|Sell to the dealer|Submit signed order)$/ }).count() && await fit());
    await go("markets/polytope-margin", "Polytope margin");
    await page.getByText("Originally posted", { exact: true }).waitFor();
    check("margin links its covered market", (await text(page, "main")).includes("Weather") && await fit());
    await go("markets/blind-combinatorial", "RootBook");
    await page.getByText("Inactive on this network.", { exact: true }).waitFor();
    check("an indicative queue offers no orders or clears", sent.length === 0 &&
      !await page.locator("main form, main input, main .go").count() && await fit());
    await go("markets/dark-ladder", "DarkLadder");
    await page.getByText(/requires an L1 proof/).first().waitFor();
    check("unproved darkLadder is readable and offers no write buttons",
      !await page.getByRole("button", { name: /^(Post limit|Tap out|Tap out one|Exit all|Buy base|Sell base|Quote sweep|Buy these lots|Sell these lots|Submit signed action)$/ }).count() && await fit());
    data["/markets"].darkLadder.proofMode = "l1_proof";
    await page.reload();
    await page.getByText(/covers sweeps only/).first().waitFor();
    check("proved darkLadder offers sweeps and withholds post/tap-out buttons",
      await button("Quote sweep").isVisible() &&
      !await page.getByRole("button", { name: /^(Post limit|Tap out|Tap out one|Exit all|Submit signed action)$/ }).count() && await fit());
    await button("Sell base").click();
    await page.getByLabel("Lots to sweep").fill("1");
    await button("Quote sweep").click();
    await page.getByText("Minimum payout", { exact: true }).waitFor();
    check("proved darkLadder quotes sweeps without Ed25519 external signer",
      !await page.getByRole("button", { name: "Submit signed action", exact: true }).count() && await fit());
    const prevNetwork = data["/network"], prevStatus = data["/status"];
    data["/network"] = { ...prevNetwork, settledBy: "committee", l1Proved: false };
    delete data["/network"].l1Proofs;
    data["/status"] = { ...prevStatus, settled_by: "committee" };
    await page.reload();
    await page.getByLabel(/Price per lot/).waitFor();
    const sign = async (act, index = 0) => {
      const panel = page.locator("section.panel").filter({has: page.getByRole("heading", { name: index ? "Sweep lots" : "Shielded Price Ladder" })});
      const approval = panel.locator("details").filter({ hasText: "Review and submit with an external signer" });
      if (!await approval.evaluate(d => d.open)) await approval.locator("summary").click();
      await panel.getByLabel(/Signer public key/).fill(word(2));
      await panel.getByLabel(/Owner account address/).fill(word(255));
      await panel.getByText("Enter signatures for this request").click();
      await panel.getByLabel(/Account signature/).fill("01".repeat(64));
      if (act === "dark_ladder_tap_out") await panel.getByLabel(/Liquidity owner/).fill("02".repeat(64));
      const response = page.waitForResponse(r => r.request().method() === "POST"
        && ["/market", "/node/market"].includes(new URL(r.url()).pathname));
      await panel.getByText("Submit signed action").click();
      await response;
      const result = sent.at(-1);
      check(act + " uses lossless roots", result.body.act === act && result.raw.includes("18446744073709551615"));
      return result.body;
    };
    await page.getByLabel(/Price per lot/).fill("80");
    await page.getByLabel("Lots", { exact: true }).fill("1");
    await sign("dark_ladder_post");
    await button("Exit all").click();
    const tap = await sign("dark_ladder_tap_out");
    check("tap out keeps both signatures", tap.price === null && tap.lp_signature_hex !== tap.account_signature_hex);
    await button("Sell base").click();
    await page.getByLabel("Lots to sweep").fill("1");
    await button("Quote sweep").click();
    const sweep = await sign("dark_ladder_sweep", 1);
    check("sell sweep binds the quoted floor", sweep.delta_lots === -1 && sweep.min_quote === 80 && await fit());
    data["/network"] = prevNetwork;
    data["/status"] = prevStatus;
    await page.reload();

    await go("apps/kernel", "Kernel bounty");
    await fill({ from: word(255), from_new_commitment: word(11), salt: word(10), auth_hex: "01", bounty: "80" });
    check("kernel fund via direct node", (await dispatch("funding")).body.kind === "kernel_bounty_fund");
    for (const [action, name] of [["Pay", "payment"], ["Refund", "refund"]]) {
      await button(action).click();
      await fill({ to_hex: word(8), lamports: "51", signature_hex: "01".repeat(64) });
      if (action === "Refund") {
        await button("Review refund").click();
        await page.getByText(/exceeds the available amount/).waitFor();
        check("unreachable bounty only", !await button("Send refund").count());
        await fill({ lamports: "50" });
      }
      const sentAction = await dispatch(name);
      check("kernel " + action, sentAction.path === "/submit" && sentAction.body.kind === "kernel_bounty_" + action.toLowerCase());
    }
    await button("Improve").click();
    await fill({ salt: word(9), finder_hex: word(11), slbc_hex: "01", slrn_hex: "02", certificate_hex: "03" });
    check("kernel improvement distinct from row offers", (await dispatch("improvement")).body.kind === "kernel_bounty_improve" && await fit());
    await go("apps/kernel/new", "Create kernel bounty");
    await fill({ terms_hex: "01".repeat(136), slbc_hex: "01", slrn_hex: "02" });
    check("create kernel", (await dispatch("kernel bounty")).body.kind === "kernel_bounty_create");
    // The recording node checks transport. The vault gate proves the actual
    // circuit and the account payment. Here a receipt for a different payment
    // must never complete the one a user is looking at.
    const { publicKey, privateKey } = generateKeyPairSync("ed25519");
    const signer_pubkey_hex = publicKey.export({ format: "der", type: "spki" }).subarray(-32).toString("hex");
    const vault_hex = word(3), account_hex = word(255), vk_hex = word(24), commitment_hex = word(25);
    const signed = (path, payload) => {
      const request = JSON.stringify({ account_hex, vk_hex, commitment_hex, ...payload });
      const signature_hex = signRequest(null, Buffer.from(`SolanaSquared/program/v1\n${vault_hex}\n${path}\n${request}`), privateKey).toString("hex");
      return { path, vault_hex, signer_pubkey_hex, signature_hex, request };
    };
    const loadRequest = body => page.locator('main input[type="file"]').setInputFiles({
      name: "program.json", mimeType: "application/json", buffer: Buffer.from(JSON.stringify(body)),
    });
    for (const [path, title] of [["/programs/deploy", "Deploy program"], ["/evm/create", "Deploy EVM circuit"],
                                  ["/programs/call", "Call program"], ["/evm/step", "Call EVM circuit"]]) {
      await go(path.startsWith("/evm") ? "apps/evm/new" : "apps/programs", "Deploy or call a program");
      const call = path.endsWith("/call") || path.endsWith("/step");
      const envelope = signed(path, call ? { nonce: 0, fee: 1, asset: 17, lamports: 12, amount: 8, tx_hex: word(26) } : {});
      await loadRequest({ ...envelope, request: envelope.request + " " });
      await page.getByText(/signature does not match/).waitFor();
      check(path + " refuses changed signed bytes", !await button(title).count());
      await loadRequest(envelope);
      data["/programs/" + account_hex] = { address: account_hex, vk_hex, commitment_hex, nonce: "1",
        transaction_hex: word(27), proofMode: "l1_proof", batch: "7", port: [] };
      await button(title).click();
      await page.getByText(/settled account differs/).waitFor();
      const offered = sent.at(-1);
      check(path + " forwards signed bytes and refuses another payment", offered.path === path &&
        offered.body.request === envelope.request && offered.body.signature_hex === envelope.signature_hex &&
        !await page.getByText("Settled by proof", { exact: true }).count() && await fit());
    }
    await go("apps/evm", "EVM account");
    await page.getByText("Inspect storage root and code hash").click();
    await fill({ path: leaf });
    await button("Check account path").click();
    await page.getByText("Storage root", { exact: true }).waitFor();
    check("account path opens storage and code under the reported root",
      await page.getByTitle(word(20)).count() === 1 && await page.getByTitle(word(21)).count() === 1);
    await fill({ path: leaf.slice(0, -2) + "ff" });
    await button("Check account path").click();
    check("a changed leaf cannot retain the old storage root", !await page.getByTitle(word(20)).count());
    check("legacy EVM account is read-only", !await button("Review step").count() && await fit());
    if (SHOTS) await page.screenshot({path: SHOTS + "390-evm.png", fullPage: true});
    await go("apps/kernel/new", "Create kernel bounty");
    delete receipt.seq;
    await fill({ terms_hex: "01".repeat(136), slbc_hex: "01", slrn_hex: "02" });
    await button("Review kernel bounty").click();
    await button("Send kernel bounty").click();
    await page.getByText(/incomplete receipt/).waitFor();
    check("malformed preconfirmation gives no receipt link", !await page.locator('a[href$="/undefined"]').count() &&
      !await page.getByText("Node receipt", { exact: true }).count());
  } catch (e) {
    console.error("On", page.url(), sent.map(t => t.body.kind ?? t.body.act), (await text(page, "main")).slice(0, 1200), errors.slice(-4));
    throw e;
  } finally { await page.context().close(); }
}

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
  await page.getByRole("region", { name: "Recorded prices" }).waitFor();
  check("recorded prices offer no sample trades", !await page.locator('[data-testid="evm-onboarding-card"], [data-testid="ia-flow"]').count()
    && !/sample liquidity|sample dealer|escrow preview|simulation/i.test(await text(page, "main")));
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
  await page.locator('.docs nav[aria-label="Documentation"]').waitFor({ state: "visible" });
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

  {
    const said = { ...fixture(), "/network": NETWORK };
    check("the opened network says no word of what is to come", !Object.keys(TO_COME).some(k => k in NETWORK) && NETWORK.settledBy === "proof");
    const app = await open("/#/apps", "light", { width: 390, height: 820 }, path => path.startsWith("/explore/account/") ? { history: [], crossed: [] } : said[path] ?? null);
    await app.getByRole("link", { name: "Child ledgers" }).waitFor();
    check("no page of what is to come is offered", !await app.locator('a[href="#/apps/treasury/open"],a[href="#/apps/kernel/new"]').count() &&
      await app.locator('a[href="#/apps/treasury/new"]').count() > 0);
    await app.evaluate(() => { location.hash = "#/apps/agent/new"; });
    await app.getByRole("heading", { name: "App accounts are unavailable on this network" }).waitFor();
    check("no form for agent", !await app.locator("[data-action]").count());
    for (const kind of ["identity", "contract"]) {
      await app.evaluate(h => { location.hash = h; }, "#/apps/" + kind + "/new");
      await app.getByText("This action is unavailable on this network.").waitFor();
      check("no form for " + kind, !await app.locator("[data-action]").count());
    }
    await app.evaluate(() => { location.hash = "#/apps/treasury/new"; });
    await app.locator('[data-action="treasury_open"]').waitFor();
    check("opened network offers proven treasury creation", await app.locator('[data-action="treasury_open"]').count() === 1);
    await app.context().close();
  }
  await clearingChecks();
  // An unsigned draft never sends on review. Only the recording node receives
  // these requests, including the two creation paths allowed by the front.
  checkProtocolActions(check);
  {
    const calls = [], data = fixture(), hex = "11".repeat(32);
    const capture = (path, body) => {
      if (body && ["/submit", "/improve"].includes(path)) { calls.push([path, body]); return { seq: 17, promised: false }; }
      if (path.startsWith("/explore/account/")) return { history: [], crossed: [] };
      return data[path] ?? null;
    };
    data["/state"].contracts = [{ address: hex, owner: hex, unit: "100", count: "10", reward: "2", genesis: "ab".repeat(50),
      circuit: "00".repeat(8), cost: "10", rows: "10", steps: "1", reads: "0", released: "0", principal: "300", bounty: "2" }];
    const ledger = { address: hex, batches: "7", lamports: "4200000000", commitment: "77".repeat(50), state_hex: "aa", accounts: [] };
    data["/child/0"] = ledger;
    data["/ledger/" + hex] = { ...ledger, instance: hex, code: hex, lamports: "2000000000" };
    const app = await open("/#/apps", "light", { width: 390, height: 820 }, capture);
    const go = async hash => { await app.evaluate(h => { location.hash = h; }, hash); };
    const review = async key => {
      const form = app.locator('[data-action="' + key + '"]');
      await form.getByRole("button", { name: "Review request" }).click();
      return form;
    };
    const send = async form => {
      await form.getByRole("button", { name: "Send to node" }).click();
      await form.getByText(/queued this request for batch 17/).waitFor();
    };
    await app.getByRole("link", { name: "Create an app account" }).click();
    await app.getByRole("link", { name: "Create an agent" }).click();
    await app.getByLabel(/Agent terms/).fill(agentTerms);
    if (SHOTS) await app.screenshot({ path: SHOTS + "390-agent-create.png", fullPage: true });
    await app.getByLabel(/Initial mind/).fill("00".repeat(16));
    await app.getByLabel(/Agent number/).fill("18446744073709551615");
    const agent = await review("agent_create");
    check("agent review stays local on mobile", !calls.length && await agent.getByText("Download JSON").isVisible() &&
      await app.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    await send(agent);
    check("agent submits exact u64", calls[0][0] === "/submit" && calls[0][1].includes('"number":18446744073709551615'));
    await go("#/apps/identity/new");
    await app.getByLabel(/Initial account and certificate/).fill("a0".repeat(256));
    await send(await review("agile_create"));
    check("verifier creation takes certificate route", calls[1][0] === "/improve" && JSON.parse(calls[1][1]).kind === "agile_create");
    await go("#/apps/contract/new");
    await app.getByLabel(/Contract terms/).fill("00".repeat(214));
    await app.getByLabel(/Circuit code/).fill("00".repeat(8));
    await app.getByLabel(/Admission statement/).fill("1 2");
    await app.getByLabel(/Admission certificate/).fill("1234");
    const create = await review("bounty_create");
    const [download] = await Promise.all([app.waitForEvent("download"), create.getByText("Download JSON").click()]);
    const saved = JSON.parse(readFileSync(await download.path(), "utf8"));
    check("bounty creation exports a direct-node request", calls.length === 2 && saved.kind === "bounty_create" &&
      saved.statement_words.join() === "1,2" && await create.getByText(/direct node/).isVisible());
    await go("#/apps/contract");
    await app.getByText("Release principal", { exact: true }).click();
    await app.getByLabel(/Solana recipient/).fill(hex);
    await app.getByLabel(/Principal to release/).fill("301");
    await app.getByLabel(/Owner signature/).fill("ab".repeat(64));
    const pay = await review("bounty_pay");
    check("principal cannot spend the reward", await pay.getByRole("alert").isVisible() && calls.length === 2);
    await app.getByLabel(/Principal to release/).fill("10");
    await send(await review("bounty_pay"));
    const release = JSON.parse(calls[2][1]);
    check("release binds selected contract and omits derived wires", calls[2][0] === "/submit" && release.kind === "bounty_pay" &&
      release.address_hex === hex && release.lamports === 10 && release.wires_hex === null);
    await go("#/apps/ledgers");
    await app.getByRole("button", { name: "Read child" }).click();
    await app.getByText("4.2 SOL", { exact: true }).waitFor();
    await app.getByLabel(/Ledger path/).fill(hex);
    await app.getByRole("button", { name: "Read ledger" }).click();
    await app.getByText("2 SOL", { exact: true }).waitFor();
    check("child and nested ledger show separate snapshots", !await app.getByText("4.2 SOL", { exact: true }).count() &&
      await app.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    if (SHOTS) await app.screenshot({ path: SHOTS + "390-ledger-state.png", fullPage: true });
    await app.getByText("Settle a child batch", { exact: true }).click();
    await app.locator('[data-action="settle_child"]').getByLabel(/Child number/).fill("0");
    await app.getByLabel(/Parent message/).fill("abcd");
    await app.getByLabel(/Child batch proof/).fill("00".repeat(60) + "01000000ab");
    await send(await review("settle_child"));
    const batch = JSON.parse(calls[3][1]);
    check("child proof goes to the certificate endpoint", calls[3][0] === "/improve" && batch.kind === "settle_child" &&
      batch.child === 0 && batch.message_hex === "abcd" && !("above" in batch));
    await go("#/apps/across/new");
    await app.getByLabel(/Transaction salt/).fill(hex);
    await app.getByRole("group", { name: "leg 1" }).getByLabel(/^Account/).fill(hex);
    await app.getByLabel(/New commitment/).fill(hex);
    await app.getByLabel(/Encoded proof leg/).fill("aa");
    await send(await review("across_instances"));
    check("panel proof stays externally tagged", JSON.parse(calls[4][1]).legs[0].shown.Panel === "aa");
    await app.getByRole("button", { name: "Edit request" }).click();
    const phex = "22".repeat(32);
    await app.getByLabel(/Proof type/).selectOption("Contract");
    await app.getByLabel(/Contract opening/).fill("ccdd");
    await app.getByLabel(/ClosingBook lane-18 proof/).fill("eeff");
    await send(await review("across_instances"));
    const cshown = JSON.parse(calls[5][1]).legs[0].shown.Contract;
    check("proven contract move submits Contract opening and proof", cshown?.opening_hex === "ccdd" && cshown?.proof_hex === "eeff");
    await go("#/apps/treasury/new");
    await app.getByLabel(/Owner public key/).fill(hex);
    await app.getByLabel(/Floor digest/).fill("bb".repeat(50));
    await app.getByLabel(/Circuit code/).fill("00".repeat(8));
    await app.getByLabel(/Admission statement/).fill("1 2");
    await app.getByLabel(/Admission certificate/).fill("1234");
    const vault = await review("treasury_create");
    check("treasury creation provides its public descriptor before sending", await vault.getByLabel(/Copy vault descriptor/).isVisible() &&
      calls.length === 6 && await app.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    await app.context().close();
    data["/state"].contracts = [];
    data["/state"].provenContracts = [{ proofMode: "l1_proof", l1Proved: true, improvementCheck: "zolean", address: phex, owner: hex,
      shapes: [hex, phex], reward: "100", number: "1", statement: { root: ["1", "2", "3", "4", "5", "6"], depth: "7" },
      first: "00".repeat(8), circuit: "00".repeat(8), cost: "6", rows: "2", steps: "2", reads: "0", released: "20000000", principal: "10000000", bounty: "400",
      nonce: "3", lamports: "10000400" }];
    const provenPage = await open("/#/apps/contract", "light", { width: 390, height: 820 }, capture);
    await provenPage.getByText(/Settled in L1 batch proof/).first().waitFor();
    check("proven contract page shows L1 proof settlement", await provenPage.locator("main").innerText().then(t => t.includes("Settled in L1 batch proof")));
    await provenPage.context().close();
    Object.assign(data["/network"], { contracts: false, provenContracts: true, provenTreasuries: true });
    const treasury = await open("/#/apps/treasury/new", "light", { width: 390, height: 820 }, capture, true);
    const form = treasury.locator('[data-action="treasury_open"]');
    await form.getByLabel(/Owner account/).fill(hex);
    await form.getByLabel(/Treasury number/).fill("18446744073709551615");
    await form.getByRole("button", { name: "Review request" }).click();
    check("public treasury review states the cap", await form.getByText(/Exactly 0.02 SOL per payment/).isVisible() &&
      !await form.getByText(/direct node/).count() && await treasury.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    await send(form);
    const [route, wire] = calls.at(-1);
    check("public treasury sends all 64 bits", route === "/submit" && JSON.parse(wire).kind === "treasury_open" &&
      wire.includes('"number":18446744073709551615'));
    await treasury.context().close();
  }

  // The page's policy refuses a style attribute, and a view that no check opens reports none. A static `style` ends up in the markup of a compiled template.
  const styled = readdirSync(join(DIST, "assets")).filter(f => f.endsWith(".js") && /<[a-z][\w-]*(?:\s[^<>`]*)?\sstyle=/.test(readFileSync(join(DIST, "assets", f), "utf8")));
  check("no built template has a style attribute", /style-src 'self'[;"]/.test(index) && !styled.length, styled.join(" "));
  check("no console error and no page error", errors.length === 0, errors.slice(0, 6).join(" | "));
} finally {
  await browser.close();
  server.close();
}
console.log(`\n${checks - failed} of ${checks} checks hold`);
process.exit(failed ? 1 : 0);
