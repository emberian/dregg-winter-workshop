// SPDX-License-Identifier: AGPL-3.0-or-later
// Headless Chromium Playwright verification for the four flagship browser desks:
//   1. AutopoieticVenue ($DREGG LP shares + 4-arm dependency gauges + H1a venue_order)
//   2. ScoringDealer (Continuous B-spline & multi-outcome Q62 quotes + complete-set redeem)
//   3. PolytopeMargin (bands4 collars + unilateral maturity settlement)
//   4. PartitionHall (Combinatorial outcome bids/offers + Walrasian clearing + claim collection)
//
// Usage:
//   node scripts/flagship-desks-check.mjs --mode e2e [--dist DIR] [--shots DIR]
//   node scripts/flagship-desks-check.mjs --mode live --node URL [--site URL | --dist DIR] [--shots DIR]
import assert from "node:assert/strict";
import { createServer } from "node:http";
import { existsSync, mkdirSync, readFileSync } from "node:fs";
import { extname, join } from "node:path";
import { createRequire } from "node:module";
import { fileURLToPath, pathToFileURL } from "node:url";
import { blake3 } from "@noble/hashes/blake3.js";
import { base58 } from "../wallet-ext/src/wire.ts";
import { venueBatch } from "../wallet-ext/tests/venue-batch.mjs";
import { polytopeEscrow } from "../wallet-ext/src/polytope.ts";
import { Q62, dealerGrid, prepareDealer, foundingSubsidy } from "../src/lib/q3_protocols.ts";
import { optionalLine, readyNode, recordNode } from "./demo-checks.mjs";

const env = process.env;
const { chromium } = env.PLAYWRIGHT
  ? await import(pathToFileURL(env.PLAYWRIGHT).href)
  : createRequire(import.meta.url)("playwright");
const root = fileURLToPath(new URL("..", import.meta.url));
const arg = n => process.argv.includes(n) ? process.argv[process.argv.indexOf(n) + 1] : undefined;
const mode = arg("--mode") ?? "e2e";
const shots = arg("--shots");
const dist = arg("--dist") ?? join(root, "dist");
if (shots) mkdirSync(shots, { recursive: true });

const MIME = {
  ".html": "text/html; charset=utf-8",
  ".js": "text/javascript",
  ".css": "text/css",
  ".svg": "image/svg+xml",
  ".wasm": "application/wasm",
  ".json": "application/json",
  ".png": "image/png",
};

function startDistServer(dir) {
  return new Promise((resolve, reject) => {
    const server = createServer((req, res) => {
      const path = decodeURIComponent(new URL(req.url, "http://x").pathname);
      const file = join(dir, path === "/" ? "index.html" : path);
      if (!file.startsWith(dir) || !existsSync(file)) {
        res.writeHead(404);
        res.end("Not found.\n");
        return;
      }
      res.writeHead(200, { "content-type": MIME[extname(file)] ?? "application/octet-stream" });
      res.end(readFileSync(file));
    });
    server.once("error", reject);
    server.listen(0, "127.0.0.1", () => resolve({ server, origin: `http://127.0.0.1:${server.address().port}` }));
  });
}

// --- Mode 1: Live node inspection (verifies real /markets & /markets/quote + honest unproved gating on l1-proof localnet) ---
async function runLive() {
  const NODE = arg("--node") ?? env.DEMO_NODE;
  assert.ok(NODE, "Pass --node URL or DEMO_NODE for --mode live");
  let site = (arg("--site") ?? env.DEMO_SITE)?.replace(/\/+$/, "");
  let srv;
  if (!site) {
    const started = await startDistServer(dist);
    srv = started.server;
    site = started.origin;
  }
  await readyNode(site, NODE);
  const { ok: m } = await (await fetch(NODE + "/markets")).json();
  assert.ok(m, "live node returned null /markets");
  const browser = await chromium.launch();
  const errors = [];
  const sentWrites = [];
  try {
    const context = await browser.newContext({ viewport: { width: 1280, height: 900 } });
    await context.addInitScript(u => localStorage.setItem("solana2/node", u), NODE);
    const page = await context.newPage();
    page.setDefaultTimeout(30_000);
    page.on("pageerror", e => errors.push("pageerror: " + e.message));
    page.on("console", msg => {
      if (msg.type() === "error" && !optionalLine(msg) && !/\/relays.*404|status of 4(00|29)/.test(msg.text())) {
        errors.push("console: " + msg.text());
      }
    });
    page.on("request", r => {
      if (r.method() === "POST" && (r.url().endsWith("/market") || r.url().endsWith("/submit"))) {
        sentWrites.push(r.url());
      }
    });
    const shot = async name => { if (shots) await page.screenshot({ path: join(shots, `live-${name}.png`), fullPage: true }); };
    const fit = async label => {
      const ok = await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth);
      assert.ok(ok, `${label}: horizontal overflow at current viewport`);
    };

    // 1. Markets catalog lists flagship venues cleanly
    await page.goto(site + "/#/markets");
    await page.getByRole("heading", { level: 1, name: "Markets" }).waitFor();
    await shot("markets-catalog");
    await fit("live markets catalog 1280");

    // 2. AutopoieticVenue desk (if seeded) or Liquidity & rewards tab
    const autoVenue = m.autopoieticVenues?.[0];
    if (autoVenue) {
      await page.goto(site + "/#/markets/autopoietic-venue/" + base58(autoVenue.address));
      const panel = page.getByRole("region", { name: "$DREGG Liquidity & Dependency Gauges" });
      await panel.waitFor();
      await panel.getByText("LP shares", { exact: true }).waitFor();
      await panel.getByText(/Frozen exit notice:/).waitFor();
      if (autoVenue.proofMode !== "l1_proof") {
        await panel.getByText(/Not yet proved on this network/).first().waitFor();
        assert.equal(await panel.getByRole("button", { name: /^(Buy these shares|Exit these shares|Tick gauge|Endow reward pool)$/ }).count(), 0);
      }
      await shot("autopoietic-venue");
      await fit("live autopoietic-venue 1280");
      console.log("live ok: AutopoieticVenue", autoVenue.address.slice(0, 12), "proofMode=", autoVenue.proofMode);
    }

    // 3. B-Spline ScoringDealer desk
    const curveClaim = m.claims?.find(c => "curve" in c.of.shape && c.dealer);
    if (curveClaim) {
      await page.goto(site + "/#/markets/claims/" + base58(curveClaim.of.address));
      const curvePanel = page.getByRole("region", { name: "Continuous Payoff Curve" });
      await curvePanel.waitFor();
      await curvePanel.getByText(/Knots:/).waitFor();
      if (curveClaim.dealer.proofMode !== "l1_proof") {
        await curvePanel.getByText(/Not yet proved on this network/).first().waitFor();
        assert.equal(await curvePanel.getByRole("button", { name: /^(Buy this basket|Sell this basket)$/ }).count(), 0);
      }
      await shot("bspline-dealer");
      await fit("live bspline-dealer 1280");
      console.log("live ok: B-spline ScoringDealer", curveClaim.dealer.address.slice(0, 12), "proofMode=", curveClaim.dealer.proofMode);
    }

    // 4. Multi-outcome ScoringDealer + PartitionHall desk
    const rangeClaim = m.claims?.find(c => !("curve" in c.of.shape) && c.dealer && c.hall) ?? m.claims?.find(c => c.hall);
    if (rangeClaim) {
      await page.goto(site + "/#/markets/claims/" + base58(rangeClaim.of.address));
      const hallPanel = page.getByRole("region", { name: /PartitionHall/ });
      await hallPanel.waitFor();
      if (rangeClaim.proofMode !== "l1_proof") {
        await hallPanel.getByText(/Not yet proved on this network/).first().waitFor();
        assert.equal(await hallPanel.getByRole("button", { name: "Place the order", exact: true }).count(), 0);
      }
      await shot("partition-hall");
      await fit("live partition-hall 1280");
      console.log("live ok: PartitionHall", rangeClaim.of.address.slice(0, 12), "proofMode=", rangeClaim.proofMode);
    }

    // 5. PolytopeMargin desk (via Portfolio margin tab)
    await page.goto(site + "/#/markets/clmm/" + base58(m.clmm.address));
    await page.getByRole("button", { name: "Portfolio margin", exact: true }).click();
    const marginPanel = page.getByRole("region", { name: "Cross-Market Portfolio Margin" });
    await marginPanel.waitFor();
    if (m.claims.filter(c => !c.outcome).length >= 2) {
      const collarBtn = marginPanel.getByRole("button", { name: "Build bands4 collar", exact: true });
      await collarBtn.waitFor();
      await collarBtn.click();
      await marginPanel.getByText("Polytope collateral floor", { exact: true }).waitFor();
      // Locking legacy PolytopeEscrow collars is always disabled on proof networks.
      if (m.l1Proved !== false) {
        await marginPanel.getByText(/Not yet proved on this network/).first().waitFor();
        assert.equal(await marginPanel.getByRole("button", { name: "Fund collar cover", exact: true }).count(), 0);
      }
    }
    await shot("polytope-margin");
    await fit("live polytope-margin 1280");
    console.log("live ok: PolytopeMargin bands4 collar quote & gating verified");

    // 6. Mobile 390px check across flagship views
    await page.setViewportSize({ width: 390, height: 820 });
    await fit("live polytope-margin 390");
    if (curveClaim) {
      await page.goto(site + "/#/markets/claims/" + base58(curveClaim.of.address));
      await page.getByRole("region", { name: "Continuous Payoff Curve" }).waitFor();
      await fit("live bspline-dealer 390");
      await shot("390-bspline-dealer");
    }

    assert.deepEqual(sentWrites, [], "live read/unproved check must not submit writes");
    assert.deepEqual(errors, [], "live console/page errors: " + errors.join(" | "));
    console.log("flagship live pass");
  } finally {
    await browser.close();
    if (srv) srv.close();
  }
}

// --- Mode 2: Full E2E with recording gateway (both l1_proof enabled + unproved disabled verification per desk) ---
const le = n => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(n)); return b; };
const u32 = n => { const b = Buffer.alloc(4); b.writeUInt32LE(n); return b; };
const blob = b => Buffer.concat([u32(b.length), b]);
const word = n => n.toString(16).padStart(2, "0").repeat(32);

function makeAutopoieticOpening(epoch = 3n, depth = 10n) {
  const words64 = (...xs) => Buffer.concat(xs.map(le));
  const key = Buffer.concat([
    words64(7, 1, 0, 7), u32(1), words64(10, 12, 18), Buffer.alloc(1, 0),
    words64(500, 125, 20, 100, 5, 20, 5),
    u32(1), Buffer.from([2]), le(8453), Buffer.alloc(52, 1), words64(2, 10, 55, 2, 100),
    Buffer.alloc(210, 0), le(1), Buffer.alloc(16, 0),
  ]);
  const state = Buffer.concat([
    words64(0, 0, 0, 0), Buffer.alloc(1, 0),
    u32(1), le(2), Buffer.alloc(16, 0), Buffer.alloc(16, 0), le(depth),
    le(2n * Q62), le(0), le(Q62), le(0),
    words64(20, 30, 60, 0, 3, 10, epoch, 20, 12, 12),
    u32(1), words64(100, 7), Buffer.alloc(32, 1), u32(0), u32(0), Buffer.from([7]),
  ]);
  return Buffer.concat([blob(key), state]).toString("hex");
}

async function runE2e() {
  const { server, origin } = await startDistServer(dist);
  const NETWORK = JSON.parse(readFileSync(new URL("network.json", import.meta.url), "utf8"));
  const browser = await chromium.launch();
  const errors = [];

  const VENUE_ADDR = word(0x41), OTHER_DEALER = word(0x49);
  const CURVE_MARKET = word(0x51), CURVE_DEALER = word(0x52);
  const RANGE_MARKET = word(0x53), RANGE_DEALER = word(0x54);
  const RESOLVED_M1 = word(0x55), RESOLVED_M2 = word(0x56);
  const OWNER_ADDR = word(0x61), CERT_HEX = "aabbccdd", POS_HEX = word(0x62);
  const CERT_DIGEST = Buffer.from(blake3(Buffer.from(CERT_HEX, "hex"))).toString("hex");
  const VERIFIED_ESCROW = polytopeEscrow({
    owner: OWNER_ADDR, markets: [RESOLVED_M1, RESOLVED_M2], posted: 120_000n, separableCollateral: 200_000n,
    bandsSets: 4n, certHex: CERT_HEX, positionHex: POS_HEX,
  }).address;
  const UNPROVED_ESCROW = polytopeEscrow({
    owner: OWNER_ADDR, markets: [RESOLVED_M1, RESOLVED_M2], posted: 120_000n, separableCollateral: 200_000n,
    bandsSets: null, certHex: CERT_HEX, positionHex: POS_HEX,
  }).address;

  const curveShape = { curve: { degree: 1, knots: ["0", "0", "3", "3"], step: "1" } };
  const curveOf = { address: CURVE_MARKET, shape: curveShape, legs: ["Low", "High"], q: "100000000", opens: "1", deadline: "4000", epochSlots: "1000", rule: "", profile: "everyday80", hall: { lot: "1", level: "1000000", levels: 102, start: "0", open: "3", clear: "10" } };
  const curveGrid = dealerGrid(curveOf);
  const curveSubsidy = foundingSubsidy(1_000_000n, curveGrid.states.length);
  const rangeOf = { address: RANGE_MARKET, shape: { ranges: { cuts: ["100", "200"] } }, legs: ["Under 100", "100 to 200", "Over 200"], q: "100000000", opens: "1", deadline: "4000", epochSlots: "1000", rule: "", profile: "everyday80", hall: { lot: "1", level: "1000000", levels: 102, start: "0", open: "3", clear: "10" } };
  const rangeGrid = dealerGrid(rangeOf);
  const rangeSubsidy = foundingSubsidy(1_000_000n, rangeGrid.states.length);

  function buildState(provedDesks) {
    const mode = provedDesks ? "l1_proof" : "unproved";
    const coverMode = provedDesks ? "l1_proof" : "unproved";
    const venueProofs = [
      { venue: "clmm", address: word(0x13), proofMode: "l1_proof", l1Proved: true },
      { venue: "autopoieticVenue", address: VENUE_ADDR, proofMode: mode, l1Proved: true },
      // Deliberately add ANOTHER address with l1_proof when provedDesks === false to prove zero cross-address leakage!
      ...(!provedDesks ? [{ venue: "scoringDealer", address: OTHER_DEALER, proofMode: "l1_proof", l1Proved: true }] : []),
      { venue: "scoringDealer", address: CURVE_DEALER, proofMode: mode, l1Proved: true },
      { venue: "scoringDealer", address: RANGE_DEALER, proofMode: mode, l1Proved: true },
      { venue: "claims", address: CURVE_MARKET, proofMode: mode, l1Proved: true },
      { venue: "claims", address: RANGE_MARKET, proofMode: mode, l1Proved: true },
      { venue: "polytopeMargin", address: VERIFIED_ESCROW, proofMode: coverMode, l1Proved: true },
      { venue: "polytopeMargin", address: UNPROVED_ESCROW, proofMode: "unproved", l1Proved: true },
    ];
    const venueSummary = {
      proofMode: mode, l1Proved: true, address: VENUE_ADDR, base: "7", lotSize: "1", quote: "0", reward: "7",
      lockedReward: "9007199254740993", dreggAsset: "7", lockedDregg: "9007199254740993",
      totalShares: "10", lastSlot: "12", feePerShareQ62: String(2n * Q62),
      rewardPerShareQ62: String(Q62), reward_per_share_x64: String(4n * Q62),
    };
    const curveDealer = {
      proofMode: mode, l1Proved: true, address: CURVE_DEALER, keyless: true,
      b: "1000000", cash: String(curveSubsidy), subsidy: String(curveSubsidy), potential: "0",
      inventory: ["0", "0"], kappaBps: "12", kappaPrimeBps: "18", stateCount: curveGrid.states.length,
      trades: "0", feesCollected: "0",
      pricesQ62: [String(Q62 / 2n), String(Q62 / 2n)], rawSimplexQ62: [String(Q62 / 2n), String(Q62 / 2n)],
      hullAtoms: [{ world: "0", weight: "1" }, { world: "3", weight: "1" }], hullMass: "2", dutchBookFree: true,
      nurbsDensity: curveGrid.samples.map(s => ({ x: String(s.x), basisQ62: s.basis.map(String), densityQ62: String(Q62 / 2n) })),
    };
    const rangeDealer = {
      proofMode: mode, l1Proved: true, address: RANGE_DEALER, keyless: true,
      b: "1000000", cash: String(rangeSubsidy), subsidy: String(rangeSubsidy), potential: "0",
      inventory: ["0", "0", "0"], kappaBps: "12", kappaPrimeBps: "18", stateCount: rangeGrid.states.length,
      trades: "0", feesCollected: "0",
      pricesQ62: [String(Q62 / 3n), String(Q62 / 3n), String(Q62 - 2n * (Q62 / 3n))],
      rawSimplexQ62: [String(Q62 / 3n), String(Q62 / 3n), String(Q62 - 2n * (Q62 / 3n))],
      hullAtoms: [], hullMass: String(Q62), dutchBookFree: true, nurbsDensity: [],
    };
    const gaugeOpening = makeAutopoieticOpening(3n, 10n);
    return {
      venueProofs,
      venueSummary,
      curveDealer,
      rangeDealer,
      gaugeOpening,
      "/network": { ...NETWORK, name: provedDesks ? "Flagship L1-Proof Fixture" : "Staged Unproved Fixture", rpc: "http://127.0.0.1", instance: word(2), vault: word(3), settledBy: "proof", l1Proved: true },
      "/status": { certified_seq: 1, settled_by: "proof", l1Proved: true, vault: { seq: 2, held_lamports: "1000000000", deposits_waiting: 0, frozen: false, solvent: true } },
      "/relays": { relays: 2 },
      "/state": { batches: "2", slot: "14", commitment: word(1), light: "", of: null, pool: null, window: [], venueProofs, l1Proved: true },
      "/chains": { followed_hex: "0000000000000000" },
      "/markets": {
        l1Proved: true, venueProofs, slot: "14", asset: "1", house: word(99), feeParts: "10", gives: { lamports: "0", tokens: "0", to: [] },
        clmm: { proofMode: "l1_proof", l1Proved: true, takersOnly: true, address: word(0x13), reserves: { lamports: "1000000000", tokens: "100000000" }, sqrtPrice: "18446744073709551616", liquidity: "1000000", tick: 0, ticks: [{ sqrtPrice: "9223372036854775808", net: "1000000" }, { sqrtPrice: "36893488147419103232", net: "-1000000" }], ranges: [] },
        books: [],
        hall: { proofMode: mode, l1Proved: true, address: word(0x14), stores: [], market: { goods: [], level: "1000000", levels: 102, most: "100", start: "0", open: "3", clear: "10" }, batch: "4", closes: "15", quotes: [], waiting: [], ended: [], resolved: [] },
        autopoieticVenues: [venueSummary],
        claims: [
          { proofMode: mode, l1Proved: true, name: "SOL B-Spline Forecast", reads: "tokens_for_sol", sets: "5", now: "2", watch: { from: "1", every: "1", count: 10, until: "100", taken: 2, asks: { of: "last" }, given: null }, notes: 2, outcome: null, of: curveOf, dealer: curveDealer, hall: { most: "100", batch: "4", closes: "18", waiting: [], ended: [], last: { seq: "1", batch: "3", prices: ["50000000", "50000000"], sets: "2", orders: 2 } } },
          { proofMode: mode, l1Proved: true, name: "SOL Range Partition", reads: "tokens_for_sol", sets: "5", now: "150", watch: { from: "1", every: "1", count: 10, until: "100", taken: 2, asks: { of: "mean" }, given: null }, notes: 3, outcome: null, of: rangeOf, dealer: rangeDealer, hall: { most: "100", batch: "4", closes: "18", waiting: [{ deposit: word(0x88), batch: "4", late: "28", sell: true, basket: [0, 0], limit: "40", lots: "2", owner: word(0x77) }], ended: [], last: { seq: "1", batch: "3", prices: ["30000000", "40000000", "30000000"], sets: "1", orders: 3 } } },
          { proofMode: mode, l1Proved: true, name: "Resolved Market A", reads: "rule", sets: "2", now: null, watch: { from: "1", every: "1", count: 1, until: "5", taken: 1, asks: { of: "last" }, given: null }, notes: 2, outcome: { number: "1", pays: ["0", "100000000"] }, of: { address: RESOLVED_M1, shape: { ranges: { cuts: ["1"] } }, legs: ["No", "Yes"], q: "100000000", opens: "1", deadline: "10", epochSlots: "10", rule: "", profile: "everyday80", hall: null }, dealer: null, hall: null },
          { proofMode: mode, l1Proved: true, name: "Resolved Market B", reads: "rule", sets: "2", now: null, watch: { from: "1", every: "1", count: 1, until: "5", taken: 1, asks: { of: "last" }, given: null }, notes: 2, outcome: { number: "0", pays: ["100000000", "0"] }, of: { address: RESOLVED_M2, shape: { ranges: { cuts: ["1"] } }, legs: ["No", "Yes"], q: "100000000", opens: "1", deadline: "10", epochSlots: "10", rule: "", profile: "everyday80", hall: null }, dealer: null, hall: null },
        ],
        polytopeCovers: [
          { proofMode: coverMode, l1Proved: true, owner: OWNER_ADDR, escrow: VERIFIED_ESCROW, markets: [RESOLVED_M1, RESOLVED_M2], posted: "120000", lockedLamports: "120000", separableCollateral: "200000", savings: "80000", bandsSets: "4", bands4Proven: true, certDigest: CERT_DIGEST, positionHex: POS_HEX, settled: false, needsOpening: false, paidAlone: null },
          { proofMode: "unproved", l1Proved: true, owner: OWNER_ADDR, escrow: UNPROVED_ESCROW, markets: [RESOLVED_M1, RESOLVED_M2], posted: "120000", lockedLamports: "120000", separableCollateral: "200000", savings: "80000", bandsSets: null, bands4Proven: false, certDigest: CERT_DIGEST, positionHex: POS_HEX, settled: false, needsOpening: false, paidAlone: null },
        ],
      },
    };
  }

  async function exerciseFixture(provedDesks) {
    const label = provedDesks ? "proved" : "unproved";
    const fx = buildState(provedDesks);
    const quotes = [];
    const node = (path, raw) => {
      if (path.startsWith("/explore/account/")) return { history: [], crossed: [] };
      if (path === "/markets/quote") {
        const req = JSON.parse(raw);
        quotes.push(req);
        if (req.venue === "autopoietic_venue") {
          return {
            opening: req.opening ? fx.gaugeOpening : null,
            venue: fx.venueSummary, slot: "14", quoteSlot: "15", epoch: "3", epochSlots: "5",
            rewardPerShareQ62: String(3n * Q62), reward_per_share_x64: String(12n * Q62),
            feePot: "20", rewardPot: "30", endowment: "60", spent: "20", epochCap: "90", reserveFloor: "10",
            room: "50", target: "20", liquidityPerSlot: "5", proverPerWeight: "1", proverPot: "3",
            keeperCap: "7", keeperPot: "10", compileBps: "300", keeperBps: "500",
            cohorts: [{ epoch: "2", shares: "10", asset: "4200000000000001", feeStartQ62: "0", rewardStartQ62: String(Q62 / 2n) }],
            feeds: [{ source: { kind: "EVM", chain: "8453", account: "05".repeat(20) }, block: "9007199254740992", clock: "7", stale: "8", grace: "2", perSlot: "10", cap: "55", slotsPerBlock: "2", fullRefresh: "50", finalizedTip: "9007199254740993", claimable: "15" }],
            position: req.position ? { epoch: String(req.position.epoch), shares: String(req.position.shares), unlocked: true, baseLots: "1", quote: "10", fees: "2", patronage: "2", claimableFees: "2", claimableReward: "2", claims: [] } : null,
            relayer: req.tip ? { feed: req.tip.feed, block: raw.match(/"block":(\d+)/)?.[1] ?? String(req.tip.block), amount: "15" } : null,
          };
        }
        if (req.venue === "scoring_dealer") {
          const isCurve = req.address === CURVE_MARKET;
          const d = isCurve ? fx.curveDealer : fx.rangeDealer;
          const g = isCurve ? curveGrid : rangeGrid;
          const pricer = prepareDealer(d, g.states);
          return pricer({ receive: req.receive.map(BigInt), deliver: req.deliver.map(BigInt) });
        }
        if (req.venue === "claims") {
          const k = req.address === CURVE_MARKET ? 2 : 3;
          return { pays: req.at.map(() => Array.from({ length: k }, (_, i) => i === 0 ? "100000000" : "0")) };
        }
        if (req.venue === "claim_hall") {
          return { prices: ["35000000", "35000000", "30000000"], filled: String(req.lots), orders: 2 };
        }
        if (req.venue === "portfolio_margin") {
          return {
            posted: "100000000", separableCollateral: "200000000", savings: "100000000",
            unit: "1", certHex: CERT_HEX, bindingHex: word(7), positionHex: POS_HEX,
            bandsSets: req.prove_bands ? "4" : null, bandsProofHex: req.prove_bands ? "ab".repeat(16) : null,
            bands4Proven: Boolean(req.prove_bands),
            ...(req.prove_bands ? { marginProof: { instance: word(2), facets: 6, thresholds: 4, proofHex: "cd".repeat(16) } } : {}),
          };
        }
        if (req.venue === "polytope_settle") {
          const half = req.only === "claim";
          return {
            escrow: req.escrow_hex, slot: "15", txHex: word(0x91),
            liabilityOwed: "50000", excessCollateralRefund: "70000", extraLamportsReturned: "0",
            notes: [], closes: !half,
            accounts: [{ address: OWNER_ADDR, lamports: half ? "50000" : "120000", nonce: "1", messageHex: "aa".repeat(50) }],
          };
        }
      }
      return fx[path] ?? null;
    };

    const context = await browser.newContext({ viewport: { width: 1280, height: 900 } });
    const page = await context.newPage();
    page.setDefaultTimeout(15_000);
    page.on("console", m => { if (m.type() === "error") errors.push(`${label} console: ${m.text()}`); });
    page.on("pageerror", e => errors.push(`${label} pageerror: ${e.message}`));
    await recordNode(page, origin, node);
    // Respond with valid Solana JSON-RPC for the fixture's Solana RPC endpoint (both direct rpc and node /solana relay proxy)
    // so "Where it lives" shows cleanly with zero JS error.
    await page.route(url => url.pathname === "/solana" || (url.hostname === "127.0.0.1" && url.port === ""), route => {
      if (route.request().method() === "POST") {
        let id = 1;
        try { id = JSON.parse(route.request().postData() ?? "{}").id ?? 1; } catch {}
        return route.fulfill({
          status: 200,
          contentType: "application/json",
          body: JSON.stringify({ jsonrpc: "2.0", id, result: { context: { slot: 1 }, value: null } }),
        });
      }
      return route.fallback();
    });
    await page.addInitScript(() => localStorage.setItem("solana2/node", "http://127.0.0.1:18902"));
    const shot = async name => { if (shots) await page.screenshot({ path: join(shots, `${label}-${name}.png`), fullPage: true }); };
    const fit = async tag => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), `${label} ${tag} overflowed viewport`);

    // 1. AutopoieticVenue direct route + cohort table + 4-arm dependency stream UI
    await page.goto(origin + "/#/markets/autopoietic-venue/" + base58(VENUE_ADDR));
    const lpPanel = page.getByRole("region", { name: "$DREGG Liquidity & Dependency Gauges" });
    await lpPanel.waitFor();
    await lpPanel.getByText("LP shares", { exact: true }).waitFor();
    assert.equal(await lpPanel.getByText("Shielded LP shares").count(), 0, "public LP shares must not be labeled Shielded");
    await lpPanel.getByText(/Frozen exit notice:/).waitFor();
    await lpPanel.getByText(/Epoch cohorts/).waitFor();
    await lpPanel.getByText("420000…0001").waitFor();
    // Cohort table must fit full-width at 1280px without clipping the last column!
    const cohortFits = await page.evaluate(() => {
      const t = document.querySelector(".cohort-table");
      return !!t && !!t.parentElement && t.scrollWidth <= t.parentElement.clientWidth + 2;
    });
    assert.ok(cohortFits, `${label} cohort-table clipped horizontally at 1280px`);
    // "Where it lives" must show cleanly without raw JS error!
    await page.getByText("Nothing at this address", { exact: true }).waitFor();
    assert.equal(await page.getByText(/Cannot destructure/).count(), 0, "Where it lives must not show raw JS error");
    await lpPanel.getByText("Thin-pair LP stream", { exact: true }).waitFor();
    await lpPanel.getByText("Finality relayer bounty", { exact: true }).waitFor();
    await lpPanel.getByText("Circuit optimization jackpot", { exact: true }).waitFor();
    await lpPanel.getByText("Batch keeper rebate", { exact: true }).waitFor();
    if (provedDesks) {
      await lpPanel.getByText("Dependency stream actions", { exact: true }).waitFor();
      await lpPanel.getByText("Endow reverse-Dutch reward pool", { exact: true }).click();
      await lpPanel.getByText("Claim finality relayer bounty", { exact: true }).click();
      await lpPanel.getByRole("button", { name: "Quote relayer tip", exact: true }).click();
      await lpPanel.getByText("15 $DREGG").waitFor();
      // On proof networks, unsupported relayer bounty & supercompilation jackpot stay disabled (#25440).
      await lpPanel.getByText(/not supported by the current general_autopoietic proof key/).first().waitFor();
      assert.equal(await lpPanel.getByRole("button", { name: "Claim relayer bounty", exact: true }).count(), 0);
    } else {
      await lpPanel.getByText(/Not yet proved on this network/).first().waitFor();
      assert.equal(await lpPanel.getByText("Dependency stream actions", { exact: true }).count(), 0);
      assert.equal(await lpPanel.getByRole("button", { name: "Buy these shares", exact: true }).count(), 0);
    }
    await fit("autopoietic-venue 1280");
    await shot("1-autopoietic-venue");

    // 2a. B-Spline ScoringDealer desk
    await page.goto(origin + "/#/markets/claims/" + base58(CURVE_MARKET));
    const curvePanel = page.getByRole("region", { name: "Continuous Payoff Curve" });
    await curvePanel.waitFor();
    await curvePanel.getByText(/Knots:/).waitFor();
    await curvePanel.getByText(/Q62 weights:/).waitFor();
    await curvePanel.getByRole("button", { name: "Verify quote with node", exact: true }).click();
    await curvePanel.getByText(/Node quote verified:/).first().waitFor();
    if (provedDesks) {
      await curvePanel.getByRole("button", { name: "Fill complete set redeem", exact: true }).waitFor();
    } else {
      await curvePanel.getByText(/Not yet proved on this network/).first().waitFor();
      assert.equal(await curvePanel.getByRole("button", { name: /^(Buy this basket|Sell this basket|Fill complete set redeem)/ }).count(), 0);
    }
    await fit("bspline-dealer 1280");
    await shot("2-bspline-dealer");

    // 2b + 4. Multi-outcome ScoringDealer & PartitionHall desk
    await page.goto(origin + "/#/markets/claims/" + base58(RANGE_MARKET));
    const dealerPanel = page.getByRole("region", { name: "Scoring dealer" });
    await dealerPanel.waitFor();
    await dealerPanel.getByText("Implied probabilities (Q62)", { exact: true }).waitFor();
    const hallPanel = page.getByRole("region", { name: /PartitionHall/ });
    await hallPanel.waitFor();
    await hallPanel.getByText("Last Walrasian clearing in", { exact: false }).waitFor();
    if (provedDesks) {
      await dealerPanel.getByLabel("Claim units").fill("50000");
      await dealerPanel.getByRole("button", { name: "Verify quote with node", exact: true }).click();
      await dealerPanel.getByText(/Node quote verified:/).first().waitFor();
      await dealerPanel.getByRole("button", { name: "Fill complete set redeem", exact: true }).waitFor();
      await hallPanel.getByRole("button", { name: "Verify quote with node", exact: true }).click();
      await hallPanel.getByText("Node estimated fill", { exact: true }).waitFor();
    } else {
      await dealerPanel.getByText(/Not yet proved on this network/).first().waitFor();
      assert.equal(await dealerPanel.getByRole("button", { name: /^(Buy from the dealer|Sell to the dealer|Fill complete set redeem)/ }).count(), 0);
      await hallPanel.getByText(/Not yet proved on this network/).first().waitFor();
      assert.equal(await hallPanel.getByRole("button", { name: "Place the order", exact: true }).count(), 0);
    }
    await fit("multi-dealer-and-hall 1280");
    await shot("3-dealer-and-partition-hall");

    // 3. PolytopeMargin desk (bands4 collar preset + verified vs unproved cover callout + locking disabled on proof networks + unilateral settlement preview)
    await page.goto(origin + "/#/markets/polytope-margin/" + base58(VERIFIED_ESCROW));
    const coverPanel = page.getByRole("region", { name: "Collateral and settlement" });
    await coverPanel.waitFor();
    if (provedDesks) {
      await coverPanel.getByText("Covers every listed outcome in full. It cannot be liquidated.", { exact: true }).waitFor();
      await coverPanel.getByRole("button", { name: "Claim share only (unilateral)", exact: true }).click();
      await coverPanel.getByRole("button", { name: "Preview settlement", exact: true }).click();
      await coverPanel.getByText("No (other share stays locked)", { exact: true }).waitFor();
    } else {
      assert.equal(await coverPanel.getByText(/Covers every listed outcome in full/).count(), 0, "unproved cover must NEVER claim full outcome coverage");
      await coverPanel.getByText("Unproved cover", { exact: true }).waitFor();
    }
    const marginPanel = page.getByRole("region", { name: "Cross-Market Portfolio Margin" });
    await marginPanel.getByRole("button", { name: "Build bands4 collar", exact: true }).click();
    await marginPanel.getByText("Polytope collateral floor", { exact: true }).waitFor();
    // Must-change #1: On ANY proof network (even when another escrow has l1_proof!), new collar locking MUST stay disabled!
    await marginPanel.getByText(/bands4 collateral proof quote \(locking not yet proved/).waitFor();
    assert.equal(await marginPanel.getByText(/Covers every listed outcome in full/).count(), 0, "proof network new-collar quote must never claim full coverage while locking is unproved");
    await marginPanel.getByText(/Not yet proved on this network/).first().waitFor();
    assert.equal(await marginPanel.getByRole("button", { name: "Fund collar cover", exact: true }).count(), 0, "Fund collar cover must be hidden on proof networks");
    await fit("polytope-margin 1280");
    await shot("4-polytope-margin");

    // Check unproved cover explicitly even on proved network
    await page.goto(origin + "/#/markets/polytope-margin/" + base58(UNPROVED_ESCROW));
    const badCover = page.getByRole("region", { name: "Collateral and settlement" });
    await badCover.waitFor();
    assert.equal(await badCover.getByText(/Covers every listed outcome in full/).count(), 0, "unproved cover must NEVER show verified coverage claim");
    await badCover.getByText("Unproved cover", { exact: true }).waitFor();

    // Responsive 390px phone viewport check
    await page.setViewportSize({ width: 390, height: 820 });
    await page.goto(origin + "/#/markets/autopoietic-venue/" + base58(VENUE_ADDR));
    await page.getByRole("region", { name: "$DREGG Liquidity & Dependency Gauges" }).waitFor();
    await fit("autopoietic-venue 390");
    await shot("5-390-autopoietic");

    await context.close();
    console.log(`e2e ok (${label}): all 4 flagship desks verified (${quotes.length} /markets/quote calls)`);
  }

  try {
    await exerciseFixture(true);
    await exerciseFixture(false);
    await exerciseSessionActs();
    assert.deepEqual(errors, [], "e2e console/page errors: " + errors.join(" | "));
    console.log("flagship e2e pass");
  } finally {
    await browser.close();
    server.close();
  }

  // Phase 3: Mount the real SolidJS flagship desk components in headless Chromium with an unlocked session
  // wired to a real `Ledger` instance backed by a recording node, proving every button click runs through
  // `session.act(...)` -> `/markets/quote` -> `wallet.approve(...)` -> `POST /market` -> batch confirmation.
  async function exerciseSessionActs() {
    const { createServer: createViteServer } = await import("vite");
    const vite = await createViteServer({
      root,
      configFile: join(root, "vite.config.ts"),
      logLevel: "error",
      server: { port: 0, strictPort: false, host: "127.0.0.1", hmr: false },
      plugins: [{
        name: "h1b-session-acts",
        enforce: "pre",
        transform(code, id) {
          if (id.endsWith("/views/market_instruments.tsx")) {
            return code + '\nexport { render } from "solid-js/web";';
          }
          if (id.endsWith("/views/claims.tsx")) {
            return code + '\nexport { render as renderClaims } from "solid-js/web";';
          }
        },
      }],
    });
    const fx = buildState(true);
    const ME = word(0x22), HERE = OWNER_ADDR;
    fx["/markets"].claims[1].hall.ended = [{
      deposit: word(0x89), batch: "3", owner: ME, lamports: "40000000", legs: [{ leg: 0, amount: "1" }],
    }];
    let batchSeq = 4, slotNum = 14;
    // Ledger verifies the new header before session.act returns, while the desk still
    // shows the previous batch. Carry the recorded sequence in each mock proof.
    const header = () => (batchSeq - 1).toString(16).padStart(2, "0");
    const submittedActs = [];
    await vite.listen();
    const viteOrigin = `http://127.0.0.1:${vite.httpServer.address().port}`;
    const apiOrigin = viteOrigin + "/mock-node";
    const context = await browser.newContext({ viewport: { width: 1280, height: 900 } });
    const page = await context.newPage();
    page.setDefaultTimeout(15_000);
    page.on("pageerror", e => errors.push("acts pageerror: " + e.message));
    await page.route(viteOrigin + "/acts-harness", r => r.fulfill({ contentType: "text/html", body: "<!doctype html><html><body><main></main></body></html>" }));
    await page.route(apiOrigin + "/**", route => {
      const req = route.request();
      const raw = req.postData() ?? "";
      const pathname = new URL(req.url()).pathname.slice("/mock-node".length);
      const reply = ok => route.fulfill({ status: 200, contentType: "application/json", body: JSON.stringify({ ok }) });
      if (pathname === "/status") return reply({ ...fx["/status"], certified_seq: batchSeq - 1 });
      if (pathname === "/state") return reply({ ...fx["/state"], light: header(), batches: String(batchSeq), slot: String(slotNum) });
      if (pathname === "/next") return reply({ seq: String(batchSeq), slot: String(slotNum + 1) });
      if (pathname === "/markets") return reply({ ...fx["/markets"], slot: String(slotNum) });
      if (pathname.startsWith("/light/batch/")) {
        const action = submittedActs.at(-1)?.order?.action?.do;
        assert.ok(action === "lock" || action === "burn");
        return reply(venueBatch(batchSeq - 1, { tx: word(0x75), venue: VENUE_ADDR, owner: HERE, nonce: 1n,
          cash: action === "burn" ? 12n - 5000n : -5000n, asset: "7", tokens: action === "burn" ? 3n : 0n, issue: true }));
      }
      if (pathname === "/chains") return reply(fx["/chains"]);
      if (pathname.startsWith("/light/account/")) {
        return reply({ package_hex: header(), owner_hex: null, data_hex: null, number: "0", escape: { signer: "00" } });
      }
      if (pathname === "/markets/quote") {
        const body = JSON.parse(raw);
        if (body.venue === "autopoietic_venue") {
          return reply({
            opening: body.opening ? fx.gaugeOpening : null,
            venue: fx.venueSummary, slot: String(slotNum), quoteSlot: String(slotNum + 1), epoch: "3", epochSlots: "5",
            rewardPerShareQ62: String(3n * Q62), reward_per_share_x64: String(12n * Q62),
            feePot: "20", rewardPot: "30", endowment: "60", spent: "20", epochCap: "90", reserveFloor: "10",
            room: "50", target: "20", liquidityPerSlot: "5", proverPerWeight: "1", proverPot: "3",
            keeperCap: "7", keeperPot: "10", compileBps: "300", keeperBps: "500",
            cohorts: [{ epoch: "2", shares: "10", asset: "4200000000000001", feeStartQ62: "0", rewardStartQ62: String(Q62 / 2n) }],
            feeds: [{ source: { kind: "EVM", chain: "8453", account: "05".repeat(20) }, block: "9007199254740992", clock: String(slotNum + 1 - 8), stale: "8", grace: "2", perSlot: "10", cap: "55", slotsPerBlock: "2", fullRefresh: "50", finalizedTip: "9007199254740993", claimable: "15" }],
            position: body.position ? { epoch: String(body.position.epoch), shares: String(body.position.shares), unlocked: true, baseLots: "1", quote: "10", fees: "2", patronage: "2", claimableFees: "2", claimableReward: "2", claims: [] } : null,
            relayer: body.tip ? { feed: body.tip.feed, block: raw.match(/"block":(\d+)/)?.[1] ?? String(body.tip.block), amount: "15" } : null,
          });
        }
        if (body.venue === "venue_order") {
          const act = body.order.action;
          let lamports = -5000n, asset = "7", amount = 0n, rights = [];
          if (act.do === "endow") { amount = -BigInt(act.amount); }
          else if (act.do === "lock") { rights = [{ kind: String((1n << 62n) + 3n), asset: "42", change: String(act.shares), balance: "0" }]; }
          else if (act.do === "burn") { lamports = 12n - 5000n; amount = 3n; rights = [{ kind: String((1n << 62n) + BigInt(act.epoch)), asset: "42", change: String(-BigInt(act.shares)), balance: "10" }]; }
          return reply({
            tx: word(0x75), holder: HERE, home: body.order.address, message_hex: word(0x76),
            nonce: "1", slot: String(slotNum + 1), until: String(body.order.until),
            keys: rights.length ? [body.order.address, HERE] : [HERE, body.order.address],
            lamports: String(lamports), asset, amount: String(amount), rights,
            proofMode: "l1_proof",
          });
        }
        if (body.venue === "bearer_trade") {
          const of = body.of;
          if (of.do === "autopoietic_venue") {
            const legHex = String(of.leg_hex);
            const moveHex = legHex.slice(fx.gaugeOpening.length - 2);
            const tag = moveHex.slice(0, 2);
            let lamports = -5000n, asset = "0", amount = 0n, rights = [];
            if (tag === "00") { asset = "7"; amount = -1000000n; }
            else if (tag === "01") { rights = [{ kind: String((1n << 62n) + 3n), asset: "42", change: "1", balance: "0" }]; }
            else if (tag === "02") { lamports = 12n - 5000n; asset = "7"; amount = 3n; rights = [{ kind: String((1n << 62n) + 2n), asset: "42", change: "-1", balance: "10" }]; }
            return reply({
              home: VENUE_ADDR, slot: String(slotNum + 1), message_hex: "aa".repeat(50),
              tx: word(0x71), holder: HERE, keys: [HERE, VENUE_ADDR],
              lamports: String(lamports), asset, amount: String(amount), rights,
            });
          }
          if (of.do === "dealer_trade") {
            const isCurve = of.receive.length === 2;
            const d = isCurve ? fx.curveDealer : fx.rangeDealer;
            const g = isCurve ? curveGrid : rangeGrid;
            const q = prepareDealer(d, g.states)({ receive: of.receive.map(BigInt), deliver: of.deliver.map(BigInt) });
            const net = BigInt(q.netLamportsIntoDealer);
            const rights = of.deliver.map((del, i) => ({ kind: String(i), asset: String(100 + i), change: String(BigInt(del) - BigInt(of.receive[i])), balance: "1000000000" }))
              .filter(r => r.change !== "0");
            return reply({
              home: d.address, slot: String(slotNum + 1), message_hex: "aa".repeat(50),
              tx: word(0x72), holder: HERE, keys: [HERE, d.address],
              lamports: String(-net - 5000n), asset: "0", amount: "0", rights,
            });
          }
        }
        if (body.venue === "claim_notes") {
          return reply({ leaves: [], spent: [], records: [] });
        }
        if (body.venue === "claims") {
          const k = body.address === CURVE_MARKET ? 2 : 3;
          return reply({ pays: body.at.map(() => Array.from({ length: k }, (_, i) => i === 0 ? "100000000" : "0")) });
        }
        if (body.venue === "portfolio_margin") {
          return reply({
            posted: "100000000", separableCollateral: "200000000", savings: "100000000",
            unit: "1", certHex: CERT_HEX, bindingHex: word(7), positionHex: POS_HEX,
            bandsSets: "4", bandsProofHex: "ab".repeat(16), bands4Proven: true,
            marginProof: { instance: word(2), facets: 6, thresholds: 4, proofHex: "cd".repeat(16) },
          });
        }
        if (body.venue === "polytope_settle") {
          const half = body.only === "claim";
          return reply({
            escrow: body.escrow_hex, slot: String(slotNum + 1), txHex: word(0x91),
            liabilityOwed: "50000", excessCollateralRefund: "70000", extraLamportsReturned: "0",
            notes: [], closes: !half,
            accounts: [{ address: HERE, lamports: half ? "50000" : "120000", nonce: "1", messageHex: "aa".repeat(50) }],
          });
        }
      }
      if (pathname === "/market") {
        const body = JSON.parse(raw);
        submittedActs.push(body);
        batchSeq += 1;
        slotNum += 1;
        return reply({ home: VENUE_ADDR, escrow: VERIFIED_ESCROW, deposit: word(0x99), batch: String(batchSeq - 1) });
      }
      return route.fulfill({ status: 404, contentType: "application/json", body: JSON.stringify({ error: "not found: " + pathname }) });
    });
    try {
      await page.goto(viteOrigin + "/acts-harness");
      await page.evaluate(async ({ apiOrigin, fx, ME, HERE, VENUE_ADDR, CURVE_MARKET, RANGE_MARKET, VERIFIED_ESCROW }) => {
        const { LiveGauge, Dealer, Margin, Cover, render } = await import("/src/views/market_instruments.tsx");
        const { ClaimsView, renderClaims } = await import("/src/views/claims.tsx");
        const { Ledger } = await import("/wallet-ext/src/ledger.ts");
        const { Node } = await import("/wallet-ext/src/node.ts");
        const { Names } = await import("/wallet-ext/src/names.ts");
        const store = new Map();
        let currentBatch = 4, currentSlot = 14, actsCompleted = 0, lastActErr = "";
        const network = {
          name: "Acts Harness", rpc: apiOrigin, sequencer: apiOrigin,
          bridge: "11".repeat(32), vault: "22".repeat(32), chain: "33".repeat(50),
          instance: "44".repeat(32), anchor: "55".repeat(156), solana: null, programs: [],
          oneTime: true, notes: false, sealers: null, tickets: null, proved: true, settledBy: "proof",
        };
        const core = {
          call(r, proof) {
            if ((r.verifyLight || r.verifyAccount) &&
                (proof?.length !== 1 || (proof[0] !== currentBatch - 1 && proof[0] !== currentBatch))) {
              throw new Error("Unexpected recorded batch");
            }
            if (r.verifyBatch) return { seq: String(proof[0]) };
            if (r.signerKey) return "66".repeat(50);
            if (r.accountAt) return HERE;
            if (r.holding) return HERE;
            if (r.claimsKey) return "77".repeat(32);
            if (r.verifyLight) return { seq: String(proof[0]), postState: fx["/state"].commitment, signers: 3, soundnessBits: 80 };
            if (r.verifyAccount) return { seq: String(proof[0]), mine: true, held: null, plain: false, under: "77".repeat(32), commitment: "88".repeat(50), nonce: "1", lamports: "5000000000", asset: "7", tokens: "5000000000" };
            throw new Error("unhandled core call: " + JSON.stringify(r));
          },
        };
        const party = {
          core, account: { address: "ActsWallet", publicKey: ME }, network: async () => network,
          pins: async () => ({}),
          lists: () => ({ get: async k => store.get(k), set: async (k, v) => { store.set(k, v); } }),
          approve: async req => {
            if (req.update?.what?.venue) {
              return { auth: ["ef".repeat(64)], tx: "75".repeat(32), uses: [{ nonce: "1", digest: "76".repeat(32) }], change: null, until: String(req.update.until) };
            }
            if (req.claimsOrder || req.claimsTake) return { records: [], nonce: "1", signatures: ["ab".repeat(64), "cd".repeat(64)], proofs: [] };
            return { signature: "ab".repeat(64), signedDigest: "aa".repeat(50) };
          },
          holdings: async () => [], claims: async () => [], oneTimeKey: async () => "11".repeat(32),
          holdsKey: async () => true, madeOneTime: async () => {}, receive: async () => "",
          pieces: async () => [],
        };
        const names = new Names(async () => { throw new Error("no names"); });
        const ledger = new Ledger(party, names);
        const node = new Node(apiOrigin);
        const chain = {
          url: () => apiOrigin, node: () => node, network: () => network,
          state: () => ({ ...fx["/state"], batches: String(currentBatch), slot: String(currentSlot) }),
          status: () => ({ ...fx["/status"], certified_seq: currentBatch - 1 }),
          link: () => ({ is: "up" }), runs: () => ({ markets: true, proved: true }),
          settles: () => ({ done: true, seconds: 0 }),
        };
        const withLedger = ledger => ({
          me: () => ({ address: "ActsWallet", publicKey: ME }),
          elsewhere: () => undefined,
          view: () => ({ account: { mine: true, plain: false, lamports: "5000000000", asset: "7", tokens: "5000000000" }, activity: [] }),
          ledger: () => ledger,
          act: async fn => {
            lastActErr = "";
            try {
              const entry = await fn(ledger);
              currentBatch += 1;
              currentSlot += 1;
              actsCompleted += 1;
              return entry.detail || "Confirmed";
            } catch (e) {
              lastActErr = String(e?.message ?? e);
              throw e;
            }
          },
        });
        const session = withLedger(ledger);
        const makeDesk = () => ({ chain, session, all: { ...fx["/markets"], slot: String(currentSlot) }, claim: CURVE_MARKET, refresh: () => {} });
        const rootEl = document.querySelector("main");
        const mount = fn => { rootEl.innerHTML = ""; return render(fn, rootEl); };
        const waitFor = async (pred, label) => {
          for (let i = 0; i < 100; i++) {
            const x = pred();
            if (x) return x;
            if (lastActErr) throw new Error(`${label} act failed: ${lastActErr}`);
            await new Promise(r => setTimeout(r, 50));
          }
          throw new Error("Timed out waiting for: " + label + " | text=" + rootEl.innerText.slice(0, 500));
        };
        const clickActBtn = async name => {
          const before = actsCompleted;
          const btn = await waitFor(() => [...rootEl.querySelectorAll("button")].find(b => b.textContent?.trim() === name && !b.disabled), name);
          btn.click();
          await waitFor(() => actsCompleted > before, name + " act completed");
        };

        // 1. AutopoieticVenue on oneTime proof network: all 4 actions use H1a venue_order (Tick, Lock, Endow, Burn)!
        for (const step of ["tick", "lock", "endow", "exit"]) {
          const dispose = mount(() => LiveGauge({ desk: makeDesk(), initialAddress: VENUE_ADDR }));
          await waitFor(() => rootEl.textContent?.includes("Dependency stream actions"), "LiveGauge " + step);
          if (step === "tick") await clickActBtn("Tick gauge & flush LP stream");
          if (step === "lock") {
            await clickActBtn("Buy these shares");
            await waitFor(() => rootEl.querySelector(".outcome[data-is=done]")?.innerText ===
              "Done. Bought 1 LP share in epoch 3.", "LP receipt");
          }
          if (step === "endow") {
            [...rootEl.querySelectorAll("summary")].find(s => s.textContent?.includes("Endow reverse-Dutch")).click();
            await clickActBtn("Endow reward pool");
          }
          if (step === "exit") {
            [...rootEl.querySelectorAll("button")].find(b => b.textContent?.trim() === "Exit shares").click();
            await clickActBtn("Exit these shares");
          }
          dispose();
        }

        // 2. B-Spline ScoringDealer: Buy basket + Fill complete set redeem (must NOT auto-submit; user clicks Sell this basket!)
        const curveMarket = fx["/markets"].claims.find(c => c.of.address === CURVE_MARKET);
        let dispose = mount(() => Dealer({ desk: makeDesk(), market: curveMarket }));
        // A full basket is not one dealer leg. Verify that refusal with a one-time
        // account, then exercise both signed basket actions with a bearer account.
        const beforeBasket = actsCompleted;
        (await waitFor(() => [...rootEl.querySelectorAll("button")].find(b => b.textContent?.trim() === "Buy this basket" && !b.disabled), "basket")).click();
        await waitFor(() => rootEl.innerText.includes("Choose one leg per order"), "one-time multi-leg refusal");
        if (actsCompleted !== beforeBasket) throw new Error("one-time multi-leg order submitted");
        dispose();
        const bearer = { ...network, oneTime: false };
        const bearerSession = withLedger(new Ledger({ ...party, network: async () => bearer }, names));
        const basketDesk = () => ({ ...makeDesk(), chain: { ...chain, network: () => bearer }, session: bearerSession });
        dispose = mount(() => Dealer({ desk: basketDesk(), market: curveMarket }));
        await clickActBtn("Buy this basket");
        dispose();
        dispose = mount(() => Dealer({ desk: basketDesk(), market: curveMarket }));
        const beforeFill = actsCompleted;
        const fillBtn = await waitFor(() => [...rootEl.querySelectorAll("button")].find(b => b.textContent?.trim() === "Fill complete set redeem"), "fill redeem");
        fillBtn.click();
        await new Promise(r => setTimeout(r, 150));
        if (actsCompleted !== beforeFill) throw new Error("Fill complete set redeem must NOT submit immediately!");
        await clickActBtn("Sell this basket");
        dispose();

        // 3. PolytopeMargin: On proof network Fund collar cover stays hidden; unilateral Cover settlement submits exact preview!
        dispose = mount(() => Margin({ desk: makeDesk() }));
        (await waitFor(() => [...rootEl.querySelectorAll("button")].find(b => b.textContent?.trim() === "Build bands4 collar"), "preset")).click();
        await waitFor(() => rootEl.textContent?.includes("Polytope collateral floor"), "margin quote");
        if ([...rootEl.querySelectorAll("button")].some(b => b.textContent?.trim() === "Fund collar cover")) {
          throw new Error("Fund collar cover must stay disabled on a proof network!");
        }
        dispose();

        const cover = fx["/markets"].polytopeCovers.find(c => c.escrow === VERIFIED_ESCROW);
        dispose = mount(() => Cover({ desk: makeDesk(), cover, expanded: true }));
        (await waitFor(() => [...rootEl.querySelectorAll("button")].find(b => b.textContent?.trim() === "Claim share only (unilateral)"), "unilateral")).click();
        [...rootEl.querySelectorAll("button")].find(b => b.textContent?.trim() === "Preview settlement").click();
        await clickActBtn("Claim my share (unilateral)");
        dispose();

        // 4. PartitionHall: Place combinatorial order + Collect matched claims
        rootEl.innerHTML = "";
        dispose = renderClaims(() => ClaimsView({ closed: false, refresh: () => {}, chain, session, of: { ...fx["/markets"], slot: String(currentSlot) }, ready: true, address: RANGE_MARKET, at: "" }), rootEl);
        await clickActBtn("Place the order");
        await clickActBtn("Take it out");
        dispose();
      }, { apiOrigin, fx, ME, HERE, VENUE_ADDR, CURVE_MARKET, RANGE_MARKET, VERIFIED_ESCROW });

      // Assert EVERY flagship desk submitted real signed actions to POST /market!
      const kinds = submittedActs.map(a => a.act === "venue_order" ? `venue_order:${a.order.action.do}` : a.of?.do);
      assert.deepEqual(
        kinds,
        [
          "venue_order:tick",  // H1a venue_order Tick
          "venue_order:lock",  // H1a venue_order Lock
          "venue_order:endow", // H1a venue_order Endow
          "venue_order:burn",  // H1a venue_order Burn
          "dealer_trade",      // B-spline Buy basket
          "dealer_trade",      // B-spline Sell complete set (after Fill complete set redeem + user click)
          "polytope_settle",   // unilateral claim settlement matching preview
          "bid",               // PartitionHall combinatorial bid
          "take",              // PartitionHall collect matched claims
        ],
        "unexpected submitted acts: " + JSON.stringify(kinds),
      );
      assert.equal(submittedActs[0].signature_hex, "ef".repeat(64), "venue_order sends raw one-time signature_hex");
      assert.equal(submittedActs[1].order.action.shares, 1, "venue_order lock shares");
      assert.equal(submittedActs[2].order.action.amount, 1000000, "venue_order endow amount");
      assert.equal(submittedActs[3].order.action.epoch, 2, "venue_order burn epoch");
      assert.deepEqual(submittedActs[5].of.receive[0], submittedActs[5].of.receive[1], "complete set sell has equal leg amounts");
      assert.equal(submittedActs[6].of.only, "claim", "polytope_settle carries unilateral only=claim");
      assert.equal(submittedActs[7].of.do, "bid", "PartitionHall bid");
      assert.equal(submittedActs[8].of.do, "take", "PartitionHall take");
      console.log(`e2e session.act ok: ${submittedActs.length}/9 real signed batch-confirmed actions across all 4 flagship desks (4 via H1a venue_order)`);
    } finally {
      await context.close();
      await vite.close();
    }
  }
}

if (mode === "live") await runLive();
else await runE2e();
