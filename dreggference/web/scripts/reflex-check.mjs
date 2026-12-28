// SPDX-License-Identifier: AGPL-3.0-or-later
// After a site build, run PLAYWRIGHT=/path/to/playwright/index.mjs node scripts/reflex-check.mjs.
// The node is a recording, including proof-policy updates. No submission leaves the browser.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { preview } from "vite";
import { recordNode } from "./demo-checks.mjs";
import { base58 } from "../wallet-ext/src/wire.ts";
import { template, reflexRequest } from "../src/lib/reflex.ts";
import { reflexHome } from "../src/lib/reflex_home.ts";

const { chromium } = await import(process.env.PLAYWRIGHT ?? "playwright");
const net = JSON.parse(readFileSync(new URL("network.json", import.meta.url), "utf8"));
// The recorded descriptor mixes bridge ids from two runs. Use one synthetic direct exit.
if (net.escape?.direct) net.escape.verifier = net.bridge;
const state = { l1Proved: true, batches: "0", slot: "0", commitment: "25".repeat(32),
  of: null, pool: null, window: [], contracts: [], agents: [], cells: [], venueProofs: [] };
const target = "af".repeat(32);
const empty = { next: null, cut: null, inbox: [], dues: [], last: null, held: "0", treasury: "0", reserve: "0",
  spent: "0", epoch: "0", spent_epoch: "0", epoch_slots: "1000", epoch_cap: "10000000", bounty: "5000", lapse: "3600",
  episodes: "0", wake_at: null, next_mind: null, beacon: net.agentBeacon, room: 8, words: 16 };
state.agents.push({ ...empty, address: target, least_fee: "25000", words: 16, room: 8, memory: ["1", "0"],
  mind: { is: "reflex", rules: [
    { tag: "2", odds: 256, times: "1", does: [] },
    { tag: "9", odds: 256, times: "4", does: [] },
  ] } });
state.venueProofs.push({ venue: "agent", address: target, proofMode: "l1_proof", l1Proved: true });
const status = { certified_seq: null, settled_by: "proof", vault: null };
const calls = [], errors = [], reads = [];
function answer(path, raw) {
  if (reads.length < 30) reads.push(path);
  if (path === "/network") return net;
  if (path === "/status") return status;
  if (path === "/state") return state;
  if (path === "/relays") return { relays: 2 };
  if (path === "/submit" || path === "/improve") {
    calls.push({ path, raw });
    return { promised: false, seq: 7 };
  }
  return null;
}

const browser = await chromium.launch();
const server = await preview({ configFile: false, preview: { host: "127.0.0.1", port: 0 },
  build: { outDir: process.env.DIST ?? "dist" } });
const origin = "http://127.0.0.1:" + server.httpServer.address().port;
const page = await browser.newPage({ viewport: { width: 390, height: 844 } });
page.on("dialog", d => d.accept());
page.on("pageerror", e => errors.push(e.stack || e.message));
page.setDefaultTimeout(12000);
try {
  await recordNode(page, origin, answer);
  await page.goto(origin + "/#/apps/agent/new");
  const builder = page.locator("[data-reflex-builder]");
  const button = name => builder.getByRole("button", { name, exact: true });
  const fit = async () => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  await button("Review rules").waitFor();
  await page.getByLabel(/Agent terms/).waitFor();
  await fit();
  await button("Split payment").click();
  const first = "14".repeat(32), second = "af".repeat(32);
  await builder.getByLabel(/Solana² account/).first().fill(first);
  await builder.getByLabel(/Solana² account/).last().fill(base58(second));
  await builder.getByLabel(/Treasury before/).fill("0.001");
  assert.match(await builder.locator(".refused").innerText(), new RegExp(base58(second)));
  await button("Move action up").click();
  assert.match(await builder.locator(".refused").innerText(), new RegExp(base58(first)));
  await fit();
  await button("Recurring payment").click();
  await builder.getByLabel(/Solana² account/).fill(first);
  await builder.getByText("If no more mail arrives").waitFor();
  await fit();
  await builder.getByLabel(/Simulate a wakeup/).check();
  await builder.getByText("Rule 2 fires").waitFor();
  await builder.getByText("Keeper reward deducted first.").waitFor();
  await button("Relay").click();
  const targets = builder.getByLabel(/Use a tag from this network/);
  assert.equal(await targets.locator("option").count(), 2);
  await targets.selectOption({ index: 1 });
  assert.equal(await builder.getByLabel(/Agent address/).inputValue(), base58(target));
  assert.equal(await builder.getByLabel(/Fee to send/).inputValue(), "0.000025");
  await builder.getByLabel(/Simulate a wakeup/).uncheck();
  await builder.getByText(/Write to .* with tag 9/).waitFor();
  await page.setViewportSize({ width: 1280, height: 900 });
  await fit();
  const left = await builder.locator(".reflex-rule").first().boundingBox();
  const right = await builder.locator(".reflex-try").boundingBox();
  assert.ok(left && right && left.x + left.width <= right.x, "the preview sits beside the rules on desktop");
  await page.setViewportSize({ width: 390, height: 844 });
  await button("Grants").click();
  await builder.locator("summary").first().click();
  const instance = "18446744073709551615";
  await builder.getByLabel(/Instance number/).fill(instance);
  const { draft, request } = reflexRequest(template("Grants"), net.agentBeacon, instance);
  const home = reflexHome(draft.terms_hex, draft.mind_hex, BigInt(instance), net.agentShape);
  await button("Review rules").click();
  assert.equal(await builder.locator("[data-reflex-address]").innerText(), base58(home));
  await fit();
  const shape = net.agentShape;
  net.agentShape = "12".repeat(32);
  await button("Create empty agent").click();
  await builder.getByText(/network changed/).waitFor();
  assert.deepEqual(calls, []);
  net.agentShape = shape;
  await button("Edit rules").click();
  await button("Review rules").click();
  await button("Create empty agent").click();
  await builder.getByText(/Node receipt 7/).waitFor();
  assert.deepEqual(calls, [{ path: "/submit", raw: request.body }]);
  const link = builder.getByRole("link", { name: /Open agent/ });
  assert.equal(await link.count(), 0);
  state.agents.push({ ...empty, address: home, least_fee: "5000", memory: ["0"],
    mind: { is: "reflex", digest: "79".repeat(50), rules: [{ tag: "1", odds: 256, times: "10", does: ["pay the sender"] }] } });
  state.batches = "1"; status.certified_seq = 0;
  await builder.getByText(/Waiting for the node to show its proof policy/).waitFor();
  assert.equal(await link.count(), 0);
  state.venueProofs = [{ venue: "agent", address: home, l1Proved: true, proofMode: "l1_proof" }];
  state.batches = "2"; status.certified_seq = 1;
  await link.waitFor();
  assert.equal(await link.getAttribute("href"), "#/apps/agent/" + base58(home));
  await link.click();
  await page.getByRole("region", { name: "Fund this agent" }).waitFor();
  await page.getByLabel(/Letter tag/).waitFor();
  assert.equal(calls.length, 1);
  assert.deepEqual(errors, []);
  console.log("PASS mobile rules, split order, recurring, relay, grant address, shape change, exact request and account policy");
} catch (e) {
  console.error(errors, reads, (await page.locator("body").innerText()).slice(-1500));
  if (await page.getByText("Offline", { exact: true }).count()) {
    await page.goto(origin + "/#/apps");
    await page.waitForTimeout(300);
    console.error((await page.locator("body").innerText()).slice(0, 900));
  }
  throw e;
} finally {
  await browser.close();
  await server.close();
}
