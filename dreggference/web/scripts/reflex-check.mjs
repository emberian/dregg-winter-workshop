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
if (net.escape?.direct) assert.equal(net.escape.verifier, net.bridge);
const state = { l1Proved: true, batches: "0", slot: "0", commitment: "25".repeat(32),
  of: null, pool: null, window: [], contracts: [], agents: [], cells: [], venueProofs: [] };
const target = "af".repeat(32);
// Public Agent::to_bytes with a nonzero use count and no pending items.
const exposed = (draft, used = 0) => {
  const tail = Buffer.alloc(13 * 8);
  tail.writeBigUInt64LE(1n); // memory length
  tail.writeBigUInt64LE(BigInt(used), 8);
  return { terms_hex: draft.terms_hex, agent_hex: draft.mind_hex + tail.toString("hex") };
};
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
  state.agents.push({ ...empty, ...exposed(draft, 5), address: home, least_fee: "5000", memory: ["5"],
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
  assert.equal(await page.getByRole("link", { name: /Schedule letters/ }).count(), 0);
  await page.getByRole("link", { name: "Edit a copy of these rules" }).click();
  await builder.getByText("Independent copy").waitFor();
  assert.equal(await builder.getByLabel(/Lifetime uses/).inputValue(), "10");
  await builder.locator("summary").first().click();
  const copyNumber = "42";
  await builder.getByLabel(/Instance number/).fill(copyNumber);
  await button("Review rules").click();
  assert.equal(await builder.locator("[data-reflex-address]").innerText(),
    base58(reflexHome(draft.terms_hex, draft.mind_hex, BigInt(copyNumber), net.agentShape)));
  await fit();
  const split = template("Split payment");
  split.rules[0].actions[0].to = first;
  split.rules[0].actions[1].to = second;
  split.rules[0].tag = "9";
  const next = reflexRequest(split, net.agentBeacon, "3").draft;
  const id = reflexHome(next.terms_hex, next.mind_hex, 3n, net.agentShape);
  state.agents.push({ ...empty, ...exposed(next), address: id, least_fee: "5000", memory: ["0"],
    mind: { is: "reflex", digest: "ab".repeat(50), rules: [{ tag: "9", odds: 256, times: "10", does: ["pay A", "pay B"] }] } });
  state.venueProofs.push({ venue: "agent", address: id, l1Proved: true, proofMode: "l1_proof" });
  state.batches = "3"; status.certified_seq = 2;
  await page.goto(origin + "/#/apps/agent/" + base58(id));
  await page.getByRole("link", { name: "Schedule letters to tag 9" }).click();
  await builder.getByText("Scheduled relay").waitFor();
  assert.equal(await builder.getByLabel(/Agent address/).inputValue(), base58(id));
  assert.equal(await builder.getByLabel(/Tag to send/).inputValue(), "9");
  const budget = builder.getByRole("region", { name: "Scheduled payment totals" });
  await budget.getByText("Budget for 10 letters").waitFor();
  assert.match(await budget.innerText(), /0\.02 SOL/);
  assert.match(await budget.innerText(), /0\.000105 SOL/);
  const delays = builder.getByLabel(/Wake after/);
  assert.equal(await delays.first().inputValue(), "200");
  assert.equal(await delays.last().inputValue(), "200");
  await delays.last().fill("199");
  await budget.getByText(/A full payout can exceed an epoch cap/).waitFor();
  await delays.last().fill("200");
  assert.equal(await budget.getByRole("alert").count(), 0);
  await fit();
  await button("Review rules").click();
  await builder.getByText(/Write to .* with tag 9/).waitFor();
  const timed = template("Recurring payment");
  timed.rules[1].actions[0] = { kind: "write", to: id, request: "0", tag: "9", fee: "0.000005" };
  const programmed = reflexRequest(timed, net.agentBeacon, "88").draft;
  const sender = reflexHome(programmed.terms_hex, programmed.mind_hex, 88n, net.agentShape);
  const publicBytes = exposed(programmed);
  const tail = Buffer.alloc(14 * 8); // two memory words
  tail.writeBigUInt64LE(2n);
  publicBytes.agent_hex = programmed.mind_hex + tail.toString("hex");
  state.agents.push({ ...empty, ...publicBytes, address: sender, least_fee: "5000", memory: ["0", "0"],
    mind: { is: "reflex", digest: "5a".repeat(50), rules: [
      { tag: "1", odds: 256, times: "1", does: ["wake"] },
      { tag: null, odds: 256, times: "10", does: ["write", "wake"] },
    ] } });
  state.venueProofs.push({ venue: "agent", address: sender, l1Proved: true, proofMode: "l1_proof" });
  state.batches = "4"; status.certified_seq = 3;
  await page.goto(origin + "/#/apps/agent/" + base58(sender));
  await page.getByText("Deliver automatically from a terminal").click();
  const command = page.locator("[data-delivery-command]");
  assert.equal(await command.innerText(), '"${SOLANA_SQUARED_BIN:-solana-squared}" agent deliver --network "${SSQ_NETWORK:?Set SSQ_NETWORK to this network.toml}" --agent ' + sender + " --rounds 30");
  await page.getByLabel(/Delivery scans/).fill("3601");
  await page.getByText(/Choose 1 to 3,600/).waitFor();
  assert.equal(await command.count(), 0);
  await page.getByLabel(/Delivery scans/).fill("1");
  assert.match(await command.innerText(), /--rounds 1$/);
  await fit();
  await page.getByRole("link", { name: "Follow a relay and a split" }).click();
  await page.getByRole("heading", { name: "Send one letter and pay two wallets", exact: true }).waitFor();
  await page.locator("article").getByRole("heading", { name: "Deliver letters from a terminal" }).waitFor();
  // The sequencer tells status before the wallet gets the new state.
  // Keep the same agent and draft during that gap without enabling sends.
  const brain = "df".repeat(32);
  state.agents.push({ ...empty, address: brain, least_fee: "5000", memory: [],
    mind: { is: "brain", name: "rebalancer", key: net.agentBrainPin + "00".repeat(18), digest: "ac".repeat(50),
      determinism: "checked_unique", obs_scope: "summary_and_first_letter" } });
  state.venueProofs.push({ venue: "agent", address: brain, l1Proved: true, proofMode: "l1_proof" });
  state.batches = String(Number(state.batches) + 1);
  status.certified_seq = Number(state.batches) - 1;
  status.batches = Number(state.batches);
  await page.goto(origin + "/#/apps/agent/" + base58(brain));
  const funding = page.getByRole("region", { name: "Fund this agent" });
  const input = funding.getByLabel(/Deposit/);
  await input.fill("0.003");
  const send = page.getByRole("button", { name: /^Send for / });
  await send.waitFor();
  assert.ok(await send.isEnabled());
  ++status.batches;
  const checking = page.getByText("Waiting for a current proof snapshot for this agent.", { exact: true });
  await checking.waitFor({ timeout: 15_000 });
  assert.ok(await send.isDisabled());
  assert.equal(await input.inputValue(), "0.003");
  assert.equal(await checking.getAttribute("data-is"), "working");
  --status.batches;
  await checking.waitFor({ state: "hidden", timeout: 15_000 });
  assert.ok(await send.isEnabled());
  assert.equal(await input.inputValue(), "0.003");
  assert.equal(calls.length, 1, "drafting and copying public commands did not submit anything");
  assert.deepEqual(errors, []);
  console.log("PASS mobile + desktop rules, exact request, policy handoff, independent copy, scheduled relay and operator handoff");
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
