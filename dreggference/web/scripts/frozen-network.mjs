// SPDX-License-Identifier: AGPL-3.0-or-later
// Driven by multi_node/frozen_browser.rs over stdin/stdout. The only data
// sent to the parent before settlement is the public address for L1 funding.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { createRequire } from "node:module";
import { createInterface } from "node:readline";
import { mkdir } from "node:fs/promises";
import { join } from "node:path";
import { getJson } from "./demo-checks.mjs";
import { liveClicks } from "./frozen-live-clicks.mjs";

const { chromium } = createRequire(import.meta.url)("playwright");
const lines = createInterface({ input: process.stdin });
const input = lines[Symbol.asyncIterator]();
async function receive() {
  const r = await input.next();
  if (r.done) throw new Error("Network driver stopped");
  return JSON.parse(r.value);
}
function send(event, data) {
  console.log("control " + JSON.stringify({ event, ...data }));
}
const { gateway, url, follower, rpc, to, light } = await receive();
const mode = light ? "light" : "saved";
const start = Date.now();
const step = msg => console.error("[" + mode + " " + ((Date.now() - start) / 1000).toFixed(1) + "s] " + msg);
const record = process.env.FROZEN_RECORD_DIR;
if (record) await mkdir(record, { recursive: true });
const snap = async (page, name) => {
  if (record) await page.screenshot({ path: join(record, mode + "-" + name + ".png"), fullPage: true });
};
const browser = await chromium.launch();
const viewport = { width: 1280, height: 900 };
const ctx = await browser.newContext({ viewport, ...(record && { recordVideo: { dir: record, size: viewport } }) });
const page = await ctx.newPage();
const cdp = await ctx.newCDPSession(page);
// The driver needs the digest at the eventual settled sequence. Don't keep
// every intermediate ledger alive in both Node and Playwright until payout.
const fetched = new Map();
let after = false;
const reads = new Set();
const unexpected = new Set();
await page.route("**/node/exit.ssq", async route => {
  const response = await route.fetch();
  try {
    const body = await response.body();
    if (!after && response.ok() && body.length >= 16 && body.toString("latin1", 0, 8) === "SSQEND01") {
      const seq = body.readBigUInt64LE(8);
      if (!fetched.has(seq)) fetched.set(seq, createHash("sha256").update(body).digest("hex"));
    }
    await route.fulfill({ response, body });
  } finally {
    await response.dispose();
  }
});
page.on("response", response => {
  if (!after || !response.ok() || response.request().method() === "OPTIONS") return;
  const path = new URL(response.url()).pathname;
  if (response.url().startsWith(follower + "/light/")) reads.add(path);
  // The static front survives too. A successful proxy read must not supply
  // missing state to a withdrawal from the browser's saved file.
  if (!light && /^\/(?:node\/)?(?:light\/|state$|exit\.ssq$)/.test(path)) unexpected.add(path);
});
page.on("pageerror", e => step(e.message));
page.on("console", m => {
  if (m.type() === "error" && !/Failed to load resource/.test(m.text())) step(m.text().slice(0, 220));
});
const checkDown = async endpoint => {
  const response = await fetch(endpoint + "/health", { signal: AbortSignal.timeout(3000) }).catch(e => {
    assert.equal(e.cause?.code, "ECONNREFUSED");
  });
  assert.equal(response, undefined, endpoint + " still answers");
};
async function rpcCall(method, ...params) {
  return getJson(rpc, { method: "POST", headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) });
}
const balance = async () => BigInt((await rpcCall("getBalance", to)).value);
try {
  const manifest = await getJson(gateway + "/manifest");
  assert.equal(manifest.execution.mode, "l1-zk-proof");
  assert.match(manifest.execution.room, /^open:(?!0{64}$)[a-f0-9]{64}$/);
  assert.equal((await getJson(gateway + "/network")).escape.direct, true);
  step("Five producers and their committee settle by proof on local Solana. " + manifest.execution.room);
  await cdp.send("WebAuthn.enable", { enableUI: false });
  await cdp.send("WebAuthn.addVirtualAuthenticator", { options: {
    protocol: "ctap2", ctap2Version: "ctap2_1", transport: "internal",
    hasResidentKey: true, hasUserVerification: true, isUserVerified: true,
    automaticPresenceSimulation: true, hasPrf: true,
  } });
  let ata;
  const fund = async address => {
    send("fund", { address });
    ({ ata } = await receive());
  };
  const expected = await liveClicks({ page, url, fund, step, snap });
  send("settle", { lamports: String(expected.lamports) });
  const { seq } = await receive();
  await page.locator('[data-escape-saved="' + seq + '"]').waitFor({ timeout: 120_000 });
  const sha256 = fetched.get(BigInt(seq));
  assert.ok(sha256, "the page fetched the settled follower file while the network was still live");
  step("The browser saved the follower's exit.ssq after " + seq + " batches.");
  await snap(page, "saved");
  send("saved", { sha256 });
  assert.equal((await receive()).frozen, seq);
  after = true;
  await page.unroute("**/node/exit.ssq");
  await checkDown(gateway);
  if (!light) await checkDown(follower);
  step(light ? "Only the follower and Solana remain." : "All nodes and the follower stopped. Only Solana remains.");
  await page.reload();
  await page.getByRole("link", { name: "Frozen exit", exact: true }).first().click();
  const field = page.getByLabel(/Solana destination address/i);
  const unlock = page.getByRole("button", { name: /Open it with your passkey|Open my account/i }).first();
  await field.or(unlock).first().waitFor();
  if (!await field.isVisible()) await unlock.click();
  await field.fill(to);
  if (light) await page.getByLabel(/Surviving light client URL/i).fill(follower);
  await page.getByRole("button", { name: /Inspect recoverable balances/i }).click();
  const failed = page.locator("main .outcome[data-is=failed], [data-escape-failures]").first();
  const checkPage = async (selector, timeout) => {
    await page.locator(selector).or(failed).first().waitFor({ timeout });
    if (await failed.isVisible()) throw new Error(await failed.innerText());
  };
  await checkPage("[data-escape-source]", 90_000);
  assert.equal(await page.locator("[data-escape-source]").getAttribute("data-escape-source"), mode);
  for (const kind of ["account", "links", "notes", "crossed"]) assert.equal(await page.locator("[data-escape-" + kind + "]").count(), 1, kind);
  if (light) {
    assert.ok([...reads].some(path => path.includes("/light/account/")), "account opening from surviving follower");
    assert.ok([...reads].some(path => path.includes("/light/notes")), "note history from surviving follower");
  } else assert.equal(reads.size, 0);
  await snap(page, "preview");
  const before = await balance();
  const units = async () => Buffer.from((await rpcCall("getAccountInfo", ata, {encoding: "base64"})).value.data[0], "base64").readBigUInt64LE(64);
  assert.equal(await units(), 0n);
  step("The page verified the account, link, note and crossed token account. Withdrawing in one click.");
  await page.getByRole("button", { name: /Sign and withdraw all to Solana/i }).click();
  await checkPage("[data-escape-done]", 600_000);
  const sol = await balance() - before, tokens = await units();
  assert.equal(sol, expected.lamports);
  assert.equal(tokens, expected.units);
  step("Solana confirmed " + sol + " lamports to " + to + " and " + tokens + " token units back at " + ata);
  assert.ok(await page.locator("[data-escape-empty]").isVisible(), "no amount can be paid again");
  await page.locator("[data-escape-done]").scrollIntoViewIfNeeded();
  await snap(page, "received");
  assert.deepEqual([...unexpected], [], "no node supplied state from freeze through payout");
  send("paid");
} catch (error) {
  await snap(page, "failure").catch(() => {});
  console.error((await page.locator("main").innerText({timeout: 2000}).catch(() => "")).slice(-1800));
  throw error;
} finally {
  lines.close();
  process.stdin.unref();
  const video = page.video();
  await ctx.close();
  if (video) {
    await video.saveAs(join(record, "five-" + mode + ".webm"));
    await video.delete();
  }
  await browser.close();
}
