// SPDX-License-Identifier: AGPL-3.0-or-later
// Drives the Action gate page in Chromium: the recorded receipts, agent bundle and hop evidence are
// accepted, and a change to any field of the claim or any byte of the evidence is refused for the
// verifier's stated reason. `node scripts/action-gate-check.mjs [URL] [--shots DIR]`; with no URL it
// serves this tree with Vite. Needs `scripts/build-explorer.sh` to have filled public/.
import { createRequire } from "node:module";
import assert from "node:assert/strict";
import { createServer } from "vite";

const { chromium } = createRequire(import.meta.url)("playwright");
const args = process.argv.slice(2);
const shot = args.indexOf("--shots");
const shots = shot >= 0 ? args.splice(shot, 2)[1] : undefined;
const server = args[0] ? undefined : await createServer({ logLevel: "error", server: { host: "127.0.0.1", port: 0, strictPort: false, hmr: false } });
let browser;
try {
  if (server) await server.listen();
  const site = args[0] || server.resolvedUrls.local[0];
  browser = await chromium.launch({ channel: process.env.CHROME_CHANNEL });
  const page = await browser.newPage({ viewport: { width: 1340, height: 900 } });
  page.setDefaultTimeout(20000);
  const errors = [];
  page.on("pageerror", e => errors.push(e.message));
  page.on("console", m => { if (m.type() === "error") errors.push(m.text()); });
  await page.route("**/*", route => {
    if (new URL(route.request().url()).origin === new URL(site).origin && route.request().method() === "GET") return route.continue();
    errors.push("Unexpected request " + route.request().url());
    return route.abort();
  });
  await page.goto(site + "#gate");
  const view = page.locator("#gate-view"), panels = view.locator(".bn-panel");
  const receipt = panels.filter({ hasText: "Receipt for all 24 layers" });
  const agent = panels.filter({ hasText: "A tool call, with its secret cut out" });
  const hop = panels.filter({ hasText: "A bonded answer, refuted by one output" });
  await hop.locator("[data-check]:enabled").waitFor();

  const field = name => view.getByLabel(name, { exact: true });
  const times = { receipt: [], agent: [] };
  /** Runs a panel's check and returns what the page says. */
  const run = async panel => {
    const button = panel.locator("[data-check]"), log = view.locator(".bn-log>li>b").first();
    const before = await log.count() ? await log.textContent() : "";
    await button.click();
    await page.waitForFunction(before => {
      const at = document.querySelector("#gate-view .bn-log>li>b")?.textContent ?? "";
      return at !== before && !document.querySelector("#gate-view [data-check][aria-busy]");
    }, before);
    assert.notEqual(await view.locator(".bn-log>li").first().getAttribute("data-kind"), "note", "a check did not reach a verdict");
    const out = panel.locator("[data-verdict]");
    const ms = await panel.locator(".bn-plate", { hasText: "Checked in" }).locator("strong").textContent({ timeout: 100 }).catch(() => null);
    return { verdict: await out.getAttribute("data-verdict"), says: await out.locator("strong").textContent(), ms: ms && parseFloat(ms.replace(",", "")) };
  };
  const byte = async (panel, at) => {
    await panel.getByLabel(/byte offset$/).fill(String(at));
    await panel.getByRole("button", { name: "Flip one bit" }).click();
    assert.equal(await panel.locator("[data-verdict]").count(), 0, "a verdict outlived an edit");
  };
  const restore = panel => panel.getByRole("button", { name: "Restore" }).click();
  const refused = async (panel, reason) => {
    const r = await run(panel);
    assert.equal(r.verdict, "refused", r.says);
    if (reason) assert.equal(r.says, reason);
    return r.says;
  };
  const open = async name => {
    await view.getByRole("radio", { name }).click();
    await receipt.locator("[data-check]:enabled").waitFor();
  };
  const accepted = async (panel, says) => {
    const r = await run(panel);
    assert.deepEqual([r.verdict, r.says], ["accepted", says]);
    return r;
  };

  // The draft's published test vector, through the page's own claim code.
  if (server) assert.equal(await page.evaluate(async () => {
    const w = n => "0x" + String(n).padStart(64, "0");
    return (await import("/src/gate-claim.ts")).claimDigest({ model: w(1), input: w(2), output: w(3), policy: w(4), context: w(0) });
  }), "0x17a7b7af8c89505f5ab74c6233a7fc4d862ac9df4fa5e6986bb7d7caf56b6852");

  await open("2 ETH, known recipient");
  times.receipt.push((await accepted(receipt, "Accepted: CLEAN")).ms);
  if (shots) await page.screenshot({ path: shots + "/gate-clean.png", fullPage: true });
  await open("900 ETH, new recipient");
  for (let i = 0; i < 3; i++) times.receipt.push((await accepted(receipt, "Accepted: SUSPICIOUS")).ms);

  // The gate's side changed, the receipt as recorded.
  const other = "receipt was made for another claim", digest = "the receipt proves another claim than the gate built";
  const flipHex = v => v.slice(0, -1) + (parseInt(v.at(-1), 16) ^ 1).toString(16);
  const fields = [["Amount in ETH", () => "901", other], ["Free balance in ETH", () => "1001", other], ["Recipient", flipHex, other],
    ["Chain ID", () => "1", other], ["Gate address", flipHex, other], ["Action ID", flipHex, other],
    ["Model commitment", flipHex, digest], ["Policy commitment", flipHex, digest]];
  for (const [name, change, reason] of fields) {
    const was = await field(name).inputValue();
    await field(name).fill(change(was));
    await refused(receipt, reason);
    await field(name).fill(was);
  }
  await field("Paid this recipient before").selectOption("yes");
  await refused(receipt, other);
  await field("Paid this recipient before").selectOption("no");
  await view.getByRole("radio", { name: "CLEAN", exact: true }).click();
  await refused(receipt, digest);
  await view.getByRole("radio", { name: "SUSPICIOUS", exact: true }).click();

  // One bit of the receipt changed, at the places the page names and across its length.
  const length = Number(await receipt.getByLabel(/byte offset$/).getAttribute("max")) + 1;
  const reasons = {};
  const places = [0, 40, 274, ...Array.from({ length: 24 }, (_, i) => Math.floor((i + 0.5) * length / 24)), length - 1];
  for (const at of places) {
    await byte(receipt, at);
    reasons[at] = await refused(receipt);
    await restore(receipt);
  }
  await accepted(receipt, "Accepted: SUSPICIOUS");
  await byte(receipt, length >> 1);
  await refused(receipt);
  if (shots) await page.screenshot({ path: shots + "/gate-refused.png", fullPage: true });
  await restore(receipt);

  // The agent bundle.
  for (let i = 0; i < 2; i++) times.agent.push((await accepted(agent, "Accepted")).ms);
  const agentReasons = {};
  for (const name of ["Amount", "Redacted text", "Layer proof"]) {
    await agent.getByRole("button", { name, exact: true }).click();
    await agent.getByRole("button", { name: "Flip one bit" }).click();
    agentReasons[name] = await refused(agent);
    await restore(agent);
  }
  await accepted(agent, "Accepted");

  // The bonded operator: the fault convicts, honest rounding does not, altered evidence shows nothing.
  await accepted(hop, "Fault proven");
  for (const [name, reason] of [["Signature", "InvalidSignature"], ["Receipt", "InvalidSignature"], ["Input row", "InvalidXProof"]]) {
    await hop.getByRole("button", { name, exact: true }).click();
    await hop.getByRole("button", { name: "Flip one bit" }).click();
    await refused(hop, reason);
    await restore(hop);
  }
  await hop.getByRole("radio", { name: "Runs the registered weights" }).click();
  await refused(hop, "WithinRadius");
  await hop.getByRole("radio", { name: "Runs 4-bit weights" }).click();
  await accepted(hop, "Fault proven");
  if (shots) await page.screenshot({ path: shots + "/gate-all.png", fullPage: true });

  // Phone width: nothing wider than the page. Leaving and returning mounts a working page.
  await page.setViewportSize({ width: 375, height: 812 });
  const wide = await page.evaluate(() => document.documentElement.scrollWidth - innerWidth);
  assert(wide <= 0, `the page is ${wide} px too wide at 375 px`);
  if (shots) await page.screenshot({ path: shots + "/gate-phone.png", fullPage: true });
  await page.evaluate(() => { location.hash = "#proofs"; });
  await page.locator("#proofs-view:not([hidden]) .pf-card").first().waitFor();
  await page.evaluate(() => { location.hash = "#gate"; });
  await hop.locator("[data-check]:enabled").waitFor();
  await accepted(receipt, "Accepted: CLEAN");

  assert.deepEqual(errors, []);
  console.log(JSON.stringify({ chromium: browser.version(), receiptBytes: length, times, reasons, agentReasons }, null, 1));
  console.log("Action gate: accepted as recorded, refused under", fields.length + 2, "claim changes and", places.length, "receipt bytes; no console errors.");
} finally {
  await browser?.close();
  await server?.close();
}
