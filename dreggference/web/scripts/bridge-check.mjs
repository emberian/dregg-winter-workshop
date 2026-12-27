// SPDX-License-Identifier: AGPL-3.0-or-later
// On the served site, follow the bridge link and check both directions without a configured solver.
// The network is live. The orders use the desk's local rehearsal, never an external payment.
//   PLAYWRIGHT=/path/to/playwright/index.mjs node scripts/bridge-check.mjs http://127.0.0.1:8080 [<the node, where it is not at /node of the site>]
import assert from "node:assert/strict";
import { optionalLine, readyNode } from "./demo-checks.mjs";

const { chromium } = await import(process.env.PLAYWRIGHT ?? "playwright");
const site = process.argv[2]?.replace(/\/$/, "");
if (!site) throw new Error("Name the served site.");
const at = process.argv[3]?.replace(/\/$/, "") ?? site + "/node";
await readyNode(site, at);
const browser = await chromium.launch();
try {
  const page = await browser.newPage();
  await page.addInitScript(node => localStorage.setItem("solana2/node", node), at);
  const errors = [], sent = [];
  page.on("pageerror", e => errors.push(e.message));
  page.on("console", m => {
    if (m.type() === "error" && !optionalLine(m)) errors.push(m.text());
  });
  page.on("request", r => { if (r.method() === "POST") sent.push(new URL(r.url()).pathname); });
  const node = page.waitForResponse(at + "/network");
  await page.goto(site + "/#/markets/interchain");
  const { ok: network } = await (await node).json();
  assert.equal(network.notes, true, "a bridge pays into notes");
  await page.getByRole("link", { name: /Open private bridge desk/ }).click();
  await page.getByRole("heading", { name: "Private bridge desk" }).waitFor();
  const card = page.getByTestId("evm-onboarding-card");
  const click = name => card.getByRole("button", { name, exact: true }).click();
  const fit = async () => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), "bridge wider than screen");
  const payloads = new Set();
  for (const [id, width, height] of [["8453", 1440, 900], ["1", 390, 820], ["4663", 390, 820]]) {
    await page.setViewportSize({ width, height });
    await card.getByRole("combobox", { name: "From" }).selectOption(id);
    for (const asset of ["ETH", "USDC"]) {
      await click(asset);
      await card.getByText("Offline simulation", { exact: true }).waitFor();
      await click("Check example order");
      await card.getByText(/Both record formats checked locally/).waitFor();
      await card.getByText("Review funding calldata", { exact: true }).click();
      const data = await card.locator(".ia-wire code").last().innerText();
      assert.match(data, /^0x(?:[0-9a-f]{2})+$/);
      await card.getByText("ERC-7683 typed data", { exact: true }).click();
      const typed = JSON.parse(await card.locator(".ia-wire pre").textContent());
      assert.equal(typed.domain.chainId, id);
      assert.equal(typed.message.originChainId, id);
      assert.equal(typed.domain.verifyingContract, "0x" + "e5".repeat(20));
      assert.equal(typed.message.originSettler, typed.domain.verifyingContract);
      assert.equal(typed.message.orderData.sellWei, asset === "ETH" ? "25000000000000000" : "50000000");
      const value = card.locator(".ia-wire dt").filter({ hasText: "ETH value" }).locator("+ dd");
      assert.equal(await value.innerText(), asset === "ETH" ? "0.025" : "0");
      assert.ok(!payloads.has(data), "reused funding calldata");
      payloads.add(data);
      await fit();
      await card.getByText("Review funding calldata", { exact: true }).click();
    }
  }
  await click("To EVM");
  await card.getByLabel("Fresh EVM recipient").fill("0x" + "52".repeat(20));
  const met = card.getByText(/Minimum met in this simulation/);
  await met.waitFor();
  await card.getByLabel("Minimum output").fill("1000");
  await card.getByRole("alert").filter({ hasText: "The quote must cover your minimum output." }).waitFor();
  assert.equal(await met.count(), 0);
  await card.getByLabel("Minimum output").fill("48");
  await met.waitFor();
  // No solver's address is asked for or shown, and the page says where the SOL would be.
  assert.equal(await card.getByLabel(/quote \(\.quote\)/).count(), 0);
  assert.equal(await card.getByText(/one-time deposit address/i).count(), 0);
  await card.getByText(/an account of the ledger that no key moves/).waitFor();
  await fit();
  assert.deepEqual(sent, [], "the rehearsal sends no orders");
  assert.deepEqual(errors, []);
  console.log(network.name, payloads.size, "distinct funding calls checked, delivery minimum enforced, no submission");
} finally { await browser.close(); }
