// SPDX-License-Identifier: AGPL-3.0-or-later
// A funded autopoietic venue, on a site backed by a localnet with --demo-cohort.
// The desk quotes redemption for a cohort. No liquidity owner's signature is needed or requested.
//   PLAYWRIGHT=/path/to/playwright/index.mjs node scripts/lp-check.mjs http://127.0.0.1:8080/play [<the node, where it is not at /node of the site>]
import assert from "node:assert/strict";
import { optionalLine, readyNode } from "./demo-checks.mjs";

const { chromium } = await import(process.env.PLAYWRIGHT ?? "playwright");
const site = process.argv[2]?.replace(/\/$/, "");
if (!site) throw new Error("Name a served site with a funded venue.");
const node = process.argv[3]?.replace(/\/$/, "") ?? site + "/node", quote = node + "/markets/quote";
await readyNode(site, node);
const { ok: markets } = await (await fetch(node + "/markets")).json();
const venue = markets?.autopoieticVenues?.[0];
assert.ok(venue && BigInt(venue.totalShares) > 0n, "no funded autopoietic venue");
const browser = await chromium.launch();
try {
  const page = await browser.newPage(), errors = [], orders = [];
  await page.addInitScript(node => localStorage.setItem("solana2/node", node), node);
  page.on("pageerror", e => errors.push(e.message));
  page.on("console", m => {
    if (m.type() === "error" && !optionalLine(m)) errors.push(m.text());
  });
  page.on("request", r => { if (r.url() === node + "/market" || r.url() === node + "/submit") orders.push(r.url()); });
  const position = n => page.waitForResponse(r => {
    if (r.url() !== quote || r.request().method() !== "POST") return false;
    const body = r.request().postDataJSON();
    return body.venue === "autopoietic_venue" && body.address === venue.address && String(body.position?.shares) === String(n);
  });
  await page.goto(site + "/#/markets");
  await page.locator('main a[href^="#/markets/clmm/"]').first().click();
  const initial = page.waitForResponse(r => r.url() === quote && r.request().postDataJSON()?.opening === true);
  await page.getByRole("button", { name: "Liquidity & rewards" }).click();
  const { ok: opening } = await (await initial).json();
  assert.equal(opening.venue.address, venue.address);
  const panel = page.getByRole("region", { name: "$DREGG Liquidity & Dependency Gauges" });
  await panel.getByLabel(/Shares to mint/).waitFor();
  const first = position(1);
  await panel.getByText("Exit shares", { exact: true }).click();
  const input = panel.getByLabel(/Shares to redeem/);
  const fmt = n => BigInt(n).toLocaleString("en-US");
  await panel.getByText("Next slot " + fmt(opening.quoteSlot), { exact: true }).waitFor();
  await panel.getByText(fmt(opening.venue.totalShares) + " shares against a target of " + fmt(opening.target), { exact: true }).waitFor();
  const check = async (reply, n) => {
    assert.ok(reply.ok(), "quote failed with " + reply.status());
    const { ok: g } = await reply.json(), x = g.position;
    assert.equal(g.venue.address, venue.address);
    assert.equal(x.epoch, await panel.getByLabel(/Issue epoch/).inputValue());
    assert.equal(BigInt(x.shares), BigInt(n));
    assert.equal(g.slot, opening.slot);
    const text = x.unlocked ? "Redeemable" : "Locked until epoch " + fmt(BigInt(x.epoch) + 1n);
    await panel.getByText(text, { exact: true }).waitFor();
    const facts = await panel.locator("dt").evaluateAll(list => Object.fromEntries(list.map(t => [t.innerText, t.nextElementSibling.innerText])));
    assert.equal(facts["Base lots / quote units"], fmt(x.baseLots) + " / " + fmt(x.quote));
    assert.equal(facts["Claimable fees"], fmt(x.claimableFees));
    assert.equal(facts["Claimable patronage"], fmt(x.claimableReward));
    console.log("slot", g.quoteSlot, "epoch", x.epoch, "shares", x.shares, "fees", x.claimableFees, "rewards", x.claimableReward);
    return g.cohorts.find(c => c.epoch === x.epoch);
  };
  const cohort = await check(await first, 1);
  assert.ok(cohort && BigInt(cohort.shares) >= 1n, "the quoted share has no funded cohort");
  await input.fill("0");
  await panel.getByRole("alert").filter({ hasText: /positive share count/ }).waitFor();
  assert.equal(await panel.getByText("Claimable fees").count(), 0, "invalid input kept the previous quote");
  // The first buyer may have funded exactly one share. In that case
  // two is outside the issue, and only one can yield a fresh quote.
  const single = BigInt(cohort.shares) === 1n;
  if (single) {
    await input.fill("2");
    await panel.getByRole("alert").filter({ hasText: /outside the ledger range/ }).waitFor();
    assert.equal(await panel.getByText("Claimable fees").count(), 0, "too many shares kept the old quote");
    assert.equal(await panel.getByRole("button", { name: "Exit these shares" }).count(), 0);
  }
  const n = single ? 1 : 2;
  const second = position(n);
  await input.fill(String(n));
  const refreshed = await check(await second, n);
  assert.deepEqual(refreshed, cohort, "the quote must be for the same issue");
  assert.deepEqual(orders, [], "quoting must leave the funds alone");
  assert.deepEqual(errors, []);
} finally { await browser.close(); }
