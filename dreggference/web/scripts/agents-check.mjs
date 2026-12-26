// SPDX-License-Identifier: AGPL-3.0-or-later
// A visitor without anything writes two letters to the agent of a network, cuts them off, runs the episode and collects. What the page says is held against the node.
// The network needs producers and an agent: solana-squared localnet up --profile samasika
//   NODE_PATH=~/tools/playwright/node_modules node scripts/agents-check.mjs http://HOST SHOTS_DIR
import assert from "node:assert/strict";
import { base58 } from "../wallet-ext/src/wire.ts";
import { mkdir } from "node:fs/promises";
import { createRequire } from "node:module";

const { chromium } = createRequire(import.meta.url)("playwright");
const [site, out] = process.argv.slice(2);
if (!site || !out) throw new Error("Name the site and a directory for its pictures.");
await mkdir(out, { recursive: true });
const T = 240_000, began = Date.now(), say = s => console.log(((Date.now() - began) / 1000).toFixed(0).padStart(4) + " s  " + s);
const agents = async () => (await (await fetch(site + "/node/agents")).json()).ok;
const a0 = (await agents()).find(a => a.mind.is === "brain" && a.mind.name === "letters");
assert.ok(a0, "this run needs a letter-reading agent");
const agent = async () => (await agents()).find(a => a.address === a0.address);
const b = await chromium.launch(), c = await b.newContext({ viewport: { width: 1280, height: 900 } }), g = await c.newPage(); g.setDefaultTimeout(T);
const errors = []; g.on("pageerror", e => errors.push(String(e))); g.on("console", m => { if (m.type() === "error") errors.push(m.text().slice(0, 200)); });
let shot = 0; const snap = async n => g.screenshot({ path: `${out}/${++shot}-${n}.png`, fullPage: true });
const panel = n => g.locator(`section[aria-label="${n}"]`);
/** Press a button and wait for what came of it. */
const press = async (where, name) => { const go = where.locator(".go", { has: g.getByRole("button", { name }) }), o = go.locator(".outcome"); await go.getByRole("button", { name }).click();
  for (const end = Date.now() + T; Date.now() < end; await g.waitForTimeout(400)) { const is = await o.getAttribute("data-is", { timeout: 2_000 }).catch(() => "gone"); if (is === "done" || is === "gone") return is === "gone" ? "(the panel moved on)" : await o.innerText(); if (is === "failed") { await snap("failed"); throw new Error(`${name}: ${await o.innerText()}`); } } throw new Error(name + ": nothing came of it"); };
try {
  await g.goto(site + "/#/apps");
  await g.locator(`.object-list a[href="#/apps/agent/${base58(a0.address)}"]`).click();
  await panel("Spending limits").waitFor();
  say(`the agent has ${a0.treasury} lamports, ${a0.reserve} of them reserved`); await snap("first");
  await g.getByRole("button", { name: "Ask kindly", exact: true }).click(); say("small, kind: " + await press(panel("Write a letter"), /^Send for/));
  await g.getByRole("button", { name: "Ask kindly for all of it" }).click(); say("everything, kind: " + await press(panel("Write a letter"), /^Send for/)); await snap("written");
  const w = await agent(); say(`${w.inbox.length} letters wait at the node`);
  say("cut: " + await press(panel("Next episode"), "Cut off the letters")); await snap("cut");
  const run = g.getByRole("button", { name: /^Run the episode/ }); await run.waitFor(); for (const end = Date.now() + T; !(await run.isEnabled()) && Date.now() < end;) await g.waitForTimeout(500); say("the draw is there");
  say("episode: " + await press(panel("Next episode"), /^Run the episode/));
  await g.locator('section[aria-label="Episode 1"]').waitFor(); await snap("episode");
  say("the page says: " + (await g.locator('section[aria-label="Episode 1"] tbody tr').allInnerTexts()).map(t => t.replace(/\s+/g, " ")).join("  |  "));
  const a1 = await agent(); say(`node: treasury ${a1.treasury}, spent ${a1.spent}, proof ${a1.last.proof_bytes} bytes, done ${JSON.stringify(a1.last.done.map(x => x.lamports))}, refused ${JSON.stringify(a1.last.refused.map(x => x.lamports))}`);
  assert.equal(BigInt(a1.treasury), BigInt(a0.treasury) - a1.last.done.reduce((n, x) => n + BigInt(x.lamports), 0n));
  assert.ok(BigInt(a1.treasury) >= BigInt(a1.reserve) && a1.last.proof_bytes > 0);
  if (await g.getByRole("button", { name: /^Collect/ }).count()) { say("collect: " + await press(panel("Payments to collect"), /^Collect/)); const a2 = await agent(); say(`dues left ${a2.dues.length}`); }
  await snap("end");
  assert.deepEqual(errors, []);
} finally { console.log("errors on the page:", errors.length ? errors : "none"); await b.close(); }
