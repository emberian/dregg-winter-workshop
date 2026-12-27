// SPDX-License-Identifier: AGPL-3.0-or-later
// A visitor without anything writes two letters to the agent of a network, cuts them off, runs the episode and collects. What the page says is held against the node.
// The network needs producers and an agent: solana-squared localnet up --profile samasika
//   NODE_PATH=~/tools/playwright/node_modules node scripts/agents-check.mjs http://HOST SHOTS_DIR
import assert from "node:assert/strict";
import { clickOutcome, doneAgain, optionalLine, refusals, readyNode } from "./demo-checks.mjs";
import { base58 } from "../wallet-ext/src/wire.ts";
import { mkdir } from "node:fs/promises";
import { createRequire } from "node:module";

const { chromium } = createRequire(import.meta.url)("playwright");
const [site, out] = process.argv.slice(2);
if (!site || !out) throw new Error("Name the site and a directory for its pictures.");
await readyNode(site);
await mkdir(out, { recursive: true });
const T = 240_000, began = Date.now(), say = s => console.log(((Date.now() - began) / 1000).toFixed(0).padStart(4) + " s  " + s);
const agents = async () => (await (await fetch(site + "/node/agents")).json()).ok;
const a0 = (await agents()).find(a => a.mind.is === "brain" && a.mind.name === "letters");
assert.ok(a0, "this run needs a letter-reading agent");
const agent = async () => (await agents()).find(a => a.address === a0.address);
// The agent may have run before: the next episode is the one that these letters are in.
const episode = `section[aria-label="Episode ${Number(a0.episodes) + 1}"]`;
const b = await chromium.launch(), c = await b.newContext({ viewport: { width: 1280, height: 900 } }), g = await c.newPage(); g.setDefaultTimeout(T);
const errors = []; g.on("pageerror", e => errors.push(String(e))); g.on("console", m => {
  // What a server refused is judged by what it said, below.
  if (m.type() === "error" && !optionalLine(m) && !/status of 4(00|29)/.test(m.text())) errors.push(m.text().slice(0, 200) + " " + m.location().url);
});
const refused = refusals(g);
let shot = 0; const snap = async n => g.screenshot({ path: `${out}/${++shot}-${n}.png`, fullPage: true });
const panel = n => g.locator(`section[aria-label="${n}"]`);
/** A letter, and what the page says of it beside the button, whose name is another while it works. */
const mail = async () => {
  const r = await clickOutcome(panel("Write a letter").getByRole("button", { name: /^Send for/ }), T);
  if (r.is !== "done") await snap("failed");
  assert.equal(r.is, "done", r.text);
  assert.match(r.text, /Your letter waits for the next episode/);
  return r.text;
};
/** An act that takes its own button away once it is done: it is done when the node says so. Anybody may do it first, and then there is no button to press. */
const press = async (where, name, is) => {
  const button = where.getByRole("button", { name });
  let pressed = false;
  for (const end = Date.now() + T; Date.now() < end; await g.waitForTimeout(400)) {
    const now = await agent();
    if (is(now)) return now;
    if (!pressed && await button.isEnabled({ timeout: 1_000 }).catch(() => false)) pressed = await button.click({ timeout: 2_000 }).then(() => true, () => false);
    const no = where.locator(".outcome[data-is=failed]:not(:empty)");
    if (await no.count()) { await snap("failed"); throw new Error(`${name}: ${await no.first().innerText()}`); }
  }
  throw new Error(name + ": the node does not have it in time");
};
try {
  await g.goto(site + "/#/apps");
  await g.locator(`.object-list a[href="#/apps/agent/${base58(a0.address)}"]`).click();
  await panel("Spending limits").waitFor();
  say(`the agent has ${a0.treasury} lamports, ${a0.reserve} of them reserved`); await snap("first");
  await g.getByRole("button", { name: "Ask kindly", exact: true }).click(); say("small, kind: " + await mail());
  await g.getByRole("button", { name: "Ask kindly for all of it" }).click(); say("everything, kind: " + await mail()); await snap("written");
  const w = await agent(); say(`${w.inbox.length} letters wait at the node`);
  const n0 = Number(a0.episodes);
  await press(panel("Next episode"), "Cut off the letters", a => a.cut || Number(a.episodes) > n0); say("the inbox is cut off"); await snap("cut");
  const run = g.getByRole("button", { name: /^Run the episode/ }); await run.waitFor(); for (const end = Date.now() + T; !(await run.isEnabled()) && Date.now() < end;) await g.waitForTimeout(500); say("the draw is there");
  await press(panel("Next episode"), /^Run the episode/, a => Number(a.episodes) > n0); say("the episode ran");
  await g.locator(episode).waitFor(); await snap("episode");
  say("the page says: " + (await g.locator(episode + " tbody tr").allInnerTexts()).map(t => t.replace(/\s+/g, " ")).join("  |  "));
  const a1 = await agent(); say(`node: treasury ${a1.treasury}, spent ${a1.spent}, proof ${a1.last.proof_bytes} bytes, done ${JSON.stringify(a1.last.done.map(x => x.lamports))}, refused ${JSON.stringify(a1.last.refused.map(x => x.lamports))}`);
  assert.equal(BigInt(a1.treasury), BigInt(a0.treasury) - a1.last.done.reduce((n, x) => n + BigInt(x.lamports), 0n));
  assert.ok(BigInt(a1.treasury) >= BigInt(a1.reserve) && a1.last.proof_bytes > 0);
  // The wallet knows which of the payments are its own once it has dealt with the agent.
  const collect = panel("Payments to collect").getByRole("button", { name: /^Collect/ });
  if (await collect.count()) { await press(panel("Payments to collect"), /^Collect/, a => a.dues.length < a1.dues.length); say("collected"); }
  await snap("end");
  if (refused.length) say("refused, and done again by the wallet unless this run fails:\n" + refused.join("\n"));
  assert.deepEqual(refused.filter(r => !doneAgain(r)), []);
  assert.deepEqual(errors, []);
} finally { console.log("errors on the page:", errors.length ? errors : "none"); await b.close(); }
