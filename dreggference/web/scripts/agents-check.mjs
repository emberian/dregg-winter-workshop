// SPDX-License-Identifier: AGPL-3.0-or-later
// A visitor without anything writes two letters to the agent of a network, cuts them off, runs the episode and collects. What the page says is held against the node.
// Requires a proof-settled venues network with a funded grant agent.
//   NODE_PATH=~/tools/playwright/node_modules node scripts/agents-check.mjs http://HOST SHOTS_DIR
import assert from "node:assert/strict";
import { agentProof } from "../src/lib/agent_proof.ts";
import { waitForProof } from "./kept-settlement.mjs";
import { clickOutcome, doneAgain, getJson, optionalLine, refusals, readyNode } from "./demo-checks.mjs";
import { base58 } from "../wallet-ext/src/wire.ts";
import { mkdir } from "node:fs/promises";
import { createRequire } from "node:module";

const { chromium } = createRequire(import.meta.url)("playwright");
const [site, out] = process.argv.slice(2);
if (!site || !out) throw new Error("Name the site and a directory for its pictures.");
const node = await readyNode(site);
await mkdir(out, { recursive: true });
const T = 240_000, began = Date.now(), say = s => console.log(((Date.now() - began) / 1000).toFixed(0).padStart(4) + " s  " + s);
const [manifest, initial] = await Promise.all(["/manifest", "/state"].map(path => getJson(node + path)));
const a0 = initial.agents?.find(a => agentProof(initial, a.address) && BigInt(a.treasury) > BigInt(a.reserve)
  && (a.mind.is === "reflex" ? a.mind.rules.some(r => r.tag === "1" && r.odds === 256) : a.mind.name === "letters"));
assert.ok(a0, "this run requires a funded agent with its own L1 proof policy");
const agent = async () => {
  const state = await getJson(node + "/state");
  assert.ok(agentProof(state, a0.address), "the agent lost its proof policy");
  const a = state.agents.find(a => a.address === a0.address);
  assert.ok(a, "agent absent from ledger");
  return a;
};
const opening = async () => {
  const { account, agent } = await getJson(node + "/light/agent/" + a0.address);
  assert.equal(account.key_hex, a0.address);
  assert.equal(agent.address, a0.address);
  assert.match(account.commitment_hex, /^(?!0{64}$)[0-9a-f]{64}$/);
  return { seq: BigInt(account.seq), commitment: account.commitment_hex, agent };
};
let prior = await opening();
const settle = async (what, effect) => {
  const next = await opening();
  assert.ok(next.seq > prior.seq, what + " has no newer account opening");
  assert.notEqual(next.commitment, prior.commitment, what + " did not change the agent");
  assert.ok(effect(next.agent), what + " absent from agent state");
  await waitForProof(node, next.seq, manifest.execution, T);
  say(what + " covered by a vault proof through batch " + next.seq);
  prior = next;
};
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
  await g.locator('[data-agent-settlement="l1_proof"]').waitFor();
  say(`the agent has ${a0.treasury} lamports, ${a0.reserve} of them reserved`); await snap("first");
  await g.getByRole("button", { name: "Ask kindly", exact: true }).click(); say("small, kind: " + await mail());
  await g.getByRole("button", { name: "Ask kindly for all of it" }).click(); say("everything, kind: " + await mail()); await snap("written");
  const w = await agent(); say(`${w.inbox.length} letters wait at the node`);
  const n0 = Number(a0.episodes);
  await press(panel("Next episode"), "Cut off the letters", a => a.cut || Number(a.episodes) > n0); say("the inbox is cut off"); await snap("cut");
  await press(panel("Next episode"), /^Run the episode/, a => Number(a.episodes) > n0); say("the episode ran");
  await g.locator(episode).waitFor(); await snap("episode");
  say("the page says: " + (await g.locator(episode + " tbody tr").allInnerTexts()).map(t => t.replace(/\s+/g, " ")).join("  |  "));
  const a1 = await agent(); say(`node: treasury ${a1.treasury}, spent ${a1.spent}, proof ${a1.last.proof_bytes} bytes, done ${JSON.stringify(a1.last.done.map(x => x.lamports))}, refused ${JSON.stringify(a1.last.refused.map(x => x.lamports))}`);
  assert.equal(BigInt(a1.treasury), BigInt(a0.treasury) - a1.last.done.reduce((n, x) => n + BigInt(x.lamports), 0n));
  assert.ok(BigInt(a1.treasury) >= BigInt(a1.reserve));
  if (a1.mind.is === "brain") assert.ok(a1.last.proof_bytes > 0, "missing brain proof");
  const grant = a1.last.done.find(x => x.is === "pay" && BigInt(x.lamports) === 1_000_000n);
  assert.ok(grant, "the small request should be granted");
  const due = a => a.dues.some(d => d.way === "here" && d.to === grant.to && d.lamports === grant.lamports);
  await settle("episode", a => a.episodes === a1.episodes && due(a));
  // The wallet knows which of the payments are its own once it has dealt with the agent.
  const holds = async () => BigInt((await getJson(node + "/light/account/" + grant.to)).lamports);
  const before = await holds();
  await press(panel("Payments to collect"), /^Collect/, a => !due(a));
  await settle("collection", a => !due(a));
  assert.equal(await holds(), before + BigInt(grant.lamports), "the recipient did not receive the grant");
  await snap("end");
  if (refused.length) say("refused, and done again by the wallet unless this run fails:\n" + refused.join("\n"));
  assert.deepEqual(refused.filter(r => !doneAgain(r)), []);
  assert.deepEqual(errors, []);
} finally { console.log("errors on the page:", errors.length ? errors : "none"); await b.close(); }
