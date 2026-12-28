// SPDX-License-Identifier: AGPL-3.0-or-later
// From the built web directory: node ../../scripts/browser-network.mjs node scripts/relay-split.mjs
// Use --rebalancer instead to open an installed program, request payment and collect.
// Every write is a click in one of two empty browser contexts. The observer has no keys.
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { setTimeout as delay } from "node:timers/promises";
import { address32, base58, unhex } from "../wallet-ext/src/wire.ts";
import { Core } from "../wallet-ext/src/core.ts";
import { agentProof } from "../src/lib/agent_proof.ts";
import { reflexRequest, template } from "../src/lib/reflex.ts";
import { reflexHome } from "../src/lib/reflex_home.ts";
import { doneAgain, fundedAccount, getJson, optionalLook, readyNode, refusals } from "./demo-checks.mjs";
import { waitForProof, checkSettlement } from "./kept-settlement.mjs";
import { settledBatches } from "./settled-action.mjs";
import { commitment, checkDeed, checkHome, deedSalt } from "./relay-split-evidence.mjs";

const { DEMO_SITE: site, DEMO_NODE: node, SOURCE_COMMIT, PLAYWRIGHT, WALLET_WASM } = process.env;
const local = url => url.protocol === "http:" && ["localhost", "127.0.0.1", "[::1]"].includes(url.hostname);
assert.ok(site && local(new URL(site)) && node === site + "/node", "Use scripts/browser-network.mjs on loopback");
await readyNode(site, node);
const ask = path => getJson(node + path, { redirect: "error" });
const [net, { execution }, status] = await Promise.all(["/network", "/manifest", "/status"].map(ask));
assert.ok(local(new URL(net.rpc)), "expected local Solana RPC");
assert.equal(status.build, SOURCE_COMMIT);
assert.equal(net.agents, true, "this network cannot prove agent writes");
assert.match(net.agentShape, /^(?!0{64}$)[0-9a-f]{64}$/);
assert.equal((await ask("/state")).l1Proved, true);
const { chromium } = await import(PLAYWRIGHT ?? "playwright");
const core = await Core.load(await readFile(WALLET_WASM ?? new URL("../src/wasm/wallet.wasm", import.meta.url)));
const T = Number(process.env.DEMO_PATIENCE_MS ?? 300_000), fee = 5_000n, share = 1_000_000n, grant = 20_000_000n;
const log = (event, data) => console.log(new Date().toISOString(), event, JSON.stringify(data, (_, v) => typeof v === "bigint" ? String(v) : v));
const visitors = [], agents = [];
const browser = await chromium.launch();
log("network", { build: status.build, vault: net.vault, room: execution.room, shape: net.agentShape, browser: browser.version() });

async function until(label, read) {
  for (const end = Date.now() + T; Date.now() < end; await delay(400)) {
    for (const { page, who } of visitors) {
      const error = await page.locator('main [data-is="failed"]:visible, [data-reflex-builder] [role=alert]:visible')
        .evaluateAll(list => list[0]?.innerText);
      if (error !== undefined) throw new Error(who + " " + label + ": " + error);
    }
    const value = await read();
    if (value) return value;
  }
  throw new Error("Timed out waiting for " + label);
}

// GetAccountLightProof and the agent view can be served a moment apart.
// Wait for this deed, then verify the opening and retain its header digest.
async function opening(subject, prior) {
  const { address, draft } = subject;
  let stale = 0;
  const { account, agent } = await until("new opening for " + address, async () => {
    const reply = await ask((draft ? "/light/agent/" : "/light/account/") + address);
    const account = draft ? reply.account : reply;
    if (!account || (prior && BigInt(account.nonce) <= BigInt(prior.nonce))) return;
    // net::agent reads the desk first, then requests the opening. A block
    // between those reads can pair the previous bytes with the new nonce.
    if (prior?.agent && reply.agent.agent_hex === prior.agent.agent_hex) {
      log("previous agent view beside new opening", { address, seq: account.seq, nonce: account.nonce });
      assert.ok(++stale <= 3, "agent view did not catch up to the new opening");
      return;
    }
    return { account, agent: reply.agent };
  });
  assert.equal(account.key_hex, address);
  const blob = unhex(account.package_hex), anchor = net.anchor;
  const header = core.call({ verifyLight: { anchor } }, blob), { digest } = header;
  const shown = core.call({ verifyAccount: { anchor, account: { address, opening: account.escape.self, held: null } } }, blob);
  assert.equal(shown.seq, account.seq);
  assert.equal(shown.lamports, account.lamports);
  assert.equal(shown.nonce, account.nonce);
  assert.equal(shown.tokens, "0");
  assert.ok(shown.under && shown.nonce !== null && shown.commitment);
  if (prior) {
    assert.ok(BigInt(shown.seq) > BigInt(prior.seq));
    assert.equal(shown.under, prior.under);
    assert.equal(BigInt(shown.nonce), BigInt(prior.nonce) + 1n);
  }
  if (draft) {
    assert.equal(agent.address, address);
    assert.equal(agent.terms_hex, draft.terms_hex);
    assert.ok(agent.agent_hex.startsWith(draft.mind_hex), "different rules");
    assert.equal(agent.held, shown.lamports);
    assert.equal(commitment(agent, subject.pin) + "00".repeat(18), shown.commitment, "agent fields do not open under the certified header");
    if (subject.pin) {
      const { matchAgentOpening } = await import("../src/lib/verified_agent.ts");
      const checked = matchAgentOpening({ account, agent }, header, shown, {
        vault: net.vault, shape: net.agentShape, beacon: net.agentBeacon, addressHex: address,
        installed: { pin: subject.pin, shape: net.agentBrainShape }, expectedMindHex: agent.mind.digest,
        minimumSeq: Number(prior?.seq ?? 0),
      }, [header]);
      assert.equal(checked.digest, digest);
    }
    if (prior) assert.notEqual(shown.commitment, prior.commitment);
    else checkHome(address, shown, BigInt(draft.number));
  }
  const result = { address, ...shown, digest, agent };
  subject.at = result;
  return result;
}

// Bind each opening to the exact header retained by the finalized vault.
// A later empty batch can already have arrived by the time we read it.
async function prove(label, after, receipt, deed, rows) {
  const seqs = after.map(x => BigInt(x.seq));
  const from = receipt ?? seqs.reduce((a, b) => a < b ? a : b);
  const last = seqs.reduce((a, b) => a > b ? a : b);
  assert.ok(seqs.every(s => s >= from));
  await waitForProof(node, last, execution, T);
  const headers = new Map();
  let tx, made;
  for await (const { head, tape } of settledBatches(ask, net, from)) {
    headers.set(head.seq, head.digest);
    if (deed && tape.some(t => t.salt === deedSalt(deed))) {
      assert.equal(tx, undefined, "duplicate deed");
      tx = checkDeed(tape, deed, rows);
      made = BigInt(head.seq);
    }
  }
  if (deed) assert.ok(tx && seqs.every(s => s >= made), "no settled deed before the openings");
  for (const a of after) assert.equal(headers.get(String(a.seq)), a.digest, "opening on another header");
  for (const seq of new Set([made ?? last, ...seqs])) {
    if (seq !== last) await waitForProof(node, seq, execution, T);
    const batch = await ask("/explore/batch/" + seq);
    checkSettlement(seq, execution, batch);
    const { first, seq: through, proof_bytes, key_digest, signature } = batch.settled;
    log(label, { seq, digest: headers.get(String(seq)), first, through, proof_bytes, key_digest, signature,
      tx: made === seq ? tx : undefined, openings: after.filter(a => BigInt(a.seq) === seq)
        .map(a => ({ address: a.address, lamports: a.lamports, nonce: a.nonce, commitment: a.commitment })) });
  }
}

async function visitor(who) {
  const context = await browser.newContext({ viewport: { width: 1280, height: 900 } });
  await context.route(url => !local(url), r => r.abort("blockedbyclient"));
  const page = await context.newPage(), errors = [];
  page.setDefaultTimeout(45_000);
  page.on("pageerror", e => errors.push(e.message));
  page.on("console", m => {
    if (m.type() === "error" && !/status of 4(00|29)/.test(m.text()) &&
        !(/status of 404/.test(m.text()) && optionalLook(m.location().url))) errors.push(m.text());
  });
  const v = { who, page, errors, refused: refusals(page), panel: name => page.getByRole("region", { name, exact: true }) };
  visitors.push(v);
  await page.goto(site);
  await page.locator('a[href="#/you"]:visible').first().click();
  await page.getByRole("button", { name: "Open an account here", exact: true }).click();
  await fundedAccount(page, net, 0.02, T);
  const copy = page.locator('main button[aria-label^="Copy your Solana² address"]');
  v.public = await copy.getAttribute("title", { timeout: T });
  v.address = address32(v.public);
  log(who, { account: v.public, address: v.address });
  assert.equal((await opening(v)).lamports, String(grant));
  await prove(who + " opened", [v.at]);
  return v;
}

// Observe the actual bytes from the page. Do not log credentials or signed requests.
async function submit(v, button) {
  const replies = [];
  const observe = r => { if (r.ok() && r.url() === node + "/submit" && r.request().method() === "POST") replies.push(r); };
  v.page.on("response", observe);
  try {
    await button.click({ timeout: T });
    const r = await until(v.who + " submission", () => replies[0]);
    const { ok } = await r.json();
    assert.ok(Number.isSafeInteger(ok?.seq) && ok.seq >= 0, "missing batch receipt");
    const raw = r.request().postData();
    const body = JSON.parse(raw, (_, n, ctx) => typeof n === "number" ? BigInt(ctx.source) : n);
    log("submitted", { who: v.who, kind: body.kind, move: body.what, address: body.address_hex, seq: ok.seq });
    return { seq: BigInt(ok.seq), raw, body };
  } finally { v.page.off("response", observe); }
}

async function policies() {
  const state = await ask("/state");
  for (const { address } of agents) assert.ok(agentProof(state, address), "no unique L1 proof policy for " + address);
}

async function create(v, name, recipients) {
  const { page } = v, builder = page.locator("[data-reflex-builder]");
  await page.goto(site + "/#/apps");
  await page.getByRole("link", { name: "Create an app account", exact: true }).click();
  await page.getByRole("link", { name: "Create an agent", exact: true }).click();
  await builder.getByRole("button", { name, exact: true }).click();
  const policy = template(name), actions = policy.rules[0].actions;
  recipients.forEach((r, i) => { actions[i].to = r.public; });
  if (name === "Relay") {
    const list = builder.getByLabel(/Use a tag from this network/);
    await list.selectOption({ label: "Tag 1 · 0.000005 SOL · " + recipients[0].public });
    assert.equal(await builder.getByLabel(/Agent address/).inputValue(), actions[0].to);
    assert.equal(await builder.getByLabel(/Fee to send/).inputValue(), "0.000005");
  } else {
    const fields = builder.getByLabel(/Solana² account/);
    for (const [i, r] of recipients.entries()) await fields.nth(i).fill(r.public);
  }
  const instance = await builder.getByLabel(/Instance number/).inputValue();
  const { draft, request } = reflexRequest(policy, net.agentBeacon, instance);
  const address = reflexHome(draft.terms_hex, draft.mind_hex, BigInt(instance), net.agentShape);
  const a = { draft, address, public: base58(address), name };
  await builder.getByRole("button", { name: "Review rules" }).click();
  assert.equal(await builder.locator("[data-reflex-address]").innerText(), a.public);
  assert.equal(await builder.locator("details p.code").textContent(), request.body);
  log(name, { address, public: a.public, instance, recipients: recipients.map(r => r.address) });
  const { raw, seq } = await submit(v, builder.getByRole("button", { name: "Create empty agent" }));
  assert.equal(raw, request.body);
  await until("creation of " + address, async () => (await ask("/state")).agents.some(x => x.address === address));
  agents.push(a);
  await policies();
  await opening(a);
  await prove(name + " created", [a.at], seq);
  await builder.getByRole("link", { name: /Open agent/ }).click({ timeout: T });
  await onAgent(v, a);
  return a;
}

async function onAgent(v, a) {
  const url = site + "/#/apps/agent/" + a.public;
  if (v.page.url() !== url) await v.page.goto(url);
  await v.page.locator('[data-agent-settlement="l1_proof"] a[href$="/light/agent/' + a.address + '"]').waitFor();
}

async function move(v, a, button, what, other, delta) {
  await policies();
  const before = a.at, due = before.agent.dues[Number(what.place)];
  const { seq, body } = await submit(v, button);
  assert.equal(body.kind, "agent_move");
  assert.equal(body.address_hex, a.address);
  assert.deepEqual(body.what, what);
  assert.equal(typeof body.number, "bigint");
  const owner = other === v ? v.address : undefined;
  if (owner) {
    const key = Buffer.alloc(32);
    assert.equal(body.with.account.length, 4);
    body.with.account.forEach((n, i) => key.writeBigUInt64LE(n, 8 * i));
    assert.equal(key.toString("hex"), owner);
    assert.ok(body.with.auth_hex, "missing wallet signature");
  } else assert.equal(body.with, null);
  const rows = [[before, delta]];
  if (other) {
    const pair = [other.at, -delta];
    if (delta > 0n) rows.unshift(pair);
    else rows.push(pair);
  }
  const subjects = rows.map(([x]) => x === before ? a : other);
  const after = await Promise.all(subjects.map(s => opening(s, s.at)));
  for (const [i, [was, change]] of rows.entries())
    assert.equal(BigInt(after[i].lamports), BigInt(was.lamports) + change, "wrong balance for " + was.address);
  await policies();
  const deed = { address: a.address, number: body.number, what, owner, due };
  await prove(a.name + " " + what.move, after, seq, deed, rows);
}

const incoming = from => ({ from, words: ["1", String(share)], fee: String(fee) });
const payment = to => ({ is: "pay", to, lamports: String(share) });
const write = to => ({ is: "write", to, lamports: String(fee) });
function state(a, treasury, { inbox = [], cut = null, dues = [], episode = null } = {}) {
  const x = a.at.agent;
  const spent = episode ? episode.done.reduce((n, d) => n + BigInt(d.lamports), 0n) : 0n;
  const expected = { treasury: String(treasury), inbox, cut, dues, least_fee: String(fee), spent: String(spent),
    memory: [episode ? "1" : "0"], episodes: episode ? "1" : "0" };
  for (const [k, value] of Object.entries(expected)) assert.deepEqual(x[k], value, a.name + " " + k);
  if (!episode) assert.equal(x.last, null);
  else {
    const { episode: id, letters, done, refused, reward, woke } = x.last;
    assert.deepEqual({ id, letters, done, refused, reward, woke },
      { id: "1", ...episode, refused: [], reward: String(fee), woke: false });
  }
  log(a.name + " state", expected);
}

async function fund(v, a, amount, text) {
  await onAgent(v, a);
  const panel = v.panel("Fund this agent");
  await panel.getByLabel(/Deposit/).fill(text);
  await panel.getByRole("button", { name: "Review deposit" }).click();
  await panel.locator('button[title="' + a.public + '"]').waitFor();
  await move(v, a, panel.getByRole("button", { name: "Confirm deposit of " + text + " SOL", exact: true }),
    { move: "fund", lamports: amount }, v, amount);
  if (!a.pin) state(a, amount);
}

async function run(v, a, from, amount, done) {
  await onAgent(v, a);
  const panel = v.panel("Next episode"), letters = [incoming(from)];
  await move(v, a, panel.getByRole("button", { name: "Cut off the letters" }), { move: "cut" }, null, 0n);
  const slot = a.at.agent.cut.slot;
  state(a, amount, { cut: { slot, letters, reward: String(fee), woke: false } });
  await move(v, a, panel.getByRole("button", { name: /^Run the episode for 0\.000005 SOL$/ }),
    { move: "crank" }, v, -fee);
  await v.panel("Episode 1").waitFor();
  const last_slot = String(BigInt(slot) + 3600n);
  const dues = done.map(({ is, to, lamports }) => ({ to, lamports, last_slot, ask: null,
    way: is === "write" ? "letter" : "here", words: is === "write" ? [1, Number(share)] : null }));
  const episode = { letters, done };
  state(a, 0n, { dues, episode });
  return { dues, episode };
}

async function collect(v, split, place) {
  await onAgent(v, split);
  const panel = v.panel("Payments to collect");
  const find = panel.getByRole("button", { name: "Find my payments" });
  const collect = panel.getByRole("button", { name: "Collect 0.001 SOL", exact: true });
  await find.or(collect).waitFor();
  if (await find.isVisible()) await find.click();
  await move(v, split, collect, { move: "collect", place }, v, -share);
}

async function relaySplit() {
  const alice = await visitor("Alice"), bob = await visitor("Bob");
  assert.notEqual(alice.address, bob.address);
  const split = await create(alice, "Split payment", [alice, bob]);
  state(split, 0n);
  const relay = await create(bob, "Relay", [split]);
  state(relay, 0n);
  await fund(alice, split, 2n * share, "0.002");
  await fund(bob, relay, fee, "0.000005");

  await onAgent(alice, relay);
  const form = alice.panel("Write a letter");
  await form.getByLabel(/Letter tag/).fill("1");
  await form.getByLabel(/Ask for/).fill("0.001");
  await form.locator("textarea").fill("");
  await move(alice, relay, form.getByRole("button", { name: "Send for 0.000005 SOL", exact: true }),
    { move: "mail", words: [1n, share], fee }, alice, fee);
  state(relay, fee, { inbox: [incoming(alice.address)] });

  const sent = await run(bob, relay, alice.address, fee, [write(split.address)]);
  const outgoing = bob.panel("Payments to collect");
  await outgoing.locator('a[href="#/apps/agent/' + split.public + '"]').waitFor();
  await move(bob, relay, outgoing.getByRole("button", { name: "Deliver letter" }),
    { move: "collect", place: 0n }, split, -fee);
  state(relay, 0n, { episode: sent.episode });
  state(split, share * 2n, { inbox: [incoming(relay.address)] });

  const paid = await run(alice, split, relay.address, 2n * share, [payment(alice.address), payment(bob.address)]);
  // Take the second payment first. The other due must survive at index zero.
  await collect(bob, split, 1n);
  state(split, 0n, { episode: paid.episode, dues: paid.dues.slice(0, 1) });
  await collect(alice, split, 0n);
  state(split, 0n, { episode: paid.episode });
  for (const [v, expected] of [[alice, grant - share], [bob, grant + share]]) {
    assert.equal(v.at.lamports, String(expected));
    await v.page.goto(site + "/#/you");
    await v.panel(net.name).locator("p.balance").filter({ hasText: String(Number(expected) / 1e9) + " SOL" }).waitFor();
    assert.deepEqual(v.refused.filter(r => !doneAgain(r)), []);
    assert.deepEqual(v.errors, []);
  }
  log("PASS two wallets, two proved agents, both payments collected", {
    alice: alice.at.lamports, bob: bob.at.lamports, split: split.at.lamports, relay: relay.at.lamports,
  });
}

try {
  if (process.argv[2] === "--rebalancer" || process.argv[2] === "--named-rebalancer") {
    const { rebalancerWalk } = await import("./rebalancer-walk.mjs");
    await rebalancerWalk({ site, node, execution, named: process.argv[2] === "--named-rebalancer", net, ask, visitor, submit, agents, policies, opening, prove, onAgent, move, fund, until, log, T });
  } else {
    assert.equal(process.argv.length, 2, "unknown relay walk");
    await relaySplit();
  }
} catch (e) {
  for (const v of visitors) {
    log(v.who + " diagnostics", { refused: v.refused, errors: v.errors, route: new URL(v.page.url()).hash,
      outcomes: await v.page.locator('main .outcome, main [role=alert], main [role=status]').allInnerTexts().catch(() => []) });
  }
  throw e;
} finally { await browser.close(); }
