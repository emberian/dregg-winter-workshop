// SPDX-License-Identifier: AGPL-3.0-or-later
// From a built site: node ../../scripts/browser-network.mjs --no-maker node scripts/named-agent-walk.mjs
// Uses only the fresh loopback proof network. All writes originate in two Chromium profiles.
import assert from "node:assert/strict";
import { setTimeout as delay } from "node:timers/promises";
import { readFile } from "node:fs/promises";
import { Core } from "../wallet-ext/src/core.ts";
import { address32, base58, unhex } from "../wallet-ext/src/wire.ts";
import { agentProof } from "../src/lib/agent_proof.ts";
import { directoryProof } from "../src/lib/directory_proof.ts";
import { fundedAccount, getJson, readyNode } from "./demo-checks.mjs";
import { watchChange, waitForProof } from "./kept-settlement.mjs";
import { checkDeed, deedSalt } from "./relay-split-evidence.mjs";
import { settledBatches } from "./settled-action.mjs";

const { DEMO_SITE: site, DEMO_NODE: node, SOURCE_COMMIT, PLAYWRIGHT, WALLET_WASM, NAMED_AGENT } = process.env;
const local = u => u.protocol === "http:" && ["localhost", "127.0.0.1", "[::1]"].includes(u.hostname);
assert.ok(site && local(new URL(site)) && node === site + "/node", "Use scripts/browser-network.mjs on loopback");
const T = Number(process.env.DEMO_PATIENCE_MS ?? 300_000);
assert.ok(Number.isSafeInteger(T) && T > 0, "Invalid per-step wait");
const clock = (event, start) => console.log(new Date().toISOString(), event, Math.round(performance.now() - start), "ms");
await readyNode(site, node);
const ask = path => getJson(node + path, { redirect: "error" });
const [net, status, state, names, { execution }] = await Promise.all(["/network", "/status", "/state", "/names", "/manifest"].map(ask));
assert.ok(local(new URL(net.rpc)) && net.names && net.agents && net.settledBy === "proof");
assert.equal(status.build, SOURCE_COMMIT);
assert.ok(names.v2 && directoryProof(state, names.key_hex, "directoryV2"));
const agent = state.agents.find(a => (!NAMED_AGENT || a.address === NAMED_AGENT) && agentProof(state, a.address) &&
  a.mind.is === "reflex" && a.least_fee === "5000" && a.inbox.length < a.room);
assert.ok(agent, "Expected a proof-backed genesis reflex");
const address = agent.address, name = "mail-" + address.slice(0, 10), route = "@" + name + "/agent";
const core = await Core.load(await readFile(WALLET_WASM ?? new URL("../src/wasm/wallet.wasm", import.meta.url)));
const { chromium } = await import(PLAYWRIGHT ?? "playwright");
const browser = await chromium.launch(), pages = [], errors = [];
const button = (p, name) => p.getByRole("button", { name, exact: true });
const panel = (p, name) => p.getByRole("region", { name, exact: true });
async function visitor() {
  const context = await browser.newContext();
  await context.route(u => !local(u), r => r.abort());
  const page = await context.newPage();
  pages.push(page);
  page.on("pageerror", e => errors.push(e.message));
  page.setDefaultTimeout(60000);
  await page.goto(site);
  await page.locator('a[href="#/you"]:visible').first().click();
  await button(page, "Open an account here").click();
  await fundedAccount(page, net, 0.02, T);
  const account = address32(await page.locator('main button[aria-label^="Copy your Solana² address"]').getAttribute("title"));
  return { account, page };
}

async function inspect(page, who) {
  const start = performance.now(), target = panel(page, "Checked destination");
  const problem = page.locator('main fieldset [data-is="failed"],main fieldset [data-is="unconfirmed"]');
  await button(page, "Check agent").click();
  await target.or(problem).first().waitFor({ timeout: T });
  if (await problem.count()) throw new Error(who + ": " + await problem.first().innerText());
  await target.getByText(route, { exact: true }).waitFor();
  await target.getByText(base58(address), { exact: true }).waitFor();
  clock(who + " checked the name and agent", start);
  return target;
}

async function before(key) {
  const proof = await ask((key === address ? "/light/agent/" : "/light/account/") + key);
  const account = proof.account ?? proof;
  const shown = core.call({ verifyAccount: { anchor: net.anchor, account: { address: key, opening: account.escape.self, held: null } } },
    unhex(account.package_hex));
  assert.ok(shown.under && shown.nonce !== null);
  return { address: key, ...shown };
}

try {
  const { page: a, account: publisher } = await visitor();
  await a.goto(site + "/#/apps/names");
  const take = panel(a, "Take a name");
  await take.locator("input:not([type=checkbox])").first().fill(name);
  const leased = await watchChange(node, "directoryV2", T);
  const changes = [];
  a.on("request", r => {
    if (r.method() === "POST" && [node + "/submit", node + "/names/v2/submit"].includes(r.url()))
      changes.push(new URL(r.url()).pathname);
  });
  const leaseStart = performance.now();
  await button(take, "Register @" + name).click();
  const own = panel(a, "Your name");
  const mine = own.locator(".rows strong").filter({ hasText: "@" + name }).first();
  const recheck = button(a, "Check registration for @" + name);
  await mine.or(recheck).first().waitFor({ timeout: T });
  clock(await mine.isVisible() ? "Lease shown by wallet" : "Lease unconfirmed in wallet", leaseStart);
  await leased();
  clock("Lease proved at vault", leaseStart);
  if (!await mine.isVisible()) {
    // A lost reply leaves the signed payment in the local journal. Check
    // the original against the new directory, never resubmit the lease.
    // An automatic check that started on certification may still be running.
    await mine.or(recheck).first().waitFor({ timeout: T });
    if (!await mine.isVisible()) await recheck.click({ timeout: T });
    await mine.waitFor({ timeout: T });
    clock("Found original registration without signing", leaseStart);
  }
  await own.getByText(/Lease payment of 0.001 SOL in batch/).first().waitFor();
  assert.deepEqual(changes, ["/node/names/v2/submit"], "the original lease must have exactly one submission");
  console.log("Lease settled", name);
  if (!await button(own, "Close @" + name).count()) await button(own, "Manage @" + name).click();
  const namesUnder = panel(a, "Names under @" + name);
  await namesUnder.getByText("Agent and custody", { exact: true }).click({ timeout: T });
  const editor = await namesUnder.elementHandle();
  await namesUnder.getByLabel(/An agent’s address/).fill(base58(address));
  const prior = await ask("/names");
  const editStart = performance.now();
  await button(namesUnder, "Name the agent").click();
  const published = namesUnder.getByText(route + " leads to it.", { exact: true });
  const problem = namesUnder.locator('[data-is="failed"], [data-is="unconfirmed"]');
  for (;;) {
    if (!await editor.evaluate(e => e.isConnected)) throw new Error("The name editor closed before the update finished.");
    if (await problem.count()) throw new Error(await problem.first().innerText());
    if (await published.isVisible()) break;
    if (performance.now() - editStart > T) throw new Error("No response to agent publication.");
    await delay(300);
  }
  assert.deepEqual(changes, ["/node/names/v2/submit", "/node/names/v2/submit"]);
  clock("Name update shown by wallet", editStart);
  // Updating a record changes the directory commitment while preserving its size.
  const updated = await ask("/names");
  assert.equal(updated.key_hex, prior.key_hex);
  assert.equal(updated.account.key_hex, prior.key_hex);
  assert.equal(updated.v2.count, prior.v2.count);
  assert.ok(updated.v2.dirStateCommit && updated.v2.dirStateCommit !== prior.v2.dirStateCommit);
  assert.match(updated.account.commitment_hex, /^(?!0{64}$)[0-9a-f]{64}$/);
  assert.notEqual(updated.account.commitment_hex, prior.account.commitment_hex);
  assert.ok(BigInt(updated.account.seq) > BigInt(prior.account.seq));
  assert.ok(directoryProof(await ask("/state"), updated.key_hex, "directoryV2"));
  await waitForProof(node, BigInt(updated.account.seq), execution, T);
  clock("Name update proved at vault", editStart);
  console.log("Agent name settled", route, address);

  await a.goto(site + "/#/apps");
  await a.getByRole("link", { name: "Write to an agent by name", exact: true }).click();
  await a.getByLabel("Public name").fill("@" + name);
  const checked = await inspect(a, "Publisher");
  await a.context().grantPermissions(["clipboard-read", "clipboard-write"], { origin: site });
  await checked.getByText("Invite someone to write", { exact: true }).click();
  await button(checked, "Copy agent invitation").click();
  await button(checked, "Copied").waitFor();
  const link = new URL(await a.evaluate(() => navigator.clipboard.readText()));
  assert.equal(link.origin, site);
  assert.ok(link.hash.startsWith("#/apps/named-agent/v1/") && link.hash.endsWith("/" + route));
  const { page: b, account: owner } = await visitor();
  assert.notEqual(owner, publisher);
  const posts = [];
  b.on("request", r => { if (r.url() === node + "/submit" && r.method() === "POST") posts.push(r); });
  await b.goto(link.href);
  await b.getByText(/Invitation to/).waitFor();
  await b.getByText("Check agent", { exact: true }).waitFor();
  await b.waitForFunction(() => document.querySelector('a.account-link') !== null);
  await inspect(b, "Recipient");
  const form = panel(b, "Public letter");
  await form.getByLabel("Request").fill("0.001");
  await button(form, "Review letter").click();
  const [sender, receiver] = await Promise.all([before(owner), before(address)]);
  assert.equal(posts.length, 0);
  const mailStart = performance.now();
  console.log(new Date().toISOString(), "Rechecking one letter before signing");
  await button(form, "Recheck and send for 0.000005 SOL").click();
  const saved = form.getByText(/receipt is saved in this browser/);
  const failed = form.locator('[data-is="failed"], [data-is="unconfirmed"]');
  await saved.or(failed).first().waitFor({ timeout: T });
  if (await failed.count()) throw new Error(await failed.first().innerText());
  clock("Letter accepted by wallet", mailStart);
  assert.equal(posts.length, 1);
  const sent = await posts[0].response();
  assert.ok(sent.ok());
  const { ok } = await sent.json();
  assert.ok(Number.isSafeInteger(ok.seq));
  const seq = BigInt(ok.seq);
  const raw = sent.request().postData();
  assert.ok(!raw.includes(name));
  const body = JSON.parse(raw, (_, v, ctx) => typeof v === "number" ? BigInt(ctx.source) : v);
  assert.equal(body.kind, "agent_move");
  assert.equal(body.address_hex, address);
  assert.ok(body.with.auth_hex);
  const what = { move: "mail", fee: 5000n, words: [1n, 1_000_000n] };
  assert.deepEqual(body.what, what);
  await waitForProof(node, seq, execution, T);
  clock("Letter proved at vault", mailStart);
  const deed = { address, number: body.number, what, owner };
  let tx;
  for await (const { tape } of settledBatches(ask, net, seq)) {
    if (tape.some(t => t.salt === deedSalt(deed))) {
      assert.equal(tx, undefined);
      tx = checkDeed(tape, deed, [[sender, -what.fee], [receiver, what.fee]]);
    }
  }
  assert.ok(tx);
  const after = (await ask("/light/agent/" + address)).agent;
  assert.deepEqual(after.inbox.at(-1), { from: owner, fee: "5000", words: ["1", "1000000"] });
  assert.equal(posts.length, 1);
  await b.goto(site + "/#/network/receipts");
  await b.getByText(route, { exact: true }).first().waitFor();
  assert.deepEqual(errors, []);
  console.log("Named letter settled", { route, address, owner, seq: String(seq), tx, fee: "5000" });
} catch (error) {
  for (const p of pages) console.error(await p.locator("main .outcome, main [role=alert]").allInnerTexts().catch(() => []));
  throw error;
} finally { await browser.close(); }
