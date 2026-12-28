// SPDX-License-Identifier: AGPL-3.0-or-later
// From a built site: node ../../scripts/browser-network.mjs --no-maker node scripts/named-agent-walk.mjs
// Uses only the fresh loopback proof network. All writes originate in two Chromium profiles.
import assert from "node:assert/strict";
import { inviteAgent, followAgent } from "./agent-invitation.mjs";
import { readFile } from "node:fs/promises";
import { Core } from "../wallet-ext/src/core.ts";
import { address32, unhex } from "../wallet-ext/src/wire.ts";
import { agentProof } from "../src/lib/agent_proof.ts";
import { directoryProof } from "../src/lib/directory_proof.ts";
import { fundedAccount, getJson, readyNode } from "./demo-checks.mjs";
import { waitForProof } from "./kept-settlement.mjs";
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
const address = agent.address;
const core = await Core.load(await readFile(WALLET_WASM ?? new URL("../src/wasm/wallet.wasm", import.meta.url)));
const { chromium } = await import(PLAYWRIGHT ?? "playwright");
const browser = await chromium.launch(), pages = [], errors = [];
const button = (p, name) => p.getByRole("button", { name, exact: true });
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
  const invitation = await inviteAgent(a, { site, node, ask, execution, address, T });
  const { name, route } = invitation;
  const { page: b, account: owner } = await visitor();
  assert.notEqual(owner, publisher);
  const posts = [];
  b.on("request", r => { if (r.url() === node + "/submit" && r.method() === "POST") posts.push(r); });
  const form = await followAgent(b, invitation);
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
