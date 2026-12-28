// SPDX-License-Identifier: AGPL-3.0-or-later
// A stranger trades on a network that settles by proof: one browser with nothing in it opens an account, brings SOL from Solana, takes a name,
// swaps in the public pool, rests an offer in an order book that somebody else takes, and withdraws to an address on Solana that never held
// anything. Then the proof of a withdrawal is kept from Solana, and of another it gets a damaged one: it pays neither until it has a good proof.
//   node scripts/browser-network.mjs --markets --faulty-l1 node scripts/stranger-proof-trade-walk.mjs     (from a built page, see browser-gate.sh)
//   DEMO_SITE=... DEMO_NODE=... node scripts/stranger-proof-trade-walk.mjs                                 (a network that runs; no control)
// WALK_REPORT=<new file> saves only the public summary, without browser recordings.
// WALK_SHOTS=<dir> keeps pictures, a video and a trace. An act that the network does not prove is not done another way: it is not walked.
// WALK_ALLOWS_UNPROVED=name,rest lets the walk end green without these two; one that is named there and is proved is red, so the list only shrinks.
import assert from "node:assert/strict";
import { generateKeyPairSync } from "node:crypto";
import { existsSync, mkdirSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { watchChange } from "./kept-settlement.mjs";
import { directoryProof } from "../src/lib/directory_proof.ts";
import { token } from "../src/format.ts";
import { address32, base58 } from "../wallet-ext/src/wire.ts";
import { settledBatches, settledKey, signedAction } from "./settled-action.mjs";
import { checkPublicTrade, rpcMessage } from "./public-trade-receipt.mjs";
import { checkCoverage, settlementLinks } from "./settlement-link.mjs";
import { doneAgain, getJson, openDialogs, optionalLine, optionalLook, readyNode, waitForSettlement } from "./demo-checks.mjs";
import { base58 as name58, unbase58 } from "./l1-fault.mjs";

const env = process.env, { chromium } = env.PLAYWRIGHT ? await import(pathToFileURL(env.PLAYWRIGHT).href) : createRequire(import.meta.url)("playwright");
const SITE = env.DEMO_SITE?.replace(/\/+$/, ""), T = Number(env.DEMO_PATIENCE_MS ?? 300_000), shots = env.WALK_SHOTS;
if (env.WALK_REPORT) {
  assert.ok(!shots, "choose either WALK_REPORT or WALK_SHOTS");
  assert.ok(!existsSync(env.WALK_REPORT), "choose a new WALK_REPORT path");
}
assert.ok(SITE, "DEMO_SITE names the network's front");
// The visitor does not wait for it, and `onSolana` tells how long it took: a prover needs four minutes for a name's batch on a quiet machine, and half a minute for a trade's (2026-12-28).
const NAME_PROOF = 1_200_000;
const NODE = await readyNode(SITE, env.DEMO_NODE, T), FAULT = env.DEMO_L1_FAULT;
if (shots) mkdirSync(shots, { recursive: true });
const began = Date.now(), seconds = () => Number(((Date.now() - began) / 1000).toFixed(1)), walked = [], unwalked = {};
let proving = 0;
/** `waited`: seconds from the visitor's click to what it is for. `proving`: seconds more until Solana has the proof of it. */
const step = (name, told) => { if ("batches" in told) told = { ...told, proving }; walked.push({ name, at: seconds(), ...told }); console.log(`${String(seconds()).padStart(6)} s  ${name}: ${JSON.stringify(told)}`); };
const sleep = ms => new Promise(r => setTimeout(r, ms));
const until = async (what, f, within = T) => { for (const end = Date.now() + within; Date.now() < end; await sleep(200)) { const x = await f(); if (x) return x; } throw new Error(what + ": not within " + within / 1000 + " s"); };
/** What the node says. For a moment after each batch it says to ask again. */
const ask = async path => { for (let tries = 1; ; tries++) try { return await getJson(NODE + path); } catch (e) { if (tries === 20 || !/ask again|fetch failed/.test(e.message)) throw e; await sleep(400); } };
const markets = () => ask("/markets");
const sol = n => `${n / 1_000_000_000n}.${String(n % 1_000_000_000n).padStart(9, "0")}`.replace(/\.?0+$/, "") + " SOL";

// --- What Solana itself says ---
const net = await ask("/network"), manifest = await ask("/manifest");
const rpc = async (method, params) => {
  const r = await (await fetch(net.rpc, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) })).json();
  if (r.error) throw new Error(method + ": " + r.error.message);
  return r.result;
};
const lamports = async at => BigInt((await rpc("getBalance", [at, { commitment: "confirmed" }])).value);
const fresh = () => base58(Buffer.from(generateKeyPairSync("ed25519").publicKey.export({ format: "jwk" }).x, "base64url").toString("hex"));
const program = name58(Buffer.from(manifest.program_id_hex, "hex")), vault = name58(Buffer.from(net.vault, "hex"));
// Compare the pinned program, vault and initial handoff before interpreting
// any RPC evidence. Only the direct sender layout is understood here.
assert.deepEqual([manifest.program_id_hex, manifest.vault_address_hex, manifest.handoff_hex],
  [net.bridge, net.vault, net.anchor]);
async function settlements() {
  const told = { settled: 0, refused: 0, links: [] }, seen = new Set();
  const commitment = FAULT ? "finalized" : "confirmed";
  for (let before; ;) {
    const page = await rpc("getSignaturesForAddress", [vault, { limit: 1000, commitment, ...(before && { before }) }]);
    for (const row of page) {
      const { signature, slot, err } = row;
      assert.ok(!seen.has(signature), "repeated transaction on a vault page");
      seen.add(signature);
      const result = await rpc("getTransaction", [signature, { encoding: "json", commitment, maxSupportedTransactionVersion: 1 }]);
      const message = rpcMessage(row, result);
      if (err !== null) {
        // A refused attempt is diagnostic only. It cannot cover a header.
        if (message.instructions.some(i => message.accountKeys[i.programIdIndex] === program && unbase58(i.data)[0] === 34)) told.refused++;
        continue;
      }
      const reading = settlementLinks(message, vault, program, manifest);
      if (reading.kind === "none") continue;
      assert.equal(reading.kind, "linked", "unsupported settlement " + signature + ": " + reading.reason);
      told.settled++;
      for (const link of reading.links) told.links.push({ signature, slot, ...link });
    }
    if (page.length < 1000) return told;
    before = page.at(-1).signature;
  }
}

// --- The two browsers ---
const browser = await chromium.launch(), people = [];
async function person(who) {
  const context = await browser.newContext({ viewport: { width: 1280, height: 900 }, ...(shots && who === "stranger" && { recordVideo: { dir: shots, size: { width: 1280, height: 900 } } }) });
  if (shots && who === "stranger") await context.tracing.start({ screenshots: true, snapshots: true });
  context.setDefaultTimeout(45_000);
  await context.addInitScript(node => localStorage.setItem("solana2/node", node), NODE);
  await context.addInitScript(openDialogs);
  const page = await context.newPage(), wrong = [];
  // The front closes a connection that says nothing for ten seconds. Chromium may give such a one to the page's socket for events, which then fails; the page opens another after a while.
  let lost = 0;
  page.on("websocket", ws => { let failed = false; ws.on("socketerror", () => { failed = true; lost = Date.now(); }); setTimeout(() => { if (!failed) lost = 0; }, 2_000); });
  page.on("console", m => { if (m.type() === "error" && !optionalLine(m) && !/status of 4(00|29)|status of 503|WebSocket connection to .*\/ws' failed: .*ERR_SOCKET_NOT_CONNECTED/.test(m.text())) wrong.push(m.text()); });
  page.on("pageerror", e => wrong.push(String(e)));
  page.on("response", async r => { if (r.status() >= 400 && !(r.status() === 404 && optionalLook(r.url()))) { const line = `${new URL(r.url()).pathname} ${r.status()}: ${(await r.text().catch(() => "")).slice(0, 300)}`; if (!doneAgain(line)) wrong.push(line); } });
  const p = { who, context, page, wrong, hears: () => lost === 0, go: hash => page.goto(SITE + "/#/" + hash), panel: name => page.getByRole("region", { name, exact: true }) };
  p.orders = [];
  page.on("response", r => {
    if (r.ok() && r.request().method() === "POST" && r.url() === NODE + "/market") p.orders.push(r);
  });
  p.failed = async () => { const bad = page.locator("main .outcome[data-is=failed]:not(:empty)"); if (await bad.count()) throw new Error(`${who}: the page says: ${await bad.first().innerText()}`); };
  /** Press, and wait for what the page or the network then says. A failure on the page ends the wait. */
  p.press = async (button, what, is) => {
    await button.click();
    const from = Date.now(), x = await until(`${who}: ${what}`, async () => { await p.failed(); return is(); });
    p.waited = Number(((Date.now() - from) / 1000).toFixed(1));      // from the click to what the visitor waits for, without the settlement
    return x;
  };
  p.shot = async name => { if (shots) await page.screenshot({ path: join(shots, name + ".png"), fullPage: true }); };
  p.has = async () => await p.page.locator("p.balance").first().innerText({ timeout: 1_000 }).catch(() => "");
  /** Open an account in the page, with what the public faucet gives. */
  p.open = async () => {
    await p.go("you");
    await p.press(page.getByRole("button", { name: "Open an account here", exact: true }), "the account is open", async () => await page.locator("dt", { hasText: /^Public account$/ }).count() > 0);
    const given = BigInt((await ask("/faucet")).lamports);
    await until(who + " has the faucet's SOL", async () => await p.has() === sol(given));
    p.solana = await page.getByRole("heading", { name: "On Solana", exact: true }).locator("xpath=following-sibling::dl[1]").locator("button[title]").first().getAttribute("title");
    if (FAULT) p.owner = address32(await page.locator('main button[aria-label^="Copy your Solana² address"]').first().getAttribute("title", { timeout: T }));
    return given;
  };
  /** Bring SOL from the wallet's own address on Solana, by the page. */
  p.deposit = async (amount, text) => {
    await rpc("requestAirdrop", [p.solana, Number(amount) + 100_000_000]);
    await until(who + " has SOL on Solana", async () => await lamports(p.solana) >= amount);
    const there = await lamports(p.solana);
    await p.go("you/crossing");
    const here = p.panel("On Solana²").locator("p.amount"), had = await until("the account's balance", async () => { const t = await here.innerText().catch(() => ""); return / SOL$/.test(t) && t; });
    // The page lets in what it has seen on Solana, and looks there every few seconds.
    await until("the page sees the SOL on Solana", async () => { const t = await p.panel("On Solana").locator("p.amount").innerText().catch(() => ""); return / SOL$/.test(t) && t !== "0 SOL"; });
    await page.getByLabel("Amount").first().fill(text);
    await p.press(page.locator("main .moves").getByRole("button", { name: "Deposit to Solana²", exact: true }), "the deposit is in the account", async () => { const t = await here.innerText().catch(() => ""); return / SOL$/.test(t) && t !== had; });
    const paid = there - await lamports(p.solana);
    assert.ok(paid >= amount, `Solana took ${paid} lamports, less than the deposit`);
    return { waited: p.waited, was: had, is: await here.innerText(), lamportsPaidOnSolana: String(paid) };
  };
  /** An order to a venue. The network's answer has to say that the batch's proof covers it. */
  p.order = async (kind, address, panel, give) => {
    await p.go(`markets/${kind}/${address}`);
    const form = p.panel(panel);
    await form.getByLabel("Give", { exact: true }).fill(give);
    await form.getByText(/^1 SOL = [\d.]+ tUSD$/).waitFor();
    const sent = page.waitForResponse(r => r.ok() && r.url().endsWith("/market") && r.request().postDataJSON()?.act === "order", { timeout: T });
    const out = form.locator(".go", { has: page.getByRole("button", { name: "Place the order", exact: true }) }).locator(".outcome");
    await p.press(form.getByRole("button", { name: "Place the order", exact: true }), "the order is filled", async () => /^Filled/.test(await out.innerText().catch(() => "")));
    const r = await sent, act = r.request().postDataJSON(), { ok } = await r.json();
    // The reply of a venue of the house names how it settles, that of an account's own book does not; `/markets` says it of both. What Solana took is read in `settlements`.
    const m = await markets(), venue = kind === "clmm" ? m.clmm : m.books.find(b => base58(b.address) === address);
    assert.deepEqual([venue?.proofMode, ok.proofMode ?? "l1_proof"], ["l1_proof", "l1_proof"]);
    assert.equal(act.signer_pubkey_hex, "", "the order is signed with the account's one-time key");
    assert.ok(BigInt(ok.paid) > 0n);
    const says = await out.innerText();
    assert.equal(says, "Filled: " + token(ok.paid) + ".");
    assert.equal(await form.getByLabel("Give", { exact: true }).inputValue(), give);
    // Discard the running wallet and form. The same receipt must come
    // back from this account's Activity without sending another order.
    let posts = 0;
    const count = req => { if (req.method() === "POST" && req.url().endsWith("/market")) posts++; };
    page.on("request", count);
    await page.reload();
    await out.waitFor({ timeout: T });
    assert.equal(await out.innerText(), says);
    assert.equal(posts, 0);
    page.off("request", count);
    return { waited: p.waited, paid: ok.paid, says };
  };
  p.withdraw = async (amount, text, to) => {
    await p.go("you/pay");
    await page.getByRole("button", { name: "Withdraw", exact: true }).first().click();
    await page.getByLabel("Amount").first().fill(text);
    await page.getByLabel("Solana address").first().fill(to);
    await page.locator("main .go button", { hasText: "Withdraw" }).first().click();
  };
  people.push(p);
  return p;
}
const allowed = new Set((env.WALK_ALLOWS_UNPROVED ?? "").split(",").filter(Boolean));
/** The steps that this network may not prove yet. */
const proved = (name, is, why) => {
  if (is) assert.ok(!allowed.has(name), `the network proves "${name}" now: take it out of WALK_ALLOWS_UNPROVED`);
  else { assert.ok(allowed.has(name), `not walked, for this network does not prove it: ${name}: ${why}`); unwalked[name] = why; console.log(`${String(seconds()).padStart(6)} s  NOT WALKED ${name}: ${why}`); }
  return is;
};
/** L1 has settled all that was done until now. */
const allSettled = async () => { const from = Date.now(), n = (await ask("/state")).batches; await waitForSettlement(NODE, n, T); proving = Number(((Date.now() - from) / 1000).toFixed(1)); return Number(n); };

try {
  assert.equal(net.settledBy, "proof");
  assert.ok(net.markets, "a network with public venues (--markets)");
  const first = await markets();
  let receipt, payee;
  const stranger = await person("stranger");
  const given = await stranger.open();
  await stranger.shot("1-account");
  step("account", { faucet: sol(given), addressOnSolana: stranger.solana });

  const came = await stranger.deposit(300_000_000n, "0.3");
  await stranger.shot("2-deposit");
  step("deposit", { ...came, batches: await allSettled() });

  const names = net.names && await ask("/names"), state = await ask("/state");
  if (proved("name", !!names?.v2 && directoryProof(state, names.key_hex, "directoryV2"), names?.v2 ? "the directory's row is not l1_proof" : "nobody has set up the directory of this network")) {
    // Paid from the account like everything else here. The price, and to whom it goes, are the directory's.
    const name = "walk" + Date.now().toString(36), own = stranger.panel("Take a name"), settled = await watchChange(NODE, "directoryV2", Math.max(T, NAME_PROOF)), lease = names.v2.lease;
    const treasury = name58(Buffer.from(lease.treasury)), had = await lamports(treasury), price = BigInt(lease.lamports);
    payee = treasury;
    await stranger.go("apps/names");
    assert.equal(await own.locator("input[type=file]").count(), 0, "a name takes no file");
    await own.locator("input:not([type=checkbox])").first().fill(name);
    const register = own.getByRole("button", { name: "Register @" + name, exact: true });
    const says = await register.locator("xpath=..").locator(".outcome").elementHandle();
    await until("the page can register the name", () => register.isEnabled());
    const { page } = stranger;
    const interrupt = !!FAULT && ["localhost", "127.0.0.1"].includes(new URL(NODE).hostname);
    let posts = 0;
    page.on("request", r => { if (r.method() === "POST" && new URL(r.url()).pathname.endsWith("/names/v2/submit")) posts++; });
    // On our local fault network, deliver the actual signed request. Withhold
    // only its reply from the page, then discard the entire running wallet.
    if (interrupt) await page.evaluate(() => {
      const send = window.fetch.bind(window);
      window.fetch = async (...args) => {
        const response = await send(...args);
        if (!new URL(response.url).pathname.endsWith("/names/v2/submit")) return response;
        const reply = await response.clone().json();
        if (!response.ok || !reply?.ok) return response;
        window.leaseAccepted = true;
        return new Promise(() => {});
      };
    });
    // Seconds from the same origin as each step. The explorer may see
    // the settlement before the owner has recovered the wallet entry.
    const observed = { submit: seconds() };
    await stranger.press(register, interrupt ? "the node accepted the registration" : "the name is registered", async () => {
      if (interrupt) return page.evaluate(() => window.leaseAccepted === true);
      const now = await says.evaluate(e => ({ is: e.dataset.is, text: e.innerText.trim() }));
      if (now.is === "done") assert.ok(now.text.startsWith(`Registered @${name}.`), "the page says of the name: " + now.text);
      return now.is === "done";
    });
    const { waited } = stranger;
    observed.accepted = seconds();
    const from = Date.now();
    await settled();
    const onSolana = Number(((Date.now() - from) / 1000).toFixed(1));
    observed.proof = seconds();
    await until("Solana pays the lease to the directory's treasury", async () => await lamports(treasury) === had + price);
    observed.treasury = seconds();
    if (interrupt) {
      assert.equal(await stranger.panel("Your name").count(), 0, "the first wallet never received its reply");
      await page.reload();
      observed.reloaded = seconds();
      const row = stranger.panel("Your name").locator("li").filter({ hasText: "@" + name });
      await row.getByText(/^Lease payment of .* in batch [0-9]+\.$/).waitFor({ timeout: T });
      observed.receipt = seconds();
      assert.equal(await row.locator("strong").innerText(), "@" + name);
      assert.equal(await page.getByRole("button", { name: "Use the Solana inbox for @" + name }).count(), 0);
      assert.equal(posts, 1, "reopening the wallet must not submit the lease again");
    }
    // Somebody who has nothing finds the stranger by the name.
    const reader = await person("reader"), look = reader.panel("Look somebody up");
    await reader.go("apps/names");
    await look.locator("input:not([type=checkbox])").first().fill("@" + name);
    observed.lookup = seconds();
    await look.getByRole("button", { name: "Look it up", exact: true }).click();
    await reader.page.locator(`button[title="${stranger.solana}"]`).first().waitFor({ timeout: T });
    observed.found = seconds();
    await stranger.shot("3-name");
    await reader.shot("3-name-found");
    step("name", { waited, onSolana, observed, handle: name, posts, interrupted: interrupt, lease: String(price), batches: await allSettled() });
  }

  const house = first.books.find(b => b.house);
  assert.deepEqual([first.clmm.proofMode, house.proofMode], ["l1_proof", "l1_proof"]);
  const swap = await stranger.order("clmm", base58(first.clmm.address), "Trade with the pool", "0.05");
  assert.notDeepEqual((await markets()).clmm.reserves, first.clmm.reserves, "the pool's reserves moved");
  await stranger.shot("4-swap");
  step("swap", { ...swap, batches: await allSettled() });

  if (proved("rest", first.ownBookProofMode === "l1_proof", "the node says of books of the accounts' own: " + (first.ownBookProofMode ?? "nothing"))) {
    const maker = stranger.panel("Open your own book"), at = "markets/book/" + base58(house.address);
    // The page leads to the book that the first offer opened.
    const link = stranger.panel("Your offers").getByRole("link", { name: "Open your book", exact: true });
    let own; const mine = async () => (await markets()).books.find(b => b.address === own);
    await stranger.go(at);
    await maker.getByRole("button", { name: "Sell tUSD", exact: true }).click();
    await maker.getByLabel("Amount").fill("2");
    await stranger.press(maker.getByRole("button", { name: "Leave the offer", exact: true }), "the offer rests", async () => await link.count() > 0);
    const { waited } = stranger;
    own = unbase58((await link.getAttribute("href")).split("/").at(-1)).toString("hex");
    const book = await mine(), offer = book.slots.find(s => s.qty !== "0");
    assert.deepEqual([book.proofMode, offer.ask, offer.qty, offer.owed], ["l1_proof", true, "2000000", "0"]);
    await link.click();
    await stranger.panel("Post an offer").getByText(/^Sells 2 tUSD at/).waitFor();
    await stranger.shot("5-offer-rests");
    step("rest", { waited, book: base58(book.address), price: offer.price, qty: offer.qty, batches: await allSettled() });
    // Somebody else, with SOL alone, takes a part of it.
    const taker = await person("taker");
    assert.equal(await taker.open(), given);
    const take = await taker.order("book", base58(book.address), "Trade with this book", "0.004");
    const now = (await mine()).slots.find(s => s.qty !== "0");
    assert.ok(BigInt(now.qty) < BigInt(offer.qty) && BigInt(now.owed) > 0n, "the offer is filled in part, and its price is owed to the stranger");
    await taker.shot("5-taker");
    step("fill", { ...take, owed: now.owed, batches: await allSettled() });
    const held = async () => BigInt((await ask("/light/account/" + book.makers[0])).lamports);
    const had = await held();
    await stranger.press(stranger.page.getByRole("button", { name: "Take it out", exact: true }).first(), "the offer is out", async () => !await mine());
    const out = stranger.waited;
    const got = await held() - had;
    assert.equal(got, BigInt(now.owed) - 5_000n, "the stranger has the whole price of what was taken, less the fee of the network");
    // The ledger is ahead of the page by a moment. The stranger is told, and has the money.
    await until("the page says that the offer is out", async () => { await stranger.failed(); return await stranger.page.locator(".toast").filter({ hasText: "Offer taken out" }).filter({ hasText: /In the batch|Settled/ }).count() > 0; });
    await stranger.page.getByText(/^No order book is open at this address\. A book closes when its maker takes the last offer out/).waitFor();
    await stranger.shot("5-collected");
    step("collect", { waited: out, lamports: String(got), batches: await allSettled() });
    if (FAULT && payee) {
      assert.equal(stranger.orders.length, 3);
      assert.equal(taker.orders.length, 1);
      const [poolOrder, post, collect] = stranger.orders.map(signedAction);
      receipt = { maker: stranger.owner, taker: taker.owner, treasury: payee, pool: first.clmm.address, grant: given,
        book: own, asset: first.asset, feeParts: first.feeParts, price: BigInt(offer.price), bought: BigInt(take.paid), owed: BigInt(now.owed),
        poolOrder, post, collect, fill: signedAction(taker.orders[0]) };
    }
  }

  const to = fresh();
  assert.equal(await lamports(to), 0n);
  await stranger.withdraw(100_000_000n, "0.1", to);
  const asked = seconds();
  await until("Solana pays the withdrawal", async () => { await stranger.failed(); return await lamports(to) === 100_000_000n; });
  await stranger.shot("6-withdrawn");
  step("withdraw", { waited: Number((seconds() - asked).toFixed(1)), to, lamports: "100000000", batches: await allSettled() });

  // The control: what the sequencer sends of a batch's proof is kept back, or damaged in one bit a piece, on its way to Solana. Everything else goes through, the committee's certificate too.
  if (FAULT) for (const [way, amount, text] of [["withhold", 10_000_000n, "0.01"], ["damage", 20_000_000n, "0.02"]]) {
    const fault = async (method, at = "") => (await fetch(FAULT + at, { method })).json(), other = fresh(), before = await settlements(), at = (await ask("/status")).l1_seq;
    const previous = (await ask("/status")).certified_seq;
    assert.ok(Number.isSafeInteger(previous) && previous < at, "there is already a pending certificate");
    assert.equal((await fault("PUT", "/" + way)).on, way, "the fault is not on, and what follows would show nothing");
    await stranger.withdraw(amount, text, other);
    const seen = await until("L1 gets a proof that is " + (way === "damage" ? "damaged, and refuses it" : "not there"), async () => { const f = await fault("GET"); return f.touched > 0 && (way === "withhold" || f.refused.length > 0) && f; });
    // `semvm::machine::Refused`: Program, Grinding, Root, Final. The check of the proof itself said no, and nothing before it did.
    if (way === "damage") assert.ok(seen.refused.every(r => /Custom\(20[2-5]\)/.test(r)), "refused for something else: " + seen.refused[0]);
    const { certified_seq } = await until("the committee has certified the batch", async () => { const s = await ask("/status"); return Number(s.certified_seq) >= Number(at) && s; });
    for (const end = Date.now() + 8_000; Date.now() < end; await sleep(500)) assert.equal(await lamports(other), 0n, "Solana paid a withdrawal that no proof covers");
    assert.equal((await ask("/status")).l1_seq, at, "the vault settled a batch without a good proof");
    assert.equal((await settlements()).settled, before.settled, "a settlement landed without a good proof");
    await stranger.shot("7-" + way);
    step(way === "damage" ? "damaged proof refused" : "no proof, no payment", { transactions: seen.touched, refused: seen.refused[0], l1Seq: at, previous, certified: certified_seq, paid: "0" });
    assert.equal((await fault("DELETE")).on, false);
    await until("Solana pays it when the proof is good", async () => await lamports(other) === amount);
    step("then a good proof pays", { to: other, lamports: String(amount), batches: await allSettled() });
  }

  const batches = await allSettled(), chain = await settlements();
  assert.ok(chain.settled > 0);
  for (const p of people) await until(p.who + " hears of batches again", p.hears, 60_000);
  for (const p of people) assert.deepEqual(p.wrong, [], `${p.who}: what the page or the node said that it should not`);
  let payments;
  if (FAULT && !Object.keys(unwalked).length) assert.ok(receipt, "missing the two parties to the personal order");
  if (receipt) {
    // Each batch is read again outside both browser profiles. The local
    // direct vault keeps the whole short walk in its digest history.
    const history = [], heads = [];
    let tip;
    for await (const { head, tape } of settledBatches(ask, net, 0n)) {
      tip ??= head;
      assert.equal(head.instance, net.vault);
      history.push(tape);
      heads.push({ seq: head.seq, digest: head.digest });
    }
    assert.equal(history.length, batches);
    checkCoverage(chain.links, heads);
    const account = address => until("the closing account opening for " + address, async () => {
      const candidate = await ask("/light/account/" + address);
      if (BigInt(candidate.seq) < BigInt(tip.seq)) return false;
      return settledKey(net, address, candidate);
    });
    const [makerAccount, takerAccount] = await Promise.all([account(receipt.maker), account(receipt.taker)]);
    payments = checkPublicTrade(history.reverse(), { ...receipt, tip, stages: walked, makerAccount, takerAccount });
    console.log("Checked final account effects", JSON.stringify(payments));
  }
  step("all settled by proof", { batches, settlementsOnSolana: chain.settled, withoutProof: 0, refusedOnSolana: chain.refused });
  const approvals = chain.links.map(({ first, seq, ...link }) => ({ ...link, first: String(first), seq: String(seq) }));
  const report = { payments, approvals, checkedWallets: payments ? 2 : 0, ok: true, build: (await ask("/status")).build, vault, walked, unwalked, seconds: seconds() };
  const six = ["account", "deposit", "name", "swap", "rest", "withdraw"], done = six.filter(n => walked.some(w => w.name === n));
  assert.deepEqual([...done, ...Object.keys(unwalked)].sort(), [...six].sort(), "each of the six steps is walked, or named as not walked");
  if (done.length < six.length) console.log("NOT the whole walk. Not walked: " + Object.keys(unwalked).join(", "));
  if (shots) writeFileSync(join(shots, "walk.json"), JSON.stringify(report, null, 1));
  if (env.WALK_REPORT) writeFileSync(env.WALK_REPORT, JSON.stringify(report, null, 1) + "\n", { flag: "wx", mode: 0o600 });
  // The line that `scripts/integrator.py` counts.
  console.log("walk pass " + done.length);
} catch (e) {
  for (const p of people) {
    const text = await p.page.locator("main").innerText({ timeout: 2_000 }).catch(() => "(no page)");
    e.message += `\n--- ${p.who} at ${p.page.url().replace(SITE, "")}: ${text.replace(/\s*\n\s*/g, " | ").slice(0, 1200)}\n    wrong: ${p.wrong.join("\n    ")}`;
    await p.shot("failed-" + p.who).catch(() => undefined);
  }
  // The stack of an error of Playwright's has the message as it was made, without what is added here.
  console.error("✖ walk: " + e.message + "\n" + String(e.stack).split("\n").filter(l => /^\s+at .*scripts\//.test(l)).join("\n"));
  process.exitCode = 1;
} finally {
  for (const p of people) { if (shots && p.who === "stranger") await p.context.tracing.stop({ path: join(shots, "trace.zip") }).catch(() => undefined); await p.context.close().catch(() => undefined); }
  await browser.close();
}
