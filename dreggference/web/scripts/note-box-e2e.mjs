// SPDX-License-Identifier: AGPL-3.0-or-later
// From a built web tree: node ../../scripts/browser-network.mjs --two-provers --no-maker node scripts/note-box-e2e.mjs [--use-note]
// Local Solana deposit only. No EVM service, wallet, funding or settlement.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { randomBytes } from "node:crypto";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { setTimeout as delay } from "node:timers/promises";
import { Core } from "../wallet-ext/src/core.ts";
import { Node, Solana, words } from "../wallet-ext/src/node.ts";
import { base58, hex, unhex } from "../wallet-ext/src/wire.ts";
import { read } from "../src/evm_onboarding.ts";
import { firstLanding, noteInvoice } from "../src/lib/named_invoice.ts";
import { directoryProof } from "../src/lib/directory_proof.ts";
import { getJson, openDialogs, readyNode } from "./demo-checks.mjs";

const { DEMO_SITE: site, DEMO_NODE: url, DEMO_NET_DIR: net, SOLANA_SQUARED_BIN: bin, SOURCE_COMMIT: build } = process.env;
const base = Number(process.env.DEMO_BASE), rpc = "http://127.0.0.1:" + base, timeout = 420_000;
assert.ok(bin && net && /^[0-9a-f]{40}$/.test(build) && Number.isInteger(base) && base >= 1024 && base < 32680);
assert.equal(site, "http://localhost:" + (base + 90));
assert.equal(url, site + "/node");
const manifest = join(net, "network.toml"), local = readFileSync(manifest, "utf8").split(/\r?\n/);
const endpoint = "http://127.0.0.1:" + (base + 1);
assert.ok(local.includes('l1_rpc_url = "' + rpc + '"'));
assert.ok(local.includes('sequencer_url = "' + endpoint + '"'));
assert.ok(!process.env.SOLANA_SQUARED_L1_RPC_URL, "no RPC override");
assert.equal(execFileSync(bin, ["--version"], { encoding: "utf8" }).trim(), "solana-squared " + build);
await readyNode(site, url, timeout, true);
const ask = path => getJson(url + path), node = new Node(url), solver = new Node(endpoint);
const [n, status, names, initial] = await Promise.all([ask("/network"), ask("/status"), ask("/names"), node.state()]);
assert.equal(status.build, build);
assert.equal(n.rpc, rpc);
const deployment = await solver.network();
for (const key of ["vault", "bridge", "anchor", "instance", "chain", "rpc", "settledBy"])
  assert.equal(deployment[key], n[key], "wrong solver deployment: " + key);
assert.equal((await solver.status()).build, build);
// A browser cannot send this action through the public front. Probe
// with a tag only. The local solver alone gets the actual opening.
await assert.rejects(node.submit({ kind: "land_note" }), /send the invoice to a node of the network/);
assert.ok(names.v2 && directoryProof(initial, names.key_hex, "directoryV2"));
console.log("Local proof network", { build, vault: n.vault, notes: initial.of.account, slot: initial.slot });
const { chromium } = await import(process.env.PLAYWRIGHT ?? "playwright");
const browser = await chromium.launch();
const errors = [];
try {
  const ctx = await browser.newContext();
  await ctx.grantPermissions(["clipboard-read", "clipboard-write"], { origin: site });
  await ctx.route(/^https?:/, route => ["localhost", "127.0.0.1"].includes(new URL(route.request().url()).hostname)
    ? route.continue() : route.abort());
  await ctx.addInitScript(node => localStorage.setItem("solana2/node", node), url);
  await ctx.addInitScript(openDialogs);
  const page = await ctx.newPage();
  page.setDefaultTimeout(45_000);
  let registrations = 0;
  page.on("pageerror", e => errors.push(e.message));
  ctx.on("request", r => { if (r.method() === "POST" && r.url().endsWith("/names/v2/submit")) registrations++; });
  ctx.on("requestfailed", r => { if (r.url().includes("/names/")) console.log("Directory read failed", r.failure()?.errorText); });
  const click = name => page.getByRole("button", { name, exact: true }).click();
  const until = async (what, check, within = timeout) => {
    for (const end = Date.now() + within; Date.now() < end; await delay(600)) {
      if (errors.length) throw new Error(errors[0]);
      const result = await check();
      if (result) return result;
      const failure = await page.locator(".outcome[data-is=failed]:visible").first().textContent({ timeout: 100 }).catch(() => "");
      if (failure) throw new Error(what + " failed. " + failure);
    }
    throw new Error("Timed out waiting for " + what);
  };
  const name = "box" + randomBytes(5).toString("hex");
  await page.goto(site + "/#/you");
  await click("Open an account here");
  await until("faucet credit", async () => (await page.locator("p.balance").first().textContent({ timeout: 500 }).catch(() => ""))?.trim() === "0.02 SOL");
  await page.goto(site + "/#/apps/names");
  const register = page.getByRole("region", { name: "Take a name" });
  await register.locator("input:not([type=checkbox])").first().fill(name);
  const submitted = page.waitForResponse(r => r.url().endsWith("/names/v2/submit") && r.request().method() === "POST", { timeout });
  await click("Register @" + name);
  const response = await submitted;
  assert.ok(response.ok(), "directory registration refused");
  console.log("Name submitted", name, (await response.json()).ok?.seq);
  // A fresh proof for the lease can take longer than the immediate wallet
  // check. Use the visible read-only follow-up. Never repeat the payment.
  const registered = page.getByRole("region", { name: "Your name", exact: true }).locator("li")
    .filter({ hasText: "@" + name }).getByText(/^Lease payment of .* in batch [0-9]+\.$/);
  const recheck = page.getByRole("button", { name: "Check registration for @" + name, exact: true });
  let seen = "", next = 0, checks = 0;
  await until("checked name lease", async () => {
    if (await registered.isVisible()) return true;
    const detail = await register.locator(".outcome[data-is=unconfirmed]").first().textContent({ timeout: 150 }).catch(() => "");
    if (detail && detail !== seen) { console.log("Lease", detail); seen = detail; }
    if (Date.now() > next && await recheck.isVisible() && await recheck.isEnabled()) {
      next = Date.now() + 45_000;
      console.log("Read-only lease check", ++checks);
      await recheck.click();
    }
    return false;
  }, 2 * timeout);
  assert.equal(registrations, 1);
  console.log("Named wallet opened", name);
  const drawer = page.getByRole("dialog", { name: "Request a private note" });
  const open = async () => {
    await page.getByRole("combobox", { name: "Destination", exact: true }).selectOption("name");
    await click("Build a bridge invoice");
  };
  const put = (label, value) => drawer.locator("label.field").filter({ has: page.getByText(label, { exact: true }) }).locator("input").fill(value);
  const copy = label => drawer.getByRole("button", { name: new RegExp("^Copy " + label + ":") }).first().getAttribute("title");
  await page.goto(site + "/#/markets/interchain/bridge");
  await open();
  const expiry = String(Math.floor(Date.now() / 1000) + 3600), netNote = 2000001n, fee = 5000n;
  const maker = "42".repeat(20), back = "21".repeat(32);
  const route = { chainId: 8453, gate: "44".repeat(20), escrow: "43".repeat(20), genesis: "45".repeat(32),
    notes: initial.of.account, vault: n.vault, program: n.bridge };
  for (const [label, value] of [["Recipient", "@" + name], ["ML-DSA-44 principal pin (hex)", "51".repeat(32)], ["Maker pays", "0.02"],
    ["Net note", "0.002000001"], ["Landing fee", String(fee)], ["Expiry", expiry], ["Maker address", maker],
    ["Solana refund address", base58(back)], ["OrderEscrow", route.escrow], ["Settlement gate", route.gate], ["Solana genesis hash (hex)", route.genesis]])
    await put(label, value);
  await click("Resolve name and preview invoice");
  await until("preview", () => drawer.getByText("Save my note request", { exact: true }).isVisible());
  await click("Save my note request");
  await until("wallet opening", () => drawer.getByText("Private solver request", { exact: true }).isVisible());
  const owner = await copy("owner root"), payment = await copy("payment address digest");
  assert.match(owner, /^[0-9a-f]{64}$/);
  assert.match(payment, /^[0-9a-f]{64}$/);
  const cm = await copy("note commitment"), account = await copy("note box"), digest = await copy("billing digest");
  await drawer.getByText("Private solver request", { exact: true }).click();
  await click("Copy solver request");
  await drawer.getByText("Copied", { exact: true }).waitFor();
  const packet = JSON.parse(await page.evaluate(() => navigator.clipboard.readText()));
  assert.equal(packet.kind, "fill");
  assert.ok(!JSON.stringify(packet).includes(name));
  assert.equal(packet.note.asset, 0);
  assert.equal(BigInt(packet.note.amount), netNote);
  const bytes = unhex(packet.order_data_hex);
  const plan = read(bytes.slice(0, 376), bytes.slice(376, 506), bytes.slice(506));
  const rec = { commitment: packet.record.commitment_hex, body: packet.record.body_hex, ciphertext: packet.record.ciphertext_hex };
  assert.equal(rec.commitment, cm);
  assert.equal(packet.record.sealed_hex, null);
  const bill = noteInvoice({ route, maker, amount: 20_000_000_000_000_000n, lamports: netNote, fee, expiry: BigInt(expiry),
    nullifier: hex(plan.nullifier), back }, rec, BigInt(Math.floor(Date.now() / 1000)));
  assert.deepEqual(plan, bill.plan);
  const expected = firstLanding(bill, n.instance);
  assert.equal(account, base58(expected.box));
  const other = await Core.load(readFileSync("src/wasm/wallet.wasm"));
  other.open(new Uint8Array(randomBytes(32)));
  assert.deepEqual(other.call({ scan: { scope: expected.scope, records: [{ ...rec, leafIndex: "0", sealed: null }] } }), []);
  other.lock();
  console.log("Exact named request. Other wallet refused", { name, account, owner, payment, cm, digest, expiry, fee: String(fee), lamports: String(netNote) });
  const reopen = async () => {
    await page.reload();
    await open();
    const saved = drawer.getByText(/Check saved note/);
    await saved.click();
    assert.equal(await saved.count(), 1);
    assert.equal(await copy("note commitment"), cm);
    assert.equal(await copy("directory owner"), owner);
    assert.equal(await copy("billing digest"), digest);
    assert.ok((await drawer.innerText()).includes(new Date(Number(expiry) * 1000).toISOString()));
    console.log("Reopened exact saved request", cm);
  };
  await reopen();
  const final = async seq => {
    const vault = await new Solana(rpc).account(base58(n.vault), "finalized");
    assert.equal(vault?.owner, base58(n.bridge));
    return other.call({ settledDigest: { seq: String(seq) } }, vault.data);
  };
  const progress = async () => {
    const { l1_seq, certified_seq, unprovable, proving, standing } = await solver.status();
    console.log("Local proof progress", { l1_seq, certified_seq, unprovable, proving, standing });
    assert.ok(!unprovable?.held_back, "the node cannot prove this entry");
  };
  // The localnet's own payer covers only this deposit. No escrow is involved.
  execFileSync(bin, ["deposit", "--manifest", manifest, "--payer-key", join(net, "keys/payer.key"), "--to", account,
    "--lamports", String(plan.lamports)], { stdio: "inherit", timeout });
  // The ledger may need the previous lease proof first. No second
  // deposit if it takes a while. Check and report the active proof.
  const proofTimeout = 45 * 60_000;
  let logAt = 0;
  const before = await until("local deposit", async () => {
    if (Date.now() >= logAt) { await progress(); logAt = Date.now() + 60_000; }
    const a = await node.account(expected.box);
    return a?.lamports === String(plan.lamports) && a;
  }, proofTimeout);
  const checked = other.call({ verifyAccount: { anchor: n.anchor, account: {
    address: expected.box, opening: before.escape.self, held: null } } }, unhex(before.package_hex));
  assert.equal(checked.lamports, String(plan.lamports));
  assert.equal(checked.seq, before.seq);
  assert.ok(checked.nonce === null || checked.nonce === "0");
  console.log("Checked incoming deposit", checked.seq, checked.lamports);
  const action = { kind: "land_note", salt: words(expected.salt), memo: [...plan.memo], note: packet.note,
    fee: Number(fee), record: packet.record };
  const result = await solver.submit(action);
  assert.ok(Number.isSafeInteger(result.seq) && BigInt(result.seq) > BigInt(checked.seq));
  console.log("LandNote submitted", { seq: result.seq });
  await until("published record", async () => {
    if (Date.now() >= logAt) { await progress(); logAt = Date.now() + 60_000; }
    return (await node.state()).of?.records.some(r => r.commitment === cm);
  }, proofTimeout);
  assert.equal(registrations, 1);
  await reopen();
  await put("Trusted Solana RPC", rpc);
  const outcome = drawer.locator("details").filter({ hasText: /Check saved note/ }).locator(".outcome");
  const check = async seq => {
    await put("Landing batch", seq === undefined ? "" : String(seq));
    await click("Check note credit");
    await drawer.getByRole("button", { name: "Check note credit", exact: true }).waitFor({ timeout });
    const message = await outcome.innerText();
    console.log("Credit check", seq, message);
    return message;
  };
  // Classify the preconfirmation separately. It can settle during
  // the wallet lookup. The final check below still requires its digest.
  if (!await final(result.seq)) {
    const early = await check(result.seq);
    if (early.startsWith("Verified")) assert.ok(await final(result.seq), "credit without a finalized landing");
  }
  let depositRefused = false;
  const end = Date.now() + proofTimeout;
  let answer;
  do {
    await delay(2000);
    if (Date.now() >= logAt) { await progress(); logAt = Date.now() + 60_000; }
    if (!await final(result.seq)) {
      answer = "Waiting for proof settlement of the landing batch";
      continue;
    }
    if (!depositRefused) {
      const earlier = await check(before.seq);
      if (/directory lookup failed|No verified recipient/i.test(earlier)) continue;
      assert.match(earlier, /does not show the first landing|after the request was made/);
      depositRefused = true;
    }
    // Reopen with no number supplied by the solver. Discovery must find
    // the same verified first payment and expose its exact transaction.
    answer = await check();
    if (!/Waiting for the finalized|Solana has not confirmed|moved during|Wait for a current|directory lookup failed|No verified recipient/i.test(answer)) break;
  } while (Date.now() < end);
  console.log("Finalized landing digest", await final(result.seq));
  assert.equal(registrations, 1);
  assert.match(answer, /^Verified one NoteBox credit of 2000001 lamports to this wallet\./);
  const link = drawer.getByRole("link", { name: "Batch " + result.seq, exact: true });
  assert.equal(await link.getAttribute("href"), "#/network/batch/" + result.seq);
  assert.equal(await copy("landing transaction"), expected.tx);
  assert.equal(registrations, 1);
  await put("Landing batch", String(before.seq));
  assert.equal(await link.count(), 0, "editing a receipt clears the verified batch");
  if (process.argv.includes("--use-note")) {
    // The editing control cleared the verified link. Check again without
    // supplying a batch, then follow the fresh link in this wallet.
    assert.match(await check(), /^Verified one NoteBox credit of 2000001 lamports to this wallet\./);
    assert.equal(await copy("landing transaction"), expected.tx);
    const { useNote } = await import("./note-box-use.mjs");
    await useNote({ page, browser, site, url, node, n, core: other, notes: expected.notes, cm, netNote,
      landing: result.seq, final, until, proofTimeout });
    assert.equal(registrations, 1);
  }
  assert.deepEqual(errors, []);
  console.log("Reopened, deposit alone refused, exact first credit checked", { answer, seq: result.seq, tx: expected.tx });
} finally {
  await browser.close();
}
