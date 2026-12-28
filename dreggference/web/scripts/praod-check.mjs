// SPDX-License-Identifier: AGPL-3.0-or-later
// Run in dreggference/web. With SITE use a real proof network, funded
// faucet and an independent praod-hunt process. On a fresh localnet,
// --hunter --withdraw also takes the released principal out to Solana.
// --recording exercises the Solid view, Ledger, approval and HTTP wire with
// deterministic replies. It makes no claim about cryptographic settlement.
import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { randomBytes } from "node:crypto";
import { mkdir, mkdtemp, readFile, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { promisify } from "node:util";
import { setTimeout as delay } from "node:timers/promises";
import { createServer } from "vite";
import { openDialogs, fundedAccount, readyNode, recordNode, getJson, solanaKey, waitForSettlement } from "./demo-checks.mjs";
import { waitForProof } from "./kept-settlement.mjs";
import { settledBatches, signedAction, treasuryTransfers } from "./settled-action.mjs";
import { Solana } from "../wallet-ext/src/node.ts";

const recording = process.argv.includes("--recording");
const runHunter = process.argv.includes("--hunter"), withdraw = process.argv.includes("--withdraw");
assert(!recording || !runHunter, "A recording cannot run the hunter.");
assert(!withdraw || runHunter, "Withdrawal requires --hunter on a localnet.");
const { chromium } = await import(process.env.PLAYWRIGHT || "playwright");
const local = process.env.CHROMIUM ? { executablePath: process.env.CHROMIUM, args: ["--disable-dev-shm-usage"] } : {};
const browser = await chromium.launch({ headless: true, ...local });
const timeout = recording ? 25_000 : 600_000;
const word = n => n.toString(16).padStart(2, "0").repeat(32);
const le = n => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(n)); return b.toString("hex"); };
const zero = n => "00".repeat(n);
const site = process.env.SITE?.replace(/\/$/, "");
let server, finder, hunterBatch;
// What a visitor waits for, in seconds from the click, and a picture of what the page then shows where H7_SHOTS names a directory.
const took = {}, shots = process.env.H7_SHOTS;
let clock = Date.now();
async function step(name, page) {
  took[name] = Math.round((Date.now() - clock) / 100) / 10;
  console.log(`${name}: ${took[name]} s`);
  if (shots && page) {
    await mkdir(shots, { recursive: true });
    await page.screenshot({ path: join(shots, `${Object.keys(took).length}-${name.replaceAll(" ", "-")}.png`), fullPage: true });
  }
  clock = Date.now();
}
async function runFinder(address, node) {
  const { H7_WORK, H7_ARTIFACTS, H7_NETWORK, SOLANA_SQUARED_BIN } = process.env;
  assert(H7_WORK && H7_ARTIFACTS && H7_NETWORK && SOLANA_SQUARED_BIN, "Set H7_WORK, H7_ARTIFACTS, H7_NETWORK and SOLANA_SQUARED_BIN for --hunter.");
  const key = join(await mkdtemp(join(H7_WORK, "finder-")), "finder.key");
  await writeFile(key, randomBytes(32).toString("hex") + "\n", { mode: 0o600, flag: "wx" });
  const args = ["--network", H7_NETWORK, "--node", node, "--key", key];
  const run = async (...cmd) => (await promisify(execFile)(SOLANA_SQUARED_BIN, cmd, { timeout })).stdout.trim();
  finder = await run("ledger", "open", ...args);
  assert.match(finder, /^[0-9a-f]{64}$/);
  for (const end = Date.now() + timeout; ; await delay(500)) {
    if (await getJson(node + "/light/account/" + finder).then(a => a.account_hex, () => null)) break;
    if (Date.now() > end) throw new Error("Timed out waiting for the finder's account");
  }
  await step("finder opened an account");
  const result = JSON.parse(await run("praod-hunt", ...args, "--artifacts", H7_ARTIFACTS, "--contract", address, "--once"));
  assert.equal(result.submitted, address);
  assert.equal(result.finder, finder);
  assert.deepEqual([result.oldCost, result.newCost, result.prize], ["12", "3", "9000"]);
  hunterBatch = BigInt(result.receipt.seq);
  await step("finder searched, proved and sent the improvement");
}

// Pin the network to the hunter's local file before using the wallet or RPC.
async function localChecks(node, net) {
  const config = await readFile(process.env.H7_NETWORK, "utf8");
  const { execution } = await getJson(node + "/manifest");
  for (const [field, value] of Object.entries({ handoff_hex: net.anchor, program_id_hex: net.bridge,
    vault_address_hex: net.vault, l1_rpc_url: net.rpc, room: execution.room, root: execution.root })) {
    assert.ok(value && config.split("\n").includes(`${field} = "${value}"`), "wrong network pin " + field);
  }
  if (withdraw) assert.match(net.rpc, /^http:\/\/127\.0\.0\.1:\d+\/?$/);
  return { net, execution, ask: path => getJson(node + path) };
}

// Verify each published batch back from the actual L1 vault. An upgrade
// notice and a count of settled batches cannot establish who got paid.
async function payments(node, checks, address, owner, from) {
  const moves = [];
  for await (const { head, tape } of settledBatches(checks.ask, checks.net, from)) {
    moves.unshift(...treasuryTransfers(tape, address).map(m => ({ ...m, seq: BigInt(head.seq) })));
  }
  assert.deepEqual(moves.map(m => [m.nonce, m.account, m.lamports]), [
    [0n, owner, -8_409_056n], [1n, finder, 9_000n], [2n, owner, 4_200_028n], [3n, owner, 4_200_028n],
  ]);
  assert.equal(moves[1].seq, hunterBatch);
  for (const { seq, tx, account, lamports } of moves) {
    await waitForProof(node, seq, checks.execution, timeout);
    console.log("Settled", String(seq), tx, account, String(lamports), "lamports");
  }
}

async function payOnSolana(page, node, checks, owner) {
  const l1 = new Solana(checks.net.rpc), to = solanaKey();
  assert.equal(await l1.balance(to.address), 0n);
  await page.evaluate(() => location.hash = "#/you/pay");
  await page.getByRole("button", { name: "Withdraw", exact: true }).first().click();
  await page.getByLabel("Amount").first().fill("0.008400056");
  await page.getByLabel("Solana address").first().fill(to.address);
  const [receipt] = await Promise.all([
    page.waitForResponse(r => r.ok() && r.request().method() === "POST" && r.url().endsWith("/submit")),
    page.locator("main .go button", { hasText: "Withdraw" }).first().click(),
  ]);
  const { ok } = await receipt.json(), seq = BigInt(ok.seq), sent = signedAction(receipt);
  assert.equal(sent.owner, owner);
  const dest = to.publicKey.toString("hex");
  assert.deepEqual([sent.action.exit_recipient_hex, sent.action.lamports], [dest, 8_400_056n]);
  await waitForProof(node, seq, checks.execution, timeout);
  let matched = false;
  for await (const { head, tape } of settledBatches(checks.ask, checks.net, seq)) {
    if (BigInt(head.seq) !== seq) continue;
    matched = tape.some(t => t.digest && t.items.some(i => i.is === "exit" && i.to === dest && i.lamports === 8_400_056n)
      && t.items.some(i => i.is === "leg" && i.signed && i.account === owner && i.nonce === sent.nonce && i.lamports === -8_405_056n));
  }
  assert.ok(matched, "missing signed withdrawal in settled batch");
  for (const end = Date.now() + timeout; ; await delay(750)) {
    const paid = await l1.balance(to.address);
    if (paid || Date.now() >= end) {
      assert.equal(paid, 8_400_056n);
      console.log("Solana paid", String(paid), "lamports to", to.address, "from batch", ok.seq);
      return;
    }
  }
}

const errors = [], actions = [], prepares = [];
const owner = word(3), account = word(5);
let row, batches = 1;
const state = () => ({ batches: String(batches), light: "", provenContracts: row ? [row] : [], of: null });
function example(req) {
  const unit = req.unit, share = req.share, rows = req.rows;
  const code = k => le(k) + "0103" + le(unit) + "03" + le(share * rows / k) + "02" + zero(8) + "00" + "00" + zero(8) + "02" + zero(8) + "01" + zero(8);
  const c = { address: account, owner, first: code(rows), circuit: code(rows), cost: String(3 * rows),
    shapes: [word(1), word(2)], statement: { root: Array(6).fill("1"), depth: "4" },
    reward: String(req.reward), number: String(req.number), nonce: "0", principal: "0", bounty: "0", released: "0",
    treasury: { flexible: false, rows: String(rows), unit: String(unit), share: String(share), cap: String(unit * share * rows) },
    proofMode: "l1_proof", l1Proved: true };
  const encoded = circuit => le(circuit.length / 2) + circuit;
  const refresh = () => c.opening = c.shapes.join("") + owner + [c.reward, c.number, ...c.statement.root, c.statement.depth].map(le).join("") +
    encoded(c.first) + [c.released, c.principal, c.bounty].map(le).join("") + encoded(c.circuit);
  refresh();
  return { c, refresh, code };
}
let fixture;
function answer(path, body) {
  if (path === "/network") return { provenTreasuries: true };
  if (path === "/state") return state();
  if (path === "/next") return { seq: String(batches), slot: String(batches + 1) };
  if (path.startsWith("/light/account/")) return { escape: { self: "01" }, owner_hex: null, package_hex: "01" };
  if (path.startsWith("/light/batch/")) return {
    handoffs_hex: "", header_hex: "", cert_hex: zero(12), availability_hex: zero(55),
    data_hex: zero(160) + le(6) + zero(24) + word(8) + zero(64) + le(3) + zero(24),
  };
  const req = JSON.parse(body, (key, value, ctx) => key === "number" ? ctx.source : value);
  if (path === "/submit") {
    assert.equal(req.kind, "treasury_open");
    assert.equal(req.owner, owner);
    assert.equal(req.unit, 150001);
    fixture = example(req);
    row = fixture.c;
  } else if (path === "/praod/prepare") {
    prepares.push(req);
    assert.equal(req.opening, row.opening);
    return { ...req, slot: String(req.slot), nonce: String(req.nonce), salt: word(9), commitment: word(11), proof: "0102",
      lamports: String(req.principal + req.bounty - req.pay),
      opening: "535351434f4e3031" + row.opening.slice(128) + (req.pay ? [1, req.pay, +req.first] : [0, req.principal, req.bounty, row.treasury.cap]).map(le).join("") };
  } else if (path === "/improve") {
    assert.equal(req.kind, "across_instances");
    const job = prepares.at(-1), [wallet, program] = job.pay ? req.legs.slice().reverse() : req.legs;
    assert.equal(wallet.shown.OneTime, "ab");
    assert.equal(program.shown.Contract.proof_hex, "0102");
    assert.equal(wallet.lamports, -program.lamports);
    assert.equal(wallet.lamports, job.pay - job.principal - job.bounty);
    row.nonce = String(+row.nonce + 1);
    row.principal = String(+row.principal + job.principal - job.pay);
    row.released = String(+row.released + job.pay);
    if (!job.pay) row.bounty = String(job.bounty);
    fixture.refresh();
    actions.push(job);
  } else throw new Error("Unexpected route " + path);
  return { seq: batches++, promised: false };
}

try {
  const page = await browser.newPage();
  page.setDefaultTimeout(timeout);
  page.on("pageerror", e => { errors.push(e.message); console.error(e.message); });
  await page.addInitScript(openDialogs);
  let node, checks;
  if (recording) {
    const handle = (_, res) => {
      res.setHeader("Content-Type", "text/html");
      res.end('<!doctype html><main></main><script type="module" src="/scripts/praod-recording.tsx"></script>');
    };
    server = await createServer({ plugins: [{ name: "recording", configureServer: s => {
      s.middlewares.use("/praod-fixture", handle);
    }}], server: { port: 0, strictPort: false, host: "127.0.0.1" }, logLevel: "error" });
    await server.listen();
    const origin = server.resolvedUrls.local[0].replace(/\/$/, "");
    await recordNode(page, origin, answer);
    await page.goto(origin + "/praod-fixture#/apps/optimize");
  } else {
    assert(site, "Set SITE and optionally NODE to run against a live localnet with a hunter.");
    node = await readyNode(site, process.env.NODE, timeout);
    const net = await getJson(node + "/network");
    assert(net.provenTreasuries && net.oneTime);
    if (runHunter) checks = await localChecks(node, net);
    await page.addInitScript(url => localStorage.setItem("solana2/node", url), node);
    await page.goto(site + "/");
    await page.getByRole("navigation", { name: "Quick actions" }).getByRole("link", { name: /^Open (a |passkey )?wallet$/ }).click();
    clock = Date.now();
    await page.getByRole("button", { name: "Open an account here", exact: true }).click();
    await fundedAccount(page, net, 0.01, timeout);
    await step("wallet opened and paid by the faucet", page);
    await page.evaluate(() => location.hash = "#/apps/optimize");
  }
  const button = name => page.getByRole("button", { name, exact: true });
  // The page's own wallet takes the press of its button for the consent, so the amount stands beside the button before it is pressed.
  async function press(name, amount) {
    assert((await page.locator("main").innerText()).includes(amount), name + ": the page does not say " + amount);
    await button(name).click();
  }
  /** What `look` waits for, or what the page says went wrong, whichever comes first. */
  async function came(look) {
    const failed = page.locator("main .go [data-is=failed], main .go [data-is=unconfirmed]").first();
    const wrong = failed.waitFor().then(async () => { throw new Error(await failed.innerText()); });
    wrong.catch(() => {});
    await Promise.race([look, wrong]);
  }
  await page.getByLabel("Lamports per unit").fill("150001");
  await page.getByLabel("Bounty escrow").fill("0.000010");
  assert(await button("Deploy and fund").isDisabled(), "excess pot");
  await page.getByLabel("Bounty escrow").fill("0.000009");
  await step("form filled", page);
  const from = checks && BigInt((await checks.ask("/state")).batches);
  await press("Deploy and fund", "0.008409056 SOL");
  await came(page.waitForURL(/#\/apps\/optimize\/[a-f0-9]{64}$/));
  const address = page.url().split("/").at(-1);
  await step("floor opened, funding proved and in a batch", page);
  if (recording) {
    assert.equal(actions[0].principal, 8_400_056);
    assert.equal(actions[0].bounty, 9000);
    row.lastUpgrade = { batch: String(batches), oldCost: "12", newCost: "3", paid: "9000", finder: word(7), nonce: "1", proofHash: word(10) };
    Object.assign(row, { nonce: "2", circuit: fixture.code(1), cost: "3", bounty: "0" });
    batches++;
    fixture.refresh();
    await page.evaluate(() => window.poll());
  } else {
    // Disconnect just the owner. The independent hunter has its own node
    // connection. A returning holder needs no intermediate witnesses.
    await page.context().setOffline(true);
    try {
      if (runHunter) await runFinder(address, node);
      const end = Date.now() + timeout;
      for (;;) {
        const current = (await getJson(node + "/state")).provenContracts.find(c => c.address === address);
        if (current?.lastUpgrade) break;
        if (Date.now() > end) throw new Error("Timed out waiting for the independent finder");
        await delay(1000);
      }
    } finally { await page.context().setOffline(false); }
  }
  await page.getByText("12 → 3 rows · 0.000009 SOL paid", { exact: true }).waitFor();
  await step("page shows the improvement", page);
  const now = async () => (recording ? state() : await getJson(node + "/state")).provenContracts.find(c => c.address === address);
  const improved = await now();
  if (finder) {
    assert.equal(improved.lastUpgrade.finder, finder);
    assert.notEqual(finder, improved.owner);
    assert.equal(BigInt(improved.lastUpgrade.batch), hunterBatch);
  }
  assert.equal(improved.lastUpgrade.paid, "9000");
  assert.match(improved.lastUpgrade.proofHash, /^[0-9a-f]{64}$/);
  assert.equal(improved.bounty, "0");
  assert.equal(improved.cost, "3");
  await press("Release with active circuit", "0.004200028 SOL");
  await came(page.locator(".go [data-is=done]").first().waitFor());
  assert.equal((await now()).released, "4200028");
  await step("released with the finder's circuit", page);
  if (recording) await page.reload();
  await page.getByLabel("Use the original circuit").check();
  await press("Release with original circuit", "0.004200028 SOL");
  await came(page.waitForFunction(() => document.querySelector("button[disabled]") && [...document.querySelectorAll(".go button")].some(b => b.disabled && b.textContent === "Release with original circuit")));
  await step("released with the first circuit", page);
  const final = await now();
  assert.equal(final.released, "8400056");
  assert.equal(final.principal, "0");
  assert.equal(final.lastUpgrade.proofHash, improved.lastUpgrade.proofHash);
  if (recording) assert.deepEqual(actions.map(r => [r.pay, r.first]), [[0, false], [4200028, false], [4200028, true]]);
  else {
    await waitForSettlement(node, (await getJson(node + "/state")).batches, timeout);
    if (checks) await payments(node, checks, address, improved.owner, from);
    await step("the last batch settled on L1", page);
    if (withdraw) {
      await payOnSolana(page, node, checks, improved.owner);
      await step("Solana paid the released principal", page);
    }
  }
  assert.deepEqual(errors, []);
  console.log(JSON.stringify({ mode: recording ? "recording" : "live", browser: browser.version(), address, released: final.released, old: "12", cost: final.cost, bounty: final.bounty, took }));
} finally {
  await browser.close();
  await server?.close();
}
