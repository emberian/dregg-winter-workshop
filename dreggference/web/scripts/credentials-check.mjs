// SPDX-License-Identifier: AGPL-3.0-or-later
// The page of credentials in Chromium against a node that runs, with an issuer of credentials and a gated pool in its configuration, and a faucet beside it.
// A visitor who is too young gets nowhere, and nothing is sent. One who is old enough votes once and is paid once a day, whatever the address, and trades a
// private note. What this script holds against the page is what the page sent: every request's body is read here.
//   npm run build:wasm && npm run build
//   NODE_PATH=~/tools/playwright/node_modules node scripts/credentials-check.mjs --node http://127.0.0.1:18902 [--dist DIR] [--shots DIR] [--bad COMMAND]
// --bad is a command that marks the note at the place in $PLACE bad, as `solana-squared credentials mark-bad` does.
import assert from "node:assert/strict";
import { watchChange } from "./kept-settlement.mjs";
import { readyNode, doneAgain, clickOutcome, openDialogs, optionalLine, refusals } from "./demo-checks.mjs";
import { execSync } from "node:child_process";
import { mkdir } from "node:fs/promises";
import { createRequire } from "node:module";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { preview } from "vite";

const { chromium } = createRequire(import.meta.url)("playwright");
const root = fileURLToPath(new URL("..", import.meta.url)), arg = n => process.argv.includes(n) ? process.argv[process.argv.indexOf(n) + 1] : undefined;
const requested = arg("--node"), dist = arg("--dist") ?? join(root, "dist"), shots = arg("--shots"), bad = arg("--bad");
if (!requested) throw new Error("Name the node with --node.");
const NODE = await readyNode("", requested);
if (shots) await mkdir(shots, { recursive: true });
const began = Date.now(), step = s => console.log(((Date.now() - began) / 1000).toFixed(1).padStart(6) + " s  " + s);
const ask = path => fetch(NODE + path).then(r => r.json()).then(v => { if (v.error) throw new Error(v.error); return v.ok; });
const ACTED = "This credential has already acted in this scope";

const desk = await ask("/credentials"), server = await preview({ root, configFile: join(root, "vite.config.ts"), logLevel: "error", build: { outDir: dist }, preview: { port: 0, strictPort: false } });
const SITE = "http://127.0.0.1:" + server.httpServer.address().port, browser = await chromium.launch();
try {
  const context = await browser.newContext({ viewport: { width: 1200, height: 1100 } }), page = await context.newPage(), errors = [], sent = [];
  await page.addInitScript(openDialogs);
  context.setDefaultTimeout(120_000);
  await context.addInitScript(n => localStorage.setItem("solana2/node", n), NODE);
  page.on("pageerror", e => errors.push(String(e)));
  // What a server refused is judged by what it said, at the end.
  page.on("console", m => { if (m.type() === "error" && !optionalLine(m) && !/status of 4\d\d/.test(m.text())) errors.push(m.text() + " " + m.location().url); });
  const denied = refusals(page);
  page.on("request", r => {
    if (r.method() !== "POST" || !r.url().startsWith(NODE + "/")) return;
    const path = new URL(r.url()).pathname.slice(new URL(NODE).pathname.replace(/\/$/, "").length);
    sent.push({ path, body: r.postData() ?? "" });
    if (path === "/swap") step("sent the private order to the selected node");
  });
  const press = (name, at = page) => at.getByRole("button", { name, exact: true }).click(), panel = name => page.getByRole("region", { name });
  const shot = async name => { if (shots) await page.screenshot({ path: join(shots, name + ".png"), fullPage: true }); };
  const text = l => l.innerText();
  const outcome = async (at, name, review) => {
    const from = Date.now(), button = at.getByRole("button", { name, exact: true });
    const result = clickOutcome(button, 120_000);
    if (review) {
      const dialog = page.locator("dialog main");
      const early = await Promise.race([result, dialog.waitFor()]);
      if (early) assert.equal(early.is, "failed", "a trade must be reviewed");
      else {
        const terms = await text(dialog);
        if (review === "refuse") {
          assert.match(terms, /in its bad one/);
          await press("Close", dialog);
        } else {
          assert.match(terms, /^Submit a shielded flow order/);
          assert.match(terms, /Gives at most\s+0\.1 SOL, of a shielded note/);
          await press("Approve", dialog);
          step("approved the gated order for at most 0.1 SOL");
        }
      }
    }
    return { ...await result, ms: Date.now() - from };
  };

  // On a one-time account network the header links to Accounts. Open
  // the wallet without requesting public funds before the credential claim.
  await page.goto(SITE + "/#/you/crossing");
  await press("Open a wallet", panel("Deposit or withdraw"));
  await page.getByRole("link", { name: "Your wallet", exact: true }).waitFor();
  await page.goto(SITE + "/#/apps");
  await page.locator('main a[href="#/apps/credentials"]').first().click();
  const enrollButton = page.getByRole("button", { name: "Get a test credential", exact: true });
  const unavailable = page.getByText("Enrollment, votes and claims require a credential proof on this network.", { exact: true });
  await enrollButton.or(unavailable).first().waitFor();
  assert.ok(await enrollButton.isVisible(), "this network cannot prove credential changes");
  await shot("1-none");

  // --- Too young ---
  const own = panel("Your credential"), venue = panel("What a venue would get");
  const enroll = async (age, region) => {
    await own.getByLabel("Age").fill(age); await own.getByLabel("Region, by its ISO number").fill(region);
    const enrolled = await watchChange(NODE, "credentials");
    await press("Get a test credential", own);
    await own.getByText("Get another test credential").waitFor();
    await enrolled();
    const body = JSON.parse(sent.findLast(r => r.path === "/credentials/enroll").body);
    assert.deepEqual(Object.keys(body).sort(), ["attrs", "hold"], "the issuer gets no blinding factor");
    return body;
  };
  const child = await enroll("17", "756");
  await venue.getByText(/the venue asks for age from 18 to 150/i).waitFor();
  await press("The poll", own);
  const before = sent.length, poll = panel("A poll, one vote for each credential");
  const refused = await outcome(poll.locator("li").first(), "Vote for this");
  assert.match(refused.text, /The venue asks for age from 18 to 150, and this credential has another/);
  assert.deepEqual(sent.slice(before).map(r => r.path).filter(p => p.startsWith("/credentials")), [], "nothing was sent");
  await shot("2-too-young");
  step("a credential of 17 years proves nothing at the poll, and the node is not asked");

  // --- Old enough ---
  await press("The faucet", own);
  await press("Get another test credential", own);
  const adult = await enroll("34", "756"), at = async name => Object.fromEntries(await venue.locator("dl.facts").first().evaluate(d => { const t = [...d.children].map(c => c.textContent); return t.flatMap((x, i) => i % 2 ? [] : [[x, t[i + 1]]]); }).then(l => { assert(l.length, name); return l; }));
  await own.getByText(adult.attrs[5]).waitFor();
  await venue.getByText("proved to be from 18 to 150, and not shown").waitFor();
  const faucetGets = await at("the faucet");
  assert.deepEqual([faucetGets.Region, faucetGets.Person, faucetGets.Accredited, faucetGets["Serial number"]], ["stays on this device", "shown as it is: yes", "stays on this device", "stays on this device"]);
  if (desk.venues.pool) {
    await press("The gated pool", own);
    await venue.getByText("shown as it is: 756 (ISO 3166-1)").waitFor();
    step("the pool would see the region too, and the page says so");
  }
  await shot("3-what-a-venue-gets");

  /** What was handed in has nothing of the credential but what the venue asked for. */
  const clean = body => {
    const words = [adult.attrs[5], adult.attrs[4]].map(n => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(n)); return b.toString("hex"); });
    for (const [what, secret] of [["the serial number", words[0]], ["what the issuer has", adult.hold], ["the serial number", adult.attrs[5]]]) assert(!body.includes(secret), what + " left the device");
    assert(!body.includes(child.hold));
  };
  const last = path => JSON.parse(sent.findLast(r => r.path === path).body);

  // --- One vote ---
  await press("The poll", own);
  const voted = await watchChange(NODE, "credentials");
  const first = await outcome(poll.locator("li").first(), "Vote for this");
  assert.equal(first.is, "done", first.text);
  await voted();
  const ballot = last("/credentials/vote");
  assert.deepEqual(Object.keys(ballot).sort(), ["admission", "choice", "poll"]);
  clean(JSON.stringify(ballot));
  const left = panel("What left this device");
  await left.getByText("Hidden, proved within 18 to 150").waitFor();
  await left.locator("summary").click();
  await left.getByText(`The parts add up to ${(ballot.admission.length / 2).toLocaleString("en-US")} bytes`).waitFor();
  await shot("4-voted");
  const second = await outcome(poll.locator("li").nth(1), "Vote for this");
  assert.deepEqual([second.is, second.text.includes(ACTED)], ["failed", true], second.text);
  assert.equal(last("/credentials/vote").choice, "1", "the second was a proof for the other option");
  assert.deepEqual((await ask("/credentials")).poll.acted, desk.poll.acted + 1);
  step(`one vote, proved and counted in ${first.ms} ms, and the second is refused: ` + second.text);

  // --- One payment a day, whatever the address ---
  if (desk.faucet.lamports !== null) {
    await press("The faucet", own);
    const faucet = panel("The faucet, once a day for each credential");
    const claimed = await watchChange(NODE, "credentials");
    const paid = await outcome(faucet, "Claim for my account");
    assert.equal(paid.is, "done", paid.text);
    await claimed();
    const mine = last("/credentials/claim"), again = await outcome(faucet, "Claim again for a new address"), other = last("/credentials/claim");
    assert.deepEqual([again.is, again.text.includes(ACTED)], ["failed", true], again.text);
    assert(mine.to !== other.to && mine.admission !== other.admission);
    clean(JSON.stringify([mine, other]));
    await shot("5-claimed");
    step("paid once: a second claim for another address, by another proof, is refused: " + again.text);
  } else step("NOT CHECKED: this network's faucet pays no claims");

  // --- The gated pool ---
  if (desk.venues.pool) {
    await page.goto(SITE + "/#/you/notes");
    const notes = panel("Manage private notes");
    // On a proof network the grant is public SOL. Fund the order from
    // that payment, keeping enough for fees and a change note.
    await press("Add SOL", notes);
    await notes.getByLabel("Amount", { exact: true }).fill("0.15");
    const got = await clickOutcome(notes.getByRole("button", { name: "Add to your private balance", exact: true }), 120_000);
    assert.equal(got.is, "done", got.text);
    await page.locator("ul.notes > li:not([data-spent]) strong").filter({ hasText: /^0\.15 SOL$/ }).waitFor();
    step("funded a 0.15 SOL private note from the public grant");
    await page.goto(SITE + "/#/apps/credentials");
    await press("The gated pool", own);
    const pool = panel("The gated pool");
    if ((await ask("/state")).of.exit?.legs) {
      const keeper = pool.getByLabel("Let a keeper collect for me");
      assert.equal(await keeper.isChecked(), false, "collection by a keeper must be an explicit choice");
      await keeper.check();
    }
    const traded = await outcome(pool, "Trade a private note", "approve");
    assert.equal(traded.is, "done", traded.text);
    const swap = last("/swap");
    assert(swap.admission.length > ballot.admission.length, "with the note's proofs");
    clean(JSON.stringify(swap));
    // The wallet's notes by what the ledger publishes: none of their commitments is in what was handed in, beside the notes that the trade makes.
    const leaves = (await ask("/credentials/sets")).clean.map(c => c[1]), old = leaves.filter(l => swap.admission.includes(l) || swap.spend.slice(384).includes(l));
    assert.deepEqual(old, [], "no note of the ledger is named");
    await left.getByText("756 (ISO 3166-1)").waitFor();
    if (!await left.locator("details[open]").count()) await left.locator("summary").click();
    await left.getByText(`The parts add up to ${(swap.admission.length / 2).toLocaleString("en-US")} bytes`).waitFor();
    await shot("6-traded");
    step(`a private note traded behind the door, from the press to the answer in ${traded.ms} ms with an admission of ${swap.admission.length / 2} bytes: ` + traded.text.slice(0, 120));
    if (bad) {
      const all = (await ask("/credentials/sets")).clean;
      for (const [place] of all) execSync(bad, { env: { ...process.env, PLACE: place }, stdio: "inherit" });
      const count = sent.filter(r => r.path === "/swap" || r.path === "/swap/keeper").length, none = await outcome(pool, "Trade a private note", "refuse");
      assert.equal(none.is, "failed"); assert.match(none.text, /in its bad one/);
      assert.equal(sent.filter(r => r.path === "/swap" || r.path === "/swap/keeper").length, count, "nothing was sent");
      step("with every note marked bad the wallet proves nothing: " + none.text);
    } else step("NOT CHECKED: a bad note (--bad)");
  } else step("NOT CHECKED: this network has no gated pool");
  assert.deepEqual(denied.filter(r => !doneAgain(r) && !(/\/credentials\/(vote|claim) /.test(r) && r.includes(ACTED))), [], "refused for another reason than a second use");
  assert.deepEqual(errors, []);
  console.log("ok");
} finally { await browser.close(); await new Promise(r => server.httpServer.close(r)); }
