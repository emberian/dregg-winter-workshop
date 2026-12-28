// SPDX-License-Identifier: AGPL-3.0-or-later
// A visitor deploys a Solana program from the page and reads it back, in Chromium, on a network with a custody vault, which settles by proof. It starts such a network itself as
//   DEMO_ONLY=solana_programs node --test scripts/demo-journeys.test.mjs
// with the environment of docs/guide/localnet.md, "Bring an SPL token in and take it out". On one that runs, with a faucet that pays more than the program's price:
//   PLAYWRIGHT=~/tools/playwright/node_modules/playwright/index.mjs node scripts/solana-programs-check.mjs http://127.0.0.1:8080 PROGRAM.so [directory for screenshots]
// Where the network's proof takes calls, the program is crossing_counter.so and the visitor counts with it. Where it does not, the page has to say so before anything is paid.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync, mkdtempSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { base58 } from "../wallet-ext/src/wire.ts";
import { programPrice } from "../wallet-ext/src/programs.ts";
import { getJson, openDialogs, optionalLine, refusals, waitForSettlement } from "./demo-checks.mjs";
const { chromium } = await import(process.env.PLAYWRIGHT ?? "playwright");

const [at, so, shots] = process.argv.slice(2);
if (!at || !so) throw new Error("Name the address of the app, and a program's file.");
const elf = readFileSync(so), T = Number(process.env.DEMO_PATIENCE_MS ?? 1_200_000), node = at.replace(/\/+$/, "") + "/node", before = await getJson(node + "/solana/programs");
assert.equal(before.runs, true, "the ledger has to run programs"); assert.equal((await getJson(node + "/status")).settled_by, "proof");
const browser = await chromium.launch(), page = await browser.newPage({ viewport: { width: 1280, height: 900 } }), errors = refusals(page), begun = Date.now();
page.on("pageerror", e => errors.push(String(e)));
page.on("console", m => { if (m.type() === "error" && !optionalLine(m) && !/WebSocket|status of 400/.test(m.text())) errors.push(m.text()); });
const say = what => console.log(((Date.now() - begun) / 1000).toFixed(1).padStart(6) + " s  " + what);
const press = (p, name) => p.getByRole("button", { name, exact: true }).click(), panel = title => page.getByRole("region", { name: title, exact: true });
const shot = async name => { if (shots) await page.screenshot({ path: join(shots, name + ".png"), fullPage: true }); };

await page.addInitScript(openDialogs);
/** Wait for `done`. The wallet may ask in its own dialog first, which has to say `terms`, and is answered as the visitor does. */
const approved = async (terms, done, trouble) => {
  const dialog = page.locator("dialog main"), approve = page.getByRole("button", { name: "Approve", exact: true });
  for (const end = Date.now() + T; Date.now() < end; await page.waitForTimeout(250)) {
    if (await done.isVisible()) return;
    if (await trouble.isVisible()) throw new Error("The page said: " + await trouble.innerText());
    if (await approve.isVisible()) { assert.match(await dialog.innerText(), terms); await shot("approve"); await approve.click(); await approve.waitFor({ state: "hidden" }); say("the wallet asked, and the visitor approved"); }
  }
  throw new Error("The page still shows: " + (await page.locator("main").innerText()).replace(/\s*\n\s*/g, " | ").slice(0, 2500));
};

try {
  await page.goto(at + "/#/you/pay");
  await press(page, "Open an account"); await press(page, "Open an account here");
  await page.locator(".balance").filter({ hasText: /[1-9]/ }).waitFor({ timeout: T });
  say("the visitor has an account and test SOL");

  await page.goto(at + "/#/apps");
  await page.getByRole("link", { name: "Solana programs", exact: true }).click();
  const deploy = panel("Deploy a program"), file = deploy.getByLabel("Program file");
  // A file that no loader takes is refused by its reason, and nothing can be signed.
  const bad = join(mkdtempSync(join(tmpdir(), "solana-programs-")), "bad.so"), version4 = Buffer.from(elf);
  version4.writeUInt32LE(4, 48); writeFileSync(bad, version4);
  await file.setInputFiles(bad);
  await deploy.getByRole("alert").filter({ hasText: "sBPF" }).waitFor({ timeout: 60_000 });
  assert.equal(await deploy.getByRole("button", { name: /^Deploy for/ }).count(), 0);
  errors.splice(0, errors.length, ...errors.filter(e => !/\/solana\/programs\/check 400/.test(e)));
  say("a file of sBPF version 4 is refused");

  await file.setInputFiles(so);
  await deploy.getByText(createHash("sha256").update(elf).digest("hex").slice(0, 6)).first().waitFor({ timeout: 60_000 });
  const terms = await deploy.innerText();
  assert.match(terms, /Nobody can change a program/); assert.match(terms, /If the vault of this network ever freezes/);
  if (!before.calls) { assert.match(terms, /Nobody can call a program on this network yet/); assert.match(await page.locator("main").innerText(), /does not take calls of programs yet/); }
  await shot("terms");
  await deploy.getByRole("button", { name: /^Deploy for/ }).click();
  await approved(new RegExp(String(Number(programPrice(elf.length)) / 1e9).replace(".", "\\.")), deploy.getByText("The program is in the ledger"), deploy.locator("[role=alert], .outcome[data-is=failed]").first());
  say("deployed");
  const all = await getJson(node + "/solana/programs"), made = all.programs.find(p => !before.programs.some(q => q.address_hex === p.address_hex));
  assert.ok(made, "the node has the program"); assert.equal(made.bytes, elf.length);
  const one = await getJson(node + "/solana/programs/" + made.address_hex);
  assert.ok(Buffer.from(one.elf_hex, "hex").equals(elf), "and its file");
  await waitForSettlement(node, (await getJson(node + "/state")).batches, T);
  say(`Solana has settled the batch; it cost ${programPrice(elf.length)} lamports`);

  await deploy.getByRole("link", { name: /^(Call it|See it)$/ }).click();
  const is = panel("What it is");
  await is.waitFor(); await shot("program");
  const call = panel("Call it");
  if (all.calls) {
    const derive = panel("An address of the program");
    await derive.getByLabel("Seeds").fill('"counter"\npayer'); await press(derive, "Find the address");
    await derive.getByText(/^Bump /).waitFor();
    const counter = await derive.locator("[title], .copy").last().getAttribute("title");
    await call.getByLabel("Accounts").fill(`${counter}:w\npayer:ws\nsystem`); await call.getByLabel("Data").fill("0405");
    await press(call, "Sign and call"); await call.getByText(/^It ran in/).waitFor({ timeout: T });
    const read = panel("Read an account");
    await read.getByLabel("Address").fill(counter); await press(read, "Read it");
    await read.getByText(/0500000000000000$/).waitFor(); await read.getByText(base58(made.address_hex).slice(0, 6)).first().waitFor();
    say("called, and its account says 5");
  } else {
    await call.getByText("does not take calls of programs yet").waitFor();
    assert.equal(await page.getByRole("button", { name: /Sign and call|Pay in/ }).count(), 0, "nothing is asked for a call that nobody can make");
    say("the page says that nobody can call it yet, and asks for nothing");
  }
  await page.setViewportSize({ width: 390, height: 844 });
  const wide = await page.evaluate(() => document.documentElement.scrollWidth - innerWidth);
  if (wide > 0) throw new Error(`The page is ${wide} pixels wider than a phone.`);
  await shot("phone");
  if (errors.length) throw new Error("The page said: " + errors.join("\n"));
  say("done");
} finally { await browser.close(); }
