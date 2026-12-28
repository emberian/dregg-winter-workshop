// SPDX-License-Identifier: AGPL-3.0-or-later
// The test of what a visitor meets. One browser with nothing in it goes from the first page through everything that the overview offers, and then buys a name. A second one arrives at that moment:
// a name is the longest proof there is, and nobody else may wait for it. Last, the first makes the bounty's treasury cheaper: a fold that pays less is refused with the reason, and one that
// pays the same is paid. Each act is timed from the press of its button to what it is for, and set beside the mark of 5 s.
//   node scripts/visitor.mjs --site http://localhost:4393 [--report FILE.json] [--shots DIR] [--limit SECONDS]
// A gate runs it on a network of its own (`scripts/gates.d`, by `browser-gate.sh`), and a deployment against the network that it has staged. It ends by itself. Green: every act came to its end.
// Red: the first that did not, by name, with what the page said. Slow is told and is not red, up to --limit (60): a shared machine is no clock.
import assert from "node:assert/strict";
import { mkdirSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { visitDeposit } from "./first-visit-funding.mjs";
import { getJson, openDialogs, optionalLine, waitForSettlement } from "./demo-checks.mjs";

const { chromium } = process.env.PLAYWRIGHT ? await import(pathToFileURL(process.env.PLAYWRIGHT).href) : createRequire(import.meta.url)("playwright");
const arg = n => process.argv.includes(n) ? process.argv[process.argv.indexOf(n) + 1] : undefined;
const SITE = (arg("--site") ?? process.env.DEMO_SITE)?.replace(/\/+$/, ""), shots = arg("--shots"), LIMIT = Number(arg("--limit") ?? 60), MARK = 5;
/** For what waits until Solana has checked a proof. A name's took four minutes on a quiet machine (2026-12-28). */
const SETTLES = 1_200;
assert.ok(SITE, "Name the site with --site.");
if (shots) mkdirSync(shots, { recursive: true });
const NODE = SITE + "/node", net = await getJson(NODE + "/network"), status = await getJson(NODE + "/status");
assert.ok(net.settledBy === "proof" && net.oneTime && net.notes, "a visitor's network is settled by proof, with one-time keys and private notes");
const asksSolana = async who => (await getJson(net.rpc, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "getBalance", params: [who, { commitment: "confirmed" }] }) })).value;
/** A Solana of this machine answers every look. A public one is asked once a second, for it soon refuses whoever asks more often. */
const near = /^http:\/\/(127\.0\.0\.1|localhost)[:/]/.test(net.rpc + "/"), looked = new Map();
const lamports = async who => {
  if (near) return await asksSolana(who);
  const last = looked.get(who);
  if (last && Date.now() - last.at < 1_000) return last.has;
  const has = await asksSolana(who).catch(e => { if (last && /429|Too many/i.test(e.message)) return last.has; throw e; });
  looked.set(who, { at: Date.now(), has });
  return has;
};
const browser = await chromium.launch(), acts = [], people = [];
const report = more => { const r = { site: SITE, commit: status.build, mark: MARK, acts, ...more }; if (arg("--report")) writeFileSync(arg("--report"), JSON.stringify(r, null, 1) + "\n"); return r; };

async function person(who) {
  const context = await browser.newContext({ viewport: { width: 1280, height: 900 } }), page = await context.newPage(), errors = [];
  context.setDefaultTimeout(30_000);
  await context.addInitScript(openDialogs);
  page.on("pageerror", e => errors.push(String(e)));
  page.on("console", m => { if (m.type() === "error" && !optionalLine(m) && !/status of (400|429|503)/.test(m.text())) errors.push(m.text()); });
  const main = page.locator("main").first(), button = name => page.getByRole("button", { name, exact: true });
  /** What `look` finds once it is there, within `most` seconds. The page's own word of a failure ends the wait. */
  const until = async (what, look, most = LIMIT) => {
    for (const end = Date.now() + 1_000 * most; Date.now() < end; await page.waitForTimeout(50)) {
      const x = await look();
      if (x) return x;
      const failed = page.locator("main .outcome[data-is=failed]:not(:empty)");
      if (await failed.count()) throw new Error(`${what}: the page says: ${await failed.first().innerText()}`);
    }
    throw new Error(`${what}: not within ${most} s`);
  };
  const p = { who, page, errors, main, button, until, go: hash => page.goto(SITE + "/#/" + hash) };
  people.push(p);
  return p;
}

let pressed = 0;
/** The act begins, once its button is there. */
const press = async at => { await at.waitFor(); pressed = Date.now(); await at.click(); };
/** `does` ends when the visitor has what the act is for, and says what that is. `settles`: that is a matter of Solana's, which the mark is not of. */
async function act(name, p, does, { settles = false } = {}) {
  pressed = Date.now();
  try {
    const came = await does(p), seconds = Number(((Date.now() - pressed) / 1000).toFixed(1));
    acts.push({ name, who: p.who, seconds, ...(settles ? { settles } : { slow: seconds > MARK }), came });
    console.log(`${String(seconds).padStart(6)} s  ${settles ? "      " : seconds > MARK ? "SLOW  " : "ok    "}${name}: ${came}`);
    if (shots) await p.page.screenshot({ path: join(shots, `${acts.length}-${name.toLowerCase().replaceAll(/[^a-z]+/g, "-")}.png`), fullPage: true });
  } catch (e) {
    acts.push({ name, who: p.who, seconds: Number(((Date.now() - pressed) / 1000).toFixed(1)), failed: String(e.message).split("\n")[0] });
    if (shots) await p.page.screenshot({ path: join(shots, "failed.png"), fullPage: true }).catch(() => undefined);
    e.message = `RED at "${name}" (${p.who}): ${e.message}\n--- the page, at ${p.page.url().replace(SITE, "")}: ${(await p.main.innerText().catch(() => "")).replace(/\s*\n\s*/g, " | ").slice(0, 900)}`;
    throw e;
  }
}

/** What each may do that the overview leads to. */
const opens = async p => {
  await press(p.button("Open an account here"));
  const balance = () => p.page.locator("p.balance").first().innerText().catch(() => "");
  await p.until("the account has SOL", async () => /[1-9]/.test(await balance()));
  return await balance();
};
const notes = async p => {
  const show = p.page.getByRole("button", { name: /^Show my notes/ });
  if (await show.isVisible().catch(() => false)) await show.click();
  const m = (await p.main.innerText()).replaceAll(",", "").match(/Private balance\s+([\d.]+)\s*SOL(?:\s*\+?\s*([\d.]+)\s*tUSD)?/);
  return m && { sol: Number(m[1]), token: Number(m[2] ?? 0) };
};
const one = await person("the visitor"), handle = "visit" + Date.now().toString(36);
let solana, held;
const OVERVIEW = [
  ["Open an account", async p => {
    const came = await opens(p);
    solana = await p.page.getByRole("heading", { name: "On Solana", exact: true }).locator("xpath=following-sibling::dl[1]").locator("button[title]").first().getAttribute("title");
    return came;
  }],
  ["Deposit from Solana", p => visitDeposit({ page: p.page, site: SITE, net, address: solana, lamports, until: p.until, pressed: () => { pressed = Date.now(); } })],
  ["Make a private note", async p => {
    await p.page.getByLabel("Amount").first().fill("0.05");
    await press(p.button("Add to your private balance"));
    held = await p.until("the private balance has it", async () => { const x = await notes(p); return x && x.sol > 0 && x; });
    return `${held.sol} SOL`;
  }],
  ["Swap privately", async p => {
    await p.page.getByLabel("Give").first().fill("0.02");
    // A vault that cannot let the wallet settle by itself says so, and asks the visitor to let somebody else.
    if ((await getJson(NODE + "/state")).of.exit?.legs) await p.page.getByLabel("Let a keeper collect for me").check();
    const lone = p.page.getByRole("group", { name: "When to trade" }).getByRole("button", { name: "Trade now", exact: true });
    if (await lone.isVisible()) await lone.click();
    const swap = p.page.locator("main .go button", { hasText: /^Swap$/ });
    await p.until("a price", () => swap.isEnabled().catch(() => false));
    await press(swap);
    await p.button("Approve").click();
    const outcome = p.page.locator("main .outcome[data-is=done]:not(:empty)"), said = await p.until("the page says what the order bought", async () => await outcome.count() && await outcome.first().innerText());
    assert.match(said, /^You got [\d.,]+ tUSD\./, "what the page says of an order that was paid");
    const spent = Date.now();
    await p.go("you/notes");
    const now = await p.until("what was bought is in the private balance", async () => { const x = await notes(p); return x && x.token > held.token && x; });
    pressed += Date.now() - spent;
    assert.ok(now.sol < held.sol && now.sol >= held.sol - 0.0201, `the swap took no more than was offered: ${JSON.stringify({ held, now })}`);
    return `${(held.sol - now.sol).toFixed(4)} SOL for ${(now.token - held.token).toFixed(2)} tUSD`;
  }],
  ["Withdraw to Solana", async p => {
    const had = await lamports(solana);
    await p.button("Withdraw").first().click();
    await p.page.getByLabel("Amount").first().fill("0.03");
    await p.page.getByLabel("Solana address").first().fill(solana);
    await press(p.page.locator("main .go button", { hasText: "Withdraw" }).first());
    await p.until("Solana paid it out", async () => await lamports(solana) >= had + 29_000_000, SETTLES);
    return "0.03 SOL";
  }, { settles: true }],
  // Last: what Solana pays waits for the batches before it, and this one has the longest proof.
  ["Take a name", async p => {
    const form = p.page.getByRole("region", { name: "Take a name", exact: true }), register = form.getByRole("button", { name: "Register @" + handle, exact: true });
    await form.locator("input:not([type=checkbox])").first().fill(handle);
    await p.until("the page can register @" + handle, () => register.isEnabled());
    await press(register);
    await p.until("the name is the visitor's", () => p.page.getByRole("region", { name: "Your name", exact: true }).getByText("@" + handle, { exact: true }).isVisible());
    return "@" + handle;
  }],
];
/** The bounty that a network begins with: the treasury's page refuses a fold that pays half, and pays for one that pays the same. */
const beats = async p => {
  const open = (await getJson(NODE + "/state")).provenContracts?.find(c => c.treasury && BigInt(c.bounty) > 0n);
  assert.ok(open, "the network has a treasury with a bounty");
  const offer = title => p.page.getByRole("region", { name: "Try it", exact: true }).locator("li").filter({ has: p.page.getByRole("heading", { name: title, exact: true }) });
  /** Press `button` of the offer `title` on a fresh page of the treasury, and what came of it: a refusal is an answer here, which `until` would take for the end. */
  const send = async (title, button, most) => {
    await p.go("you");
    await p.go("apps/optimize/" + open.address);
    const it = offer(title), out = it.locator(".outcome");
    await press(it.getByRole("button", { name: button, exact: true }));
    for (const end = Date.now() + 1_000 * most; ; await p.page.waitForTimeout(100)) {
      const is = await out.getAttribute("data-is");
      if (is === "done" || is === "failed") return { is, text: await out.innerText() };
      if (Date.now() > end) throw new Error(`${title}: the page said nothing within ${most} s`);
    }
  };
  const refused = await send("A mistake that is easy to miss", "Send it anyway", LIMIT);
  assert.equal(refused.is, "failed", "the fold that pays half was taken");
  assert.match(refused.text, /Lean's kernel takes no proof that the two circuits make the same payments/);
  // The faucet draws on the same treasury for the coins of each visitor: if that moved it while the node proved, the page says so, and the visitor asks again.
  let paid = await send("A cheaper circuit", "Send it to the network", SETTLES);
  if (paid.is === "failed" && /changed/.test(paid.text)) paid = await send("A cheaper circuit", "Send it to the network", SETTLES);
  assert.equal(paid.is, "done", "the cheaper fold: " + paid.text);
  assert.match(paid.text, /The treasury paid [\d.]+ SOL into your account/);
  assert.equal((await getJson(NODE + "/state")).provenContracts.find(c => c.address === open.address).rows, "1");
  return "refused the fold that pays half; " + paid.text.split(". ")[1];
};
const finds = async p => {
  const lookup = p.page.getByRole("region", { name: "Look somebody up", exact: true });
  await p.go("apps/names");
  await lookup.locator("input:not([type=checkbox])").first().fill("@" + handle);
  await press(lookup.getByRole("button", { name: "Look it up", exact: true }));
  await p.until("the address of @" + handle, () => lookup.locator(".somebody").filter({ has: p.page.getByText("@" + handle, { exact: true }) }).locator(`button[title="${solana}"]`).isVisible());
  return "@" + handle + " is " + solana.slice(0, 6) + "…";
};

try {
  const walk = one.page.getByRole("region", { name: "Six steps through the network" });
  await one.go("");
  await walk.waitFor();
  const offers = async () => (await walk.locator("li b").allInnerTexts()).map(x => x.trim()).sort(), all = OVERVIEW.map(([name]) => name).sort(), came = Date.now();
  // Names are there once Solana has the directory's own first batch.
  await one.until("the overview offers names", async () => (await offers()).includes("Take a name"), SETTLES);
  console.log(`${((Date.now() - came) / 1000).toFixed(1).padStart(6)} s        the network offers everything`);
  assert.deepEqual(await offers(), all, "the overview leads to each act of this test, and to no other");
  for (const [name, does, how] of OVERVIEW) {
    await one.go("");
    await walk.getByRole("link", { name: new RegExp("^" + name) }).click();
    await act(name, one, does, how);
  }
  const bought = pressed, batches = BigInt((await getJson(NODE + "/state")).batches), two = await person("a second visitor");
  await two.go("you");
  await act("Open an account while a name is being proved", two, opens);
  await act("Look the new name up", two, finds);
  await act("Look it up again", two, finds);
  await one.go("");
  await one.until("the overview shows every step as done", async () => await walk.locator('li[data-is="done"]').count() === all.length);
  await act("Solana has the proof of the name", one, async () => { pressed = bought; await waitForSettlement(NODE, batches, 1_000 * SETTLES); return "batch " + (batches - 1n); }, { settles: true });
  await act("Make the bounty's treasury cheaper", one, beats, { settles: true });
  for (const p of people) assert.deepEqual(p.errors, [], p.who + ": the page said this on the console");
  const slow = acts.filter(a => a.slow).map(a => a.name);
  report({ green: true });
  console.log(`GREEN: ${acts.length} acts of two visitors. ${slow.length ? `Over the mark of ${MARK} s: ${slow.join("; ")}.` : `Each within the mark of ${MARK} s.`}`);
} catch (e) {
  report({ green: false });
  console.error(e.message);
  process.exitCode = 1;
} finally { await browser.close(); }
