// SPDX-License-Identifier: AGPL-3.0-or-later
// What strangers do with a site whose network Solana checks by proof, against the site as it is served, in Chromium or the browser that is named:
//   ana   has a Solana wallet. She opens an account with its signature, withdraws to it, is paid out, and adds SOL from it. In another browser the
//         same wallet opens the same account.
//   dora  has no wallet. She opens an account all the same, sends ben a link, and withdraws to cleo's address.
//   ben   has nothing. He opens the link on a phone and has the SOL; he leaves and comes back by his recovery code, and asks to be paid.
//   cleo  has a Solana wallet and no account here. She pays what ben asks for.
//   eva   has a phone with a passkey authenticator, simulated by DevTools. She takes a link of dora's into an account that her passkey opens, comes back to it after a
//         reload and after signing out, and nothing that her browser keeps opens it.
// Each part runs beside the others. What the page says is held against the node and Solana's RPC. The Solana wallet is a stand-in made here that speaks the Wallet Standard as Phantom does.
//   NODE_PATH=~/tools/playwright/node_modules node scripts/journey-check.mjs --site https://HOST [--shots DIR] [--minutes 40] [--browser webkit|firefox]
// HOST is a name: a passkey is of a domain, and none is made for a numeric address (localhost will do).
// Only Chromium lets a script simulate a passkey authenticator, so in the others eva leaves the link that dora made for her.
import assert from "node:assert/strict";
import { waitForProof } from "./kept-settlement.mjs";
import { optionalLine, optionalLook, readyNode } from "./demo-checks.mjs";
import { createPrivateKey, generateKeyPairSync, sign } from "node:crypto";
import { mkdir } from "node:fs/promises";
import { createRequire } from "node:module";

const playwright = createRequire(import.meta.url)("playwright");
const arg = n => process.argv.includes(n) ? process.argv[process.argv.indexOf(n) + 1] : undefined;
const BROWSER = arg("--browser") ?? "chromium", SITE = arg("--site")?.replace(/\/$/, ""), shots = arg("--shots"), PATIENCE = Number(arg("--minutes") ?? 40) * 60_000;
if (!SITE) throw new Error("Name the site with --site.");
const node = await readyNode(SITE, undefined, PATIENCE);
if (shots) await mkdir(shots, { recursive: true });
const began = Date.now(), step = s => console.log(((Date.now() - began) / 1000).toFixed(1).padStart(7) + " s  " + s);
const until = async (what, f, within = Math.min(PATIENCE, 90_000), every = 250) => { for (const end = Date.now() + within; Date.now() < end; await new Promise(r => setTimeout(r, every))) { const x = await f(); if (x) return x; } throw new Error(what + ": not in " + within / 1000 + " s"); };
const answer = async r => { const v = await r.json(); if (v.error) throw new Error(typeof v.error === "string" ? v.error : v.error.message); return v.ok ?? v.result; };
const ask = path => fetch(SITE + "/node" + path).then(answer);
const network = await ask("/network");
assert.equal(network.oneTime, true, "a network that Solana checks by proof");
const rpc = async (method, ...params) => { for (let i = 0; ; i++) try { return await fetch(network.rpc, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) }).then(answer); } catch (e) { if (i === 7) throw e; await new Promise(r => setTimeout(r, 1000 * 2 ** Math.min(i, 4))); } };
const balance = async a => BigInt((await rpc("getBalance", a, { commitment: "confirmed" })).value);
const DIGITS = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
const base58 = b => { let n = BigInt("0x" + b.toString("hex")), s = ""; for (; n; n /= 58n) s = DIGITS[Number(n % 58n)] + s; return "1".repeat(b.findIndex(x => x) < 0 ? b.length : b.findIndex(x => x)) + s; };

/** A key of a Solana wallet, which stays out of the page: the page gets signatures. */
function solanaKey(seed) {
  const k = seed ? createPrivateKey({ key: Buffer.concat([Buffer.from("302e020100300506032b657004220420", "hex"), seed]), format: "der", type: "pkcs8" }) : generateKeyPairSync("ed25519").privateKey;
  const publicKey = Buffer.from(k.export({ format: "jwk" }).x, "base64url");
  return { publicKey, address: base58(publicKey), sign: m => sign(null, m, k) };
}
/** Runs in the page before its own scripts: a wallet that announces itself by the Wallet Standard. */
function announce({ address, publicKey }) {
  const bytes = h => Uint8Array.from(h.match(/../g), x => parseInt(x, 16)), hex = b => Array.from(b, x => x.toString(16).padStart(2, "0")).join("");
  const account = Object.freeze({ address, publicKey: bytes(publicKey), chains: ["solana:mainnet", "solana:devnet"], features: ["solana:signTransaction", "solana:signMessage"] });
  let accounts = [];
  const wallet = Object.freeze({ version: "1.0.0", name: "Stand-in", icon: "data:image/svg+xml;base64," + btoa('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 8 8"><rect width="8" height="8" fill="#5b6ee1"/></svg>'), chains: ["solana:mainnet", "solana:devnet"], get accounts() { return accounts; }, features: {
    "standard:connect": { version: "1.0.0", connect: async i => { if (!i?.silent || localStorage.getItem("stand-in")) { accounts = [account]; localStorage.setItem("stand-in", "1"); } return { accounts }; } },
    "standard:events": { version: "1.0.0", on: () => () => {} },
    "solana:signMessage": { version: "1.1.0", signMessage: async (...all) => Promise.all(all.map(async i => ({ signedMessage: i.message, signature: bytes(await window.standInSigns(hex(i.message), "text")) }))) },
    "solana:signTransaction": { version: "1.0.0", supportedTransactionVersions: ["legacy", 0], signTransaction: async (...all) => Promise.all(all.map(async i => {
      if (i.chain !== "solana:devnet") throw new Error("not for Devnet");
      const t = new Uint8Array(i.transaction); t.set(bytes(await window.standInSigns(hex(t.subarray(65)), "transaction")), 1); return { signedTransaction: t }; })) } } });
  const register = api => api.register(wallet);
  addEventListener("wallet-standard:app-ready", e => register(e.detail));
  dispatchEvent(new CustomEvent("wallet-standard:register-wallet", { detail: register }));
}

const browser = await playwright[BROWSER].launch(), errors = [], refused = [];
async function person(who, at, key, phone = false) {
  const context = await browser.newContext({ viewport: phone ? { width: 390, height: 820 } : { width: 1280, height: 800 } });
  context.setDefaultTimeout(Math.min(PATIENCE, 60_000));
  const signed = [];
  if (key) {
    await context.exposeFunction("standInSigns", (hex, what) => { signed.push(what); return key.sign(Buffer.from(hex, "hex")).toString("hex"); });
    await context.addInitScript(announce, { address: key.address, publicKey: key.publicKey.toString("hex") });
  }
  await context.addInitScript(() => { if (navigator.clipboard) navigator.clipboard.writeText = async t => { window.copied = t; }; });
  const page = await context.newPage();
  page.on("console", m => {
    if ((m.type() === "error" || m.type() === "warning") && !optionalLine(m)) errors.push(who + ": " + m.text());
  });
  page.on("response", async r => { if (r.status() >= 400 && !(r.status() === 404 && optionalLook(r.url())) && r.status() !== 429 && r.url().startsWith(SITE)) refused.push({ who, what: `${r.request().method()} ${new URL(r.url()).pathname} ${r.status()}`, said: (await r.text().catch(() => "")).slice(0, 300) }); });
  page.on("pageerror", e => errors.push(who + ": " + e));
  const press = (name, in_ = page) => in_.getByRole("button", { name, exact: true }).first().click();
  const shot = async name => { if (shots) await page.screenshot({ path: `${shots}/${who}-${name}.png`, fullPage: true }); };
  // What the page shows of it: in the browser's store the list is sealed.
  const activity = () => page.locator("ul.activity > li").evaluateAll(all => all.map(li => ({ title: li.querySelector("span").textContent, status: li.dataset.is, detail: li.querySelectorAll("small")[1]?.textContent ?? "",
    seq: li.querySelector('a[href^="#/network/batch/"]')?.getAttribute("href").split("/").pop(), signature: li.querySelector('a[href*="/tx/"]')?.href.match(/\/tx\/([1-9A-HJ-NP-Za-km-z]+)/)?.[1] })));
  const did = (title, status = "done", within = PATIENCE) => until(`${who}: ${title}`, async () => { const e = (await activity()).find(e => e.title === title); if (e?.status === "failed" && status === "done") throw new Error(`${who}: ${title}: ${e.detail}`); return e?.status === status && e; }, within);
  // Nothing, while there is no account yet: who waits for a balance says how long.
  const holds = () => page.locator(".balance").first().innerText({ timeout: 1_000 }).then(t => t.replace(/\s*SOL$/, ""), () => undefined);
  const holding = (n, within = Math.min(PATIENCE, 90_000)) => until(`${who} to hold ${n}`, async () => await holds() === n, within);
  const copied = async name => { await press(name); return until("a copy", () => page.evaluate(() => window.copied)); };
  await page.goto(at);
  /** Until the page's title says so, or something on it failed: then what it said. */
  const titled = title => until(`${who}: “${title}”`, async () => {
    if ((await page.locator("h1").first().innerText()) === title) return true;
    const no = page.locator(".outcome[data-is=failed]:not(:empty)"); if (await no.count()) { await shot("fails"); throw new Error(`${who}: the page says: ${await no.first().innerText()}`); }
  }, PATIENCE);
  return { who, titled, page, press, shot, activity, did, holds, holding, copied, signed };
}

const payments = SITE + "/#/you/pay";
const did = [], hers = solanaKey(), cleos = solanaKey();
const status = () => ask("/status");
/** A public RPC takes so many calls of one address, and the pages here make theirs from the same one. */
const LOOKS = /devnet/.test(network.rpc) ? 5_000 : 1_000;
/** Withdraw, and wait until Solana has paid it, with the page open. */
async function withdraws(u, amount, address) {
  await u.press("Withdraw"); await u.page.getByLabel("Amount").fill(amount);
  if (address) await u.page.getByLabel("Solana address").fill(address);
  const to = await u.page.getByLabel("Solana address").inputValue(), before = await balance(to);
  await u.press("Withdraw", u.page.locator("form"));
  const left = await u.did("Sent to Solana");
  await u.shot("on-the-way");
  step(`${u.who}'s withdrawal is in batch ${left.seq}; Solana has settled ${(await status()).vault.seq}`);
  await until("Solana to pay " + u.who, async () => { await u.page.mouse.click(5, 5); return (await balance(to).catch(() => before)) > before; }, PATIENCE, LOOKS);
  await until(u.who + "'s page to say so", () => u.page.getByText("Arrived on Solana").count(), Math.min(PATIENCE, 90_000));
  step(u.who + " was paid out on Solana, unasked");
  return to;
}

async function withAWallet() {
  const ana = await person("ana", payments, hers);
  await ana.page.getByRole("heading", { level: 1, name: network.names ? "Send SOL" : "Send SOL with a link", exact: true }).waitFor();
  await ana.shot("1-arrives");
  await ana.press("Open an account"); await ana.press("Continue with Stand-in");
  await ana.holding("0.02", PATIENCE);
  assert.deepEqual(ana.signed, ["text"], "one signature of a text, and no transaction");
  did.push(["the faucet's payment", (await ana.did("Test SOL from the faucet")).signature]);
  await ana.shot("2-has-an-account");
  step("ana has an account and test SOL, by one signature of her Solana wallet");
  const again = await person("ana-elsewhere", payments, hers);
  await again.press("Open an account"); await again.press("Continue with Stand-in");
  await again.holding("0.02");
  assert.equal((await again.activity()).length, 0, "nothing was opened again");
  await again.page.context().close();
  step("the same wallet opens the same account in another browser");

  assert.equal(await withdraws(ana, "0.01"), hers.address, "her own wallet is what is filled in");
  assert.equal(await balance(hers.address), 10_000_000n, "all of it, for this browser's wallet paid the fee");
  assert.deepEqual(ana.signed, ["text"], "and nobody was asked again");
  await ana.press("Add SOL");
  await ana.page.getByText(/^Up to 0\.00\d+ SOL/).first().waitFor();
  await ana.page.getByLabel("Amount").first().fill("0.0099"); await ana.press("Add it");
  await ana.page.getByText(/can pay in up to/).waitFor();
  assert.deepEqual(ana.signed, ["text"], "what cannot be paid is not asked for");
  await ana.page.getByLabel("Amount").first().fill("0.004"); assert.equal(await ana.page.getByText(/can pay in up to/).count(), 0, "what was said of another amount is gone"); await ana.shot("3-adds");
  await ana.press("Add it");
  did.push(["ana's deposit", (await ana.did("Added from Solana")).signature]);
  await ana.holding("0.013995");
  assert.deepEqual(ana.signed, ["text", "transaction"]);
  step("ana added 0.004 SOL from her Solana wallet");
  return ana;
}

async function withNothing() {
  const dora = await person("dora", payments);
  // She says what she wants to send before she has an account, and it is still there when she has one.
  await dora.page.getByLabel("Amount").fill("0.005"); await dora.press("Open an account"); await dora.press("Open an account here");
  await dora.holding("0.02", PATIENCE);
  await dora.shot("1-has-an-account");
  assert.equal(await dora.page.getByLabel("Amount").inputValue(), "0.005", "what she typed stayed");
  await dora.press("Make the link");
  const link = await dora.copied("Copy the link");
  assert.match(link, /#\/take\/[0-9a-f]{64}\/[0-9a-f]{8}$/); assert(link.startsWith(SITE));
  await dora.holding("0.014995"); withAPasskey.last = link;
  await dora.shot("2-has-a-link");
  step("dora has an account without a wallet, and made a link of 0.005 SOL");

  const forEva = withAPasskey(dora);
  forEva.catch(() => {});
  await dora.holding("0.01299");
  const funded = withdraws(dora, "0.01", cleos.address);
  funded.catch(() => {});
  const ben = await person("ben", link, undefined, true), from = Date.now();
  await ben.page.getByRole("heading", { level: 1, name: "Somebody sent you 0.005 SOL" }).waitFor();
  await ben.shot("1-opens-the-link");
  await ben.press("Take 0.005 SOL");
  await ben.titled("You received 0.005 SOL");
  await ben.shot("2-has-it");
  step(`ben, who had nothing, has it after one press and ${((Date.now() - from) / 1000).toFixed(1)} s`);
  await ben.page.getByRole("link", { name: "Open your account" }).click();
  await ben.holding("0.005");
  await ben.page.reload(); await ben.holding("0.005");
  await ben.page.goto(SITE + "/#/you/keys"); await ben.press("Show the recovery code");
  const code = await ben.copied("Copy"), wrong = (code[0] === "0" ? "1" : "0") + code.slice(1);
  assert.match(code, /^([0-9a-f]{6}-){11}[0-9a-f]{6}$/);
  await ben.press("Hide"); await ben.press("Sign out of this browser"); await ben.page.getByLabel("I have saved the recovery code").check(); await ben.press("Sign out"); await ben.page.getByText(/No wallet is open/).waitFor();
  await ben.page.goto(payments); await ben.press("Open an account"); await ben.press("I have a recovery code"); await ben.page.getByLabel("Recovery code").fill(wrong); await ben.press("Open it");
  await ben.page.getByText("The recovery code has a mistake in it.").waitFor();
  await ben.page.getByLabel("Recovery code").fill(code); await ben.press("Open it");
  await ben.holding("0.005");
  step("ben signed out, and came back by his recovery code");
  await ben.page.goto(payments); await ben.press("Request"); await ben.page.getByLabel("Amount, if you want to set one").fill("0.002");
  const request = await ben.copied("Copy the link");
  assert.match(request, /#\/ask\/[1-9A-HJ-NP-Za-km-z]{32,44}\/0\.002\/[0-9a-f]{8}$/);
  await ben.shot("3-asks");

  await Promise.all([funded, forEva]);
  // Each context has its own connection pool, all from the same address.
  await dora.page.context().close();
  const cleo = await person("cleo", request, cleos);
  await cleo.page.getByRole("heading", { level: 1, name: /^Pay 0\.002 SOL to/ }).waitFor();
  await cleo.press("Connect Stand-in"); await cleo.shot("1-is-asked");
  await cleo.press("Pay 0.002 SOL");
  await cleo.titled("You paid 0.002 SOL");
  await cleo.shot("2-paid");
  await until("ben to have it", async () => { await ben.page.mouse.click(5, 5); return await ben.holds() === "0.007"; }, PATIENCE);
  step("cleo, who has no account here, paid ben's request from her Solana wallet");
  await Promise.all([cleo.page.context().close(), ben.page.context().close()]);
  for (const [at, says] of [[link, /^This link is empty$/], [SITE + "/#/take/12", /^This link is incomplete$/], [SITE + "/#/ask/" + "1".repeat(32), /^This account cannot receive a deposit on /]]) {
    const p = await person("late", at); await p.page.getByRole("heading", { level: 1, name: says }).waitFor(); await p.page.context().close();
  }
}

/** dora makes a link for eva, who has no account and takes it with a passkey. */
async function withAPasskey(dora) {
  await dora.press("Make another"); await dora.page.getByLabel("Amount").fill("0.002"); await dora.press("Make the link");
  const link = await until("another link", async () => { const l = await dora.copied("Copy the link"); return l !== withAPasskey.last && l; });
  if (BROWSER !== "chromium") { step(`eva has no passkey in ${BROWSER}, and leaves her link`); return; }
  const eva = await person("eva", "about:blank", undefined, true), cdp = await eva.page.context().newCDPSession(eva.page);
  await cdp.send("WebAuthn.enable", { enableUI: false });
  await cdp.send("WebAuthn.addVirtualAuthenticator", { options: { protocol: "ctap2", ctap2Version: "ctap2_1", transport: "internal", hasResidentKey: true, hasUserVerification: true, isUserVerified: true, automaticPresenceSimulation: true, hasPrf: true } });
  await eva.page.goto(link);
  await eva.page.getByRole("heading", { level: 1, name: "Somebody sent you 0.002 SOL" }).waitFor();
  const from = Date.now();
  await eva.shot("1-opens-the-link");
  await eva.press("Take 0.002 SOL with a passkey");
  await eva.titled("You received 0.002 SOL");
  await eva.shot("2-has-it");
  step(`eva has it in an account of her passkey, after one press and ${((Date.now() - from) / 1000).toFixed(1)} s`);
  const kept = await eva.page.evaluate(() => localStorage.getItem("solana2-cipherclerk/2/vault"));
  assert.deepEqual(Object.keys(JSON.parse(kept)), ["v", "kdf", "passkey"], "her browser keeps no key");
  await eva.page.getByRole("link", { name: "Open your account" }).click();
  // If navigation opened a fresh document, its worker has no unlocked key.
  // Reopen the saved account with the same authenticator. Never create a second one.
  const reopen = eva.page.getByRole("region", { name: "Reopen your account", exact: true });
  const balance = eva.page.locator("p.balance").first();
  await reopen.or(balance).first().waitFor();
  if (await reopen.isVisible()) {
    step("eva is asked to reopen the account after following the link");
    await eva.press("Open my account", reopen);
  }
  await eva.holding("0.002");
  const saved = () => eva.page.evaluate(() => localStorage.getItem("solana2-cipherclerk/2/vault"));
  assert.equal(await saved(), kept, "the same passkey registration after following the link");
  step("eva sees the payment in her account");
  const received = BigInt((await eva.did("Received by link")).seq);
  await eva.page.goto(payments); await eva.page.reload(); await eva.page.getByRole("heading", { level: 1, name: "Welcome back" }).waitFor(); await eva.shot("3-comes-back");
  await eva.press("Open your account"); await eva.press("Open my account"); await eva.holding("0.002");
  assert.equal(await saved(), kept, "the same passkey registration after reloading");
  await eva.page.goto(SITE + "/#/you/keys"); await eva.page.getByText(/There is no recovery code/).waitFor(); await eva.shot("4-settings");
  await eva.press("Sign out of this browser"); await eva.press("Sign out");
  await eva.page.getByText(/No wallet is open/).waitFor(); await eva.page.goto(payments);
  await eva.page.getByRole("heading", { level: 1, name: network.names ? "Send SOL" : "Send SOL with a link", exact: true }).waitFor();
  await eva.press("Open an account"); await eva.press("I have a passkey here"); await eva.holding("0.002");
  step("eva came back to her account after a reload and after signing out, by her passkey alone");
  await eva.press("Send"); await eva.page.getByLabel("Amount").fill("0.001"); await eva.press("Make the link"); await eva.holding("0.000995");
  const sent = BigInt((await eva.did("Sent by link")).seq);
  assert.ok(received < sent, "expected a new batch for the restored wallet's payment");
  const { execution } = await ask("/manifest");
  await Promise.all([received, sent].map(seq => waitForProof(node, seq, execution, PATIENCE)));
  step(`the passkey wallet received in batch ${received} and spent in batch ${sent}, both settled by proof`);
  await eva.page.context().close();
}

try {
  const [ana] = await Promise.all([withAWallet(), withNothing()]);
  await until("all of it to settle", async () => { const s = await status(); return s.vault.seq > s.certified_seq; }, PATIENCE, 1_000);
  // The Solana of a network on one machine is a stand-in, and has not the calls that this asks a cluster by.
  if (/devnet/.test(network.rpc)) {
    await ana.page.goto(SITE + "/#/docs/build"); await ana.press("Use my account"); await ana.press("Ask Solana");
    assert.match(await ana.page.locator(".answer").innerText(), /0\.013995 SOL/, "Solana's program says what the account holds");
    await ana.shot("4-asks-solana");
    step("Solana's program says what ana's account holds");
  }
  await ana.page.goto(SITE + "/#/network/batches"); await until("every batch to check", async () => await ana.page.locator("table.batches tbody tr").count() > 4 && !(await ana.page.locator("tr[data-bad], main [role=alert]").count()));
  await ana.shot("5-explorer");
  for (const [what, s] of did) {
    // The page links to an explorer of Solana's, and a chain on one machine has none.
    if (!s && !/devnet/.test(network.rpc)) { console.log("  " + what.padEnd(28) + "no link, on a Solana of one's own"); continue; }
    const [is] = (await rpc("getSignatureStatuses", [s], { searchTransactionHistory: true })).value;
    assert(is && !is.err, what + ": " + s); console.log("  " + what.padEnd(28) + s);
  }
  // An action is signed for one slot. If that batch begins before the action comes, it is refused, and the wallet signs once more for the next: so much, once a person, is no fault.
  for (const r of refused) console.log(`  refused: ${r.who} ${r.what} ${r.said}`);
  const late = refused.filter((r, i) => r.what === "POST /node/submit 400" && refused.findIndex(o => o.who === r.who && o.what === r.what) === i);
  assert.deepEqual(refused.filter(r => !late.includes(r)), [], "nothing else was refused");
  // A front lets one address have four sockets, and all these people are at one. A page without one asks every second and a half instead. And the
  // public Devnet server refuses calls when it is full, which the wallet goes round.
  assert.deepEqual(errors.filter(e => !/WebSocket.*response code: 429/.test(e) && !late.some(r => e.startsWith(r.who + ": Failed to load resource") && /status of 400/.test(e)) && !(/devnet/.test(network.rpc) && /status of 429/.test(e))), [], "no error in any console");
  step("done");
} catch (e) {
  // What they saw.
  for (const p of browser.contexts().flatMap(c => c.pages())) console.error("--- " + p.url().slice(0, 80) + "\n" + await p.locator("main").innerText({ timeout: 1000 }).catch(() => ""));
  throw e;
} finally { await browser.close(); }
