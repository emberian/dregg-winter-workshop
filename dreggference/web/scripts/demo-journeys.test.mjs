// SPDX-License-Identifier: AGPL-3.0-or-later
// What a visitor can do on the demo, each act a test, in Chromium against a network that runs. A row is red where the page offers an act and the node refuses it, where the
// page does not show what came of it, or where it says something on the console. What the page says is held against what the node and Solana's RPC say to this script.
//   against a network that runs:   DEMO_SITE=http://127.0.0.1:4392 DEMO_NODE=http://127.0.0.1:18902 node --test scripts/demo-journeys.test.mjs
//   starting one (`localnet up --demo`): SOLANA_SQUARED_BIN=<solana-squared> SOLANA_SQUARED_SBF_SO=<vault program> [DIST=dist] node --test scripts/demo-journeys.test.mjs
// PLAYWRIGHT names Playwright's index.mjs where it is not installed. DEMO_ONLY=account,link runs some rows; DEMO_SHOTS=<dir> keeps a picture of the page where a row ends.
// The rows: account, credential, link, withdraw, name, agent, markets (hall, pool, books, claims: `markets-check.mjs`), senders. A row whose part the network does not run is skipped, and says so.
import assert from "node:assert/strict";
import { execFileSync, spawn } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync } from "node:fs";
import { createServer } from "node:http";
import { createRequire } from "node:module";
import { createServer as tcp } from "node:net";
import { tmpdir } from "node:os";
import { extname, join, resolve } from "node:path";
import { after, before, test } from "node:test";
import { fileURLToPath, pathToFileURL } from "node:url";
import { base58 } from "../wallet-ext/src/wire.ts";

const web = fileURLToPath(new URL("..", import.meta.url)), env = process.env;
const { chromium } = env.PLAYWRIGHT ? await import(pathToFileURL(env.PLAYWRIGHT).href) : createRequire(import.meta.url)("playwright");
const only = env.DEMO_ONLY?.split(","), runs = row => !only || only.includes(row);
const T = Number(env.DEMO_PATIENCE_MS ?? 300_000), shots = env.DEMO_SHOTS;
if (shots) mkdirSync(shots, { recursive: true });
const batch = { timeout: T };
const sleep = ms => new Promise(r => setTimeout(r, ms));
const until = async (what, f, within = T) => { for (const end = Date.now() + within; Date.now() < end; await sleep(250)) { const x = await f(); if (x) return x; } throw new Error(what + ": not within " + within / 1000 + " s"); };

let SITE = env.DEMO_SITE?.replace(/\/+$/, ""), NODE = env.DEMO_NODE?.replace(/\/+$/, ""), browser, net, server, down;
/** What the node says. While it takes in the batch that L1 has just settled it says to ask again. */
const ask = async (path, at = NODE) => { for (let asks = 1; ; asks++) { const v = await (await fetch(at + path, { cache: "no-store" })).json(); if (!v.error) return v.ok; if (asks === 20 || !/ask again/.test(v.error)) throw new Error(path + ": " + v.error); await sleep(500); } };
const lamportsOnSolana = async address => (await (await fetch(net.rpc, { method: "POST", headers: { "content-type": "application/json" },
  body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "getBalance", params: [address, { commitment: "confirmed" }] }) })).json()).result.value;

const free = port => new Promise(done => { const s = tcp(); s.once("error", () => done(false)); s.listen(port, "127.0.0.1", () => s.close(() => done(true))); });
/** The built page, with the headers that `solana-squared front` gives it: with them a prover has its threads. */
function serve(dist) {
  const types = { ".html": "text/html; charset=utf-8", ".js": "text/javascript", ".css": "text/css", ".wasm": "application/wasm", ".svg": "image/svg+xml", ".json": "application/json", ".png": "image/png" };
  const s = createServer((req, res) => {
    const path = decodeURIComponent(new URL(req.url, "http://x").pathname), file = join(dist, path === "/" ? "index.html" : path);
    if (!file.startsWith(dist) || !existsSync(file)) { res.writeHead(404); res.end("Not found.\n"); return; }
    res.writeHead(200, { "content-type": types[extname(file)] ?? "application/octet-stream", "cross-origin-opener-policy": "same-origin", "cross-origin-embedder-policy": "require-corp", "cache-control": "no-store" });
    res.end(readFileSync(file));
  });
  return new Promise(done => s.listen(0, "127.0.0.1", () => done(s)));
}

before(async () => {
  if (!NODE) {
    const bin = env.SOLANA_SQUARED_BIN, program = env.SOLANA_SQUARED_SBF_SO;
    assert.ok(bin && program, "Name a network that runs (DEMO_SITE, DEMO_NODE), or the node and the vault program to start one (SOLANA_SQUARED_BIN, SOLANA_SQUARED_SBF_SO).");
    const dir = mkdtempSync(join(tmpdir(), "demo-journeys-"));
    let base = 23_000 + (process.pid % 250) * 96;
    while (!(await Promise.all(Array.from({ length: 96 }, (_, i) => free(base + i)))).every(Boolean)) base = 23_000 + ((base - 23_000 + 96) % 28_000);
    down = () => { try { execFileSync(bin, ["localnet", "down", "--dir", join(dir, "net")], { stdio: "ignore", timeout: 60_000 }); } finally { rmSync(dir, { recursive: true, force: true, maxRetries: 5 }); } };
    const offers = env.DEMO_OFFERS ? ["--offers", resolve(env.DEMO_OFFERS)] : [];
    execFileSync(bin, ["localnet", "up", "--dir", join(dir, "net"), "--base-port", String(base), "--profile", env.DEMO_PROFILE ?? "samasika", "--demo", "--program", resolve(program), ...offers],
      { stdio: ["ignore", "inherit", "inherit"], timeout: 600_000 });
    NODE = readFileSync(join(dir, "net/network.toml"), "utf8").match(/^light_client_url = "(.*)"/m)[1].replace(/\/+$/, "");
  }
  if (!SITE) { server = await serve(resolve(env.DIST ?? join(web, "dist"))); SITE = "http://127.0.0.1:" + server.address().port; }
  net = await until("a network with a certified batch at " + NODE, async () => { const n = await ask("/network").catch(() => undefined); return n && BigInt((await ask("/state")).batches) > 0n && n; });
  browser = await chromium.launch();
});
after(async () => { await browser?.close(); server?.close(); down?.(); });

/** What a node may refuse of what the page sent, and the wallet then does again by itself: a signature is for one batch and one state of the account, and others may close that batch first;
 *  one address may be sending too much at once; a node may be a batch behind in what it shows. Anything else that is refused was offered and did not work. */
const AGAIN = /\/market 400: .*(signature|closed|a nullifier's insertion)|\/(submit|improve) 400: .*(signature|not the lane of batch|locked without it: seal it for the next)| 429: .*sending too much at once| 400: .*does not have the state of this ledger yet: ask again/;

/** A row of the table: what its visitors do. Where it fails, what each of their pages showed is in the failure, with what the node refused them, and a picture is kept. */
function row(name, does, options = {}) {
  const id = name.split(":")[0];
  test(name, { skip: !runs(id), ...options }, async t => {
    const all = [];
    try { await does(t, who => visitor(t, who, all)); } catch (e) {
      for (const v of all) {
        const text = await v.page.locator("main").innerText({ timeout: 2_000 }).catch(() => "(the page was closed)");
        if (shots) await v.page.screenshot({ path: join(shots, `${id}-${v.who}-failed.png`), fullPage: true }).catch(() => undefined);
        e.message += `\n--- ${v.who} at ${v.page.url().replace(SITE, "")}: ${text.replace(/\s*\n\s*/g, " | ").slice(0, 900)}${v.refused.length ? "\n    refused: " + v.refused.join("\n    ") : ""}`;
      }
      throw e;
    } finally { for (const v of all) await v.context.close().catch(() => undefined); }
  });
}

/** One visitor: a browser with nothing in it. `end` is what the row ends with: nothing was refused that the wallet does not do again, and the page said nothing on the console. */
async function visitor(t, who, all) {
  const context = await browser.newContext({ viewport: { width: 1280, height: 900 } });
  // Each visitor has a share of the faucet's limits. A front on this machine that has it in `behind` takes this for the visitor's address.
  const from = `10.${[0, 0, 0].map(() => Math.floor(Math.random() * 250) + 1).join(".")}`;
  if (/^http:\/\/127\./.test(SITE)) await context.route(SITE + "/**", r => r.continue({ headers: { ...r.request().headers(), "x-forwarded-for": from } }));
  // What is on a page is there at once or not at all. What waits for a batch says so with `batch`.
  context.setDefaultTimeout(45_000);
  await context.addInitScript(node => {
    localStorage.setItem("solana2/node", node);
    if (navigator.clipboard) navigator.clipboard.writeText = async text => { window.__copied = text; };
    // The console says that the page's policy refused something, and this says what and where.
    addEventListener("securitypolicyviolation", e => (window.__refusedByPolicy ??= []).push(`${e.violatedDirective}: ${e.blockedURI} at ${e.sourceFile}:${e.lineNumber}:${e.columnNumber} ${e.sample}`));
  }, NODE);
  const page = await context.newPage(), errors = [], refused = [];
  // A node that stands alone has no list of relays, and the page asks every node on this machine for one.
  const alone = url => new URL(url).pathname.endsWith("/relays");
  page.on("console", m => { if (m.type() === "error" && !/status of 4(00|29)/.test(m.text()) && !(/status of 404/.test(m.text()) && alone(m.location().url))) errors.push(m.text()); });
  page.on("pageerror", e => errors.push(String(e)));
  page.on("response", async r => { if (r.status() >= 400 && !(r.status() === 404 && alone(r.url()))) refused.push(`${new URL(r.url()).pathname} ${r.status()}: ${(await r.text().catch(() => "")).slice(0, 300)} <- ${(r.request().postData() ?? "").slice(0, 60)}`); });
  const panel = name => page.getByRole("region", { name, exact: true });
  const go = async hash => { await page.goto(SITE + "/#/" + hash); };
  /** Press, and what the page says came of it beside the button. A failure is the row's. */
  const said = async (at, button, says) => {
    // The place of the button is kept, for its name is another while it works.
    const b = at.getByRole("button", { name: button, exact: typeof button === "string" }).first();
    await b.waitFor();
    const out = await b.locator("xpath=..").locator(".outcome").elementHandle();
    await b.click();
    const text = await until(`${who}: ${button}`, async () => {
      const now = await out.evaluate(e => ({ is: e.dataset.is, text: e.innerText.trim(), here: e.isConnected }));
      if (["done", "failed"].includes(now.is)) return now.text || now.is;
      if (!now.here) throw new Error(`${who}: ${button}: the page dropped the form before it said what came of it`);
    });
    assert.match(text, says, `${who}: ${button}`);
    return text;
  };
  /** What the wallet did last under `title`, once it is settled: the line of the list of what it did, on any page that has one. */
  const settled = title => until(`${who}: ${title} settles`, async () => {
    const bad = page.locator("main .outcome[data-is=failed]");
    if (await bad.count()) throw new Error(`${who}: ${title}: ${await bad.first().innerText()}`);
    const line = page.locator(".toasts li, .toast").filter({ hasText: title }).filter({ hasText: /Settled|Done|Arrived/ });
    return await line.count() ? (await line.first().innerText()).replace(/\s+/g, " ") : undefined;
  });
  /** An account of the visitor's own, from one press. The network's faucet pays it two private notes. */
  const account = async () => {
    const began = Date.now();
    await go("you");
    await page.getByRole("button", { name: "Open an account here", exact: true }).click();
    await page.getByRole("link", { name: "Your wallet", exact: true }).waitFor();
    // The act is in the list from its beginning. The account is there when its address is.
    await page.locator("dt", { hasText: /^Public account$/ }).waitFor(batch);
    const opened = Date.now() - began;
    if (net.notes) await page.getByText("Two notes were paid to a new address of this wallet.").waitFor(batch);
    assert.ok(await page.evaluate(() => localStorage.getItem("solana2-cipherclerk/2/vault") !== null), "the wallet is kept in this browser");
    t.diagnostic(`${who}: the account was there ${(opened / 1000).toFixed(1)} s after the press${net.notes ? `, the faucet's notes ${((Date.now() - began) / 1000).toFixed(1)} s after it` : ""}`);
  };
  /** Public test money, from one press on a venue's page: 3 SOL and 500 of the token. */
  const money = async () => {
    await go("markets");
    await page.locator('.object-list a[href^="#/markets/clmm/"]').first().click();
    await panel("Your account").getByRole("button", { name: "Get test money" }).click();
    await panel("Your account").locator("dd", { hasText: /^3 SOL$/ }).waitFor(batch);
  };
  /** The visitor's address on Solana, as the accounts page shows it. */
  const addresses = async () => {
    await go("you");
    const own = page.getByRole("heading", { name: "On Solana", exact: true }).locator("xpath=following-sibling::dl[1]").locator("button[title]").first();
    return { solana: await own.getAttribute("title") };
  };
  const end = async () => {
    // What was said until now: for a picture of the whole page Playwright gives it a style of its own, which the page's policy refuses, and says so.
    const others = refused.filter(r => !AGAIN.test(r)), told = [...errors];
    if (shots) await page.screenshot({ path: join(shots, `${t.name.split(":")[0]}-${who}.png`), fullPage: true }).catch(() => undefined);
    assert.deepEqual(others, [], `${who}: the node refused what the page sent`);
    const policy = told.length ? await page.evaluate(() => window.__refusedByPolicy ?? []).catch(() => []) : [];
    assert.deepEqual(told, [], `${who}: the page said this on the console${policy.length ? " (its policy refused: " + policy.join("; ") + ")" : ""}`);
  };
  const v = { who, page, context, panel, go, said, settled, account, money, addresses, end, refused };
  all.push(v);
  return v;
}

row("account: a stranger opens an account in the page", async (t, visitor) => {
  const v = await visitor("stranger");
  await v.account();
  await v.end();
});

row("credential: a test credential, a vote that is counted, and a claim that is paid", async (t, visitor) => {
  if (!net.credentials) return t.skip("this network has no issuer of credentials");
  const v = await visitor("holder"), { page, panel } = v;
  await v.account();
  await v.go("apps/credentials");
  const mine = panel("Your credential");
  await mine.getByRole("button", { name: "Get a test credential", exact: true }).click();
  await mine.getByText(/in the issuer's list of day \d+, one of \d+/).waitFor(batch);
  await panel("What a venue would get").getByText("proved to be from 18 to 150, and not shown").waitFor();
  await mine.getByRole("button", { name: "The poll", exact: true }).click();
  const poll = panel("A poll, one vote for each credential"), before = (await ask("/credentials")).poll;
  await v.said(poll.locator("li").first(), "Vote for this", /^Counted\./);
  await panel("What left this device").getByText("Hidden, proved within 18 to 150").waitFor();
  const now = (await ask("/credentials")).poll;
  assert.notDeepEqual(now, before, "the node counted the vote");
  if ((await ask("/credentials")).faucet?.lamports != null) {
    await mine.getByRole("button", { name: "The faucet", exact: true }).click();
    await v.said(panel("The faucet, once a day for each credential"), "Claim for my account", /^The faucet pays /);
  }
  await v.end();
});

row("link: SOL sent by a link, taken by a browser that has nothing, seen on its accounts page, and sent to Solana", async (t, visitor) => {
  const a = await visitor("sender"), b = await visitor("receiver");
  await a.account(); await a.money();
  await a.go("you/pay");
  await a.page.getByLabel("Amount").first().fill("0.25");
  await a.page.getByRole("button", { name: "Make the link", exact: true }).click();
  await a.page.getByText("Your link is ready").waitFor(batch);
  await a.page.getByRole("button", { name: "Copy the link", exact: true }).first().click();
  const link = await until("the link is copied", () => a.page.evaluate(() => window.__copied), 10_000);
  assert.match(link, /#\/take\//);
  await b.page.goto(SITE + "/" + link.slice(link.indexOf("#")));
  await b.page.getByRole("heading", { level: 1, name: "Somebody sent you 0.25 SOL" }).waitFor();
  await b.page.getByRole("button", { name: "Take 0.25 SOL", exact: true }).click();
  await b.page.getByRole("heading", { level: 1, name: "You received 0.25 SOL" }).waitFor(batch);
  const { solana } = await b.addresses();
  if (net.oneTime) await b.page.locator("p.balance", { hasText: /^0\.25 SOL$/ }).waitFor();
  else {
    // Where public accounts have an ordinary key, a link is taken into the wallet's second account. Its balance is on the accounts page, with the way out.
    const had = await lamportsOnSolana(solana);
    await b.page.getByRole("heading", { name: "Payments and apps" }).waitFor();
    await b.page.locator("p.amount", { hasText: /^0\.25 SOL$/ }).waitFor();
    await b.said(b.page.locator("main"), "Send it to Solana", /on its way to your address on Solana/);
    await until("Solana has what the receiver sent out", async () => await lamportsOnSolana(solana) - had === 249_995_000);
    await b.page.locator("dt", { hasText: "Solana balance" }).locator("xpath=following-sibling::dd[1]").getByText("0.249995 SOL").waitFor();
  }
  await a.end(); await b.end();
});

row("withdraw: SOL from the public account to an address on Solana", async (t, visitor) => {
  const v = await visitor("owner"), { page } = v;
  await v.account(); await v.money();
  const { solana } = await v.addresses(), had = await lamportsOnSolana(solana);
  await v.go("you/pay");
  await page.getByRole("button", { name: "Withdraw", exact: true }).first().click();
  await page.getByLabel("Amount").first().fill("0.1");
  await page.getByLabel("Solana address").first().fill(solana);
  await page.locator("main .go button", { hasText: "Withdraw" }).first().click();
  await until("Solana has what was withdrawn", async () => await lamportsOnSolana(solana) - had === 100_000_000);
  await v.settled("Sent to Solana");
  await v.end();
});

row("name: a name is taken, and somebody with no wallet finds its account by it", async (t, visitor) => {
  if (!net.names) return t.skip("this network has no names");
  const a = await visitor("owner"), c = await visitor("reader"), name = "gate" + Date.now().toString(36);
  await a.account(); await a.money();
  await a.go("apps/names");
  const own = a.panel("Take a name"), field = at => at.locator("input:not([type=checkbox])").first();
  await field(own).fill(name);
  await a.said(own, "Take it", /^It is yours\.$/);
  await c.go("apps/names");
  await field(c.panel("Look somebody up")).fill("@" + name);
  await c.page.getByRole("button", { name: "Look it up", exact: true }).click();
  await c.page.getByText(`@${name}`).first().waitFor();
  const { solana } = await a.addresses();
  // The reader sees the owner's address on Solana, shortened as the page shortens it: its beginning and its end.
  await c.page.locator(`button[title="${solana}"]`).first().waitFor();
  await a.end(); await c.end();
});

row("agent: a letter to an agent that nobody has the key of, its inbox closed, and its episode run", async (t, visitor) => {
  const agents = net.agents ? await ask("/agents") : [], agent = agents.find(a => a.mind?.is === "brain" && a.mind.name === "letters" && BigInt(a.treasury) > BigInt(a.reserve));
  if (!agent) return t.skip("this network has no funded agent that reads letters");
  const v = await visitor("writer"), { page, panel } = v, now = async () => (await ask("/agents")).find(a => a.address === agent.address);
  await v.account(); await v.money();
  await v.go("apps");
  await page.locator(`.object-list a[href="#/apps/agent/${base58(agent.address)}"]`).click();
  await panel("Spending limits").waitFor();
  await panel("Write a letter").getByRole("button", { name: "Ask kindly", exact: true }).click();
  await v.said(panel("Write a letter"), /^Send for /, /Your letter waits for the next episode/);
  await until("the letter is in the agent's inbox", async () => (await now()).inbox.length > agent.inbox.length);
  await v.said(panel("Next episode"), "Cut off the letters", /Inbox closed for this episode/);
  await until("the inbox is cut off", async () => { const a = await now(); return a.cut || Number(a.episodes) > Number(agent.episodes); });
  const run = page.getByRole("button", { name: /^Run the episode/ });
  await run.waitFor(batch); await until("the draw of the episode is there", () => run.isEnabled());
  await run.click();
  const after = await until("the episode ran", async () => { const a = await now(); return Number(a.episodes) > Number(agent.episodes) && a; });
  assert.ok(BigInt(after.treasury) >= BigInt(after.reserve) && after.last.proof_bytes > 0, "the episode has a proof, and left the reserve");
  await page.locator(`section[aria-label="Episode ${after.episodes}"]`).waitFor(batch);
  await v.end();
});

test("markets: the hall, the concentrated pool, the order books and the markets of claims", { skip: !runs("markets"), timeout: 4 * T }, async t => {
  if (!net.markets) return t.skip("this network has no markets");
  // One visitor for each venue, at once, as `markets-check.mjs` has them: a row for each.
  const run = which => new Promise((done, failed) => {
    const out = [], p = spawn(process.execPath, [join(web, "scripts/markets-check.mjs"), "--node", NODE, "--site", SITE, "--only", which, ...(shots ? ["--shots", shots] : [])], { cwd: web, env, stdio: ["ignore", "pipe", "pipe"] });
    p.stdout.on("data", d => out.push(d)); p.stderr.on("data", d => out.push(d));
    p.on("close", code => code === 0 ? done() : failed(new Error(`markets-check --only ${which}:\n` + Buffer.concat(out).toString().split("\n").filter(l => !/^\s+at /.test(l)).slice(-30).join("\n"))));
  });
  const ends = await Promise.allSettled(["hall", "pool", "books", "claims"].map(which => t.test(which, () => run(which))));
  assert.deepEqual(ends.filter(e => e.status === "rejected").map(e => String(e.reason)), []);
});

test("senders: the node reads each request that the pages of treasuries, bounties, agents, verifiers and ledgers below make", { skip: !runs("senders") }, async () => {
  const { prepare } = await import("../src/lib/protocol_actions.ts"), { vaultDescriptor } = await import("../src/lib/ledger_objects.ts");
  const zero = n => "00".repeat(n), addr = "ff".repeat(32), floor = "ab".repeat(50), sig = "77".repeat(64), max = "18446744073709551615";
  const le = x => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(x)); return b.toString("hex"); };
  const admission = { circuit_code_hex: "0001", statement_words: "1 " + max, zolean_cert_hex: "1234" }, treasury = { ...admission, owner_pubkey_hex: addr, floor_hex: floor };
  const descriptor = vaultDescriptor(treasury), target = { address: addr, descriptor, available: "22" }, proof = "01000000ab";
  const leg = { account: addr, commitment: zero(32), lamports: "-5", asset: "0", amount: "0", shown: { Signed: { signer_pubkey_hex: addr, signature_hex: sig } } };
  // Each is framed as its page frames it, with a proof that is none. So the node has to refuse each, and for its proof or for what is not there, and never for how it is written.
  const cases = {
    agile_create: [{ first_hex: zero(256) }], bounty_create: [{ ...admission, terms_hex: zero(214) }], bounty_pay: [{ signature_hex: sig, to_hex: addr, lamports: "20" }, target], treasury_create: [treasury],
    treasury_pay: [{ payouts: JSON.stringify([[addr, "7"], [addr, "5"]]), wires: "0 11", vault_proof_wire_hex: "01" + descriptor.slice(2) + le(1) + le(13) + proof + sig }, target],
    treasury_upgrade: [{ owner_pubkey_hex: addr, next_floor_hex: floor, next_circuit_code_hex: "01", consent_signature_hex: sig }, target],
    across_instances: [{ salt: addr, fee: "5000", legs: JSON.stringify([leg]) }],
    settle_child: [{ child: "3", message_hex: "1234", signatures_hex: JSON.stringify([sig]), arrivals: JSON.stringify([[addr, ""]]), calls: JSON.stringify([{ message_hex: "01", signatures_hex: [sig] }]), batch_hex: zero(60) + proof }],
    settle_below: [{ account: addr, number: "0", entries: "[]", acts: "[]", with: "[]", at: "0", fee: "200000", proof_hex: zero(18) }],
    private_l3_settle: [{ child_account: addr, private_leg_wire_hex: "06" + zero(115) + proof + zero(4) + (zero(32) + proof).repeat(2) + zero(20) + "01000000" + addr }],
  };
  const shape = /unknown (field|variant)|missing field|invalid (type|value|length)|expected .* at line|EOF while parsing|trailing characters|not JSON|no such (kind|thing)|odd number of digits|not hex/i, wrong = [];
  for (const [kind, [draft, at]] of Object.entries(cases)) {
    const r = prepare(kind, draft, at), a = await fetch(NODE + r.path, { method: "POST", body: r.body, headers: { "content-type": "application/json" } }), v = await a.json().catch(() => ({}));
    if (a.ok || typeof v.error !== "string") wrong.push(`${kind}: a proof that is none was not refused: ${a.status} ${JSON.stringify(v).slice(0, 200)}`);
    else if (shape.test(v.error) || a.status === 404) wrong.push(`${kind}: the node does not read the request: ${a.status} ${v.error.slice(0, 200)}`);
  }
  assert.deepEqual(wrong, []);
});
