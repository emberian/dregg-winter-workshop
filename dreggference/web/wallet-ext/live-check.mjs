// SPDX-License-Identifier: AGPL-3.0-or-later
// The unpacked extension in Chromium against a SolanaSquared network that runs: `solana-squared localnet` starts Solana with the vault
// program, a sequencer, four members, two provers, a watchtower and a light client, each a process. The user of this test works the wallet by
// its windows alone. What the wallet says is held against what Solana and the node say to this script.
//   NODE_PATH=~/tools/playwright/node_modules node wallet-ext/live-check.mjs --bin SOLANA_SQUARED [--relay DREGGFERENCE_NODE] [--wasm DIR] [--shots DIR]
// With `--relay` the wallet reaches the node through two relays and `solana-squared onion-gateway`. Building:
//   cargo build -p solana-squared-node --bin solana-squared; cargo build -p dreggference-node --bin dreggference-node
//   dsig-v2/crates/solana-squared-sbf (cargo build-sbf), and scripts/emit-all panzk/crossing-counter-sbf for the program whose account crosses.
import assert from "node:assert/strict";
import { swapAnswer } from "../scripts/swap-observer.mjs";
import { execFileSync, spawn } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { createServer, request as httpRequest } from "node:http";
import { createRequire } from "node:module";
import { createServer as tcp } from "node:net";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { ed25519 } from "@noble/curves/ed25519.js";
import { build } from "esbuild";
import { buildExtension } from "./build.mjs";

const { chromium } = createRequire(import.meta.url)("playwright");
const here = fileURLToPath(new URL(".", import.meta.url)), repo = join(here, "../../.."), arg = n => process.argv.includes(n) ? process.argv[process.argv.indexOf(n) + 1] : undefined;
const BIN = arg("--bin") ?? process.env.SOLANA_SQUARED_BIN, RELAY = arg("--relay"), shots = arg("--shots"), PASS = "correct horse battery";
if (!BIN) throw new Error("Name the solana-squared binary with --bin.");
const VAULT_PROGRAM = process.env.SOLANA_SQUARED_SBF_SO ?? join(repo, "dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so");
const COUNTER_PROGRAM = join(repo, "dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so");
const tmp = await mkdtemp(join(tmpdir(), "cipherclerk-live-")), net = join(tmp, "net");
const began = Date.now(), step = s => console.log(((Date.now() - began) / 1000).toFixed(1).padStart(6) + " s  " + s);

// --- Bytes ---
const un = h => Uint8Array.from(Buffer.from(h, "hex")), hex = b => Buffer.from(b).toString("hex"), fill = v => new Uint8Array(32).fill(v), le = n => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(n)); return b; };
const ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
const b58 = b => { let n = BigInt("0x" + hex(b)), s = ""; for (; n > 0n; n /= 58n) s = ALPHABET[Number(n % 58n)] + s; return "1".repeat(b.findIndex(x => x !== 0) < 0 ? b.length : b.findIndex(x => x !== 0)) + s; };
const un58 = s => { let n = 0n; for (const c of s) n = n * 58n + BigInt(ALPHABET.indexOf(c)); return un(n.toString(16).padStart(64, "0")); };
const pda = (program, ...seeds) => {
  for (let bump = 255; ; bump--) {
    const h = createHash("sha256"); for (const s of [...seeds, [bump], program, "ProgramDerivedAddress"]) h.update(typeof s === "string" ? s : Uint8Array.from(s));
    const at = Uint8Array.from(h.digest());
    try { ed25519.Point.fromHex(hex(at), true); } catch { return [at, bump]; }
  }
};
/** A legacy message; an account is [address, signs, written]. */
function message(payer, lifetime, instructions) {
  const keys = [[payer, true, true]];
  for (const [k, s, w] of [...instructions.flatMap(i => i.accounts), ...instructions.map(i => [i.program, false, false])]) {
    const e = keys.find(e => hex(e[0]) === hex(k)); if (e) { e[1] ||= s; e[2] ||= w; } else keys.push([k, s, w]);
  }
  keys.sort((a, b) => b[1] - a[1] || b[2] - a[2]);
  const at = k => keys.findIndex(e => hex(e[0]) === hex(k)), len = n => n < 128 ? [n] : [n & 127 | 128, n >> 7], count = f => keys.filter(f).length;
  return Uint8Array.from([count(e => e[1]), count(e => e[1] && !e[2]), count(e => !e[1] && !e[2]), ...len(keys.length), ...keys.flatMap(e => [...e[0]]), ...lifetime, ...len(instructions.length),
    ...instructions.flatMap(i => [at(i.program), ...len(i.accounts.length), ...i.accounts.map(a => at(a[0])), ...len(i.data.length), ...i.data])]);
}
const unsigned = m => Uint8Array.from([m[0], ...new Uint8Array(64 * m[0]), ...m]);

// --- Processes. Each that this script starts is stopped by the handle it was started with ---
const children = [];
const start = (bin, args, ready) => new Promise((resolve, reject) => {
  const c = spawn(bin, args, { stdio: ["ignore", "pipe", "pipe"] }); children.push(c);
  let out = "";
  const read = b => { out += b; const m = out.match(ready); if (m) resolve(m); };
  c.stdout.on("data", read); c.stderr.on("data", read);
  c.on("exit", code => reject(new Error(`${args[0]} ended with ${code}: ${out.slice(-600)}`)));
});
const run = (...args) => execFileSync(BIN, args, { encoding: "utf8", stdio: ["ignore", "pipe", "pipe"], timeout: 240_000 });
const free = p => new Promise(r => { const s = tcp(); s.once("error", () => r(false)); s.listen(p, "127.0.0.1", () => s.close(() => r(true))); });
async function ports(n) {
  for (let base = 21_000 + process.pid % 400 * 80; ; base = 21_000 + (base - 21_000 + 80) % 32_000) if ((await Promise.all(Array.from({ length: n }, (_, i) => free(base + i)))).every(Boolean)) return base;
}
const answer = async r => { const v = await r.json(); if (v.error) throw new Error(typeof v.error === "string" ? v.error : v.error.message); return v.ok ?? v.result; };

const dapp = (await build({ stdin: { contents: `import { getWallets } from "@wallet-standard/core";
  const un = h => Uint8Array.from(h.match(/../g), x => parseInt(x, 16)), hex = b => Array.from(b, x => x.toString(16).padStart(2, "0")).join("");
  window.wallet = () => getWallets().get().find(w => w.name === "Solana² Cipherclerk");
  window.connect = async () => (await wallet().features["standard:connect"].connect()).accounts[0].address;
  window.sign = async h => { try { return hex((await wallet().features["solana:signTransaction"].signTransaction({ account: wallet().accounts[0], transaction: un(h), chain: "solana:localnet" }))[0].signedTransaction); } catch (e) { return "refused: " + e.message; } };`,
  resolveDir: here }, bundle: true, write: false, format: "iife", target: "es2022" })).outputFiles[0].text;
const site = createServer((q, s) => q.url === "/dapp.js" ? s.setHeader("content-type", "text/javascript").end(dapp) : s.setHeader("content-type", "text/html").end("<!doctype html><title>dApp</title><link rel=icon href=data:,><script src=/dapp.js></script>"));
/** Between the wallet and its node. `lie` changes an answer, and `sent` a request, on the way. */
let to, lie, sent, swapResponse;
// The local test proxy observes the bytes it actually forwarded. The
// extension must never turn a local queue response into a payout.
const observeOrder = (url, path, body, status, reply) => ({
  status: () => status, json: async () => JSON.parse(reply),
  request: () => ({ url: () => url + path, postDataBuffer: () => Buffer.from(body), postDataJSON: () => JSON.parse(body) }),
});
const open = new Map();
const between = createServer(async (q, s) => {
  open.set(q, `${q.method} ${q.url} since ${((Date.now() - began) / 1000).toFixed(1)} s`); s.on("close", () => open.delete(q));
  let body = Buffer.concat(await Array.fromAsync(q)).toString();
  if (sent && q.method === "POST") body = sent(q.url, body);
  const { host: _, "content-length": __, ...headers } = q.headers, u = new URL(to);
  const r = httpRequest({ host: u.hostname, port: u.port, path: q.url, method: q.method, headers: { ...headers, "content-length": Buffer.byteLength(body) } }, async a => {
    let b = Buffer.concat(await Array.fromAsync(a)).toString();
    if (lie && q.method === "GET") b = lie(q.url, b);
    if (q.method === "POST" && ["/swap", "/swap/keeper"].includes(q.url))
      swapResponse = observeOrder(to, q.url, body, a.statusCode, b);
    const { "content-length": _, "transfer-encoding": __, ...h } = a.headers;
    s.writeHead(a.statusCode, h).end(b);
  });
  r.on("error", () => s.writeHead(502).end()); r.end(body);
});
for (const x of [site, between]) await new Promise(r => x.listen(0, "127.0.0.1", r));

const contexts = []; let up = false;
/** The network's processes outlive this one unless they are told. */
function down() {
  for (const c of children) { c.removeAllListeners("exit"); c.kill(); }
  if (up) try { up = false; console.log(run("localnet", "down", "--dir", net).trim().split("\n").at(-1)); } catch (e) { console.error("the network did not stop: " + e.message); process.exitCode = 1; }
}
for (const s of ["SIGINT", "SIGTERM"]) process.once(s, () => { down(); process.exit(1); });
try {
  // --- The network ---
  const [extension, base] = [(await buildExtension(join(tmp, "ext"), arg("--wasm"))).chrome, await ports(24)];
  const BRIDGE = fill(97), COUNTERS = fill(0xc0), SYSTEM = fill(0), BELOW = new TextEncoder().encode("SolanaSquared bridge program v1.");
  run("keygen", "--out-dir", net, "--base-port", String(base), "--program-id", b58(BRIDGE), "--solana-program", b58(COUNTERS) + "=" + COUNTER_PROGRAM);
  const onionPort = base + 20, key = join(tmp, "node.onion");
  let nodeKey;
  if (RELAY) {
    nodeKey = run("onion-key", "--key-file", key).trim().split(/\s+/).at(-1);
    const f = join(net, "light-client.toml");
    await writeFile(f, `onion_bind_addr = "127.0.0.1:${onionPort}"\nonion_key_file = ${JSON.stringify(key)}\n` + await readFile(f, "utf8"));
  }
  up = true;
  run("localnet", "up", "--dir", net, "--program", VAULT_PROGRAM);
  const manifest = await readFile(join(net, "network.toml"), "utf8"), named = k => manifest.match(new RegExp(`^${k} = "(.*)"`, "m"))[1];
  const node = named("light_client_url").replace(/\/$/, ""), l1 = named("l1_rpc_url");
  const ask = (path, body) => fetch(node + path, body === undefined ? {} : { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify(body) }).then(answer);
  const rpc = (method, ...params) => fetch(l1, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) }).then(answer);
  const until = async (what, f) => { for (const end = Date.now() + 25_000; Date.now() < end; await new Promise(r => setTimeout(r, 100))) { const x = await f(); if (x) return x; } throw new Error(what + ": not in 25 s"); };
  to = node;
  step("a network of " + JSON.parse(await readFile(join(net, "localnet.json"), "utf8")).length + " processes answers");
  if (RELAY) {
    const relay = (role, ...rest) => start(RELAY, ["blind-relay", "--role", role, "--listen", "127.0.0.1:0", "--key-file", join(tmp, role + ".key"), ...rest], /listen=(\S+) public_key=([0-9a-f]+)/);
    // The egress relay serves one ingress relay, whose key is made first.
    const probe = await relay("ingress", "--allow-next", "127.0.0.1:1"); children.pop().removeAllListeners("exit").kill();
    const egress = await relay("egress", "--allow-ingress", probe[2], "--allow-next", "127.0.0.1:" + onionPort), ingress = await relay("ingress", "--allow-next", egress[1]);
    const route = join(tmp, "route.toml"), port = base + 21;
    await writeFile(route, Object.entries({ ingress_addr: ingress[1], ingress_key_hex: ingress[2], egress_addr: egress[1], egress_key_hex: egress[2], node_addr: "127.0.0.1:" + onionPort, node_key_hex: nodeKey }).map(([k, v]) => `${k} = "${v}"\n`).join(""));
    const gateway = spawn(BIN, ["onion-gateway", "--route", route, "--bind-addr", "127.0.0.1:" + port], { stdio: "ignore" }); children.push(gateway);
    to = "http://127.0.0.1:" + port;
    await until("the onion gateway", () => fetch(to + "/health").then(r => r.ok, () => false));
    step("the wallet's way to it goes through two relays");
  }

  // --- The wallet ---
  const errors = [], heard = m => { if (m.type() === "error") errors.push(m.text()); }, url = "http://127.0.0.1:" + between.address().port;
  const balance = async a => BigInt((await rpc("getBalance", a)).value);
  /** A browser with the extension and a new wallet in it, on its page, funded and connected; and how its user works it. */
  async function user(profile) {
  const context = await chromium.launchPersistentContext(join(tmp, profile), { channel: "chromium", headless: true, viewport: null, args: ["--disable-extensions-except=" + extension, "--load-extension=" + extension] });
  context.setDefaultTimeout(20_000);
  contexts.push(context);
  const opened = [];
  context.on("page", p => { p.on("console", heard); p.on("pageerror", e => errors.push(String(e))); if (p.url().includes("request=") || !p.url() || p.url() === "about:blank") opened.push(p); });
  const [worker] = context.serviceWorkers().length ? context.serviceWorkers() : [await context.waitForEvent("serviceworker")];
  worker.on("console", heard);
  const wallet = await context.newPage(), shot = async n => { if (shots) await wallet.screenshot({ path: join(shots, n + ".png"), fullPage: true }); };
  /** Answer the wallet's next question: the text of it. */
  const window_ = async (title, press) => until("the question " + title, async () => {
    for (const p of opened) if (!p.isClosed() && await p.locator("h1", { hasText: title }).count().catch(() => 0)) {
      opened.splice(opened.indexOf(p), 1);
      const text = await p.locator("main").innerText();
      if (shots) await p.screenshot({ path: join(shots, title.toLowerCase().replaceAll(/\W+/g, "-") + ".png"), fullPage: true });
      await p.getByRole("button", { name: press, exact: true }).click();
      return text;
    }
  });
  await wallet.goto(new URL("/popup.html", worker.url()).href);
  const code = await wallet.locator(".backup").textContent();
  await wallet.locator("input[name=code]").fill(code.split("-").at(-1));
  for (const n of ["passphrase", "again"]) await wallet.locator(`input[name=${n}]`).fill(PASS);
  await wallet.getByRole("button", { name: "Create vault" }).click();
  const address = await wallet.locator(".address").textContent(), me = un58(address);
  await rpc("requestAirdrop", address, 10_000_000_000);
  await wallet.locator("input[name=node]").fill(url);
  await wallet.getByRole("button", { name: "Connect" }).click();
  const pinned = await window_("Pin this network", "Pin it");
  assert(pinned.includes(url) && pinned.includes(named("vault_address_hex")) && pinned.includes(hex(COUNTERS)) && /3 of 4 sign/.test(pinned), pinned);
  const facts = wallet.locator(".facts"), fact = name => facts.locator("dt", { hasText: name }).locator("+ dd").innerText();
  await facts.getByText("On Solana").waitFor();
  assert.match(await fact("On Solana"), /^10 SOL/);
  assert.equal(await fact("Public account"), "none at your address");
  await wallet.locator("summary", { hasText: "Private notes:" }).click();
  await wallet.locator("summary", { hasText: "In the open" }).click();
  await wallet.locator("summary", { hasText: "Accounts that cross" }).click();
  // By its heading, seen or not: a form hides when what it is for is done.
  const form = title => wallet.locator(".act", { has: wallet.locator("h3", { hasText: title }) });
  /** Press the one button of a form, and wait for what comes of it. */
  async function act(title, button, says, ...windows) {
    const f = form(title), t = Date.now(), texts = [];
    await f.getByRole("button", { name: button }).click();
    for (const [heading, press] of windows) texts.push(await window_(heading, press));
    await until(title, async () => { const s = await f.locator(".outcome").innerText(); return s && !s.startsWith("Working"); });
    const s = await f.locator(".outcome").innerText();
    assert.match(s, says);
    step(`${title}: ${s} (${((Date.now() - t) / 1000).toFixed(1)} s)`);
    return texts;
  }
  const noted = async (...texts) => until("the notes " + texts, async () => { const l = await wallet.locator(".notes strong").allInnerTexts(); return texts.every(t => l.includes(t)) && l; });

  const claim = async () => { await wallet.getByRole("button", { name: "Claim" }).first().click(); const t = await window_("Sign a transaction", "Approve"); await until("the claim", async () => !await wallet.getByRole("button", { name: "Claim" }).count()); return t; };
  step("a wallet with a passphrase, funded on Solana and pinned to the network");
  return { context, wallet, opened, window_, code, address, me, facts, fact, form, act, noted, claim, shot };
  }

  const first = await user("first"), { wallet, window_, address, facts, fact, form, act, noted, claim, shot } = first;
  // --- Shielded: notes, a swap proved here, an exit, and its claim on Solana ---
  await act("Test notes", "Get test notes", /Two notes were paid/);
  await noted("5 SOL");
  assert.match(await fact("Last batch"), /checked here: \d of the committee signed it/);
  await form("Swap a private note").locator("input[name=amount]").fill("2");
  const before = await ask("/state");
  const { vault: swapVault } = await ask("/network");
  const submitted = /Proved on this device in \d+ bytes, and paid \d+ units|No confirmed batch|Check settled notes in Activity|Waiting for clearing|lists the order for clearing/;
  const orderResult = async () => {
    const response = swapResponse;
    swapResponse = undefined;
    const { ok } = await swapAnswer(response, to, swapVault, 240_000, true);
    const packet = response.request().postDataJSON();
    assert.ok(packet.flowAdmit && packet.spend && ok.money && ok.goods && ok.money !== ok.goods);
    return until("the exact nullifier and both outputs", async () => {
      const state = await ask("/state");
      return state.of.spent.includes(packet.spend.slice(64, 128)) &&
        [ok.money, ok.goods].every(cm => state.of.leaves.includes(cm)) && state;
    });
  };
  if (before.of.exit?.legs) await form("Swap a private note").locator("input[name=useKeeper]").check();
  const [swap] = await act("Swap a private note", "Swap", submitted, ["Submit a shielded flow order", "Approve"]);
  assert.match(swap, /Gives at most\s+2 SOL, of a shielded note/); assert.match(swap, /a note of 5 SOL; 3 SOL comes back/);
  const after = await orderResult();
  assert(BigInt(after.pool.lamports) > BigInt(before.pool.lamports) && BigInt(after.pool.tokens) < BigInt(before.pool.tokens) && after.of.spent.length > before.of.spent.length, "the node's pool traded, and a nullifier is spent");
  assert(!(await noted("3 SOL")).includes("5 SOL"), "the note that was given is gone");
  const other = b58(fill(0x47));
  await rpc("requestAirdrop", other, 1_000_000_000);
  await form("Take a private note out").locator("input[name=exitAmount]").fill("0.5");
  await form("Take a private note out").locator("input[name=exitTo]").fill(other);
  const [exit] = await act("Take a private note out", "Exit to Solana", /^Done\.$/, ["Take a private note out", "Approve"]);
  assert.match(exit, new RegExp(`Leaves to L1\\s+0\\.5 SOL to ${other}`));
  assert.match(await claim(), new RegExp(`Claim an exit\\s+0\\.5 SOL to ${other}`));
  assert.equal(await balance(other), 1_500_000_000n, "Solana paid the exit");
  step("the exit is settled, claimed by the wallet and paid on Solana");
  await shot("shielded");

  // --- In the open ---
  await act("Open a public account", "Open the account", /^Done\.$/);
  await form("Bring SOL from Solana").locator("input[name=depositAmount]").fill("2");
  const [deposit] = await act("Bring SOL from Solana", "Deposit", /^Done\.$/, ["Sign a transaction", "Approve"]);
  assert.match(deposit, /Deposit into SolanaSquared\s+2 SOL from .* \(you\) through the pinned vault/);
  await until("the deposit", async () => (await fact("Public account")).startsWith("2 SOL"));
  await form("Order in the open").locator("input[name=orderAmount]").fill("0.25");
  const [order] = await act("Order in the open", "Order", /^Filled: \d+ units/, ["Swap with a public pool", "Approve"]);
  assert.match(order, /Gives\s+0\.25 SOL/);
  await until("the order", async () => /^1\.749995 SOL and [\d,]+ units/.test(await fact("Public account")));
  await form("Take SOL back to Solana").locator("input[name=withdrawAmount]").fill("0.75");
  const [withdraw] = await act("Take SOL back to Solana", "Withdraw", /^Done\.$/, ["Approve an update of an account", "Approve"]);
  assert.match(withdraw, /Leaves to L1\s+0\.75 SOL to .* \(you\)/);
  await until("its settlement", () => wallet.getByRole("button", { name: "Claim" }).count());
  const poorer = await balance(address);
  assert.match(await claim(), /Claim an exit\s+0\.75 SOL to .* \(you\)/);
  assert.equal(await balance(address), poorer + 750_000_000n - 5_000n);
  step("the withdrawal is claimed and paid on Solana");
  await shot("open");

  assert.deepEqual(errors, [], "no console or page error in the wallet, its windows, its worker or the page");

  // --- A node, or somebody on the way, that lies ---
  lie = (path, b) => path === "/state" ? b.replace(/"commitment":"../, m => m.slice(0, -2) + (m.endsWith("00") ? "01" : "00")) : b;
  await until("a refusal", async () => /another state than the committee signed/.test(await facts.innerText()));
  assert.equal(await wallet.locator(".notes li").innerText(), "No private notes of yours.", "nothing is said of a state nobody signed");
  // The account's lamports, in the record that opens under the header.
  const at = 2 * (1 + 96 + 5 * 32 + 8), richer = h => h && h.slice(0, at) + (h.slice(at, at + 2) === "ff" ? "fe" : "ff") + h.slice(at + 2);
  lie = (path, b) => { if (!path.startsWith("/light/account/")) return b; const v = JSON.parse(b); for (const k in v.ok?.escape) v.ok.escape[k] = richer(v.ok.escape[k]); return JSON.stringify(v); };
  await until("another", async () => /does not open under the committee's header/.test(await facts.innerText()));
  lie = undefined;
  await until("the truth", async () => /^\d/.test(await fact("Public account")));
  const { batches } = await ask("/state");
  let sentOrders = 0, selectors = 0;
  sent = (path, b) => {
    if (path === "/swap/status") selectors++;
    if (path !== "/swap") return b;
    sentOrders++;
    const v = JSON.parse(b), at = v.spend.length - 40;
    v.spend = v.spend.slice(0, at) + (v.spend[at] === "0" ? "1" : "0") + v.spend.slice(at + 1);
    return JSON.stringify(v);
  };
  await form("Swap a private note").locator("input[name=amount]").fill("1");
  await act("Swap a private note", "Swap", /The node: |No confirmed batch|Submission unconfirmed/, ["Submit a shielded flow order", "Approve"]);
  await assert.rejects(swapAnswer(swapResponse, to, swapVault, 240_000), /Order refused with HTTP 400/);
  swapResponse = undefined;
  assert.equal((await ask("/state")).batches, batches, "no batch was made of a proof with a changed byte");
  // The refusal belongs to the *altered* bytes. The wallet still has
  // no answer for its own packet. Only a read may follow that ambiguity.
  const unresolved = wallet.locator(".activity li.unconfirmed").filter({ hasText: "Private swap" }).first();
  await unresolved.waitFor();
  const prompts = first.opened.length;
  await unresolved.getByRole("button", { name: "Check settled notes" }).click();
  await until("the wallet's read-only reconciliation", async () =>
    /none of them has this order|evidence did not match|No fresh receipt/.test(await wallet.locator("body").innerText()));
  assert.match(await unresolved.innerText(), /Private swap unconfirmed/);
  assert.equal(first.opened.length, prompts, "reconciliation asked for another approval");
  assert.deepEqual([sentOrders, selectors], [1, 0], "the wallet must not repeat a spend or send a selector");
  sent = undefined;
  step("the altered proof was refused and the original packet remains unconfirmed after a read");
  await shot("end");
  // The browser itself writes down each refusal of the node.
  const quiet = [...errors];
  assert(quiet.length <= 1 && quiet.every(e => /status of 400/.test(e)), quiet.join("\n"));
  // --- An account of a Solana program, of another user, goes down, comes home, and the wallet reads both messages and says where it is ---
  const second = await user("second"); await crossing(second);
  async function crossing({ context, wallet, opened, window_, code, address, me, fact, act, claim, form, shot }) {
  await form("Bring SOL from Solana").locator("input[name=depositAmount]").fill("0.2");
  await act("Bring SOL from Solana", "Deposit", /^Done\.$/, ["Sign a transaction", "Approve"]);
  assert.match(await fact("Your account there"), /^0\.2 SOL, as a Solana account/);
  // The counter is made by another app that has the same key, for the wallet signs nothing of a program's own that it cannot read.
  const seed = un(code.replaceAll("-", "").slice(0, 64)), sk = createHash("sha512").update("solana2-wallet/v1/ed25519").update(seed).digest().subarray(0, 32);
  assert.equal(hex(ed25519.getPublicKey(sk)), hex(me), "the test's other app has the wallet's key");
  const counterKey = fill(0xc1), counter = ed25519.getPublicKey(counterKey), HAS = 5_000_000n, vault = un(named("vault_address_hex"));
  const land = async wire => { const s = await rpc("sendTransaction", Buffer.from(wire).toString("base64"), { encoding: "base64" }); assert.equal((await rpc("getSignatureStatuses", [s])).value[0].err, null); };
  const above = async instructions => message(me, un58((await rpc("getLatestBlockhash")).value.blockhash), instructions);
  const count = by => ({ program: COUNTERS, accounts: [[counter, false, true], [me, true, false]], data: [by] });
  const make = await above([{ program: SYSTEM, accounts: [[me, true, true], [counter, true, true]], data: [0, 0, 0, 0, ...le(HAS), ...le(40), ...COUNTERS] }, count(0), count(3)]);
  await land(Uint8Array.from([2, ...ed25519.sign(make, sk), ...ed25519.sign(make, counterKey), ...make]));
  const page = await context.newPage();
  await page.goto("http://127.0.0.1:" + site.address().port + "/");
  await page.waitForFunction(() => window.wallet());
  // With none of its pages in sight, a busy machine leaves the extension waiting for a minute.
  await wallet.bringToFront();
  const connecting = page.evaluate(() => window.connect());
  await window_("Connect", "Allow");
  assert.equal(await connecting, address);
  const signed = async (m, says) => {
    await wallet.bringToFront();
    const s = page.evaluate(h => window.sign(h), hex(unsigned(m)));
    let t = await until("the wallet's window", async () => { for (const h of ["Allow a site to ask", "Sign a transaction"]) for (const p of opened) if (!p.isClosed() && await p.locator("h1", { hasText: h }).count().catch(() => 0)) return h; });
    if (t.startsWith("Allow")) await window_(t, "Allow");
    t = await window_("Sign a transaction", "Approve");
    for (const x of says) assert.match(t, x);
    return un(await s);
  };
  const places = wallet.locator("dl.crossing"), where = async says => {
    await wallet.locator("input[name=crossing]").fill(b58(counter));
    let read = "";
    await until("the account " + says, async () => { await wallet.getByRole("button", { name: "Look" }).click(); await places.locator("dd").first().waitFor(); return says.test(read = await places.innerText()); })
      .catch(e => { throw new Error(e.message.split("\n")[0] + ". The wallet last said: " + read); });
    return read;
  };
  await where(/On Solana\./);
  const [signs, bump] = pda(COUNTERS, "crossing"), [shell] = pda(BRIDGE, "SSQSHELL", counter), [mover] = pda(BRIDGE, "SSQMOVER", vault, COUNTERS), ro = k => [k, false, false], rw = k => [k, false, true];
  const taken = Buffer.from((await rpc("getAccountInfo", b58(vault), { encoding: "base64" })).value.data[0], "base64"), V_DEPOSITS = 170 + 116 + 50 + 32 + 8;
  const [entry] = pda(BRIDGE, "SSQDEPST", vault, taken.subarray(V_DEPOSITS, V_DEPOSITS + 8)), TAG = [...new TextEncoder().encode("SSQcross")];
  await land(await signed(await above([{ program: COUNTERS, data: [...TAG, 0, bump], accounts: [rw(counter), ro(signs), [me, true, true], rw(shell), rw(vault), ro(mover), rw(entry), ro(SYSTEM), ro(BRIDGE), [me, true, false]] }]),
    [/Sends an account to SolanaSquared\s+\S+ of program/, /Lends rent/]));
  const down = await where(/On Solana²/);
  const three = hex(me) + "0300000000000000";
  assert(down.includes("40 bytes") && down.includes(three) && down.includes("away, departure"), down);
  step("a counter went down with its bytes, which the committee's header has");
  await shot("crossing");

  // Below, one message: the program gives the account up, and the bridge sends it home.
  const { number } = await ask("/light/account/" + hex(counter)), lifetime = Uint8Array.from([...un((await ask("/network")).solana).subarray(0, 24), ...le(1)]);
  // The marked digest is the ledger's own word for the account, which its light proof opens at.
  const opening = (await ask("/light/account/" + hex(counter))).escape.self, home = un(opening.slice(2 * (1 + 96 + 32), 2 * (1 + 96 + 64)));
  assert.equal(typeof number, "string");
  const leave = message(me, lifetime, [{ program: COUNTERS, data: [...TAG, 0, bump], accounts: [rw(counter), ro(signs), [me, true, true], ro(SYSTEM), ro(BELOW), ro(SYSTEM), ro(SYSTEM), ro(SYSTEM), ro(BELOW), [me, true, true]] },
    { program: BELOW, data: [4, ...le(HAS), ...home], accounts: [rw(counter)] }]);
  const wire = await signed(leave, [/Runs in\s+the pinned SolanaSquared instance/, /Gives an account up to go home/, /Sends an account home/]);
  const { seq } = await ask("/submit", { kind: "message", message_hex: hex(leave), signatures_hex: [hex(wire.subarray(1, 65))] });
  await until("its settlement", async () => (await ask("/light/batch/" + seq).catch(() => ({}))).settled);
  console.log(run("claim", "--manifest", join(net, "network.toml"), "--payer-key", join(net, "keys/payer.key"), "--seq", String(seq)).trim());
  await where(/Back on Solana, for its program to fetch/);
  // Who landed it is asked for too, for it may have paid for its growth.
  const payer = ed25519.getPublicKey(await payerSeed());
  await land(await signed(await above([{ program: COUNTERS, data: [...TAG, 1, bump], accounts: [rw(counter), ro(signs), rw(shell), rw(me), rw(payer), ro(BRIDGE)] }]), [/Fetches an account that came home/]));
  await where(/On Solana\./);
  step("and came home, signed for by the wallet each time");
  await form("Take SOL back to Solana").locator("input[name=withdrawAmount]").fill("0.15");
  const [taken_] = await act("Take SOL back to Solana", "Withdraw", /^Done\.$/, ["Sign a transaction", "Approve"]);
  assert.match(taken_, /Exit\s+0\.15 SOL from .* \(you\) to the address above .* \(you\)/);
  await until("its settlement", () => wallet.getByRole("button", { name: "Claim" }).count());
  await claim();
  step("the other user's lamports are home as well");
  async function payerSeed() { const t = await readFile(join(net, "keys/payer.key"), "utf8"); return t.trim().startsWith("[") ? Uint8Array.from(JSON.parse(t)).subarray(0, 32) : un(t.trim().slice(0, 64)); }
  }

  assert.deepEqual(errors, quiet, "nor in the other user's, nor on the page");
  step("no error on any console");
  console.log("The wallet, a live network of processes" + (RELAY ? " through two relays" : "") + ", and Solana agree: ok");
} catch (e) {
  console.error("unanswered by the node: " + ([...open.values()].join("; ") || "nothing"));
  for (const c of contexts) for (const p of c.pages()) console.error(`--- ${p.url()}\n${await p.locator("body").innerText({ timeout: 1000 }).catch(String)}`);
  throw e;
} finally {
  await Promise.race([Promise.allSettled(contexts.map(c => c.close())), new Promise(r => setTimeout(r, 5000))]);
  down();
  for (const x of [site, between]) { x.close(); x.closeAllConnections(); }
  await rm(tmp, { recursive: true, force: true, maxRetries: 5 });
}
process.exit(process.exitCode ?? 0);
