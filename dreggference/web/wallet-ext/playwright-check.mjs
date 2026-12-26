// The unpacked extension in Chromium, and the embedded provider in a browser without it, used by a dApp that knows only the Wallet
// Standard. Signatures are checked here with @noble, outside the wallet.
//   NODE_PATH=~/tools/playwright/node_modules node wallet-ext/playwright-check.mjs [--wasm DIR] [--shots DIR]
import assert from "node:assert/strict";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { createServer } from "node:http";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { ed25519 } from "@noble/curves/ed25519.js";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { ml_dsa65 } from "@noble/post-quantum/ml-dsa.js";
import { build } from "esbuild";
import { buildExtension } from "./build.mjs";
import { base58 } from "./src/wire.ts";

const { chromium } = createRequire(import.meta.url)("playwright");
const here = fileURLToPath(new URL(".", import.meta.url)), arg = n => process.argv.includes(n) ? process.argv[process.argv.indexOf(n) + 1] : undefined;
const tmp = await mkdtemp(join(tmpdir(), "cipherclerk-")), extension = (await buildExtension(join(tmp, "ext"), arg("--wasm"))).chrome;
const un = h => Uint8Array.from(Buffer.from(h, "hex")), hex = b => Buffer.from(b).toString("hex"), fill = (n, v) => hex(new Uint8Array(n).fill(v)), le = n => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(n)); return hex(b); };
const CTX = new TextEncoder().encode("dregg/pq-wallet/v1");
const light = JSON.parse(await readFile(here + "fixtures/light.json", "utf8"));
const guardian = Object.fromEntries((await readFile(here + "fixtures/guardian.txt", "utf8")).split("\n").filter(l => l && l[0] !== "#").map(l => l.split(" ")));

const bundle = async contents => (await build({ stdin: { contents, resolveDir: here, loader: "ts" }, bundle: true, write: false, format: "iife", target: "es2022" })).outputFiles[0].text;
const dapp = `import { getWallets } from "@wallet-standard/core";
  const wallets = getWallets(); window.found = () => wallets.get().filter(w => w.name === "Solana² Cipherclerk"); window.changes = [];
  const plain = v => v instanceof Uint8Array ? Array.from(v, x => x.toString(16).padStart(2, "0")).join("") : Array.isArray(v) ? v.map(plain) : v && typeof v === "object" ? Object.fromEntries(Object.entries(v).map(([k, x]) => [k, plain(x)])) : v;
  const un = h => Uint8Array.from(h.match(/../g) ?? [], x => parseInt(x, 16));
  let w; window.ask = async (what, x) => {
    if (!w) { w = window.found()[0]; w.features["standard:events"].on("change", c => window.changes.push(c.accounts.length)); }
    const f = w.features, account = w.accounts[0];
    try { switch (what) {
      case "connect": return plain((await f["standard:connect"].connect(x)).accounts.map(a => ({ address: a.address, publicKey: a.publicKey })));
      case "disconnect": await f["standard:disconnect"].disconnect(); return w.accounts.length;
      case "message": return plain((await f["solana:signMessage"].signMessage({ account, message: un(x) }))[0]);
      case "transaction": return plain((await f["solana:signTransaction"].signTransaction({ account, transaction: un(x.wire), chain: x.chain }))[0]);
      case "intent": return plain((await f["solanasquared:signPqLeg"].signPqLeg({ account, request: x }))[0]);
      case "device": return plain(f["solanasquared:signPqLeg"].device(account));
      case "recovery": return await f["solanasquared:signPqLeg"].verifyRecovery(x);
      case "light": return await f["solanasquared:verifyZodaLight"].verifyZodaLight({ package: un(x) });
      case "network": return f["solanasquared:verifyZodaLight"].network();
      case "address": return plain(await f["solanasquared:receive"].address(BigInt(x)));
      case "notes": return await f["solanasquared:shielded"].notes(x);
      case "swap": return plain(await f["solanasquared:shielded"].swap({ account, ...x, amount: BigInt(x.amount), least: BigInt(x.least), until: 99n }));
      case "exit": return plain(await f["solanasquared:shielded"].exit({ account, of: x.of, to: un(x.to), lamports: BigInt(x.lamports), fee: 5000n }));
      case "disclose": return await f["solanasquared:disclose"].disclose(x);
    } } catch (e) { return { error: e.message }; }
  };`;
const files = { "/cipherclerk.js": [await readFile(extension + "/cipherclerk.js"), "text/javascript"], "/dapp.js": [await bundle(dapp), "text/javascript"], "/style.css": [await readFile(here + "style.css"), "text/css"], "/wallet.wasm": [await readFile(extension + "/wallet.wasm"), "application/wasm"], "/prover.wasm": [await readFile(extension + "/prover.wasm"), "application/wasm"],
  "/embedded.js": [await bundle(`import { installEmbedded } from "./src/embedded.ts";
    window.ready = fetch("/style.css").then(r => r.text()).then(style => { window.keeper = installEmbedded({ wasm: "/wallet.wasm", prover: "/prover.wasm", style }).keeper; }); ` + dapp), "text/javascript"] };
const server = createServer((q, s) => {
  const f = files[q.url];
  if (f) return s.setHeader("content-type", f[1]).end(f[0]);
  s.setHeader("content-type", "text/html").end(`<!doctype html><title>dApp</title><script src="${q.url === "/embedded" ? "/embedded.js" : "/dapp.js"}"></script>`);
});
await new Promise(r => server.listen(0, "127.0.0.1", r));
const site = "http://127.0.0.1:" + server.address().port;
const began = Date.now(), step = s => { if (process.argv.includes("--steps")) console.log(((Date.now() - began) / 1000).toFixed(1) + " s", s); };
const PASS = "correct horse battery", said = [];
const ask = (page, what, x) => page.evaluate(([w, x]) => window.ask(w, x), [what, x]);

const vault = light.anchor.slice(16, 80);
/** The Solana of the pinned network: which cluster it is, and the one blockhash that is recent there. */
const DEVNET = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG", RECENT = base58(fill(32, 9)), rpc = createServer(async (q, s) => {
  s.setHeader("access-control-allow-origin", "*").setHeader("access-control-allow-headers", "content-type");
  if (q.method === "OPTIONS") return s.end();
  let body = ""; for await (const x of q) body += x;
  const { method, params } = JSON.parse(body), result = method === "getGenesisHash" ? DEVNET : method === "isBlockhashValid" ? { context: {}, value: params[0] === RECENT } : undefined;
  s.setHeader("content-type", "application/json").end(JSON.stringify(result === undefined ? { error: { code: -32601, message: "not played" } } : { jsonrpc: "2.0", id: 1, result }));
});
await new Promise(r => rpc.listen(0, "127.0.0.1", r));
/** The network's node, as far as an order needs it: it keeps what it is handed, and answers that the order waits. */
const handed = [], keeper = createServer(async (q, s) => {
  s.setHeader("access-control-allow-origin", "*").setHeader("access-control-allow-headers", "content-type");
  if (q.method === "OPTIONS") return s.end();
  let body = ""; for await (const x of q) body += x;
  if (q.url !== "/swap") { s.statusCode = 404; return s.end(JSON.stringify({ error: "not played" })); }
  handed.push(JSON.parse(body));
  s.setHeader("content-type", "application/json").end(JSON.stringify({ waits: true, until: "99", met: false }));
});
await new Promise(r => keeper.listen(0, "127.0.0.1", r));
const flow = { ...JSON.parse(await readFile(here + "fixtures/flow.json", "utf8")), keeper: "sequencer" };
const network = { name: "Test instance", flow, rpc: "http://127.0.0.1:" + rpc.address().port, sequencer: "http://127.0.0.1:" + keeper.address().port, bridge: fill(32, 97), vault, chain: fill(50, 11), instance: fill(32, 10), anchor: light.anchor };
/** One instruction, from a wallet that pays for it: `accounts` index [payer, 7…, vault, program]. */
function transaction(payer, program, data, accounts) {
  const n = data.length / 2, len = n < 128 ? [n] : [n & 127 | 128, n >> 7];
  const m = "01000104" + payer + fill(32, 7) + vault + program + fill(32, 9) + "0103" + hex([accounts.length, ...accounts, ...len]) + data;
  return { message: m, wire: "01" + fill(64, 0) + m };
}
const transfer = (payer, lamports) => transaction(payer, fill(32, 0), "02000000" + le(lamports), [0, 1]);
const key = fill(32, 2) + fill(18, 0);
const legOf = device => ({ leg: { ledger: "step", scheme: "ml-dsa-65", under: { devices: { need: 1, devices: [device] } }, key, nonce: "3", slot: "4", state: { same: fill(50, 0) },
  deltas: [{ asset: "0", delta: "-5000" }], tx: { step: { salt: fill(32, 1), exits: [{ to: fill(32, 5), lamports: "5000" }], keys: [fill(32, 2)] } } } });
/** The root of a tree of four children a node, of `leaves` and then nothing. */
const rootOf = (leaves, depth) => {
  let l = [...leaves], none = fill(32, 0);
  for (let d = 0; d < depth; d++) {
    while (l.length === 0 || l.length % 4) l.push(none);
    l = Array.from({ length: l.length / 4 }, (_, i) => hex(one("DRGPQN1", ...l.slice(4 * i, 4 * i + 4))));
    none = hex(one("DRGPQN1", none, none, none, none));
  }
  return l[0];
};
const one = (tag, ...parts) => turboshake256(Buffer.concat([Buffer.from(tag), ...parts.map(un)]), { D: 0x1f, dkLen: 32 });

async function setup(root) {
  const code = await root.locator(".backup").textContent();
  await root.locator("input[name=code]").fill("000000");
  await root.locator("input[name=passphrase]").fill(PASS);
  await root.locator("input[name=again]").fill(PASS);
  await root.getByRole("button", { name: "Create vault" }).click();
  await root.getByText("not the last group").waitFor();
  await root.locator("input[name=code]").fill(code.split("-").at(-1));
  return code;
}
const shots = arg("--shots");
let context, browser;
process.on("uncaughtException", e => { console.error(e); process.exit(1); });
try {
  context = await chromium.launchPersistentContext(join(tmp, "profile"), { channel: "chromium", headless: true, viewport: null,
    args: ["--disable-extensions-except=" + extension, "--load-extension=" + extension] });
  context.setDefaultTimeout(30_000);
  const [worker] = context.serviceWorkers().length ? context.serviceWorkers() : [await context.waitForEvent("serviceworker")], base = new URL("/", worker.url()).href, id = new URL(base).host;
  /** Answer the windows that `run` opens, one after another: each step is a function of the window. */
  async function answering(run, ...steps) {
    let next = context.waitForEvent("page");
    next.catch(() => {});
    await toolbar.bringToFront();
    const result = run();
    // A step that fails is the failure to report, not what it leaves waiting.
    let over = false, early;
    result.then(r => { over = true; early = r; }, () => {});
    for (const [i, step] of steps.entries()) {
      const w = await next.catch(e => { throw over ? new Error("answered before the user was: " + JSON.stringify(early)) : e; });
      if (i + 1 < steps.length) (next = context.waitForEvent("page")).catch(() => {});
      await w.locator("h1").waitFor();
      assert.match(w.url(), new RegExp(`^${base}[a-z-]+\\.html\\?request=[0-9a-f]{64}$`), "a window's URL says nothing");
      if (shots) await w.screenshot({ path: join(shots, `${String(answering.n = (answering.n ?? 0) + 1).padStart(2, "0")}.png`), fullPage: true });
      await step(w);
    }
    return result;
  }
  const press = name => async w => { said.push(await w.locator("main").innerText()); await w.getByRole("button", { name, exact: true }).click(); };
  step("browser");
  // A page of the wallet is in sight whenever a site asks: with none, a busy machine leaves the extension's worker waiting for a minute.
  const toolbar = await context.newPage();
  // The calls of a GPU that a prover's module imports, for the check's own loading of it.
  await toolbar.addInitScript(() => { window.noGpu = { dregg_gpu: Object.fromEntries(["code_and_tree", "multiply", "factor", "grind"].map(n => [n, () => { throw new Error("There is no GPU here."); }])) }; });
  await toolbar.goto(base + "popup.html");
  const page = await context.newPage();
  await page.goto(site + "/");
  await page.waitForFunction(() => window.found().length === 1);
  assert.deepEqual(await ask(page, "connect", { silent: true }), []);

  // --- The vault ---
  step('The vault');
  await toolbar.bringToFront();
  const backup = (await setup(toolbar)).replaceAll("-", "");
  await toolbar.getByRole("button", { name: "Create vault" }).click();
  await toolbar.locator(".address").waitFor();
  const stored = await toolbar.evaluate(async () => JSON.stringify([await chrome.storage.local.get(null), await chrome.storage.session.get(null)]));
  const [local, session] = JSON.parse(stored);
  assert.deepEqual([Object.keys(local), session], [["vault"], {}]);
  assert.equal(local.vault.iterations, 600_000);
  for (const secret of [backup.slice(0, 64), Buffer.from(un(backup.slice(0, 64))).toString("base64").slice(0, 40), PASS]) assert(!stored.includes(secret), "no secret is stored");

  // --- The network ---
  step('The network');
  const setNetwork = async n => {
    if (!await toolbar.locator("textarea[name=network]").isVisible()) await toolbar.getByText("Network", { exact: true }).click();
    await toolbar.locator("textarea[name=network]").fill(JSON.stringify(n));
    await toolbar.getByRole("button", { name: "Review the change" }).click();
  };
  await answering(() => setNetwork(network), press("Pin it"));
  await toolbar.getByText("Pinned.").waitFor();
  assert.match(said.at(-1), /3 of 4 sign, in epoch 0/);
  await answering(() => setNetwork({ ...network, sequencer: "https://evil.example/" }), press("Keep the old one"));
  await toolbar.getByText("Not changed.").waitFor();
  assert(said.at(-1).includes(network.sequencer) && said.at(-1).includes("https://evil.example") && !said.at(-1).includes(network.rpc), "old and new, of what changes");
  await setNetwork({ ...network, vault: fill(32, 1) });
  await toolbar.getByText("of another vault").waitFor();

  // --- Connecting and texts ---
  step('Connecting and texts');
  assert.match((await answering(() => ask(page, "connect"), press("Decline"))).error, /declined/);
  assert.match((await ask(page, "light", light.package)).error, /Connect this site first/);
  const [account] = await answering(() => ask(page, "connect"), press("Allow"));
  assert.equal((await ask(page, "network")).vault, vault);
  const text = Buffer.from("hello from a dApp").toString("hex");
  const m = await answering(() => ask(page, "message", text), press("Allow"), press("Approve"));
  assert(ed25519.verify(un(m.signature), un(text), un(account.publicKey)));
  assert(said.at(-1).includes(site) && said.at(-1).includes("hello from a dApp"));

  // --- Forged answers ---
  step('Forged answers');
  const cdp = await context.newCDPSession(page), worlds = [];
  cdp.on("Runtime.executionContextCreated", e => worlds.push(e.context));
  await cdp.send("Runtime.enable");
  const isolated = worlds.find(c => c.auxData?.type === "isolated" && c.origin.includes(id)) ?? worlds.find(c => c.auxData?.isDefault === false);
  const forge = async message => (await cdp.send("Runtime.evaluate", { contextId: isolated.id, awaitPromise: true, returnByValue: true,
    expression: `chrome.runtime.sendMessage(${JSON.stringify({ channel: "solana2-cipherclerk/2", ...message })})` })).result.value;
  assert.equal((await cdp.send("Runtime.evaluate", { contextId: isolated.id, returnByValue: true, expression: "chrome.runtime.id" })).result.value, id, "this is the content script's world");
  let done = false;
  const wanted = answering(() => ask(page, "message", text).then(r => { done = true; return r; }), async w => {
    const request = new URL(w.url()).searchParams.get("request"), shown = await w.locator(".digest").textContent();
    for (const forged of [{ answer: shown }, { answer: true, token: "0".repeat(64) }, { claim: true }, { attempt: {}, token: "" }]) {
      assert.match((await forge({ to: "decisions", request, ...forged })).error, /no longer waiting/);
    }
    for (const type of ["intentConfirmation", "originPermissionDecision", "disclosureDecision", "unlockDecision"]) {
      assert.equal(await forge({ to: undefined, type, confirmed: true, granted: true, authorized: true }) ?? null, null);
    }
    for (const own of [{ do: "state" }, { do: "lock" }, { do: "network", network }, { do: "create", backup: "", passphrase: "" }]) assert.match((await forge({ to: "wallet", ...own })).error, /own page/);
    await new Promise(r => setTimeout(r, 300));
    assert.equal(done, false, "the question still waits for the user");
    // Nor does a click the page's or the window's scripts make.
    await w.evaluate(() => { for (const b of document.querySelectorAll("button")) b.click(); });
    await new Promise(r => setTimeout(r, 200));
    assert.equal(done, false);
    await w.getByRole("button", { name: "Decline" }).click();
  });
  assert.match((await wanted).error, /declined/);

  // --- Transactions ---
  step('Transactions');
  const pub = account.publicKey, t = transfer(pub, 1_234_000_000n);
  const signed = await answering(() => ask(page, "transaction", { wire: t.wire, chain: "solana:devnet" }), press("Allow"), press("Approve"));
  assert.equal(signed.signedTransaction.slice(130), t.message);
  assert(ed25519.verify(un(signed.signedTransaction.slice(2, 130)), un(t.message), un(pub)));
  assert.match(said.at(-1), /Transfer\s+1\.234 SOL from .* \(you\) to/);
  assert.match((await ask(page, "transaction", { wire: t.wire, chain: "solana:mainnet" })).error, /test networks only/);
  assert.match((await ask(page, "transaction", { wire: t.wire })).error, /does not say which network/);
  // One that is named for the pinned network, with the blockhash of another.
  const theirs = t.message.replace(fill(32, 9), fill(32, 8)), elsewhere = await ask(page, "transaction", { wire: t.wire.replace(t.message, theirs), chain: "solana:devnet" });
  assert.match(elsewhere.error, /not for the Solana of the pinned network/);
  assert.match((await ask(page, "transaction", { wire: t.wire, chain: "solana:localnet" })).error, /pinned network is on solana:devnet/);
  const refused = async (run, why) => {
    const r = await answering(run, async w => {
      assert.match(await w.locator("h1").textContent(), /This request cannot be signed/);
      assert.deepEqual(await w.getByRole("button").allTextContents(), ["Close"], "there is nothing to approve");
      await press("Close")(w);
    });
    assert.match(r.error, why);
  };
  await refused(() => ask(page, "transaction", { wire: transaction(pub, fill(32, 66), "00", [0, 1]).wire, chain: "solana:devnet" }), /does not read/);
  await refused(() => ask(page, "message", t.message), /is a Solana transaction/);
  const deposit = transaction(pub, network.bridge, "21" + le(2_000_000_000n) + fill(32, 5) + fill(18, 0), [0, 2, 1, 1]);
  await answering(() => ask(page, "transaction", { wire: deposit.wire, chain: "solana:devnet" }), press("Approve"));
  assert.match(said.at(-1), /Deposit into SolanaSquared\s+2 SOL/);

  // --- Post-quantum legs ---
  step('Post-quantum legs');
  const { digest: device } = await ask(page, "device"), leg = legOf(device);
  const s = await answering(() => ask(page, "intent", leg), press("Allow"), press("Approve"));
  assert(ml_dsa65.verify(un(s.signature), un(s.signedDigest), un(s.publicKey), { context: CTX }));
  assert(!ml_dsa65.verify(un(s.signature), un(s.signedDigest), un(s.publicKey)), "the signature is bound to the wallet's context");
  assert(said.at(-1).includes(s.signedDigest), "the digest that was shown is the one signed");
  assert.match(said.at(-1), /Leaves to L1\s+0\.000005 SOL to LbUiWL3xVV8hTFYBVdbTNrpDo41NKS6o3LHHuDzjfcY/);
  const blind = structuredClone(leg); blind.leg.tx.step.keys = [fill(32, 3)];
  await refused(() => ask(page, "intent", blind), /does not touch the account/);
  const bare = structuredClone(leg); bare.leg.tx = fill(50, 1);
  assert.match((await ask(page, "intent", bare)).error, /not a request this wallet knows/i);
  // The next key of a treasury, for a .zolean upgrade.
  await answering(() => ask(page, "intent", { handover: { ledger: "step", scheme: "ed25519", key, nonce: "9", next: { treasury: { interface: fill(50, 1), unit: "5000", count: "4", circuit: fill(50, 2), owner: pub } } } }), press("Approve"));
  assert.match(said.at(-1), /at most 20000 lamports[\s\S]*\.zolean proof/);
  // A guarded account, frozen by one of its two devices.
  const devices = { keys: [device, fill(50, 3)], need: 2, freeze: 1 }, r1 = guardian.release1, policy = { guardians: [{ member: 9, chainId: "77", epoch: "3", count: 5, root: guardian.root }],
    posters: [device], recovery: { threshold: { need: 2, of: [{ guardian: 0 }, { after: "100" }] } }, delay: "20" };
  const before = lane => ({ devices, keysetEpoch: "1", freezeEpoch: "2", frozen: false, slots: [{ count: "2", request: { lane, devices, postedAt: "50" } }] });
  await answering(() => ask(page, "intent", { guarded: { ledger: "step", key, nonce: "1", slot: "100", policy, before: before("1"), move: "freeze", deltas: [], tx: { step: { salt: fill(32, 1), exits: [], keys: [fill(32, 2)] } } } }), press("Approve"));
  assert.match(said.at(-1), /The freeze epoch becomes 3/);

  // --- The light client, in this browser's WebAssembly ---
  step('The light client');
  const checked = await ask(page, "light", light.package);
  assert.deepEqual([checked.seq, checked.signers, checked.handoffs, checked.soundnessBits], ["41", 3, 2, 128], JSON.stringify(checked).slice(0, 300));
  const bytes = light.package.length / 2, at = i => light.package.slice(0, 2 * i) + (light.package.slice(2 * i, 2 * i + 2) === "00" ? "01" : "00") + light.package.slice(2 * i + 2);
  for (const [i, why] of [[60, /hand-offs/], [1200, /quorum|hand-offs|epoch/], [bytes - 5000, /does not open/], [bytes - 100, /does not open/]]) assert.match((await ask(page, "light", at(i))).error, why, "byte " + i);
  const times = await toolbar.evaluate(async light => {
    const x = (await WebAssembly.instantiate(await (await fetch("wallet.wasm")).arrayBuffer(), {})).instance.exports, un = h => Uint8Array.from(h.match(/../g), c => parseInt(c, 16));
    const put = b => { const p = x.ssq_alloc(b.length); new Uint8Array(x.memory.buffer, p, b.length).set(b); return p; };
    const request = new TextEncoder().encode(JSON.stringify({ verifyLight: { anchor: light.anchor } })), blob = un(light.package), out = [];
    for (let i = 0; i < 60; i++) {
      const a = put(request), b = put(blob), t = performance.now(), r = x.ssq_call(a, request.length, b, blob.length);
      out.push(performance.now() - t);
      x.ssq_free(Number(r >> 32n), Number(r & 0xffffffffn));
    }
    return out;
  }, light);
  const warm = times.slice(1).sort((a, b) => a - b), best = warm[0], median = warm[29];

  // --- Guardians ---
  step('Guardians');
  const recovery = (lane, seed = r1.slice(0, 128)) => ({ policy, before: before(lane), poster: 0, slot: "150",
    releases: [{ guardian: 0, seed, keyHash: r1.slice(128, 192), index: 1, siblings: [192, 256, 320].map(i => r1.slice(i, i + 64)) }] });
  assert.equal((await ask(page, "recovery", recovery("1"))).why, null);
  assert.match((await ask(page, "recovery", recovery("2"))).why, /do not satisfy/);
  await toolbar.getByText("Guardian recovery", { exact: true }).click();
  for (const [r, says] of [[recovery("1"), "Anyone may finish this recovery"], [recovery("1", fill(64, 6)), "Release 1 does not count"]]) {
    await toolbar.locator("textarea[name=recovery]").fill(JSON.stringify(r));
    await toolbar.getByRole("button", { name: "Check the releases" }).click();
    await toolbar.getByText(says).waitFor();
  }

  // --- Notes: an address, a payment to it, and what a site may learn of the note ---
  step('Notes: an address');
  const to = await answering(() => ask(page, "address", "5"), press("Allow"));
  const pay = (address, amount, asset = "0", random = "04") => toolbar.evaluate(async ([address, amount, asset, random]) => {
    const x = (await WebAssembly.instantiate(await (await fetch("wallet.wasm")).arrayBuffer(), {})).instance.exports;
    const b = new TextEncoder().encode(JSON.stringify({ pay: { address, note: { asset, amount }, random: random.repeat(32) } })), p = x.ssq_alloc(b.length);
    new Uint8Array(x.memory.buffer, p, b.length).set(b);
    const r = x.ssq_call(p, b.length, x.ssq_alloc(0), 0);
    return JSON.parse(new TextDecoder().decode(new Uint8Array(x.memory.buffer, Number(r >> 32n), Number(r & 0xffffffffn)))).ok;
  }, [address, amount, asset, random]);
  const record = { ...await pay(to.address, "77123"), leafIndex: "0" }, spare = { ...await pay(to.address, "88", "0", "09"), leafIndex: "0" };
  // An account with two notes of this wallet, at 2 and 3. The one at 3 is in the bad set.
  const leaves = [fill(32, 1), fill(32, 2), record.commitment, spare.commitment], clean = leaves.map((cm, i) => [String(i), cm]);
  const roots = { cleanRoot: rootOf(clean.map(([i, cm]) => hex(one("DRGPOI/CLN/v1", le(i), cm))), 6), badGapRoot: rootOf([["0", "4"], ["4", "18446744073709551615"]].map(([lo, hi]) => hex(one("DRGPOI/GAP/v1", le(lo), le(hi)))), 6) };
  const about = { challenge: fill(32, 1), expires: String(Math.floor(Date.now() / 1000) + 600), sets: { depth: 6, clean, bad: ["3"] }, ...roots,
    of: { account: fill(32, 0xc5), asset: "7", pool: fill(32, 0xb0) + fill(18, 0), slack: ["4096", "4096"], floor: "1000", epochSlots: "16", exit: { verifier: fill(32, 0xe5), key: fill(32, 0xe6), tier: "1" }, profile: "everyday80", leaves, spent: [], records: [record, spare] } };
  const choose = (label, says) => async w => {
    assert(await w.getByRole("button", { name: "Show this" }).isDisabled(), "nothing is shown until it is chosen");
    await w.getByLabel(label).first().click();
    await w.getByText(says).waitFor();
    await press("Show this")(w);
  };
  const innocent = await answering(() => ask(page, "disclose", about), press("Allow"), async w => {
    assert.equal(await w.getByLabel("not which").count(), 1, "the note in the bad set is not shown to be clean");
    await choose("not which", "that you hold a note of the clean set")(w);
  });
  assert.equal(innocent.statement?.audience, site, innocent.error);
  const shows = JSON.stringify(innocent);
  assert(!shows.includes(record.commitment) && !shows.includes(le(77123)) && !JSON.stringify(innocent.statement).includes("77123") && innocent.publicKey === null, "not which note, not its amount, and no key of the wallet");
  /** A reader's check, by the modules alone. */
  const holds = d => toolbar.evaluate(async d => {
    const load = async f => (await WebAssembly.instantiate(await (await fetch(f)).arrayBuffer(), window.noGpu)).instance.exports, x = await load("wallet.wasm"), y = await load("prover.wasm");
    const put = (m, b) => { const p = m.ssq_alloc(b.length); new Uint8Array(m.memory.buffer, p, b.length).set(b); return p; }, got = (m, r) => new Uint8Array(m.memory.buffer, Number(r >> 32n), Number(r & 0xffffffffn));
    const b = new TextEncoder().encode(JSON.stringify({ verifyDisclosure: { disclosure: d } })), v = JSON.parse(new TextDecoder().decode(got(x, x.ssq_call(put(x, b), b.length, x.ssq_alloc(0), 0))));
    if (v.error) return v.error;
    return v.ok.checks.every(c => { const b = Uint8Array.from(c.match(/../g), h => parseInt(h, 16)); return got(y, y.ssq_check(put(y, b), b.length))[0] === 0; });
  }, d);
  assert.equal(await holds(innocent), true);
  assert.equal(await holds({ ...innocent, statement: { ...innocent.statement, challenge: fill(32, 2) } }), false, "it is for one challenge");
  const whole = await answering(() => ask(page, "disclose", about), choose("Show the whole note", "Learns the whole of"));
  assert.equal(whole.statement.openings[0].amount, "77123");
  assert.equal(whole.signature.length, 2 * 3309);
  assert.match((await answering(() => ask(page, "disclose", about), press("Decline"))).error, /declined/);

  // --- Shielded notes, spent by a proof made in the extension ---
  const asked = Date.now();
  step('Shielded notes');
  const mineNotes = [await pay(to.address, "5000000000", "0", "05"), await pay(to.address, "3000000000", "0", "06"), await pay(to.address, "900", "7", "07")];
  const of = { account: fill(32, 0xc5), asset: "7", pool: fill(32, 0xb0) + fill(18, 0), slack: ["4096", "4096"], floor: "1000", epochSlots: "16", exit: { verifier: fill(32, 0xe5), key: fill(32, 0xe6), tier: "1" }, profile: "everyday80",
    leaves: [fill(32, 1), fill(32, 2), ...mineNotes.map(r => r.commitment)], spent: [], records: mineNotes };
  // From another tab: a tab may ask 30 times a minute.
  const other = await context.newPage();
  await other.goto(site + "/");
  await other.waitForFunction(() => window.found().length === 1);
  await ask(other, "connect");
  assert.match((await ask(other, "disclose", { ...about, of: { ...about.of, records: [] } })).error, /None of these notes/);
  const notes = await answering(() => ask(other, "notes", of), press("Allow"));
  assert.deepEqual(notes.map(n => [n.leafIndex, n.asset, n.amount, n.spent]), [["2", "0", "5000000000", false], ["3", "0", "3000000000", false], ["4", "7", "900", false]]);
  const swap = { of, useKeeper: true, sell: false, amount: "2500000000", least: "400" };
  let approved;
  const proved = await answering(() => ask(other, "swap", swap), press("Allow"), async w => { await press("Approve")(w); approved = performance.now(); });
  const swapTook = performance.now() - approved;
  for (const says of [/Gives at most\s+2\.5 SOL/, /For at least\s+400 base units of asset 7/, /Paid to\s+a new address of this wallet/, /a note of 3 SOL; 0\.5 SOL comes back/, /until slot 99/]) assert.match(said.at(-1), says);
  // The keeper that the wallet has pinned gets the order, and the page only the proof of its spend and which nullifier it has.
  assert.equal(proved.error, undefined);
  const part = i => proved.spend.slice(64 * i, 64 * i + 64), order = handed.at(-1);
  assert.deepEqual([handed.length, order.spend, order.until, order.venueId, proved.settled], [1, proved.spend, "99", of.pool.slice(0, 64), { waits: true, until: "99", met: false }]);
  // The spend makes the escrow that the ciphertext and the payout's record name, and the change.
  assert.deepEqual([part(1), part(3), part(4)], [proved.nullifier, order.payout.commitment, order.change.commitment]);
  assert(order.flowCiphertext.includes(part(3)) && order.keeperCap.length > 0 && order.flowAdmit.length > 0);
  for (const kept of [order.keeperCap, order.flowCiphertext, order.payout.ciphertext]) assert(!JSON.stringify(proved).includes(kept), "the page is not told the order");
  assert(!JSON.stringify(proved).includes(mineNotes[1].commitment), "which note it was, the page is not told");
  assert.match((await answering(() => ask(other, "swap", swap), press("Decline"))).error, /declined/);
  // What the wallet cannot make sense of is refused with no way to approve, and nothing is proved.
  for (const [bad, why] of [[{ least: "0" }, /without a limit/], [{ amount: "5000000001" }, /no unspent note/], [{ of: { ...of, leaves: of.leaves.slice(0, 2) } }, /no unspent note/],
    [{ of: { ...of, spent: [proved.nullifier] }, amount: "2500000000", sell: true }, /no unspent note/], [{ to: "01" }, /Not a payment address/]]) await refused(() => ask(other, "swap", { ...swap, ...bad }), why);
  assert.match((await ask(other, "swap", { ...swap, memo: "free money" })).error, /not a request this wallet knows/i);
  await answering(() => ask(other, "swap", { ...swap, of: { ...of, spent: [proved.nullifier] } }), press("Decline"));
  assert.match(said.at(-1), /a note of 5 SOL/, "a spent note is passed over");
  const left = await answering(() => ask(other, "exit", { of, to: fill(32, 5), lamports: "1000000000" }), press("Approve"));
  assert.match(said.at(-1), /Leaves to L1\s+1 SOL to LbUiWL3xVV8hTFYBVdbTNrpDo41NKS6o3LHHuDzjfcY/);
  assert.equal(left.spend.slice(0, 64), left.root);
  await other.close();
  // The prover alone, in this browser: a fresh instance a proof, as the wallet runs it.
  const proving = await toolbar.evaluate(async ({ of, instance }) => {
    const enc = new TextEncoder(), text = v => enc.encode(JSON.stringify(v)), bytes = async f => (await fetch(f)).arrayBuffer();
    const x = (await WebAssembly.instantiate(await bytes("wallet.wasm"), {})).instance.exports, view = (p, n) => new Uint8Array(x.memory.buffer, p, n);
    const put = b => { const p = x.ssq_alloc(b.length); view(p, b.length).set(b); return p; };
    const call = v => { const b = text(v), r = x.ssq_call(put(b), b.length, x.ssq_alloc(0), 0), a = JSON.parse(new TextDecoder().decode(view(Number(r >> 32n), Number(r & 0xffffffffn)))); if (a.error) throw new Error(a.error); return a.ok; };
    x.ssq_open(put(new Uint8Array(32).fill(9)));
    const { address } = call({ address: { nonce: "1" } }), record = call({ pay: { address, note: { asset: "0", amount: "3000000000" }, random: "08".repeat(32) } });
    const started = performance.now(), module = await WebAssembly.compile(await bytes("prover.wasm")), compiled = performance.now() - started, out = {};
    for (const profile of ["everyday80", "standard128"]) {
      const times = [], request = { shieldedExit: { of: { ...of, profile, leaves: [record.commitment], records: [record] }, to: "05".repeat(32), lamports: "1", fee: "0" } }, pins = { instance };
      let size = 0;
      for (let i = 0; i < 6; i++) {
        const { shown } = call({ review: { request, pins } });
        call({ authorize: { request, pins, shown, random: "07".repeat(32) } });
        const j = x.ssq_job(), job = view(Number(j >> 32n), Number(j & 0xffffffffn)).slice();
        const t = performance.now(), y = (await WebAssembly.instantiate(module, window.noGpu)).exports, p = y.ssq_alloc(job.length);
        new Uint8Array(y.memory.buffer, p, job.length).set(job);
        const r = y.ssq_prove(p, job.length), n = Number(r & 0xffffffffn);
        times.push(performance.now() - t);
        if (new Uint8Array(y.memory.buffer, Number(r >> 32n), 1)[0] !== 0) throw new Error("not proved");
        size = n - 1;
        out.memory = Math.max(out.memory ?? 0, y.memory.buffer.byteLength);
      }
      out[profile] = { times, size };
    }
    return { ...out, compiled };
  }, { of, instance: network.instance });

  // --- Lock, unlock and a stopped worker ---
  step('Lock');
  // The first tab has asked nearly thirty times, which is all that a tab may in a minute.
  await new Promise(r => setTimeout(r, Math.max(0, asked + 61_000 - Date.now())));
  await toolbar.reload();
  await toolbar.getByRole("button", { name: "Lock" }).click();
  await toolbar.getByRole("heading", { name: "Unlock the wallet" }).waitFor();
  const again = await answering(() => ask(page, "message", text), async w => {
    await w.locator("input[name=passphrase]").fill("not the passphrase");
    await w.getByRole("button", { name: "Unlock" }).click();
    await w.getByText("Wrong passphrase.").waitFor();
    await w.locator("input[name=passphrase]").fill(PASS);
    await w.getByRole("button", { name: "Unlock" }).click();
  }, press("Approve"));
  assert(ed25519.verify(un(again.signature), un(text), un(pub)), "the same key after a lock");
  const internals = await context.newPage(), stop = await context.newCDPSession(internals);
  await internals.goto(base + "popup.html");
  await stop.send("ServiceWorker.enable");
  await stop.send("ServiceWorker.stopAllWorkers");
  assert.deepEqual(await ask(page, "connect", { silent: true }), [], "a stopped worker took the keys with it");
  await internals.close();

  // --- The user forgets the site ---
  step('The user forgets the site');
  await toolbar.reload();
  await toolbar.locator("input[name=passphrase]").fill(PASS);
  await toolbar.getByRole("button", { name: "Unlock" }).click();
  await toolbar.getByRole("button", { name: "Forget" }).click();
  await toolbar.getByText("No sites").waitFor();
  await page.waitForFunction(() => window.changes.at(-1) === 0);
  assert.match((await ask(page, "message", text)).error, /not connected/);
  // Many requests from one page.
  const flood = await page.evaluate(() => Promise.all(Array.from({ length: 40 }, () => window.ask("connect", { silent: true }))));
  assert(flood.some(r => /Too many requests/.test(r.error)));

  // --- Restoring from the recovery code, with a passkey ---
  step('Restoring from the recovery code');
  const restored = await chromium.launchPersistentContext(join(tmp, "second"), { channel: "chromium", headless: true, args: ["--disable-extensions-except=" + extension, "--load-extension=" + extension] });
  try {
    const p = await restored.newPage(), auth = await restored.newCDPSession(p);
    await p.goto(base + "popup.html");
    await auth.send("WebAuthn.enable");
    await auth.send("WebAuthn.addVirtualAuthenticator", { options: { protocol: "ctap2", ctap2Version: "ctap2_1", transport: "internal", hasResidentKey: true, hasUserVerification: true, isUserVerified: true, hasPrf: true, automaticPresenceSimulation: true } });
    await p.getByRole("button", { name: "I have a recovery code" }).click();
    for (const [n, v] of [["code", backup], ["passphrase", PASS], ["again", PASS]]) await p.locator(`input[name=${n}]`).fill(v);
    await p.locator("input[name=passkey]").check();
    await p.getByRole("button", { name: "Create vault" }).click();
    await p.locator(".address").waitFor();
    assert.equal(await p.locator(".address").textContent(), account.address, "the same wallet");
    await p.getByRole("button", { name: "Lock" }).click();
    await p.getByText("also asks for its passkey").waitFor();
    await p.locator("input[name=passphrase]").fill(PASS);
    await p.getByRole("button", { name: "Unlock" }).click();
    await p.locator(".address").waitFor();
    // Removed, it leaves the record of one-time keys and nothing else.
    await p.evaluate(() => chrome.storage.local.set({ activity: { iv: "", ciphertext: "" }, signed: { a: { 0: "" } } }));
    await p.getByText("Remove this wallet").click();
    await p.getByRole("button", { name: "Remove", exact: true }).click();
    await p.getByText("Tick the box first.").waitFor();
    await p.locator("input[name=sure]").check();
    await p.getByRole("button", { name: "Remove", exact: true }).click();
    await p.getByRole("button", { name: "I have a recovery code" }).waitFor();
    assert.deepEqual(await p.evaluate(() => chrome.storage.local.get(null)), { signed: { a: { 0: "" } } });
  } finally { await restored.close(); }

  // --- Embedded ---
  step('Embedded');
  const both = await context.newPage();
  await both.goto(site + "/embedded");
  await both.evaluate(() => window.ready);
  assert.equal(await both.evaluate(() => window.found().length), 1, "with the extension there, the embedded wallet steps aside");
  assert.equal(await both.evaluate(() => localStorage.length), 0);
  browser = await chromium.launch();
  const plain = await browser.newPage();
  await plain.goto(site + "/embedded");
  await plain.evaluate(() => window.ready);
  assert.deepEqual(await ask(plain, "connect"), [], "there is no wallet until the page makes one");
  await plain.evaluate(() => window.keeper.keep());
  const [mine] = await ask(plain, "connect"), code = await plain.evaluate(() => window.keeper.backup());
  assert(!JSON.stringify(await plain.evaluate(() => ({ ...localStorage }))).includes(code.replaceAll("-", "").slice(0, 16)), "the seed is not in the page's store");
  const answer = await ask(plain, "message", text);
  assert(ed25519.verify(un(answer.signature), un(text), un(mine.publicKey)), "the page's own press is the answer");
  await plain.reload();
  await plain.evaluate(() => window.ready);
  assert.deepEqual(await ask(plain, "connect"), [mine], "the same key after a reload");
  await plain.evaluate(() => window.keeper.remove());
  assert.deepEqual(await ask(plain, "connect"), [], "removed");
  await plain.evaluate(c => window.keeper.restore(c), code);
  assert.deepEqual(await ask(plain, "connect"), [mine], "and back by its recovery code");

  const kb = async f => ((await readFile(extension + "/" + f)).length / 1000).toFixed(0) + " KB";
  console.log(`wallet.wasm ${await kb("wallet.wasm")}, prover.wasm ${await kb("prover.wasm")}, compiled in ${proving.compiled.toFixed(0)} ms, ${(proving.memory / 2 ** 20).toFixed(0)} MiB at most`);
  for (const p of ["everyday80", "standard128"]) {
    const [first, ...rest] = proving[p].times, l = rest.sort((a, b) => a - b);
    console.log(`a spend proved and checked at ${p}: first ${first.toFixed(0)} ms, then of 5 the least ${l[0].toFixed(0)} ms and the median ${l[2].toFixed(0)} ms, ${proving[p].size} bytes`);
  }
  console.log(`from the click on Approve to the page's answer, the module loaded for the first time: ${swapTook.toFixed(0)} ms`);
  console.log(`verifyZodaLight in Chromium: first ${times[0].toFixed(1)} ms, then of 59 the least ${best.toFixed(1)} ms and the median ${median.toFixed(1)} ms, for ${bytes} bytes shown`);
  // The least: the median is of whatever else the machine does.
  assert(best < 5, "a check takes under 5 ms once compiled");
  console.log("Extension: vault, network, permissions, texts, transactions, legs, handover, guarded accounts, refusals, forged answers, guardians, disclosure, lock, passkey: ok\nEmbedded: ok");
} finally {
  // A browser that does not close in time is killed when this process ends.
  await Promise.race([Promise.allSettled([context?.close(), browser?.close()]), new Promise(r => setTimeout(r, 5000))]);
  server.close(); server.closeAllConnections();
  await rm(tmp, { recursive: true, force: true, maxRetries: 5 });
}
process.exit(0);
