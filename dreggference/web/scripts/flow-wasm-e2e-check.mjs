// SPDX-License-Identifier: AGPL-3.0-or-later
// Default: run the real private swap in Chromium on a proof-settled demo.
// Supply DEMO_SITE [DEMO_NODE] or SOLANA_SQUARED_BIN and SOLANA_SQUARED_SBF_SO.
// --offline-benchmark is a separate wallet performance and isolation check.
// Orders of a flow curve from the built page in Chromium, with the page's own modules: a wallet is opened by its button, orders are approved in the wallet's own dialog, and
// what the page sends its node is checked by a receiver that has nothing else. No network runs: the node here plays a header that a committee signed, and takes orders.
//   npm run build:wasm && npm run build
//   cargo build --locked --profile test --example check_flow_order --manifest-path wallet-ext/prover-wasm/Cargo.toml     (CARGO_TARGET_DIR as in build-wasm.sh)
//   NODE_PATH=~/tools/playwright/node_modules node scripts/flow-wasm-e2e-check.mjs --offline-benchmark [--dist DIR] [--checker FILE] [--warm 12] [--budget MS] [--json FILE]
// What is checked:
//   - The keys stay in the wallet's worker. Chrome's inspector gives out no ArrayBuffer of a heap, so this looks at every way by which bytes come into a window, from before the
//     page's first script on: each message it reads, its random bytes, and each answer of WebCrypto. Beside that it takes the live memory of the window's modules, what is
//     shared with it, its strings, its lists of numbers and what it stored. All of it is taken before this script knows a secret. Then the page shows its recovery code, and
//     neither the seed nor the key that spends the notes is in what was taken. Known bytes that are put in each of those places are found there, and the spending key in the worker.
//   - Each order's spend holds, for that ciphertext and expiry alone, and three seats of the fixture's committee open the sum to the order's lots at each of 128 prices.
//   - The page says nothing on the console.
// What is measured: the first order of a page that prepared nothing, the first of one that did, and those after it, from the click on Approve. --budget fails the run when the
// median proof of a page that is warm takes longer.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdtemp, readFile, rm, stat, writeFile } from "node:fs/promises";
import { createServer } from "node:http";
import { createRequire } from "node:module";
import { loadavg, tmpdir } from "node:os";
import { extname, join, normalize } from "node:path";
import { fileURLToPath } from "node:url";
import { Core } from "../wallet-ext/src/core.ts";
import { seedOf } from "../wallet-ext/src/vault.ts";
import { hex, unhex } from "../wallet-ext/src/wire.ts";

const root = fileURLToPath(new URL("..", import.meta.url)), arg = n => process.argv.includes(n) ? process.argv[process.argv.indexOf(n) + 1] : undefined;
if (!process.argv.includes("--offline-benchmark")) {
  const env = { ...process.env, DEMO_ONLY: "private" };
  for (const [flag, key] of [["--site", "DEMO_SITE"], ["--node", "DEMO_NODE"], ["--dist", "DIST"]]) {
    if (arg(flag)) env[key] = arg(flag);
  }
  for (const flag of ["--checker", "--warm", "--budget", "--json"]) {
    assert.ok(!process.argv.includes(flag), flag + " requires --offline-benchmark");
  }
  execFileSync(process.execPath, ["--test", join(root, "scripts/demo-journeys.test.mjs")], { env, stdio: "inherit" });
  process.exit(0);
}

const { chromium } = createRequire(import.meta.url)("playwright");
const DIST = arg("--dist") ?? join(root, "dist"), WARM = Number(arg("--warm") ?? 12), BUDGET = arg("--budget") === undefined ? undefined : Number(arg("--budget"));
const CHECKER = arg("--checker") ?? join(process.env.CARGO_TARGET_DIR ?? join(root, "../../target/wallet-wasm"), "debug/examples/check_flow_order");
await stat(CHECKER).catch(() => { throw new Error("No receiver at " + CHECKER + ". The head of this script says how it is built."); });
const began = Date.now(), step = s => console.log(((Date.now() - began) / 1000).toFixed(1).padStart(6) + " s  " + s);
const fixture = async n => JSON.parse(await readFile(join(root, "wallet-ext/fixtures", n), "utf8")), fill = (n, v) => hex(new Uint8Array(n).fill(v));

// --- The site, as `solana-squared front` serves it, and its node ---
const light = await fixture("light.json"), market = await fixture("flow.json"), instance = fill(32, 10), handed = [];
const core = await Core.load(await readFile(join(root, "src/wasm/wallet.wasm")));
const header = core.call({ verifyLight: { anchor: light.anchor } }, unhex(light.package));
const MIME = { ".html": "text/html; charset=utf-8", ".js": "text/javascript", ".css": "text/css", ".svg": "image/svg+xml", ".wasm": "application/wasm", ".json": "application/json" };
const APART = { "cross-origin-opener-policy": "same-origin", "cross-origin-embedder-policy": "require-corp" };
let SITE;
const plays = {
  "/node/network": () => ({ name: "Flow check", rpc: SITE + "/solana", sequencer: SITE + "/node", bridge: fill(32, 97), vault: light.anchor.slice(16, 80), chain: fill(50, 11), instance, anchor: light.anchor,
    settledBy: "proof", oneTime: true, notes: true, flow: { ...market, keeper: "sequencer" } }),
  "/node/status": () => ({ role: "light_client", epoch: 0, certified_seq: Number(header.seq), l1_slot: 1, shows_settled: false, vault: null, producers: null, sealed: null }),
  "/node/state": () => ({ batches: String(BigInt(header.seq) + 1n), slot: "42", commitment: header.postState, light: light.package, of: null, pool: null, window: [], cleared: null }),
  "/node/relays": () => ({ relays: 0 }),
  // This checker decodes the keeper's opening, so explicitly opt into collection.
  "/node/swap/keeper": body => { handed.push(JSON.parse(body)); return { waits: true, until: handed.at(-1).until, met: false }; },
};
const server = createServer(async (q, s) => {
  let body = ""; for await (const x of q) body += x;
  const path = new URL(q.url, "http://x").pathname, json = v => s.writeHead(200, { ...APART, "content-type": "application/json" }).end(JSON.stringify(v));
  if (path === "/solana") return json({ jsonrpc: "2.0", id: 1, error: { code: -32601, message: "not played" } });
  if (path.startsWith("/node/")) return json(plays[path] ? { ok: plays[path](body) } : { error: "not played" });
  const file = join(DIST, normalize(path === "/" ? "/index.html" : path));
  try { const b = await readFile(file); s.writeHead(200, { ...APART, "content-type": MIME[extname(file)] ?? "application/octet-stream" }).end(b); } catch { s.writeHead(404, APART).end(); }
});
// The page listens for news of the node. There is none.
const listening = new Set();
server.on("upgrade", (q, socket) => {
  const accept = createHash("sha1").update(q.headers["sec-websocket-key"] + "258EAFA5-E914-47DA-95CA-C5AB0DC85B11").digest("base64");
  listening.add(socket); socket.on("error", () => {}).on("close", () => listening.delete(socket));
  socket.write("HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: " + accept + "\r\n\r\n");
});
await new Promise(r => server.listen(0, "127.0.0.1", r));
SITE = "http://127.0.0.1:" + server.address().port;

// --- A page, and what its user does ---
/** Before the page's scripts: which node it reads, a dialog that this script can see into, and when the wallet's worker says that it proves. */
function before({ node, unprepared }) {
  localStorage.setItem("solana2/node", node);
  if (unprepared) Object.defineProperty(navigator, "connection", { value: { saveData: true } });
  const attach = Element.prototype.attachShadow;
  Element.prototype.attachShadow = function (o) { return attach.call(this, { ...o, mode: "open" }); };
  window.proofs = []; window.workers = [];
  window.Worker = class extends Worker {
    constructor(url, o) {
      super(url, o); window.workers.push(String(url));
      this.addEventListener("message", ({ data }) => { if (data && typeof data === "object" && "proving" in data) window.proofs.push({ at: performance.now(), ...data }); });
    }
  };
  addEventListener("click", () => { window.clicked = performance.now(); }, true);
  // Everything that comes into this window, as text or in hex, and what is shared with it, which goes on changing.
  const came = window.came = [], shared = window.shared = new Set(), seen = new WeakSet(), hex = b => Array.from(b, x => x.toString(16).padStart(2, "0")).join("");
  const note = v => {
    if (typeof v === "string") came.push(v);
    if (typeof v !== "object" || v === null || seen.has(v)) return v;
    seen.add(v);
    const b = v instanceof WebAssembly.Memory || ArrayBuffer.isView(v) ? v.buffer : v;
    if (b instanceof SharedArrayBuffer) shared.add(b);
    else if (b instanceof ArrayBuffer) came.push(hex(new Uint8Array(b)));
    else if (Array.isArray(v) && v.length >= 32 && v.every(x => Number.isInteger(x) && x >= 0 && x < 256)) came.push(hex(v));
    else if (v instanceof Map) for (const [k, x] of v) { note(k); note(x); }
    else if (v instanceof Set || Array.isArray(v)) for (const x of v) note(x);
    else if (Object.getPrototypeOf(v) === Object.prototype) for (const x of Object.values(v)) note(x);
    return v;
  };
  const data = Object.getOwnPropertyDescriptor(MessageEvent.prototype, "data");
  Object.defineProperty(MessageEvent.prototype, "data", { ...data, get() { return note(data.get.call(this)); } });
  const random = Crypto.prototype.getRandomValues;
  Crypto.prototype.getRandomValues = function (a) { random.call(this, a); came.push(hex(new Uint8Array(a.buffer, a.byteOffset, a.byteLength))); return a; };
  for (const n of ["digest", "decrypt", "encrypt", "sign", "deriveBits", "exportKey", "wrapKey"]) { const f = SubtleCrypto.prototype[n]; SubtleCrypto.prototype[n] = function (...a) { return f.apply(this, a).then(note); }; }
}
const errors = [];
async function opened(browser, who, unprepared) {
  const context = await browser.newContext({ viewport: { width: 1280, height: 900 } });
  context.setDefaultTimeout(60_000);
  await context.addInitScript(before, { node: SITE + "/node", unprepared });
  const page = await context.newPage();
  page.on("console", m => { if (m.type() === "error" || m.type() === "warning") errors.push(`${who}: ${m.type()}: ${m.text()}`); });
  page.on("pageerror", e => errors.push(`${who}: threw: ${e}`));
  page.on("requestfailed", r => errors.push(`${who}: ${r.url()}: ${r.failure()?.errorText}`));
  page.on("response", r => { if (r.status() >= 400) errors.push(`${who}: ${r.status()} ${r.url()}`); });
  await page.goto(SITE + "/");
  assert.equal(await page.evaluate(() => crossOriginIsolated && typeof SharedArrayBuffer === "function"), true, "the page has shared memory");
  await page.getByRole("link", { name: "Open wallet", exact: true }).click();
  await page.getByRole("button", { name: "Open an account here", exact: true }).click();
  await page.getByRole("link", { name: "Your wallet" }).waitFor();
  // As any page finds it: by the Wallet Standard.
  const address = await page.evaluate(async () => {
    const all = [], asks = new Event("wallet-standard:app-ready");
    asks.detail = { register: (...w) => { all.push(...w); return () => {}; } };
    dispatchEvent(asks);
    window.wallet = all.find(w => "solanasquared:shielded" in w.features);
    const { address } = await window.wallet.features["solanasquared:receive"].address(1n);
    return Array.from(address, x => x.toString(16).padStart(2, "0")).join("");
  });
  // Notes of this wallet, among those of others: 3 and 5 SOL, and 1,024 of the market's asset.
  const pay = (asset, amount, n) => core.call({ pay: { address, note: { asset, amount }, random: fill(32, n) } });
  const records = [pay("0", "3000000000", 5), pay("0", "5000000000", 6), pay("7", "1024", 7)];
  const of = { account: fill(32, 0xc5), asset: "7", pool: fill(32, 0xb0) + fill(18, 0), slack: ["4096", "4096"], floor: "1000", epochSlots: "16", exit: { verifier: fill(32, 0xe5), key: fill(32, 0xe6), tier: "1", legs: false },
    profile: "everyday80", leaves: [fill(32, 1), fill(32, 2), ...records.map(r => r.commitment)], spent: [], records };
  return { who, context, page, of };
}
/** Two lots at tick `t` or below, or a sale of two at `t` or above: a grain of 256 units costs 10,000 lamports and one more a tick, for each unit. */
const terms = (sell, t) => { const money = String(2 * 256 * (10_000 + t)); return sell ? { sell, amount: "512", least: money } : { sell, amount: String(Number(money) + 2 * 5000), least: "512" }; };
async function order({ page, of }, sell, tick) {
  const want = terms(sell, tick), had = handed.length;
  await page.evaluate(({ of, want }) => {
    window.proofs.length = 0; window.asked = performance.now();
    const w = window.wallet;
    window.answer = w.features["solanasquared:shielded"].swap({ account: w.accounts[0], of, collectForMe: true, sell: want.sell, amount: BigInt(want.amount), least: BigInt(want.least), until: 99n })
      .then(r => ({ at: performance.now(), keys: Object.keys(r), spend: Array.from(r.spend, x => x.toString(16).padStart(2, "0")).join(""), nullifier: r.nullifier, settled: r.settled }), e => ({ error: String(e?.message ?? e) }));
  }, { of, want });
  const approve = page.getByRole("button", { name: "Approve", exact: true });
  await approve.waitFor().catch(async e => { throw new Error("no question: " + JSON.stringify(await page.evaluate(() => Promise.race([window.answer, null]))) + "\n" + e); });
  assert.match(await page.locator("dialog main").innerText(), new RegExp(`2 lots of 256 units, at tick ${tick} `));
  await approve.click();
  const r = await page.evaluate(async () => {
    const answer = await window.answer, [on, off] = window.proofs;
    return { answer, ran: off?.ran, times: { before: on?.at - window.clicked, proving: off?.at - on?.at, whole: answer.at - window.clicked } };
  });
  assert.equal(r.answer.error, undefined);
  assert.deepEqual([handed.length, handed.at(-1).spend, r.answer.settled.waits], [had + 1, r.answer.spend, true]);
  assert.ok(handed.at(-1).keeperCap, "missing explicit keeper opening");
  assert(!JSON.stringify(r.answer).includes(handed.at(-1).keeperCap) && !r.answer.keys.some(k => /cap|cipher|key|seed|job/i.test(k)), "the page is told no terms and no secret");
  return { sell, tick, ...r, packet: handed.at(-1) };
}

// --- What is in a window or a worker ---
/** Of a list of modules' memories: all their bytes, or with secrets, which of those are there and nothing else. */
const MEMORIES = `function (...secrets) {
  const all = this.flatMap(m => { try { return [new Uint8Array(m.buffer)]; } catch { return []; } });
  if (!secrets.length) return all.map(b => new Uint8Array(b).toBase64());
  return secrets.map(h => { const n = Uint8Array.from(h.match(/../g), x => parseInt(x, 16)); return all.some(b => { for (let i = b.indexOf(n[0]); i >= 0; i = b.indexOf(n[0], i + 1)) if (n.every((x, j) => b[i + j] === x)) return true; return false; }); });
}`;
const LISTS = `function () { return this.filter(a => a.length >= 32 && a.length <= 65536 && a.every(x => Number.isInteger(x) && x >= 0 && x < 256)).map(a => a.map(x => x.toString(16).padStart(2, "0")).join("")).join(" "); }`;
/** What `what` says of all objects of a kind there. */
async function of(send, kind, what, secrets = []) {
  const { objects } = await send("Runtime.queryObjects", { prototypeObjectId: (await send("Runtime.evaluate", { expression: kind + ".prototype" })).result.objectId });
  const r = await send("Runtime.callFunctionOn", { objectId: objects.objectId, functionDeclaration: what, returnByValue: true, arguments: secrets.map(value => ({ value })) });
  if (r.exceptionDetails) throw new Error(r.exceptionDetails.exception?.description ?? JSON.stringify(r.exceptionDetails));
  return r.result.value;
}
/** What the window has and what ever came into it, out of it. V8 gives the first 1,024 characters of each string of its heap. */
async function taken(page, cdp) {
  const send = (m, p) => cdp.send(m, p), chunks = [], chunk = e => chunks.push(e.chunk);
  // Something known, in each place that is looked at.
  const marks = await page.evaluate(async () => {
    const some = () => crypto.getRandomValues(new Uint8Array(32)), hex = b => Array.from(b, x => x.toString(16).padStart(2, "0")).join(""), marks = {};
    const before = window.came.length, { port1, port2 } = new MessageChannel(), secret = some(), deep = some(), both = new SharedArrayBuffer(100), memory = new WebAssembly.Memory({ initial: 1 }), list = some(), text = some(), stored = some();
    window.came.splice(before);
    const heard = new Promise(r => { port1.onmessage = ({ data }) => r(data); });
    port2.postMessage({ bytes: secret, more: [{ deep: deep.buffer }], both }); await heard; port1.close();
    new Uint8Array(both).set(marks.shared = some(), 60); new Uint8Array(memory.buffer).set(marks.memory = some(), 65_504);
    window.marks = [memory, Array.from(list), "~" + hex(text)]; sessionStorage.setItem("mark", hex(stored));
    window.came.splice(before + 2);
    return { came: hex(secret), deep: hex(deep), shared: hex(marks.shared), memory: hex(marks.memory), list: hex(list), text: hex(text), stored: hex(stored) };
  });
  cdp.on("HeapProfiler.addHeapSnapshotChunk", chunk);
  await send("HeapProfiler.enable");
  await send("HeapProfiler.takeHeapSnapshot", { reportProgress: false });
  cdp.off("HeapProfiler.addHeapSnapshotChunk", chunk);
  const memories = (await of(send, "WebAssembly.Memory", MEMORIES)).map(b => Buffer.from(b, "base64"));
  const { came, shared, stored } = await page.evaluate(() => ({ came: window.came, shared: [...window.shared].map(b => new Uint8Array(new Uint8Array(b)).toBase64()), stored: JSON.stringify([{ ...localStorage }, { ...sessionStorage }, document.cookie]) }));
  const all = { memories, shared: shared.map(b => Buffer.from(b, "base64")), came: came.length, texts: { "what came": came.join("\n"), "a string": chunks.join(""), "a list of numbers": await of(send, "Array", LISTS), "what is stored": stored } };
  for (const [mark, place] of [["came", "what came"], ["deep", "what came"], ["shared", "shared memory"], ["memory", "a module's memory"], ["list", "a list of numbers"], ["text", "a string"], ["stored", "what is stored"]])
    assert(where(all, marks[mark]).includes(place), `what was put in the window (${mark}) is found in ${place}`);
  await page.evaluate(() => { delete window.marks; sessionStorage.removeItem("mark"); });
  return all;
}
/** Where a secret is in that: as bytes, and as text in hex, base64 or as the recovery code writes it. */
function where({ memories, shared, texts }, secret) {
  const b = Buffer.from(secret, "hex"), code = secret.match(/.{6}/g).join("-"), forms = [secret, secret.toUpperCase(), code, b.toString("base64").replace(/=+$/, "").slice(0, 42), b.toString("base64url").slice(0, 42)];
  return [...memories.some(m => m.includes(b)) ? ["a module's memory"] : [], ...shared.some(m => m.includes(b)) ? ["shared memory"] : [], ...Object.entries(texts).filter(([, t]) => forms.some(f => t.includes(f))).map(([n]) => n)];
}
/** The wallet's workers, each as a way to send it commands. */
async function workers(cdp) {
  const all = [];
  let id = 0;
  cdp.on("Target.attachedToTarget", ({ sessionId, targetInfo }) => {
    const waits = new Map();
    cdp.on("Target.receivedMessageFromTarget", e => { if (e.sessionId !== sessionId) return; const m = JSON.parse(e.message), w = waits.get(m.id); waits.delete(m.id); if (m.error) w?.reject(new Error(m.error.message)); else w?.resolve(m.result); });
    all.push({ url: targetInfo.url, send: (method, params = {}) => new Promise((resolve, reject) => { waits.set(++id, { resolve, reject }); cdp.send("Target.sendMessageToTarget", { sessionId, message: JSON.stringify({ id, method, params }) }).catch(reject); }) });
  });
  await cdp.send("Target.setAutoAttach", { autoAttach: true, waitForDebuggerOnStart: false, flatten: false });
  for (const end = Date.now() + 10_000; !all.length && Date.now() < end;) await new Promise(r => setTimeout(r, 50));
  return all.filter(w => /cipherclerk/.test(w.url));
}
/** The key that spends the notes, from the job that the wallet's module leaves for its prover: here, from the recovered seed. */
function spendingKey(seed, of) {
  core.open(seed.slice());
  const pins = { bridge: fill(32, 97), vault: light.anchor.slice(16, 80), chain: fill(50, 11), instance, flow: market }, request = { submitFlowOrder: { of, collectForMe: true, ...terms(false, 64), until: "99" } };
  const { shown, refused } = core.call({ review: { request, pins } });
  assert.equal(refused, null, "the recovered wallet reads the same notes");
  core.call({ authorize: { request, pins, shown, random: fill(32, 1) } });
  const job = Buffer.from(core.takeJob()), at = job.indexOf("SSQSPND1");
  core.lock();
  // After the tag: the profile, the proof's randomness, the circuit, and of the spend its scope and binding (`shielded_note::Job::to_bytes`).
  return hex(job.subarray(at + 8 + 1 + 32 + 50 + 32 + 32, at + 8 + 1 + 32 + 50 + 32 + 32 + 32));
}

const median = l => [...l].sort((a, b) => a - b)[l.length >> 1], ms = x => x.toFixed(1).padStart(7);
const tmp = await mkdtemp(join(tmpdir(), "flow-check-"));
let browser;
try {
  browser = await chromium.launch({ channel: "chromium" });
  // --- A page that prepared nothing ---
  const a = await opened(browser, "unprepared", true);
  step("a page with shared memory, a wallet opened by its button, and notes paid to it");
  const cold = await order(a, false, 64), warm = [];
  assert(cold.ran.threads > 1, "a proof on several threads");
  for (let i = 0; i < WARM; i++) warm.push(await order(a, i % 4 === 3, 20 + 7 * i));
  step(`${1 + WARM} orders approved and proved on ${cold.ran.threads} threads${cold.ran.gpu ? " and " + cold.ran.gpu : ""}`);

  // --- The keys ---
  const cdp = await a.context.newCDPSession(a.page), held = await taken(a.page, cdp);
  await a.page.evaluate(() => { location.hash = "#/keys"; });
  await a.page.getByRole("button", { name: "Show the recovery code", exact: true }).click();
  const seed = await seedOf(await a.page.locator(".code").first().innerText()), secrets = { "the seed": hex(seed), "the key that spends": spendingKey(seed, a.of) };
  assert(!/^(00)+$/.test(secrets["the key that spends"]));
  for (const [name, s] of Object.entries(secrets)) assert.deepEqual(where(held, s), [], name + " is in the window");
  const shown = await taken(a.page, cdp);
  for (const place of ["what came", "a string"]) assert(where(shown, secrets["the seed"]).includes(place), "once the page shows the code, the search finds it in " + place);
  const inside = [];
  for (const w of await workers(cdp)) inside.push(await of(w.send, "WebAssembly.Memory", MEMORIES, Object.values(secrets)));
  assert(inside.some(r => r[1]), "the same search finds the spending key in the wallet's worker");
  step(`neither the seed nor the spending key is in the ${held.came} values that came into the window, its modules' ${(held.memories.reduce((n, m) => n + m.length, 0) / 1e6).toFixed(1)} MB, its strings, its lists or what it stored; of the two the worker keeps ${Object.keys(secrets).filter((_, i) => inside.some(r => r[i])).join(" and ")}`);

  // --- A page that had time to prepare ---
  const b = await opened(browser, "prepared", false);
  await b.page.waitForFunction(() => window.workers.some(u => u.includes("cipherclerk")));
  // Its threads are its worker's own, and are there before the prover has made its tables.
  for (const end = Date.now() + 30_000; b.page.workers().length < cold.ran.threads; await new Promise(r => setTimeout(r, 50))) assert(Date.now() < end, `a prepared page has its threads: ${b.page.workers().length}`);
  await b.page.waitForTimeout(2_000);
  const prepared = await order(b, false, 64);
  step("the first order of a page that was open for a moment");

  // --- What the node was sent ---
  const files = await Promise.all([cold, ...warm, prepared].map(async ({ packet: p }, i) => {
    const file = join(tmp, i + ".txt"), { account, asset } = a.of;
    await writeFile(file, Object.entries({ instance, account, venue: p.venueId, until: p.until, ciphertext: p.flowCiphertext, cap: p.keeperCap, flowAdmit: p.flowAdmit, epochKey: p.epochKey, base: market.base, step: market.step, size: market.size, asset,
      spend: p.spend, nullifier: [cold, ...warm, prepared][i].answer.nullifier }).map(([k, v]) => `${k} ${v}\n`).join(""));
    return file;
  }));
  const checks = execFileSync(CHECKER, files, { encoding: "utf8", maxBuffer: 1 << 26 }).trim().split("\n").map(l => JSON.parse(l));
  for (const [i, o] of [cold, ...warm, prepared].entries()) assert.deepEqual([checks[i].side, checks[i].lots, checks[i].limitTick, checks[i].ticks], [o.sell ? "Sell" : "Buy", 2, o.tick, 128]);
  step(`${checks.length} spends of ${checks[0].spendBytes} bytes hold, each for its own ciphertext of ${checks[0].ciphertextBytes} bytes; ${checks.reduce((n, c) => n + c.refused, 0)} altered ones are refused; three seats open 128 prices of each`);
  assert.deepEqual(errors, [], "the page says nothing on the console");

  // --- How long it took ---
  const sum = l => ({ proof: median(l.map(o => o.ran.ms)), fastestProof: Math.min(...l.map(o => o.ran.ms)), before: median(l.map(o => o.times.before)), whole: median(l.map(o => o.times.whole)) });
  const times = { cold: sum([cold]), prepared: sum([prepared]), warm: sum(warm), warmProofs: warm.map(o => o.ran.ms), threads: cold.ran.threads, gpu: cold.ran.gpu, load: loadavg()[0] };
  console.log("\n                                the proof  fastest  reading and encrypting  Approve to the node's answer");
  for (const [n, t] of [["first, nothing prepared", times.cold], ["first of a prepared page", times.prepared], [`warm, median of ${WARM}`, times.warm]]) console.log(`${n.padEnd(30)} ${ms(t.proof)} ms ${ms(t.fastestProof)}  ${ms(t.before).padStart(19)} ms  ${ms(t.whole).padStart(23)} ms`);
  console.log(`${times.threads} threads, ${times.gpu ?? "no GPU"}; the machine's load was ${times.load.toFixed(1)}`);
  if (arg("--json")) await writeFile(arg("--json"), JSON.stringify(times, null, 1) + "\n");
  if (BUDGET !== undefined && !(times.warm.proof < BUDGET)) { console.log(`over the budget: a warm proof took ${times.warm.proof.toFixed(1)} ms and may take ${BUDGET}`); process.exitCode = 1; }
  else console.log("ok");
} finally {
  await browser?.close();
  for (const s of listening) s.destroy();
  server.closeAllConnections(); server.close();
  await rm(tmp, { recursive: true, force: true });
}
