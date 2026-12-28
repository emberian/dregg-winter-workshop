// SPDX-License-Identifier: AGPL-3.0-or-later
// Chromium and the two real wasm modules, with three independent device stores.
// Only the starting ledger, light response and RPC transport are fixtures.
// The browser sends its own signed legacy transactions to LiteSVM over pipes.
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { createRequire } from "node:module";
import { createInterface } from "node:readline";
import { fileURLToPath } from "node:url";
import { resolve } from "node:path";
import { createServer } from "vite";
import solid from "vite-plugin-solid";

const web = fileURLToPath(new URL("../", import.meta.url));
const { chromium } = createRequire(import.meta.url)("playwright");
const stage = spawn("cargo", ["test", "--locked", "--manifest-path", "dsig-v2/crates/crossing-counter-sbf/Cargo.toml",
  "--test", "escape_accounts", "browser_port::withdraw_in_chromium", "--", "--exact", "--ignored", "--nocapture"],
  { cwd: process.env.PORT_REPO || resolve(web, "../.."), stdio: ["pipe", "pipe", "inherit"] });
const exited = new Promise(resolve => stage.on("close", resolve));
const lines = createInterface({ input: stage.stdout })[Symbol.asyncIterator]();
let chain = Promise.resolve();
function call(line) {
  return chain = chain.then(async () => {
    if (line) stage.stdin.write(line + "\n");
    for (;;) {
      const { value, done } = await lines.next();
      assert(!done, "LiteSVM ended before answering " + line?.slice(0, 12));
      if (value.startsWith("PORT ")) return value.slice(5);
      if (value) console.log(value);
    }
  });
}

const light = new Map();
const confirmed = new Set();
let oldProgram = false, brokenRpc = false, wrongOwner = false;
const txHex = b => Buffer.from(b, "base64").toString("hex");
async function rpc({ method, params: a }) {
  switch (method) {
    case "getGenesisHash": return "local";
    case "getSlot": return 1101;
    case "isBlockhashValid": return { value: true };
    case "getLatestBlockhash": return { value: { blockhash: await call("hash") } };
    case "simulateTransaction": {
      assert.equal(a[1].sigVerify, false);
      assert.equal(a[1].replaceRecentBlockhash, true);
      const code = oldProgram ? 9 : Number(await call("simulate " + txHex(a[0])));
      return { value: { err: { InstructionError: [0, { Custom: code }] } } };
    }
    case "getMultipleAccounts":
      return { value: await Promise.all(a[0].map(at => rpc({ method: "getAccountInfo", params: [at, a[1]] }).then(r => r.value))) };
    case "getAccountInfo": {
      const row = await call("read " + a[0]);
      if (row === "missing") return { value: null };
      const [owner, amount, data] = row.split(" ");
      if (data?.length === 848) assert.equal(a[1].commitment, "finalized");
      return { value: { owner: wrongOwner ? "other" : owner, lamports: Number(amount), data: [Buffer.from(data || "", "hex").toString("base64"), "base64"] } };
    }
    case "sendTransaction": {
      const signature = await call("send " + txHex(a[0]));
      confirmed.add(signature);
      return signature;
    }
    case "getSignatureStatuses":
      return { value: a[0].map(s => confirmed.has(s) ? { err: null, confirmationStatus: "finalized" } : null) };
    default: throw new Error("Unexpected RPC " + method);
  }
}

// Load the production component in isolation. The only prover URL the
// component needs is the actual single-thread escape module.
const fixture = `
import { render } from "solid-js/web";
import { PortDoor } from "/src/views/port-door.tsx";
import { escapeCall } from "/src/escape.ts";
import { Core } from "/wallet-ext/src/core.ts";
import { Wallet } from "/wallet-ext/src/wallet.ts";
import { approved, createWallet } from "/wallet-ext/src/provider.ts";
import { FIRST, Ports, readExitText, walletText } from "/wallet-ext/src/port.ts";
import { encode, hex, unhex } from "/wallet-ext/src/wire.ts";

window.setup = async (vault, seed) => {
  const bytes = await (await fetch("/src/wasm/wallet.wasm")).arrayBuffer();
  const [core, reader] = await Promise.all([Core.load(bytes), Core.load(bytes)]);
  const store = {
    async get(k) { const x = localStorage.getItem(k); return x === null ? undefined : JSON.parse(x); },
    async set(k, v) {
      if (k === "signed" && window.full) throw new Error("disk full");
      localStorage.setItem(k, JSON.stringify(v));
      if (k === "signed" && window.interrupt) throw new Error("stopped after reservation");
    },
  };
  const instance = "1f".repeat(32);
  const { circuitIdHex: circuit } = await escapeCall({ info: { instanceHex: instance, exitVerifierHex: "00".repeat(32), exitTier: 1 } });
  const network = { name: "Port", rpc: location.origin + "/rpc", sequencer: location.origin, vault, bridge: "51".repeat(32),
    instance, oneTime: true, anchor: "01".repeat(156), chain: "01".repeat(50), escape: { verifier: "5e".repeat(32), circuit } };
  await store.set("network", network);
  window.reviews = [];
  const wallet = new Wallet(core, store, async (kind, details) => {
    if (kind !== "intent") return true;
    const r = details.review;
    window.reviews.push(r);
    if (window.during) await window.during();
    if (window.decline || window.refuseAt === window.reviews.length) return;
    return r.shown;
  }, async () => { throw new Error("Unexpected proof request"); });
  if (!await wallet.exists()) await wallet.keep(new Uint8Array(32).fill(seed));
  const provider = createWallet({ request: r => wallet.serve(location.origin, encode(r)) });
  const { accounts: [me] } = await provider.features["standard:connect"].connect();
  const keys = provider.features["solanasquared:oneTime"];
  const ports = new Ports({ core: reader, lists: () => wallet.lists(), network: () => wallet.network(),
    pins: () => wallet.pins(), approve: r => approved(provider, r),
    portDevice: async () => hex(await keys.device(me)), portDevices: () => keys.devices(me) });
  const device = (await ports.by.portDevices())[0]?.device ?? await ports.device();
  const payer = hex(me.publicKey);
  const sign = async wire => {
    const [answer] = await provider.features["solana:signTransaction"].signTransaction({ account: me, transaction: unhex(wire), chain: "solana:localnet" });
    return hex(answer.signedTransaction);
  };
  Object.assign(window, { wallet, ports, store, network, device, payer, readExitText, walletText, first: FIRST });
  render(() => PortDoor({ ports, wallets: [], network, payer, sign }), document.body);
  return { circuit, payer, device };
};`;
let server, browser;
const errors = [];
try {
  const vault = await call();
  server = await createServer({
    root: web, configFile: false, appType: "custom", server: { host: "127.0.0.1", port: 0, hmr: false, watch: null },
    plugins: [solid({ hot: false }), {
      name: "local-frozen-port",
      enforce: "pre", // before Vite finds the real list of provers, whose other modules are not built here
      resolveId(id, importer) {
        if (id === "/port-fixture.js") return resolve(web, "port-fixture.js");
        if (id === "./provers" && importer?.endsWith("/src/escape.ts")) return "\0port-provers";
      },
      load(id) {
        if (id.endsWith("/port-fixture.js")) return fixture;
        if (id === "\0port-provers") return 'export const provers = { escape: { one: "/src/wasm/escape.wasm" } };';
      },
      configureServer(s) {
        s.middlewares.use("/fixture", (_, res) => {
          res.setHeader("Content-Type", "text/html");
          res.end('<!doctype html><body><script type="module" src="/port-fixture.js"></script></body>');
        });
      },
    }],
  });
  await server.listen();
  const url = new URL(server.resolvedUrls.local[0]).origin;
  browser = await chromium.launch({ headless: true });
  const start = async (id, context) => {
    const tab = await (context ?? await browser.newContext()).newPage();
    tab.setDefaultTimeout(30_000);
    tab.on("pageerror", e => { errors.push(e); console.error(e); });
    tab.on("response", r => { if (r.status() >= 400 && !r.url().endsWith("/relays")) console.error(r.status(), r.url()); });
    tab.on("console", m => { if (m.type() === "error") console.error(m.text()); });
    await tab.route("**/*", async route => {
      const req = route.request(), u = new URL(req.url());
      if (u.origin !== url) return route.abort();
      if (u.pathname.startsWith("/light/account/")) {
        const opening = light.get(u.pathname.split("/").at(-1));
        return route.fulfill({ json: { ok: opening ? { escape: { self: "00" + opening } } : null } });
      }
      if (u.pathname === "/relays") return route.fulfill({ status: 404, json: { error: "no such thing here" } }); // as a plain local node says that it is no gateway
      if (u.pathname === "/network") return route.fulfill({ json: { ok: {} } });
      if (u.pathname !== "/rpc") return route.continue();
      const q = req.postDataJSON();
      try {
        if (brokenRpc && q.method === "simulateTransaction") return route.fulfill({ json: { error: { code: -32603, message: "RPC unavailable" } } });
        return await route.fulfill({ json: { jsonrpc: "2.0", id: q.id, result: await rpc(q) } });
      } catch (e) { errors.push(e); console.error(e); return route.abort(); }
    });
    await tab.goto(url + "/fixture");
    const init = async () => {
      await tab.waitForFunction(() => !!window.setup);
      return tab.evaluate(([v, i]) => window.setup(v, i), [vault, id]);
    };
    const credentials = await init();
    return { tab, ...credentials, restart: async () => { await tab.reload(); assert.deepEqual(await init(), credentials); } };
  };
  const [a, b, c] = await Promise.all([11, 12, 13].map(i => start(i)));
  const devices = [a.device, b.device, c.device];
  assert.equal(new Set(devices).size, 3);
  const wallets = await a.tab.evaluate(devices => ["10", "11"].map(charter => {
    const terms = { devices, charter: charter.repeat(32), payee: "b0".repeat(32), window: "8", perTx: "6000",
      hot: "7000", standard: "8000", freezeFor: "7", drawdown: "10000" };
    const w = { terms, first, number: "0", name: "Port", opening: { ...first, slot: "4", frozenUntil: "11", spent: "10000" } };
    const { key, address } = ports.account(w);
    return { ...w, key, address, commitment: ports.account(w, w.opening).commitment, text: walletText(w) };
  }), devices);
  const [w, other] = wallets;
  const [root, one, two] = (await call([a.circuit, a.payer, w.address, w.key, w.commitment, other.address, other.key].join(" "))).split(" ");
  light.set(w.address, one); light.set(other.address, two);
  const exits = await a.tab.evaluate(({ wallets, vault, root, openings }) => wallets.map((w, i) =>
    ports.recoverExit({ ...w, opening: first, next: { opening: w.opening } }, { vault, root, inbox: "0", opening: openings[i] })), { wallets, vault, root, openings: [one, two] });
  const click = (t, name) => t.getByRole("button", { name, exact: true }).click();
  const inspect = async (tab, text) => {
    await tab.getByLabel("Wallet text or withdrawal from another device").fill(text);
    await click(tab, "Inspect three-device withdrawal");
    await tab.getByText("0.005 SOL", { exact: true }).waitFor();
  };
  // The text is on the page before this device signs too: wait for the count, or the text goes on without the signature.
  const sign = async (tab, count) => {
    await click(tab, "Sign with this device");
    await tab.getByText(count + " of 3", { exact: true }).waitFor();
    return tab.getByLabel("Three-device withdrawal", { exact: true }).inputValue();
  };
  const attempt = (tab, exit) => tab.evaluate(async ({ exit, fee }) => {
    try { return (await ports.signExit(exit, fee)).signatures; }
    catch (e) { return e.message; }
  }, { exit, fee: a.payer });
  await inspect(a.tab, w.text);
  assert.match(await attempt(a.tab, exits[0]), /not frozen/);
  oldProgram = true;
  await click(a.tab, "Permanently freeze this network’s vault");
  await a.tab.getByText(/predates three-device/).waitFor();
  assert.equal(confirmed.size, 0);
  oldProgram = false;
  await click(a.tab, "Permanently freeze this network’s vault");
  await a.tab.getByText(/finalized the freeze/).waitFor();
  assert.equal(confirmed.size, 1);
  assert.match(await a.tab.evaluate(() => reviews[0].effects.map(e => e.label).join()), /Permanently freeze/);
  const history = await a.tab.evaluate(() => store.get("signed"));
  await a.tab.evaluate(() => store.set("signed", {}));
  assert.match(await attempt(a.tab, exits[0]), /original tree and signing history/);
  await a.tab.evaluate(h => store.set("signed", h), history);
  wrongOwner = true;
  assert.match(await attempt(a.tab, exits[0]), /does not own/);
  wrongOwner = false;
  brokenRpc = true;
  assert.match(await attempt(a.tab, exits[0]), /RPC unavailable/);
  brokenRpc = false;
  const mutations = [
    x => x.root = "99".repeat(32), x => x.vault = "22".repeat(32), x => x.terms.payee = "e0".repeat(32),
    x => x.terms.devices[2] = x.terms.devices[0], x => x.state.spent = "1", x => x.terms.hot = "7001",
    x => x.first.slot = "1", x => x.number = "1", x => x.inbox = "1",
    ...[96, 96 + 72, 96 + 168].map(at => x => {
      const buf = Buffer.from(x.opening, "hex"); buf[at] ^= 1; x.opening = buf.toString("hex");
    }),
  ];
  for (const change of mutations) {
    const x = structuredClone(exits[0]); change(x);
    assert.match(await attempt(a.tab, x), /account|open|signature|initial state|another wallet|pinned vault changed/);
  }
  const log = tab => tab.evaluate(async () => (await store.get("signed"))[network.vault + "/" + device]);
  await a.tab.evaluate(() => { window.decline = true; });
  assert.match(await attempt(a.tab, exits[0]), /declined/);
  await a.tab.evaluate(() => { window.decline = false; window.full = true; });
  assert.match(await attempt(a.tab, exits[0]), /disk full/);
  await a.tab.evaluate(() => { window.full = false; window.during = () => store.set("network", { ...network, rpc: location.origin + "/changed" }); });
  assert.match(await attempt(a.tab, exits[0]), /network changed/);
  await a.tab.evaluate(async () => { await store.set("network", network); window.during = () => wallet.lock(); });
  assert.match(await attempt(a.tab, exits[0]), /wallet or network changed/);
  assert.deepEqual(await log(a.tab), {});
  await a.restart();

  // Two valid funded accounts with shared trees. Both prompts must reach
  // the user before either one can reserve, even across separate pages.
  const twin = await start(11, a.tab.context());
  const tabs = [a.tab, twin.tab];
  for (const t of tabs) await t.evaluate(() => { window.during = () => new Promise(resolve => { window.confirmExit = resolve; }); });
  const race = tabs.map((t, i) => attempt(t, exits[i]));
  await Promise.all(tabs.map(t => t.waitForFunction(() => !!window.confirmExit)));
  await Promise.all(tabs.map(t => t.evaluate(() => { window.during = null; window.confirmExit(); })));
  const answers = await Promise.all(race);
  assert.equal(answers.filter(Array.isArray).length, 1);
  const win = answers.findIndex(Array.isArray);
  assert.match(answers[1-win], /reserved|different withdrawal/);
  assert.equal(Buffer.from(answers[win][0], "hex").readBigUInt64LE(), 1023n);
  const effects = await tabs[win].evaluate(() => reviews.at(-1).effects);
  assert.deepEqual(effects.filter(e => e.level === "pay").map(e => e.text), ["0.005 SOL"]);
  assert(effects.some(e => e.label === "Fixed Solana payee"));
  assert(effects.some(e => e.level === "danger" && /permanently/.test(e.text)));
  assert.deepEqual(Object.keys(await log(a.tab)), ["1023"]);
  await twin.tab.close();
  await a.restart();
  assert.match(await attempt(a.tab, exits[1-win]), /reserved|different withdrawal/);
  assert.deepEqual(await attempt(a.tab, exits[win]), answers[win]);
  await inspect(a.tab, wallets[win].text);
  const firstText = await sign(a.tab, 1);
  light.clear();
  const wrong = { ...exits[win], signatures: [null, null, answers[win][0]] };
  assert.match(await attempt(b.tab, wrong), /signature/);
  // Lose the response to the durable write, before authorize can run.
  // The next worker can retry the same handoff but cannot serve another.
  await b.tab.evaluate(() => { window.interrupt = true; });
  assert.match(await attempt(b.tab, exits[win]), /stopped after reservation/);
  const reserved = await log(b.tab);
  assert.deepEqual(Object.keys(reserved), ["1023"]);
  await b.restart();
  assert.match(await attempt(b.tab, exits[1-win]), /reserved|different withdrawal/);
  await inspect(b.tab, firstText);
  const secondText = await sign(b.tab, 2);
  assert.deepEqual(await log(b.tab), reserved);
  await inspect(c.tab, secondText);
  const thirdText = await sign(c.tab, 3);
  await inspect(a.tab, thirdText);
  await a.tab.evaluate(() => { window.refuseAt = reviews.length + 2; });
  await click(a.tab, "Withdraw to the fixed payee");
  await a.tab.getByText(/declined/).waitFor();
  await a.restart();
  await a.tab.locator("select option", { hasText: "resume" }).waitFor({ state: "attached" });
  await a.tab.locator("select").selectOption(wallets[win].address);
  await click(a.tab, "Inspect three-device withdrawal");
  await click(a.tab, "Withdraw to the fixed payee");
  await a.tab.getByText(/Paid 0.005 SOL/).waitFor();
  await a.tab.waitForFunction(() => !document.querySelector('[aria-busy="true"]'));
  assert.equal(await a.tab.getByRole("alert").count(), 0);
  const beforeReplay = confirmed.size;
  await a.restart();
  await inspect(a.tab, thirdText);
  await a.tab.getByText(/Paid 0.005 SOL/).waitFor();
  assert.equal(await a.tab.getByRole("button", { name: "Withdraw to the fixed payee" }).count(), 0);
  assert.equal(confirmed.size, beforeReplay);
  assert.equal(await call("done"), "paid");
  assert.equal(await exited, 0);
  assert.deepEqual(errors, []);
  console.log("frozen-port pass 1");
} catch (e) {
  for (const tab of browser?.contexts().flatMap(c => c.pages()) ?? [])
    console.error("page:", await tab.locator("body").innerText({ timeout: 2_000 }).catch(String));
  throw e;
} finally {
  stage.stdin.end();
  await browser?.close();
  await server?.close();
}
