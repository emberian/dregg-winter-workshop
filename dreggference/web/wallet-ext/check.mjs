// A dApp that knows only the Wallet Standard, against the unpacked extension in Chromium and then
// against the embedded provider with no extension. Signatures are checked here, outside the wallet.
//   NODE_PATH=~/tools/playwright/node_modules node wallet-ext/check.mjs [--write-vectors]
import assert from "node:assert/strict";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { createServer } from "node:http";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { ed25519 } from "@noble/curves/ed25519.js";
import { ml_dsa65 } from "@noble/post-quantum/ml-dsa.js";
import { build } from "esbuild";
import { buildExtension } from "./build.mjs";
import { headerDigest, parseHeader } from "./src/ssq.ts";

const { chromium } = createRequire(import.meta.url)("playwright");
const here = fileURLToPath(new URL(".", import.meta.url));
const tmp = await mkdtemp(join(tmpdir(), "solana2-wallet-"));
const extension = await buildExtension(join(tmp, "ext"));
const bundle = async contents => (await build({ stdin: { contents, resolveDir: here, loader: "ts" }, bundle: true, write: false,
  format: "iife", target: "es2022" })).outputFiles[0].text;
const dapp = `import { getWallets } from "@wallet-standard/core";
  const wallets = getWallets(); window.found = () => wallets.get().filter(w => w.name === "Solana² PQ Wallet");
  window.changes = []; window.use = () => { const w = window.found()[0]; w.features["standard:events"].on("change", c => window.changes.push(c.accounts.length)); return w; };`;
const scripts = { "/dapp.js": await bundle(dapp),
  "/embedded.js": await bundle(`import { installEmbedded } from "./src/embedded.ts"; installEmbedded(); ` + dapp) };
const server = createServer((q, s) => {
  if (scripts[q.url]) return s.setHeader("content-type", "text/javascript").end(scripts[q.url]);
  s.setHeader("content-type", "text/html").end('<!doctype html><title>dApp</title><script src="' + (q.url === "/embedded" ? "/embedded.js" : "/dapp.js") + '"></script>');
});
await new Promise(r => server.listen(0, "127.0.0.1", r));
const site = "http://127.0.0.1:" + server.address().port;
const b = x => Uint8Array.from(x), fill = (n, v) => new Uint8Array(n).fill(v);
const CTX = new TextEncoder().encode("dregg/pq-wallet/v1");

// A transfer of `lamports` from `payer`, unsigned.
function transfer(payer, lamports) {
  const data = new DataView(new ArrayBuffer(12));
  data.setUint32(0, 2, true); data.setBigUint64(4, lamports, true);
  const message = b([1, 0, 1, 3, ...payer, ...fill(32, 7), ...fill(32, 0), ...fill(32, 9), 1, 2, 2, 0, 1, 12, ...new Uint8Array(data.buffer)]);
  return { message, wire: b([1, ...fill(64, 0), ...message]) };
}
const leg = { kind: "leg", tx: 1, key: 2, nonce: "3", slot: "4", before: 5, after: 6, deltas: [["0", "-5000"], ["7", "12"]] };
const handover = { kind: "handover", chain: 8, key: 2, nonce: "9", next: 10 };
// In the page: call a feature, with byte fields given as fill values and integers as strings.
const call = (page, method, arg) => page.evaluate(async ([method, arg]) => {
  const w = window.wallet ??= window.use(), a = w.accounts[0], f = w.features, d = v => new Uint8Array(50).fill(v);
  const pq = r => ({ ...r, nonce: BigInt(r.nonce), key: d(r.key), ...(r.kind === "leg"
    ? { tx: d(r.tx), slot: BigInt(r.slot), before: d(r.before), after: d(r.after), deltas: r.deltas.map(([x, y]) => ({ asset: BigInt(x), delta: BigInt(y) })) }
    : { chain: d(r.chain), next: d(r.next) }) });
  const flat = o => o && Object.fromEntries(Object.entries(o).map(([k, v]) => [k, v instanceof Uint8Array ? [...v] : v]));
  try {
    switch (method) {
      case "connect": return (await f["standard:connect"].connect(arg)).accounts.map(x => ({ address: x.address, publicKey: [...x.publicKey] }));
      case "disconnect": await f["standard:disconnect"].disconnect(); return w.accounts.length;
      case "message": return flat((await f["solana:signMessage"].signMessage({ account: a, message: Uint8Array.from(arg) }))[0]);
      case "transaction": return flat((await f["solana:signTransaction"].signTransaction({ account: a, transaction: Uint8Array.from(arg.wire), chain: arg.chain }))[0]);
      case "pq": return flat((await f["solanasquared:signPqLeg"].signPqLeg({ account: a, request: pq(arg) }))[0]);
      case "zoda": return flat(await f["solanasquared:verifyZodaLight"].verifyZodaLight({ header: new Uint8Array(372), availability: new Uint8Array() }));
    }
  } catch (e) { return { error: e.message }; }
}, [method, arg]);

/** `asking(run, answer)`: run a call that needs approval; `answer` is the window's button, or undefined for a wallet that does not ask. */
async function exercise(page, asking) {
  await page.waitForFunction(() => window.found().length === 1);
  const [account] = await asking(() => call(page, "connect"), "Approve");
  const key = b(account.publicKey);
  const text = new TextEncoder().encode("hello from a dApp");
  const m = await asking(() => call(page, "message", [...text]), "Approve");
  assert.deepEqual(m.signedMessage, [...text]);
  assert(ed25519.verify(b(m.signature), text, key));
  const t = transfer(key, 1234n);
  assert.match((await call(page, "message", [...t.message])).error, /is a Solana transaction/);
  const signed = await asking(() => call(page, "transaction", { wire: [...t.wire], chain: "solana:devnet" }), "Approve");
  assert.deepEqual(signed.signedTransaction.slice(65), [...t.message]);
  assert(ed25519.verify(b(signed.signedTransaction.slice(1, 65)), t.message, key));
  assert.match((await call(page, "transaction", { wire: [...t.wire], chain: "solana:mainnet" })).error, /test networks only/);
  assert.match((await call(page, "transaction", { wire: [...transfer(fill(32, 3), 1n).wire] })).error, /does not ask for this account/);
  const signatures = {};
  for (const request of [leg, handover]) {
    const s = await asking(() => call(page, "pq", request), "Approve");
    assert.equal(s.signature?.length, 3309, JSON.stringify(s).slice(0, 200));
    assert(ml_dsa65.verify(b(s.signature), b(s.signedDigest), b(s.publicKey), { context: CTX }));
    assert(!ml_dsa65.verify(b(s.signature), b(s.signedDigest), b(s.publicKey)), "the signature is bound to the wallet context");
    signatures[request.kind] = s;
  }
  assert.match((await call(page, "zoda")).error, /no ZODA verifier/);
  return { account, signatures };
}

const hex = v => Buffer.from(v).toString("hex");
let context, browser;
try {
  context = await chromium.launchPersistentContext(join(tmp, "profile"), { channel: "chromium", headless: true,
    args: ["--disable-extensions-except=" + extension, "--load-extension=" + extension] });
  const page = await context.newPage();
  await page.goto(site + "/dapp");
  let windows = 0;
  const asking = async (run, answer) => {
    const opened = context.waitForEvent("page"), result = run(), popup = await opened;
    windows++;
    await popup.locator(".site").waitFor();
    assert.equal(await popup.locator(".site").textContent(), site);
    const lines = await popup.locator(".lines").innerText();
    await popup.getByRole("button", { name: answer }).click();
    const out = await result;
    asking.lines = lines;
    return out;
  };
  await page.waitForFunction(() => window.found().length === 1);
  assert.deepEqual(await call(page, "connect", { silent: true }), []);
  assert.match((await asking(() => call(page, "connect"), "Decline")).error, /declined/);
  // The page's own messages reach the worker, which still wants a connected site.
  const raw = await page.evaluate(() => new Promise(done => {
    addEventListener("message", e => e.data.to === "page" && e.data.id === "raw" && done(e.data.reply));
    postMessage({ channel: "solana2-pq-wallet/1", to: "wallet", id: "raw", request: { method: "signMessage", address: "x", message: { $b: "" } } });
  }));
  assert.match(raw.error, /Connect this site first/);
  const first = await exercise(page, asking);
  assert.match((await asking(() => call(page, "message", [104, 105]), "Decline")).error, /declined/);
  await asking(() => call(page, "transaction", { wire: [...transfer(b(first.account.publicKey), 77n).wire] }), "Approve");
  assert.match(asking.lines, /Transfer 77 lamports from/);
  await asking(() => call(page, "pq", leg), "Approve");
  assert.match(asking.lines, /Pay 5000 of lamports[\s\S]*Receive 12 of asset 7/);
  // The user disconnects from the toolbar popup; the page learns of it.
  const toolbar = await context.newPage();
  const [worker] = context.serviceWorkers();
  await toolbar.goto(new URL("/popup.html", worker.url()).href);
  await toolbar.getByRole("button", { name: "Disconnect" }).click();
  await page.waitForFunction(() => window.wallet.accounts.length === 0);
  assert.deepEqual(await call(page, "connect", { silent: true }), []);
  assert.deepEqual(await page.evaluate(() => window.changes), [1, 0]);
  // With the extension present the embedded provider steps aside.
  const both = await context.newPage();
  await both.goto(site + "/embedded");
  await both.waitForFunction(() => window.found().length > 0);
  assert.equal(await both.evaluate(() => window.found().length), 1);
  assert.equal(await both.evaluate(() => localStorage.length), 0);

  browser = await chromium.launch();
  const plain = await browser.newPage();
  await plain.goto(site + "/embedded");
  const embedded = await exercise(plain, run => run());
  assert.equal(await call(plain, "disconnect"), 0);
  await plain.reload();
  assert.deepEqual((await call(plain, "connect"))[0], embedded.account, "the same key after a reload");

  // Releases made by pqtr-sched itself; the last leaf of an uneven tree pairs with itself.
  const lines = async name => Object.fromEntries((await readFile(here + name, "utf8")).split("\n").filter(l => l && l[0] !== "#").map(l => l.split(" ")));
  const { root, release1, release4 } = await lines("guardian.txt");
  const opens = await plain.evaluate(({ root, releases }) => {
    const un = h => Uint8Array.from(h.match(/../g), x => parseInt(x, 16)), f = window.found()[0].features["solanasquared:signPqLeg"];
    const guardian = { member: 9, chainId: 77n, epoch: 3n, count: 5, root: un(root) };
    return releases.map(([index, lane, h]) => { const b = un(h); return f.verifyGuardianRelease(guardian, BigInt(lane), { member: 9, index, seed: b.slice(0, 64),
      keyHash: b.slice(64, 96), siblings: [96, 128, 160].map(i => b.slice(i, i + 32)) }); });
  }, { root, releases: [[1, 1, release1], [4, 4, release4], [1, 2, release1], [4, 4, "06" + release4.slice(2)], [4, 4, release4.slice(0, 192) + "00" + release4.slice(194)]] });
  assert.deepEqual(opens, [true, true, false, false, false]);

  // vectors.txt is what panzk-zkvm's tests/solana_squared_wallet_ext.rs checks with the receiver's code.
  const header = Uint8Array.from({ length: 372 }, (_, i) => i % 251), { leg: l, handover: h } = embedded.signatures;
  const read = parseHeader(header);
  const vectors = { public_key: l.publicKey, device: l.device, leg: l.signedDigest, leg_signature: l.signature, handover: h.signedDigest,
    handover_signature: h.signature, header, header_digest: headerDigest(header), zoda: read.zoda, exits_total: [...new Uint8Array(new BigUint64Array([read.exitsTotal]).buffer)] };
  if (process.argv.includes("--write-vectors"))
    await writeFile(here + "vectors.txt", Object.entries(vectors).map(([k, v]) => k + " " + hex(v) + "\n").join(""));
  const pinned = await lines("vectors.txt");
  for (const name of ["leg", "handover", "header_digest", "zoda", "exits_total"]) assert.equal(hex(vectors[name]), pinned[name], name);
  console.log("Extension: discovery, connect, message, transaction, leg and handover through " + windows + " approval windows; declines, a disguised transaction, mainnet and an unconnected page refused; disconnect from the toolbar");
  console.log("Embedded: the same calls with no window, the same key after a reload, it yields to the extension, and pqtr-sched releases check");
} finally {
  await context?.close(); await browser?.close(); server.close();
  await rm(tmp, { recursive: true, force: true });
}
