// SPDX-License-Identifier: AGPL-3.0-or-later
// A wallet that a passkey opens, in Chromium with an authenticator that DevTools simulates: in a page that embeds the wallet, and in the extension.
// The authenticator makes its secrets as a security key does (CTAP2 `hmac-secret`) and touches itself. What the wallet signs is checked here, outside it.
//   NODE_PATH=~/tools/playwright/node_modules node wallet-ext/passkey-check.mjs [--wasm DIR] [--shots DIR]
import assert from "node:assert/strict";
import { appendFile, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { createServer } from "node:http";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { ed25519 } from "@noble/curves/ed25519.js";
import { build } from "esbuild";
import { buildExtension } from "./build.mjs";

const { chromium, firefox } = createRequire(import.meta.url)("playwright");
const here = fileURLToPath(new URL(".", import.meta.url)), arg = n => process.argv.includes(n) ? process.argv[process.argv.indexOf(n) + 1] : undefined;
const tmp = await mkdtemp(join(tmpdir(), "passkey-")), extension = (await buildExtension(join(tmp, "ext"), arg("--wasm"), arg("--passkey"))).chrome, shots = arg("--shots");
const step = s => console.log(s), un = h => Uint8Array.from(Buffer.from(h, "hex"));
const light = JSON.parse(await readFile(here + "fixtures/light.json", "utf8"));
const networkOf = (vault, anchor) => ({ name: "Test instance", rpc: "http://127.0.0.1:8899", sequencer: "http://127.0.0.1:9000", bridge: "61".repeat(32), vault, chain: "0b".repeat(50), instance: "0a".repeat(32), anchor, solana: null, programs: [], oneTime: true });
const vault = light.anchor.slice(16, 80), other = "44".repeat(32), networks = [networkOf(vault, light.anchor), networkOf(other, light.anchor.slice(0, 16) + other + light.anchor.slice(80))];

const page_ = `import { installEmbedded } from "./src/embedded.ts"; import { checkRpIdHash, relyingParty, support } from "./src/passkey.ts";
  const hex = b => Array.from(b, x => x.toString(16).padStart(2, "0")).join(""), networks = ${JSON.stringify(networks)};
  import * as buckets from "./src/bucket-history.ts";
  window.buckets = buckets;
  window.rpCheck = checkRpIdHash; window.rp = relyingParty; window.support = support; window.at = Number(localStorage.at ?? 0);
  window.ready = fetch("/style.css").then(r => r.text()).then(style => {
    const { wallet, keeper } = installEmbedded({ wasm: "/wallet.wasm", prover: "/prover.wasm", style, network: () => networks[window.at] });
    window.keeper = keeper;
    window.connect = async silent => { const { accounts } = await wallet.features["standard:connect"].connect({ silent }); return accounts[0]?.address; };
    window.seen = async () => { const [account] = wallet.accounts, f = wallet.features; return { address: account.address, device: hex(f["solanasquared:signPqLeg"].device(account).digest), account: hex(await f["solanasquared:oneTime"].key(account)), pays: hex((await f["solanasquared:receive"].address(0n)).address) }; };
    window.sign = async text => { const [s] = await wallet.features["solana:signMessage"].signMessage({ account: wallet.accounts[0], message: new TextEncoder().encode(text) }); return { key: hex(wallet.accounts[0].publicKey), signature: hex(s.signature) }; };
  });`;
const bundled = (await build({ stdin: { contents: page_, resolveDir: here, loader: "ts" }, bundle: true, write: false, format: "iife", target: "es2022" })).outputFiles[0].text;
const files = { "/panzk_passkey.wasm": [await readFile(extension + "/panzk_passkey.wasm"), "application/wasm"], "/cipherclerk.js": [await readFile(extension + "/cipherclerk.js"), "text/javascript"], "/page.js": [bundled, "text/javascript"], "/style.css": [await readFile(here + "style.css"), "text/css"], "/wallet.wasm": [await readFile(extension + "/wallet.wasm"), "application/wasm"], "/prover.wasm": [await readFile(extension + "/prover.wasm"), "application/wasm"] };
const server = createServer((q, s) => { const f = files[q.url]; if (f) return s.setHeader("content-type", f[1]).end(f[0]); s.setHeader("content-type", "text/html").end('<!doctype html><title>page</title><script src="/page.js"></script>'); });
await new Promise(r => server.listen(0, "127.0.0.1", r));
const site = "http://localhost:" + server.address().port;

/** An authenticator for the page's tab. `prf` is whether it can make secrets. */
async function authenticator(context, page, prf = true) {
  const cdp = await context.newCDPSession(page);
  await cdp.send("WebAuthn.enable", { enableUI: false });
  const { authenticatorId } = await cdp.send("WebAuthn.addVirtualAuthenticator", { options: { protocol: "ctap2", ctap2Version: "ctap2_1", transport: "internal", hasResidentKey: true, hasUserVerification: true, isUserVerified: true, automaticPresenceSimulation: true, hasPrf: prf } });
  return { held: async () => (await cdp.send("WebAuthn.getCredentials", { authenticatorId })).credentials, remove: () => cdp.send("WebAuthn.removeVirtualAuthenticator", { authenticatorId }),
    drop: credentialId => cdp.send("WebAuthn.removeCredential", { authenticatorId, credentialId }) };
}

async function embedded() {
  const browser = await chromium.launch({ channel: "chromium" }), context = await browser.newContext(), page = await context.newPage();
  try {
    context.setDefaultTimeout(20_000);
    await page.goto(site);
    const key = await authenticator(context, page), enter = async () => { await page.goto(site); await page.evaluate(() => window.ready); };
    await enter();
    assert.notEqual(await page.evaluate(() => window.support()), "no");
    const open = which => page.evaluate(async w => { await window.keeper.passkey(w); await window.connect(false); return window.seen(); }, which);

    const mine = await open("new");
    for (const [k, v] of Object.entries(mine)) assert(v.length >= 32, k + " is not there");
    const { signature, key: pk } = await page.evaluate(() => window.sign("hello"));
    assert(ed25519.verify(un(signature), new TextEncoder().encode("hello"), un(pk)));
    const [credential, ...none] = await key.held();
    assert(credential.isResidentCredential && !none.length);
    const stored = await page.evaluate(() => localStorage.getItem("solana2-cipherclerk/2/vault")), record = JSON.parse(stored);
    assert.deepEqual([record.v, Object.keys(record), Object.keys(record.passkey)], [3, ["v", "kdf", "passkey"], ["id", "salt"]], "which passkey and what to ask it, and no key, sealed or not");
    assert.equal(record.passkey.id, credential.credentialId);
    assert.equal(await page.evaluate(() => new Promise(r => { const q = indexedDB.open("solana2-cipherclerk"); q.onsuccess = () => { const n = q.result.objectStoreNames.length; q.result.close(); indexedDB.deleteDatabase("solana2-cipherclerk").onsuccess = () => r(n); }; })), 0, "nor in the browser's database");
    await assert.rejects(page.evaluate(() => window.keeper.backup()), /no recovery code/);
    step("a passkey opens a wallet, which signs; the browser keeps the passkey's id and a salt");

    await enter();
    assert.equal(await page.evaluate(() => window.connect(true)), undefined, "a visit asks for nothing");
    assert.deepEqual(await page.evaluate(() => window.keeper.ofPasskey()), { makes: true, open: false });
    assert.deepEqual(await open("here"), mine);
    step("after a reload the same passkey opens the same wallet");

    await enter();
    const asked = page.evaluate(() => window.connect(false));
    // The dialog is in a closed shadow tree. Its button is the last thing that the keyboard comes to.
    await page.waitForFunction(() => [...document.documentElement.children].some(e => e.tagName === "DIV"));
    if (shots) await page.screenshot({ path: join(shots, "passkey-locked.png") });
    await page.keyboard.press("Tab"); await page.keyboard.press("Tab"); await page.keyboard.press("Shift+Tab"); await page.keyboard.press("Tab"); await page.keyboard.press("Enter");
    assert.equal(await asked, mine.address);
    step("what a page asks of a locked wallet is answered after one press");

    await page.evaluate(() => window.keeper.remove());
    await enter();
    assert.equal(await page.evaluate(() => window.keeper.exists()), false);
    assert.equal(await page.evaluate(() => localStorage.getItem("solana2-cipherclerk/2/vault")), null);
    assert.deepEqual(await open("mine"), mine, "found again among this site's passkeys, by the authenticator alone");
    step("signed out and in again: the same Solana address, ML-DSA device, one-time keys and payment address");

    await page.evaluate(() => { localStorage.at = 1; });
    await enter();
    const there = await open("here");
    assert.deepEqual([there.address, there.device, there.pays], [mine.address, mine.device, mine.pays]);
    assert.notEqual(there.account, mine.account);
    step("in another vault it has other one-time keys");

    await page.evaluate(() => { localStorage.at = 0; window.keeper.remove(); });
    await enter();
    const second = await open("new");
    for (const k of Object.keys(mine)) assert.notEqual(second[k], mine[k], k);
    // The one that is gone cannot be opened, and what is there stays.
    const gone = (await key.held()).find(c => c.credentialId !== credential.credentialId);
    await key.drop(gone.credentialId);
    await enter();
    await assert.rejects(open("here"), /No passkey was used/);
    assert.deepEqual(await page.evaluate(() => window.keeper.ofPasskey()), { makes: true, open: false });
    step("another passkey is another wallet, and without its passkey a wallet does not open");

    await key.remove();
    await page.evaluate(() => window.keeper.remove());
    await gated(context, page);
  } finally { await browser.close(); }
}

/** A passkey that can only sign: the browser stores the wallet, and the wallet asks the passkey before it opens. */
async function gated(context, page) {
  const device = await authenticator(context, page, false), enter = async () => { await page.goto(site); await page.evaluate(() => window.ready); };
  const record = () => page.evaluate(() => localStorage.getItem("solana2-cipherclerk/2/vault")), state = () => page.evaluate(() => window.keeper.ofPasskey());
  const passkey = which => page.evaluate(w => window.keeper.passkey(w), which), address = silent => page.evaluate(s => window.connect(s), silent);
  // The dialogs are in a closed shadow tree: the one that is up is pressed by the keyboard, and gone when the next is another element.
  const dialog = async shot => { const d = await page.waitForFunction(() => [...document.documentElement.children].find(e => e.tagName === "DIV")); if (shots) await page.screenshot({ path: join(shots, shot + ".png") }); return d; };
  const press = async (d, tabs) => { for (let i = 0; i < tabs; i++) await page.keyboard.press("Tab"); await page.keyboard.press("Enter"); await page.waitForFunction(e => !e.isConnected, d); };
  await enter();
  const no = assert.rejects(passkey("new"), /No wallet was made/);
  await dialog("passkey-store"); await page.keyboard.press("Escape"); await no;
  assert.equal(await record(), null);
  // The browser is told that the first passkey is of no use, and the simulated authenticator keeps it all the same.
  for (const c of await device.held()) await device.drop(c.credentialId);

  // One press of Tab for each button up to the one that is meant.
  const made = passkey("new");
  await press(await dialog("passkey-store"), 2);
  await press(await dialog("passkey-code"), 3);
  assert.equal(await made, true, "the user said that they have the code");
  const mine = await address(false), stored = await record(), v = JSON.parse(stored), [credential, ...more] = await device.held(), code = await page.evaluate(() => window.keeper.backup());
  assert.equal(more.length, 0);
  assert.deepEqual([v.v, v.kdf, Object.keys(v), v.passkey.id, Buffer.from(v.passkey.key, "base64").length], [4, "browser", ["v", "kdf", "passkey", "iv", "ciphertext"], credential.credentialId, 64]);
  assert.deepEqual(await state(), { makes: false, open: true });
  step("a passkey without PRF: the user is told what storing the wallet means, stores it, and has its recovery code before it is used");

  await enter();
  assert.equal(await address(true), undefined, "a visit asks for nothing");
  assert.deepEqual(await state(), { makes: false, open: false });
  await assert.rejects(page.evaluate(() => window.keeper.backup()), /locked/);
  const real = await page.evaluate(async () => {
    const get = navigator.credentials.get.bind(navigator.credentials), copy = b => b.slice(0);
    navigator.credentials.get = async o => {
      const c = await get(o), { authenticatorData: a, clientDataJSON: j, signature: s } = c.response, had = [c.rawId, a, j, s].map(copy);
      // Every later question gets this answer again.
      navigator.credentials.get = async () => { const [rawId, authenticatorData, clientDataJSON, signature] = had.map(copy); return { rawId, response: { authenticatorData, clientDataJSON, signature } }; };
      return c;
    };
    await window.keeper.passkey("here"); return window.connect(false);
  });
  assert.equal(real, mine);
  assert((await device.held())[0].signCount > credential.signCount);
  const signed = await page.evaluate(() => window.sign("after a reload"));
  assert(ed25519.verify(un(signed.signature), new TextEncoder().encode("after a reload"), un(signed.key)));
  // The answer that opened it once, given again, is of an old challenge.
  await assert.rejects(passkey("here"), /did not sign for this wallet/);
  step("after a reload it is locked, its code too, until the passkey signs, and an old signature opens nothing");

  // Another passkey written into the record opens nothing: the ciphertext is of the first.
  await enter();
  const other = await page.evaluate(async () => {
    const c = await navigator.credentials.create({ publicKey: { challenge: new Uint8Array(32), rp: { id: "localhost", name: "x" }, user: { id: new Uint8Array(16), name: "x", displayName: "x" }, pubKeyCredParams: [{ type: "public-key", alg: -7 }], authenticatorSelection: { userVerification: "required" } } });
    const b64 = b => btoa(String.fromCharCode(...new Uint8Array(b))), k = c.response.getPublicKey();
    return { id: b64(c.rawId), key: b64(k.slice(k.byteLength - 64)) };
  });
  await page.evaluate(r => localStorage.setItem("solana2-cipherclerk/2/vault", r), JSON.stringify({ ...v, passkey: other }));
  await assert.rejects(passkey("here"), /lost the key/);
  assert.deepEqual(await state(), { makes: false, open: false });
  await page.evaluate(r => localStorage.setItem("solana2-cipherclerk/2/vault", r), stored);
  await device.drop(Buffer.from(other.id, "base64").toString("base64"));
  const again = address(false);
  await press(await dialog("passkey-stored-locked"), 2);
  assert.equal(await again, mine);
  await assert.rejects(passkey("mine"), /recovery code/);
  assert.equal(await record(), stored);
  step("another passkey in the record opens nothing, and what a page asks of the locked wallet is answered after one press");

  await page.evaluate(() => window.keeper.remove());
  await enter();
  await page.evaluate(c => window.keeper.restore(c), code);
  assert.equal(await address(false), mine);
  assert.equal(await state(), undefined);
  step("its recovery code opens the same account with no passkey");
}

async function gatedAlone() {
  const browser = await chromium.launch({ channel: "chromium" });
  try {
    const context = await browser.newContext(), page = await context.newPage();
    context.setDefaultTimeout(20_000);
    await page.goto(site); await page.evaluate(() => window.ready);
    await gated(context, page);
    await page.goto(site.replace("localhost", "127.0.0.1")); await page.evaluate(() => window.ready);
    assert.equal(await page.evaluate(() => window.support(true)), "no", "a passkey is of a domain, and this is a number");
  } finally { await browser.close(); }
}

async function custody() {
  const browser = process.argv.includes("--firefox") ? await firefox.launch() : await chromium.launch({ channel: "chromium" });
  try {
    const page = await browser.newPage();
    await page.goto(site); await page.evaluate(() => window.ready);
    for (const rp of ["0x7f.0.0.1", "0x7f000001"]) await assert.rejects(page.evaluate(r => window.rp(r), rp), /domain name/);
    await assert.rejects(page.evaluate(() => window.rpCheck("localhost", new Uint8Array(37).buffer)), /relying party/);
    await page.evaluate(async () => {
      const { rememberBuckets, resumeBuckets, verificationBuckets } = window.buckets;
      const first = { first_epoch: "10", from: "10", epoch: "10", buckets: [["a"]] };
      verificationBuckets(await resumeBuckets("test-pool", "0"), first);
      await rememberBuckets("test-pool", first);
      const next = { ...first, epoch: "11", buckets: [["a", "b"], ["c"]] };
      verificationBuckets(await resumeBuckets("test-pool", "0"), next);
      await rememberBuckets("test-pool", next);
    });
    const kept = await page.evaluate(async () => {
      window.at = -1; localStorage.at = "-1";
      await window.keeper.keep();
      const a = await window.connect(false);
      const prefix = "solana2/0000000000000000/" + a + "/";
      const lists = window.keeper.pageLists(prefix, () => true);
      await lists.set("activity", [{ detail: "history-check" }]);
      if (localStorage.getItem(prefix + "activity").includes("history-check") || "storeKey" in window.keeper) throw new Error("Exposed storage key or unsealed activity.");
      return { a, backup: await window.keeper.backup(), record: JSON.parse(localStorage.getItem("solana2-cipherclerk/2/vault")) };
    });
    assert.deepEqual(Object.keys(kept.record).sort(), ["ciphertext", "iv", "kdf", "v"]);
    const signed = await page.evaluate(() => window.sign("worker-custody"));
    assert(ed25519.verify(un(signed.signature), new TextEncoder().encode("worker-custody"), un(signed.key)));
    await page.reload(); await page.evaluate(() => window.ready);
    assert.equal(await page.evaluate(() => window.connect(false)), kept.a);
    const replay = await page.evaluate(async () => {
      const { rememberBuckets, resumeBuckets, verificationBuckets } = window.buckets;
      const cold = await resumeBuckets("test-pool", "0"), warm = await resumeBuckets("test-pool", "11");
      const next = { first_epoch: "10", from: "11", epoch: "12", buckets: [["c", "d"], ["e"]] };
      const full = verificationBuckets(cold, next), delta = verificationBuckets(warm, next);
      await rememberBuckets("test-pool", next);
      return { from: cold.from, full, delta, empty: (await resumeBuckets("different-pool", "0")).from };
    });
    assert.equal(replay.from, "11"); assert.equal(replay.empty, "0");
    assert.deepEqual(replay.full, { from: "10", buckets: [["a", "b"], ["c", "d"], ["e"]] });
    assert.deepEqual(replay.delta, { from: "11", buckets: [["c", "d"], ["e"]] });
    await assert.rejects(page.evaluate(() => window.buckets.rememberBuckets("test-pool", { first_epoch: "10", from: "12", epoch: "12", buckets: [[]] })), /rolled back/);
    step("after reload the wallet fetched only the open epoch and later epochs, and refused a rollback");
    const activity = await page.evaluate(a => window.keeper.pageLists("solana2/0000000000000000/" + a + "/", () => true).get("activity"), kept.a);
    assert.equal(activity[0].detail, "history-check");
    await page.evaluate(async code => { await window.keeper.remove(); await window.keeper.restore(code); }, kept.backup);
    assert.equal(await page.evaluate(() => window.connect(false)), kept.a);
    step("worker-generated wallet signed, reopened, and restored the same account");
  } finally { await browser.close(); }
}

async function authority() {
  const browser = await chromium.launch({ channel: "chromium" });
  try {
    const context = await browser.newContext(), page = await context.newPage();
    await page.goto(site);
    const device = await authenticator(context, page, false);
    await page.evaluate(() => window.ready);
    const result = await page.evaluate(async save => {
      const commitment = await window.keeper.enrollAuthority(), turn = crypto.getRandomValues(new Uint8Array(50));
      const approval = await window.keeper.approveTurn(commitment, turn);
      const fixture = save ? [commitment, turn, approval].map(v => v.toBase64()) : undefined;
      const key = await crypto.subtle.generateKey("Ed25519", false, ["sign", "verify"]);
      const bundle = await window.keeper.delegate(commitment, {
        publicKey: new Uint8Array(await crypto.subtle.exportKey("raw", key.publicKey)), epoch: 1n, channel: crypto.getRandomValues(new Uint8Array(32)), spendCap: 7n, expiry: 2n,
      });
      return { fixture, commitment: commitment.length, approval: approval.length, bundle: new TextDecoder().decode(bundle.slice(0, 8)) };
    }, !!arg("--turn-fixture"));
    if (result.fixture) await writeFile(arg("--turn-fixture"), Buffer.concat(result.fixture.map(value => Buffer.from(value, "base64"))));
    assert.equal(result.commitment, 32);
    assert(result.approval > 1000);
    assert.equal(result.bundle, "DRGDEL02");
    assert.equal((await device.held()).length, 1);
    step("a PRF-less ES256 passkey authorized a turn and a verified DRGDEL02 delegation");
  } finally { await browser.close(); }
}

async function extensionAuthority() {
  const context = await chromium.launchPersistentContext(join(tmp, "authority-profile"), { channel: "chromium", headless: true, args: ["--disable-extensions-except=" + extension, "--load-extension=" + extension] });
  try {
    const [worker] = context.serviceWorkers().length ? context.serviceWorkers() : [await context.waitForEvent("serviceworker")];
    const page = await context.newPage();
    await page.goto(new URL("popup.html", worker.url()).href);
    await authenticator(context, page, false);
    await page.getByText("Passkey authority", { exact: true }).click();
    await page.getByRole("button", { name: "Enroll a passkey" }).click();
    await page.waitForFunction(() => document.querySelector('[name="authority-commitment"]')?.value.length === 64);
    const pk = await page.evaluate(async () => {
      const key = await crypto.subtle.generateKey("Ed25519", false, ["sign","verify"]);
      return Array.from(new Uint8Array(await crypto.subtle.exportKey("raw", key.publicKey)), b => b.toString(16).padStart(2,"0")).join("");
    });
    for (const [name, value] of [["channel-public-key", pk], ["channel-id", "31".repeat(32)], ["epoch", "1"], ["spend-cap", "7"], ["expiry", "2"]]) {
      await page.locator('[name="' + name + '"]').fill(value);
    }
    await page.getByRole("button", { name: "Approve channel delegation" }).click();
    const save = page.getByRole("link", { name: "Save delegation bundle" });
    await save.waitFor({ timeout: 180_000 });
    const [download] = await Promise.all([page.waitForEvent("download"), save.click()]);
    assert.equal((await readFile(await download.path())).subarray(0, 8).toString(), "DRGDEL02");
    step("the extension enrolled a PRF-less authority and exported a verified binary delegation");
  } finally { await context.close(); }
}

async function extensionCeremony() {
  const probe = await build({ stdin: { resolveDir: here, contents: `import { makePasskey, askPasskey } from "./src/passkey.ts"; globalThis.checkCeremony = async () => {
    const p = await makePasskey(crypto.getRandomValues(new Uint8Array(32)), "Test wallet");
    const b64 = b => btoa(String.fromCharCode(...b));
    const q = await askPasskey({ id: b64(p.id), salt: b64(p.salt) });
    return p.prf.length === 32 && p.prf.every((b, i) => b === q.prf[i]);
  };` }, bundle: true, write: false, format: "iife" });
  await appendFile(extension + "/popup.js", "\n" + probe.outputFiles[0].text);
  const context = await chromium.launchPersistentContext(join(tmp, "rp-profile"), { channel: "chromium", headless: true, args: ["--disable-extensions-except=" + extension, "--load-extension=" + extension] });
  try {
    const [worker] = context.serviceWorkers().length ? context.serviceWorkers() : [await context.waitForEvent("serviceworker")];
    const page = await context.newPage();
    await page.goto(new URL("popup.html", worker.url()).href);
    await authenticator(context, page);
    assert.equal(await page.evaluate(() => window.checkCeremony()), true);
    step("Chrome extension registration and assertion returned the same PRF at the validated RP");
  } finally { await context.close(); }
}

async function offscreenTransport() {
  // Install a probe in the temporary extension's own service worker so it exercises the real sender checks.
  const probe = await build({ stdin: { resolveDir: here, contents: `import { offscreenProver } from "./src/offscreen-client.ts"; globalThis.probeProver = offscreenProver();` }, bundle: true, write: false, format: "iife" });
  await appendFile(extension + "/background.js", "\n" + probe.outputFiles[0].text);
  const context = await chromium.launchPersistentContext(join(tmp, "offscreen-profile"), { channel: "chromium", headless: true, args: ["--disable-extensions-except=" + extension, "--load-extension=" + extension] });
  try {
    const [worker] = context.serviceWorkers().length ? context.serviceWorkers() : [await context.waitForEvent("serviceworker")];
    const result = await worker.evaluate(async () => {
      for (let i = 0; i < 100 && typeof globalThis.probeProver !== "function"; i++) await new Promise(resolve => setTimeout(resolve, 50));
      if (typeof globalThis.probeProver !== "function") throw new Error("The transport probe did not load in " + location.href);
      const requests = await Promise.all([1, 2].map(async n => {
        const job = new Uint8Array([n]);
        try { await globalThis.probeProver(job); throw new Error("An unknown job was accepted."); }
        catch (e) { return { reason: e.message, detached: job.byteLength === 0 }; }
      }));
      const docs = await chrome.runtime.getContexts({ contextTypes: ["OFFSCREEN_DOCUMENT"] });
      return { requests, docs: docs.length };
    });
    assert.equal(result.docs, 1, JSON.stringify(result));
    for (const r of result.requests) { assert(r.detached); assert.match(r.reason, /not a spend to prove/i); }
    step("Chrome routed two transferred jobs through one offscreen document and returned the prover refusals");
  } finally { await context.close(); }
}

async function inExtension() {
  const context = await chromium.launchPersistentContext(join(tmp, "profile"), { channel: "chromium", headless: true, viewport: { width: 460, height: 900 }, args: ["--disable-extensions-except=" + extension, "--load-extension=" + extension] });
  try {
    context.setDefaultTimeout(20_000);
    const [worker] = context.serviceWorkers().length ? context.serviceWorkers() : [await context.waitForEvent("serviceworker")], base = new URL("/", worker.url()).href;
    const page = await context.newPage();
    await page.goto(base + "popup.html");
    const key = await authenticator(context, page), press = name => page.getByRole("button", { name, exact: true }).click(), address = () => page.locator("code.address").textContent();
    await page.getByRole("heading", { name: "With a passkey alone" }).waitFor();
    if (shots) await page.screenshot({ path: join(shots, "passkey-extension-setup.png"), fullPage: true });
    await press("Make a passkey");
    const mine = await address(), device = await page.locator("code.device").textContent();
    assert.equal((await key.held()).length, 1);
    await press("Lock");
    await press("Use your passkey");
    assert.deepEqual([await address(), await page.locator("code.device").textContent()], [mine, device]);
    assert(!JSON.stringify(await worker.evaluate(() => chrome.storage.local.get())).includes("ciphertext"));
    step("the extension makes a wallet of a passkey, locks it and opens the same one");
  } finally { await context.close(); }
}

try { if (process.argv.includes("--hardware")) await gatedAlone(); else if (process.argv.includes("--extension-authority")) await extensionAuthority(); else if (process.argv.includes("--ceremony")) await extensionCeremony(); else if (process.argv.includes("--offscreen")) await offscreenTransport(); else if (process.argv.includes("--custody")) await custody(); else if (process.argv.includes("--authority")) await authority(); else await Promise.all([embedded(), inExtension()]); step("done"); } finally { server.close(); await rm(tmp, { recursive: true, force: true }); }
