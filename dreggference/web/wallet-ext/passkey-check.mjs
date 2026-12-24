// SPDX-License-Identifier: AGPL-3.0-or-later
// A wallet that a passkey opens, in Chromium with an authenticator that DevTools simulates: in a page that embeds the wallet, and in the extension.
// The authenticator makes its secrets as a security key does (CTAP2 `hmac-secret`) and touches itself. What the wallet signs is checked here, outside it.
//   NODE_PATH=~/tools/playwright/node_modules node wallet-ext/passkey-check.mjs [--wasm DIR] [--shots DIR]
import assert from "node:assert/strict";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { createServer } from "node:http";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { ed25519 } from "@noble/curves/ed25519.js";
import { build } from "esbuild";
import { buildExtension } from "./build.mjs";

const { chromium } = createRequire(import.meta.url)("playwright");
const here = fileURLToPath(new URL(".", import.meta.url)), arg = n => process.argv.includes(n) ? process.argv[process.argv.indexOf(n) + 1] : undefined;
const tmp = await mkdtemp(join(tmpdir(), "passkey-")), extension = (await buildExtension(join(tmp, "ext"), arg("--wasm"))).chrome, shots = arg("--shots");
const step = s => console.log(s), un = h => Uint8Array.from(Buffer.from(h, "hex"));
const light = JSON.parse(await readFile(here + "fixtures/light.json", "utf8"));
const networkOf = (vault, anchor) => ({ name: "Test instance", rpc: "http://127.0.0.1:8899", sequencer: "http://127.0.0.1:9000", bridge: "61".repeat(32), vault, chain: "0b".repeat(50), instance: "0a".repeat(32), anchor, solana: null, programs: [], oneTime: true });
const vault = light.anchor.slice(16, 80), other = "44".repeat(32), networks = [networkOf(vault, light.anchor), networkOf(other, light.anchor.slice(0, 16) + other + light.anchor.slice(80))];

const page_ = `import { installEmbedded } from "./src/embedded.ts"; import { support } from "./src/passkey.ts";
  const hex = b => Array.from(b, x => x.toString(16).padStart(2, "0")).join(""), networks = ${JSON.stringify(networks)};
  window.support = support; window.at = Number(localStorage.at ?? 0);
  window.ready = fetch("/style.css").then(r => r.text()).then(style => {
    const { wallet, keeper } = installEmbedded({ wasm: "/wallet.wasm", prover: "/prover.wasm", style, network: () => networks[window.at] });
    window.keeper = keeper;
    window.connect = async silent => { const { accounts } = await wallet.features["standard:connect"].connect({ silent }); return accounts[0]?.address; };
    window.seen = async () => { const [account] = wallet.accounts, f = wallet.features; return { address: account.address, device: hex(f["solanasquared:signPqLeg"].device(account).digest), account: hex(await f["solanasquared:oneTime"].key(account)), pays: hex((await f["solanasquared:receive"].address(0n)).address) }; };
    window.sign = async text => { const [s] = await wallet.features["solana:signMessage"].signMessage({ account: wallet.accounts[0], message: new TextEncoder().encode(text) }); return { key: hex(wallet.accounts[0].publicKey), signature: hex(s.signature) }; };
  });`;
const bundled = (await build({ stdin: { contents: page_, resolveDir: here, loader: "ts" }, bundle: true, write: false, format: "iife", target: "es2022" })).outputFiles[0].text;
const files = { "/page.js": [bundled, "text/javascript"], "/style.css": [await readFile(here + "style.css"), "text/css"], "/wallet.wasm": [await readFile(extension + "/wallet.wasm"), "application/wasm"], "/prover.wasm": [await readFile(extension + "/prover.wasm"), "application/wasm"] };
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
    assert.equal(await page.evaluate(() => new Promise(r => { const q = indexedDB.open("solana2-cipherclerk"); q.onsuccess = () => r(q.result.objectStoreNames.length); })), 0, "nor in the browser's database");
    await assert.rejects(page.evaluate(() => window.keeper.backup()), /no recovery code/);
    step("a passkey opens a wallet, which signs; the browser keeps the passkey's id and a salt");

    await enter();
    assert.equal(await page.evaluate(() => window.connect(true)), undefined, "a visit asks for nothing");
    assert.equal(await page.evaluate(() => window.keeper.ofPasskey()), "locked");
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
    assert.equal(await page.evaluate(() => window.keeper.ofPasskey()), "locked");
    step("another passkey is another wallet, and without its passkey a wallet does not open");

    await key.remove();
    const old = await authenticator(context, page, false);
    await page.evaluate(() => window.keeper.remove());
    await enter();
    await assert.rejects(open("new"), /gives no secret/);
    assert.equal(await page.evaluate(() => window.keeper.exists()), false);
    step(`an authenticator without the extension is refused, and no wallet is left behind (${(await old.held()).length} passkeys)`);
  } finally { await browser.close(); }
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

try { await Promise.all([embedded(), inExtension()]); step("done"); } finally { server.close(); await rm(tmp, { recursive: true, force: true }); }
