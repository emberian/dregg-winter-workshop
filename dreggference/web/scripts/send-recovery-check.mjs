import { deployment } from "./pool5-fixture.mjs";
// Run in web/ with Playwright and Chrome. Mock the local daemon, use the real vault.
import { keccak_256 } from "@noble/hashes/sha3.js";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import assert from "node:assert/strict";
import { randomBytes } from "node:crypto";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { createRequire } from "node:module";
import { createServer } from "vite";
import { checkBenchmarkTimeout, checkClear, loseOrder, refuseBlindRetry } from "./wallet-lifecycle-check.mjs";
const { chromium } = createRequire(import.meta.url)("playwright");
const launch = () => chromium.launch({ channel: process.env.CHROME_CHANNEL || "chrome" });
let browser = await launch();
// Only this isolated Vite fixture reuses a random synthetic wallet between
// processes. The production demo has a new owner on each unlock.
const fixtureOwner = [...randomBytes(32)];
// A test-only transform needs its own cache when other wallet checks run.
const cacheDir = mkdtempSync(join(tmpdir(), "dregg-send-test-"));
const server = await createServer({
  cacheDir,
  server: { host: "127.0.0.1", port: 0, strictPort: false, hmr: false },
  plugins: [{
    name: "test-reopen-same-demo-wallet",
    enforce: "pre",
    transform(source, id) {
      if (!id.endsWith("/src/webauthn_prf.ts")) return;
      const marker = "const prf = randomBytes(32);";
      assert.ok(source.includes(marker));
      return source.replace(marker, `const prf = Uint8Array.of(${fixtureOwner.join(",")});`);
    }
  }]
});
try {
  await server.listen();
  const base = server.resolvedUrls.local[0];
  const url = new URL(base);
  url.searchParams.set("api", url.origin);
  const errors = [], requests = [];
  let online = false;
  let slot = 100;
  let snapshot = {};
  async function walletPage(context) {
    const page = await context.newPage();
    page.setDefaultTimeout(10000);
    page.on("pageerror", error => errors.push(error.message));
    await page.route("**/*", route => new URL(route.request().url()).origin === url.origin ? route.continue() : route.abort());
    await page.route("**/v1/**", route => {
      const req = route.request();
      requests.push([req.method(), new URL(req.url()).pathname + new URL(req.url()).search]);
      return route.fulfill(online ? { json: { ...deployment, current_slot: String(slot), assets: { wsol: "01".repeat(32), usdc: "03".repeat(32) }, min_security_tier: "Everyday80", ...(req.url().includes("/v1/sync?") ? snapshot : {}) } }
        : { status: 503, json: { error: "Unavailable" } });
    });
    return page;
  }

  const firstContext = await browser.newContext();
  let page = await walletPage(firstContext);
  await page.goto(url.href);
  await page.click("#demo-passkey");
  await page.waitForFunction(() => document.querySelector("#scan-status-text").textContent.includes("Scan unavailable"));
  assert.equal(await page.locator("#balance-usdc").textContent(), "—");
  await page.click("#tab-send");
  await page.click("#send-lookup summary");
  await page.fill("#send-reference", "ab".repeat(32));
  online = true;
  await page.click("#check-send");
  await page.waitForFunction(() => document.querySelector("#send-placement").textContent.includes("may still settle"));
  assert.deepEqual(requests.slice(-2), [["GET", "/v1/status"], ["GET", "/v1/sync?after=0"]]);
  assert.equal(await page.textContent("#spend-tier"), "Everyday80");
  // Seal 13 real pairs to this unlocked wallet's public address. Only the
  // second slot belongs to it. Reconstruct the relay tree independently.
  const pairs = await page.evaluate(async scope => {
    const { VaultWasm, descriptorFromBytes, makeStandardNote } = await import("/src/vault.ts");
    const { sealTransfer } = await import("/src/sync.ts");
    const { base64ToBytes, hexToBytes, bytesToHex, concatBytes, packFields, textBytes, u32le } = await import("/src/encoding.ts");
    const vault = await VaultWasm.load({ threads: 1 });
    const word = n => new Uint8Array(32).fill(n);
    const owner = descriptorFromBytes(base64ToBytes(document.querySelector("#receiving-address").textContent.split(":")[1]));
    const other = await vault.open(word(37));
    const pairs = [];
    for (let i = 0; i < 13; i++) {
      const notes = [makeStandardNote(word(1), 10n, other.ownerRoot), makeStandardNote(word(1), BigInt(13 + i), owner.ownerRoot)];
      const pair = await sealTransfer(vault, hexToBytes(scope), [other, owner], notes, "pool5_l1");
      const commitments = [];
      for (const note of notes) commitments.push(bytesToHex(await vault.noteCommitment(note)));
      pairs.push({ commitments, memos: pair.relayFields.drgdisc3_memos,
        hashInput: bytesToHex(concatBytes(textBytes("DRGJS5/MEMO/v1"), u32le(2), packFields(pair.memos))) });
    }
    await vault.clear();
    return pairs;
  }, deployment.pool_scope);
  const node = children => Buffer.from(turboshake256(Buffer.concat([
    Buffer.from("DRGPQN1"), ...children.map(c => Buffer.from(c, "hex")),
  ]), { D: 31, dkLen: 32 })).toString("hex");
  let empty = "00".repeat(32);
  let layer = pairs.flatMap(p => p.commitments);
  const paths = layer.map(() => []);
  for (let level = 0; level < 12; level++) {
    while (layer.length % 4) layer.push(empty);
    paths.forEach((steps, index) => {
      const at = index >> (2 * level);
      const siblings = layer.slice(at & ~3, (at & ~3) + 4);
      siblings.splice(at % 4, 1);
      steps.push({ position: at % 4, siblings });
    });
    layer = Array.from({ length: layer.length / 4 }, (_, i) => node(layer.slice(i * 4, i * 4 + 4)));
    empty = node(Array(4).fill(empty));
  }
  snapshot = {
    pool_root: layer[0], leaf_count: paths.length, paths: { ...paths },
    drgdisc3_pairs: pairs.map((p, i) => ({
      first_leaf_index: String(2 * i), cm_out0: p.commitments[0], cm_out1: p.commitments[1],
      memo_hash: Buffer.from(keccak_256(Buffer.from(p.hashInput, "hex"))).toString("hex"), memos: p.memos,
    })),
  };
  const memo = snapshot.drgdisc3_pairs[0].memo_hash;
  await page.fill("#send-reference", "");
  await page.press("#send-reference", "Enter");
  await page.locator("#recovered-send").waitFor({ state: "visible", timeout: 7000 });
  const prior = requests.length;
  assert.equal(await page.locator("#recovered-send option").count(), 13);
  await page.click("#recovered-next");
  assert.equal(await page.locator("#recovered-send option").count(), 2);
  await page.selectOption("#recovered-send", "12");
  assert.equal(await page.inputValue("#send-reference"), memo);
  assert.match(await page.textContent("#send-placement"), /leaves 0 and 1.*Pool5/);
  assert.match(await page.textContent("#recovered-send"), /change 0\.000000013 wSOL/);
  assert.equal(requests.length, prior);
  assert.ok(requests.every(([method, path]) => method === "GET" && !path.includes(memo)));
  await page.check("#require-standard");
  assert.equal(await page.textContent("#spend-tier"), "Standard128");
  await page.uncheck("#require-standard");
  assert.equal(await page.textContent("#spend-tier"), "Everyday80");
  online = false;
  await page.click("#check-send");
  await page.waitForFunction(() => document.querySelector("#send-placement").textContent.includes("Scan failed"));
  assert.equal(await page.locator("#recovered-send option").count(), 0);
  online = true;
  await page.click("#check-send");
  await page.locator("#recovered-send").waitFor({ state: "visible", timeout: 7000 });
  slot = 850;
  await loseOrder(page, slot);
  await page.click("#tab-wallet");
  await page.click("#lock-wallet");
  assert.equal(await page.inputValue("#send-reference"), "");
  assert.equal(await page.textContent("#send-placement"), "");
  assert.equal(await page.locator("#recovered-send option").count(), 0);
  async function recover(page) {
    assert.equal(await page.inputValue("#send-reference"), "");
    assert.equal(await page.locator("#recovered-send option").count(), 0);
    await page.click("#demo-passkey");
    await page.click("#tab-send");
    await page.click("#send-lookup summary");
    await page.locator("#recovered-send").waitFor({ state: "visible" });
    await page.click("#recovered-next");
    await page.selectOption("#recovered-send", "12");
    assert.equal(await page.inputValue("#send-reference"), memo);
    assert.match(await page.textContent("#send-placement"), /leaves 0 and 1.*Pool5/);
    assert.match(await page.textContent("#recovered-send"), /change 0\.000000013 wSOL/);
  }
  await page.reload();
  await recover(page);
  // An empty second scan cannot establish that the previous swap did not land.
  const beforeEviction = snapshot;
  snapshot = { ...snapshot, drgdisc3_pairs: [] };
  await page.click("#check-send");
  await page.waitForFunction(() => document.querySelector("#send-placement").textContent.includes("may still settle"));
  await refuseBlindRetry(page);
  snapshot = beforeEviction;
  await page.close();
  page = await walletPage(firstContext);
  await page.goto(url.href);
  await recover(page);
  await browser.close();
  browser = await launch();
  page = await walletPage(await browser.newContext());
  await page.goto(url.href);
  await recover(page);
  // The same root and paths without the old deliveries cannot recover them.
  snapshot = { ...snapshot, drgdisc3_pairs: [] };
  await page.click("#check-send");
  await page.waitForFunction(() => document.querySelector("#send-placement").textContent.includes("may still settle"));
  assert.equal(await page.locator("#recovered-send option").count(), 0);
  assert.ok(requests.every(([method, path]) => method === "GET" && !path.includes(memo)));
  await checkClear(page);
  await checkBenchmarkTimeout(page);
  assert.deepEqual(errors, []);
  console.log("Offline unlock, reload, new tab, fresh browser, evicted delivery, fresh auction slot, lost order reply, serialized lock and benchmark timeout passed.");
} finally {
  await browser.close();
  await server.close();
  rmSync(cacheDir, { recursive: true, force: true });
}
