import { d2 } from "./pool5-fixture.mjs";
// Isolated test tab and daemon. Exercise the real memo sealing / opening paths.
// No network POST. Synthetic funding and stub proofs only reach a lost reply.
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { keccak_256 } from "@noble/hashes/sha3.js";
import assert from "node:assert/strict";
import { randomBytes } from "node:crypto";
import { mkdtempSync, rmSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { createServer } from "vite";
import { loseOrder, refuseBlindRetry } from "./wallet-lifecycle-check.mjs";

const { chromium } = createRequire(import.meta.url)("playwright");
const cacheDir = mkdtempSync(join(tmpdir(), "dregg-operations-"));
const owner = [...randomBytes(32)];
const server = await createServer({
  cacheDir, server: { host: "127.0.0.1", port: 0, strictPort: false, hmr: false },
  plugins: [{
    name: "test-repeatable-owner", enforce: "pre",
    transform(source, id) {
      if (id.endsWith("/src/webauthn_prf.ts")) {
        return source.replace("const prf = randomBytes(32);",
          `const prf = location.hash === "#other" ? randomBytes(32) : Uint8Array.of(${owner});`);
      }
    },
  }],
});
let browser;
try {
  await server.listen();
  browser = await chromium.launch({ channel: process.env.CHROME_CHANNEL || "chrome" });
  const url = new URL(server.resolvedUrls.local[0]);
  url.searchParams.set("api", url.origin);
  url.searchParams.set("task", "recover");
  const page = await browser.newPage({ viewport: { width: 375, height: 840 } });
  page.setDefaultTimeout(8000);
  const errors = [], calls = [];
  const word = n => n.repeat(32);
  const status = {
    ...d2, current_slot: "850", assets: { wsol: word("01"), usdc: word("03") },
    min_security_tier: "Everyday80", pool_root: word("04"),
    clean_assoc_root: word("05"), bad_gap_root: word("06"), relayer_pubkey: word("07"),
  };
  let snapshot = { leaf_count: 1, paths: { 0: [] }, association_witnesses: [{
    deposit_leaf_idx: 0, assoc_leaf_idx: 0, clean_path: [], gap_path: [], bad_gap_lo: 0, bad_gap_hi: 2, gap_slot_idx: 0,
  }] };
  let offline = false;
  page.on("pageerror", err => errors.push(err.message));
  await page.route("**/*", route => {
    const request = route.request();
    const target = new URL(request.url());
    if (target.origin !== url.origin || request.method() !== "GET") {
      errors.push("unexpected origin or method");
      return route.abort();
    }
    if (!target.pathname.startsWith("/v1/")) return route.continue();
    calls.push(target.pathname + target.search);
    if (target.pathname === "/v1/sync" && offline) return route.fulfill({ status: 503, json: { error: "Offline" } });
    return route.fulfill({ json: { ...status, ...(target.pathname === "/v1/sync" && snapshot) } });
  });
  const storage = () => page.evaluate(() => Object.values(sessionStorage).sort());
  const open = async () => {
    await page.click("#demo-passkey");
    await page.waitForSelector("#send-lookup[open]");
    await page.waitForSelector("#refresh-sync:not([disabled])", { state: "attached" });
  };
  await page.goto(url.href);
  await open();
  await page.evaluate(async () => {
    const { VaultWasm, makeStandardNote } = await import("/src/vault.ts");
    const { DreggFiApi } = await import("/src/api.ts");
    const { bytesToHex, hexToBytes, concatBytes, textBytes, u32le, packFields } = await import("/src/encoding.ts");
    const { keccak_256 } = await import("/node_modules/@noble/hashes/sha3.js");
    const assetId = new Uint8Array(32).fill(1), amount = 100000000n;
    const preimage = makeStandardNote(assetId, amount, hexToBytes(document.querySelector("#owner-root").textContent));
    VaultWasm.prototype.openDeposit = async () => {}; // synthetic funding only
    VaultWasm.prototype.scan = async () => [{
      assetId, amount, preimage, leafIndex: 0n, appTag: new Uint8Array(32),
      commitment: new Uint8Array(32), nullifier: new Uint8Array(32),
    }];
    VaultWasm.prototype.proveJoinSplit = async function(request) {
      window.inputs = bytesToHex(concatBytes(textBytes("DRGJS5/MEMO/v1"), u32le(2), packFields(request.memos)));
      window.outputs = await Promise.all(request.outNotes.map(async note => bytesToHex(await this.noteCommitment(note))));
      return { tier: request.tier, statement: {}, memoHash: keccak_256(hexToBytes(window.inputs)),
        vkDigest: hexToBytes((await this.pool5Keys(request.depth)).direct), statementsRoot: new Uint8Array(32), proofBytes: new Uint8Array(1) };
    };
    VaultWasm.prototype.provePoi = async () => [];
    window.count = 0;
    DreggFiApi.prototype.relayJoinSplit = async request => {
      ++window.count;
      window.memo = { memos: request.drgdisc3_memos, memo_hash: request.memo_hash };
      window.savedBeforeRequest = Object.values(sessionStorage).includes(request.memo_hash);
      throw new Error("Reply lost");
    };
  });
  await page.click("#check-send");
  await page.waitForFunction(() => document.querySelector("#balance-wsol").textContent === "0.1");
  await loseOrder(page, 850);
  await page.click("#tab-send");
  await page.fill("#send-recipient", await page.textContent("#receiving-address"));
  await page.selectOption("#send-asset", "wsol");
  await page.fill("#send-amount", "0.01");
  await page.check("#settlement-direct");
  await page.click("#send-submit");
  await page.waitForSelector("#send-submit:not([disabled])");
  assert.match(await page.textContent("#send-result"), /Send outcome unknown/);
  const { memo, inputs, outputs, saved } = await page.evaluate(() => ({
    memo: window.memo, inputs: window.inputs, outputs: window.outputs, saved: window.savedBeforeRequest,
  }));
  assert.equal(saved, true);
  assert.equal(memo.memo_hash, Buffer.from(keccak_256(Buffer.from(inputs, "hex"))).toString("hex"));
  const order = word("a7");
  const records = [memo.memo_hash, order].sort();
  assert.deepEqual(await storage(), records);
  await page.click("#send-submit");
  assert.equal(await page.evaluate(() => window.count), 1);
  await page.click("#tab-wallet");
  await page.click("#lock-wallet");
  assert.equal(await page.inputValue("#send-reference"), "");
  assert.equal(await page.textContent("#saved-order-id"), "");
  assert.equal(await page.textContent("#restore-send"), "");
  // A different wallet or pool must not redisplay either saved operation.
  for (const other of [true, false]) {
    status.pool_scope = other ? d2.pool_scope : word("08");
    await page.reload();
    if (other) await page.evaluate(() => { location.hash = "other"; });
    else await page.evaluate(() => { location.hash = ""; });
    await open();
    assert.equal(await page.inputValue("#send-reference"), "");
    assert.equal(await page.textContent("#saved-order-id"), "");
    assert.deepEqual(await storage(), records);
  }
  status.pool_scope = d2.pool_scope;
  offline = true;
  await page.reload();
  await open();
  assert.equal(await page.inputValue("#send-reference"), memo.memo_hash);
  assert.equal(await page.textContent("#saved-order-id"), order);
  assert.match(await page.textContent("#send-placement"), /Scan failed/);
  assert.match(await page.textContent("#saved-swap-warning"), /cannot rule out/);
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  offline = false;
  await page.fill("#send-reference", word("be"));
  await page.click("#restore-send");
  await page.waitForFunction(() => document.querySelector("#send-placement").textContent.includes("may still settle"));
  assert.equal(await page.inputValue("#send-reference"), memo.memo_hash);
  assert.deepEqual(await storage(), records);
  await refuseBlindRetry(page);
  // Exercise explicit removal independently, then replay the lost-reply
  // checkpoint to exercise automatic removal on an exact match.
  const checkpoint = await page.evaluate(() => ({ ...sessionStorage }));
  page.once("dialog", dialog => dialog.dismiss());
  await page.click("#forget-send");
  assert.deepEqual(await storage(), records);
  page.once("dialog", dialog => dialog.accept());
  await page.click("#forget-send");
  assert.deepEqual(await storage(), [order]);
  assert.equal(await page.inputValue("#send-reference"), "");
  await page.evaluate(data => Object.assign(sessionStorage, data), checkpoint);

  // Deliver the original encrypted memo pair at two adjacent leaves. Both paths
  // are checked by the shipped Wasm vault after reload, with no proof stubs.
  const hash = children => Buffer.from(turboshake256(Buffer.concat([
    Buffer.from("DRGPQN1"), ...children.map(child => Buffer.from(child, "hex")),
  ]), { D: 31, dkLen: 32 })).toString("hex");
  const zero = word("00");
  const first = [outputs[0], outputs[1], zero, zero];
  const empty = hash([zero, zero, zero, zero]);
  const top = { position: 0, siblings: [empty, empty, empty] };
  snapshot = {
    pool_root: hash([hash(first), ...top.siblings]), leaf_count: 2,
    paths: { 0: [{ position: 0, siblings: first.slice(1) }, top],
      1: [{ position: 1, siblings: [outputs[0], zero, zero] }, top] },
    // Mislabel the send as a swap. The relay can influence the picker but
    // cannot suppress recovery by the exact locally saved reference.
    drgdisc3_pairs: [{ first_leaf_index: 0, cm_out0: outputs[0], cm_out1: outputs[1], atomic_swap: true, ...memo }],
  };
  await page.reload();
  await open();
  assert.match(await page.textContent("#send-placement"), /leaves 0 and 1.*does not establish chain finality/);
  assert.match(await page.textContent("#recovery-summary"), /Saved send found in scan/);
  assert.equal(await page.locator("#recovered-send option").count(), 0);
  assert.equal(await page.inputValue("#send-reference"), memo.memo_hash);
  assert.deepEqual(await storage(), [order]);
  page.once("dialog", dialog => dialog.dismiss());
  await page.click("#forget-swap");
  assert.deepEqual(await storage(), [order]);
  page.once("dialog", dialog => dialog.accept());
  await page.click("#forget-swap");
  assert.deepEqual(await storage(), []);
  assert.equal(await page.textContent("#saved-order-id"), "");
  assert.equal(await page.evaluate(() => localStorage.length), 0);
  assert.ok(calls.every(path => ["/v1/status", "/v1/inference/status", "/v1/sync?after=0"].includes(path)));
  assert.deepEqual(errors, []);
  console.log("Lost replies, scoped reload, read-only retry, checked delivery and reviewed order removal passed.");
} finally {
  await browser?.close();
  await server.close();
  rmSync(cacheDir, { recursive: true, force: true });
}
