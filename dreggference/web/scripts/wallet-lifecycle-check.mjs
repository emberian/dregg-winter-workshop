// Helpers for send-recovery-check.mjs. Reuse its real owned change notes.
// Stub only the expensive proof and the submission boundary. No network POST.
import assert from "node:assert/strict";

export async function loseOrder(page, slot) {
  await page.evaluate(async () => {
    const { VaultWasm } = await import("/src/vault.ts");
    const { DreggFiApi } = await import("/src/api.ts");
    const { bytesToHex, hexToBytes, base64ToBytes } = await import("/src/encoding.ts");
    window.swapProbe = { submits: 0 };
    const seal = VaultWasm.prototype.sealSwapChange;
    VaultWasm.prototype.sealSwapChange = async function(...args) {
      if (window.fault === "seal") throw new Error("Unable to seal change");
      return seal.apply(this,args);
    };
    const status = DreggFiApi.prototype.status;
    DreggFiApi.prototype.status = async function() {
      const current = await status.call(this);
      if (window.swapProbe.proved) {
        if (window.fault === "downgrade") delete current.atomic_swap_change;
        if (window.fault === "offline") current.current_slot = null;
        if (window.fault === "expired") current.current_slot = String(Number(current.current_slot) + 1201);
      }
      return current;
    };
    VaultWasm.prototype.proveCoReceipt = async function(request) {
      window.swapProbe.proved = true;
      window.swapProbe.salt = bytesToHex(request.orderSalt);
      window.swapProbe.start = new DataView(request.terms.buffer, request.terms.byteOffset).getBigUint64(88, true).toString();
      const statement = { cm_out0: "a7".repeat(32), cm_out1: bytesToHex(await this.noteCommitment(request.changeNote)),
        cm_out2: bytesToHex(await this.noteCommitment(request.feeNote)), binding: bytesToHex(request.binding) };
      if (window.fault in statement) statement[window.fault] = "00".repeat(32);
      return { statement, tier: request.tier, batchCount: 1,
        vkDigest: hexToBytes((await this.pool5Keys(request.depth)).funding), statementsRoot: new Uint8Array(32), proofBytes: new Uint8Array(1) };
    };
    DreggFiApi.prototype.swap = async request => {
      window.swapProbe.submits++;
      window.swapProbe.orderSalt = request.order_salt;
      window.swapProbe.startSlot = new DataView(base64ToBytes(request.terms_bytes).buffer).getBigUint64(88, true).toString();
      window.swapProbe.mode = request.settlement_mode;
      window.swapProbe.saved = Object.values(sessionStorage).includes(request.coreceipt_proof.statement.cm_out0);
      throw new Error("Relay reply lost");
    };
  });
  await page.click("#tab-swap");
  await page.selectOption("#swap-sell-asset", "wsol");
  await page.fill("#swap-sell-amount", "0.000000001");
  const mismatch = /proof does not match your encrypted change/;
  for (const [fault, reason] of Object.entries({
    seal: /Unable to seal change/, cm_out1: mismatch, cm_out2: mismatch, binding: mismatch,
    downgrade: /route changed/, offline: /No fresh auction slot/, expired: /outside this order/,
  })) {
    await page.evaluate(f => { window.fault = f; window.swapProbe.proved = false; },fault);
    await page.click("#swap-submit");
    await page.waitForSelector("#swap-submit:not([disabled])");
    assert.match(await page.textContent("#swap-result"),reason);
    assert.deepEqual(await page.evaluate(() => Object.values(sessionStorage)), []);
    assert.equal(await page.evaluate(() => window.swapProbe.submits), 0);
  }
  await page.evaluate(() => { window.fault = ""; });
  await page.click("#swap-submit");
  await page.waitForSelector("#swap-submit:not([disabled])");
  assert.match(await page.textContent("#swap-result"), /A note scan cannot rule out a pending order/);
  assert.deepEqual(await page.evaluate(() => Object.values(sessionStorage)), ["a7".repeat(32)]);
  const probe = await page.evaluate(() => window.swapProbe);
  assert.equal(probe.submits, 1);
  assert.equal(probe.saved, true);
  assert.equal(probe.startSlot, String(slot));
  assert.equal(probe.start, String(slot));
  assert.equal(probe.mode, "atomic_flash_swap");
  assert.equal(probe.orderSalt.length, 48);
  assert.equal(probe.salt, probe.orderSalt);
}

export async function refuseBlindRetry(page) {
  await page.click("#tab-swap");
  let warning = "";
  page.once("dialog", async dialog => { warning = dialog.message(); await dialog.dismiss(); });
  await page.click("#swap-submit");
  await page.waitForSelector("#swap-submit:not([disabled])");
  assert.match(warning, /A note scan cannot rule out a pending order/);
  assert.ok(warning.includes("a7".repeat(32)));
  assert.match(await page.textContent("#swap-result"), /Previous order needs review/);
}

export async function checkClear(page) {
  await page.click("#tab-wallet");
  await page.evaluate(async () => {
    const { VaultWasm } = await import("/src/vault.ts");
    const { open, clear } = VaultWasm.prototype;
    window.sequence = [];
    VaultWasm.prototype.clear = async function() {
      window.sequence.push("clearing");
      await new Promise(resolve => { window.finishCleanup = resolve; });
      await clear.call(this);
      window.sequence.push("cleared");
    };
    VaultWasm.prototype.open = async function(prf) {
      window.sequence.push("opening");
      return open.call(this, prf);
    };
  });
  await page.click("#lock-wallet");
  await page.click("#demo-passkey");
  assert.equal(await page.isVisible("#workspace"), false);
  assert.doesNotMatch(await page.textContent("#toast"), /custody cleared/);
  assert.deepEqual(await page.evaluate(() => window.sequence), ["clearing"]);
  await page.evaluate(() => window.finishCleanup());
  await page.waitForSelector("#workspace");
  assert.deepEqual(await page.evaluate(() => window.sequence), ["clearing", "cleared", "opening"]);
  await page.evaluate(async () => {
    const { VaultWasm } = await import("/src/vault.ts");
    VaultWasm.prototype.clear = async () => { throw new Error("fixture failure"); };
  });
  await page.click("#lock-wallet");
  await page.waitForFunction(() => document.querySelector("#toast").textContent.includes("cleanup failed"));
  await page.click("#demo-passkey");
  await page.waitForSelector("#demo-passkey:not([disabled])");
  assert.equal(await page.isVisible("#workspace"), false);
  assert.match(await page.textContent("#toast"), /cleanup failed/);
  assert.deepEqual(await page.evaluate(() => window.sequence), ["clearing", "cleared", "opening"]);
}

export async function checkBenchmarkTimeout(page) {
  await page.evaluate(async () => {
    const { VaultWasm } = await import("/src/vault.ts");
    const load = VaultWasm.load.bind(VaultWasm);
    VaultWasm.load = options => load({ ...options, startupTimeoutMs: 20 });
    const fetch = window.fetch.bind(window);
    window.fetch = (url, options) => {
      if (String(url).endsWith("/dreggfi_vault.wasm")) {
        return new Promise((_resolve, reject) => {
          options.signal.addEventListener("abort", () => reject(options.signal.reason));
        });
      }
      return fetch(url, options);
    };
  });
  await page.evaluate(() => { location.hash = "lab/prover"; });
  await page.click("#prover-bench-run");
  await page.waitForFunction(() => document.querySelector("#prover-bench-status").textContent.includes("failed to start"));
  assert.equal(await page.isEnabled("#prover-bench-run"), true);
  assert.doesNotMatch(await page.getAttribute("#prover-bench-run", "class"), /is-busy/);
}
