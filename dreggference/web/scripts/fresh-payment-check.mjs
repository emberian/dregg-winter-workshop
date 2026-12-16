// From web/, run node scripts/fresh-payment-check.mjs [packed-workbench.html | - dist].
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { createRequire } from "node:module";
import { pathToFileURL } from "node:url";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { createServer, preview } from "vite";
import { resolve } from "node:path";

const { chromium } = createRequire(import.meta.url)("playwright");
const [, , arg, dir] = process.argv;
const file = arg === "-" ? undefined : arg;
const hash = bytes => Buffer.from(keccak_256(bytes)).toString("hex");
let browser, server;
try {
  if (dir) {
    server = await preview({ preview: { host: "127.0.0.1", port: 0 }, build: { outDir: resolve(dir) } });
  } else if (!file) {
    server = await createServer({ server: { host: "127.0.0.1", strictPort: false, hmr: false } });
    await server.listen();
  }
  const url = file ? pathToFileURL(file) : new URL("/", server.resolvedUrls.local[0]);
  url.hash = "protocol/payments";
  browser = await chromium.launch({ channel: process.env.CHROME_CHANNEL || "chrome" });
  const page = await browser.newPage({ offline: !!file, viewport: { width: 375, height: 850 } });
  const errors = [];
  let loads = 0;
  page.on("pageerror", error => errors.push(error.message));
  page.on("console", m => { if (m.type() === "error") errors.push(m.text().slice(0, 200)); });
  await page.route("**/*", route => {
    const request = route.request();
    const asset = new URL(request.url());
    if (asset.pathname === "/dreggfi_vault.wasm") {
      // An old open tab may still need this URL. New builds must use
      // their pinned copy even if the legacy URL has an incompatible ABI.
      if (dir) return route.abort();
      loads++;
    }
    if (dir && /^\/assets\/dreggfi_vault-[\w-]+\.wasm$/.test(asset.pathname)) loads++;
    if (request.method() === "GET" && (["data:", "blob:"].includes(asset.protocol)
      || (file ? asset.protocol === "file:" && asset.pathname === url.pathname : asset.origin === url.origin)))
      return route.continue();
    errors.push("Unexpected request " + asset.origin);
    return route.abort();
  });
  await page.goto(url.href);
  const newProof = page.getByRole("button", { name: "New proof" });
  await newProof.click();
  const form = page.locator("form[data-fresh-payment]");
  await form.waitFor({ timeout: 5000 });
  const input = form.locator("input");
  const submit = form.getByRole("button", { name: "Generate proof" });
  const output = form.locator("output");
  for (const value of ["", "0", "-1", "1.5", "1e2", "101", "2x"]) {
    await input.fill(value);
    assert(await submit.isDisabled(), "invalid amount accepted: " + value);
    assert.equal(await output.getAttribute("data-status"), "refused");
    assert.equal(await form.locator("a").count(), 0);
  }
  assert.equal(loads, 0, "vault loaded before a proof request");
  if (!file && !dir) await page.evaluate(async () => {
    const { VaultWasm } = await import("/src/vault.ts");
    const preview = VaultWasm.prototype.previewEvm;
    VaultWasm.prototype.previewEvm = async function (input) {
      const original = await preview.call(this, input);
      try {
        await preview.call(this, { ...input, withdrawal: input.withdrawal + 1n });
      } catch (error) {
        if (error.message.includes("ConservationViolation")) return original;
        throw error;
      }
      throw Error("Preview accepted an extra unit");
    };
  });
  async function download(name) {
    const pending = page.waitForEvent("download");
    await form.getByRole("link", { name: "Download " + name }).click();
    const download = await pending;
    assert.equal(download.suggestedFilename(), "local-jspe-" + name + ".bin");
    return readFile(await download.path());
  }
  async function generate(n, expected = "ok", redeem = false) {
    await input.fill(String(n));
    assert.equal(await form.locator("a").count(), 0, "stale downloads");
    assert.match(await output.innerText(), new RegExp(n + (redeem ? " withdrawn · " : " to the recipient · ") + (100 - n) + " in change"));
    await submit.click();
    await form.locator('output[data-status="ok"],output[data-status="error"]').waitFor({ timeout: 60000 });
    assert.equal(await output.getAttribute("data-status"), expected, await output.innerText());
    assert(await input.isEnabled() && await submit.isEnabled());
    if (expected === "error") {
      assert.equal(await form.locator("a").count(), 0);
      return;
    }
    assert.match(await output.innerText(), /Proof verified locally/);
    const proof = await download("proof");
    const statement = await download("statement");
    const [packetFile] = await Promise.all([
      page.waitForEvent("download"), form.getByRole("link", { name: "Save JSON" }).click(),
    ]);
    assert.equal(packetFile.suggestedFilename(), "local-jspe.json");
    const packet = JSON.parse(await readFile(await packetFile.path(), "utf8"));
    assert.equal(packet.format, "dregg.image/1");
    assert.deepEqual(packet.objects.map(o => o.kind), ["JoinSplitProof", "JoinSplitStatement"]);
    assert.equal(packet.objects[0].refs.statement, packet.objects[1].id);
    assert.deepEqual(Buffer.from(packet.objects[0].bytes.base64, "base64"), proof);
    assert.deepEqual(Buffer.from(packet.objects[1].bytes.base64, "base64"), statement);
    assert.equal(packet.objects[0].fields.keccak256, hash(proof));
    assert.equal(proof.subarray(0, 8).toString(), "JSPE\0\0\0\0");
    assert(proof.length > 8 && proof.length <= 96200);
    assert.equal(statement.length, 352);
    if (redeem) {
      assert.equal(statement.readBigUInt64BE(280), BigInt(n));
      assert.notDeepEqual(statement.subarray(300,320), Buffer.alloc(20));
      assert.notDeepEqual(statement.subarray(64,96),statement.subarray(96,128));
    } else assert.deepEqual(statement.subarray(224), Buffer.alloc(128));
    assert.equal(new Set(Array.from({ length: 7 }, (_, i) =>
      statement.subarray(i * 32, i * 32 + 32).toString("hex"))).size, 7);
    await form.locator("summary").click();
    const [prefix, checksum, digest, ...words] = await form.locator("dd code").allTextContents();
    assert.equal(prefix, proof.subarray(0, 32).toString("hex"));
    assert.equal(checksum, hash(proof));
    assert.equal(digest, hash(Buffer.concat([Buffer.from("DRGPOOL5/EVM/SPEND/v1"),
      statement.subarray(0, 256), statement.subarray(272, 288), statement.subarray(300)])));
    assert.equal(words.length, 11);
    assert.equal(words.join(""), statement.toString("hex"));
    assert(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), "mobile overflow");
    console.log(file ? "Offline" : "Vite", n, "+", 100 - n, "· JSPE", proof.length, "bytes · statement", statement.length, "bytes");
    return statement;
  }
  const first = await generate(41);
  if (!file) {
    await page.goto(new URL("/#payments", url).href);
    await newProof.click();
  }
  const second = await generate(100);
  assert.notDeepEqual(first.subarray(32, 64), second.subarray(32, 64), "reused funding root");
  await form.locator("select").selectOption("redeem");
  assert.equal(await form.locator("a").count(), 0);
  await generate(95, "ok", true);
  await generate(100, "ok", true);
  await form.locator("select").selectOption("send");
  if (!file) assert.equal(loads, 4);
  if (!file && !dir) {
    // Spoil the returned digest after WASM's own verification. The UI must withhold both files.
    await page.evaluate(async () => {
      const { VaultWasm } = await import("/src/vault.ts");
      const original = VaultWasm.prototype.proveEvm;
      VaultWasm.prototype.proveEvm = async function (...args) {
        const result = await original.apply(this, args);
        result.digest[0] ^= 1;
        return result;
      };
    });
    await generate(1, "error");
    assert.match(await output.innerText(), /spend digest disagrees/);
  }
  assert.deepEqual(errors, []);
} finally {
  await browser?.close();
  await server?.close();
}
