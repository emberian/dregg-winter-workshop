// cd web && node scripts/buyer-runtime-check.mjs
// Requires Playwright, Chrome and rustup's wasm32-wasip1 target. No model,
// compute worker, wallet or payment. The probe only exists for this test.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createServer } from "node:http";
import { createHash } from "node:crypto";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { build } from "vite";

const { chromium } = createRequire(import.meta.url)("playwright");
const dir = await mkdtemp(join(tmpdir(), "buyer-runtime-"));
let browser, server;
try {
  const root = fileURLToPath(new URL("../", import.meta.url));
  const out = join(dir, "probe.wasm");
  execFileSync("rustc", ["--target", "wasm32-wasip1", "--edition=2021", "-O",
    "buyer-wasm/runtime_probe.rs", "-o", out], { cwd: root });
  const probe = await readFile(out);
  const sha256 = createHash("sha256").update(probe).digest("hex");
  // Bundle just this runtime and its nested Workers in production mode.
  const { output } = await build({
    root, configFile: false, logLevel: "error", worker: { format: "es" },
    build: { write: false, copyPublicDir: false, target: "es2022", rollupOptions: {
      input: join(root, "src/buyer/runtime.ts"), preserveEntrySignatures: "strict",
    } },
  });
  const entry = "/" + output.find(o => o.isEntry).fileName;
  // Playwright's request interception can miss a Worker's nested Worker.
  // Serve only the test assets and a synthetic adapter on loopback.
  let corrupt = true, helpers = 0;
  const failures = [];
  server = createServer((req, response) => {
    function send(type, body) {
      response.writeHead(200, {
        "Content-Type": type, "Cache-Control": "no-store",
        "Cross-Origin-Opener-Policy": "same-origin", "Cross-Origin-Embedder-Policy": "require-corp",
      }).end(body);
    }
    if (req.method !== "GET") return response.writeHead(405).end();
    if (req.url === "/") return send("text/html", '<!doctype html><link rel="icon" href="data:,">');
    if (req.url === "/confidential-buyer.json") return send("application/json", JSON.stringify({ sha256 }));
    if (req.url === "/confidential-buyer.wasm?v=" + sha256) {
      const body = corrupt ? probe.subarray(1) : probe;
      corrupt = false;
      return send("application/wasm", body);
    }
    const asset = output.find(o => "/" + o.fileName === req.url);
    if (!asset) {
      failures.push("Unexpected buyer request");
      return response.writeHead(404).end();
    }
    let body = asset.code ?? asset.source;
    if (req.url.startsWith("/assets/worker-")) {
      // Exercise a ready adapter, a startup crash and a clean refusal.
      // Real shader arithmetic is exercised by buyer-wasm/gpu/check.mjs.
      helpers++;
      body = helpers === 2 ? 'throw new Error("Adapter startup failed")' :
        `self.postMessage({ok:${helpers === 1}})`;
    }
    return send("text/javascript", body);
  });
  await new Promise(resolve => server.listen(0, "127.0.0.1", resolve));
  const origin = "http://127.0.0.1:" + server.address().port;
  browser = await chromium.launch({ channel: process.env.CHROME_CHANNEL || "chrome" });
  const page = await browser.newPage();
  page.on("pageerror", error => failures.push(error.message));
  await page.context().routeWebSocket("**/*", socket => {
    failures.push("Unexpected WebSocket");
    return socket.close();
  });
  await page.context().route("**/*", route => {
    const url = new URL(route.request().url());
    if (url.origin === origin && route.request().method() === "GET") return route.continue();
    failures.push("Unexpected network activity");
    return route.abort();
  });
  await page.goto(origin);
  const report = await Promise.race([
    page.evaluate(checkRuntime, entry),
    new Promise((_, reject) => setTimeout(() => reject(new Error("Buyer Worker stalled")), 60_000).unref()),
  ]);
  assert.deepEqual(failures, []);
  assert.deepEqual(report, { ticks: 20, paid: 5, leases: 2 });
  assert.equal(helpers, await page.evaluate(() => "gpu" in navigator) ? 3 : 0);
  console.log("Buyer Worker passed 2 leases, 20 vouchers, 480 receipt pairs and refusal checks.");
} finally {
  await browser?.close();
  server?.close();
  await rm(dir, { recursive: true, force: true });
}

async function checkRuntime(entry) {
  const { BuyerRuntime, compileBuyer } = await import(entry);
  function check(condition, message) {
    if (!condition) throw new Error(message);
  }
  async function reject(promise, expected) {
    const message = await promise.then(() => "unexpected success", e => e.message);
    check(expected.test(message), `Expected ${expected}, got ${message}`);
  }
  await reject(compileBuyer(), /version mismatch/);
  const runtime = new BuyerRuntime(await compileBuyer(),
    new File([new Uint8Array(8_500_000).fill(4)], "probe-model"));
  let written = 0, selected;
  const saved = [];
  runtime.onProgress = ({ phase, bytes, backend }) => {
    if (phase === "sketch") written = bytes;
    selected = backend;
  };

  const pins = { ed448: "fixture", mldsa44: "fixture" };
  const buy = (name, count = 1, custom = {}) => runtime.buy(name, count, pins, { ...handlers, ...custom });
  let ticks = 0, paid = 0, leases = 0;
  let state = "idle";
  let lease;
  function step(from, to) {
    check(state === from, `Cannot move from ${state} to ${to}`);
    state = to;
  }
  const handlers = {
    async lease() {
      step("idle", "funded");
      lease = new Uint8Array(256).fill(77);
      lease.fill(33, 224);
      return lease;
    },
    async open() {
      check(lease.every(v => v === 0), "Lease opening retained after handoff");
      step("funded", "open");
    },
    async write(data, ms) {
      step("open", "sent");
      check(ms === 30000 && data.length === 32 && data.every(v => v === 33), "Wrong session nonce");
    },
    async read(n, ms) {
      check(ms === 30000 && (n === 1 || n === 2), "Wrong read length or deadline");
      if (n === 2) { step("sent", "first"); return Uint8Array.of(12); }
      step("first", "ready");
      return Uint8Array.of(4);
    },
    async checkpoint(part, bytes) {
      step("ready", "storing");
      check(ticks === 3 && paid === 0, "Wrong checkpoint boundary");
      check(bytes.length === (part === "query" ? 532 : 17000), "Wrong checkpoint size");
      check(bytes.every(v => v === (part === "query" ? 63 : 27)), "Guest memory crossed the checkpoint");
      await new Promise(resolve => setTimeout(resolve, 2));
      saved.push(part);
      step("storing", "ready");
    },
    async tick(voucher, result, receipts) {
      step("ready", "saving");
      const tick = new DataView(voucher.buffer, voucher.byteOffset).getUint32(72, true);
      check(voucher.length === 108 && tick === ticks % 16 + 1, "Wrong voucher");
      check(receipts.length === 24 && receipts.every((r, i) =>
        r.length === 4450 && r[0] === (24 * (tick - 1) + i + 1) % 256), "Receipt sequence");
      check(!!result === (tick % 4 === 0), "Prefix published out of order");
      if (result) {
        paid++;
        check(result.tokens.length === paid + 1 && result.text === "ok" &&
          result.pin.length === 32 && result.record.length > 0, "Missing prefix data");
      }
      await new Promise(resolve => setTimeout(resolve, 1));
      step("saving", "ready");
      ticks++;
      return tick;
    },
    async close() { step("ready", "closed"); },
    async done() { step("closed", "idle"); leases++; },
  };

  try {
    await reject(buy("no-prepare"), /Prepare the model/);
    await reject(runtime.prepare("early-open"), /funded lease/);
    if ("gpu" in navigator) {
      await reject(runtime.prepare("gpu-fault", { webgpu: true }), /synthetic GPU failure/);
      check(selected === "webgpu", "GPU error silently retried on CPU");
      await reject(buy("stale-cache"), /Prepare the model/);
    }
    const preparing = runtime.prepare("first", { webgpu: true });
    await reject(runtime.prepare("overlap"), /already in progress/);
    await preparing;
    check(selected === "cpu" && written >= 2_000_000, "Missing CPU preparation after adapter refusal");
    written = 0;
    await runtime.prepare("second");
    check(written === 0, "Failed to reuse the cache");
    await reject(buy("early-open"), /funded lease/);
    await reject(buy("short-lease", 1, { async lease() { return new Uint8Array(255); } }), /Incomplete funded lease/);
    const result = await buy("two-leases", 5);
    check(result.tokens.length === 6 && state === "idle", "Missing final handoff");
    const report = { ticks, paid, leases };
    check(!saved.length, "Unexpected checkpoint for a multi-token order");
    ticks = paid = leases = 0;
    await buy("private-cut");
    check(saved.join(",") === "query,reply" && ticks === 4 && paid === 1 && leases === 1,
      "The buyer did not complete its private writes before publishing the voucher");

    for (const [name, expected, count, overrides] of [
      ["reopen", /funded lease/, 0],
      ["skip", /Out-of-order voucher/, 0],
      ["short-pair", /Incomplete signed projection receipt/, 0],
      ["short-tick", /Incomplete buyer session/, 0],
      ["no-result", /Missing buyer output/, 3],
      ["short-end", /Incomplete buyer session/, 4],
      ["overread", /exceeded/, 0, { async read(n) { return new Uint8Array(n + 1); } }],
      ["journal", /journal refused/, 0, { async tick() { throw new Error("journal refused"); } }],
      ["ack", /Wrong voucher acknowledgement/, 0, { async tick() { return 2; } }],
    ]) {
      ticks = paid = leases = 0;
      state = "idle";
      await reject(buy(name, 1, overrides), expected);
      check(!leases && ticks === count, `Unexpected release after ${name}`);
      await reject(buy("stale-cache"), /Prepare the model/);
      await runtime.prepare("fresh", { webgpu: name === "reopen" });
      check(selected === "cpu", "The local GPU ran without an available adapter");
    }

    state = "idle";
    await reject(buy("stop", 1, { async open() { runtime.dispose(); } }), /closed/);
    await reject(runtime.prepare("after-stop"), /closed/);
    return report;
  } finally {
    runtime.dispose();
  }
}
