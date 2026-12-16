// Run from web/ with a local isolated operator (including synthetic bank):
// node scripts/buyer-session-check.mjs 47926 model.gguf [tokens] [new-bank-file]
// For a local Ethereum worker, set BUYER_ANVIL_PORT to your loopback Anvil
// port. Uses real escrow on chain 31337 instead of the simulated bank.
// Set BUYER_WEBGPU=1 for local WebGPU preparation instead of WASM CPU.
// The test accepts only an alternate identity on loopback. Chrome routes
// the pinned site to a disposable local TLS server. No real transactions.
import assert from "node:assert/strict";
import { buyerTestOrigin, buyerTestArgs } from "./buyer-test-origin.mjs";
import { readFileSync, writeFileSync } from "node:fs";
import { createServer } from "node:https";
import { createRequire } from "node:module";
import { connect } from "node:net";
import { resolve } from "node:path";
import { build } from "esbuild";
import { createServer as vite } from "vite";
import { anvilFixture } from "./buyer-eth-fixture.mjs";
import { simulatePayment } from "./buyer-payment-fixture.mjs";

const require = createRequire(import.meta.url);
const { chromium } = require("playwright");
const pins = require("../src/flows/service-pins.json");
const origin = "https://fi-demo.dregg.pro";
const [, , rawPort, gguf, amount = "1", bank] = process.argv;
const port = Number(rawPort), tokens = Number(amount);
assert(Number.isInteger(port) && port > 1023 && port < 65536);
assert(Number.isInteger(tokens) && tokens >= 1 && tokens <= 64 && gguf);

async function offer() {
  const response = await fetch(`http://127.0.0.1:${port}/offer`, { redirect: "error", signal: AbortSignal.timeout(5000) });
  assert.equal(response.status, 200);
  return response.json();
}

const alt = { ...pins };
const status = await offer();
assert.equal(status.status, "ready");
const ethereum = !!process.env.BUYER_ANVIL_PORT;
const service = { ...status };
for (const name of ["observed_unix_s", "checked_unix_s", "status", "available"]) delete service[name];
const anvil = ethereum ? await anvilFixture(Number(process.env.BUYER_ANVIL_PORT), service) : undefined;
const path = ethereum ? "/eth/bonsai" : "/bonsai";
const sockets = [path + "/control", path + "/compute"];
for (const field of ["worker_owner", "worker_ed448_pk", "worker_mldsa44_hash"]) {
  if (ethereum && field === "worker_owner") continue;
  assert.notEqual(status[field], pins[field]);
  assert.equal(status[field].length, pins[field].length);
  alt[field] = status[field];
}

const bundles = { bundle: true, write: false, format: "esm", platform: "browser", target: "es2022" };
const main = await build({
  ...bundles,
  stdin: {
    contents: `
      import { BuyerRuntime, compileBuyer } from "./runtime";
      import { paymentStorage } from "./payment-storage";
      import * as session from "./session";
      import { connectEth, ethStatus } from "./eth-payment";
      Object.assign(window, { connectEth, ethStatus });
      Object.assign(window, { session, paymentStorage, BuyerRuntime, compileBuyer });
    `,
    resolveDir: resolve("src/buyer"),
  },
  plugins: [{
    name: "isolated-worker",
    setup(builder) {
      if (anvil) builder.onLoad({ filter: /eth-service-pins\.json$/ },
        () => ({ contents: JSON.stringify(anvil.deployment), loader: "json" }));
      builder.onLoad({ filter: /\/service-pins\.json$/ }, () => ({ contents: JSON.stringify(alt), loader: "json" }));
    },
  }],
});
const worker = await build({ ...bundles, entryPoints: ["src/buyer/runtime.worker.ts"] });
const webgpu = process.env.BUYER_WEBGPU === "1";
const routes = {
  "/": ["text/html", '<link rel=icon href="data:,"><input type=file><script type=module src="/main.js"></script>'],
  "/main.js": ["application/javascript", main.outputFiles[0].text],
  "/runtime.worker.ts": ["application/javascript", worker.outputFiles[0].text],
  "/confidential-buyer.json": ["application/json", readFileSync("public/confidential-buyer.json")],
  "/confidential-buyer.wasm": ["application/wasm", readFileSync("public/confidential-buyer.wasm")],
};
if (webgpu) {
  const gpu = await build({ ...bundles, entryPoints: ["buyer-wasm/gpu/worker.js"], loader: { ".wgsl": "text" } });
  routes["/worker.js"] = ["application/javascript", gpu.outputFiles[0].text];
}
const { cert, key, pin } = buyerTestOrigin();

const tls = createServer({ key, cert }, async (req, res) => {
  const path = new URL(req.url, origin).pathname;
  const route = path === (ethereum ? "/v1/eth/inference/offer" : "/v1/inference/offer") ? ["application/json", JSON.stringify(await offer())] : routes[path];
  if (!route) return res.writeHead(404).end();
  res.writeHead(200, {
    "Content-Type": route[0], "Cross-Origin-Opener-Policy": "same-origin",
    "Cross-Origin-Embedder-Policy": "require-corp", "Cache-Control": "no-store",
  }).end(route[1]);
});

const connections = [];
tls.on("upgrade", (req, socket, head) => {
  if (req.headers.origin !== origin || !sockets.includes(req.url))
    return socket.destroy();
  connections.push(req.url);
  const relay = connect(port, "127.0.0.1", () => {
    const headers = req.rawHeaders.flatMap((k, i, all) => i % 2 ? [] : [k + ": " + all[i + 1]]);
    relay.write(["GET " + req.url + " HTTP/1.1", ...headers, "", ""].join("\r\n"));
    relay.write(head);
    socket.pipe(relay).pipe(socket);
  });
  socket.on("error", () => relay.destroy());
  relay.on("error", () => socket.destroy());
});

const server = await vite({ server: { host: "127.0.0.1", hmr: false }, optimizeDeps: { noDiscovery: true } });
(await server.ssrLoadModule("/src/flows/service-pins.json")).default.worker_owner = alt.worker_owner;
await new Promise(resolve => tls.listen(0, "127.0.0.1", resolve));
let browser;
try {
  browser = await chromium.launch({ channel: "chrome", args: buyerTestArgs(pin, tls.address().port) });
  const page = await browser.newPage();
  const start = Date.now();
  page.on("console", m => console.log((Date.now() - start) / 1000, m.text()));
  page.on("pageerror", e => console.error(e.message));
  let funded = 0;
  await page.exposeFunction("reserve", async (offset, count) => {
    assert.equal(offset, funded);
    assert.equal(count, Math.min(4, tokens - offset));
    const { grant, prefix, signature } = await simulatePayment(server, count, {
      onBank(data) {
        if (bank) writeFileSync(bank + (offset ? "." + offset : ""), JSON.stringify(data), { mode: 0o600, flag: "wx" });
      },
    });
    funded += count;
    return { grant: Array.from(grant), prefix: Array.from(prefix), signature };
  });
  if (anvil) {
    await page.exposeFunction("anvilRequest", anvil.request);
    await page.addInitScript(() => { window.ethereum = { request: args => window.anvilRequest(args) }; });
  }
  await page.goto(origin);
  await page.setInputFiles("input", gguf);
  await page.evaluate(async ({ tokens, webgpu, unit }) => {
    const storage = await paymentStorage(new Uint8Array(32).fill(12));
    const model = document.querySelector("input").files[0];
    const prompt = "The capital of France is";
    const runtime = new BuyerRuntime(await compileBuyer(), model);
    let last = 0, backend;
    runtime.onProgress = p => {
      backend = p.backend;
      if (Date.now() - last < 5000) return;
      last = Date.now();
      console.log(backend, p.phase, p.bytes);
    };
    try {
      console.log("Preparing buyer");
      await runtime.prepare(prompt, { webgpu });
      if (backend !== (webgpu ? "webgpu" : "cpu")) throw Error("Unexpected preparation backend.");
      console.log("Prepared", backend);
      await session.buy({
        storage, runtime, prompt, tokens, signal: new AbortController().signal,
        ...(unit ? { maxWei: BigInt(unit) * BigInt(tokens * 4), payer: await connectEth() } : {
        maxLamports: tokens * 4, fund: async ({ offset, count }) => {
          const { grant, prefix, signature } = await reserve(offset, count);
          return { grant: Uint8Array.from(grant), prefix: Uint8Array.from(prefix), signature };
        } }),
        onProgress(order) {
          const l = order.leases.at(-1);
          console.log(order.phase, l?.authorized ?? 0, l?.acknowledged ?? 0, l?.dpwBytesIn ?? 0);
        },
      });
    } finally {
      runtime.dispose();
    }
  }, { tokens, webgpu, unit: anvil?.deployment.service.unit_price });
  await page.reload();
  const result = await page.evaluate(async ({ tokens, ethereum }) => {
    const storage = await paymentStorage(new Uint8Array(32).fill(12));
    const [order] = await session.listOrders(storage, ethereum);
    const summary = session.publicReceipt(order);
    if (ethereum) {
      if (summary.maxWei !== String(BigInt(summary.unit_price) * BigInt(tokens * 4)) || "maxLamports" in summary)
        throw Error("Invalid Ethereum price.");
      for (const lease of order.leases) {
        const status = await ethStatus(storage, order.orderId, lease.offset, new AbortController().signal);
        if (status.tx !== lease.signature || status.channel !== "0x" + lease.channel ||
            status.lease.maxTicks !== lease.count * 4) throw Error("Mismatched escrow.");
      }
    }
    const evidence = await session.signedReceipt(storage, order);
    if (evidence.receipts.length !== 96 * tokens || evidence.result || order.phase !== "complete")
      throw Error("Incomplete saved order.");
    const probes = [0, 23, 24, 96 * tokens - 1];
    for (let i = 384; i < 96 * tokens; i += 384) probes.push(i - 1, i);
    for (const i of probes) {
      const record = await session.projection(storage, order, i);
      if (record.bytes.length !== 4450 || record.sequence !== i % 384 + 1 ||
          btoa(String.fromCharCode(...record.bytes)) !== evidence.receipts[i])
        throw Error("Invalid signed receipt.");
      const altered = record.bytes.slice();
      altered[436] ^= 1;
      let rejected = false;
      try { session.inspectProjection(altered, record.channel, record.sequence, summary); }
      catch (e) { rejected = e.message.includes("signature"); }
      if (!rejected) throw Error("Accepted a corrupted receipt.");
    }
    return { count: summary.verifiedTokens, tokens: order.result.tokens, text: order.result.text };
  }, { tokens, ethereum });
  assert.equal(result.count, tokens);
  assert.equal(result.tokens.length, tokens + 1);
  // Fixed prompt and pinned model, independently replayed by the native buyer.
  assert.deepEqual(result.tokens.slice(0, 3), [11751, 13, 198].slice(0, tokens + 1));
  if (anvil) {
    assert.equal(anvil.sends.length, Math.ceil(tokens / 4));
    assert.equal(anvil.sends.reduce((sum, tx) => sum + BigInt(tx.value), 0n), BigInt(tokens * 4) * BigInt(service.unit_price));
  } else assert.equal(funded, tokens);
  assert.deepEqual(connections, Array(Math.ceil(tokens / 4)).fill(sockets).flat());
  console.log("Browser purchase, reload and signed projection checks passed", result);
} finally {
  await browser?.close();
  tls.closeAllConnections();
  tls.close();
  await server.close();
}
