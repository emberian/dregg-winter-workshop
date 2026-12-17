// Run from web/ with a local isolated operator (including synthetic bank):
// node scripts/buyer-session-check.mjs 47926 model.gguf [tokens] [new-bank-file]
// For a local Ethereum worker, set BUYER_ANVIL_PORT to your loopback Anvil
// port. Uses real escrow on chain 31337 instead of the simulated bank.
// Set BUYER_WEBGPU=1 for local WebGPU preparation instead of WASM CPU.
// BUYER_CAPTURE=1 stops the buyer with a saved final reply, before decryption.
// A second Worker after reload recovers the one-token answer without a payer.
// Set BUYER_ANSWER_ROOT and BUYER_ANSWER_SUPERVISOR to instead drop the final
// reply at the transport and retrieve a signed copy from the local operator.
// Optional BUYER_WAIT_SLOT_FILE lets a private workshop run prepare on CPU,
// then wait for its GPU reservation before funding or opening any socket.
// The worker's offer.json names the site's Solana program and genesis, its
// session_url the pinned site's /bonsai (or /eth/bonsai) path, and the page's
// registry reads are answered with accounts that enrol the worker's signer
// (scripts/offer-fixture.mjs). Chrome routes the pinned site to a disposable
// local TLS server. No real transactions.
import assert from "node:assert/strict";
import { buyerTestOrigin, buyerTestArgs } from "./buyer-test-origin.mjs";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { setTimeout as sleep } from "node:timers/promises";
import { execFileSync } from "node:child_process";
import { tmpdir } from "node:os";
import { createServer } from "node:https";
import { createRequire } from "node:module";
import { connect } from "node:net";
import { resolve } from "node:path";
import { build } from "esbuild";
import { createServer as vite } from "vite";
import { anvilFixture } from "./buyer-eth-fixture.mjs";
import { simulatePayment } from "./buyer-payment-fixture.mjs";
import { ethService, routeRegistry, servedOffer, siteSolana } from "./offer-fixture.mjs";
import { esbuildSite } from "./site-deployment.ts";

const require = createRequire(import.meta.url);
const { chromium } = require("playwright");
const pins = require("../src/flows/service-pins.json");
const origin = "https://fi-demo.dregg.pro";
const [, , rawPort, gguf, amount = "1", bank] = process.argv;
const port = Number(rawPort), tokens = Number(amount);
const capture = process.env.BUYER_CAPTURE === "1";
const answerRoot = process.env.BUYER_ANSWER_ROOT;
const supervisor = process.env.BUYER_ANSWER_SUPERVISOR;
const detached = !!(answerRoot || supervisor);
if (detached) assert(capture && supervisor && answerRoot);
if (capture) assert.equal(tokens, 1);
assert(Number.isInteger(port) && port > 1023 && port < 65536);
assert(Number.isInteger(tokens) && tokens >= 1 && tokens <= 64 && gguf);

async function offer() {
  const response = await fetch(`http://127.0.0.1:${port}/offer`, { redirect: "error", signal: AbortSignal.timeout(5000) });
  assert.equal(response.status, 200);
  return response.json();
}

const solana = siteSolana();
const served = servedOffer(await offer(), solana);
const ethereum = !!process.env.BUYER_ANVIL_PORT;
const service = ethereum ? ethService(served.describe, pins) : pins;
const anvil = ethereum ? await anvilFixture(Number(process.env.BUYER_ANVIL_PORT), service, served.describe.pool) : undefined;
const path = ethereum ? "/eth/bonsai" : "/bonsai";
const sockets = [path + "/control", path + "/compute"];
assert.equal(served.describe.endpoint, origin.replace("https:", "wss:") + path, "offer.json session_url");

const bundles = { bundle: true, write: false, format: "esm", platform: "browser", target: "es2022" };
const main = await build({
  ...bundles,
  stdin: {
    contents: `
      import { BuyerRuntime, compileBuyer } from "./runtime";
      import { paymentStorage } from "./payment-storage";
      import { recoverAnswer } from "./private-recovery";
      import * as session from "./session";
      import { connectEth, ethStatus } from "./eth-payment";
      Object.assign(window, { connectEth, ethStatus });
      Object.assign(window, { session, paymentStorage, BuyerRuntime, compileBuyer, recoverAnswer });
    `,
    resolveDir: resolve("src/buyer"),
  },
  plugins: [{
    name: "isolated-worker",
    setup(builder) {
      if (anvil) builder.onLoad({ filter: /eth-service-pins\.json$/ },
        () => ({ contents: JSON.stringify(anvil.deployment), loader: "json" }));
    },
  }, esbuildSite(process.env.VITE_DREGG_NETWORK || "devnet", async file => readFileSync(file))],
});
const worker = await build({ ...bundles, entryPoints: ["src/buyer/runtime.worker.ts"] });
const webgpu = process.env.BUYER_WEBGPU === "1";
const routes = {
  "/": ["text/html", '<link rel=icon href="data:,"><input type=file><script type=module src="/main.js"></script>'],
  "/main.js": ["application/javascript", main.outputFiles[0].text],
  "/runtime.worker.ts": ["application/javascript", worker.outputFiles[0].text],
  "/confidential-buyer.json": ["application/json", readFileSync("public/confidential-buyer.json")],
  "/confidential-buyer.wasm": ["application/wasm", readFileSync("public/confidential-buyer.wasm")],
  // The vault module checks the worker's signed offer against the registry.
  "/dreggfi_vault.wasm": ["application/wasm", readFileSync("public/dreggfi_vault.wasm")],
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
await new Promise(resolve => tls.listen(0, "127.0.0.1", resolve));
let browser;
try {
  browser = await chromium.launch({ channel: "chrome", args: buyerTestArgs(pin, tls.address().port) });
  const page = await browser.newPage();
  await routeRegistry(page, served, method => { throw Error("Unexpected Solana request " + method); }, solana);
  if (process.env.BUYER_WAIT_SLOT_FILE) {
    assert(!webgpu, "CPU preparation only before acquiring a GPU slot");
    await page.exposeFunction("__slot", async () => {
      const until = Date.now() + 600_000;
      while (!existsSync(process.env.BUYER_WAIT_SLOT_FILE)) {
        if (Date.now() > until) throw Error("The GPU reservation did not arrive.");
        await sleep(500);
      }
    });
  }
  const start = Date.now();
  page.on("console", m => console.log((Date.now() - start) / 1000, m.text()));
  page.on("pageerror", e => console.error(e.message));
  let funded = 0;
  await page.exposeFunction("reserve", async (offset, count, payee) => {
    assert.equal(offset, funded);
    // Funding pays the owner root the worker's verified offer names.
    assert.equal(payee, served.describe.worker_owner);
    assert.equal(count, Math.min(4, tokens - offset));
    const { grant, prefix, signature } = await simulatePayment(server, count, {
      payee,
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
  await page.evaluate(async ({ tokens, webgpu, unit, capture, detached }) => {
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
    const stop = new AbortController();
    if (detached) {
      // Let the real query reach the worker. On the first read of its
      // response, close the buyer before any bytes enter the Wasm guest.
      const buy = runtime.buy.bind(runtime);
      let pending = false;
      runtime.buy = (prompt, count, pins, h) => buy(prompt, count, pins, {
        ...h,
        async checkpoint(part, bytes) {
          if (part !== "query") throw Error("Final response reached the buyer.");
          await h.checkpoint(part, bytes);
          pending = true;
        },
        async read(...args) {
          const data = await h.read(...args);
          if (pending && data.length) {
            data.fill(0);
            stop.abort();
            throw Error("Disconnected before consuming the final reply.");
          }
          return data;
        },
      });
    }
    try {
      console.log("Preparing buyer");
      await runtime.prepare(prompt, { webgpu });
      if (backend !== (webgpu ? "webgpu" : "cpu")) throw Error("Unexpected preparation backend.");
      console.log("Prepared", backend);
      if (window.__slot) await window.__slot();
      await session.buy({
        storage, runtime, prompt, tokens, signal: stop.signal,
        ...(unit ? { maxWei: BigInt(unit) * BigInt(tokens * 4), payer: await connectEth() } : {
        maxLamports: tokens * 4, fund: async ({ offset, count, payee }) => {
          const { grant, prefix, signature } = await reserve(offset, count, payee);
          return { grant: Uint8Array.from(grant), prefix: Uint8Array.from(prefix), signature };
        } }),
        onProgress(order) {
          const l = order.leases.at(-1);
          console.log(order.phase, l?.authorized ?? 0, l?.acknowledged ?? 0, l?.dpwBytesIn ?? 0);
          if (capture && order.pending?.replyPin && order.phase === "computing") {
            if (l.authorized !== 3 || order.result) throw Error("Too late to interrupt the final projection.");
            // The Worker is waiting on the durable-write acknowledgement.
            stop.abort();
          }
        },
      });
      if (capture) throw Error("Buyer completed before the recovery cut.");
    } catch (error) {
      if (!capture || !stop.signal.aborted) throw error;
    } finally {
      runtime.dispose();
    }
  }, { tokens, webgpu, unit: anvil?.deployment.service.unit_price, capture, detached });
  await page.reload();
  if (capture) {
    await page.setInputFiles("input", gguf);
    if (detached) {
      const { channel, requestSha256 } = await page.evaluate(async ethereum => {
        const storage = await paymentStorage(new Uint8Array(32).fill(12));
        const [order] = await session.listOrders(storage, ethereum);
        if (!order.pending || order.pending.replyPin) throw Error("Expected query-only recovery.");
        return { channel: order.pending.channel, requestSha256: order.pending.requestSha256 };
      }, ethereum);
      const temp = mkdtempSync(resolve(tmpdir(), "answer-"));
      try {
        assert.match(channel, /^[0-9a-f]{64}$/);
        const ready = resolve(answerRoot, "leases", channel, "answer-96");
        const deadline = Date.now() + 10_000;
        while (!existsSync(ready) && Date.now() < deadline) await sleep(100);
        const output = resolve(temp, "signed.bin");
        execFileSync(supervisor, ["answer", "--root", answerRoot, "--channel", channel,
          "--request", requestSha256, "--output", output], { timeout: 15000 });
        await page.evaluate(() => {
          const file = document.createElement("input");
          file.type = "file";
          file.id = "reply";
          document.body.append(file);
        });
        await page.setInputFiles("#reply", { name: "signed.bin", mimeType: "application/octet-stream",
          buffer: readFileSync(output) });
      } finally {
        rmSync(temp, { recursive: true, force: true });
      }
    }
    await page.evaluate(async ({ethereum, detached}) => {
      const storage = await paymentStorage(new Uint8Array(32).fill(12));
      const [order] = await session.listOrders(storage, ethereum);
      if (!order.pending || !!order.pending.replyPin === detached || order.phase !== "stopped" || order.result || order.recovered ||
          order.leases.length !== 1 || order.leases[0].acknowledged !== 3 ||
          (await storage.keys("session.private.")).length !== (detached ? 1 : 2)) throw Error("Missing recovery cut.");
      const reader = new BuyerRuntime(await compileBuyer(), document.querySelector("input").files[0]);
      try {
        await recoverAnswer(storage, order, reader, "The capital of France is", new AbortController().signal,
          document.querySelector("#reply")?.files[0]);
      } finally { reader.dispose(); }
    }, { ethereum, detached });
    await page.reload();
  }
  const result = await page.evaluate(async ({ tokens, ethereum, capture }) => {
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
    if ((await storage.keys("session.private.")).length !== 0)
      throw Error("The verified answer did not retire its private key.");
    if (capture) {
      if (order.result || order.pending || order.recovered?.seq !== 96 || order.recovered.channel !== order.leases[0].channel ||
          order.leases[0].authorized !== 3 || order.leases[0].acknowledged !== 3 || evidence.receipts.length !== 72 ||
          summary.verifiedTokens !== 0 || JSON.stringify(evidence).includes(order.recovered.reply_pin))
        throw Error("Recovery changed payment or shared private state.");
      const { channel, request_sha256, reply_pin } = order.recovered;
      return { count: 1, tokens: order.recovered.tokens, text: order.recovered.text,
        reference: { channel, request_sha256, reply_pin } };
    }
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
  }, { tokens, ethereum, capture });
  assert.equal(result.count, tokens);
  assert.equal(result.tokens.length, tokens + 1);
  // Fixed prompt and pinned model, independently replayed by the native buyer.
  assert.deepEqual(result.tokens.slice(0, 3), [11751, 13, 198].slice(0, tokens + 1));
  if (anvil) {
    assert.equal(anvil.sends.length, Math.ceil(tokens / 4));
    assert.equal(anvil.sends.reduce((sum, tx) => sum + BigInt(tx.value), 0n), BigInt(tokens * 4) * BigInt(service.unit_price));
  } else assert.equal(funded, tokens);
  assert.deepEqual(connections, Array(Math.ceil(tokens / 4)).fill(sockets).flat());
  if (capture && process.env.BUYER_CAPTURE_RECORD) {
    for (const field of Object.values(result.reference)) assert.match(field, /^[0-9a-f]{64}$/);
    writeFileSync(process.env.BUYER_CAPTURE_RECORD, JSON.stringify(result.reference), { mode: 0o600, flag: "wx" });
  }
  console.log(capture ? "Browser recovery verified projection 96 after reload with three voucher ACKs and one funding call."
    : "Browser purchase, reload and signed projection checks passed");
} finally {
  await browser?.close();
  tls.closeAllConnections();
  tls.close();
  await server.close();
}
