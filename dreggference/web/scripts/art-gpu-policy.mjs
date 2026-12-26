// SPDX-License-Identifier: AGPL-3.0-or-later
// From the web directory, with Chrome and the site's built WASM modules:
// NODE_PATH=~/tools/playwright/node_modules node scripts/art-gpu-policy.mjs
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { createServer } from "vite";

const { chromium } = createRequire(import.meta.url)("playwright");
const root = new URL("..", import.meta.url).pathname, cacheDir = await mkdtemp(join(tmpdir(), "art-gpu-policy-"));
const site = await createServer({ root, cacheDir, configFile: join(root, "vite.config.ts"), logLevel: "error",
  server: { host: "127.0.0.1", port: 0, hmr: false, headers: {
    "Cross-Origin-Opener-Policy": "same-origin", "Cross-Origin-Embedder-Policy": "require-corp" } } });
let browser;
try {
  await site.listen();
  browser = await chromium.launch({ channel: process.env.CUSTODY_CHROME_CHANNEL ?? "chrome" });
  const page = await browser.newPage(), origin = "http://127.0.0.1:" + site.httpServer.address().port;
  await page.route(origin + "/art-test", route => route.fulfill({ contentType: "text/html",
    headers: { "Cross-Origin-Opener-Policy": "same-origin", "Cross-Origin-Embedder-Policy": "require-corp" }, body: "<title>Art privacy test</title>" }));
  await page.goto(origin + "/art-test");
  for (const threaded of [false, true]) {
    const result = await page.evaluate(async threaded => {
      const origin = location.origin;
      const code = `
        import { Desk } from "${origin}/wallet-ext/src/module.ts";
        import { openGpu } from "${origin}/webgpu-prover/bridge.js";
        import device from "${origin}/webgpu-prover/device.js?worker&url";
        import { withThreads } from "${origin}/webgpu-prover/threads.ts";
        onmessage = async ({ data: threaded }) => {
          let gpu, close;
          try {
            gpu = await openGpu(new URL(device, "${origin}"));
            let shown = false, codeJobs = 0;
            const imports = memory => {
              const calls = gpu.imports(memory);
              return { ...calls, code_and_tree: (...args) => {
                if (!shown) throw new Error("Private witness code_and_tree call.");
                codeJobs++;
                return calls.code_and_tree(...args);
              }};
            };
            const file = threaded ? "art.threads.wasm" : "art.wasm";
            const m = await WebAssembly.compileStreaming(fetch("${origin}/src/wasm/" + file));
            let x;
            if (threaded) {
              const instance = await withThreads(m, 2, imports, crypto.randomUUID());
              x = instance.exports; close = instance.close;
            } else x = (await WebAssembly.instantiate(m, { dregg_gpu: imports(() => x.memory) })).exports;
            const desk = Desk.of(x), at = { instance: "05".repeat(32), level: 0 };
            let privateCodeJobs;
            for (shown of [false, true]) {
              const made = desk.call({ mint: { kind: 0, secret: { seed: "09".repeat(32), palette: 3, detail: 5 }, shown,
                to: "00".repeat(1584), at, random: "01".repeat(32), gpu: true } });
              desk.call({ check: { at } }, made.blob);
              if (!shown) privateCodeJobs = codeJobs;
            }
            postMessage({ privateCodeJobs, shownCodeJobs: codeJobs, adapter: gpu.adapter });
          } catch (e) { postMessage({ error: String(e) }); } finally { close?.(); gpu?.close(); }
        };`;
      const url = URL.createObjectURL(new Blob([code], { type: "text/javascript" }));
      const worker = new Worker(url, { type: "module" });
      try {
        return await new Promise((ok, no) => {
          worker.onmessage = ({ data }) => data.error ? no(new Error(data.error)) : ok(data);
          worker.onerror = e => no(new Error(e.message)); worker.postMessage(threaded);
        });
      } finally { worker.terminate(); URL.revokeObjectURL(url); }
    }, threaded);
    assert.equal(result.privateCodeJobs, 0);
    assert(result.shownCodeJobs > 0, "The shown mint must exercise the guarded GPU upload.");
    console.log(threaded ? "threaded" : "single", result);
  }
} finally { await browser?.close(); await site.close(); await rm(cacheDir, { recursive: true, force: true }); }
