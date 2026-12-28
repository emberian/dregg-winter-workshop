// SPDX-License-Identifier: AGPL-3.0-or-later
// node custody-bench.mjs prover.wasm [--threads=prover.threads.wasm] [--gpu=auto|required|cpu] [--compare-native] flow.job
// The standalone prover tests write synthetic signed jobs when SSQ_WASM_BENCH_DIR names a directory.
// For replay_case fixtures, --compare-native checks the complete response against the adjacent .proof file.
import { readFile } from "node:fs/promises";
import { createServer } from "node:http";
import { basename, resolve } from "node:path";
import { createRequire } from "node:module";
import { build } from "esbuild";

const { chromium } = createRequire(import.meta.url)("playwright");
const [wasm, ...args] = process.argv.slice(2);
const threaded = args.find(a => a.startsWith("--threads="))?.slice(10);
const gpu = args.find(a => a.startsWith("--gpu="))?.slice(6) ?? "auto";
const compareNative = args.includes("--compare-native");
const jobs = args.filter(a => !a.startsWith("--"));
if (!wasm || !jobs.length || !["auto", "required", "cpu"].includes(gpu) ||
    args.some(a => a.startsWith("--") && !a.startsWith("--threads=") && !a.startsWith("--gpu=") && a !== "--compare-native"))
  throw new Error("Supply prover.wasm, optional --threads=FILE, --gpu=auto|required|cpu and --compare-native, and at least one synthetic job.");
const files = new Map([["/", ["text/html", "<!doctype html><title>Custody timings</title>"]]]);
files.set("/one.wasm", ["application/wasm", await readFile(wasm)]);
if (threaded) files.set("/threads.wasm", ["application/wasm", await readFile(threaded)]);
for (const [i, job] of jobs.entries()) {
  files.set("/job/" + i, ["application/octet-stream", await readFile(job)]);
  if (compareNative) {
    if (!job.endsWith(".job")) throw new Error("Native replay needs a .job file.");
    files.set("/job/" + i + ".proof", ["application/octet-stream", await readFile(job.slice(0, -4) + ".proof")]);
  }
}

const worker = `
  import { answered } from "../wallet-ext/src/prover.ts";
  import { compiled, prewarm, run } from "./run.ts";
  self.onmessage = async ({data}) => {
    try {
      const c = await compiled({ one: "/one.wasm", threads: "/threads.wasm" });
      const options = { stopped: data.stopped, gpu: data.gpu === "required" ? true : data.gpu === "cpu" ? false : "auto" };
      const session = await prewarm(c, options);
      // One worker per fixture. Its linear memory can grow but cannot shrink, even when the allocator frees a table.
      const memory = session.exports.memory;
      const prewarmWasmBytes = memory.buffer.byteLength;
      const expected = data.compareNative ? new Uint8Array(await (await fetch(data.url + ".proof")).arrayBuffer()) : null;
      const job = new Uint8Array(await (await fetch(data.url)).arrayBuffer());
      try {
        const times = [], wasmBytes = [];
        let size, threads, gpu, digest;
        for (let i = 0; i < 4; i++) {
          const start = performance.now();
          const proof = await run(c, data.stopped, (x, used) => {
            if (x.memory !== memory) throw new Error("Warm prover instance changed during measurement.");
            threads = used.threads;
            const before = used.gpu?.spent.jobs ?? 0;
            if (used.gpu) x.ssq_gpu();
            const answer = answered(x, job);
            gpu = !!used.gpu && used.gpu.spent.jobs > before;
            return answer;
          }, true, options);
          times.push(performance.now() - start);
          wasmBytes.push(memory.buffer.byteLength);
          if (expected && (proof.length !== expected.length || proof.some((b, j) => b !== expected[j])))
            throw new Error("Browser response differs from native proof.");
          size = proof.byteLength;
          const hash = Array.from(new Uint8Array(await crypto.subtle.digest("SHA-256", proof)), b => b.toString(16).padStart(2, "0")).join("");
          if (digest && digest !== hash) throw new Error("Repeated signed fixture yielded different proof bytes.");
          digest = hash;
        }
        self.postMessage({ firstMs: times[0], times: times.slice(1), size, threads, gpu, digest,
          prewarmWasmBytes, wasmBytes, peakWasmBytes: Math.max(...wasmBytes), comparedNative: !!expected });
      } finally { job.fill(0); }
    } catch (e) { self.postMessage({ error: String(e) }); }
  };`;
const root = import.meta.dirname;
const gpuUrl = { name: "gpu-worker-url", setup(b) {
  b.onResolve({ filter: /device\.js\?worker&url$/ }, () => ({ path: "device", namespace: "gpu-url" }));
  b.onLoad({ filter: /.*/, namespace: "gpu-url" }, () => ({ contents: 'export default "/device.js"' }));
} };
for (const [url, input] of [["/worker.js", { stdin: { contents: worker, resolveDir: root } }], ["/device.js", { entryPoints: [resolve(root, "device.js")] }], ["/thread.worker.ts", { entryPoints: [resolve(root, "thread.worker.ts")] }]]) {
  const result = await build({ ...input, bundle: true, write: false, format: "esm", plugins: [gpuUrl], loader: { ".wgsl": "text" } });
  files.set(url, ["text/javascript", result.outputFiles[0].contents]);
}
const server = createServer((req, res) => {
  const f = files.get(req.url);
  if (!f) { res.writeHead(404).end(); return; }
  res.writeHead(200, { "Content-Type": f[0], ...(threaded ? { "Cross-Origin-Opener-Policy": "same-origin", "Cross-Origin-Embedder-Policy": "require-corp" } : {}) });
  res.end(f[1]);
});
await new Promise(done => server.listen(0, "127.0.0.1", done));
let browser;
try {
  browser = await chromium.launch({ channel: process.env.CUSTODY_CHROME_CHANNEL ?? "chromium" });
  const page = await browser.newPage();
  await page.goto("http://127.0.0.1:" + server.address().port);
  for (const [i, file] of jobs.entries()) {
    const result = await page.evaluate(([url, gpu, compareNative]) => new Promise((resolve, reject) => {
      const w = new Worker("/worker.js", { type: "module" }), channel = new BroadcastChannel(crypto.randomUUID());
      const stop = () => { w.terminate(); channel.close(); };
      channel.onmessage = () => { stop(); reject(new Error("A prover thread stopped.")); };
      w.onerror = e => { stop(); reject(new Error(e.message)); };
      w.onmessage = ({ data }) => { stop(); data.error ? reject(new Error(data.error)) : resolve(data); };
      w.postMessage({ url, gpu, compareNative, stopped: channel.name });
    }), ["/job/" + i, gpu, compareNative]);
    console.log(JSON.stringify({ job: basename(file), chromium: browser.version(), ...result, medianMs: [...result.times].sort((a,b) => a-b)[1] }));
  }
} finally { await browser?.close(); server.close(); }
