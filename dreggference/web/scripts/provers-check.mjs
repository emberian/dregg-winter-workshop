// SPDX-License-Identifier: AGPL-3.0-or-later
// The page's provers as it runs them (`src/prover.worker.ts`, `src/studio.ts`), with all that the browser has and without: a spend of a note, and the picture of a piece.
// The proofs are one, whatever made them, and the page's own thread is free while they are made.
//   npm run build:wasm && webgpu-prover/build.sh
//   NODE_PATH=~/tools/playwright/node_modules node scripts/provers-check.mjs [--rounds=3] [--slow=4]
// The installed Chrome has the machine's GPU. `--slow` makes its processor that many times slower.
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { createServer } from "vite";

const { chromium } = createRequire(import.meta.url)("playwright");
const arg = (name, or) => Number(process.argv.find(a => a.startsWith(`--${name}=`))?.split("=")[1] ?? or), rounds = arg("rounds", 3), slow = arg("slow", 1);
const root = new URL("..", import.meta.url).pathname;
const site = await createServer({ root, configFile: root + "vite.config.ts", logLevel: "error", server: { port: 0, strictPort: false, hmr: false } });
await site.listen();
const at = `http://127.0.0.1:${site.httpServer.address().port}`, seen = new Map();

/** A page of the site that has nothing on it. One that is not `apart` gets no shared memory, so no threads and no GPU. */
async function page(browser, apart) {
  const p = await browser.newPage(), headers = apart ? { "Cross-Origin-Opener-Policy": "same-origin", "Cross-Origin-Embedder-Policy": "require-corp" } : {};
  p.on("pageerror", e => console.error(String(e)));
  await p.route(at + "/empty", r => r.fulfill({ headers, contentType: "text/html", body: "<!doctype html>" }));
  await p.goto(at + "/empty");
  if (slow > 1) await (await p.context().newCDPSession(p)).send("Emulation.setCPUThrottlingRate", { rate: slow });
  return p;
}
const within = (p, jobs) => p.evaluate(async ([rounds, jobs]) => {
  const digest = async b => [...new Uint8Array(await crypto.subtle.digest("SHA-256", b))].slice(0, 8).map(x => x.toString(16).padStart(2, "0")).join("");
  /** How long `f` takes, and the longest that the page's thread was held meanwhile. */
  const timed = async f => {
    let last = performance.now(), held = 0, on = true;
    const tick = () => { const t = performance.now(); held = Math.max(held, t - last); last = t; if (on) setTimeout(tick); };
    tick();
    const from = performance.now(), answer = await f(), ms = performance.now() - from;
    on = false;
    return { answer, ms, held };
  };
  const [{ inWorker }, { studio }] = await Promise.all([import("/wallet-ext/src/prover.ts"), import("/src/studio.ts")]);
  const said = { apart: crossOriginIsolated, cores: navigator.hardwareConcurrency, proofs: {} };
  const several = async (name, f) => { const runs = []; for (let i = 0; i < rounds; i++) runs.push(await timed(f)); said.proofs[name] = {
    ms: runs.map(r => Math.round(r.ms)), held: Math.round(Math.max(...runs.map(r => r.held))), digest: await digest(runs.at(-1).answer.blob), bytes: runs.at(-1).answer.blob.length, how: runs.at(-1).answer.how }; };
  const bytes = h => Uint8Array.from(h.match(/../g), x => parseInt(x, 16));
  const prove = inWorker(() => new Worker("/src/prover.worker.ts?worker_file&type=module", { type: "module" }));
  for (const [name, job] of Object.entries(jobs)) await several(name, async () => ({ blob: await prove(bytes(job)) }));
  const hex = n => n.toString(16).padStart(2, "0").repeat(32), to = "00".repeat(16 + 1_568);
  for (const [kind, name] of ["agate", "bloom", "weave"].entries()) await several(`a piece, ${name}`, async () => {
    const a = await studio.run.prove({ prove: { request: { mint: { kind, secret: { seed: hex(9), palette: 3, detail: 5 }, shown: true, to, at: { instance: hex(5), level: 0 }, random: hex(1) } } } });
    return { blob: a.blob, how: `${a.threads} threads, ${a.gpu ?? "no GPU"}, ${Math.round(a.ms)} ms of it proving` };
  });
  return said;
}, [rounds, jobs]);

/** The jobs that the wallet would make, from the bench's module (`webgpu-prover/wasm`). */
const made = p => p.evaluate(async () => {
  const [{ withThreads }, module] = await Promise.all([import("/webgpu-prover/threads.ts"), WebAssembly.compileStreaming(fetch("/webgpu-prover/dist/prover.wasm"))]);
  const none = () => { throw new Error("no GPU"); }, { exports: x } = await withThreads(module, 1, () => ({ code_and_tree: none, multiply: none, factor: none, grind: none }), "jobs");
  const job = (profile, l1) => { x.spend_job(profile, l1); return [...new Uint8Array(x.memory.buffer, x.answer_ptr(), x.answer_len())].map(b => b.toString(16).padStart(2, "0")).join(""); };
  return { "a spend, 80 bits": job(0, 0), "a spend, 128 bits": job(1, 0), "for Solana, 80 bits": job(0, 1), "for Solana, 128": job(1, 1) };
});

const chrome = more => chromium.launch({ channel: "chrome", headless: true, ...more }), all = await chrome({}), noGpu = await chrome({ args: ["--disable-gpu", "--disable-features=WebGPU"] });
try {
  const jobs = await made(await page(all, true));
  for (const [what, browser, apart] of [["one thread", all, false], ["threads", noGpu, true], ["threads and the GPU", all, true]]) {
    const { apart: is, cores, proofs } = await within(await page(browser, apart), jobs);
    assert.equal(is, apart);
    for (const [name, p] of Object.entries(proofs)) {
      console.log(`${what.padEnd(20)} ${name.padEnd(20)} ${p.ms.map(m => String(m).padStart(6)).join("")} ms, the page's thread held ${p.held} at most, ${p.bytes} bytes ${p.digest}${p.how ? ", " + p.how : ""}`);
      assert.equal(p.digest, seen.get(name) ?? p.digest, `${name}: the same proof`);
      seen.set(name, p.digest);
    }
    if (apart) console.log(`${"".padEnd(20)} (${cores} cores${slow > 1 ? `, each ${slow} times slower` : ""})`);
  }
} finally { await all.close(); await noGpu.close(); await site.close(); }
