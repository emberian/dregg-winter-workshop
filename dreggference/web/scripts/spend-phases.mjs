// SPDX-License-Identifier: AGPL-3.0-or-later
// Where the time of a private spend goes, from the click to the proof's bytes: the page's own worker and module in the installed Chrome, built as the site is, with one thread
// and with all, with and without the GPU, in the form that a receiver checks and in the one that Solana does. The browser's parts are timed around the calls (`spend-phases/marks.js`),
// the prover's by its own trace (`DSIG_SLAB_TRACE`), which the module for one thread cannot print, for it has no clock: its phases are those of the other module on one thread.
//   NODE_PATH=~/tools/playwright/node_modules node scripts/spend-phases.mjs MODULES OUT.json [--rounds=3] [--ways="8 threads"] [--js-flags=...]
// MODULES has prover.wasm, prover.threads.wasm (`wallet-ext/module.sh`) and bench.wasm (`webgpu-prover/build.sh`).
import { mkdtemp, readFile, readdir, rm, writeFile } from "node:fs/promises";
import { createServer } from "node:http";
import { createRequire } from "node:module";
import { cpus, loadavg, tmpdir } from "node:os";
import { promisify } from "node:util";
import { brotliCompress, constants } from "node:zlib";
import { build } from "vite";

const { chromium } = createRequire(import.meta.url)("playwright");
const [modules, out] = process.argv.slice(2), flag = (name, or) => process.argv.find(a => a.startsWith(`--${name}=`))?.slice(name.length + 3) ?? or, rounds = Number(flag("rounds", 3)), js = flag("js-flags"), only = flag("ways");
const root = new URL("..", import.meta.url).pathname, dir = await mkdtemp(`${tmpdir()}/spend-phases-`);
await build({ root, configFile: root + "vite.config.ts", logLevel: "error", build: { outDir: dir, emptyOutDir: true, rollupOptions: { input: root + "scripts/spend-phases/index.html" } } });
const files = new Map((await readdir(dir, { recursive: true, withFileTypes: true })).filter(f => f.isFile()).map(f => [`${f.parentPath}/${f.name}`.slice(dir.length), `${f.parentPath}/${f.name}`]));
const is = p => /\/prover\.threads-/.test(p) ? "prover.threads.wasm" : /\/prover-[^/]*\.wasm$/.test(p) ? "prover.wasm" : undefined, bodies = new Map();
for (const [p, f] of files) bodies.set(p, await readFile(is(p) ? `${modules}/${is(p)}` : f));
bodies.set("/bench.wasm", await readFile(`${modules}/bench.wasm`));
const packed = new Map(await Promise.all([...bodies].filter(([p]) => is(p)).map(async ([p, b]) => [p, await promisify(brotliCompress)(b, { params: { [constants.BROTLI_PARAM_LGWIN]: 24 } })])));
const types = { js: "text/javascript", wasm: "application/wasm", html: "text/html" };
const site = createServer((q, r) => {
  const p = q.url.split("?")[0], b = bodies.get(p);
  if (!b) return r.writeHead(404).end();
  r.writeHead(200, { "Content-Type": types[p.split(".").pop()] ?? "application/octet-stream", "Cache-Control": "public, max-age=31536000, immutable", "Cross-Origin-Opener-Policy": "same-origin", "Cross-Origin-Embedder-Policy": "require-corp",
    "Cross-Origin-Resource-Policy": "same-origin", ...packed.has(p) ? { "Content-Encoding": "br" } : {} }).end(packed.get(p) ?? b);
});
await new Promise(d => site.listen(0, "127.0.0.1", d));
const browser = await chromium.launch({ channel: process.env.CUSTODY_CHROME_CHANNEL ?? "chrome", headless: true, args: js ? [`--js-flags=${js}`] : [] });
const said = { cpu: cpus()[0].model, cores: cpus().length, chrome: browser.version(), load: [loadavg()], packed: [...packed].map(([p, b]) => [p, b.length]), runs: [] };
const page = async () => {
  const p = await (await browser.newContext()).newPage();
  p.on("pageerror", e => console.error(String(e)));
  await p.goto(`http://127.0.0.1:${site.address().port}${[...files.keys()].find(f => f.endsWith("index.html"))}`);
  await p.waitForFunction(() => self.ready);
  await p.evaluate(() => self.jobs());
  return p;
};
const all = Math.min(cpus().length, 8), jobs = ["a spend, 80 bits", "a spend, 128 bits", "for Solana, 80 bits", "for Solana, 128"];
const ways = [["one thread", { cores: 1 }], ["one thread, GPU", { cores: 1, gpu: true }], [`${all} threads`, { threads: all }], [`${all} threads, GPU`, { threads: all, gpu: true }],
  ["one thread, traced", { cores: 2, threads: 1, trace: true }], [`${all} threads, traced`, { threads: all, trace: true }],
  ["one thread, GPU, traced", { cores: 2, threads: 1, trace: true, gpu: true }], [`${all} threads, GPU, traced`, { threads: all, trace: true, gpu: true }]];
try {
  for (const [way, asked] of ways.filter(([way]) => !only || way === only)) {
    // A browsing context of its own: the first proof of each way fetches the module.
    const p = await page();
    for (const n of [0, 2, 1, 3]) for (let round = 0; round < rounds; round++) {
      const r = await p.evaluate(([n, asked]) => self.prove(n, asked), [n, asked]);
      said.runs.push({ way, job: jobs[n], round, ...r });
      const inside = r.marks.filter(m => m[0] === "ssq_prove").at(-1);
      console.log(`${way.padEnd(20)} ${jobs[n].padEnd(20)} ${round} ${(r.done - r.clicked).toFixed(0).padStart(6)} ms, ${(inside[2] - inside[1]).toFixed(0).padStart(6)} of it in the module, ${r.bytes} bytes ${r.digest}`);
    }
    await p.context().close();
  }
} finally { said.load.push(loadavg()); await browser.close(); site.close(); await rm(dir, { recursive: true }); }
for (const j of jobs) { const d = new Set(said.runs.filter(r => r.job === j).map(r => r.digest)); if (d.size !== 1) throw new Error(`${j}: ${d.size} proofs`); }
await writeFile(out, JSON.stringify(said));
