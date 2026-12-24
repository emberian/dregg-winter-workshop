// SPDX-License-Identifier: AGPL-3.0-or-later
// Imported before the page's prover (`worker.js`): what that calls of the browser is timed here, so the code that is measured is the page's own, unchanged.
import device from "../../webgpu-prover/device.js?worker&url";
import probe from "./gpu-probe.js?worker&url";

const now = () => performance.timeOrigin + performance.now();
const marks = [["the worker's script runs", now(), now()]], lines = [];
let asked = {};
const mark = (what, from, more) => marks.push([what, from, now(), more]);

// Before the prover's own handler, which is set later: what the run is to have.
self.addEventListener("message", ({ data }) => {
  asked = data.asked ?? {};
  mark("the job arrives", now());
  if (asked.cores) Object.defineProperty(navigator, "hardwareConcurrency", { value: asked.cores });
});
const post = self.postMessage.bind(self);
self.postMessage = data => post({ ...data, marks, lines, posted: now() });
console.debug = line => lines.push([now(), line]);

const { compileStreaming, instantiate } = WebAssembly, get = self.fetch;
self.fetch = async (...a) => { const t = now(), r = await get(...a); mark("fetch: the response begins", t); return r; };
WebAssembly.compileStreaming = async r => { const t = now(), m = await compileStreaming(r); mark("the module's bytes, and a first compilation", t); return m; };

/** The number of threads and the prover's own phases, as variables of the module. */
function variables(wasi, memory) {
  const env = [`DSIG_THREADS=${asked.threads}`, "RUST_MIN_STACK=1048576", ...asked.trace ? ["DSIG_SLAB_TRACE=1", "DSIG_PCS_TRACE=1"] : []].map(v => new TextEncoder().encode(v + "\0"));
  const word = (p, n) => new DataView(memory.buffer).setUint32(p, n, true);
  return { ...wasi,
    environ_sizes_get: (count, size) => { word(count, env.length); word(size, env.reduce((n, e) => n + e.length, 0)); return 0; },
    environ_get: (list, text) => { env.forEach((e, i) => { word(list + 4 * i, text); new Uint8Array(memory.buffer, text, e.length).set(e); text += e.length; }); return 0; } };
}
WebAssembly.instantiate = async (module, imports) => {
  const wasi = imports.wasi_snapshot_preview1, gpu = {};
  for (const [name, f] of Object.entries(imports.dregg_gpu)) gpu[name] = (...a) => { const t = now(), r = f(...a); mark(`gpu ${name}`, t, a.filter(x => typeof x === "number")); return r; };
  const t = now(), { exports } = await instantiate(module, { ...imports, dregg_gpu: gpu, ...wasi && asked.threads ? { wasi_snapshot_preview1: variables(wasi, imports.env.memory) } : {} });
  mark("an instance", t);
  const timed = {};
  for (const name of ["_initialize", "ssq_prove"]) if (exports[name]) timed[name] = (...a) => { const t = now(), r = exports[name](...a); mark(name, t); return r; };
  return { exports: { ...exports, ...timed } };
};

const { Worker } = self;
let threads = 0;
self.Worker = class extends Worker {
  constructor(url, options) {
    const forGpu = String(url) === String(device);
    if (forGpu && !asked.gpu) throw new Error("no GPU for this run");
    super(forGpu ? probe : url, options);
    const t = now(), what = forGpu ? "the GPU's worker, device and pipelines" : `thread ${++threads}`;
    this.addEventListener("message", () => mark(what, t), { once: true });
  }
};
