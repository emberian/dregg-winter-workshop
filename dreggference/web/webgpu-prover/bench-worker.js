// SPDX-License-Identifier: AGPL-3.0-or-later
// The prover's worker of the bench: one module instance, on its own or with a pool of threads, with the GPU or without.
import { controlInts, importedMemoryLimits, wasiImports } from "../src/wasi-threads.ts";
import { openGpu } from "./bridge.js";

async function threads(module, memory, control, count, env) {
  for (let slot = 0; slot < count; slot++) {
    const worker = new Worker("/thread.js", { type: "module" });
    await new Promise((resolve, reject) => {
      worker.onmessage = ({ data }) => (data.ready ? resolve() : reject(new Error(data.message)));
      worker.onerror = (e) => reject(new Error(e.message));
      worker.postMessage({ module, memory, control, workers: count, env, slot });
    });
  }
}

let prover, gpu;

const jobs = {
  async start({ url, count, trace, useGpu }) {
    const bytes = new Uint8Array(await (await fetch(url)).arrayBuffer());
    const module = await WebAssembly.compile(bytes);
    const control = new Int32Array(new SharedArrayBuffer(4 * controlInts(Math.max(count - 1, 0))));
    const env = [`DSIG_THREADS=${count}`, "RUST_MIN_STACK=1048576", ...(trace ? ["DSIG_SLAB_TRACE=1", "DSIG_PCS_TRACE=1"] : [])];
    let memory = count > 1 ? new WebAssembly.Memory({ ...importedMemoryLimits(bytes), shared: true }) : undefined;
    const host = { memory: { get buffer() { return memory.buffer; } }, control, workers: count - 1, env };
    const imports = wasiImports(host, "prover");
    if (count > 1) imports.env = { memory };
    if (useGpu) gpu = await openGpu("/device.js");
    const none = () => { throw new Error("no GPU in this run"); };
    imports.dregg_gpu = gpu ? gpu.imports(() => memory) : { code_and_tree: none, grind: none, multiply: none, factor: none };
    const instance = await WebAssembly.instantiate(module, imports);
    memory ??= instance.exports.memory;
    if (count > 1) await threads(module, memory, control, count - 1, env);
    instance.exports._initialize?.();
    prover = { ...instance.exports, buffer: () => memory.buffer };
    return gpu?.adapter;
  },
  call({ name, args = [], tamper }) {
    if (gpu) {
      gpu.spent = { jobs: 0, ms: 0, deviceMs: 0, by: {} };
      gpu.tamper = tamper;
    }
    const began = performance.now();
    const status = gpu ? gpu.proving(() => prover[name](...args)) : prover[name](...args);
    return { status, ms: performance.now() - began, gpu: gpu?.spent, memory: prover.buffer().byteLength };
  },
  async answer() {
    const bytes = new Uint8Array(prover.buffer(), prover.answer_ptr(), prover.answer_len()).slice();
    const digest = new Uint8Array(await crypto.subtle.digest("SHA-256", bytes));
    return { length: bytes.length, sha256: [...digest].map((b) => b.toString(16).padStart(2, "0")).join(""),
      text: bytes.length < 400 ? new TextDecoder().decode(bytes) : undefined };
  },
};

self.onmessage = async ({ data: { id, job, ...rest } }) => {
  try {
    self.postMessage({ id, result: await jobs[job](rest) });
  } catch (error) {
    self.postMessage({ id, error: `${error.name}: ${error.message}` });
  }
};
