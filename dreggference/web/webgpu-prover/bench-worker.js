// SPDX-License-Identifier: AGPL-3.0-or-later
// The prover's worker of the bench: one instance of its module with some threads, with the GPU or without.
import { openGpu } from "./bridge.js";
import { withThreads } from "./threads.ts";

let prover, gpu;
const none = () => { throw new Error("no GPU in this run"); };

const jobs = {
  async start({ count, trace, useGpu }) {
    const module = await WebAssembly.compileStreaming(fetch("/prover.wasm"));
    if (useGpu) gpu = await openGpu("/device.js");
    const calls = (memory) => gpu ? gpu.imports(memory) : { code_and_tree: none, grind: none, multiply: none, factor: none };
    const { exports } = await withThreads(module, count, calls, "bench", trace ? ["DSIG_SLAB_TRACE=1", "DSIG_PCS_TRACE=1"] : []);
    prover = { ...exports, buffer: () => exports.memory.buffer };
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
