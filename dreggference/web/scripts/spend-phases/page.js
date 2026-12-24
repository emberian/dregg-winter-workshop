// SPDX-License-Identifier: AGPL-3.0-or-later
import { withThreads } from "../../webgpu-prover/threads.ts";

const now = () => performance.timeOrigin + performance.now(), gpu = [];
new BroadcastChannel("spend-phases-gpu").onmessage = ({ data }) => gpu.push(data);

/** The jobs that the wallet would make, from the bench's module. */
self.jobs = async () => {
  const none = () => { throw new Error("no GPU"); }, module = await WebAssembly.compileStreaming(fetch("/bench.wasm"));
  const { exports: x, close } = await withThreads(module, 1, () => ({ code_and_tree: none, multiply: none, factor: none, grind: none }), "jobs");
  self.made = [[0, 0], [1, 0], [0, 1], [1, 1]].map(([profile, l1]) => { x.spend_job(profile, l1); return new Uint8Array(x.memory.buffer, x.answer_ptr(), x.answer_len()).slice(); });
  close();
};
/** One proof of job `n` as the page's `inWorker` gets it, from the click to the bytes. */
self.prove = (n, asked) => new Promise((resolve, reject) => {
  const job = self.made[n].slice(), clicked = now();
  gpu.length = 0;
  const worker = new Worker(new URL("./worker.js", import.meta.url), { type: "module" }), made = now();
  worker.onerror = e => reject(new Error(e.message));
  worker.onmessage = async ({ data }) => {
    const done = now();
    worker.terminate();
    if (!data.proof) return reject(new Error(data.error));
    const digest = [...new Uint8Array(await crypto.subtle.digest("SHA-256", data.proof))].slice(0, 8).map(b => b.toString(16).padStart(2, "0")).join("");
    await new Promise(r => setTimeout(r, 50));
    resolve({ clicked, made, done, marks: data.marks, lines: data.lines, posted: data.posted, bytes: data.proof.length, digest, gpu: [...gpu] });
  };
  worker.postMessage({ job, stopped: crypto.randomUUID(), asked }, [job.buffer]);
});
self.ready = true;
