// SPDX-License-Identifier: AGPL-3.0-or-later
// The studio's module beside the page (`art-wasm`). One worker stays and answers looks. Each proof has a worker of its own, which has the secret and goes when the proof
// is made. It proves on the browser's cores, and on its GPU where there is one that does not fail. The proof is the same bytes and is checked without the GPU.
import { type Answer, Desk } from "../wallet-ext/src/module";
import type { Asked, Proved } from "../wallet-ext/src/pieces";
import { type Compiled, type Used, alone, run } from "../webgpu-prover/run";

export type Job = { before?: Asked; prove: Asked & { request: Record<string, Record<string, unknown>> }; check?: Asked };
/** `stopped` names the channel where a thread of the prover that stops says so. */
export type ToWorker = { id: number; module: Compiled; ask: Asked } | { id: number; module: Compiled; job: Job; stopped: string };
export type FromWorker = { id: number; answer: Answer<unknown> | Proved<unknown> } | { id: number; error: string };

let desk: Promise<Desk> | undefined;

function made(x: WebAssembly.Exports, { gpu, threads }: Used, job: Job): { answer: Answer<unknown>; ms: number; gpu: string | null; threads: number } {
  const d = Desk.of(x), [[kind, fields]] = Object.entries(job.prove.request) as [[string, Record<string, unknown>]];
  if (job.before) d.call(job.before.request, job.before.blob);
  const from = performance.now(), answer = d.call<unknown>({ [kind]: { ...fields, gpu: !!gpu } }, job.prove.blob), ms = performance.now() - from, a = gpu?.adapter;
  return { answer, ms, threads, gpu: a && gpu.spent.jobs > 0 ? a.description || [a.vendor, a.architecture].filter(Boolean).join(" ") || "WebGPU" : null };
}

/** In an instance of its own, which has nothing of the prover's. */
function checked(x: WebAssembly.Exports, job: Job, check: Asked, proof: Uint8Array): number {
  const d = Desk.of(x);
  if (job.before) d.call(job.before.request, job.before.blob);
  const from = performance.now();
  d.call(check.request, proof);
  return performance.now() - from;
}

self.onmessage = async ({ data }: MessageEvent<ToWorker>) => {
  const { id, module } = data, tell = (m: FromWorker) => self.postMessage(m);
  try {
    if ("ask" in data) {
      const d = await (desk ??= alone(module).then(x => Desk.of(x)));
      return tell({ id, answer: d.call(data.ask.request, data.ask.blob) });
    }
    const { job, stopped } = data, { answer, ...how } = await run(module, stopped, (x, used) => made(x, used, job)), { check } = job;
    tell({ id, answer: { ...answer, ...how, checkMs: check ? await run(module, stopped, x => checked(x, job, check, answer.blob), false) : 0 } });
  } catch (e) { tell({ id, error: e instanceof WebAssembly.RuntimeError ? "The module stopped. Nothing was sent." : e instanceof Error ? e.message : String(e) }); }
};
