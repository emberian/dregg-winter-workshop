// SPDX-License-Identifier: AGPL-3.0-or-later
// The studio's module beside the page (`art-wasm`). One worker stays and answers looks. Each proof has a worker of its own, which has the secret and goes when the proof
// is made. It proves on the browser's GPU where there is one, and otherwise, or when the GPU fails, on the processor. The proof is the same bytes and is checked without the GPU.
import { type Answer, Desk } from "../wallet-ext/src/module";
import type { Asked, Proved } from "../wallet-ext/src/pieces";
import { NO_GPU } from "../wallet-ext/src/prover";
import { type Gpu, GpuError, openGpu } from "../webgpu-prover/bridge.js";
import device from "../webgpu-prover/device.js?worker&url";

export type Job = { before?: Asked; prove: Asked & { request: Record<string, Record<string, unknown>> }; check?: Asked };
export type ToWorker = { id: number; module: WebAssembly.Module; ask: Asked } | { id: number; module: WebAssembly.Module; job: Job };
export type FromWorker = { id: number; answer: Answer<unknown> | Proved<unknown> } | { id: number; error: string };

let desk: Promise<Desk> | undefined;

async function proved(module: WebAssembly.Module, job: Job, gpu: Gpu | undefined): Promise<Proved<unknown>> {
  const made = await Desk.load(module, memory => gpu ? { dregg_gpu: gpu.imports(memory) } as WebAssembly.Imports : NO_GPU);
  if (job.before) made.call(job.before.request, job.before.blob);
  const [[kind, fields]] = Object.entries(job.prove.request) as [[string, Record<string, unknown>]], ask = { [kind]: { ...fields, gpu: !!gpu } };
  const prove = () => made.call<unknown>(ask, job.prove.blob), from = performance.now(), answer = gpu ? gpu.proving(prove) : prove(), ms = performance.now() - from;
  let checkMs = 0;
  if (job.check) {
    const other = await Desk.load(module, () => NO_GPU);
    if (job.before) other.call(job.before.request, job.before.blob);
    const at = performance.now();
    other.call(job.check.request, answer.blob);
    checkMs = performance.now() - at;
  }
  const a = gpu?.adapter;
  return { ...answer, ms, checkMs, gpu: a && gpu.spent.jobs > 0 ? a.description || [a.vendor, a.architecture].filter(Boolean).join(" ") || "WebGPU" : null };
}

self.onmessage = async ({ data }: MessageEvent<ToWorker>) => {
  const { id, module } = data, tell = (m: FromWorker) => self.postMessage(m);
  try {
    if ("ask" in data) {
      const d = await (desk ??= Desk.load(module, () => NO_GPU));
      return tell({ id, answer: d.call(data.ask.request, data.ask.blob) });
    }
    const gpu = await openGpu(device).catch(() => undefined);
    try { tell({ id, answer: await proved(module, data.job, gpu) }); }
    catch (e) { if (!gpu || !(e instanceof GpuError)) throw e; tell({ id, answer: await proved(module, data.job, undefined) }); }
    finally { gpu?.close(); }
  } catch (e) { tell({ id, error: e instanceof WebAssembly.RuntimeError ? "The module stopped. Nothing was sent." : e instanceof Error ? e.message : String(e) }); }
};
