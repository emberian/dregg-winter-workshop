// SPDX-License-Identifier: AGPL-3.0-or-later
// MV3 offscreen proof worker: runs multi-thread WASM SIMD + optional WebGPU when
// crossOriginIsolated/SharedArrayBuffer is available, and falls back to warm 1-thread WASM otherwise.
import { type Gpu, GpuError, openGpu } from "../../webgpu-prover/bridge.js";
import { cores, wantsGpuFor } from "../../webgpu-prover/plan.ts";
import { withThreads } from "../../webgpu-prover/threads.ts";
import { type Exports, STOPPED, answered, fetched, moduleOf, prover } from "./prover.ts";

const single = prover(
  () => fetched("prover.wasm"),
  () => fetched("names.wasm"),
  () => fetched("art.wasm"),
  true,
  () => fetched("prover.credentials.wasm"),
);

const THREADED = {
  spends: "prover.threads.wasm",
  credentials: "prover.credentials.threads.wasm",
  names: "names.threads.wasm",
  pieces: "art.threads.wasm",
};

const none = () => { throw new Error("There is no GPU here."); };
const NO_GPU = { code_and_tree: none, multiply: none, factor: none, grind: none };

type WarmThreaded = { exports: Exports; gpu: Gpu | undefined; close: () => void };
const threadedPool = new Map<string, Promise<WarmThreaded | null>>();

async function openThreaded(url: string): Promise<WarmThreaded | null> {
  if (!globalThis.crossOriginIsolated || typeof SharedArrayBuffer !== "function") return null;
  const threads = cores();
  if (threads <= 1) return null;
  const resp = await fetch(url).catch(() => null);
  if (!resp || !resp.ok) return null;
  const module = await WebAssembly.compileStreaming(resp).catch(() => null);
  if (!module) return null;
  const useGpu = wantsGpuFor(threads) && "gpu" in navigator;
  let gpu: Gpu | undefined;
  const stopped = `dregg-ext-${crypto.randomUUID()}`;
  const channel = new BroadcastChannel(stopped);
  const calls = (memory: () => WebAssembly.Memory) => {
    const of = (name: keyof typeof NO_GPU) => (...a: never[]) => (gpu?.imports(memory) ?? NO_GPU)[name](...a);
    return { code_and_tree: of("code_and_tree"), multiply: of("multiply"), factor: of("factor"), grind: of("grind") };
  };
  try {
    const [inst, openedGpu] = await Promise.all([
      withThreads(module, threads, calls, stopped, [], "thread-worker.js"),
      useGpu ? openGpu("gpu-device.js").catch(() => undefined) : Promise.resolve(undefined),
    ]);
    gpu = openedGpu;
    const exports = inst.exports as unknown as Exports;
    exports.ssq_prewarm?.();
    const close = () => { channel.close(); inst.close(); gpu?.close(); threadedPool.delete(url); };
    channel.onmessage = () => close();
    return { exports, gpu, close };
  } catch {
    channel.close();
    gpu?.close();
    return null;
  }
}

async function prove(job: Uint8Array): Promise<Uint8Array> {
  if (globalThis.crossOriginIsolated && typeof SharedArrayBuffer === "function" && cores() > 1) {
    const url = moduleOf(job, THREADED);
    let pending = threadedPool.get(url);
    if (!pending) {
      pending = openThreaded(url);
      threadedPool.set(url, pending);
    }
    const session = await pending;
    if (session) {
      try {
        const run = () => {
          if (session.gpu) session.exports.ssq_gpu();
          return answered(session.exports, job);
        };
        return session.gpu ? session.gpu.proving(run) : run();
      } catch (e) {
        if (e instanceof GpuError || e instanceof WebAssembly.RuntimeError) {
          session.close();
          throw new Error(STOPPED);
        }
        throw e;
      } finally { job.fill(0); }
    }
  }
  return single(job);
}

self.onmessage = async ({ data }: MessageEvent<{ job: Uint8Array; reply: MessagePort }>) => {
  try {
    const proof = await prove(data.job);
    data.reply.postMessage({ proof }, [proof.buffer as ArrayBuffer]);
  } catch (e) { data.reply.postMessage({ error: e instanceof Error ? e.message : String(e) }); }
  finally { data.reply.close(); }
};
