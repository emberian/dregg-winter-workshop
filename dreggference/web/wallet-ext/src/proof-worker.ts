// SPDX-License-Identifier: AGPL-3.0-or-later
// MV3 offscreen proof worker: runs multi-thread WASM SIMD + optional WebGPU when
// crossOriginIsolated/SharedArrayBuffer is available, and falls back to warm 1-thread WASM otherwise.
import { type Gpu, GpuError, openGpu } from "../../webgpu-prover/bridge.js";
import { cores, wantsGpuFor } from "../../webgpu-prover/plan.ts";
import { withThreads } from "../../webgpu-prover/threads.ts";
import { type Exports, type ProverKind, STOPPED, answered, fetched, frameMove, isMoveJob, moduleOf, prover, wipeMemory } from "./prover.ts";

const single = prover(
  () => fetched("prover.wasm"),
  () => fetched("names.wasm"),
  () => fetched("art.wasm"),
  true,
  () => fetched("prover.credentials.wasm"),
);

const THREADED: Record<ProverKind, string> = {
  spends: "prover.threads.wasm",
  credentials: "prover.credentials.threads.wasm",
  names: "names.threads.wasm",
  pieces: "art.threads.wasm",
  // It is not in the extension: `single` says where it is.
  escape: "escape.threads.wasm",
};

const none = () => { throw new Error("There is no GPU here."); };
const NO_GPU = { code_and_tree: none, multiply: none, factor: none, grind: none };

type WarmThreaded = { exports: Exports; gpu: Gpu | undefined; dead: boolean; close: () => void };
const threadedPool = new Map<string, WarmThreaded>();
let tail: Promise<void> = Promise.resolve();

function enqueue<T>(f: () => Promise<T>): Promise<T> {
  const prev = tail;
  let release!: () => void;
  tail = new Promise<void>(r => { release = r; });
  return prev.then(async () => {
    try { return await f(); }
    finally { release(); }
  });
}

async function openThreaded(url: string, externalStopped?: string): Promise<WarmThreaded | null> {
  if (!globalThis.crossOriginIsolated || typeof SharedArrayBuffer !== "function") return null;
  const threads = cores();
  if (threads <= 1) return null;
  const resp = await fetch(url).catch(() => null);
  if (!resp || !resp.ok) return null;
  const module = await WebAssembly.compileStreaming(resp).catch(() => null);
  if (!module) return null;
  const useGpu = wantsGpuFor(threads) && "gpu" in navigator;
  let gpu: Gpu | undefined;
  const stopped = externalStopped ?? `dregg-ext-${crypto.randomUUID()}`;
  const channel = externalStopped === undefined ? new BroadcastChannel(stopped) : undefined;
  const calls = (memory: () => WebAssembly.Memory) => {
    const of = (name: keyof typeof NO_GPU) => (...a: never[]) => (gpu?.imports(memory) ?? NO_GPU)[name](...a);
    return { code_and_tree: of("code_and_tree"), multiply: of("multiply"), factor: of("factor"), grind: of("grind") };
  };
  const [instRes, gpuRes] = await Promise.allSettled([
    withThreads(module, threads, calls, stopped, [], "thread-worker.js"),
    useGpu ? openGpu("gpu-device.js").catch(() => undefined) : Promise.resolve(undefined),
  ]);
  gpu = gpuRes.status === "fulfilled" ? gpuRes.value : undefined;
  if (instRes.status !== "fulfilled") {
    channel?.close();
    gpu?.close();
    return null;
  }
  const inst = instRes.value;
  const exports = inst.exports as unknown as Exports;
  const session: WarmThreaded = {
    exports,
    gpu,
    dead: false,
    close() {
      if (session.dead) return;
      session.dead = true;
      if (threadedPool.get(url) === session) threadedPool.delete(url);
      channel?.close();
      inst.close();
      wipeMemory(exports.memory);
      gpu?.close();
    },
  };
  if (channel) channel.onmessage = () => session.close();
  try {
    exports.ssq_prewarm?.();
    return session;
  } catch {
    session.close();
    return null;
  }
}

async function acquireThreaded(url: string, stopped?: string): Promise<WarmThreaded | null> {
  const existing = threadedPool.get(url);
  if (existing && !existing.dead) return existing;
  if (existing) threadedPool.delete(url);
  const opened = await openThreaded(url, stopped);
  // Never cache `null`: a transient fetch or startup error must not pin the worker to 1 thread forever.
  if (opened && !opened.dead) threadedPool.set(url, opened);
  return opened;
}

async function prove(job: Uint8Array, stopped?: string): Promise<Uint8Array> {
  let input = job;
  try {
    if (isMoveJob(job)) input = await frameMove(job);
    if (globalThis.crossOriginIsolated && typeof SharedArrayBuffer === "function" && cores() > 1) {
      const url = moduleOf(input, THREADED);
      const session = await acquireThreaded(url, stopped);
      if (session && !session.dead) {
        try {
          const run = () => {
            if (session.gpu) session.exports.ssq_gpu();
            return answered(session.exports, input);
          };
          return await (session.gpu ? session.gpu.proving(run) : run());
        } catch (e) {
          if (e instanceof GpuError || e instanceof WebAssembly.RuntimeError) {
            session.close();
            throw new Error(STOPPED);
          }
          throw e;
        }
      }
    }
    return await single(input);
  } finally {
    if (input !== job) input.fill(0);
    if (job.byteLength) job.fill(0);
  }
}

async function prewarmKind(kind: ProverKind, stopped?: string): Promise<void> {
  if (globalThis.crossOriginIsolated && typeof SharedArrayBuffer === "function" && cores() > 1) {
    const session = await acquireThreaded(THREADED[kind], stopped);
    if (session && !session.dead) return;
  }
  await single.prewarm(kind);
}

type WorkerMsg =
  | { job: Uint8Array; reply: MessagePort; stopped?: string }
  | { prewarm: ProverKind; reply?: MessagePort; stopped?: string };

self.onmessage = ({ data }: MessageEvent<WorkerMsg>) => {
  void enqueue(async () => {
    try {
      if ("prewarm" in data) {
        await prewarmKind(data.prewarm, data.stopped);
        data.reply?.postMessage({ ready: true });
        return;
      }
      const proof = await prove(data.job, data.stopped);
      const own = proof.buffer instanceof ArrayBuffer && proof.byteOffset === 0 && proof.byteLength === proof.buffer.byteLength;
      data.reply.postMessage({ proof }, own ? [proof.buffer] : []);
    } catch (e) {
      data.reply?.postMessage({ error: e instanceof Error ? e.message : String(e) });
    } finally {
      if ("job" in data && data.job.byteLength) data.job.fill(0);
      data.reply?.close();
    }
  });
};
