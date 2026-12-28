// SPDX-License-Identifier: AGPL-3.0-or-later
// A prover's module with what the browser has: its cores, and its GPU. The proof is the same bytes with any of them. For a worker of a page.
import { type Gpu, GpuError, openGpu } from "./bridge.js";
import device from "./device.js?worker&url";
import { type Ran, cores, wantsGpuFor } from "./plan";
import { withThreads } from "./threads";

/** Where the two builds of a module are: for one thread, and for shared memory. A page fetches one of them. */
export type Built = { one: string; threads: string };
export type Compiled = { module: WebAssembly.Module; shared: boolean };

/** Options controlling WebGPU dispatch and warm instance reuse. */
export type RunOptions = {
  /** Stable failure channel monitored outside the blocking worker for its whole lifetime. */
  stopped?: string;
  /** `"auto"` (default): open WebGPU only when `threads <= 2` (on `>= 4` threads CPU SIMD beats WebGPU round-trips by ~20 ms); `true`: force WebGPU; `false`: CPU only. */
  gpu?: "auto" | boolean;
  /** Reuse a persistent warm WASM instance and worker pool across proofs (default `true` when `proves` is `true`). */
  warm?: boolean;
};

type Calls = ReturnType<Gpu["imports"]>;
const none = () => { throw new Error("There is no GPU here."); };
const NO_GPU: Calls = { code_and_tree: none, multiply: none, factor: none, grind: none };

/** Fetched and compiled once per URL in this context. */
const compiledByUrl = new Map<string, Promise<Compiled>>();

async function compile(url: string): Promise<WebAssembly.Module> {
  const r = await fetch(url);
  if (!r.ok) throw new Error("The wallet's module did not load.");
  return WebAssembly.compileStreaming(r);
}
/** The one of the two that this page would run. */
export const urlOf = (b: Built) => cores() > 1 ? b.threads : b.one;
export const compiled = (b: Built): Promise<Compiled> => {
  const shared = cores() > 1, url = shared ? b.threads : b.one, key = `${shared ? 1 : 0}:${url}`;
  let pending = compiledByUrl.get(key);
  if (!pending) {
    pending = compile(url).then(module => ({ module, shared }), err => { compiledByUrl.delete(key); throw err; });
    compiledByUrl.set(key, pending);
  }
  return pending;
};

const isBuilt = (s: Built | Compiled): s is Built => "one" in s;

export type Used = { gpu: Gpu | undefined; threads: number };

/** Call `prove`, and say what it ran on. A session that is kept has a GPU whose count of jobs goes on from proof to proof. */
export function timed<T>({ gpu, threads }: Used, prove: () => T): { made: T; ran: Ran } {
  const jobs = gpu?.spent.jobs ?? 0, from = performance.now(), made = prove(), ms = performance.now() - from, a = gpu?.adapter;
  const name = a && gpu.spent.jobs > jobs ? a.description || [a.vendor, a.architecture].filter(Boolean).join(" ") || "WebGPU" : null;
  return { made, ran: { ms, threads, gpu: name } };
}

export interface WarmProverSession {
  readonly compiled: Compiled;
  readonly threads: number;
  readonly gpu: Gpu | undefined;
  readonly exports: WebAssembly.Exports;
  run<T>(stopped: string, f: (exports: WebAssembly.Exports, used: Used) => T | Promise<T>): Promise<T>;
  close(): void;
}

const single = async (module: WebAssembly.Module, calls: (memory: () => WebAssembly.Memory) => Record<string, unknown>): Promise<WebAssembly.Exports> => {
  let x: WebAssembly.Exports | undefined;
  return x = (await WebAssembly.instantiate(module, { dregg_gpu: calls(() => x!["memory"] as WebAssembly.Memory) } as WebAssembly.Imports)).exports;
};

/** Zero a WebAssembly instance's linear memory after all threads sharing it have terminated. */
function wipeExportsMemory(exports: WebAssembly.Exports): void {
  const mem = exports["memory"];
  if (mem instanceof WebAssembly.Memory) {
    try { new Uint8Array(mem.buffer).fill(0); } catch {}
  }
}

/** An instance on this thread alone, without the GPU. */
export const alone = async ({ module, shared }: Compiled): Promise<WebAssembly.Exports> =>
  shared ? (await withThreads(module, 1, () => NO_GPU, "")).exports : single(module, () => NO_GPU);

/** An instance that its caller keeps, on all cores and without the GPU. A thread that stops leaves it waiting for good, so whoever can end this worker listens on `stopped`. */
export const together = async ({ module, shared }: Compiled, stopped: string): Promise<{ exports: WebAssembly.Exports; close: () => void }> =>
  shared ? withThreads(module, cores(), () => NO_GPU, stopped) : { exports: await single(module, () => NO_GPU), close: () => {} };

class SessionNotStartedError extends Error {
  constructor() { super("The warm prover session closed before starting."); }
}

class SessionClosedError extends Error {
  constructor() { super("The warm prover session is closed."); }
}

class ManagedSession implements WarmProverSession {
  readonly compiled: Compiled;
  readonly threads: number;
  readonly gpu: Gpu | undefined;
  readonly exports: WebAssembly.Exports;
  busy = false;
  dead = false;
  readonly #closeWorkers: () => void;
  readonly #channel: BroadcastChannel | undefined;
  #callerStopped = "";
  #tail: Promise<void> = Promise.resolve();

  constructor(
    c: Compiled,
    threads: number,
    gpu: Gpu | undefined,
    exports: WebAssembly.Exports,
    closeWorkers: () => void,
    channel: BroadcastChannel | undefined,
  ) {
    this.compiled = c;
    this.threads = threads;
    this.gpu = gpu;
    this.exports = exports;
    this.#closeWorkers = closeWorkers;
    this.#channel = channel;
    if (channel) {
      channel.onmessage = ({ data }) => {
        const forward = this.#callerStopped;
        this.close();
        if (forward) {
          const out = new BroadcastChannel(forward);
          out.postMessage(data);
          out.close();
        }
      };
    }
  }

  run<T>(stopped: string, f: (exports: WebAssembly.Exports, used: Used) => T | Promise<T>): Promise<T> {
    const prev = this.#tail;
    let release!: () => void;
    this.#tail = new Promise<void>(r => { release = r; });
    return prev.then(async () => {
      if (this.dead) { release(); throw new SessionNotStartedError(); }
      this.busy = true;
      this.#callerStopped = stopped;
      try {
        const used: Used = { gpu: this.gpu, threads: this.threads };
        const result = await (this.gpu ? this.gpu.proving(() => f(this.exports, used)) : f(this.exports, used));
        if (this.dead) throw new SessionClosedError();
        return result;
      } catch (e) {
        if (e instanceof GpuError || e instanceof WebAssembly.RuntimeError) this.close();
        throw e;
      } finally {
        this.#callerStopped = "";
        this.busy = false;
        if (this.dead) wipeExportsMemory(this.exports);
        release();
      }
    });
  }

  close(): void {
    if (this.dead) return;
    this.dead = true;
    this.#channel?.close();
    // Terminate worker threads before wiping shared linear memory.
    this.#closeWorkers();
    wipeExportsMemory(this.exports);
    this.gpu?.close();
  }
}

const warmSessions = new Map<WebAssembly.Module, Map<string, ManagedSession[]>>();
const inflightPrewarm = new Map<WebAssembly.Module, Map<string, Promise<ManagedSession>>>();
let poolGeneration = 0;

function poolBucket<V>(map: Map<WebAssembly.Module, Map<string, V>>, m: WebAssembly.Module): Map<string, V> {
  let b = map.get(m);
  if (!b) { b = new Map(); map.set(m, b); }
  return b;
}

async function makeSession(c: Compiled, useGpu: boolean, externalStopped?: string, requireGpu = false): Promise<ManagedSession> {
  const { module, shared } = c;
  const threads = shared ? cores() : 1;
  const available = globalThis.crossOriginIsolated && "gpu" in navigator;
  const opening = useGpu && (available || requireGpu) ? openGpu(device).catch(e => {
    if (requireGpu) throw e;
    console.warn("WebGPU could not start. Using the CPU for this session.", e);
    return undefined;
  }) : Promise.resolve(undefined);
  const internalName = externalStopped === undefined ? `dregg-warm-${crypto.randomUUID()}` : externalStopped;
  const internalChannel = externalStopped === undefined && shared && threads > 1 ? new BroadcastChannel(internalName) : undefined;
  let gpu: Gpu | undefined;
  const calls = (memory: () => WebAssembly.Memory): Calls => {
    const of = (name: keyof Calls) => (...a: never[]) => (gpu?.imports(memory) ?? NO_GPU)[name](...a);
    return { code_and_tree: of("code_and_tree"), multiply: of("multiply"), factor: of("factor"), grind: of("grind") };
  };
  const [instance, adapter] = await Promise.allSettled([
    shared ? withThreads(module, threads, calls, internalName) : single(module, calls).then(exports => ({ exports, close: () => {} })),
    opening,
  ]);
  try {
    if (adapter.status === "rejected") throw adapter.reason;
    gpu = adapter.value;
    if (instance.status === "rejected") throw instance.reason;
    const { exports, close } = instance.value;
    const session = new ManagedSession(c, threads, gpu, exports, close, internalChannel);
    try {
      (exports["ssq_prewarm"] as (() => void) | undefined)?.();
    } catch (e) {
      session.close();
      throw e;
    }
    return session;
  } catch (e) {
    internalChannel?.close();
    if (instance.status === "fulfilled") {
      instance.value.close();
      wipeExportsMemory(instance.value.exports);
    }
    gpu?.close();
    throw e;
  }
}

async function acquireWarm(c: Compiled, useGpu: boolean, stopped?: string, requireGpu = false, expectedGen = poolGeneration): Promise<ManagedSession> {
  const gen = expectedGen;
  if (gen !== poolGeneration) throw new SessionClosedError();
  const threads = c.shared ? cores() : 1;
  const key = `${threads}:${requireGpu ? "required" : useGpu ? "auto" : "cpu"}:${stopped ?? ""}`;
  const bucket = poolBucket(warmSessions, c.module);
  const list = bucket.get(key) ?? [];
  const live = list.filter(s => !s.dead);
  bucket.set(key, live);
  const idle = live.find(s => !s.busy);
  if (idle) return idle;

  const pendingBucket = poolBucket(inflightPrewarm, c.module);
  const inflight = pendingBucket.get(key);
  if (inflight) {
    const s = await inflight;
    if (gen !== poolGeneration) throw new SessionClosedError();
    if (!s.dead && !s.busy) return s;
  }

  const creating = makeSession(c, useGpu, stopped, requireGpu).then(s => {
    if (pendingBucket.get(key) === creating) pendingBucket.delete(key);
    if (gen !== poolGeneration) {
      s.close();
      throw new SessionClosedError();
    }
    const cur = (bucket.get(key) ?? []).filter(x => !x.dead);
    cur.push(s);
    bucket.set(key, cur);
    return s;
  }, err => {
    if (pendingBucket.get(key) === creating) pendingBucket.delete(key);
    throw err;
  });
  pendingBucket.set(key, creating);
  return creating;
}

/** Close and wipe every warm prover session (e.g. when the wallet locks). */
export function closeWarmSessions(): void {
  poolGeneration++;
  for (const bucket of warmSessions.values()) {
    for (const list of bucket.values()) {
      for (const s of list) s.close();
    }
  }
  warmSessions.clear();
  inflightPrewarm.clear();
}

/** Pre-compile, pre-instantiate, spawn worker threads, and warm circuit/opening caches ahead of user interaction. */
export async function prewarm(source: Built | Compiled, options?: RunOptions): Promise<WarmProverSession> {
  const gen = poolGeneration;
  const c = isBuilt(source) ? await compiled(source) : source;
  if (gen !== poolGeneration) throw new SessionClosedError();
  const threads = c.shared ? cores() : 1;
  return acquireWarm(c, wantsGpuFor(threads, options?.gpu), options?.stopped, options?.gpu === true, gen);
}

/** Call `f` with a warm prover session (or a single-use instance when `proves` is `false` or `options.warm === false`).
 *  A device failure aborts the job. The caller decides whether to start another. */
export async function run<T>(
  c: Compiled,
  stopped: string,
  f: (exports: WebAssembly.Exports, used: Used) => T | Promise<T>,
  proves = true,
  options?: RunOptions,
): Promise<T> {
  const threads = c.shared ? cores() : 1;
  const useGpu = proves && wantsGpuFor(threads, options?.gpu);
  const useWarm = proves && (options?.warm ?? true);

  if (useWarm) {
    const gen = poolGeneration;
    const session = await acquireWarm(c, useGpu, options?.stopped, options?.gpu === true, gen);
    try {
      return await session.run(stopped, f);
    } catch (e) {
      // Only auto-retry if a prior queued job trapped and closed `session` BEFORE `f` started
      // (and the pool itself was not locked). Never auto-retry an already-started callback.
      if (e instanceof SessionNotStartedError && gen === poolGeneration) {
        const fresh = await acquireWarm(c, useGpu, options?.stopped, options?.gpu === true, gen);
        return await fresh.run(stopped, f);
      }
      throw e;
    }
  }
  const session = await makeSession(c, useGpu, stopped, options?.gpu === true);
  try {
    return await session.run(stopped, f);
  } finally {
    session.close();
  }
}
