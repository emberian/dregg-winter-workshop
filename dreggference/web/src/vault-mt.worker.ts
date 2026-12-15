// The multi-threaded vault: owns the `wasm32-wasip1-threads` module, its shared memory, and the
// pool of prover threads. Calls arrive as packed requests and run one at a time on this worker,
// which is the module's main thread; it may block (joins, futex waits), which a page cannot.

import { type VaultFamily, callVault, simd128Active, type VaultExports } from "./vault-abi";
import { CTRL, type ThreadHostInit, controlInts, importedMemoryLimits, wasiImports } from "./wasi-threads";

export type VaultWorkerRequest =
  | { type: "init"; wasmUrl: string; threads: number; workers: number }
  | { type: "call"; id: number; name: string; family: VaultFamily; request: Uint8Array }
  | { type: "stats"; id: number };

export interface VaultWorkerStats {
  /** Linear memory reserved so far; it only grows, so this is the module's peak. */
  memoryBytes: number;
  /** Most prover threads alive at once since the pool started. */
  threadHighWater: number;
}

export type VaultWorkerResponse =
  | { type: "ready"; simd128: boolean; threads: number; workers: number }
  | { type: "failed"; message: string }
  | { type: "result"; id: number; ok: true; output: Uint8Array }
  | { type: "result"; id: number; ok: false; message: string }
  | ({ type: "stats"; id: number } & VaultWorkerStats);

const scope = self as unknown as {
  onmessage: ((event: MessageEvent<VaultWorkerRequest>) => void) | null;
  postMessage(message: VaultWorkerResponse, transfer?: Transferable[]): void;
};

let exports: VaultExports | undefined;
let host: ThreadHostInit | undefined;

function message(error: unknown): string {
  return error instanceof Error ? error.message : String(error);
}

async function startThread(init: ThreadHostInit, slot: number): Promise<void> {
  const worker = new Worker(new URL("./vault-thread.worker.ts", import.meta.url), {
    type: "module", name: `dreggfi-vault-thread-${slot + 1}`,
  });
  await new Promise<void>((resolve, reject) => {
    worker.onmessage = (event: MessageEvent<{ ready: boolean; message?: string }>) => {
      worker.onmessage = null;
      worker.onerror = null;
      if (event.data.ready) resolve();
      else reject(new Error(event.data.message ?? `Prover thread ${slot + 1} failed to start.`));
    };
    worker.onerror = (event) => reject(new Error(event.message || `Prover thread ${slot + 1} failed to load.`));
    worker.postMessage({ ...init, slot });
  });
}

async function init(wasmUrl: string, threads: number, workers: number): Promise<VaultWorkerResponse> {
  const response = await fetch(wasmUrl, { credentials: "omit", cache: "no-cache" });
  if (!response.ok) throw new Error(`Could not load the threaded browser vault (HTTP ${response.status}).`);
  const bytes = new Uint8Array(await response.arrayBuffer());
  const limits = importedMemoryLimits(bytes);
  const module = await WebAssembly.compile(bytes);
  const memory = new WebAssembly.Memory({ initial: limits.initial, maximum: limits.maximum, shared: true });
  const control = new Int32Array(new SharedArrayBuffer(controlInts(workers) * 4));
  // `DSIG_THREADS`: threads per parallel stage, this one included. `RUST_MIN_STACK`: the 1 MiB
  // the single-threaded build runs the same closures on; wasm has no guard page to catch more.
  const env = [`DSIG_THREADS=${threads}`, "RUST_MIN_STACK=1048576"];
  const threadHost: ThreadHostInit = { module, memory, control, workers, env };
  await Promise.all(Array.from({ length: workers }, (_, slot) => startThread(threadHost, slot)));
  const instance = await WebAssembly.instantiate(module, wasiImports(threadHost, "main"));
  const loaded = instance.exports as VaultExports;
  if (!(loaded.memory instanceof WebAssembly.Memory)) throw new Error("The threaded vault exports no memory.");
  exports = loaded;
  host = threadHost;
  return { type: "ready", simd128: simd128Active(loaded), threads, workers };
}

function stats(): VaultWorkerStats {
  return {
    memoryBytes: host?.memory.buffer.byteLength ?? 0,
    threadHighWater: host ? Atomics.load(host.control, CTRL.HIGH_WATER) : 0,
  };
}

scope.onmessage = (event) => {
  const request = event.data;
  if (request.type === "init") {
    init(request.wasmUrl, request.threads, request.workers).then(
      (ready) => scope.postMessage(ready),
      (error: unknown) => scope.postMessage({ type: "failed", message: message(error) }),
    );
    return;
  }
  if (request.type === "stats") {
    scope.postMessage({ type: "stats", id: request.id, ...stats() });
    return;
  }
  try {
    if (!exports || !host) throw new Error("The threaded vault is not initialized.");
    if (Atomics.load(host.control, CTRL.POISONED) !== 0) {
      throw new Error("A prover thread crashed; reload the page to restart the vault.");
    }
    const output = callVault(exports, request.name, request.request, request.family);
    scope.postMessage({ type: "result", id: request.id, ok: true, output }, [output.buffer]);
  } catch (error) {
    request.request.fill(0);
    scope.postMessage({ type: "result", id: request.id, ok: false, message: message(error) });
  }
};

