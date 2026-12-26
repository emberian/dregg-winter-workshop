// SPDX-License-Identifier: AGPL-3.0-or-later
// Threads for a prover's module that is built for shared memory (`wasm32-wasip1-threads`): the calls that Rust's standard library makes of WASI, which here are a clock,
// randomness, two variables and nothing else, and `wasi.thread-spawn` over workers that wait.
//
// A worker made by a thread that then blocks may not start until that thread yields, and a prover's thread blocks. So the workers are started before the first call into
// the module, and to spawn a thread is to claim one that waits, in a block of shared memory, and to wake it. The instance of a worker serves one thread after another, for
// `wasi_thread_start` sets the stack and the thread's own memory from its argument.

/** What a thread's worker is started with (`thread.worker.ts`). */
export type ThreadStart = { module: WebAssembly.Module; memory: WebAssembly.Memory; control: Int32Array<SharedArrayBuffer>; slot: number; env: string[]; stopped: string };

/** Of `control`: the next thread's number, and how often a worker went back to waiting. Then two words a worker: its state, and the argument of its thread. */
const NEXT = 0, IDLED = 1, SLOTS = 2;
const IDLE = 0, CLAIMED = 1, START = 2;
const state = (slot: number) => SLOTS + 2 * slot;

/** Pages of the module's memory at the start and at most, as `wallet-ext/module.sh` links it. */
// A flow admission can exceed 1 GiB during the prover FFT. Only 32 MiB is committed at startup.
const INITIAL = 512, MOST = 32_768;

/** The memory, of less than the module allows where the browser gives no more. */
function sharedMemory(): WebAssembly.Memory {
  for (let maximum = MOST; ; maximum /= 2)
    try { return new WebAssembly.Memory({ initial: INITIAL, maximum, shared: true }); } catch (e) { if (maximum <= 2_048) throw e; }
}

function spawn(control: Int32Array, arg: number): number {
  for (const end = performance.now() + 5_000; performance.now() < end;) {
    const idled = Atomics.load(control, IDLED);
    for (let at = SLOTS; at < control.length; at += 2) {
      if (Atomics.compareExchange(control, at, IDLE, CLAIMED) !== IDLE) continue;
      Atomics.store(control, at + 1, arg);
      Atomics.store(control, at, START);
      Atomics.notify(control, at);
      return Atomics.add(control, NEXT, 1) + 1;
    }
    Atomics.wait(control, IDLED, idled, 50);
  }
  return -6; // EAGAIN
}

/** The imports of an instance on `memory`. What is asked of files, sockets or anything else that is not here fails. */
export function imports(module: WebAssembly.Module, memory: WebAssembly.Memory, control: Int32Array, variables: string[], gpu: Record<string, unknown>): WebAssembly.Imports {
  const env = variables.map(v => new TextEncoder().encode(v + "\0"));
  let said = "";
  const view = () => new DataView(memory.buffer), at = (p: number, n: number) => new Uint8Array(memory.buffer, p, n);
  const wasi: Record<string, (...a: never[]) => unknown> = {
    random_get(p: number, n: number) {
      // `getRandomValues` fills no shared memory.
      for (let done = 0; done < n; done += 65_536) { const part = crypto.getRandomValues(new Uint8Array(Math.min(65_536, n - done))); at(p + done, part.length).set(part); }
      return 0;
    },
    environ_sizes_get(count: number, size: number) { const v = view(); v.setUint32(count, env.length, true); v.setUint32(size, env.reduce((n, e) => n + e.length, 0), true); return 0; },
    environ_get(list: number, text: number) { const v = view(); env.forEach((e, i) => { v.setUint32(list + 4 * i, text, true); at(text, e.length).set(e); text += e.length; }); return 0; },
    // One origin for all threads, which compare what they read.
    clock_time_get(id: number, _: bigint, p: number) { view().setBigUint64(p, BigInt(Math.round((id === 0 ? Date.now() : performance.timeOrigin + performance.now()) * 1e6)), true); return 0; },
    // Why a prover stopped is said on standard error, in pieces of a line.
    fd_write(fd: number, parts: number, count: number, written: number) {
      if (fd !== 1 && fd !== 2) return 8;
      const v = view(); let n = 0;
      for (let i = 0; i < count; i++) { const [p, l] = [v.getUint32(parts + 8 * i, true), v.getUint32(parts + 8 * i + 4, true)]; said += new TextDecoder().decode(at(p, l).slice()); n += l; }
      const lines = said.split("\n");
      said = lines.pop()!;
      for (const l of lines) console.debug(l);
      v.setUint32(written, n, true);
      return 0;
    },
    sched_yield: () => 0,
    proc_exit(code: number) { throw new WebAssembly.RuntimeError(`The module ended with code ${code}.`); },
  };
  for (const { module: from, name } of WebAssembly.Module.imports(module)) if (from === "wasi_snapshot_preview1") wasi[name] ??= () => 8; // EBADF
  return { env: { memory }, wasi: { "thread-spawn": (arg: number) => spawn(control, arg) }, wasi_snapshot_preview1: wasi, dregg_gpu: gpu } as WebAssembly.Imports;
}

const none = () => { throw new Error("The GPU is the first thread's."); };

/** A worker's part: threads of the module, one after another, until it is stopped from outside. */
export async function serveThreads(s: ThreadStart): Promise<void> {
  const gpu = { code_and_tree: none, multiply: none, factor: none, grind: none }, { control } = s, at = state(s.slot);
  const run = (await WebAssembly.instantiate(s.module, imports(s.module, s.memory, control, s.env, gpu))).exports["wasi_thread_start"] as (id: number, arg: number) => void;
  self.postMessage("ready");
  for (;;) {
    Atomics.wait(control, at, IDLE);
    if (Atomics.load(control, at) !== START) continue;
    // Who waits for this thread would wait for ever, and hears nothing. So the page is told, and ends all of them.
    try { run(s.slot + 1, Atomics.load(control, at + 1)); } catch (e) { new BroadcastChannel(s.stopped).postMessage(String(e)); return; }
    Atomics.store(control, at, IDLE);
    Atomics.add(control, IDLED, 1);
    Atomics.notify(control, IDLED);
  }
}

/** An instance of `module` that has `threads` threads, the caller's one of them. `gpu` answers its calls of the GPU, `stopped` names the channel that is told when a thread
 *  of it stops, and `more` are variables beside the number of threads. `close` ends the others. */
export async function withThreads(
  module: WebAssembly.Module,
  threads: number,
  gpu: (memory: () => WebAssembly.Memory) => Record<string, unknown>,
  stopped: string,
  more: string[] = [],
  workerUrl?: string | URL,
) {
  const env = [`DSIG_THREADS=${threads}`, "RUST_MIN_STACK=1048576", ...more], memory = sharedMemory(), control = new Int32Array(new SharedArrayBuffer(4 * (SLOTS + 2 * (threads - 1)))), workers: Worker[] = [];
  const close = () => { for (const w of workers) w.terminate(); };
  try {
    const started = Array.from({ length: threads - 1 }, (_, slot) => new Promise<void>((resolve, reject) => {
      // Vite builds a worker only where `new Worker(new URL(…, import.meta.url))` is written out. Under `??` it ships the source file as it is, and no thread starts.
      const w = workerUrl === undefined ? new Worker(new URL("./thread.worker.ts", import.meta.url), { type: "module" }) : new Worker(workerUrl, { type: "module" });
      workers.push(w);
      w.onmessage = () => resolve();
      w.onerror = () => reject(new Error("A thread of the prover did not start."));
      w.postMessage({ module, memory, control, slot, env, stopped } satisfies ThreadStart);
    }));
    const [instance] = await Promise.all([WebAssembly.instantiate(module, imports(module, memory, control, env, gpu(() => memory))), ...started]);
    (instance.exports["_initialize"] as (() => void) | undefined)?.();
    return { exports: { ...instance.exports, memory } as WebAssembly.Exports, close };
  } catch (e) { close(); throw e; }
}
