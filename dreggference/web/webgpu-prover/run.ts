// SPDX-License-Identifier: AGPL-3.0-or-later
// A prover's module with what the browser has: its cores, and its GPU. The proof is the same bytes with any of them. For a worker of a page.
import { type Gpu, GpuError, openGpu } from "./bridge.js";
import device from "./device.js?worker&url";
import { withThreads } from "./threads";

/** Where the two builds of a module are: for one thread, and for shared memory. A page fetches one of them. */
export type Built = { one: string; threads: string };
export type Compiled = { module: WebAssembly.Module; shared: boolean };

/** More threads than this wait for each other. */
const MOST = 8;
type Calls = ReturnType<Gpu["imports"]>;
const none = () => { throw new Error("There is no GPU here."); };
const NO_GPU: Calls = { code_and_tree: none, multiply: none, factor: none, grind: none };

/** Threads need shared memory, which a browser gives a page that is served apart from all others (`solana-squared front`). */
const cores = () => globalThis.crossOriginIsolated ? Math.min(navigator.hardwareConcurrency || 1, MOST) : 1;

/** Fetched and compiled at once; the browser keeps what it compiled with the file. */
async function compile(url: string): Promise<WebAssembly.Module> {
  const r = await fetch(url);
  if (!r.ok) throw new Error("The wallet's module did not load.");
  return WebAssembly.compileStreaming(r);
}
/** The one of the two that this page would run. */
export const urlOf = (b: Built) => cores() > 1 ? b.threads : b.one;
export const compiled = async (b: Built): Promise<Compiled> => ({ module: await compile(urlOf(b)), shared: cores() > 1 });

export type Used = { gpu: Gpu | undefined; threads: number };

const single = async (module: WebAssembly.Module, calls: (memory: () => WebAssembly.Memory) => Record<string, unknown>): Promise<WebAssembly.Exports> => {
  let x: WebAssembly.Exports | undefined;
  return x = (await WebAssembly.instantiate(module, { dregg_gpu: calls(() => x!["memory"] as WebAssembly.Memory) } as WebAssembly.Imports)).exports;
};

/** An instance on this thread alone, without the GPU. */
export const alone = async ({ module, shared }: Compiled): Promise<WebAssembly.Exports> =>
  shared ? (await withThreads(module, 1, () => NO_GPU, "")).exports : single(module, () => NO_GPU);

/** Call `f` with an instance made for it alone, which goes with its memory and its threads. Where the GPU fails, `f` is called again with an instance that has none.
 *  What makes no proof asks for no GPU. */
export async function run<T>({ module, shared }: Compiled, stopped: string, f: (exports: WebAssembly.Exports, used: Used) => T, proves = true): Promise<T> {
  // The device opens while the threads start. Its calls are made by `f`, when both are there.
  const opening = proves ? openGpu(device).catch(() => undefined) : Promise.resolve(undefined);
  const once = async (opened: Promise<Gpu | undefined>) => {
    const threads = shared ? cores() : 1;
    let gpu: Gpu | undefined;
    const calls = (memory: () => WebAssembly.Memory): Calls => {
      const of = (name: keyof Calls) => (...a: never[]) => (gpu?.imports(memory) ?? NO_GPU)[name](...a);
      return { code_and_tree: of("code_and_tree"), multiply: of("multiply"), factor: of("factor"), grind: of("grind") };
    };
    const [{ exports, close }, there] = await Promise.all([shared ? withThreads(module, threads, calls, stopped) : single(module, calls).then(exports => ({ exports, close: () => {} })), opened]);
    gpu = there;
    try { return there ? there.proving(() => f(exports, { gpu: there, threads })) : f(exports, { gpu: undefined, threads }); } finally { close(); }
  };
  try { return await once(opening); }
  catch (e) { if (!(e instanceof GpuError)) throw e; return await once(Promise.resolve(undefined)); }
  finally { (await opening)?.close(); }
}
