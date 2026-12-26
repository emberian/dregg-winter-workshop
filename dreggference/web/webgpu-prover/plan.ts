// SPDX-License-Identifier: AGPL-3.0-or-later
// What a proof in this browser runs on. The page says it before there is a proof, and `run.ts` goes by it.

/** More threads than this wait for each other. */
const MOST = 8;

/** Threads need shared memory, which a browser gives a page that is served apart from all others (`solana-squared front`). */
export const cores = (): number => globalThis.crossOriginIsolated ? Math.min(navigator.hardwareConcurrency || 1, MOST) : 1;

/** Whether `threads` threads are helped by the GPU. From four on they are done sooner than a round trip to it, by about 20 ms a proof. */
export const wantsGpuFor = (threads: number, policy: "auto" | boolean = "auto"): boolean => policy === "auto" ? threads <= 2 : policy;

/** What a proof ran on, and for how long: threads of the processor, and the GPU's name where it did any of the work. */
export type Ran = { ms: number; threads: number; gpu: string | null };

/** What the worker of the page's wallet says of its prover: that it begins, and what a proof ran on. A proof that failed ran on nothing. */
export type Proving = { proving: true } | { proving: false; ran: Ran | null };

/** What the next one would run on. A GPU that is there may still fail, and then the proof is made without it. */
export const planned = (): { threads: number; gpu: boolean } => {
  const threads = cores();
  return { threads, gpu: wantsGpuFor(threads) && "gpu" in navigator };
};
