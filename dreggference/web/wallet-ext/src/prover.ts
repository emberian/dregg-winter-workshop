// SPDX-License-Identifier: AGPL-3.0-or-later
// The prover of spends of shielded notes (`prover-wasm`). It is a module apart, loaded when the user has approved a spend and never
// before. A job has the spend key. The module imports nothing and so can send it nowhere, and each job gets an instance of its own,
// which goes with all its memory when the proof is made.

type Exports = { memory: WebAssembly.Memory; ssq_alloc(n: number): number; ssq_prove(p: number, n: number): bigint };

/** Prove `job` and wipe it: the spend, as a receiver takes it. */
export type Prove = (job: Uint8Array) => Promise<Uint8Array>;

/** A prover that runs where it is called and holds the thread until it is done. `load` gets the module, once. */
export function prover(load: () => Promise<BufferSource>): Prove {
  let module: Promise<WebAssembly.Module> | undefined;
  return async job => {
    try {
      module ??= load().then(b => WebAssembly.compile(b));
      const x = (await WebAssembly.instantiate(await module.catch(e => { module = undefined; throw e; }), {})).exports as unknown as Exports;
      const p = x.ssq_alloc(job.length);
      new Uint8Array(x.memory.buffer, p, job.length).set(job);
      const n = job.length;
      job.fill(0);
      let at: bigint;
      try { at = x.ssq_prove(p, n); } catch { throw new Error("The prover stopped. Nothing was spent."); }
      const answer = new Uint8Array(x.memory.buffer, Number(at >> 32n), Number(at & 0xffffffffn));
      if (answer[0] !== 0) throw new Error(new TextDecoder().decode(answer.subarray(1)));
      return answer.slice(1);
    } finally { job.fill(0); }
  };
}

/** Bytes from one of our own addresses. */
export async function fetched(url: string | URL): Promise<ArrayBuffer> {
  const r = await fetch(url);
  if (!r.ok) throw new Error("The wallet's module did not load.");
  return r.arrayBuffer();
}

/** A prover in a worker, so that a page stays alive. `make` starts one whose script is `serveProver(…)`. */
export const inWorker = (make: () => Worker): Prove => job => new Promise((resolve, reject) => {
  const worker = make(), done = () => worker.terminate();
  worker.onmessage = ({ data }: MessageEvent<{ spend?: Uint8Array; error?: string }>) => { done(); if (data.spend) resolve(data.spend); else reject(new Error(data.error)); };
  worker.onerror = () => { done(); reject(new Error("The prover did not start.")); };
  // The buffer moves: none is left here.
  worker.postMessage(job, [job.buffer as ArrayBuffer]);
});

/** What the worker of `inWorker` does. */
export function serveProver(prove: Prove): void {
  self.onmessage = ({ data }: MessageEvent<Uint8Array>) => {
    prove(data).then(spend => self.postMessage({ spend }), e => self.postMessage({ error: e instanceof Error ? e.message : String(e) }));
  };
}
