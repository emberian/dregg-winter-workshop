// SPDX-License-Identifier: AGPL-3.0-or-later
// The provers: of spends of shielded notes, of what a credential shows and of notes that are held (`prover-wasm`), of names (`names-wasm`) and of moves of the studio's pieces
// (`art-wasm`). Each is a module apart, loaded when the user has approved something to prove and never before. A job has the spend key or a credential. The modules import four calls
// of a GPU, which take numbers and give numbers, and those built for threads the clock and the randomness of Rust's standard library. So none can send a job anywhere, and each job
// gets an instance of its own, which goes with all its memory when the proof is made.
//
// Here is the prover that runs on the one thread where it is called and has no GPU: the extension's. A page's has the browser's cores and GPU (`webgpu-prover/run.ts`).

export type Exports = {
  memory: WebAssembly.Memory;
  ssq_alloc(n: number): number;
  ssq_free?(p: number, n: number): void;
  ssq_prove(p: number, n: number): bigint;
  ssq_check(p: number, n: number): bigint;
  ssq_gpu(): void;
  ssq_prewarm?(): void;
};

/** Prove `job` and wipe it: what a receiver takes. For something to check, of which nothing is secret, no bytes when it holds. */
export type Prove = (job: Uint8Array) => Promise<Uint8Array>;

/** What a check begins with (`HeldCheck::TAG`). */
const CHECK = "SSQCHCK1";

/** How the job of a name begins (`oblivious_naming::job`). */
const NAME = "DRGNJOB1";
/** And that of a move of a piece (`collection::MoveJob`). */
const PIECE = "DRGAJOB1";
const none = () => { throw new Error("There is no GPU here."); };
const NO_GPU = { dregg_gpu: { code_and_tree: none, multiply: none, factor: none, grind: none } };

/** Which module proves a job. */
export const moduleOf = <T>(job: Uint8Array, of: { spends: T; names: T; pieces: T }): T => {
  const kind = new TextDecoder().decode(job.subarray(0, NAME.length));
  return kind === NAME ? of.names : kind === PIECE ? of.pieces : of.spends;
};

/** The answer of an instance to `job`, which the caller wipes. */
export function answered(x: Exports, job: Uint8Array): Uint8Array {
  const p = x.ssq_alloc(job.length), n = job.length;
  new Uint8Array(x.memory.buffer, p, n).set(job);
  const at = new TextDecoder().decode(job.subarray(0, 8)) === CHECK ? x.ssq_check(p, n) : x.ssq_prove(p, n);
  const outPtr = Number(at >> 32n), outLen = Number(at & 0xffffffffn);
  // A copy, for no text is read out of shared memory.
  const answer = new Uint8Array(x.memory.buffer, outPtr, outLen).slice();
  x.ssq_free?.(outPtr, outLen);
  if (answer[0] !== 0) throw new Error(new TextDecoder().decode(answer.subarray(1)));
  return answer.slice(1);
}

export const STOPPED = "The prover stopped. Nothing was proved.";

/** A prover that runs where it is called and holds the thread until it is done. Each of the three gets a module, once. */
export function prover(spends: () => Promise<BufferSource>, names: () => Promise<BufferSource>, pieces: () => Promise<BufferSource>): Prove {
  const modules = new Map<typeof spends, Promise<WebAssembly.Module>>();
  return async job => {
    try {
      const load = moduleOf(job, { spends, names, pieces });
      const module = modules.get(load) ?? load().then(b => WebAssembly.compile(b));
      modules.set(load, module);
      const x = (await WebAssembly.instantiate(await module.catch(e => { modules.delete(load); throw e; }), NO_GPU)).exports as unknown as Exports;
      try { return answered(x, job); } catch (e) { throw e instanceof WebAssembly.RuntimeError ? new Error(STOPPED) : e; }
    } finally { job.fill(0); }
  };
}

/** Bytes from one of our own addresses. */
export async function fetched(url: string | URL): Promise<ArrayBuffer> {
  const r = await fetch(url);
  if (!r.ok) throw new Error("The wallet's module did not load.");
  return r.arrayBuffer();
}

/** What a worker of `inWorker` is sent. `stopped` names a channel: a thread of the prover that stops says so there, for whoever waits for it can say nothing. */
export type ToProver = { job: Uint8Array; stopped: string };

/** A prover in a worker, so that a page stays alive. `make` starts one whose script is `serveProver(…)`. */
export const inWorker = (make: () => Worker): Prove => job => new Promise((resolve, reject) => {
  const worker = make(), stopped = crypto.randomUUID(), told = new BroadcastChannel(stopped), done = () => { worker.terminate(); told.close(); };
  worker.onmessage = ({ data }: MessageEvent<{ proof?: Uint8Array; error?: string }>) => { done(); if (data.proof) resolve(data.proof); else reject(new Error(data.error)); };
  worker.onerror = () => { done(); reject(new Error("The prover did not start.")); };
  told.onmessage = () => { done(); reject(new Error(STOPPED)); };
  // The buffer moves: none is left here.
  worker.postMessage({ job, stopped } satisfies ToProver, [job.buffer as ArrayBuffer]);
});

/** What the worker of `inWorker` does. */
export function serveProver(prove: (job: Uint8Array, stopped: string) => Promise<Uint8Array>): void {
  self.onmessage = ({ data }: MessageEvent<ToProver>) => {
    prove(data.job, data.stopped).then(proof => self.postMessage({ proof }), e => self.postMessage({ error: e instanceof Error ? e.message : String(e) }));
  };
}
