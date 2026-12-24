// SPDX-License-Identifier: AGPL-3.0-or-later
// The provers: of spends of shielded notes, of what a credential shows and of notes that are held (`prover-wasm`), of names (`names-wasm`) and of moves of the studio's pieces
// (`art-wasm`). Each is a module apart, loaded when the user has approved something to prove and never before. A job has the spend key or a credential. The modules import nothing,
// but for the last, which can call a GPU and is given none here. So none can send it anywhere, and each job gets an instance of its own, which goes with all its memory when the proof is made.

type Exports = { memory: WebAssembly.Memory; ssq_alloc(n: number): number; ssq_prove(p: number, n: number): bigint; ssq_check(p: number, n: number): bigint };

/** Prove `job` and wipe it: what a receiver takes. For something to check, of which nothing is secret, no bytes when it holds. */
export type Prove = (job: Uint8Array) => Promise<Uint8Array>;

/** What a check begins with (`HeldCheck::TAG`). */
const CHECK = "SSQCHCK1";

/** How the job of a name begins (`oblivious_naming::job`). */
const NAME = "DRGNJOB1";
/** And that of a move of a piece (`collection::MoveJob`). */
const PIECE = "DRGAJOB1";
const none = () => { throw new Error("There is no GPU here."); };
/** For a module that can call the GPU, where it is not to. */
export const NO_GPU = { dregg_gpu: { code_and_tree: none, multiply: none, factor: none, grind: none } };

/** A prover that runs where it is called and holds the thread until it is done. Each of the three gets a module, once. */
export function prover(spends: () => Promise<BufferSource>, names: () => Promise<BufferSource>, pieces: () => Promise<BufferSource>): Prove {
  const modules = new Map<typeof spends, Promise<WebAssembly.Module>>();
  return async job => {
    try {
      const kind = new TextDecoder().decode(job.subarray(0, NAME.length)), load = kind === NAME ? names : kind === PIECE ? pieces : spends;
      const module = modules.get(load) ?? load().then(b => WebAssembly.compile(b));
      modules.set(load, module);
      const x = (await WebAssembly.instantiate(await module.catch(e => { modules.delete(load); throw e; }), NO_GPU)).exports as unknown as Exports;
      const p = x.ssq_alloc(job.length);
      new Uint8Array(x.memory.buffer, p, job.length).set(job);
      const n = job.length, checks = new TextDecoder().decode(job.subarray(0, 8)) === CHECK;
      job.fill(0);
      let at: bigint;
      try { at = checks ? x.ssq_check(p, n) : x.ssq_prove(p, n); } catch { throw new Error("The prover stopped. Nothing was proved."); }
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
  worker.onmessage = ({ data }: MessageEvent<{ proof?: Uint8Array; error?: string }>) => { done(); if (data.proof) resolve(data.proof); else reject(new Error(data.error)); };
  worker.onerror = () => { done(); reject(new Error("The prover did not start.")); };
  // The buffer moves: none is left here.
  worker.postMessage(job, [job.buffer as ArrayBuffer]);
});

/** What the worker of `inWorker` does. */
export function serveProver(prove: Prove): void {
  self.onmessage = ({ data }: MessageEvent<Uint8Array>) => {
    prove(data).then(proof => self.postMessage({ proof }), e => self.postMessage({ error: e instanceof Error ? e.message : String(e) }));
  };
}
