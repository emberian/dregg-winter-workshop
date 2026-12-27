// SPDX-License-Identifier: AGPL-3.0-or-later
// Approved jobs contain private witnesses. A dedicated worker can keep its WASM instance warm across jobs.
// The loader consumes the job buffer and returns a copy of the proof bytes.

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

/** Unsigned orders and authenticated return records use the on-demand spends module.
 * The supplied request uses the wallet JSON format, with decimal strings for amounts. */
export async function interchain<T>(run: Prove, request: Record<string, unknown>, blob: Uint8Array): Promise<T> {
  if (!request || typeof request !== "object" || Array.isArray(request)) throw new Error("Invalid interchain request.");
  const encoder = new TextEncoder(), json = encoder.encode(JSON.stringify(request));
  if (json.length > 0xffffffff) throw new Error("Interchain request too large.");
  const job = new Uint8Array(12 + json.length + blob.length);
  job.set(encoder.encode("SSQXC001"));
  new DataView(job.buffer).setUint32(8, json.length, true);
  job.set(json, 12);
  job.set(blob, 12 + json.length);
  return JSON.parse(new TextDecoder().decode(await run(job))) as T;
}

/** What a check begins with (`HeldCheck::TAG`). */
const CHECK = "SSQCHCK1";

/** How the job of a name begins (`oblivious_naming::job`), or its v2 ML-DSA-44 wrapper (`names-wasm`). */
const NAME = "DRGNJOB1";
const NAME_V2 = "DRGNV2J1";
/** And that of a move of a piece (`collection::MoveJob`). */
const PIECE = "DRGAJOB1";
/** Standard VC trade (`SSQVCJ01`) and scoped (`SSQVCJ02`) jobs. */
const VC_TRADE = "SSQVCJ01";
const VC_SCOPED = "SSQVCJ02";
const none = () => { throw new Error("There is no GPU here."); };
const NO_GPU = { dregg_gpu: { code_and_tree: none, multiply: none, factor: none, grind: none } };

/** Which module proves a job. */
export const moduleOf = <T>(job: Uint8Array, of: { spends: T; credentials?: T; names: T; pieces: T }): T => {
  const kind = new TextDecoder().decode(job.subarray(0, NAME.length));
  if (kind === NAME || kind === NAME_V2) return of.names;
  if (kind === PIECE) return of.pieces;
  if ((kind === VC_TRADE || kind === VC_SCOPED) && of.credentials !== undefined) return of.credentials;
  return of.spends;
};

/** The answer of an instance to `job`, which the caller wipes. */
export function answered(x: Exports, job: Uint8Array): Uint8Array {
  const p = x.ssq_alloc(job.length), n = job.length;
  new Uint8Array(x.memory.buffer, p, n).set(job);
  const at = new TextDecoder().decode(job.subarray(0, 8)) === CHECK ? x.ssq_check(p, n) : x.ssq_prove(p, n);
  const outPtr = Number(at >> 32n), outLen = Number(at & 0xffffffffn);
  // A copy, for no text is read out of shared memory.
  const view = new Uint8Array(x.memory.buffer, outPtr, outLen);
  const status = view[0], answer = view.slice(1);
  x.ssq_free?.(outPtr, outLen);
  if (status !== 0) throw new Error(new TextDecoder().decode(answer));
  return answer;
}

export const STOPPED = "The prover stopped. Nothing was proved.";

/** A prover that runs where it is called and holds the thread until it is done. Each module is compiled once. */
export function prover(
  spends: () => Promise<BufferSource>,
  names: () => Promise<BufferSource>,
  pieces: () => Promise<BufferSource>,
  warm = false,
  credentials?: () => Promise<BufferSource>,
): Prove {
  const modules = new Map<typeof spends, Promise<WebAssembly.Module>>();
  const instances = new Map<typeof spends, Promise<Exports>>();
  return async job => {
    try {
      const load = moduleOf(job, { spends, credentials: credentials ?? spends, names, pieces });
      const module = modules.get(load) ?? load().then(b => WebAssembly.compile(b));
      modules.set(load, module);
      let instance = instances.get(load);
      if (!instance) {
        instance = module.then(m => WebAssembly.instantiate(m, NO_GPU)).then(i => {
          const exports = i.exports as unknown as Exports;
          if (warm) exports.ssq_prewarm?.();
          return exports;
        }).catch(e => { modules.delete(load); instances.delete(load); throw e; });
        if (warm) instances.set(load, instance);
      }
      const x = await instance;
      try { return answered(x, job); }
      catch (e) {
        if (e instanceof WebAssembly.RuntimeError) { instances.delete(load); throw new Error(STOPPED); }
        throw e;
      }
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
