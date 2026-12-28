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

export type ProverKind = "spends" | "credentials" | "names" | "pieces" | "escape";

/** Prove `job` and wipe it: what a receiver takes. For something to check, of which nothing is secret, no bytes when it holds. */
export type Prove = ((job: Uint8Array) => Promise<Uint8Array>) & {
  prewarm?(kind?: ProverKind): Promise<void>;
  close?(): void | Promise<void>;
};

/** A persistent warm prover with idle prewarming and explicit teardown (e.g. on wallet lock). */
export type WarmProve = ((job: Uint8Array) => Promise<Uint8Array>) & {
  prewarm(kind?: ProverKind): Promise<void>;
  close(): Promise<void>;
};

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
/** And that of a move of a piece (`collection::MoveJob`), or framed with its pinned word circuit (`DRGAJBW1`). */
const PIECE = "DRGAJOB1";
const PIECE_BOUND = "DRGAJBW1";
/** Standard VC trade (`SSQVCJ01`) and scoped (`SSQVCJ02`) jobs. */
const VC_TRADE = "SSQVCJ01";
const VC_SCOPED = "SSQVCJ02";
/** Frozen-vault private-note escape jobs (`SSQESCN1`). */
const ESCAPE_NOTE = "SSQESCN1";
const none = () => { throw new Error("There is no GPU here."); };
const NO_GPU = { dregg_gpu: { code_and_tree: none, multiply: none, factor: none, grind: none } };

/** Which module proves a job. */
export const moduleOf = <T>(job: Uint8Array, of: { spends: T; credentials?: T; names: T; pieces: T; escape?: T }): T => {
  const kind = new TextDecoder().decode(job.subarray(0, NAME.length));
  if (kind === NAME || kind === NAME_V2) return of.names;
  if (kind === PIECE || kind === PIECE_BOUND) return of.pieces;
  if ((kind === ESCAPE_NOTE || kind === "SSQESCD1") && of.escape !== undefined) return of.escape;
  if ((kind === VC_TRADE || kind === VC_SCOPED) && of.credentials !== undefined) return of.credentials;
  return of.spends;
};

/** Move jobs carry the signing witness. Read only the two fixed public files.
 * The wallet module checks a compiled pin over their lengths and contents. */
export function isMoveJob(job: Uint8Array): boolean {
  return new TextDecoder().decode(job.subarray(0, PIECE.length)) === PIECE;
}

export async function frameMove(job: Uint8Array, circuit = "move.words.slbc", order = "move.words.slrn"): Promise<Uint8Array> {
  if (!isMoveJob(job)) throw new Error("This is not a move job.");
  const [key, schedule] = await Promise.all([fetched(circuit), fetched(order)]);
  const parts = [job, new Uint8Array(key), new Uint8Array(schedule)];
  const size = parts.reduce((n, part) => n + 4 + part.length, PIECE_BOUND.length);
  if (size > 0xffffffff) throw new Error("The move job is too large.");
  const input = new Uint8Array(size);
  const lengths = new DataView(input.buffer);
  input.set(new TextEncoder().encode(PIECE_BOUND));
  let at = PIECE_BOUND.length;
  for (const part of parts) {
    lengths.setUint32(at, part.length, true);
    input.set(part, at + 4);
    at += 4 + part.length;
  }
  return input;
}

/** Both page workers receive a raw move from the wallet. Attach the public
 * circuit before dispatch, then clear both copies of the private witness. */
export async function withProvingInput<T>(
  job: Uint8Array, words: readonly [string, string], use: (input: Uint8Array) => Promise<T>,
): Promise<T> {
  let input = job;
  try {
    if (isMoveJob(job)) input = await frameMove(job, ...words);
    return await use(input);
  } catch (e) {
    throw e instanceof WebAssembly.RuntimeError ? new Error(STOPPED) : e;
  } finally {
    if (input !== job && input.byteLength) input.fill(0);
    if (job.byteLength) job.fill(0);
  }
}

/** Zero a WebAssembly instance's linear memory before dropping it (e.g. after a `panic = "abort"` trap or wallet lock). */
export function wipeMemory(memory: WebAssembly.Memory | undefined): void {
  if (!memory) return;
  try { new Uint8Array(memory.buffer).fill(0); } catch {}
}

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

/** A cancelable FIFO promise queue with generation fencing: `close()` invalidates the queue synchronously,
 *  running every queued item's `onAbort` callback (e.g. wiping pending witness buffers) and resetting the chain
 *  so the next generation never stalls behind a hung pre-lock operation. */
function makeQueue() {
  let generation = 0;
  let tail: Promise<void> = Promise.resolve();
  const waiters = new Set<() => void>();
  return {
    get generation() { return generation; },
    enqueue<T>(gen: number, f: () => Promise<T>, onAbort?: () => void): Promise<T> {
      return new Promise<T>((resolve, reject) => {
        let settled = false;
        const abort = () => {
          if (settled) return;
          settled = true;
          waiters.delete(abort);
          onAbort?.();
          reject(new Error(STOPPED));
        };
        if (gen !== generation) { abort(); return; }
        waiters.add(abort);
        const prev = tail;
        let release!: () => void;
        tail = new Promise<void>(r => { release = r; });
        void prev.then(async () => {
          try {
            if (settled || gen !== generation) { abort(); return; }
            const v = await f();
            if (!settled) { settled = true; waiters.delete(abort); resolve(v); }
          } catch (e) {
            if (!settled) { settled = true; waiters.delete(abort); reject(e); }
          } finally { release(); }
        });
      });
    },
    invalidate(beforeAbort?: () => void): void {
      generation++;
      tail = Promise.resolve();
      beforeAbort?.();
      for (const abort of [...waiters]) abort();
    },
  };
}

/** A prover that runs where it is called and holds the thread until it is done. Each module is compiled once; when `warm` is true (default), instances stay warm across jobs, calls are serialized, and linear memory is zeroed on trap or `close()`. */
export function prover(
  spends: () => Promise<BufferSource>,
  names: () => Promise<BufferSource>,
  pieces: () => Promise<BufferSource>,
  warm = true,
  credentials?: () => Promise<BufferSource>,
  escape?: () => Promise<BufferSource>,
): WarmProve {
  type Loader = () => Promise<BufferSource>;
  const loaders: Record<ProverKind, Loader> = { spends, credentials: credentials ?? spends, names, pieces, escape: escape ?? (() => Promise.reject(new Error("The way out of a frozen vault is on the site, at Frozen exit."))) };
  const modules = new Map<Loader, Promise<WebAssembly.Module>>();
  const instances = new Map<Loader, Exports>();
  const queue = makeQueue();

  const acquire = async (load: Loader, gen: number): Promise<Exports> => {
    const cached = warm ? instances.get(load) : undefined;
    if (cached) return cached;
    let mod = modules.get(load);
    if (!mod) {
      const pending = load().then(b => WebAssembly.compile(b));
      mod = pending.catch(e => {
        if (modules.get(load) === mod) modules.delete(load);
        throw e;
      });
      modules.set(load, mod);
    }
    const inst = await mod.then(m => WebAssembly.instantiate(m, NO_GPU));
    const exports = inst.exports as unknown as Exports;
    if (gen !== queue.generation) {
      wipeMemory(exports.memory);
      throw new Error(STOPPED);
    }
    if (warm) {
      try { exports.ssq_prewarm?.(); }
      catch (e) {
        wipeMemory(exports.memory);
        throw e instanceof WebAssembly.RuntimeError ? new Error(STOPPED) : e;
      }
      if (gen !== queue.generation) {
        wipeMemory(exports.memory);
        throw new Error(STOPPED);
      }
      instances.set(load, exports);
    }
    return exports;
  };

  const run = ((job: Uint8Array): Promise<Uint8Array> => {
    const gen = queue.generation;
    let input = job;
    const wipeJob = () => {
      if (input !== job) input.fill(0);
      if (job.byteLength) job.fill(0);
    };
    return queue.enqueue(gen, async () => {
      if (isMoveJob(job)) input = await frameMove(job);
      if (gen !== queue.generation) { wipeJob(); throw new Error(STOPPED); }
      const load = moduleOf(input, loaders);
      const x = await acquire(load, gen);
      // Re-check after awaiting `acquire` (even a cached hit yields a microtask) so `answered` never runs on wiped memory.
      if (gen !== queue.generation || (warm && instances.get(load) !== x)) {
        if (!warm) wipeMemory(x.memory);
        throw new Error(STOPPED);
      }
      try { return answered(x, input); }
      catch (e) {
        if (e instanceof WebAssembly.RuntimeError) {
          if (instances.get(load) === x) instances.delete(load);
          wipeMemory(x.memory);
          throw new Error(STOPPED);
        }
        throw e;
      } finally {
        if (!warm) wipeMemory(x.memory);
      }
    }, wipeJob).finally(wipeJob);
  }) as WarmProve;

  run.prewarm = (kind: ProverKind = "spends"): Promise<void> => {
    const gen = queue.generation;
    return queue.enqueue(gen, async () => {
      await acquire(loaders[kind], gen);
    });
  };

  run.close = async (): Promise<void> => {
    queue.invalidate(() => {
      modules.clear();
      for (const [k, x] of instances) {
        instances.delete(k);
        wipeMemory(x.memory);
      }
    });
  };

  return run;
}

/** Bytes from one of our own addresses. */
export async function fetched(url: string | URL): Promise<ArrayBuffer> {
  const r = await fetch(url);
  if (!r.ok) throw new Error("The wallet's module did not load.");
  return r.arrayBuffer();
}

/** Transfer only the approved bytes. Transferring a view's whole buffer would
 *  also send and detach adjacent data. A failed post still owns its copy and wipes it. */
export function postJob(job: Uint8Array, send: (payload: Uint8Array<ArrayBuffer>) => void): void {
  const whole = job.buffer instanceof ArrayBuffer && job.byteOffset === 0 && job.byteLength === job.buffer.byteLength;
  const payload = whole ? job as Uint8Array<ArrayBuffer> : new Uint8Array(job);
  if (!whole) job.fill(0);
  try { send(payload); }
  catch (e) {
    if (payload.byteLength) payload.fill(0);
    throw e;
  }
}

/** What a worker of `inWorker` is sent. `stopped` names a channel: a thread of the prover that stops says so there, for whoever waits for it can say nothing. */
export type ToProver =
  | { id?: number; job: Uint8Array; stopped: string }
  | { id?: number; prewarm: ProverKind; stopped: string };

/** What a worker of `serveProver` sends back. */
export type FromProver = { id?: number; proof?: Uint8Array; ready?: true; error?: string; fatal?: boolean };

/** A persistent warm prover in a dedicated worker, so that a page stays alive and avoids cold WASM/thread startup on every click.
 *  Serializes jobs, supports idle `prewarm()`, respawns only on fatal crash/`RuntimeError`, and terminates cleanly on `close()` (e.g. wallet lock). */
export function inWorker(make: () => Worker): WarmProve {
  let worker: Worker | undefined;
  let told: BroadcastChannel | undefined;
  let stoppedName = "";
  let nextId = 0;
  let active: { id: number; worker: Worker; resolve: (msg: FromProver) => void; reject: (e: Error) => void } | undefined;
  const queue = makeQueue();

  const resetWorker = (reason: string, expected?: Worker) => {
    if (expected !== undefined && worker !== expected) return;
    const w = worker, t = told, cur = active;
    worker = undefined;
    told = undefined;
    stoppedName = "";
    active = undefined;
    w?.terminate();
    t?.close();
    cur?.reject(new Error(reason));
  };

  const ensureWorker = (): Worker => {
    if (worker) return worker;
    const w = make(), stopped = crypto.randomUUID(), channel = new BroadcastChannel(stopped);
    worker = w;
    stoppedName = stopped;
    told = channel;
    w.onmessage = ({ data }: MessageEvent<FromProver>) => {
      if (worker !== w || !active || active.worker !== w || (data.id !== undefined && data.id !== active.id)) return;
      const cur = active;
      active = undefined;
      cur.resolve(data);
    };
    w.onerror = () => resetWorker("The prover did not start.", w);
    w.onmessageerror = () => resetWorker(STOPPED, w);
    channel.onmessage = () => resetWorker(STOPPED, w);
    return w;
  };

  const exchange = (gen: number, post: (w: Worker, id: number, stopped: string) => void, onAbort?: () => void): Promise<FromProver> =>
    queue.enqueue(gen, async () => {
      let w!: Worker;
      const data = await new Promise<FromProver>((resolve, reject) => {
        if (gen !== queue.generation) { reject(new Error(STOPPED)); return; }
        w = ensureWorker();
        const id = ++nextId;
        active = { id, worker: w, resolve, reject };
        try { post(w, id, stoppedName); }
        catch (e) {
          // Leave `active` intact until `resetWorker` rejects it so a synchronous `postMessage` failure never hangs.
          resetWorker(e instanceof Error ? e.message : String(e), w);
        }
      });
      // Handle fatal worker replies BEFORE `enqueue` releases `tail` so no queued job can post to the dead worker.
      if (data.error !== undefined && (data.fatal || data.error === STOPPED)) {
        resetWorker(data.error, w);
      }
      return data;
    }, onAbort);

  const run = ((job: Uint8Array): Promise<Uint8Array> => {
    const gen = queue.generation;
    const wipeJob = () => { if (job.byteLength) job.fill(0); };
    return exchange(gen, (w, id, stopped) => {
      postJob(job, payload => w.postMessage({ id, job: payload, stopped } satisfies ToProver, [payload.buffer]));
    }, wipeJob).then(data => {
      if (data.proof) return data.proof;
      throw new Error(data.error ?? STOPPED);
    }).finally(wipeJob);
  }) as WarmProve;

  run.prewarm = (kind: ProverKind = "spends"): Promise<void> => {
    const gen = queue.generation;
    return exchange(gen, (w, id, stopped) => {
      w.postMessage({ id, prewarm: kind, stopped } satisfies ToProver);
    }).then(data => {
      if (data.error !== undefined) throw new Error(data.error);
    });
  };

  run.close = async (): Promise<void> => {
    queue.invalidate(() => resetWorker(STOPPED));
  };

  return run;
}

/** What the worker of `inWorker` does. Handles serialized proving and idle `prewarm` requests while remaining compatible with direct legacy `{ job, stopped }` callers. */
export function serveProver(
  prove: (job: Uint8Array, stopped: string) => Promise<Uint8Array>,
  prewarm?: (kind: ProverKind, stopped: string) => Promise<void>,
): void {
  const post = (msg: FromProver, transfer?: Transferable[]) => {
    const scope = self as unknown as { postMessage(value: unknown, transfer?: Transferable[]): void };
    if (transfer && transfer.length) scope.postMessage(msg, transfer);
    else scope.postMessage(msg);
  };
  let tail: Promise<void> = Promise.resolve();
  self.onmessage = ({ data }: MessageEvent<ToProver>) => {
    const prev = tail;
    let release!: () => void;
    tail = new Promise<void>(r => { release = r; });
    const tag = data.id !== undefined ? { id: data.id } : {};
    void prev.then(async () => {
      try {
        if ("prewarm" in data) {
          await prewarm?.(data.prewarm, data.stopped);
          post({ ...tag, ready: true });
          return;
        }
        const proof = await prove(data.job, data.stopped);
        const own = proof.buffer instanceof ArrayBuffer && proof.byteOffset === 0 && proof.byteLength === proof.buffer.byteLength;
        post({ ...tag, proof }, own ? [proof.buffer] : undefined);
      } catch (e) {
        const error = e instanceof Error ? e.message : String(e);
        const fatal = e instanceof WebAssembly.RuntimeError || error === STOPPED;
        post({ ...tag, error, fatal });
      } finally {
        if ("job" in data && data.job.byteLength) data.job.fill(0);
        release();
      }
    });
  };
}
