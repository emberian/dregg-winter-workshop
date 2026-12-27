// SPDX-License-Identifier: AGPL-3.0-or-later
import { postJob, type ProverKind, STOPPED, type WarmProve } from "./prover.ts";

type Client = { url: string; postMessage(value: unknown, transfer?: Transferable[]): void };
type Clients = { matchAll(options: { type: "window"; includeUncontrolled: boolean }): Promise<Client[]> };

export type OffscreenProverOptions = {
  /** Per-job timeout before aborting the hung offscreen worker (default 5 minutes). */
  timeoutMs?: number;
};

/** Run approved proof jobs in an MV3 offscreen document whose dedicated worker isolates WASM threads.
 *  A generation counter fences `open()` and `close()`: wallet `lock()` (`close()`) or a timeout immediately rejects
 *  all in-flight jobs (including those awaiting `open()` / `createDocument()`), wipes pending witness buffers,
 *  and tears down the document before any subsequent generation can create a new one. */
export function offscreenProver(options?: OffscreenProverOptions): WarmProve {
  const page = chrome.runtime.getURL("offscreen.html");
  const timeoutMs = options?.timeoutMs ?? 5 * 60_000;
  let opening: { gen: number; done: Promise<void> } | undefined;
  let closing: Promise<void> | undefined;
  let generation = 0;
  const inflight = new Set<(reason: string) => void>();

  const current = async (): Promise<Client | undefined> => {
    const clients = (globalThis as unknown as { clients: Clients }).clients;
    return (await clients.matchAll({ type: "window", includeUncontrolled: true })).find(c => c.url === page);
  };

  async function stopWorkerAndDocument(): Promise<void> {
    if (closing) return closing;
    const work = (async () => {
      try {
        const live = await current();
        live?.postMessage({ close: true });
      } catch {}
      try {
        const offscreenType = chrome.runtime.ContextType?.OFFSCREEN_DOCUMENT ?? ("OFFSCREEN_DOCUMENT" as chrome.runtime.ContextType);
        const contexts = await chrome.runtime.getContexts?.({
          contextTypes: [offscreenType],
          documentUrls: [page],
        });
        if (!contexts || contexts.length > 0) await chrome.offscreen.closeDocument();
      } catch {}
    })().finally(() => { if (closing === work) closing = undefined; });
    closing = work;
    return work;
  }

  function invalidate(reason: string): Promise<void> {
    generation++;
    for (const abort of [...inflight]) abort(reason);
    return stopWorkerAndDocument();
  }

  async function open(gen: number): Promise<Client> {
    for (;;) {
      // Fence against any in-flight teardown or stale createDocument from an invalidated generation.
      if (closing) await closing;
      if (gen !== generation) throw new Error(STOPPED);
      if (opening && opening.gen !== gen) {
        await opening.done.catch(() => {});
        continue;
      }
      const live = await current();
      if (gen !== generation) throw new Error(STOPPED);
      if (closing) continue;
      if (live) return live;
      if (!opening) {
        const entry = {
          gen,
          done: chrome.offscreen.createDocument({
            url: page,
            reasons: [chrome.offscreen.Reason.WORKERS],
            justification: "Run approved wallet proofs in a dedicated worker.",
          }).then(async () => {
            if (gen !== generation) await stopWorkerAndDocument();
          }).finally(() => { if (opening === entry) opening = undefined; }),
        };
        opening = entry;
      }
      await opening.done;
      if (gen !== generation) throw new Error(STOPPED);
      if (closing) continue;
      const made = await current();
      if (gen !== generation) {
        await stopWorkerAndDocument();
        throw new Error(STOPPED);
      }
      if (!made) throw new Error("The offscreen wallet prover did not start.");
      return made;
    }
  }

  function withAbort<T>(gen: number, body: (registerCancel: (cancel: (reason: string) => void) => void) => Promise<T>): Promise<T> {
    return new Promise<T>((resolve, reject) => {
      let settled = false;
      let cancelInner: ((reason: string) => void) | undefined;
      const abort = (reason: string) => {
        if (settled) return;
        settled = true;
        inflight.delete(abort);
        cancelInner?.(reason);
        reject(new Error(reason));
      };
      if (gen !== generation) { reject(new Error(STOPPED)); return; }
      inflight.add(abort);
      body(fn => { cancelInner = fn; }).then(
        v => { if (!settled) { settled = true; inflight.delete(abort); resolve(v); } },
        e => { if (!settled) { settled = true; inflight.delete(abort); reject(e); } },
      );
    });
  }

  const run = (async (job: Uint8Array): Promise<Uint8Array> => {
    const gen = generation;
    try {
      return await withAbort(gen, async registerCancel => {
        const client = await open(gen);
        if (gen !== generation) throw new Error(STOPPED);
        const { port1, port2 } = new MessageChannel();
        return await new Promise<Uint8Array>((resolve, reject) => {
          let settled = false;
          const finish = (cb: () => void) => {
            if (settled) return;
            settled = true;
            clearTimeout(timer);
            port1.close();
            cb();
          };
          registerCancel(reason => finish(() => reject(new Error(reason))));
          const timer = setTimeout(() => {
            finish(() => {
              const reason = "The offscreen prover stopped responding.";
              void invalidate(reason);
              reject(new Error(reason));
            });
          }, timeoutMs);
          port1.onmessage = ({ data }) => finish(() => {
            if (data.proof instanceof Uint8Array) resolve(data.proof);
            else reject(new Error(data.error ?? "The proof failed."));
          });
          port1.onmessageerror = () => finish(() => reject(new Error("The prover response was unreadable.")));
          try {
            postJob(job, payload => client.postMessage({ job: payload }, [port2, payload.buffer]));
          } catch (e) {
            port2.close();
            finish(() => reject(e));
          }
        });
      });
    } finally { if (job.byteLength) job.fill(0); }
  }) as WarmProve;

  run.prewarm = async (kind: ProverKind = "spends"): Promise<void> => {
    const gen = generation;
    await withAbort(gen, async registerCancel => {
      const client = await open(gen);
      if (gen !== generation) throw new Error(STOPPED);
      const { port1, port2 } = new MessageChannel();
      await new Promise<void>((resolve, reject) => {
        let settled = false;
        const finish = (cb: () => void) => {
          if (settled) return;
          settled = true;
          clearTimeout(timer);
          port1.close();
          cb();
        };
        registerCancel(reason => finish(() => reject(new Error(reason))));
        const timer = setTimeout(() => {
          finish(() => {
            const reason = "The offscreen prover stopped responding.";
            void invalidate(reason);
            reject(new Error(reason));
          });
        }, timeoutMs);
        port1.onmessage = ({ data }) => finish(() => {
          if (data?.error) reject(new Error(data.error));
          else resolve();
        });
        port1.onmessageerror = () => finish(() => reject(new Error("The prover response was unreadable.")));
        try { client.postMessage({ prewarm: kind }, [port2]); }
        catch (e) { port2.close(); finish(() => reject(e)); }
      });
    });
  };

  run.close = (): Promise<void> => invalidate(STOPPED);

  return run;
}
