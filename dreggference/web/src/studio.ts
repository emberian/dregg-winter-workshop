// SPDX-License-Identifier: AGPL-3.0-or-later
// Where this page runs the studio's module: `studio.worker.ts`. The module is fetched when somebody opens the studio.
import { Pieces, type Runner } from "../wallet-ext/src/pieces";
import { STOPPED } from "../wallet-ext/src/prover";
import { type Compiled, compiled as compile } from "../webgpu-prover/run";
import { provers } from "./provers";
import type { FromWorker, ToWorker } from "./studio.worker";

let module: Promise<Compiled> | undefined;
const compiled = () => module ??= compile(provers.pieces).catch(e => { module = undefined; throw e; });
const started = () => new Worker(new URL("./studio.worker.ts", import.meta.url), { type: "module" });

let looks: Worker | undefined, asked = 0;
const waits = new Map<number, { resolve(v: never): void; reject(e: Error): void }>();
function looking(): Worker {
  if (looks) return looks;
  const w = looks = started(), lost = () => { looks = undefined; for (const p of waits.values()) p.reject(new Error("The studio's module did not start.")); waits.clear(); };
  w.onmessage = ({ data }: MessageEvent<FromWorker>) => { const p = waits.get(data.id); waits.delete(data.id); if ("error" in data) p?.reject(new Error(data.error)); else p?.resolve(data.answer as never); };
  w.onerror = lost;
  return w;
}

const runner: Runner = {
  async ask(a) {
    const module = await compiled(), id = ++asked;
    return new Promise((resolve, reject) => { waits.set(id, { resolve, reject }); looking().postMessage({ id, module, ask: a } satisfies ToWorker); });
  },
  async prove(job) {
    const module = await compiled(), w = started(), stopped = crypto.randomUUID(), told = new BroadcastChannel(stopped);
    try {
      return await new Promise((resolve, reject) => {
        w.onmessage = ({ data }: MessageEvent<FromWorker>) => { if ("error" in data) reject(new Error(data.error)); else resolve(data.answer as never); };
        w.onerror = () => reject(new Error("The prover did not start."));
        told.onmessage = () => reject(new Error(STOPPED));
        w.postMessage({ id: 0, module, job, stopped } satisfies ToWorker);
      });
    } finally { w.terminate(); told.close(); }
  },
};
/** One for the page. */
export const studio = new Pieces(runner);
