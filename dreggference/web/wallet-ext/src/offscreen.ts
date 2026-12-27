// SPDX-License-Identifier: AGPL-3.0-or-later
import { STOPPED } from "./prover.ts";

let worker: Worker | undefined;
let stopped: string | undefined;
let told: BroadcastChannel | undefined;
const waiting = new Set<MessagePort>();

function reset(error: string): void {
  const w = worker, t = told;
  worker = undefined;
  stopped = undefined;
  told = undefined;
  w?.terminate();
  t?.close();
  for (const p of waiting) {
    p.postMessage({ error });
    p.close();
  }
  waiting.clear();
}

function ensureWorker(): { worker: Worker; stopped: string } {
  if (worker && stopped) return { worker, stopped };
  const channelName = `dregg-ext-${crypto.randomUUID()}`;
  const channel = new BroadcastChannel(channelName);
  const w = new Worker("proof-worker.js");
  worker = w;
  stopped = channelName;
  told = channel;
  channel.onmessage = () => { if (told === channel) reset(STOPPED); };
  w.onerror = w.onmessageerror = () => { if (worker === w) reset("The extension prover stopped."); };
  return { worker: w, stopped: channelName };
}

navigator.serviceWorker.onmessage = e => {
  const port = e.ports[0];
  if (!(e.source instanceof ServiceWorker) || e.source.scriptURL !== chrome.runtime.getURL("background.js")) return;
  if (e.data?.close === true) {
    reset(STOPPED);
    if (port) { port.postMessage({ closed: true }); port.close(); }
    return;
  }
  if (typeof e.data?.prewarm === "string") {
    const active = ensureWorker();
    if (!port) {
      active.worker.postMessage({ prewarm: e.data.prewarm, stopped: active.stopped });
      return;
    }
    const { port1, port2 } = new MessageChannel();
    waiting.add(port);
    port1.onmessage = ({ data }) => {
      port1.close(); waiting.delete(port);
      port.postMessage(data); port.close();
    };
    active.worker.postMessage({ prewarm: e.data.prewarm, stopped: active.stopped, reply: port2 }, [port2]);
    return;
  }
  if (!port || !(e.data?.job instanceof Uint8Array)) return;
  const active = ensureWorker();
  // Keep a reply port here so a trapped worker or dead child thread rejects all of its callers.
  const { port1, port2 } = new MessageChannel();
  waiting.add(port);
  port1.onmessage = ({ data }) => {
    port1.close(); waiting.delete(port);
    port.postMessage(data, data.proof ? [data.proof.buffer] : []); port.close();
  };
  active.worker.postMessage({ job: e.data.job, stopped: active.stopped, reply: port2 }, [port2, e.data.job.buffer]);
};
