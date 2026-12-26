// SPDX-License-Identifier: AGPL-3.0-or-later
let worker: Worker | undefined;
const waiting = new Set<MessagePort>();
navigator.serviceWorker.onmessage = e => {
  const port = e.ports[0];
  if (!(e.source instanceof ServiceWorker) || e.source.scriptURL !== chrome.runtime.getURL("background.js") || !port || !(e.data?.job instanceof Uint8Array)) return;
  if (!worker) {
    worker = new Worker("proof-worker.js");
    worker.onerror = worker.onmessageerror = () => {
      worker?.terminate(); worker = undefined;
      for (const p of waiting) { p.postMessage({ error: "The extension prover stopped." }); p.close(); }
      waiting.clear();
    };
  }
  // Keep a reply port here so a trapped worker rejects all of its callers.
  const { port1, port2 } = new MessageChannel();
  waiting.add(port);
  port1.onmessage = ({ data }) => {
    port1.close(); waiting.delete(port);
    port.postMessage(data, data.proof ? [data.proof.buffer] : []); port.close();
  };
  worker.postMessage({ job: e.data.job, reply: port2 }, [port2, e.data.job.buffer]);
};
