// SPDX-License-Identifier: AGPL-3.0-or-later
import type { Prove } from "./prover.ts";

type Client = { url: string; postMessage(value: unknown, transfer: Transferable[]): void };
type Clients = { matchAll(options: { type: "window"; includeUncontrolled: boolean }): Promise<Client[]> };

export function offscreenProver(): Prove {
  const page = chrome.runtime.getURL("offscreen.html");
  const clients = (self as unknown as { clients: Clients }).clients;
  let opening: Promise<void> | undefined;
  async function open(): Promise<Client> {
    const current = () => clients.matchAll({ type: "window", includeUncontrolled: true }).then(all => all.find(c => c.url === page));
    const live = await current();
    if (live) return live;
    await (opening ??= chrome.offscreen.createDocument({ url: page, reasons: [chrome.offscreen.Reason.WORKERS],
      justification: "Run approved wallet proofs in a dedicated worker." }).finally(() => { opening = undefined; }));
    const made = await current();
    if (!made) throw new Error("The offscreen wallet prover did not start.");
    return made;
  }
  return async job => {
    try {
      const client = await open(), { port1, port2 } = new MessageChannel();
      return await new Promise<Uint8Array>((resolve, reject) => {
        const done = () => { clearTimeout(timer); port1.close(); };
        const timer = setTimeout(() => { done(); reject(new Error("The offscreen prover stopped responding.")); }, 5 * 60_000);
        port1.onmessage = ({ data }) => { done(); if (data.proof instanceof Uint8Array) resolve(data.proof); else reject(new Error(data.error ?? "The proof failed.")); };
        port1.onmessageerror = () => { done(); reject(new Error("The prover response was unreadable.")); };
        try { client.postMessage({ job }, [port2, job.buffer as ArrayBuffer]); }
        catch (e) { done(); reject(e); }
      });
    } finally { if (job.byteLength) job.fill(0); }
  };
}
