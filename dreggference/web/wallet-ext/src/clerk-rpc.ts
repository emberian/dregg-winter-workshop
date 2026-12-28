// SPDX-License-Identifier: AGPL-3.0-or-later
// A private message port joins the wallet worker to the page that owns it.
type Message = { lost: true } | { id: number; method: string; args: unknown[] } | { reply: number; value?: unknown; error?: string };
type Handle = (method: string, args: unknown[]) => Promise<unknown>;

function buffers(value: unknown, out = new Set<ArrayBuffer>()): Set<ArrayBuffer> {
  if (value instanceof Uint8Array) {
    if (value.buffer instanceof ArrayBuffer && value.byteOffset === 0 && value.byteLength === value.buffer.byteLength) out.add(value.buffer);
  } else if (value && typeof value === "object" && (Object.getPrototypeOf(value) === Object.prototype || Array.isArray(value))) {
    for (const item of Object.values(value)) buffers(item, out);
  }
  return out;
}

// These messages are fixed. Worker exceptions and unreadable payloads can
// contain private inputs, so never echo them into Activity or diagnostics.
const reasons = {
  closed: "The wallet worker has closed.",
  port: "The wallet could not read a message. Check Activity before trying again.",
  worker: "The wallet worker stopped unexpectedly. Check Activity before trying again.",
  proof: "A proof worker stopped. Check Activity before trying again.",
  idle: "The wallet locked after a period of inactivity. Reopen it and check Activity.",
};
export type ClerkStop = keyof typeof reasons;

export class ClerkRpc {
  #next = 0;
  #pending = new Map<number, { resolve(value: unknown): void; reject(error: Error): void }>();
  #closed: string | undefined;
  private readonly port: MessagePort;
  constructor(port: MessagePort, handle: Handle, disconnected?: () => void) {
    this.port = port;
    // A MessagePort decode failure is local to the receiving endpoint.
    // Closing it alone strands every in-flight call on the remote endpoint.
    const lost = (notify: boolean) => {
      if (this.#closed) return;
      if (notify) {
        try { port.postMessage({ lost: true }); } catch { /* already detached */ }
      }
      this.close("port");
      disconnected?.();
    };
    port.onmessageerror = () => lost(true);
    port.onmessage = async ({ data }: MessageEvent<Message>) => {
      if (this.#closed) return;
      if ("lost" in data) return lost(false);
      if ("reply" in data) {
        const waiter = this.#pending.get(data.reply);
        this.#pending.delete(data.reply);
        if (data.error !== undefined) waiter?.reject(new Error(data.error)); else waiter?.resolve(data.value);
        return;
      }
      try {
        const value = await handle(data.method, data.args);
        if (this.#closed) return;
        const transfer = [...buffers(value)];
        port.postMessage({ reply: data.id, value }, transfer);
      } catch (e) {
        if (!this.#closed) port.postMessage({ reply: data.id, error: e instanceof Error ? e.message : String(e) });
      }
    };
  }

  call<T>(method: string, args: unknown[] = [], transfer: Transferable[] = []): Promise<T> {
    if (this.#closed) return Promise.reject(new Error(this.#closed));
    const id = ++this.#next;
    return new Promise<T>((resolve, reject) => {
      this.#pending.set(id, { resolve: v => resolve(v as T), reject });
      try { this.port.postMessage({ id, method, args }, transfer); }
      catch (e) { this.#pending.delete(id); reject(e); }
    });
  }

  close(cause: ClerkStop = "closed"): void {
    if (this.#closed) return;
    this.#closed = reasons[cause];
    this.port.close();
    for (const w of this.#pending.values()) w.reject(new Error(this.#closed));
    this.#pending.clear();
  }
}
