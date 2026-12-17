import { concatBytes, randomBytes } from "../encoding";
import pins from "../flows/service-pins.json";
import { offerPath, report, serviceSite, type ReadyOffer, type ServicePins } from "../inference-offer";

const chunkSize = 65536;
const timeout = () => new Error("The encrypted worker did not respond in time.");

export function delay(ms: number, signal: AbortSignal) {
  return new Promise<void>((resolve, reject) => {
    signal.throwIfAborted();
    const id = setTimeout(() => {
      signal.removeEventListener("abort", abort);
      resolve();
    }, ms);
    function abort() {
      clearTimeout(id);
      reject(signal.reason);
    }
    signal.addEventListener("abort", abort, { once: true });
  });
}

// Never use a user-supplied API override for paid work. The worker's endpoint and keys come only
// from an offer its operator signed and the registry confirms (`report`).
export async function waitForOffer(
  continuing: boolean, signal: AbortSignal, service: ServicePins = pins, onWait?: () => Promise<void>,
): Promise<ReadyOffer> {
  const minutes = "chain_id" in service ? 60 : 10;
  const deadline = Date.now() + minutes * 60_000;
  let interval = 5000;
  do {
    await onWait?.();
    const response = await fetch(serviceSite + offerPath(service), {
      cache: "no-store", credentials: "omit", redirect: "error", referrerPolicy: "no-referrer",
      signal: AbortSignal.any([signal, AbortSignal.timeout(15_000)]),
    }).catch(() => undefined);
    signal.throwIfAborted();
    if (continuing && "chain_id" in service &&
        (!response || response.status === 429 || response.status === 408 || response.status >= 500)) {
      await response?.body?.cancel().catch(() => {});
      await delay(interval, signal);
      interval = Math.min(interval * 2, 30_000);
      continue;
    }
    if (!response?.ok || !response.body) throw new Error("Worker offer unavailable.");
    const reader = response.body.getReader();
    const bytes = new Uint8Array(16384);
    let length = 0;
    for (;;) {
      const { value, done } = await reader.read();
      if (done) break;
      if (length + value.length > bytes.length) {
        await reader.cancel();
        throw new Error("Oversized worker offer.");
      }
      bytes.set(value, length);
      length += value.length;
    }
    const data = JSON.parse(new TextDecoder("utf-8", { fatal: true }).decode(bytes.subarray(0, length)));
    const status = await report(data, service, signal);
    if (status.offer) return status.offer;
    if (Date.now() >= deadline) break;
    if (!continuing || !["busy", "settlement_pending", "sponsor_waiting", "offline"].includes(status.state))
      throw new Error(status.detail);
    await delay(interval, signal);
    if ("chain_id" in service) interval = Math.min(interval * 2, 20_000);
  } while (Date.now() < deadline);
  throw new Error("No new worker lease became available within " + minutes + " minutes.");
}

// DPW is a byte stream. Control is a sequence of individual binary replies.
// Restrict queued input even while the decoder is busy checking an answer.
class Channel {
  private readonly socket: WebSocket;
  private readonly queue: Uint8Array[] = [];
  private pending?: { accept: (value: Uint8Array) => void; reject: (reason: Error) => void };
  private error?: Error;
  private opening?: (reason: Error) => void;
  private buffered = 0;

  constructor(endpoint: string, private readonly lane: "control" | "compute", private readonly signal: AbortSignal) {
    signal.throwIfAborted();
    this.socket = new WebSocket(endpoint + "/" + lane);
    this.socket.binaryType = "arraybuffer";
    this.socket.onclose = this.socket.onerror = () => this.close();
    this.socket.onmessage = ({ data }) => {
      const control = this.lane === "control";
      if (!(data instanceof ArrayBuffer) || !data.byteLength || data.byteLength > chunkSize ||
          (control && (data.byteLength !== 1 || !this.pending)) ||
          this.buffered + data.byteLength > 1024 * 1024 || this.queue.length >= 256) {
        this.close(new Error("Invalid worker reply."));
        return;
      }
      const bytes = new Uint8Array(data);
      if (this.pending) this.pending.accept(bytes);
      else {
        this.queue.push(bytes);
        this.buffered += bytes.length;
      }
    };
    signal.addEventListener("abort", this.interrupt, { once: true });
  }

  private interrupt = () => this.close(this.signal.reason);

  open() {
    return new Promise<void>((resolve, reject) => {
      const timer = setTimeout(() => this.close(timeout()), 15_000);
      this.opening = (reason) => {
        clearTimeout(timer);
        reject(reason);
      };
      this.socket.onopen = () => {
        clearTimeout(timer);
        delete this.opening;
        resolve();
      };
    });
  }

  private next(timeoutMs = 90_000): Promise<Uint8Array> {
    if (this.error) throw this.error;
    const queued = this.queue.shift();
    if (queued) {
      this.buffered -= queued.length;
      return Promise.resolve(queued);
    }
    if (this.pending) throw new Error("Concurrent worker reads.");
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => this.close(timeout()), timeoutMs > 0 ? Math.min(timeoutMs, 90_000) : 90_000);
      const finish = () => {
        clearTimeout(timer);
        delete this.pending;
      };
      this.pending = {
        accept(bytes) { finish(); resolve(bytes); },
        reject(error) { finish(); reject(error); },
      };
    });
  }

  async read(max: number, timeoutMs?: number) {
    if (!Number.isSafeInteger(max) || max <= 0) throw new Error("Invalid worker read size.");
    const bytes = await this.next(timeoutMs);
    if (bytes.length > max) {
      this.queue.unshift(bytes.subarray(max));
      this.buffered += bytes.length - max;
    }
    return bytes.subarray(0, max);
  }

  send(bytes: Uint8Array) {
    this.signal.throwIfAborted();
    if (this.error) throw this.error;
    if (this.socket.readyState !== WebSocket.OPEN) throw new Error("Worker connection lost.");
    this.socket.send(new Uint8Array(bytes));
  }

  async upload(data: Uint8Array, timeoutMs: number) {
    const deadline = performance.now() + timeoutMs;
    for (let i = 0; i < data.length; i += chunkSize) {
      while (this.socket.bufferedAmount >= 1024 * 1024) {
        if (this.error) throw this.error;
        if (performance.now() >= deadline) throw timeout();
        await delay(10, this.signal);
      }
      this.send(data.subarray(i, i + chunkSize));
    }
  }

  async exchange(bytes: Uint8Array, tick: number) {
    this.send(bytes);
    const ack = await this.next();
    if (ack[0] !== tick) throw new Error(`Worker refused group ${tick}.`);
  }

  close(error = new Error("Worker connection closed.")) {
    if (this.error) return;
    this.error = error;
    this.signal.removeEventListener("abort", this.interrupt);
    this.opening?.(error);
    this.pending?.reject(error);
    this.socket.close();
  }
}

export class LeaseLink {
  readonly nonce = randomBytes(32);
  private readonly signal: AbortSignal;
  private readonly control: Channel;
  private compute?: Channel;
  private bound = 0;
  bytesIn = 0;
  bytesOut = 0;

  constructor(private readonly count: number, signal: AbortSignal, private readonly endpoint: string) {
    this.signal = AbortSignal.any([signal, AbortSignal.timeout(660_000)]);
    this.control = new Channel(this.endpoint, "control", this.signal);
  }

  async admit(grant: Uint8Array) {
    await this.control.open();
    await this.control.exchange(concatBytes(grant, this.nonce), 0);
  }

  async open() {
    if (this.compute) throw new Error("The lease already has a worker connection.");
    this.compute = new Channel(this.endpoint, "compute", this.signal);
    await this.compute.open();
  }

  async write(data: Uint8Array, timeoutMs = 15_000) {
    if (!this.compute || !data.length) throw new Error("No active worker connection.");
    // Rust sends the same session binding as the native TCP buyer. Only
    // deliver it as a complete 32-byte WebSocket message after matching it.
    if (this.bound < 32) {
      const n = Math.min(32 - this.bound, data.length);
      for (let i = 0; i < n; i++) {
        if (data[i] !== this.nonce[this.bound++]) {
          this.close();
          throw new Error("Worker session mismatch.");
        }
      }
      if (this.bound === 32) this.compute.send(this.nonce);
      data = data.subarray(n);
    }
    this.bytesOut += data.length;
    if (this.bytesOut > this.count * (4 << 20)) throw new Error("Compute upload exceeded the lease limit.");
    await this.compute.upload(data, timeoutMs);
  }

  async read(max: number, timeoutMs?: number) {
    if (!this.compute || this.bound !== 32) throw new Error("No bound worker session.");
    const bytes = await this.compute.read(max, timeoutMs);
    this.bytesIn += bytes.length;
    if (this.bytesIn > this.count * (8 << 20)) throw new Error("Compute download exceeded the lease limit.");
    return bytes;
  }

  async authorize(voucher: Uint8Array, tick: number) {
    if (!this.compute || this.bound !== 32) throw new Error("No bound worker session.");
    await this.control.exchange(voucher, tick);
  }

  closeCompute() { this.compute?.close(); }

  close() {
    this.closeCompute();
    this.control.close();
    this.nonce.fill(0);
  }
}
