// The controller owns the network, wallet and durable journal. Only the dedicated
// Worker runs the Rust CLI and sees the private, in-memory verifier filesystem.
import { bytesToHex } from "../encoding";

export interface BuyerResult {
  tokens: number[];
  text: string;
  /** Exact replay inputs for this prefix, including its link to the previous one. */
  record?: Uint8Array;
  pin?: Uint8Array;
}

export type RecoveryInput = {
  channel: string;
  pin: string;
  replyPin: string;
  query: Uint8Array;
  reply: Uint8Array;
};

export type RecoveredAnswer = Pick<BuyerResult, "tokens" | "text"> & {
  channel: string;
  seq: 96;
  receipt_digest: string;
  query_pin: string;
  request_sha256: string;
  reply_pin: string;
  tip: string;
};

export type CheckpointPart = "query" | "reply";

export interface BuyerHandlers {
  /** Return a fresh 224-byte buyer opening + 32-byte session nonce.
   * The runtime clears this array after handing it off to the Worker. */
  lease(): Promise<Uint8Array>;
  open(): Promise<void>;
  read(max: number, timeoutMs?: number): Promise<Uint8Array>;
  write(data: Uint8Array, timeoutMs?: number): Promise<void>;
  close(): Promise<void>;
  /** A dedicated local write. Checkpoint bytes must never enter the DPW transport. */
  checkpoint(part: CheckpointPart, bytes: Uint8Array): Promise<void>;
  /** Persist the voucher and any new prefix before sending. Return the remote ACK. */
  tick(voucher: Uint8Array, result: BuyerResult | undefined, receipts: Uint8Array[]): Promise<number>;
  done(): Promise<void>;
}

export type BuyerProgress = { phase: "model" | "sketch"; bytes: number; backend?: "cpu" | "webgpu" };
export type BuyerPins = { ed448: string; mldsa44: string };

export type BuyerCommand =
  | { type: "init"; wasm: WebAssembly.Module; model: File | Uint8Array; reply: ArrayBufferLike }
  | { type: "prepare"; prompt: string; webgpu: boolean }
  | { type: "resume"; prompt: string; pins: BuyerPins; input: RecoveryInput }
  | { type: "buy"; prompt: string; tokens: number; pins: BuyerPins };

export type BuyerRequest =
  | { type: "lease" | "open" | "close" | "done" }
  | { type: "checkpoint"; part: CheckpointPart; bytes: Uint8Array }
  | { type: "write"; data: Uint8Array; timeoutMs: number }
  | { type: "read"; max: number; timeoutMs: number }
  | { type: "tick"; voucher: Uint8Array; result: BuyerResult | undefined; receipts: Uint8Array[] };

export type BuyerMessage = BuyerRequest
  | { type: "progress"; progress: BuyerProgress }
  | { type: "error"; message: string }
  | { type: "finished"; result: BuyerResult | undefined };

/** Reject a stale cached binary from a different release. The site serving both
 * files remains trusted, just as for the page's JavaScript. */
export async function compileBuyer(): Promise<WebAssembly.Module> {
  const load = async (path: string) => {
    const r = await fetch(path, { cache: "no-cache", credentials: "omit", redirect: "error" });
    if (!r.ok) throw new Error(`Cannot load the browser buyer (HTTP ${r.status}).`);
    return r;
  };
  const { sha256 } = await (await load("/confidential-buyer.json")).json();
  if (!/^[0-9a-f]{64}$/.test(sha256)) throw new Error("Invalid browser buyer manifest.");
  const bytes = await (await load(`/confidential-buyer.wasm?v=${sha256}`)).arrayBuffer();
  if (bytesToHex(new Uint8Array(await crypto.subtle.digest("SHA-256", bytes))) !== sha256) {
    throw new Error("Browser buyer version mismatch. Reload the page.");
  }
  const wasm = await WebAssembly.compile(bytes);
  const imports = WebAssembly.Module.imports(wasm);
  for (const name of ["save_query", "save_reply"]) {
    if (!imports.some(i => i.kind === "function" && i.module === "dpw" && i.name === name))
      throw new Error("This browser buyer cannot save a private continuation. Reload the page.");
  }
  return wasm;
}

async function dispatch(h: BuyerHandlers, req: BuyerRequest): Promise<Uint8Array | void> {
  switch (req.type) {
    case "lease": {
      const lease = await h.lease();
      if (lease.length !== 256) {
        lease.fill(0);
        throw new Error("Incomplete funded lease.");
      }
      return lease;
    }
    case "read": {
      const bytes = await h.read(req.max, req.timeoutMs);
      if (bytes.length > req.max) throw new Error("Compute stream exceeded the requested length.");
      return bytes;
    }
    case "write": return h.write(req.data, req.timeoutMs);
    case "checkpoint": {
      try { await h.checkpoint(req.part, req.bytes); }
      finally { req.bytes.fill(0); }
      return;
    }
    case "tick": {
      const ack = await h.tick(req.voucher, req.result, req.receipts);
      if (!Number.isInteger(ack) || ack < 1 || ack > 16) throw new Error("Invalid tick acknowledgement.");
      return Uint8Array.of(ack);
    }
    default: return h[req.type]();
  }
}

interface Job {
  handlers: BuyerHandlers | undefined;
  resolve(result: BuyerResult | undefined): void;
  reject(reason: unknown): void;
  failure?: unknown;
}

export class BuyerRuntime {
  private readonly worker: Worker;
  private readonly status: Int32Array;
  private readonly payload: Uint8Array;
  private active: Job | undefined;
  private disposed = false;
  onProgress?: (event: BuyerProgress) => void;

  constructor(wasm: WebAssembly.Module, model: File | Uint8Array) {
    if (!globalThis.crossOriginIsolated) {
      throw new Error("The browser buyer requires a cross-origin isolated page.");
    }
    // Exactly one synchronous import at a time. The page never blocks. A reply
    // length plus one wakes the Worker, zero means waiting, -1 means failure.
    // Some isolated WebKit pages support shared Wasm memory without exposing
    // a SharedArrayBuffer constructor. This mailbox is separate from the guest.
    const reply = new WebAssembly.Memory({ initial: 16, maximum: 16, shared: true }).buffer;
    if (Object.prototype.toString.call(reply) !== "[object SharedArrayBuffer]") {
      throw new Error("The browser buyer requires shared WebAssembly memory.");
    }
    this.status = new Int32Array(reply, 0, 1);
    this.payload = new Uint8Array(reply, 4);
    this.worker = new Worker(new URL("./runtime.worker.ts", import.meta.url), {
      type: "module", name: "confidential-buyer",
    });
    this.worker.onmessage = (event: MessageEvent<BuyerMessage>) => void this.receive(event.data);
    this.worker.onerror = () => this.stop(new Error("The browser buyer Worker stopped unexpectedly."));
    this.worker.onmessageerror = () => this.stop(new Error("Cannot decode a buyer Worker message."));
    try {
      this.worker.postMessage({ type: "init", wasm, model, reply } satisfies BuyerCommand);
    } catch (error) {
      this.stop(error);
      throw error;
    }
  }

  private async receive(message: BuyerMessage): Promise<void> {
    const job = this.active;
    if (!job) return;
    if (message.type === "progress") {
      this.onProgress?.(message.progress);
      return;
    }
    if (message.type === "error" || message.type === "finished") {
      this.active = undefined;
      if (message.type === "error") job.reject(job.failure ?? new Error(message.message));
      else job.resolve(message.result);
      return;
    }

    let status = -1;
    try {
      if (!job.handlers) throw new Error("Unexpected network request during preparation.");
      const data = await dispatch(job.handlers, message);
      try {
        if (this.active !== job) return;
        if (data) this.payload.set(data);
        status = (data?.length ?? 0) + 1;
      } finally {
        if (data && message.type === "lease") data.fill(0);
      }
    } catch (error) {
      job.failure = error;
    }
    Atomics.store(this.status, 0, status);
    Atomics.notify(this.status, 0);
  }

  private run(command: BuyerCommand, handlers?: BuyerHandlers): Promise<BuyerResult | undefined> {
    if (this.disposed) throw new Error("The browser buyer was closed.");
    if (this.active) throw new Error("A browser buyer operation is already in progress.");
    return new Promise((resolve, reject) => {
      this.active = { handlers, resolve, reject };
      try {
        this.worker.postMessage(command);
      } catch (error) {
        this.active = undefined;
        reject(error);
      }
    });
  }

  /** Opt in to sharing private verifier state with the local graphics device
   * when preparing a fresh sketch. The default uses only the CPU. */
  async prepare(prompt: string, options?: { webgpu?: boolean }): Promise<void> {
    await this.run({ type: "prepare", prompt, webgpu: options?.webgpu === true });
  }

  async buy(prompt: string, tokens: number, pins: BuyerPins, handlers: BuyerHandlers): Promise<BuyerResult> {
    if (!Number.isInteger(tokens) || tokens < 1 || tokens > 64) throw new Error("Expected 1 to 64 paid tokens.");
    const result = await this.run({ type: "buy", prompt, tokens, pins }, handlers);
    if (!result) throw new Error("Missing verified continuation.");
    return result;
  }

  /** A separate invocation with neither a wallet nor a transport handler. */
  async resume(prompt: string, pins: BuyerPins, input: RecoveryInput): Promise<RecoveredAnswer> {
    const answer = await this.run({ type: "resume", prompt, pins, input }) as RecoveredAnswer | undefined;
    if (!answer || answer.channel !== input.channel || answer.seq !== 96 ||
        answer.query_pin !== input.pin || !/^[0-9a-f]{64}$/.test(answer.request_sha256) ||
        !/^[0-9a-f]{64}$/.test(answer.receipt_digest) || !/^[0-9a-f]{64}$/.test(answer.tip) ||
        typeof answer.text !== "string" ||
        !Array.isArray(answer.tokens) || answer.tokens.length !== 2 ||
        !answer.tokens.every(n => Number.isSafeInteger(n) && n >= 0))
      throw new Error("The saved answer does not match this lease.");
    return { tokens: answer.tokens, text: answer.text, channel: answer.channel,
      query_pin: input.pin, reply_pin: input.replyPin, request_sha256: answer.request_sha256,
      seq: answer.seq, receipt_digest: answer.receipt_digest, tip: answer.tip };
  }

  private stop(reason: unknown): void {
    this.disposed = true;
    this.worker.terminate();
    this.payload.fill(0);
    this.active?.reject(reason);
    this.active = undefined;
  }

  dispose(): void {
    this.stop(new Error("The browser buyer was closed."));
  }
}
