// SPDX-License-Identifier: AGPL-3.0-or-later
// The WebAssembly module (`wallet-wasm`), which holds the keys while the wallet is open. It imports nothing.
import { RecordCursor } from "./record-history.ts";
import { type Reply, concat, encode, framed } from "./wire.ts";

type Exports = {
  memory: WebAssembly.Memory;
  ssq_alloc(n: number): number;
  ssq_free(p: number, n: number): void;
  ssq_open(p: number): void;
  ssq_open_prf(p: number, n: number): number;
  ssq_lock(): void;
  ssq_call(p: number, n: number, blob: number, blobLength: number): bigint;
  ssq_job(): bigint;
};

export type Account = { address: string; publicKey: string; pqPublicKey: string; pqDevice: string };
export type Effect = { level: "info" | "receive" | "pay" | "warn" | "danger"; label: string; text: string };
export type Review = { title: string; effects: Effect[]; shown: string; refused: string | null; /** Of a transaction for Solana, the recent blockhash that it is good by, in hex. */ blockhash?: string | null };

export class Core {
  readonly #x: Exports;
  #broken = false;
  readonly #records = new RecordCursor();
  private constructor(x: Exports) { this.#x = x; }

  static async load(module: BufferSource): Promise<Core> {
    const { instance } = await WebAssembly.instantiate(module, {});
    return new Core(instance.exports as unknown as Exports);
  }

  #put(b: Uint8Array): number {
    const p = this.#x.ssq_alloc(b.length);
    new Uint8Array(this.#x.memory.buffer, p, b.length).set(b);
    return p;
  }

  /** Take the seed, and wipe the caller's copy. */
  open(seed: Uint8Array): void {
    if (seed.length !== 32) throw new Error("A seed is 32 bytes.");
    try { this.#x.ssq_open(this.#put(seed)); } finally { seed.fill(0); }
  }

  /** Take what the passkey `id` answered in place of a seed, and wipe the caller's copy. */
  openPrf(prf: Uint8Array, id: Uint8Array): void {
    const bytes = concat([prf, id]);
    try {
      if (prf.length !== 32 || !this.#x.ssq_open_prf(this.#put(bytes), bytes.length)) throw new Error("The passkey gave no secret to open a wallet with.");
    } finally { prf.fill(0); bytes.fill(0); }
  }

  lock(): void { this.#x.ssq_lock(); }

  /** What was authorized last is proved from this. It has the spend key or a credential: it is for the prover alone, which wipes it. */
  takeJob(): Uint8Array<ArrayBuffer> | undefined {
    const at = this.#x.ssq_job(), p = Number(at >> 32n), n = Number(at & 0xffffffffn);
    if (n === 0) return undefined;
    const job = new Uint8Array(this.#x.memory.buffer, p, n).slice();
    this.#x.ssq_free(p, n);
    return job;
  }

  /** Check pinned headers here. Decode and replay public rows in the on-demand spend prover, without opening the wallet. */
  async reconstructEscape(prove: (job: Uint8Array) => Promise<Uint8Array>, pins: unknown, account: string, blob: Uint8Array) {
    const stateRoot = this.call<string>({ reconstructEscape: { pins, account } }, blob);
    const job = this.takeJob();
    if (!job) throw new Error("No frozen replay job.");
    const [opening, ...tapes] = framed(await prove(job));
    if (!opening?.length) throw new Error("The replay returned no opening.");
    return { stateRoot, opening, tapes };
  }

  /** One of the module's calls (`wallet-wasm/src/lib.rs` `Call`): its name, or its name and what comes with it. */
  call<T>(request: string | Record<string, unknown>, blob: Uint8Array = new Uint8Array()): T {
    // Public node snapshots can be sliced before encode walks their fields.
    if (typeof request !== "string" && Object.keys(request).length === 1 && (request.holdingsWithScope || request.holdings)) {
      const { of, ...args } = (request.holdingsWithScope ?? request.holdings) as { of: Record<string, unknown> };
      for (const reset of [false, true]) {
        const part = this.#records.prepare(of, reset);
        if (!part) break;
        const result = this.#call<[string, [unknown[], string]] | null>({ syncRecords: { ...args, of: part.of, ...part.sync } }, blob);
        if (result) {
          part.accept(result[0]);
          return (request.holdings ? result[1][0] : result[1]) as T;
        }
      }
    }
    return this.#call(request, blob);
  }

  #call<T>(request: string | Record<string, unknown>, blob: Uint8Array): T {
    // After a trap the module's memory means nothing.
    if (this.#broken) throw new Error("The wallet stopped. Reload it.");
    const text = new TextEncoder().encode(JSON.stringify(encode(request)));
    let at: bigint;
    try { at = this.#x.ssq_call(this.#put(text), text.length, this.#put(blob), blob.length); }
    catch { this.#broken = true; throw new Error("The wallet stopped on this request."); }
    const p = Number(at >> 32n), n = Number(at & 0xffffffffn);
    const reply = JSON.parse(new TextDecoder().decode(new Uint8Array(this.#x.memory.buffer, p, n))) as Reply;
    this.#x.ssq_free(p, n);
    if ("error" in reply) throw new Error(reply.error);
    return reply.ok as T;
  }
}
