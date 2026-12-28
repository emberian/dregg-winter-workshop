// SPDX-License-Identifier: AGPL-3.0-or-later
// A WebAssembly module of ours that answers requests (`names-wasm`, `art-wasm`): JSON beside one blob of bytes, both ways.
type Exports = { memory: WebAssembly.Memory; ssq_alloc(n: number): number; ssq_free(p: number, n: number): void; ssq_call(p: number, n: number, blob: number, m: number): bigint };

export type Answer<T> = { ok: T; blob: Uint8Array };

export class Desk {
  readonly #x: Exports;
  /** End the module's threads, where it has any. No call comes after it. */
  readonly close: () => void;
  private constructor(x: Exports, close = () => {}) { this.#x = x; this.close = close; }
  /** `imports` is what the module may call, of its own memory; nothing, for most. */
  static async load(module: BufferSource | WebAssembly.Module, imports: (memory: () => WebAssembly.Memory) => WebAssembly.Imports = () => ({})): Promise<Desk> {
    let x: Exports | undefined;
    const compiled = module instanceof WebAssembly.Module ? module : await WebAssembly.compile(module);
    x = (await WebAssembly.instantiate(compiled, imports(() => x!.memory))).exports as unknown as Exports;
    return new Desk(x);
  }
  /** Of an instance that is made already. */
  static of(exports: WebAssembly.Exports, close?: () => void): Desk { return new Desk(exports as unknown as Exports, close); }
  #put(b: Uint8Array): number {
    const p = this.#x.ssq_alloc(b.length);
    new Uint8Array(this.#x.memory.buffer, p, b.length).set(b);
    return p;
  }
  call<T>(request: string | Record<string, unknown>, blob: Uint8Array = new Uint8Array()): Answer<T> {
    const text = new TextEncoder().encode(JSON.stringify(request)), at = this.#x.ssq_call(this.#put(text), text.length, this.#put(blob), blob.length);
    const p = Number(at >> 32n), n = Number(at & 0xffffffffn), all = new Uint8Array(this.#x.memory.buffer, p, n).slice();
    this.#x.ssq_free(p, n);
    const end = 4 + new DataView(all.buffer).getUint32(0, true), reply = JSON.parse(new TextDecoder().decode(all.subarray(4, end))) as { ok?: T; error?: string };
    if (reply.error !== undefined) throw new Error(reply.error);
    return { ok: reply.ok as T, blob: all.slice(end) };
  }
}
