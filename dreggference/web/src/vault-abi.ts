// The vault module's linear-memory calling convention, shared by the in-page single-threaded
// backend and the multi-threaded vault worker: the host copies a packed request into memory the
// module allocated, calls the export, copies the result out, then wipes and frees both buffers.

import { utf8 } from "./encoding";

export type VaultFamily = "dw" | "pz";

type WasmFunction = (...args: number[]) => number;

export interface VaultExports {
  memory: WebAssembly.Memory;
  [name: string]: WebAssembly.ExportValue;
}

export function functionExport(exports: VaultExports, name: string): WasmFunction {
  const item = exports[name];
  if (typeof item !== "function") throw new Error(`The vault module does not export ${name}. Rebuild the browser vault.`);
  return item as WasmFunction;
}

/**
 * Run one vault export over `request` (already packed). The request is zeroed before returning.
 * Memory views are taken after every call into the module, which may have grown its memory.
 */
export function callVault(exports: VaultExports, name: string, request: Uint8Array, family: VaultFamily): Uint8Array {
  const allocate = functionExport(exports, `${family}_alloc`);
  const free = functionExport(exports, `${family}_free`);
  const resultPointer = functionExport(exports, `${family}_result_ptr`);
  const resultLength = functionExport(exports, `${family}_result_len`);
  const clearResult = family === "dw" && typeof exports.dw_result_clear === "function"
    ? (exports.dw_result_clear as WasmFunction)
    : undefined;
  const pointer = allocate(request.length);
  try {
    new Uint8Array(exports.memory.buffer, pointer, request.length).set(request);
    const code = functionExport(exports, name)(pointer, request.length);
    const length = resultLength();
    const outputPointer = resultPointer();
    // `slice` copies into an unshared buffer, which `TextDecoder` and `postMessage` transfer need.
    const output = new Uint8Array(exports.memory.buffer, outputPointer, length).slice();
    if (code !== 0) throw new Error(utf8(output) || `Vault operation ${name} failed with code ${code}.`);
    return output;
  } finally {
    request.fill(0);
    clearResult?.();
    free(pointer, request.length);
  }
}

/** `1`: the module was built with `+simd128` and its kernels match the scalar reference. */
export function simd128Active(exports: VaultExports): boolean {
  if (typeof exports.dw_simd128_parity_check !== "function") return false;
  return (exports.dw_simd128_parity_check as WasmFunction)() === 1;
}
