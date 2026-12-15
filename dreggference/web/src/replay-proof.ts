import { hexToBytes, concatBytes } from "@noble/hashes/utils.js";
export async function replay(wasm: BufferSource, receipt: string, vk: Uint8Array, proof: Uint8Array) {
  const { instance } = await WebAssembly.instantiate(wasm, {});
  const bindings = instance.exports as unknown as {
    memory: WebAssembly.Memory;
    reserve: (n: number) => number;
    verify: () => number;
  };
  const bytes = concatBytes(hexToBytes(receipt), vk, proof);
  const ptr = bindings.reserve(bytes.length);
  if (!ptr) throw Error("Verifier input too large");
  new Uint8Array(bindings.memory.buffer, ptr, bytes.length).set(bytes);
  return bindings.verify();
}
