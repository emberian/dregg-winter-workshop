import { base64ToBytes, concatBytes } from "../encoding";
import osaka from "./osaka.json";

// consensus/examples/history_web.rs reads both order descriptors even for
// a single request. Only the selected witness and its ancestors are needed.
export function osakaCapture(paid: boolean) {
  const read = (key: number) => {
    const encoded = osaka[key];
    if (!encoded) throw Error("Missing Osaka input " + key);
    return base64ToBytes(encoded);
  };
  const tip = 74, target = paid ? 10 : 26;
  const records = Array.from({ length: tip - target }, (_, i) => read(tip - i));
  const chain = concatBytes(...records);
  let offset = 0;
  const headers = records.map(({ length }) => {
    const start = offset;
    offset += length;
    return chain.subarray(start, offset);
  });
  return {
    paid, tip, target, chain, headers, pin: read(0), paidOrder: read(1), refundOrder: read(2),
    proof: read(paid ? 3 : 4),
  };
}

// Named RLP items in the two verified local fixtures. The Rust verifier,
// not this view, checks the canonical encoding and all trie paths.
export function witnessLayout({ paid, proof }: ReturnType<typeof osakaCapture>) {
  const names = ["Tag", "Order", "Target header", "Vault account proof", "Scope proof",
    ...(paid ? ["Parent header", "Fill index", "Fill receipt proof", "Publication index",
      "Publication receipt proof", "Deposit frontier"] : ["Empty slot proof"])];
  const layout = [{ start: 0, end: 3, label: "RLP list", detail: names.length + " fields" }];
  const view = new DataView(proof.buffer, proof.byteOffset, proof.length);
  let end = 3;
  for (const label of names) {
    const start = end;
    const tag = view.getUint8(start);
    // These archives use single bytes, short and long strings, and long lists.
    if (tag < 0x80) end++;
    else if (tag <= 0xb7) end += 1 + tag - 0x80;
    else if (tag === 0xb8) end += 2 + view.getUint8(start + 1);
    else if (tag === 0xb9 || tag === 0xf9) end += 3 + view.getUint16(start + 1);
    else throw Error("Unexpected Osaka RLP tag");
    layout.push({ start, end, label, detail: end - start + " encoded bytes" });
  }
  if (end !== proof.length) throw Error("Unexpected Osaka witness length");
  return layout;
}

export async function queryOsaka(capture: ReturnType<typeof osakaCapture>) {
  const { paid, pin, paidOrder, refundOrder, headers, proof, tip } = capture;
  const packed = window.DREGG_FILES?.["dregg_history.wasm"];
  const wasm = packed
    ? base64ToBytes(packed).slice().buffer
    : await (await fetch("/dregg_history.wasm")).arrayBuffer();
  const fixed = [pin, paidOrder, refundOrder, paid ? proof : undefined, paid ? undefined : proof];
  let bytes = 0, result = "";
  const { instance } = await WebAssembly.instantiate(wasm, {
    desk: {
      read(key: number, ptr: number, capacity: number) {
        const input = key < fixed.length ? fixed[key] : headers[tip - key];
        if (!input || input.length > capacity) return 0;
        new Uint8Array(api.memory.buffer, ptr, input.length).set(input);
        if (key >= 3) bytes += input.length;
        return input.length;
      },
      report(ptr: number, n: number) {
        result = new TextDecoder().decode(new Uint8Array(api.memory.buffer, ptr, n));
      },
    },
  });
  const api = instance.exports as unknown as {
    memory: WebAssembly.Memory;
    query: (mask: number, limit: number, execute: boolean) => number;
  };
  const ok = Boolean(api.query(paid ? 1 : 2, 64, true));
  if (ok && bytes !== proof.length + capture.chain.length) throw Error("Unexpected history read count");
  return { ok, bytes, result };
}
