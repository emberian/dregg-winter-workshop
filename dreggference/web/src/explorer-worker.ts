import { replay } from "./replay-proof";
import { bytesToHex } from "@noble/hashes/utils.js";
self.onmessage = async ({ data }) => {
  try {
    const name = data.transfer ? "transfer" : "coreceipt";
    const [wasm, vk, proof] = await Promise.all(
      ["dregg_explorer.wasm", name + "-vk.bin", name + "-proof.bin"].map(async (path) => {
        if (data.files) return Uint8Array.from(atob(data.files[path]), c => c.charCodeAt(0));
        const response = await fetch("/" + path + (path.endsWith(".wasm") ? "?sbf=1" : ""));
        if (!response.ok) throw Error(path + " unavailable");
        return new Uint8Array(await response.arrayBuffer());
      }),
    );
    if (!wasm || !vk || !proof) throw Error("Missing proof material");
    const digest = bytesToHex(new Uint8Array(await crypto.subtle.digest("SHA-256", proof)));
    if (digest !== data.sha256) throw Error("Proof file checksum mismatch");
    if (data.flip) proof[proof.length - 17] = proof[proof.length - 17]! ^ 1;
    const code = await replay(wasm, data.receipt, vk, proof);
    self.postMessage({ code });
  } catch (e) {
    self.postMessage({ error: String(e) });
  }
};
