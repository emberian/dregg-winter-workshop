import { sha256 } from "@noble/hashes/sha2.js";
import { bytesToHex } from "@noble/hashes/utils.js";
import type { VerifiedNotice } from "./notice-check";

const HEADER = 8 + 50 + 32 + 32 + 8;
const MAX_BYTES = HEADER + 8 * 1024 * 1024;
type Request = { file: File; pin: string; wasm?: string };

async function verifier(embedded?: string) {
  let bytes: ArrayBuffer;
  if (embedded) {
    bytes = Uint8Array.from(atob(embedded), c => c.charCodeAt(0)).buffer;
  } else {
    const response = await fetch("/dregg_notice.wasm", {
      credentials: "omit", redirect: "error", mode: "same-origin", referrerPolicy: "no-referrer",
    });
    if (!response.ok) throw Error();
    bytes = await response.arrayBuffer();
  }
  const { instance } = await WebAssembly.instantiate(bytes, {});
  return instance.exports as unknown as {
    memory: WebAssembly.Memory;
    reserve(size: number): number;
    verify_notice_details(): number;
  };
}

async function check({ file, pin, wasm }: Request) {
  pin = pin.trim().toLowerCase();
  if (!/^[0-9a-f]{64}$/.test(pin))
    return { error: "Enter the 64 hexadecimal digits of the SHA-256 supplied separately by the issuer." };
  if (file.size <= HEADER || file.size > MAX_BYTES)
    return { error: "Choose one .notice file up to 8 MiB plus its header." };

  self.postMessage({ progress: "Checking the file against your SHA-256…" });
  const raw = new Uint8Array(await file.arrayBuffer());
  const digest = bytesToHex(sha256(raw));
  if (digest !== pin) return { error: "This file does not match the supplied SHA-256. Check the file and its fingerprint." };

  self.postMessage({ progress: "Loading the local verifier…" });
  const api = await verifier(wasm);
  const ptr = api.reserve(raw.byteLength);
  if (!ptr) return { error: "The verifier could not read this notice." };
  new Uint8Array(api.memory.buffer, ptr, raw.byteLength).set(raw);
  self.postMessage({ progress: "Verifying the signature, redaction proof and action on this device…" });
  if (api.verify_notice_details() !== 0) return { error: "The notice failed verification. No action was confirmed." };

  // Read only the authenticated header from the exact input passed to Rust.
  // Wasm memory may have grown during verification.
  const amount = Number(new DataView(raw.buffer).getBigUint64(122, true));
  if (new TextDecoder().decode(raw.subarray(0, 8)) !== "DRGFIAC1" || !Number.isSafeInteger(amount))
    return { error: "Unsupported notice format." };
  const details = new DataView(api.memory.buffer, ptr, 32);
  const verified: VerifiedNotice = {
    proofBytes: details.getUint32(0, true),
    redacted: details.getUint32(4, true),
    policyLimit: Number(details.getBigUint64(8, true)),
    callId: bytesToHex(new Uint8Array(api.memory.buffer, ptr + 16, 16)),
    form: bytesToHex(raw.subarray(8, 58)),
    charge: bytesToHex(raw.subarray(58, 90)),
    recipient: bytesToHex(raw.subarray(90, 122)),
    amount,
    sha256: digest,
    bytes: raw.byteLength,
  };
  return { verified };
}

self.onmessage = ({ data }: MessageEvent<Request>) => {
  check(data).then(
    reply => self.postMessage(reply),
    () => self.postMessage({ error: "Could not check this notice locally. Check the file and verifier assets." }),
  );
};
