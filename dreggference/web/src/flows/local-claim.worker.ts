// The explorer Wasm is shared by both checks. Only claims need the D12
// circuit. Files stay local and each selection gets fresh Wasm memory.
import circuitUrl from "../../../crates/dreggference-wire/artifacts/pool5_payword_d12_s16.wprg.gz?url";
import { bytesToHex } from "@noble/hashes/utils.js";

async function asset(url: string) {
  const response = await fetch(url, { credentials: "omit", redirect: "error" });
  if (!response.ok) throw Error();
  return response.arrayBuffer();
}

async function key() {
  // Static hosts may serve the .gz file verbatim or as Content-Encoding:
  // gzip. Pin either representation before passing it to the verifier.
  const bytes = await asset(circuitUrl);
  const digest = bytesToHex(new Uint8Array(await crypto.subtle.digest("SHA-256", bytes)));
  let circuit: Uint8Array;
  if (digest === "364053a3417e04d170b208945eafbe7c31a7e2bc07938660aa6eaf06502adf69") {
    const stream = new Blob([bytes]).stream().pipeThrough(new DecompressionStream("gzip"));
    circuit = new Uint8Array(await new Response(stream).arrayBuffer());
  } else if (digest === "101bcac940f48ed6443e27242a3e63a6d28fac379823408b674f0c20037f8537") {
    circuit = new Uint8Array(bytes);
  } else throw Error();
  const payload = new Uint8Array(circuit.length + 8);
  new DataView(payload.buffer).setUint32(0, circuit.length, true);
  payload.set(circuit, 4);
  return payload;
}

let modulePromise: Promise<WebAssembly.Module> | undefined;
let keyPromise: Promise<Uint8Array> | undefined;

async function verifier(embedded?: string) {
  const wasm = embedded ? "data:application/wasm;base64," + embedded
    : import.meta.env.BASE_URL + "dregg_explorer.wasm";
  const module = await (modulePromise ??= asset(wasm).then(bytes => WebAssembly.compile(bytes)));
  const instance = await WebAssembly.instantiate(module);
  return instance.exports as unknown as {
    memory: WebAssembly.Memory;
    reserve: (len: number) => number;
    verify_market_claim: (len: number) => number;
    verify_market_quotes: () => number;
    market_quote_output: () => number;
  };
}

async function quotes(file: File, pin: string, embedded?: string) {
  if (!file.size || file.size > 1_100_000) return { error: "Rejected. Choose one .bids file up to 1.1 MB." };
  const bytes = await file.arrayBuffer();
  const digest = bytesToHex(new Uint8Array(await crypto.subtle.digest("SHA-256", bytes)));
  if (pin && digest !== pin) return { error: "Rejected. The file does not match the buyer pin." };
  const api = await verifier(embedded);
  const ptr = api.reserve(bytes.byteLength);
  if (!ptr) return { error: "Rejected. Invalid quote file length." };
  new Uint8Array(api.memory.buffer, ptr, bytes.byteLength).set(new Uint8Array(bytes));
  // Rust verifies the signed offers and renders the exact plan it checked.
  // Verification may grow Wasm memory, so read through a fresh view.
  const length = api.verify_market_quotes();
  if (length <= 0) return { error: "Rejected. Could not verify the quote file and its signed offers." };
  const output = api.market_quote_output();
  if (!output || length > 128 * 1024) throw Error();
  const text = new TextDecoder("utf-8", { fatal: true }).decode(new Uint8Array(api.memory.buffer, output, length));
  return { digest, text };
}

async function replay(files: File[], embedded?: string) {
  const [api, vk] = await Promise.all([verifier(embedded), keyPromise ??= key()]);
  const claims = [];
  for (const file of files) {
    self.postMessage({ progress: `Checking claim ${claims.length + 1} of ${files.length}…` });
    const claim = new Uint8Array(await file.arrayBuffer());
    const ptr = api.reserve(claim.length + vk.length);
    if (!ptr) throw Error();
    const input = new Uint8Array(api.memory.buffer, ptr, claim.length + vk.length);
    input.set(claim);
    input.set(vk, claim.length);
    const result = api.verify_market_claim(claim.length);
    if (result === -5) throw Error();
    if (result !== 0) {
      const reason = result === -1 ? "Invalid claim length."
        : result === -2 ? "Expected one D12 Everyday80 workshop proof."
        : result === -3 ? "Check the statement, workshop scope and slot 500 expiry."
        : result === -4 ? "Delivery messages do not match."
        : "Proof verification failed.";
      return { error: `Rejected claim ${claims.length + 1}. ${reason}` };
    }
    // Only label authenticated words. A timeout also has a refund
    // commitment, so the settlement mode takes precedence over change.
    const refund = claim[168] === 1;
    const change = claim.subarray(128, 160).some(Boolean);
    claims.push({
      kind: refund ? "Timeout refund" : change ? "Worker payment and buyer change" : "Worker payment",
      channel: bytesToHex(claim.subarray(64, 96)),
      statement: bytesToHex(claim.subarray(240, 272)),
    });
  }
  const [a, b] = claims;
  const comparison = !a || !b ? "" : a.channel !== b.channel ? "Different channel nullifiers."
    : a.statement === b.statement ? "Same statement. Count this claim once."
    : "Competing claims share a nullifier. At most one can settle. Check the accepted ledger head.";
  return { claims, comparison };
}

type Check = { files: File[]; wasm?: string } | { quotes: File; pin: string; wasm?: string };

self.onmessage = ({ data }: MessageEvent<Check>) => {
  const check = "quotes" in data ? quotes(data.quotes, data.pin, data.wasm) : replay(data.files, data.wasm);
  check.then(
    result => self.postMessage(result),
    () => self.postMessage({ unavailable: true, error: "Could not run the local verifier. Check that the workbench assets are available." }),
  );
};
