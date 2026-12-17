// The Wasm verifier selects every participant, assembles signing messages,
// and invokes this worker only for BLS12-381 operations.
import { bls12_381 as curve } from "@noble/curves/bls12-381.js";
import { bytesToHex } from "@noble/hashes/utils.js";
import { equalBytes } from "@noble/curves/utils.js";
import { sha256 } from "@noble/hashes/sha2.js";

const dst = "BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_";
const bls = curve.longSignatures;
type PublicKey = ReturnType<typeof curve.G1.Point.fromBytes>;
type Input = { mode: number; wasm: ArrayBuffer; evidence: ArrayBuffer; anchor?: unknown };

// An Ethereum check reads {anchor, evidence}: the receiver's starting point
// and the untouched capture. The report digest names the capture alone.
async function verify({ mode, wasm, evidence, anchor }: Input) {
  const file = new Uint8Array(evidence);
  const source = anchor === undefined ? file : new TextEncoder().encode(JSON.stringify({
    anchor, evidence: JSON.parse(new TextDecoder("utf-8", { fatal: true }).decode(file)),
  }));
  const wasmDigest = bytesToHex(sha256(new Uint8Array(wasm)));
  const cache = new Map<string, PublicKey>();
  let api: { memory: WebAssembly.Memory; check(mode: number, length: number): number };
  let answer: string | undefined;
  let signatures = 0;
  let roster = 0;
  const step = (text: string) => postMessage({ step: text });
  const span = (pointer: number, length: number) => new Uint8Array(api.memory.buffer, pointer, length);
  function key(raw: Uint8Array): PublicKey {
    const id = bytesToHex(raw);
    const known = cache.get(id);
    if (known) return known;
    const point = curve.G1.Point.fromBytes(raw);
    point.assertValidity();
    if (point.is0() || !equalBytes(point.toBytes(), raw)) throw Error("Invalid committee key");
    cache.set(id, point);
    return point;
  }
  function keys(pointer: number, count: number) {
    if (count < 1 || count > 512) throw Error("Committee width");
    // A committee can repeat a key. Never deduplicate the signed positions.
    return Array.from({ length: count }, (_, i) => key(span(pointer + i * 48, 48)));
  }
  function signature(points: PublicKey[], message: Uint8Array, pointer: number) {
    const raw = span(pointer, 96);
    const sig = bls.Signature.fromBytes(raw);
    sig.assertValidity();
    const pk = bls.aggregatePublicKeys(points);
    if (sig.is0() || pk.is0() || !equalBytes(bls.Signature.toBytes(sig), raw)) return 0;
    const ok = bls.verify(sig, bls.hash(message, dst), pk);
    if (ok) signatures++;
    return Number(ok);
  }
  step("Opening the recorded evidence…");
  const { instance } = await WebAssembly.instantiate(wasm, {
    desk: {
      read(ptr: number, len: number) {
        if (len !== source.length) return 0;
        span(ptr, len).set(source);
        return len;
      },
      report(ptr: number, len: number) {
        answer = new TextDecoder("utf-8", { fatal: true }).decode(span(ptr, len));
      },
      valid_eth(ptr: number, count: number) {
        step("Checking 512 keys in the " + (++roster === 1 ? "current" : "next") + " committee…");
        return Number(count === 512 && keys(ptr, count).length === count);
      },
      verify_eth(ptr: number, count: number, msg: number, sig: number) {
        step("Verifying the aggregate for " + count + " signing positions…");
        return signature(keys(ptr, count), span(msg, 32), sig);
      },
      verify_votor(ptr: number, msg: number, length: number, sig: number) {
        if (length !== 43) return 0;
        step("Checking the Votor certificate and frozen bank at slot " +
          new DataView(api.memory.buffer, msg + 1, 8).getBigUint64(0, true) + "…");
        return signature([key(span(ptr, 48))], span(msg, length), sig);
      },
    },
  });
  api = instance.exports as unknown as typeof api;
  const ok = api.check(mode, source.byteLength);
  const report = answer && JSON.parse(answer);
  if (ok !== 1 || !report || report.error) throw Error(report?.error || "Incomplete evidence");
  const expected = mode === 0 ? report.updates.length : mode === 1 ? 1 : 2;
  if (signatures < expected) throw Error("Missing signature checks");
  postMessage({ report, signatures, wasmDigest, digest: bytesToHex(sha256(file)), bytes: file.length });
}

self.onmessage = (event: MessageEvent<Input>) => {
  void verify(event.data).catch(e => postMessage({ error: e instanceof Error ? e.message : "Verification failed" }));
};
