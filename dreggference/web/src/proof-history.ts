// Read a closed proof from the verifier's instructions. Once the stage is
// gone its account cannot supply these bytes. Both the offline builder and
// live browser use this reader and check every signed transaction.
import { sha256 } from "@noble/hashes/sha2.js";
import { base58ToBytes, base64ToBytes, bytesToHex as hex, hexToBytes, textBytes } from "./encoding";
import { inspect, inspectTransfer, type Account, type Event, type Tx, type Step } from "./coreceipt";
import { inspectPayword } from "./payword-statement";
import { deployment, programAddress, VERIFIER, type Deployment } from "./pool5-deployment";
import { checkSignatures } from "./transaction-signature";
import type { Archive } from "./stage";
import captures from "./proof-captures.json";

export const FUNDED_SWAP = "4HZq8bYi6fxFcufVRE9G7CHCnmGaBE1Jdt7PgeGgmpzNdS1ahR7Fn4MjkpgiyHhTxu9zxAT9PBcgAuXoxgp6Aw5i";

type Reference = { kind: "transfer" | "funding" | "fill" | "payword"; stage: string; receipt: string };
type StageInfo = Reference & { key: string; history: Event[]; archive: Archive };
export type ProofStage = StageInfo & { proof: Uint8Array; vk: Uint8Array };
type RecordSet = {
  transaction: Tx; pool: Account; active: Deployment; stages: ProofStage[];
  paths?: Step[][]; path?: Step[]; leaf?: number;
};
type Progress = (done: number, total: number) => void;
type HistoryRow = Event & {err: unknown; confirmationStatus: string};
type Reader = {
  events: (stage: string) => Promise<HistoryRow[]>;
  transaction: (signature: string) => Promise<Tx>;
};
function check(ok: unknown, message: string): asserts ok {
  if (!ok) throw Error(message);
}
const hash = (data: Uint8Array) => hex(sha256(data));
const natural = (n: number) => Number.isSafeInteger(n) && n >= 0;
const u32 = (b: Uint8Array, i: number) => new DataView(b.buffer, b.byteOffset, b.byteLength).getUint32(i, true);

function references(tx: Tx, pool: Account, active: Deployment): Reference[] {
  const sig = tx.transaction.signatures[0]!;
  const f = inspectTransfer(tx, pool, sig, active) ?? inspectPayword(tx, pool, sig, active)
    ?? inspect(tx, pool, sig, active);
  check(tx.slot <= f.pool.slot && f.tier === 1, "Expected a finalized Everyday80 statement.");
  const kind = "outputs" in f ? "transfer" : "mode" in f ? "payword" : "fill";
  const stages: Reference[] = [{kind, stage: f.stage, receipt: f.receipt}];
  if ("funding" in f && f.funding) {
    stages.unshift({kind: "funding", stage: f.funding.stage, receipt: f.funding.receipt});
  }
  return stages;
}

// getSignaturesForAddress is newest first. Ignore failed transactions and
// later uses of the address, even in the same slot. Require the actual close.
function throughClose(rows: HistoryRow[], close: Tx): Event[] {
  const at = rows.findIndex(e => e.signature === close.transaction.signatures[0]);
  check(at >= 0 && rows.length <= 1000 && rows[at]!.err === null, "Missing stage close in finalized history.");
  const history = rows.slice(at).filter(e => e.err === null).reverse();
  check(history.length > 1 && new Set(history.map(e => e.signature)).size === history.length &&
    history.every((e, i) => e.confirmationStatus === "finalized" && /^[1-9A-HJ-NP-Za-km-z]{86,88}$/.test(e.signature) &&
      natural(e.blockTime) && natural(e.slot) && e.slot >= (history[i - 1]?.slot ?? 0)),
    "Incomplete or unordered verifier history.");
  return history.map(({signature, slot, blockTime}) => ({signature, slot, blockTime}));
}

async function recover(ref: Reference, history: Event[], read: Reader["transaction"]) {
  const {stage, receipt} = ref;
  const body = hexToBytes(receipt, 80), length = u32(body, 76);
  check(body[74] === 1 && length >= 64 && length <= 655360, "Unsupported proof tier or length.");
  const proof = new Uint8Array(length), rows: Archive["rows"] = [];
  let key = "", writer = "", cursor = 0, compact = false, frozen = false, finalCrank = false;
  for (const [i, event] of history.entries()) {
    const tx = await read(event.signature);
    check(tx.transaction.signatures[0] === event.signature && tx.slot === event.slot &&
      tx.blockTime === event.blockTime && tx.meta.err === null, "Stage transaction differs from history.");
    const data = checkSignatures(tx);
    const {meta} = tx, m = tx.transaction.message, l = meta.loadedAddresses;
    const keys = [...m.accountKeys, ...(l?.writable ?? []), ...(l?.readonly ?? [])];
    const index = keys.indexOf(stage);
    const balance = meta.postBalances[index]!;
    const last = i === history.length - 1;
    check(index >= 0 && meta.preBalances[index] === (rows.at(-1)?.stage ?? 0) &&
      natural(balance) && (balance === 0) === last && natural(meta.fee) && natural(meta.computeUnitsConsumed),
      "Inconsistent verifier balances or costs.");
    let phase = "";
    for (const [j, ix] of m.instructions.entries()) {
      if (keys[ix.programIdIndex] !== VERIFIER) continue;
      const a = ix.accounts.map(k => keys[k]!);
      const b = data[j]!;
      const signed = ix.accounts[0]! < m.header.numRequiredSignatures;
      switch (b[0]) {
        case 3: { // OP_INIT_STAGE
          check(!writer && signed && a.length === 4 && a[2] === stage && a[3] === "11111111111111111111111111111111" &&
            (b.length === 72 || (b.length === 73 && [1, 2].includes(b[72]!))) &&
            hex(b.subarray(33, 68)) === receipt.slice(80, 150) && u32(b, 68) === length,
            "Stage initialization differs from the receipt.");
          writer = a[0]!;
          key = a[1]!;
          const address = programAddress(VERIFIER, textBytes("pq-zk-stage"), base58ToBytes(writer), b.slice(1, 33));
          check(key && base58ToBytes(key).length === 32 && hex(address) === hex(base58ToBytes(stage)),
            "Invalid verifier key or stage address.");
          compact = b.length === 73;
          phase = "init";
          break;
        }
        case 4: { // OP_WRITE_STAGE. A five-byte instruction only grows the account.
          check(writer && signed && a.length === 2 && a[0] === writer && a[1] === stage &&
            b.length >= 5 && b.length <= 3805 && (!frozen || (compact && b.length > 5)),
            "Invalid stage write.");
          if (b.length === 5) { phase ||= "init"; break; }
          check(u32(b, 1) === cursor && cursor + b.length - 5 <= length, "Missing or overlapping proof bytes.");
          proof.set(b.subarray(5), cursor);
          cursor += b.length - 5;
          phase = "upload";
          break;
        }
        case 5: // Compact PayWord stages freeze an 8192-byte prefix. Subsequent
          // writes fill retired scratch while the verifier processes earlier bytes.
          check(writer && signed && !frozen && b.length === 1 && a.length === 3 && a[0] === writer &&
            a[1] === key && a[2] === stage && (compact ? cursor >= 8192 : cursor === length),
            "Invalid freeze or incomplete proof prefix.");
          frozen = true;
          phase = "freeze";
          break;
        case 6:
          check(frozen && (b.length === 2 || b.length === 4) && a.length === 2 && a[0] === key && a[1] === stage,
            "Verification step refers to the wrong key or stage.");
          finalCrank = cursor === length;
          phase = "verify";
          break;
        default: throw Error("Unsupported verifier instruction.");
      }
    }
    if (last) {
      // inspect* already checked the inner verifier close and receipt. The last
      // PayWord verification step may share the settlement transaction.
      check(finalCrank && cursor === length, "Incomplete proof at stage close.");
      phase = "settle";
    }
    check(phase, "Missing verifier instructions.");
    rows.push({stage: balance, phase, cu: meta.computeUnitsConsumed, fee: meta.fee, end: cursor});
  }
  return {...ref, key, history, archive: {rows, sha256: hash(proof)}, proof};
}

export async function recoverProofs(tx: Tx, pool: Account, active: Deployment, reader: Reader, progress?: Progress) {
  const refs = references(tx, pool, active);
  const histories: Event[][] = [];
  for (const {stage} of refs) histories.push(throughClose(await reader.events(stage), tx));
  const total = histories.reduce((n, h) => n + h.length - 1, 0);
  let done = 0;
  progress?.(done, total);
  const stages = [];
  for (const [i, ref] of refs.entries()) {
    stages.push(await recover(ref, histories[i]!, async sig => {
      if (sig === tx.transaction.signatures[0]) return tx;
      const row = await reader.transaction(sig);
      progress?.(++done, total);
      return row;
    }));
  }
  return stages;
}

export async function proofAsset(name: string, signal?: AbortSignal): Promise<Uint8Array<ArrayBuffer>> {
  const files = typeof window !== "undefined" && (window.transferPack?.files ?? window.DREGG_FILES);
  if (files) {
    check(files[name], name + " absent from this pack.");
    return base64ToBytes(files[name]).slice();
  }
  const r = await fetch("/" + name + (name.endsWith(".wasm") ? "?sbf=1" : ""), signal ? {signal} : {});
  check(r.ok && !r.headers.get("content-type")?.includes("text/html"), name + " unavailable.");
  return new Uint8Array(await r.arrayBuffer());
}

const keys = {
  transfer: ["transfer-vk.bin", "35567262132bf308eb58bdf177ad8e43300f51487c31adc801f92f0b3c20b035"],
  fill: ["coreceipt-vk.bin", "2b620bee41a819125e4890998b473da46e67cef7841d376bb0bd11c95948c0bb"],
  funding: ["proofs/funding.wprg.gz", "5f112fda6e6271aa30aa7d7d99673cc63468d0b73638239b14d0ab6dd2459887",
    "2fbd91596fc93f4e86817ab36bf8f43a64f7bd7e4c75a1221d88093a1f90372d"],
  payword: ["proofs/payword.wprg.gz", "364053a3417e04d170b208945eafbe7c31a7e2bc07938660aa6eaf06502adf69",
    "101bcac940f48ed6443e27242a3e63a6d28fac379823408b674f0c20037f8537"],
} as const;
export async function proofKey(kind: Reference["kind"], signal?: AbortSignal) {
  const [name, digest, uncompressed] = keys[kind];
  const file = await proofAsset(name, signal);
  // Vite serves .gz with Content-Encoding: gzip, so fetch decodes it.
  // The static gateway and portable packs supply the original gzip bytes.
  const actual = hash(file);
  check(actual === digest || actual === uncompressed, "Verification key file checksum mismatch.");
  if (!uncompressed) return file;
  // Frozen D12 payload = circuit length, WPRG, zero extra blocks.
  const circuit = actual === uncompressed ? file : new Uint8Array(await new Response(
    new Blob([file]).stream().pipeThrough(new DecompressionStream("gzip")),
  ).arrayBuffer());
  const vk = new Uint8Array(circuit.length + 8);
  new DataView(vk.buffer).setUint32(0, circuit.length, true);
  vk.set(circuit, 4);
  return vk;
}

const pins: Record<string, {name: string; sha256: string}> = captures;
export const hasCapturedProofs = (sig: string) => Object.hasOwn(pins, sig);
export async function capturedProofs(sig: string): Promise<RecordSet | undefined> {
  if (!hasCapturedProofs(sig)) return;
  const pin = pins[sig]!;
  const prefix = "proofs/" + pin.name;
  const bytes = await proofAsset(prefix + ".json");
  check(hash(bytes) === pin.sha256, "Proof history checksum mismatch.");
  const {status, stages: metadata, ...evidence} = JSON.parse(new TextDecoder().decode(bytes));
  const active = deployment(status);
  const refs = references(evidence.transaction, evidence.pool, active);
  check(evidence.transaction.transaction.signatures[0] === sig && metadata.length === refs.length,
    "Capture differs from the selected settlement.");
  const stages = await Promise.all(refs.map(async (ref, i) => {
    const info = metadata[i] as StageInfo;
    check(info.kind === ref.kind && info.stage === ref.stage && info.receipt === ref.receipt,
      "Archived stage differs from the verifier close.");
    const [proof, vk] = await Promise.all([proofAsset(prefix + "-" + ref.kind + ".bin"), proofKey(ref.kind)]);
    check(hash(proof) === info.archive.sha256 && proof.length === u32(hexToBytes(ref.receipt), 76),
      "Proof length or checksum mismatch.");
    return {...info, proof, vk};
  }));
  return {...evidence, active, stages};
}

// Deliberately sequential. The public endpoint throttles getTransaction.
// Visitors opt in, can cancel during backoff, and never need an RPC credential.
export async function liveProofs(tx: Tx, pool: Account, active: Deployment, progress?: Progress, cancel?: AbortSignal) {
  const timeout = AbortSignal.timeout(20 * 60_000);
  const signal = cancel ? AbortSignal.any([cancel, timeout]) : timeout;
  function wait(ms: number) {
    signal.throwIfAborted();
    return new Promise<void>((resolve, reject) => {
      const timer = setTimeout(() => { signal.removeEventListener("abort", abort); resolve(); }, ms);
      function abort() { clearTimeout(timer); reject(signal.reason); }
      signal.addEventListener("abort", abort, { once: true });
    });
  }
  async function rpc<T>(method: string, ...params: unknown[]): Promise<T> {
    for (let attempt = 0; attempt < 4; attempt++) {
      const response = await fetch("https://api.devnet.solana.com", {
        method: "POST", credentials: "omit", referrerPolicy: "no-referrer", redirect: "error",
        signal: AbortSignal.any([signal, AbortSignal.timeout(15000)]),
        headers: {"content-type": "application/json"},
        body: JSON.stringify({jsonrpc: "2.0", method, params, id: 1}),
      });
      if (response.status === 429 || response.status >= 500) {
        if (attempt === 3) break;
        const retry = Number(response.headers.get("retry-after")) || 10;
        await wait(Math.min(30, Math.max(1, retry)) * 1000);
        continue;
      }
      check(response.ok, "Devnet RPC HTTP " + response.status);
      const body = await response.json();
      check(body.id === 1 && !body.error && body.result, "No finalized " + method + " record available.");
      return body.result;
    }
    throw Error("Devnet RPC busy. Try recovery later.");
  }
  const options = {commitment: "finalized"};
  const data = await recoverProofs(tx, pool, active, {
    events: stage => rpc("getSignaturesForAddress", stage, {...options, limit: 1000}),
    transaction: async signature => {
      await wait(1050);
      return rpc("getTransaction", signature, {...options, encoding: "json", maxSupportedTransactionVersion: 1});
    },
  }, progress);
  return Promise.all(data.map(async stage => ({...stage, vk: await proofKey(stage.kind, signal)})));
}
