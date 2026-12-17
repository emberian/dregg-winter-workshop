// The explorer, Research and object browser share this in-memory representation.
// A portable file contains public evidence only. Executable verifier code always
// comes from the application, never the file or a URL named in the file.
import { checkSignatures } from "./transaction-signature";
import { sha256 } from "@noble/hashes/sha2.js";
import { base64ToBytes, bytesToBase64, bytesToHex, hexToBytes, textBytes } from "./encoding";
import { deployment, DEVNET_GENESIS, PROGRAM, VERIFIER, type Deployment } from "./pool5-deployment";
import { capturedCosts, indexedStatement, inspect, inspectTransfer, pathRoot, POOL, SAMPLE, TRANSFER,
  type Account, type Capture, type Event, type Tx } from "./coreceipt";
import { inspectPayword, PAYWORD } from "./payword-statement";
import { hasCapturedProofs, proofKey, proofAsset as asset, capturedProofs, FUNDED_SWAP, liveProofs, type ProofStage } from "./proof-history";
import { DreggFiApi } from "./api";
import type { Archive } from "./stage";
import { replay } from "./replay-proof";
import { solanaDeployment } from "./site";

export type Evidence = { active?: Deployment; paths?: Capture["path"][] } &
  Pick<Capture, "transaction" | "pool"> & Partial<Pick<Capture, "path" | "leaf" | "history">>;
export type ProofEvidence = {
  kind: ProofStage["kind"]; stage: string; receipt: string; words: Uint8Array;
  proof?: Uint8Array; vk?: Uint8Array; key?: string; archive?: Archive; history?: Event[];
};
// Verifier log order. A funded swap closes the funding stage before the fill.
export type EvidenceBundle = { signature: string; data: Evidence; proofs: ProofEvidence[] };

const hash = (b: Uint8Array) => bytesToHex(sha256(b));
const signaturePattern = /^[1-9A-HJ-NP-Za-km-z]{86,88}$/;
const natural = (n: number) => Number.isSafeInteger(n) && n >= 0;
function check(ok: unknown, message: string): asserts ok {
  if (!ok) throw Error(message);
}
export function readStatement({transaction, pool, active}: Evidence, sig: string) {
  return (active && (inspectTransfer(transaction, pool, sig, active) ?? inspectPayword(transaction, pool, sig, active)))
    ?? inspect(transaction, pool, sig, active);
}
function statements(data: Evidence, signature: string) {
  const f = readStatement(data, signature);
  const kind = "outputs" in f ? "transfer" : "mode" in f ? "payword" : "fill";
  const result: ProofEvidence[] = [{ kind, stage: f.stage, receipt: f.receipt, words: f.words }];
  if ("funding" in f && f.funding) result.unshift({ kind: "funding", ...f.funding });
  return result;
}

function checkPaths(data: Evidence, signature: string) {
  const f = readStatement(data, signature);
  if ("outputs" in f) {
    check(!data.path && data.leaf === undefined && (!data.paths || (data.paths.length === 2 &&
      f.outputs.every((cm, i) => pathRoot(cm, f.first + i, data.paths![i]!) === f.pool.root))),
      "Transfer opening differs from the snapshot.");
  } else {
    check(!data.paths && (data.leaf === undefined ? !data.path : data.path && data.leaf < f.pool.count &&
      pathRoot(f.proceeds, data.leaf, data.path) === f.pool.root), "Output opening differs from the snapshot.");
  }
}

function complete(data: Evidence, signature: string, stages: ProofStage[]) {
  const {transaction: t} = data;
  checkSignatures(t);
  checkPaths(data, signature);
  const inputs = statements(data, signature);
  check(stages.length === inputs.length, "Expected every verifier stage in log order.");
  const proofs = inputs.map((p, i) => {
    const {stage, kind, receipt, proof, vk, archive, history, key} = stages[i]!;
    check(/^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(key), "Invalid verifier key account.");
    check(stage === p.stage && kind === p.kind && receipt === p.receipt, "Stage differs from the transaction.");
    const expectedLength = new DataView(hexToBytes(receipt, 80).buffer).getUint32(76, true);
    check(proof.length === expectedLength && hash(proof) === archive.sha256, "Proof length or digest mismatch.");
    const indexed = indexedStatement(p.words);
    check(bytesToHex(proof.subarray(0, 6)) === "534c41420201" &&
      indexed.every((b, i) => proof[44+i] === b), "SLAB public inputs differ from the transaction.");
    check(vk.length && proof.length + vk.length + 80 <= 8388608, "Key and proof exceed the local verifier limit.");
    const {rows} = archive;
    check(history.length > 0 && history.length <= 1000 && rows.length === history.length &&
      history.at(-1)?.signature === signature && history.at(-1)?.slot === t.slot &&
      history.at(-1)?.blockTime === t.blockTime &&
      new Set(history.map(e => e.signature)).size === history.length &&
      history.every((e, i) => signaturePattern.test(e.signature) && natural(e.blockTime) &&
        natural(e.slot) && e.slot >= (history[i - 1]?.slot ?? 0)), "Invalid stage history.");
    const { accountKeys } = t.transaction.message;
    const loaded = t.meta.loadedAddresses;
    const index = [...accountKeys, ...(loaded?.writable ?? []), ...(loaded?.readonly ?? [])].indexOf(stage);
    check(index >= 0 && rows.at(-2)?.stage === t.meta.preBalances[index] && rows.at(-1)?.stage === 0,
      "Stage balance differs from the settlement.");
    check(rows.at(-1)?.end === proof.length && rows.at(-1)?.fee === t.meta.fee &&
      rows.at(-1)?.cu === t.meta.computeUnitsConsumed && rows.at(-1)?.phase === "settle" &&
      rows.every((r, i) => natural(r.cu) && natural(r.fee) && (r.stage === undefined || natural(r.stage)) &&
        ["init", "upload", "freeze", "verify", "settle"].includes(r.phase) &&
        natural(r.end) && r.end >= (rows[i-1]?.end ?? 0)), "Invalid upload or cost record.");
    if (signature === SAMPLE) check(capturedCosts(history, archive, t.meta.fee), "Swap archive differs from the capture.");
    return { ...p, proof, vk, archive, history, key };
  });
  return { signature, data: {...data, history: stages.at(-1)!.history}, proofs };
}

const schema = "dreggfi/solana-evidence/v1";
export const evidenceLimit = 32 * 1024 * 1024;
function binary(bytes: Uint8Array) {
  return { byteLength: bytes.length, sha256: hash(bytes), base64: bytesToBase64(bytes) };
}
function encodeStage(p: ProofEvidence) {
  check(p.proof && p.vk && p.key && p.archive && p.history, "Recover the proof bytes before exporting.");
  return {
    kind: p.kind, stage: p.stage, receiptHex: p.receipt, keyAccount: p.key,
    statement: { rootHex: p.receipt.slice(80, 144), wordsLE64Hex: bytesToHex(p.words).match(/.{16}/g)! },
    history: p.history, archive: p.archive, proof: binary(p.proof), key: binary(p.vk),
  };
}
function payload({signature, data, proofs}: EvidenceBundle) {
  const {active, transaction, pool, path, leaf, paths} = data;
  const status = active ? {
    network: "solana-devnet", dreggfi_program_id: PROGRAM, dsig_verifier_program_id: VERIFIER,
    pool_id: bytesToHex(active.id), pool_scope: active.scope, pool5_pda: active.address,
  } : undefined;
  return {schema, genesis: DEVNET_GENESIS, signature, status, transaction, pool, path, leaf, paths,
    proofs: proofs.map(encodeStage)};
}
export function encodeEvidence(bundle: EvidenceBundle) {
  const data = payload(bundle);
  return JSON.stringify({...data, sha256: hash(textBytes(JSON.stringify(data)))});
}
export async function decodeEvidence(input: string, signal?: AbortSignal): Promise<EvidenceBundle> {
  check(input.length <= evidenceLimit, "Evidence file too large.");
  const doc = JSON.parse(input);
  const {sha256: checksum, ...body} = (doc.evidence ?? doc) as ReturnType<typeof payload> & {sha256: string};
  check(body.schema === schema && body.genesis === DEVNET_GENESIS && signaturePattern.test(body.signature),
    "Expected a DreggFi Devnet proof JSON file.");
  check(hash(textBytes(JSON.stringify(body))) === checksum, "Evidence checksum mismatch.");
  const { signature, status, pool, transaction, paths, path, leaf } = body;
  check((signature === SAMPLE) === (status === undefined), "Wrong Pool5 deployment for this transaction.");
  const data: Evidence = {transaction, pool, ...(status && {active: deployment(status)}),
    ...(paths && { paths }), ...(path && {path}), ...(leaf !== undefined && {leaf})};
  check(Array.isArray(body.proofs) && [1, 2].includes(body.proofs.length), "Unexpected proof count.");
  function decode(blob: ReturnType<typeof binary>) {
    const bytes = base64ToBytes(blob.base64);
    check(bytes.length === blob.byteLength && hash(bytes) === blob.sha256, "Binary length or digest mismatch.");
    return bytes;
  }
  const stages = body.proofs.map(p => ({
    stage: p.stage, kind: p.kind, receipt: p.receiptHex, proof: decode(p.proof), vk: decode(p.key),
    history: p.history, archive: p.archive, key: p.keyAccount,
  }));
  const bundle = complete(data, signature, stages);
  // Reconstruct all fields, including every word, from the signed instruction.
  // The checksum is a corruption detector. Verification below binds the proof.
  check(JSON.stringify(payload(bundle)) === JSON.stringify(body), "Statement or metadata mismatch.");
  for (const p of bundle.proofs) {
    const code = await verifyProof(p, signal);
    check(code === 0, p.kind + " proof rejected by the verifier (code " + code + ").");
  }
  return bundle;
}

// Keep one trusted worker and module available while the page is open. All
// calls instantiate a fresh verifier. Message channels keep replies separate.
let wasm: Promise<Uint8Array<ArrayBuffer>> | undefined;
let worker: Worker | undefined;
export function prepareVerifier() {
  if (!worker && typeof Worker !== "undefined" && !window.DREGG_FILES) {
    if (window.transferPack) {
      const url = URL.createObjectURL(new Blob([window.transferPack.worker], {type:"text/javascript"}));
      worker = new Worker(url);
      URL.revokeObjectURL(url);
    } else {
      worker = new Worker(new URL("./explorer-worker.ts", import.meta.url), {type: "module"});
    }
  }
  return wasm ??= asset("dregg_explorer.wasm").catch(e => { wasm = undefined; throw e; });
}
export async function verifyProof(p: ProofEvidence, signal?: AbortSignal): Promise<number> {
  check(p.proof && p.vk, "Proof and verification key required.");
  check(p.receipt.slice(148, 150) === "01", "Local replay supports Everyday80 proofs.");
  const bytes = await prepareVerifier();
  signal?.throwIfAborted();
  const {proof, vk, receipt} = p;
  if (!worker) return replay(bytes, receipt, vk, proof);
  const w = worker;
  return new Promise((resolve, reject) => {
    const {port1, port2} = new MessageChannel();
    const timer = setTimeout(failed, 30000);
    function close() {
      clearTimeout(timer);
      signal?.removeEventListener("abort", aborted);
      w.removeEventListener("error", failed);
      port1.close();
    }
    function aborted() { close(); reject(signal?.reason); }
    function failed() {
      close();
      if (w === worker) { w.terminate(); worker = undefined; }
      reject(Error("Local verifier unavailable."));
    }
    w.addEventListener("error", failed);
    signal?.addEventListener("abort", aborted);
    port1.onmessage = ({data}) => {
      close();
      if (data.error) reject(Error(data.error));
      else resolve(data.code);
    };
    w.postMessage({wasm: bytes, receipt, vk, proof}, [port2]);
  });
}

const transferCapture = "836cc9af24877cdfb2fdaafc7d13b1bc8ccf922d80c19203b619ee0e6768df69";
export const examples = [TRANSFER, SAMPLE, FUNDED_SWAP, PAYWORD];
export const archived = (sig: string) => examples.includes(sig) || hasCapturedProofs(sig);
async function capture(sig: string) {
  if (sig !== TRANSFER && sig !== SAMPLE) {
    const found = await capturedProofs(sig);
    check(found, "Missing capture.");
    const {stages, ...data} = found;
    return complete(data, sig, stages);
  }
  const name = sig === TRANSFER ? "transfer" : "coreceipt";
  const [bytes, proof, vk, costs] = await Promise.all([
    asset(name + "-devnet.json"), asset(name + "-proof.bin"), proofKey(sig === SAMPLE ? "fill" : "transfer"),
    sig === SAMPLE ? asset("coreceipt-cost.json") : undefined,
  ]);
  if (sig === TRANSFER) check(hash(bytes) === transferCapture, "Transfer evidence checksum mismatch.");
  const json = (b: Uint8Array) => JSON.parse(new TextDecoder().decode(b));
  const {status, transaction, pool, history, path, leaf, paths, archive, key: account} = json(bytes);
  const data: Evidence = { transaction, pool, history, ...(status && { active: deployment(status) }),
    ...(path && { path, leaf }), ...(paths && { paths }) };
  // The historical Pool5 key is pinned by scripts/rebuild-coreceipt.mjs.
  const key = sig === SAMPLE ? "8JSYp6iRPXMTeh1oPDFxZeSNCXXhevjDLgCF1LrHm47X" : account;
  return complete(data, sig, [{ ...statements(data, sig)[0]!, key, history, archive: costs ? json(costs) : archive, proof, vk }]);
}

async function rpc<T>(method: string, ...params: unknown[]): Promise<T> {
  const response = await fetch(solanaDeployment().rpc, {
    method: "POST",
    headers: { "content-type": "application/json" },
    body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
    signal: AbortSignal.timeout(13000),
    credentials: "omit",
  });
  if (!response.ok) throw Error("Devnet RPC HTTP " + response.status);
  const body = await response.json();
  if (!body.result) throw Error("No finalized " + method + " result available");
  return body.result as T;
}

export async function loadEvidence(sig: string, refresh = false): Promise<EvidenceBundle> {
  check(signaturePattern.test(sig), "Enter a Devnet signature for a transfer, swap or PayWord close.");
  const featured = archived(sig);
  if (featured && !refresh) return capture(sig);
  const api = new DreggFiApi(location.origin);
  const active = sig === SAMPLE ? undefined : deployment(await api.status());
  const [transaction, pool] = await Promise.all([
    rpc<Tx>("getTransaction", sig, { encoding: "json", maxSupportedTransactionVersion: 1, commitment: "finalized" }),
    rpc<Account>("getAccountInfo", active?.address ?? POOL, { encoding: "base64", commitment: "finalized" }),
  ]);
  const data: Evidence = { transaction, pool, ...(active ? { active } : {}) };
  const f = readStatement(data, sig);
  const captured = featured && await capture(sig);
  await Promise.allSettled([
    !captured && rpc<(Event & { err: unknown })[]>("getSignaturesForAddress", f.stage, {
      limit: 1000, commitment: "finalized",
    }).then(events => {
      data.history = events.filter(x => x.err === null && x.slot <= transaction.slot).reverse();
    }),
    api.sync("outputs" in f ? f.first : Math.max(0, f.pool.count - 64), 64).then(s => {
      if (s.pool_root !== f.pool.root) return;
      const paths = s.paths as Record<number, Capture["path"]>;
      if ("outputs" in f) {
        const pair = [paths[f.first], paths[f.first + 1]];
        if (pair.every(Boolean)) data.paths = pair as Capture["path"][];
        return;
      }
      const items = s.association_witnesses as { note_cm: string; deposit_leaf_idx: string }[];
      const row = items.find(x => x.note_cm === f.proceeds);
      if (row) {
        const idx = Number(row.deposit_leaf_idx);
        const path = paths[idx];
        if (path) { data.path = path; data.leaf = idx; }
      }
    }),
  ]);
  // Pair fresh paths with an existing proof only if its stage and receipt
  // still correspond to the same signed message.
  if (captured) return complete(data, sig, captured.proofs);
  const proofs = statements(data, sig);
  if (data.history) proofs.at(-1)!.history = data.history;
  return {signature:sig, data, proofs};
}

export async function recoverEvidence(bundle: EvidenceBundle, progress: (done:number,total:number)=>void, signal: AbortSignal) {
  const {data, signature} = bundle;
  check(data.active, "Missing Pool5 deployment.");
  const stages = await liveProofs(data.transaction, data.pool, data.active, progress, signal);
  return complete(data, signature, stages);
}
