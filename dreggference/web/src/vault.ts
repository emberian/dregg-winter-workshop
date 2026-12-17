import { keccak_256 } from "@noble/hashes/sha3.js";
import { checkExitPBody } from "./evm-delivered-exit";
import { isScanMemo, scanCandidate } from "./evm-scan-memo";
import { inlineVault, threadedVault } from "./vault-urls";
import {
  bytesToBase64,
  bytesToHex,
  concatBytes,
  packFields,
  randomBytes,
  readU64le,
  textBytes,
  u32le,
  u64le,
  unpackFields,
} from "./encoding";
import { type VaultExports, type VaultFamily, callVault, simd128Active } from "./vault-abi";
import { checkSwapMemos, pool5JoinSplitMemoHash } from "./pool5-discovery";
import type { JoinSplitPlacement, LeafTree } from "./sync";
import type { VaultWorkerRequest, VaultWorkerResponse, VaultWorkerStats } from "./vault-mt.worker";

const NOTE_MAGIC = textBytes("DRGPN5\x01");
const TICK_MAGIC = textBytes("DTIK0001");
/** Pool5 Boolean plan v2, folded S03, log inverse rate 8. */
export const DIRECT_P3_PROGRAM = "0xa949cc51fc1c0e76ccf0689afffb378e29235c07e49bd3fe7c80e4d1b6028d45";

export interface SolanaOrder {
  program: Uint8Array;
  genesis: Uint8Array;
  originPool: Uint8Array;
  chainId: bigint;
  vault: Uint8Array;
  targetPool: Uint8Array;
  spineScope: Uint8Array;
  salt: Uint8Array;
}

function orderFields(order: SolanaOrder) {
  if (order.chainId < 0n || order.chainId >= 1n << 64n) throw new Error("Invalid chain ID");
  return [order.program, order.genesis, order.originPool, u64le(order.chainId).reverse(),
    order.vault, order.targetPool, order.spineScope, order.salt];
}

export interface WalletDescriptor {
  raw: Uint8Array;
  pkPrf: Uint8Array;
  guardianPolicyRoot: Uint8Array;
  ownerRoot: Uint8Array;
  receivePrecommit: Uint8Array;
  dirId: Uint8Array;
  ek1024: Uint8Array;
}

export interface ParsedNote {
  preimage: Uint8Array;
  assetId: Uint8Array;
  amount: bigint;
  ownerRoot: Uint8Array;
  appTag: Uint8Array;
  salt: Uint8Array;
}

export interface QuadPathStep {
  position: number;
  siblings: [Uint8Array, Uint8Array, Uint8Array];
}

/** DRGPN5K amounts are u128, and paths live in the Keccak vault tree. */
export interface EvmNote {
  amount: bigint;
  ownerRoot: Uint8Array;
  salt: Uint8Array;
  appTag?: Uint8Array;
}

export interface EvmInput {
  note: EvmNote;
  index: number;
  path: Uint8Array;
  dummy?: boolean;
}

export interface EvmJoinSplit {
  asset: Uint8Array;
  poolScope: Uint8Array;
  root: Uint8Array;
  inputs: [EvmInput, EvmInput];
  outputs: [EvmNote, EvmNote, EvmNote];
  withdrawal: bigint;
  recipient: Uint8Array;
  memoHash: Uint8Array;
}

function amount128(value: bigint): Uint8Array {
  if (value < 0n || value >= 1n << 128n) throw new Error("Amount outside uint128.");
  const bytes = new Uint8Array(16);
  const v = new DataView(bytes.buffer);
  v.setBigUint64(0, value >> 64n);
  v.setBigUint64(8, value & ((1n << 64n) - 1n));
  return bytes;
}

function evmNoteFields(n: EvmNote): Uint8Array[] {
  return [amount128(n.amount), n.ownerRoot, n.appTag ?? new Uint8Array(32), n.salt];
}

function evmJoinSplitFields(input: EvmJoinSplit): Uint8Array[] {
  return [
    input.asset, input.poolScope, input.root,
    ...input.inputs.flatMap(i => [
      ...evmNoteFields(i.note), Uint8Array.of(Number(i.dummy ?? false)),
      u64le(BigInt(i.index)), i.path,
    ]),
    ...input.outputs.flatMap(evmNoteFields), amount128(input.withdrawal),
    input.recipient, input.memoHash,
  ];
}

export interface VaultInput {
  note: Uint8Array;
  isDummy: boolean;
  leafIndex: bigint;
  path: QuadPathStep[];
}

export interface DiscoveredNote extends ParsedNote {
  memoIndex: number;
  leafIndex: bigint;
  commitment: Uint8Array;
  nullifier: Uint8Array;
  appMetadata: Uint8Array;
}

export interface CoReceiptTermsInput {
  sellMint: Uint8Array;
  buyMint: Uint8Array;
  totalSell: bigint;
  startMinBuy: bigint;
  endMinBuy: bigint;
  auctionStartSlot: bigint;
  auctionEndSlot: bigint;
  expirySlot: bigint;
  minLot: bigint;
  receivePrecommit: Uint8Array;
  ownerRoot: Uint8Array;
  nonce: Uint8Array;
}

export interface CoReceiptProveInput {
  depth: number;
  tier: number;
  poolRoot: Uint8Array;
  poolScope: Uint8Array;
  inputs: [VaultInput, VaultInput];
  terms: Uint8Array;
  fillSecret: Uint8Array;
  orderSalt: Uint8Array;
  changeNote: Uint8Array;
  feeNote: Uint8Array;
  binding: Uint8Array;
  entropy: Uint8Array;
}

export interface JoinSplitProveInput {
  /** The native Solana verifier freezes oversized keys in two segments. */
  settlement?: "direct_l1" | "layerless_spine";
  depth: number;
  tier: number;
  poolRoot: Uint8Array;
  poolScope: Uint8Array;
  assetId: Uint8Array;
  inputs: [VaultInput, VaultInput];
  busSalts: [Uint8Array, Uint8Array];
  outNotes: [Uint8Array, Uint8Array];
  recipient: Uint8Array;
  relayer: Uint8Array;
  relayerFee: bigint;
  publicWithdrawAmount: bigint;
  targetChainScope: Uint8Array;
  memos: Uint8Array[];
  entropy: Uint8Array;
}

export interface PoiWitnessInput {
  isDummy: boolean;
  noteCommitment: Uint8Array;
  depositLeafIndex: bigint;
  busSalt: Uint8Array;
  associationLeafIndex: bigint;
  cleanPath: QuadPathStep[];
  badGapLow: bigint;
  badGapHigh: bigint;
  gapSlotIndex: bigint;
  gapPath: QuadPathStep[];
}

export interface PoiProveInput {
  depth: number;
  poolScope: Uint8Array;
  cleanAssociationRoot: Uint8Array;
  badGapRoot: Uint8Array;
  mode: "CleanInclusion" | "BadGapExclusion" | "Both";
  witnesses: [PoiWitnessInput, PoiWitnessInput];
  entropy: [Uint8Array, Uint8Array];
}

/** Both inputs' association statements, proven as one batch for the Solana verifier. */
export interface AssociationProveInput {
  depth: number;
  tier: number;
  poolScope: Uint8Array;
  cleanAssociationRoot: Uint8Array;
  badGapRoot: Uint8Array;
  witnesses: [PoiWitnessInput, PoiWitnessInput];
  entropy: Uint8Array;
}

/** The receipt opcode 121 consumes beside the JoinSplit's opcode 103. */
export interface AssociationProof {
  vkDigest: Uint8Array;
  statementsRoot: Uint8Array;
  batchCount: number;
  tier: number;
  proofBytes: Uint8Array;
  depth: number;
  cleanAssociationRoot: Uint8Array;
  badGapRoot: Uint8Array;
}

/** Local benchmark and preferred Pool5 demo tier. Existing relay pins still apply. */
export const WALLET_PROOF_TIER = 1;

export function walletProofTier(minimum: unknown, requestStandard: boolean): 1 | 2 {
  if (minimum === undefined || minimum === "Standard128") return 2;
  if (minimum !== "Everyday80") throw new Error("Unsupported relay proof tier.");
  return requestStandard ? 2 : WALLET_PROOF_TIER;
}

export type EvmSchedule = "fast" | "small" | "quarter" | "quarter-everyday";
export const EVM_DEMO_SCHEDULE = "quarter-everyday" as const;
const EVM_SCHEDULES: Record<EvmSchedule, { tag: number; magic: string; tier: string }> = {
  fast: { tag: 0, magic: "JSPF", tier: "Standard128" },
  small: { tag: 1, magic: "JSPF", tier: "Standard128" },
  quarter: { tag: 2, magic: "JSPQ", tier: "Standard128" },
  "quarter-everyday": { tag: 3, magic: "JSPE", tier: "Everyday80" },
};

export function evmProfile(schedule: EvmSchedule) {
  if (!Object.hasOwn(EVM_SCHEDULES, schedule)) throw new Error("Unknown EVM proof schedule.");
  return EVM_SCHEDULES[schedule];
}

export interface SpendProof {
  vkDigest: Uint8Array;
  statementsRoot: Uint8Array;
  statement: Record<string, string>;
  proofBytes: Uint8Array;
  batchCount: number;
  tier: number;
}

export interface JoinSplitProof extends SpendProof {
  memoHash: Uint8Array;
}

export interface ScopedViewingKeyExport {
  format: string;
  read_only: boolean;
  vk_audit: string;
  pk_prf: string;
  dir_id: string;
  scope: {
    scope_id: string;
    epoch_start: string;
    epoch_end: string;
    allow_incoming: boolean;
    allow_outgoing: boolean;
  };
}

export interface PaywordTick {
  wire: Uint8Array;
  tabId: Uint8Array;
  allowanceId: Uint8Array;
  tick: number;
  preimage: Uint8Array;
}

function equalBytes(left: Uint8Array, right: Uint8Array): boolean {
  return left.length === right.length && left.every((byte, index) => byte === right[index]);
}

function expectLength(bytes: Uint8Array, length: number, label: string): Uint8Array {
  if (bytes.length !== length) throw new Error(`${label} must be ${length} bytes.`);
  return bytes;
}

function fieldsExactly(bytes: Uint8Array, count: number, label: string): Uint8Array[] {
  const fields = unpackFields(bytes);
  if (fields.length !== count) throw new Error(`${label} returned ${fields.length} fields instead of ${count}.`);
  return fields;
}

function descriptorFromFields(fields: Uint8Array[]): WalletDescriptor {
  if (fields.length !== 6) throw new Error("Malformed wallet descriptor.");
  const [pkPrf, guardianPolicyRoot, ownerRoot, receivePrecommit, dirId, ek1024] = fields;
  expectLength(pkPrf!, 32, "pk_prf");
  expectLength(guardianPolicyRoot!, 32, "guardian policy root");
  expectLength(ownerRoot!, 32, "ownerRoot5");
  expectLength(receivePrecommit!, 32, "receive precommit");
  expectLength(dirId!, 32, "directory ID");
  expectLength(ek1024!, 1568, "ML-KEM-1024 encapsulation key");
  return {
    raw: concatBytes(pkPrf!, guardianPolicyRoot!, ownerRoot!, receivePrecommit!, dirId!, ek1024!),
    pkPrf: pkPrf!, guardianPolicyRoot: guardianPolicyRoot!, ownerRoot: ownerRoot!,
    receivePrecommit: receivePrecommit!, dirId: dirId!, ek1024: ek1024!,
  };
}

export function descriptorFromBytes(raw: Uint8Array): WalletDescriptor {
  expectLength(raw, 1728, "Stealth receiving address");
  return descriptorFromFields([
    raw.slice(0, 32), raw.slice(32, 64), raw.slice(64, 96), raw.slice(96, 128),
    raw.slice(128, 160), raw.slice(160, 1728),
  ]);
}

export function parseNote(preimage: Uint8Array): ParsedNote {
  expectLength(preimage, 135, "Note preimage");
  if (!equalBytes(preimage.slice(0, 7), NOTE_MAGIC)) throw new Error("Invalid DRGPN5 note header.");
  return {
    preimage: preimage.slice(),
    assetId: preimage.slice(7, 39),
    amount: readU64le(preimage.slice(39, 47)),
    ownerRoot: preimage.slice(47, 79),
    appTag: preimage.slice(79, 111),
    salt: preimage.slice(111, 135),
  };
}

export function makeStandardNote(
  assetId: Uint8Array, amount: bigint, ownerRoot: Uint8Array, salt = randomBytes(24),
): Uint8Array {
  expectLength(assetId, 32, "Asset ID");
  expectLength(ownerRoot, 32, "Output owner root");
  return concatBytes(NOTE_MAGIC, assetId, u64le(amount), ownerRoot, new Uint8Array(32),
    expectLength(salt, 24, "Note salt"));
}

export function encodeCoReceiptTerms(input: CoReceiptTermsInput): Uint8Array {
  for (const [name, value] of Object.entries({
    sellMint: input.sellMint, buyMint: input.buyMint, receivePrecommit: input.receivePrecommit,
    ownerRoot: input.ownerRoot, nonce: input.nonce,
  })) expectLength(value, 32, name);
  return concatBytes(
    input.sellMint, input.buyMint, u64le(input.totalSell), u64le(input.startMinBuy),
    u64le(input.endMinBuy), u64le(input.auctionStartSlot), u64le(input.auctionEndSlot),
    u64le(input.expirySlot), u64le(input.minLot), input.receivePrecommit, input.ownerRoot,
    new Uint8Array(64), input.nonce,
  );
}

function decodePath(bytes: Uint8Array, depth: number): QuadPathStep[] {
  expectLength(bytes, 97 * depth, "Merkle path");
  return Array.from({ length: depth }, (_, i) => {
    const at = 97 * i;
    return { position: bytes[at]!, siblings: [bytes.slice(at + 1, at + 33), bytes.slice(at + 33, at + 65), bytes.slice(at + 65, at + 97)] as [Uint8Array, Uint8Array, Uint8Array] };
  });
}

function encodePath(path: QuadPathStep[], depth: number): Uint8Array {
  if (path.length !== depth) throw new Error(`Expected a depth-${depth} Merkle path, received ${path.length} steps.`);
  return concatBytes(...path.map((step) => {
    if (!Number.isInteger(step.position) || step.position < 0 || step.position > 3) throw new Error("Invalid 4-ary path position.");
    return concatBytes(new Uint8Array([step.position]), ...step.siblings.map((sibling) => expectLength(sibling, 32, "Merkle sibling")));
  }));
}

function encodeInput(input: VaultInput, depth: number, busSalt?: Uint8Array): Uint8Array[] {
  const fields = [
    expectLength(input.note, 135, "Input note"), new Uint8Array([input.isDummy ? 1 : 0]),
    u64le(input.leafIndex), encodePath(input.path, depth),
  ];
  if (busSalt) fields.push(expectLength(busSalt, 32, "PoI bus salt"));
  return fields;
}

function confirmedTier(tag: Uint8Array, requested: number): number {
  if (tag.length !== 1 || tag[0] !== requested) throw new Error("The proof tier differs from the requested tier.");
  return requested;
}

function witnessFields(witness: PoiWitnessInput, depth: number): Uint8Array[] {
  return [
    new Uint8Array([witness.isDummy ? 1 : 0]), witness.noteCommitment,
    u64le(witness.depositLeafIndex), witness.busSalt, u64le(witness.associationLeafIndex),
    encodePath(witness.cleanPath, depth), u64le(witness.badGapLow), u64le(witness.badGapHigh),
    u64le(witness.gapSlotIndex), encodePath(witness.gapPath, depth),
  ];
}

function batchCount(bytes: Uint8Array): number {
  expectLength(bytes, 2, "Batch count");
  return new DataView(bytes.buffer, bytes.byteOffset, 2).getUint16(0, true);
}

export function spendProofHeader(proof: SpendProof, depth: number): Record<string, unknown> {
  // The relay accepts the two Pool5 names. EVM comparison tags 3–5 are
  // distinct profiles, even when they share the Everyday80 field layout.
  if (proof.tier !== 1 && proof.tier !== 2) throw new Error("This proof tier cannot be submitted to the Pool5 relay.");
  return {
    depth,
    security_tier: proof.tier === 2 ? "Standard128" : "Everyday80",
    vk_digest: bytesToHex(proof.vkDigest),
    statements_root: bytesToHex(proof.statementsRoot),
    batch_count: proof.batchCount,
    statement: proof.statement,
  };
}

export function associationProofHeader(proof: AssociationProof): Record<string, unknown> {
  if (proof.tier !== 1 && proof.tier !== 2) throw new Error("This proof tier cannot be submitted to the Pool5 relay.");
  return {
    depth: proof.depth,
    security_tier: proof.tier === 2 ? "Standard128" : "Everyday80",
    vk_digest: bytesToHex(proof.vkDigest),
    statements_root: bytesToHex(proof.statementsRoot),
    batch_count: proof.batchCount,
    clean_assoc_root: bytesToHex(proof.cleanAssociationRoot),
    bad_gap_root: bytesToHex(proof.badGapRoot),
  };
}

export function spendProofToJson(proof: SpendProof, depth: number): Record<string, unknown> {
  return { ...spendProofHeader(proof,depth), proof_bytes:bytesToBase64(proof.proofBytes), proof_encoding:"base64" };
}

export function associationProofToJson(proof: AssociationProof): Record<string, unknown> {
  return { ...associationProofHeader(proof), proof_bytes:bytesToBase64(proof.proofBytes), proof_encoding:"base64" };
}

/** How the vault proves: in this page on one thread, or in a worker over a shared-memory pool. */
export interface ProverInfo {
  mode: "mt" | "st";
  /** Threads per parallel stage, the calling thread included. */
  threads: number;
  /** Pre-started workers that prover threads run on (0 in single-threaded mode). */
  workers: number;
  simd128: boolean;
}

export type ProverStats = VaultWorkerStats;

interface VaultBackend {
  readonly info: ProverInfo;
  call(name: string, request: Uint8Array, family: VaultFamily): Promise<Uint8Array>;
  stats(): Promise<ProverStats>;
  dispose(): void;
}

/** Bound initialization only. A slow proof must never be replayed on another backend. */
async function startup<T>(label: string, timeoutMs: number, load: (signal: AbortSignal) => Promise<T>): Promise<T> {
  const controller = new AbortController();
  let timer: ReturnType<typeof setTimeout> | undefined;
  const deadline = new Promise<never>((_, reject) => {
    timer = setTimeout(() => {
      reject(new Error(`The ${label} vault failed to start within ${timeoutMs} ms.`));
      controller.abort();
    }, timeoutMs);
  });
  try {
    return await Promise.race([load(controller.signal), deadline]);
  } finally {
    clearTimeout(timer);
  }
}

/** The `+simd128` single-threaded module, instantiated in this page. */
class InlineBackend implements VaultBackend {
  private constructor(private readonly exports: VaultExports, readonly info: ProverInfo) {}

  static async load(signal: AbortSignal, url = new URL(inlineVault, document.baseURI)): Promise<InlineBackend> {
    const response = await fetch(url, { credentials: "omit", cache: "no-cache", signal });
    if (!response.ok) throw new Error(`Could not load the browser vault (HTTP ${response.status}).`);
    let instance: WebAssembly.Instance;
    const fallbackResponse = response.clone();
    try {
      const result = await WebAssembly.instantiateStreaming(response, {});
      instance = result.instance;
    } catch {
      signal.throwIfAborted();
      const bytes = await fallbackResponse.arrayBuffer();
      const result = await WebAssembly.instantiate(bytes, {});
      instance = result.instance;
    }
    const exports = instance.exports as VaultExports;
    if (!(exports.memory instanceof WebAssembly.Memory)) throw new Error("The vault module has no linear memory export.");
    return new InlineBackend(exports, { mode: "st", threads: 1, workers: 0, simd128: simd128Active(exports) });
  }

  call(name: string, request: Uint8Array, family: VaultFamily): Promise<Uint8Array> {
    try {
      return Promise.resolve(callVault(this.exports, name, request, family));
    } catch (error) {
      return Promise.reject(error);
    }
  }

  stats(): Promise<ProverStats> {
    return Promise.resolve({ memoryBytes: this.exports.memory.buffer.byteLength, threadHighWater: 1 });
  }

  dispose(): void {}
}

/** The `wasm32-wasip1-threads` module in a worker that owns its thread pool. */
class WorkerBackend implements VaultBackend {
  private nextId = 1;
  private readonly pending = new Map<number, { resolve: (value: VaultWorkerResponse) => void; reject: (error: Error) => void }>();
  private failure: Error | undefined;

  private constructor(private readonly worker: Worker, readonly info: ProverInfo) {
    worker.onmessage = (event: MessageEvent<VaultWorkerResponse>) => {
      const data = event.data;
      if (data.type !== "result" && data.type !== "stats") return;
      const entry = this.pending.get(data.id);
      this.pending.delete(data.id);
      entry?.resolve(data);
    };
    worker.onerror = (event) => this.fail(new Error(event.message || "The threaded vault worker stopped."));
  }

  static async start(threads: number, timeoutMs: number): Promise<WorkerBackend> {
    const worker = new Worker(new URL("./vault-mt.worker.ts", import.meta.url), { type: "module", name: "dreggfi-vault" });
    // Persistent stage pools take `threads - 1` workers and a scoped stage up to `threads` more.
    const workers = 2 * threads + 2;
    try {
      type Ready = Extract<VaultWorkerResponse, { type: "ready" }>;
      const ready = await startup("threaded", timeoutMs, () => new Promise<Ready>((resolve, reject) => {
        worker.onmessage = (event: MessageEvent<VaultWorkerResponse>) => {
          if (event.data.type === "ready") resolve(event.data);
          else if (event.data.type === "failed") reject(new Error(event.data.message));
        };
        worker.onerror = (event) => reject(new Error(event.message || "The threaded vault worker failed to load."));
        const init: VaultWorkerRequest = {
          type: "init", wasmUrl: new URL(threadedVault, document.baseURI).href, threads, workers,
        };
        worker.postMessage(init);
      }));
      return new WorkerBackend(worker, { mode: "mt", threads: ready.threads, workers: ready.workers, simd128: ready.simd128 });
    } catch (error) {
      worker.onmessage = null;
      worker.onerror = null;
      worker.terminate();
      throw error;
    }
  }

  private fail(error: Error): void {
    this.failure = error;
    for (const entry of this.pending.values()) entry.reject(error);
    this.pending.clear();
  }

  private send(request: Exclude<VaultWorkerRequest, { type: "init" }>, transfer: Transferable[] = []): Promise<VaultWorkerResponse> {
    if (this.failure) return Promise.reject(this.failure);
    return new Promise((resolve, reject) => {
      this.pending.set(request.id, { resolve, reject });
      this.worker.postMessage(request, transfer);
    });
  }

  async call(name: string, request: Uint8Array, family: VaultFamily): Promise<Uint8Array> {
    // Transferring the request leaves no copy of it in this page.
    const response = await this.send({ type: "call", id: this.nextId++, name, family, request }, [request.buffer]);
    if (response.type !== "result") throw new Error("The threaded vault answered out of order.");
    if (!response.ok) throw new Error(response.message);
    return response.output;
  }

  async stats(): Promise<ProverStats> {
    const response = await this.send({ type: "stats", id: this.nextId++ });
    if (response.type !== "stats") throw new Error("The threaded vault answered out of order.");
    return { memoryBytes: response.memoryBytes, threadHighWater: response.threadHighWater };
  }

  dispose(): void {
    this.fail(new Error("The threaded vault was shut down."));
    this.worker.terminate();
  }
}

/** True when this page may share memory with workers (`COOP: same-origin` + `COEP: require-corp`). */
export function multiThreadAvailable(): boolean {
  return globalThis.crossOriginIsolated === true && typeof SharedArrayBuffer === "function" && typeof Worker === "function";
}

export function defaultProverThreads(): number {
  return Math.max(1, Math.min(navigator.hardwareConcurrency || 4, 8));
}

export interface VaultLoadOptions {
  /** Override only for a first-party embedded, single-threaded test vault.
   * Never take this value from a user, a link or an endpoint response. */
  singleThreadUrl?: URL;
  /** Threads per parallel stage; `1` selects the single-threaded module. */
  threads?: number;
  /** Per-backend startup budget, including fetching and instantiating the module. */
  startupTimeoutMs?: number;
}

export class VaultWasm {
  // Only negative decryptions, scoped to the lifetime of one open vault.
  // Never cache a balance, path, burn decision or decrypted record here.
  private scanSession: { directory: Uint8Array; misses: Set<string> } | undefined;

  private constructor(private readonly backend: VaultBackend) {}

  /**
   * The threaded vault when the page is cross-origin isolated, else (or if it fails to start) the
   * single-threaded `+simd128` vault in this page.
   */
  static async load(options: VaultLoadOptions = {}): Promise<VaultWasm> {
    const threads = options.threads ?? defaultProverThreads();
    const timeout = options.startupTimeoutMs ?? 30_000;
    if (!Number.isInteger(timeout) || timeout < 1 || timeout > 2_147_483_647) {
      throw new Error("Invalid vault startup timeout.");
    }
    if (threads > 1 && multiThreadAvailable()) {
      try {
        return new VaultWasm(await WorkerBackend.start(threads, timeout));
      } catch (error) {
        console.warn("Threaded vault unavailable; using the single-threaded vault.", error);
      }
    }
    return new VaultWasm(await startup("single-threaded", timeout, signal => InlineBackend.load(signal, options.singleThreadUrl)));
  }

  get prover(): ProverInfo {
    return this.backend.info;
  }

  stats(): Promise<ProverStats> {
    return this.backend.stats();
  }

  /** Stop the threaded vault's workers. The instance is unusable afterwards. */
  dispose(): void {
    this.scanSession = undefined;
    this.backend.dispose();
  }

  private call(name: string, fields: Uint8Array[], family: VaultFamily = "dw"): Promise<Uint8Array> {
    return this.backend.call(name, packFields(fields), family);
  }

  async open(prf: Uint8Array): Promise<WalletDescriptor> {
    this.scanSession = undefined;
    expectLength(prf, 32, "WebAuthn PRF output");
    const descriptor = descriptorFromFields(unpackFields(await this.call("dw_vault_open", [prf, new Uint8Array(32)])));
    await this.call("chan_new", [u64le(1), randomBytes(32)], "pz");
    await this.call("session_open", [prf, randomBytes(12)], "pz");
    this.scanSession = { directory: descriptor.dirId.slice(), misses: new Set() };
    return descriptor;
  }

  /** `dw_vault_clear` also zeroizes the module's result buffer. */
  async clear(): Promise<void> {
    this.scanSession = undefined;
    await this.call("dw_vault_clear", []);
    await this.call("chan_clear", [], "pz");
  }

  simd128Active(): boolean {
    return this.backend.info.simd128;
  }

  async descriptor(): Promise<WalletDescriptor> {
    return descriptorFromFields(unpackFields(await this.call("dw_descriptor", [])));
  }

  /** The operator and model a signed `DRGOFFR1` offer names; nothing about it is accepted yet. */
  async offerSubject(wire: Uint8Array): Promise<{ operator: Uint8Array; modelId: bigint }> {
    const [operator, modelId] = unpackFields(await this.call("dw_offer_subject", [wire]));
    if (operator?.length !== 32 || modelId?.length !== 8) throw new Error("Unreadable offer subject.");
    return { operator, modelId: new DataView(modelId.buffer, modelId.byteOffset).getBigUint64(0, true) };
  }

  /**
   * Check a signed offer against registry accounts read from Solana (`dreggference_wire::
   * service_offer`); the accepted offer as its JSON description, or an error naming the refusal.
   */
  async verifyOffer(wire: Uint8Array, program: Uint8Array, genesis: Uint8Array, accounts: {
    config: Uint8Array; identity: Uint8Array; bond: Uint8Array; model: Uint8Array; endpoint: Uint8Array;
  }, nowUnixS: number): Promise<string> {
    const { config, identity, bond, model, endpoint } = accounts;
    const out = await this.call("dw_verify_offer",
      [wire, program, genesis, config, identity, bond, model, endpoint, u64le(BigInt(nowUnixS))]);
    return new TextDecoder().decode(out);
  }

  /**
   * The code identity of an Ethereum inference escrow (`service_offer::escrow_masked_code_hash`):
   * keccak256 of its runtime with each immutable `[start, length]` range zeroed.
   */
  async escrowCodeHash(runtime: Uint8Array, immutables: readonly (readonly [number, number])[]): Promise<Uint8Array> {
    const ranges = new Uint8Array(immutables.length * 8);
    const view = new DataView(ranges.buffer);
    immutables.forEach(([start, length], i) => {
      view.setUint32(i * 8, start, true);
      view.setUint32(i * 8 + 4, length, true);
    });
    const out = await this.call("dw_escrow_code_hash", [runtime, ranges]);
    if (out.length !== 32) throw new Error("Unreadable escrow code hash.");
    return out;
  }

  async validateDescriptor(raw: Uint8Array): Promise<WalletDescriptor> {
    return descriptorFromFields(fieldsExactly(await this.call("dw_validate_descriptor", [raw]), 6, "Validated descriptor"));
  }

  async noteCommitment(note: Uint8Array): Promise<Uint8Array> {
    return expectLength(await this.call("dw_note_commitment", [note]), 32, "Note commitment");
  }

  /** Construct an inference-tab note or authenticate its candidate path after funding. */
  async paywordLease(pool: Uint8Array, lease: {
    program: Uint8Array; worker: Uint8Array; buyer: Uint8Array; ticks: number; expiry: number;
    seed: Uint8Array; secret: Uint8Array; salt: Uint8Array;
  }, prior?: Uint8Array) {
    const [note, commitment, payRoot, scope, index, path, nullifier] = fieldsExactly(
      await this.call("dw_payword_lease", [
        pool, lease.program, lease.worker, lease.buyer, u64le(lease.ticks), u64le(lease.expiry),
        lease.seed, lease.secret, lease.salt, prior === undefined
          ? new Uint8Array() : expectLength(prior, 12 * 97, "Retained PayWord path"),
      ]), 7, "D12 PayWord lease");
    return {
      note: expectLength(note!, 135, "Channel note"),
      commitment: expectLength(commitment!, 32, "Channel commitment"),
      payRoot: expectLength(payRoot!, 32, "PayWord root"),
      scope: expectLength(scope!, 32, "Pool scope"),
      index: new DataView(expectLength(index!, 4, "Channel index").buffer, index!.byteOffset).getUint32(0, true),
      path: expectLength(path!, 12 * 97, "Channel opening"),
      nullifier: expectLength(nullifier!, 32, "Channel nullifier"),
    };
  }

  async pool5Keys(depth: number) {
    if (depth !== 2 && depth !== 12) throw new Error("Unsupported Pool5 depth.");
    const [funding, spine, direct] = fieldsExactly(await this.call("dw_pool5_keys", [Uint8Array.of(depth)]), 3, "Pool5 keys");
    return { funding: bytesToHex(funding!), spine: bytesToHex(spine!), direct: bytesToHex(direct!) };
  }

  /** Require `root` to be a recent or checkpoint root of the `DRGPOOL5` account bytes read from chain. */
  async checkPoolRoot(program: Uint8Array, scope: Uint8Array, account: Uint8Array, root: Uint8Array) {
    const [count, current] = fieldsExactly(await this.call("dw_check_pool_root", [program, scope, account, root]), 2, "Pool root check");
    return {
      leafCount: new DataView(expectLength(count!, 4, "Leaf count").buffer, count!.byteOffset).getUint32(0, true),
      currentRoot: expectLength(current!, 32, "Current root"),
    };
  }

  /** Rebuild the pool tree from its leaves in order; the root and a path for each wanted index. */
  async poolTree(depth: number, leaves: readonly Uint8Array[], wanted: readonly number[]) {
    const [root, ...paths] = fieldsExactly(await this.call("dw_pool_tree", [
      Uint8Array.of(depth), concatBytes(...leaves.map(leaf => expectLength(leaf, 32, "Leaf"))),
      concatBytes(...wanted.map(index => u32le(index))),
    ]), 1 + wanted.length, "Pool tree");
    return { root: expectLength(root!, 32, "Pool root"), paths: paths.map(path => decodePath(path, depth)) };
  }

  async openDeposit(scope: Uint8Array, root: Uint8Array, depth: number, index: bigint, note: Uint8Array, path: QuadPathStep[]) {
    const [opened] = this.decodeDiscovery(await this.call("dw_open_deposit", [
      scope, root, Uint8Array.of(depth), u64le(index), note, encodePath(path, depth),
    ]));
    if (!opened) throw new Error("Deposit unavailable.");
    return opened;
  }

  async exportScopedViewingKey(scope: ScopedViewingKeyExport["scope"]): Promise<ScopedViewingKeyExport> {
    const scopeId = new Uint8Array(32);
    const encodedScope = scope.scope_id;
    if (!/^[0-9a-f]{64}$/.test(encodedScope)) throw new Error("Scope ID must be 32 bytes of hexadecimal.");
    for (let i = 0; i < 32; i += 1) scopeId[i] = Number.parseInt(encodedScope.slice(i * 2, i * 2 + 2), 16);
    const [vkAudit, pkPrf, dirId] = fieldsExactly(await this.call("dw_export_viewing_key", [
      scopeId, u64le(BigInt(scope.epoch_start)), u64le(BigInt(scope.epoch_end)),
      new Uint8Array([scope.allow_incoming ? 1 : 0]), new Uint8Array([scope.allow_outgoing ? 1 : 0]),
    ]), 3, "Scoped viewing key");
    return {
      format: "DreggFi ScopedViewingKey v1", read_only: true,
      vk_audit: bytesToHex(vkAudit!), pk_prf: bytesToHex(pkPrf!), dir_id: bytesToHex(dirId!), scope,
    };
  }

  async sealEvmMemo(scope: Uint8Array, asset: Uint8Array,
    outputs: [EvmNote,EvmNote,EvmNote], recipients: [WalletDescriptor,WalletDescriptor,WalletDescriptor],
    kind: 1 | 3 = 1): Promise<Uint8Array> {
    const seeds=[randomBytes(32),randomBytes(32),randomBytes(32)];
    try {
      return expectLength(await this.call("dw_evm_seal",[scope,asset,Uint8Array.of(kind),
        ...outputs.flatMap(evmNoteFields),...recipients.map(r=>r.raw),...seeds]),6386,"EVM delivery");
    } finally { seeds.forEach(s=>s.fill(0)); }
  }

  async evmNoteSpent(scope: Uint8Array, commitment: Uint8Array, index: number, nullifiers: Uint8Array): Promise<boolean> {
    if (!Number.isInteger(index) || index<0 || index>=2**32 || nullifiers.length%32!==0)
      throw new Error("Invalid EVM spent set");
    const value = expectLength(await this.call("dw_evm_spent",
      [scope,commitment,u64le(BigInt(index)),nullifiers]),1,"EVM spent status")[0];
    if (value!==0 && value!==1) throw new Error("Invalid EVM spent result");
    return value===1;
  }

  async discoverEvmNotes(scope: Uint8Array, memo: Uint8Array) {
    const session = this.scanSession;
    let miss: string | undefined;
    if (isScanMemo(memo)) {
      if (!session) throw new Error("Wallet locked. Unlock to scan encrypted notes.");
      expectLength(scope, 32, "Pool scope");
      miss = bytesToHex(keccak_256(concatBytes(scope, memo)));
      if (session.misses.has(miss)) return [];
      // The verifier and delivery log use the original wire. Only this private
      // copy enters custody with the three candidate hints reconstructed.
      memo = scanCandidate(memo, session.directory);
    }
    const raw=await this.call("dw_evm_discover",[scope,memo]);
    if (miss && session && this.scanSession === session && raw.length === 0 && session.misses.size < 8192)
      session.misses.add(miss);
    if (raw.length % 137) throw new Error("Malformed EVM discovery result");
    const result=[];
    for(let at=0;at<raw.length;at+=137) {
      const take=(a:number,n:number)=>raw.slice(at+a,at+a+n);
      const amount=BigInt("0x"+bytesToHex(take(33,16)));
      result.push({slot:raw[at]!,asset:take(1,32),amount,ownerRoot:take(49,32),
        salt:take(81,24),commitment:take(105,32)});
    }
    raw.fill(0);
    return result;
  }

  async sealJoinSplitMemo(
    recipient: WalletDescriptor, scope: Uint8Array, outputs: [Uint8Array, Uint8Array], tree: LeafTree, slot: 0 | 1,
  ): Promise<Uint8Array> {
    const seed = randomBytes(32);
    try {
      return await this.call("dw_seal_joinsplit_memo", [
        recipient.ek1024, recipient.dirId, scope, ...outputs,
        new Uint8Array([tree === "pool5_l1" ? 0 : 1, slot]), seed,
      ]);
    } finally { seed.fill(0); }
  }

  async sealJoinSplitPair(
    scope: Uint8Array, recipients: [WalletDescriptor, WalletDescriptor],
    outputs: [Uint8Array, Uint8Array], tree: LeafTree,
  ): Promise<[Uint8Array, Uint8Array]> {
    return [
      await this.sealJoinSplitMemo(recipients[0], scope, outputs, tree, 0),
      await this.sealJoinSplitMemo(recipients[1], scope, outputs, tree, 1),
    ];
  }

  /** Opcode 98 appends the typed order, change and zero fee in order.
   * Seal outputs 1 and 2 to this vault as one L1 pair, even on exact spends.
   * The caller binds memoHash and checks both commitments against the proof. */
  async sealSwapChange(
    scope: Uint8Array, sellMint: Uint8Array, amount: bigint, change: Uint8Array, feeNote: Uint8Array,
  ) {
    const poolScope = expectLength(scope, 32, "Pool scope").slice();
    expectLength(change, 135, "Change");
    expectLength(feeNote, 135, "Fee note");
    const self = await this.descriptor();
    // Rebuild both standard notes from the intended terms and private salts.
    // Keep the checked bytes stable across asynchronous calls to the worker.
    const outputs: [Uint8Array, Uint8Array] = [
      makeStandardNote(sellMint, amount, self.ownerRoot, change.subarray(111)),
      makeStandardNote(sellMint, 0n, self.ownerRoot, feeNote.subarray(111)),
    ];
    try {
      if (!equalBytes(outputs[0], change) || !equalBytes(outputs[1], feeNote)) {
        throw new Error("Swap funding outputs must return the expected change and zero fee to this wallet.");
      }
      const commitments: [string, string] = [
        bytesToHex(await this.noteCommitment(outputs[0])), bytesToHex(await this.noteCommitment(outputs[1])),
      ];
      const memos = await this.sealJoinSplitPair(poolScope, [self, self], outputs, "pool5_l1");
      checkSwapMemos(memos);
      return { memos, memoHash: pool5JoinSplitMemoHash(memos), commitments };
    } finally { outputs.forEach(note => note.fill(0)); }
  }

  async scanJoinSplitMemos(scope: Uint8Array, tree: LeafTree, root: Uint8Array, depth: number, pair: JoinSplitPlacement): Promise<DiscoveredNote[]> {
    if (depth !== 2 && depth !== 12) throw new Error("Unsupported discovery tree depth.");
    return this.decodeDiscovery(await this.call("dw_scan_joinsplit_memos", [
      scope, new Uint8Array([tree === "pool5_l1" ? 0 : 1]), root, new Uint8Array([depth]),
      u64le(pair.firstIndex), ...pair.commitments, ...pair.paths.map(path => encodePath(path, depth)),
      pair.memoHash, ...pair.memos,
    ]));
  }

  async scan(poolScope: Uint8Array, envelopes: Uint8Array[]): Promise<DiscoveredNote[]> {
    return this.decodeDiscovery(await this.call("dw_scan", [poolScope, packFields(envelopes)]));
  }

  private decodeDiscovery(bytes: Uint8Array): DiscoveredNote[] {
    return unpackFields(bytes).map((record) => {
      const fields = fieldsExactly(record, 6, "Discovered note");
      const memoIndexBytes = expectLength(fields[0]!, 4, "Memo index");
      const note = parseNote(fields[1]!);
      return {
        ...note,
        memoIndex: new DataView(memoIndexBytes.buffer, memoIndexBytes.byteOffset, 4).getUint32(0, true),
        leafIndex: readU64le(fields[2]!), commitment: fields[3]!, nullifier: fields[4]!, appMetadata: fields[5]!,
      };
    });
  }

  async proveCoReceipt(input: CoReceiptProveInput): Promise<SpendProof> {
    const fields = [
      new Uint8Array([input.depth]), new Uint8Array([input.tier]), input.poolRoot, input.poolScope,
      ...encodeInput(input.inputs[0], input.depth), ...encodeInput(input.inputs[1], input.depth),
      expectLength(input.terms, 280, "CoReceipt terms"), expectLength(input.fillSecret, 32, "Fill secret"),
      expectLength(input.orderSalt, 24, "Order salt"), input.changeNote, input.feeNote,
      expectLength(input.binding, 32, "Binding"), expectLength(input.entropy, 32, "Prover entropy"),
    ];
    const out = fieldsExactly(await this.call("dw_prove_coreceipt", fields), 13, "CoReceipt proof");
    return {
      vkDigest: out[0]!, statementsRoot: out[1]!,
      statement: {
        nf0: bytesToHex(out[2]!), nf1: bytesToHex(out[3]!), cm_out0: bytesToHex(out[4]!),
        cm_out1: bytesToHex(out[5]!), cm_out2: bytesToHex(out[6]!), pub_asset: bytesToHex(out[7]!),
        pub_out: readU64le(out[8]!).toString(), binding: bytesToHex(out[9]!),
        pool_root: bytesToHex(input.poolRoot), pool_scope: bytesToHex(input.poolScope),
      },
      batchCount: batchCount(out[10]!), tier: confirmedTier(out[11]!, input.tier), proofBytes: out[12]!,
    };
  }

  async solanaPoolScope(program: Uint8Array, genesis: Uint8Array, pool: Uint8Array) {
    return expectLength(await this.call("dw_solana_pool_scope", [program, genesis, pool]), 32, "Solana scope");
  }

  solanaOrderNonce(order: SolanaOrder) {
    return this.call("dw_evm_target_fill", [...orderFields(order), textBytes("nonce")]);
  }

  async solanaFillCandidate(order: SolanaOrder, terms: Uint8Array, emitter: Uint8Array,
    topics: Uint8Array[], data: Uint8Array) {
    const [leaf, commitment, asset, ownerRoot, salt, amount, payout] = fieldsExactly(
      await this.call("dw_evm_target_fill", [...orderFields(order), textBytes("candidate"),
        terms, emitter, ...topics, data]), 7, "Solana fill candidate");
    return { leaf: leaf!, commitment: commitment!, asset: asset!, payout: payout!,
      note: { ownerRoot: ownerRoot!, salt: salt!, amount: BigInt("0x" + bytesToHex(amount!)) } };
  }

  /** Build a public EVM target fill. Does not check origin funding, expiry or finality.
   *  Only use the returned note after checking its inclusion under a published root. */
  async evmTargetFill(packedTerms: Uint8Array, order: SolanaOrder, delivered: bigint, solver: Uint8Array) {
    const [data, intentId, fillKey, commitment, asset, ownerRoot, salt] = fieldsExactly(
      await this.call("dw_evm_target_fill", [...orderFields(order), textBytes("fill"), packedTerms, amount128(delivered), solver]),
      7, "EVM target fill",
    );
    const token = expectLength(asset!, 32, "Buy asset");
    return {
      data: expectLength(data!, 516, "Fill calldata"),
      value: token.every(byte => byte === 0) ? delivered : 0n,
      intentId: expectLength(intentId!, 32, "Intent ID"),
      fillKey: expectLength(fillKey!, 32, "Fill key"),
      commitment: expectLength(commitment!, 32, "Proceeds commitment"),
      asset: token,
      note: { amount: delivered, ownerRoot: expectLength(ownerRoot!, 32, "Owner root"),
        salt: expectLength(salt!, 24, "Proceeds salt") },
    };
  }

  evmCommitment(asset: Uint8Array, note: EvmNote): Promise<Uint8Array> {
    return this.call("dw_evm_commitment", [asset, ...evmNoteFields(note)]);
  }

  /** Use exactly the prefix covered by a RootCommitted snapshot. */
  async evmPaths(prefix: Uint8Array, a: number, b: number) {
    const fields = fieldsExactly(await this.call("dw_evm_paths", [prefix, u32le(a), u32le(b)]), 3, "EVM paths");
    return { root: fields[0]!, paths: [fields[1]!, fields[2]!] as const };
  }

  /** Preview all eleven public words, including both nullifiers, without a proof.
   * Retain the input notes, paths and salts locally. For a quote, confirm that
   * the eventual proof matches the preview except for its agreed memo hash. */
  async previewEvm(input: EvmJoinSplit): Promise<Uint8Array> {
    return expectLength(await this.call("dw_evm_preview", evmJoinSplitFields(input)), 352, "EVM preview");
  }

  /** Read the key derived by this vault from its compiled circuit and profile. */
  async evmProgramKey(): Promise<Uint8Array> {
    const key = expectLength(await this.call("dw_evm_program_key", []), 32, "Direct P3 program key");
    if ("0x" + bytesToHex(key) !== DIRECT_P3_PROGRAM) {
      throw new Error("This vault does not contain the expected S03 rate-8 prover.");
    }
    return key;
  }

  /** The S03 prover runs inside the open vault. Never retry with a different proof profile. */
  proveEvmDirect(input: EvmJoinSplit) {
    return this.proveEvmPayment(input, "dw_evm_prove_direct");
  }

  /** Prove a single-note ETH withdrawal in the open vault for the local ExitP router. */
  proveEvmExitP(input: EvmJoinSplit) {
    return this.proveEvmPayment(input, "dw_evm_prove_exitp");
  }

  private async proveEvmPayment(input: EvmJoinSplit, method: "dw_evm_prove_direct" | "dw_evm_prove_exitp") {
    // Freeze the note openings and public fields across asynchronous calls.
    const spend = evmJoinSplitFields(input).map(field => new Uint8Array(field));
    try {
      await this.evmProgramKey();
      // A rank refusal discards the packet inside WASM. As in the S03 batch
      // wallet, allow up to three independent draws for this one local spend.
      for (let attempt = 1; ; attempt++) {
        const entropy = randomBytes(32);
        try {
          const fields = fieldsExactly(await this.call(method, [...spend, entropy]), 3, "Direct P3 proof");
          const proofBytes = fields[2]!;
          if (method === "dw_evm_prove_exitp") {
            checkExitPBody(proofBytes);
          } else if (proofBytes.length <= 8 || !equalBytes(proofBytes.subarray(0, 8), textBytes("DWWP3S03"))) {
            throw new Error("Unexpected direct payment proof format.");
          }
          return { statement: expectLength(fields[0]!, 352, "Statement"),
            digest: expectLength(fields[1]!, 32, "Spend digest"), proofBytes };
        } catch (error) {
          if (attempt >= 3 || !(error instanceof Error) ||
              error.message !== "Local disclosure check declined this proof") throw error;
        } finally {
          entropy.fill(0);
        }
      }
    } finally {
      spend.forEach(field => field.fill(0));
    }
  }

  /** Set rowLab for the staged local Osaka verifier. */
  async proveEvm(input: EvmJoinSplit, schedule: EvmSchedule = EVM_DEMO_SCHEDULE, rowLab = false) {
    const profile = evmProfile(schedule);
    if (rowLab && profile.tag < 2) throw new Error("Row experiment requires Quarter.");
    const magic = rowLab ? (profile.tag === 3 ? "JSPER42" : "JSPQR56") : profile.magic;
    const entropy = randomBytes(32);
    try {
      const fields = fieldsExactly(await this.call("dw_evm_prove", [
        Uint8Array.of(profile.tag + (rowLab ? 2 : 0)), ...evmJoinSplitFields(input), entropy,
      ]), 3, "EVM proof");
      if (!equalBytes(fields[2]!.slice(0, 8), textBytes(magic.padEnd(8, "\0")))) throw new Error("EVM proof header differs from the requested schedule.");
      return { statement: expectLength(fields[0]!, 352, "Statement"),
        digest: expectLength(fields[1]!, 32, "Spend digest"), proofBytes: fields[2]! };
    } finally {
      entropy.fill(0);
    }
  }

  async proveJoinSplit(input: JoinSplitProveInput): Promise<JoinSplitProof> {
    const fields = [
      new Uint8Array([input.depth]), new Uint8Array([input.tier]), input.poolRoot, input.poolScope, input.assetId,
      ...encodeInput(input.inputs[0], input.depth, input.busSalts[0]),
      ...encodeInput(input.inputs[1], input.depth, input.busSalts[1]),
      input.outNotes[0], input.outNotes[1], input.recipient, input.relayer,
      u64le(input.relayerFee), u64le(input.publicWithdrawAmount), input.targetChainScope,
      packFields(input.memos), input.entropy,
    ];
    const method = input.settlement === "direct_l1" ? "dw_prove_joinsplit_sbf" : "dw_prove_joinsplit";
    const out = fieldsExactly(await this.call(method, fields), 18, "JoinSplit proof");
    return {
      vkDigest: out[0]!, statementsRoot: out[1]!,
      statement: {
        pool_root: bytesToHex(out[2]!), pool_scope: bytesToHex(out[3]!), nf0: bytesToHex(out[4]!),
        nf1: bytesToHex(out[5]!), cm_out0: bytesToHex(out[6]!), cm_out1: bytesToHex(out[7]!),
        pub_asset: bytesToHex(out[8]!), public_withdraw_amount: readU64le(out[9]!).toString(),
        relayer_fee: readU64le(out[10]!).toString(), relayer_recipient_binding: bytesToHex(out[11]!),
        poi_link_commit0: bytesToHex(out[12]!), poi_link_commit1: bytesToHex(out[13]!),
      },
      memoHash: out[14]!, batchCount: batchCount(out[15]!), tier: confirmedTier(out[16]!, input.tier), proofBytes: out[17]!,
    };
  }

  private poiFields(input: PoiProveInput): Uint8Array[] {
    const mode = { CleanInclusion: 0, BadGapExclusion: 1, Both: 2 }[input.mode];
    const fields: Uint8Array[] = [
      new Uint8Array([input.depth]), input.poolScope, input.cleanAssociationRoot,
      input.badGapRoot, new Uint8Array([mode]),
    ];
    input.witnesses.forEach((witness, index) => {
      fields.push(...witnessFields(witness, input.depth), input.entropy[index]!);
    });
    return fields;
  }

  /** Local lab only. This profile is never submitted to the production relay. */
  async provePoiPairLab(input: PoiProveInput, join: JoinSplitProof): Promise<Uint8Array> {
    if (input.depth !== 6 || input.mode !== "Both" || join.statement.pool_scope !== bytesToHex(input.poolScope))
      throw new Error("The association lab needs depth six and both checks in the payment pool.");
    const expected = [input.poolScope,input.cleanAssociationRoot,input.badGapRoot].map(bytesToHex)
      .concat([join.statement.poi_link_commit0!,join.statement.poi_link_commit1!]);
    const wire = await this.call("dw_prove_poi_pair", this.poiFields(input));
    const fields = fieldsExactly(wire,6,"Association pair");
    if (!fields[5]!.length || expected.some((hex,i) => bytesToHex(fields[i]!) !== hex))
      throw new Error("Association pair differs from the payment links or policy.");
    return wire;
  }

  /** Prove and self-check both inputs' association statements as one batch for opcode 121. */
  async proveAssociation(input: AssociationProveInput): Promise<AssociationProof> {
    const fields = [
      new Uint8Array([input.depth]), new Uint8Array([input.tier]), input.poolScope,
      input.cleanAssociationRoot, input.badGapRoot,
      ...witnessFields(input.witnesses[0], input.depth), ...witnessFields(input.witnesses[1], input.depth),
      input.entropy,
    ];
    const out = fieldsExactly(await this.call("dw_prove_association_sbf", fields), 5, "Association proof");
    return {
      vkDigest: expectLength(out[0]!, 32, "Association key"), statementsRoot: expectLength(out[1]!, 32, "Association statements"),
      batchCount: batchCount(out[2]!), tier: confirmedTier(out[3]!, input.tier), proofBytes: out[4]!,
      depth: input.depth, cleanAssociationRoot: input.cleanAssociationRoot, badGapRoot: input.badGapRoot,
    };
  }

  async openPaywordTab(tabId: Uint8Array, poolScope: Uint8Array, maxTicks: number, unitPrice: bigint): Promise<Uint8Array> {
    expectLength(tabId, 32, "PayWord tab ID");
    expectLength(poolScope, 32, "Pool scope");
    return await this.call("tab_init", [tabId, poolScope, poolScope, u32le(maxTicks), u64le(unitPrice)], "pz");
  }

  async emitPaywordTick(tabId: Uint8Array, tick: number): Promise<PaywordTick> {
    const wire = await this.call("tab_emit_tick", [tabId, u32le(tick)], "pz");
    expectLength(wire, 108, "PayWord tick");
    if (!equalBytes(wire.slice(0, 8), TICK_MAGIC)) throw new Error("Invalid DTIK0001 tick header.");
    return {
      wire, tabId: wire.slice(8, 40), allowanceId: wire.slice(40, 72),
      tick: new DataView(wire.buffer, wire.byteOffset + 72, 4).getUint32(0, true), preimage: wire.slice(76, 108),
    };
  }
}
