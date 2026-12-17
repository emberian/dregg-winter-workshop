// Browser prover benchmark: the same proofs on a fresh single-threaded vault and a fresh threaded
// vault. The EVM workload spends funded synthetic notes. Other workloads use dummy inputs.

import { concatBytes, randomBytes } from "./encoding";
import { associationWitness } from "./sync";
import {
  type EvmJoinSplit, type EvmSchedule, evmProfile, type JoinSplitProveInput, type AssociationProveInput, type ProverInfo, type QuadPathStep, VaultWasm,
  type WalletDescriptor, WALLET_PROOF_TIER, defaultProverThreads, makeStandardNote, multiThreadAvailable,
} from "./vault";

export type BenchWorkload =
  | { kind: "evm"; schedule: EvmSchedule; action: "transfer" | "fee" | "withdraw" | "single" }
  | { kind: "poi"; depth: 2 | 6 | 12 }
  | { kind: "joinsplit"; depth: 2 | 12; tier: number };

export const JOINSPLIT_TIERS: [number, string][] = [
  [1, "Everyday80"], [2, "Standard128"], [3, "EvmUnique80"], [4, "EvmJohnson128"], [5, "EvmJohnson106"],
];

export function workloadLabel(workload: BenchWorkload): string {
  if (workload.kind === "evm") {
    const label = { transfer: "2 notes · self", fee: "2 notes · fee note", withdraw: "2 notes · ETH exit + fee", single: "1 note · self" };
    return `Ethereum · ${label[workload.action]} · BinPcs ${evmProfile(workload.schedule).tier} · d16 · ${workload.schedule}`;
  }
  if (workload.kind === "poi") return `Association · Solana verifier batch Everyday80 · depth ${workload.depth} · 2 statements`;
  const tier = JOINSPLIT_TIERS.find(([tag]) => tag === workload.tier)?.[1];
  if (!tier) throw new Error(`Unknown Pool5 proof tier ${workload.tier}`);
  return `Pool5JoinSplit · ${tier} · depth ${workload.depth} · dummy inputs`;
}

export interface BenchRun {
  mode: ProverInfo["mode"];
  threads: number;
  workers: number;
  simd128: boolean;
  /** Module load (and, threaded, worker pool start) before the vault opens. */
  loadMs: number;
  /** Every proof in order; the first includes one-time circuit decoding. */
  proofMs: number[];
  coldMs: number;
  /** Median of the proofs after the first (the first when there is only one). */
  warmMs: number;
  proofBytes: number;
  proofSizes: number[];
  /** Linear memory after the runs; it never shrinks, so it is the module's peak. */
  wasmPeakMiB: number;
  threadHighWater: number;
  /** `performance.measureUserAgentSpecificMemory` after the runs, when requested and available. */
  pageMemoryMiB?: number;
  /** Wall-clock (`Date.now()`) bounds of this mode, load to dispose, for outside memory sampling. */
  startedAt: number;
  endedAt: number;
}

export interface BenchReport {
  /** Exact benchmark input, including tier tag or EVM schedule. */
  parameters: BenchWorkload;
  settled: false;
  workload: string;
  crossOriginIsolated: boolean;
  hardwareConcurrency: number;
  runs: BenchRun[];
  /** Single-threaded warm time over threaded warm time. */
  speedup?: number;
}

/** Public output of a synthetic benchmark. Never retain a vault, notes or prover inputs. */
export interface BenchProof {
  proofBytes: Uint8Array;
  statement: Record<string, string> | Uint8Array;
  digest?: Uint8Array;
  vkDigest?: Uint8Array;
  statementsRoot?: Uint8Array;
}

export interface BenchOptions {
  workload: BenchWorkload;
  /** Proofs per mode (at least 1). */
  repetitions: number;
  /** Threads for the threaded run; omitted: the page default. */
  threads?: number;
  measurePageMemory?: boolean;
  onProgress?: (message: string) => void;
  /** Last sample in each mode, matching proofBytes. PoI has two separate proofs. */
  onSample?: (mode: ProverInfo["mode"], proofs: BenchProof[]) => void;
}

const MIB = 1024 * 1024;

function zeroPath(depth: number): QuadPathStep[] {
  return Array.from({ length: depth }, () => ({
    position: 0,
    siblings: [new Uint8Array(32), new Uint8Array(32), new Uint8Array(32)] as [Uint8Array, Uint8Array, Uint8Array],
  }));
}

function joinSplitInput(owner: WalletDescriptor, depth: number, tier: number): JoinSplitProveInput {
  const asset = randomBytes(32);
  const scope = randomBytes(32);
  const dummy = () => ({ note: makeStandardNote(asset, 0n, owner.ownerRoot), isDummy: true, leafIndex: 0n, path: zeroPath(depth) });
  return {
    depth, tier, poolRoot: randomBytes(32), poolScope: scope, assetId: asset,
    inputs: [dummy(), dummy()], busSalts: [randomBytes(32), randomBytes(32)],
    outNotes: [makeStandardNote(asset, 0n, owner.ownerRoot), makeStandardNote(asset, 0n, owner.ownerRoot)],
    recipient: new Uint8Array(32), relayer: randomBytes(32), relayerFee: 0n, publicWithdrawAmount: 0n,
    targetChainScope: scope, memos: [], entropy: randomBytes(32),
  };
}

async function poiInput(vault: VaultWasm, owner: WalletDescriptor, depth: number): Promise<AssociationProveInput> {
  const asset = randomBytes(32);
  const witness = async () => ({
    ...associationWitness([], undefined, true, randomBytes(32), depth),
    noteCommitment: await vault.noteCommitment(makeStandardNote(asset, 0n, owner.ownerRoot)),
  });
  return {
    depth, tier: WALLET_PROOF_TIER, poolScope: randomBytes(32), cleanAssociationRoot: randomBytes(32),
    badGapRoot: randomBytes(32), witnesses: [await witness(), await witness()], entropy: randomBytes(32),
  };
}

async function evmInput(vault: VaultWasm, owner: WalletDescriptor,
  action: Extract<BenchWorkload, {kind: "evm"}>["action"]): Promise<EvmJoinSplit> {
  const asset = new Uint8Array(32);
  const note = (amount: bigint, ownerRoot = owner.ownerRoot) => ({ amount, ownerRoot, salt: randomBytes(24) });
  const a = note(700n);
  const b = note(action === "single" ? 0n : 500n);
  const first = await vault.evmCommitment(asset, a);
  const leaves = action === "single" ? first : concatBytes(first, await vault.evmCommitment(asset, b));
  const { root, paths } = await vault.evmPaths(leaves, 0, action === "single" ? 0 : 1);
  const fee = action === "fee" || action === "withdraw" ? 5n : 0n;
  const withdrawal = action === "withdraw" ? 895n : 0n;
  const payment = a.amount + b.amount - 300n - fee - withdrawal;
  return {
    asset, root, poolScope: randomBytes(32), memoHash: randomBytes(32),
    inputs: [{ note: a, index: 0, path: paths[0] },
      { note: b, index: action === "single" ? 0 : 1, path: paths[1], dummy: action === "single" }],
    outputs: [note(payment, randomBytes(32)), note(300n), note(fee, randomBytes(32))],
    withdrawal, recipient: withdrawal ? randomBytes(20) : new Uint8Array(20),
  };
}

async function proveOnce(vault: VaultWasm, owner: WalletDescriptor, workload: BenchWorkload): Promise<{ ms: number; proofs: BenchProof[] }> {
  if (workload.kind === "evm") {
    const input = await evmInput(vault, owner, workload.action);
    const started = performance.now();
    const proof = await vault.proveEvm(input, workload.schedule);
    return { ms: performance.now() - started, proofs: [proof] };
  }
  if (workload.kind === "poi") {
    const input = await poiInput(vault, owner, workload.depth);
    const started = performance.now();
    const proof = await vault.proveAssociation(input);
    return { ms: performance.now() - started,
      proofs: [{ proofBytes: proof.proofBytes, statement: proof.statementsRoot, vkDigest: proof.vkDigest,
        statementsRoot: proof.statementsRoot }] };
  }
  const input = joinSplitInput(owner, workload.depth, workload.tier);
  const started = performance.now();
  const proof = await vault.proveJoinSplit(input);
  return { ms: performance.now() - started, proofs: [proof] };
}

function median(values: number[]): number {
  const sorted = [...values].sort((a, b) => a - b);
  const mid = sorted.length >> 1;
  return sorted.length % 2 ? sorted[mid]! : (sorted[mid - 1]! + sorted[mid]!) / 2;
}

/** Let the page paint between blocking single-threaded proofs. */
function yieldToPage(): Promise<void> {
  return new Promise((resolve) => setTimeout(resolve, 0));
}

interface UaMemoryPerformance {
  measureUserAgentSpecificMemory?: () => Promise<{ bytes: number }>;
}

async function pageMemoryMiB(): Promise<number | undefined> {
  const measure = (performance as unknown as UaMemoryPerformance).measureUserAgentSpecificMemory;
  if (!globalThis.crossOriginIsolated || typeof measure !== "function") return undefined;
  const timeout = new Promise<undefined>((resolve) => setTimeout(() => resolve(undefined), 30_000));
  try {
    const result = await Promise.race([measure.call(performance), timeout]);
    return result ? result.bytes / MIB : undefined;
  } catch {
    // Chromium exposes the method but refuses outside secure contexts (plain http off localhost).
    return undefined;
  }
}

async function benchMode(threads: number, options: BenchOptions): Promise<BenchRun> {
  const progress = options.onProgress ?? (() => undefined);
  const startedAt = Date.now();
  const loadStarted = performance.now();
  const vault = await VaultWasm.load({ threads });
  const loadMs = performance.now() - loadStarted;
  const info = vault.prover;
  const label = info.mode === "mt" ? `MT · ${info.threads} threads` : "ST";
  const prf = randomBytes(32);
  try {
    const owner = await vault.open(prf);
    const proofMs: number[] = [];
    let proofBytes = 0;
    const proofSizes: number[] = [];
    for (let rep = 0; rep < Math.max(1, options.repetitions); rep += 1) {
      progress(`${label}: proof ${rep + 1} of ${options.repetitions}…`);
      await yieldToPage();
      const { ms, proofs } = await proveOnce(vault, owner, options.workload);
      const bytes = proofs.reduce((sum, proof) => sum + proof.proofBytes.length, 0);
      if (rep + 1 === Math.max(1, options.repetitions)) options.onSample?.(info.mode, proofs);
      proofMs.push(ms);
      proofBytes = bytes;
      proofSizes.push(bytes);
    }
    const stats = await vault.stats();
    const pageMemory = options.measurePageMemory ? await pageMemoryMiB() : undefined;
    await vault.clear();
    return {
      mode: info.mode, threads: info.threads, workers: info.workers, simd128: info.simd128, loadMs, proofMs, proofSizes,
      coldMs: proofMs[0]!, warmMs: median(proofMs.length > 1 ? proofMs.slice(1) : proofMs), proofBytes,
      wasmPeakMiB: stats.memoryBytes / MIB, threadHighWater: stats.threadHighWater,
      ...(pageMemory !== undefined ? { pageMemoryMiB: pageMemory } : {}),
      startedAt, endedAt: Date.now(),
    };
  } finally {
    prf.fill(0);
    vault.dispose();
  }
}

/** Single-threaded first, then threaded when the page is cross-origin isolated. */
export async function runProverBench(options: BenchOptions): Promise<BenchReport> {
  // Resolve and snapshot the selection before the first asynchronous step.
  // Both vaults and the exported report must refer to the same workload.
  const parameters = { ...options.workload };
  const workload = workloadLabel(parameters);
  options = { ...options, workload: parameters };
  const runs = [await benchMode(1, options)];
  const threads = options.threads ?? defaultProverThreads();
  if (multiThreadAvailable() && threads > 1) runs.push(await benchMode(threads, options));
  const [st, mt] = runs;
  return {
    workload, parameters, settled: false,
    crossOriginIsolated: globalThis.crossOriginIsolated === true,
    hardwareConcurrency: navigator.hardwareConcurrency || 0,
    runs,
    ...(st && mt && mt.mode === "mt" ? { speedup: st.warmMs / mt.warmMs } : {}),
  };
}
