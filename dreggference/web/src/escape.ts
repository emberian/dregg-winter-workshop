// SPDX-License-Identifier: AGPL-3.0-or-later
// Lazy-loaded frozen-vault exit coordinator (`escape.wasm` + Solana RPC + wallet signing).
// Zero bytes of this file or `escape.wasm` are fetched during normal browsing; everything loads
// on demand only when the user opens `#/you/escape`.
import type { Answer } from "../wallet-ext/src/module";
import { type NodeAccount, Node, Solana } from "../wallet-ext/src/node";
import type { Network } from "../wallet-ext/src/wallet";
import type { WayOut } from "../wallet-ext/src/wayout";
import { base58, hex, unhex } from "../wallet-ext/src/wire";
import { type Compiled, compiled as compile } from "../webgpu-prover/run";
import { provers } from "./provers";
import type { FromEscapeWorker, ToEscapeWorker } from "./escape.worker";

let modPromise: Promise<Compiled> | undefined;
const compiled = () => (modPromise ??= compile(provers.escape).catch(e => { modPromise = undefined; throw e; }));

let worker: Worker | undefined;
let seqId = 0;
const pending = new Map<number, { resolve(v: Answer<unknown>): void; reject(e: Error): void }>();

function ensureWorker(): Worker {
  if (worker) return worker;
  const w = (worker = new Worker(new URL("./escape.worker.ts", import.meta.url), { type: "module" }));
  w.onmessage = ({ data }: MessageEvent<FromEscapeWorker>) => {
    const p = pending.get(data.id);
    pending.delete(data.id);
    if ("error" in data) p?.reject(new Error(data.error));
    else p?.resolve(data.answer);
  };
  w.onerror = () => {
    worker = undefined;
    for (const p of pending.values()) p.reject(new Error("The escape module did not start."));
    pending.clear();
  };
  return w;
}

export async function escapeCall<T>(request: Record<string, unknown>, blob?: Uint8Array): Promise<T> {
  const module = await compiled();
  const id = ++seqId;
  const ans = await new Promise<Answer<unknown>>((resolve, reject) => {
    pending.set(id, { resolve, reject });
    ensureWorker().postMessage({ id, module, request, blob } satisfies ToEscapeWorker);
  });
  return ans.ok as T;
}

export type VaultV3Info = {
  frozen: boolean;
  canWindOut: boolean;
  stateRootHex: string;
  seq: number;
  inbox: number;
  solReserve: string;
  lastSettleSlot: number;
  windSlots: number;
  escapeCircuitHex: string;
};

export type PlannedTx = {
  initializeBuffer?: { address: string; owner: string };
  label: string;
  wireHex: string;
  messageHex: string;
  bytes: number;
  units: number;
};

export type CostEstimate = {
  txCount: number;
  feeLamports: number;
  peakTempRentLamports: number;
  vkRentLamports: number;
  ataRentLamports: number;
  refundableRentLamports: number;
  peakSolRequiredLamports: number;
};

export type VkStatus = {
  exists: boolean;
  valid: boolean;
  frozen: boolean;
  written: number;
  totalLen: number;
};

export type SignedAuth =
  | { kind: "ed25519"; public_key_hex: string; signature_hex: string }
  | { kind: "one_time"; vk_hex: string; generation: number; salt: number; shown_hex: string[]; path_hex: string[] };

export type BundledToken = {
  mint_hex: string;
  decimals: number;
  bridge_opening_hex: string;
};

export type SignedAccountEscape = {
  address_hex: string;
  opening_hex?: string;
  unmade_hex?: string;
  bridged?: BundledToken;
  auth: SignedAuth;
};

export type ProvedNoteEscape = {
  root_hex: string;
  nullifier_hex: string;
  mint_hex?: string;
  decimals: number;
  amount: number;
  proof: Record<string, unknown>;
  head_hex: string;
  body_hex: string;
  items_hex: string[];
};

export type FrozenEscapeBundle = {
  version: "ssq-frozen-escape/v1";
  vault_hex: string;
  state_root_hex: string;
  inbox: number;
  to: string;
  accounts: SignedAccountEscape[];
  links: SignedAccountEscape[];
  notes: ProvedNoteEscape[];
};

export type TrackedBuffer = { pdaHex: string; salt: number };

export type PlanAccountOutput = {
  txs: PlannedTx[];
  consentRuns: string[];
  receiptRuns: string[];
  buffers: TrackedBuffer[];
};

export type ActiveEscapeSession = {
  vaultHex: string;
  stateRootHex: string;
  to: string;
  toHex: string;
  payerHex: string;
  saltBase: string;
  bundle: FrozenEscapeBundle;
  openAccountRuns: string[];
  openNoteRuns: string[];
  openStages: string[];
  openConsentRuns: string[];
  openBuffers: TrackedBuffer[];
  createdAt: number;
};

const ACTIVE_KEY = (vaultHex: string) => `solana2/frozen-escape-active/${vaultHex}`;

export function loadActiveSession(vaultHex: string): ActiveEscapeSession | undefined {
  try {
    const raw = localStorage.getItem(ACTIVE_KEY(vaultHex));
    if (!raw) return undefined;
    const parsed = JSON.parse(raw) as ActiveEscapeSession;
    return parsed?.vaultHex === vaultHex && parsed?.bundle?.version === "ssq-frozen-escape/v1" ? parsed : undefined;
  } catch {
    return undefined;
  }
}

export function saveActiveSession(s: ActiveEscapeSession): void {
  try { localStorage.setItem(ACTIVE_KEY(s.vaultHex), JSON.stringify(s)); } catch {}
}

export function clearActiveSession(vaultHex: string): void {
  try { localStorage.removeItem(ACTIVE_KEY(vaultHex)); } catch {}
}

export type DiscoveredAccount = {
  label: string;
  addressHex: string;
  oneTime: boolean;
  vkHex?: string | undefined;
  nonce?: string | undefined;
  lamports: bigint;
  solAlreadyPaid: boolean;
  openingHex: string;
  unmadeHex?: string | undefined;
  seedHex?: string | undefined;
  bridged?: {
    mintHex: string;
    decimals: number;
    asset: string;
    amount: bigint;
    bridgeOpeningHex: string;
    tokenProgramHex: string;
    alreadyPaid: boolean;
    needsAta: boolean;
  };
};

export type DiscoveredNote = {
  nullifierHex: string;
  amount: bigint;
  mintHex?: string;
  decimals: number;
  alreadyPaid: boolean;
  needsAta: boolean;
  tokenProgramHex?: string | undefined;
};

export type DiscoveredEscape = {
  crossed: import("./frozen-token").CrossedToken[];
  vault: VaultV3Info;
  source: string;
  account?: DiscoveredAccount | undefined;
  links: DiscoveredAccount[];
  notes: DiscoveredNote[];
  warnings: string[];
  notesData?: {
    notesAccountHex: string;
    scopeHex: string;
    openingHex: string;
    keyShownHex: string;
    leaves: string[];
    spent: string[];
    records: Record<string, unknown>[];
    toldJsonBytes: Uint8Array;
    bridged: { asset: string; mint: string; decimals: number; bridge_opening: Uint8Array }[];
    poolAsset?: string | undefined;
  } | undefined;
  cost: CostEstimate;
  needsNoteVkSeal: boolean;
  sealedVkHex?: string | undefined;
};

/** Parse raw 64-hex link seed or `/take/<seed>` URL (matches CLI `parse_link_seed`). */
export function parseLinkSeed(raw: string): string | null {
  const s = raw.trim();
  if (!s) return null;
  const direct = s.replace(/^0x/i, "").toLowerCase();
  if (/^[0-9a-f]{64}$/.test(direct)) return direct;
  const m = s.match(/take\/([0-9a-fA-F]{64})/);
  return m ? m[1]!.toLowerCase() : null;
}

/** Read the L1 VaultV3 directly from Solana RPC (works with ZERO network nodes running). */
export async function readVaultOnL1(rpcUrl: string, vaultHex: string, bridgeHex?: string, direct = false): Promise<VaultV3Info> {
  const solana = new Solana(rpcUrl);
  const [acct, slot] = await Promise.all([
    solana.account(base58(vaultHex)),
    solana.ask<number>("getSlot", { commitment: "confirmed" }).catch(() => undefined),
  ]);
  if (!acct) throw new Error("The vault account was not found on Solana RPC.");
  if (bridgeHex && acct.owner !== base58(bridgeHex)) throw new Error("Solana returned a vault owned by another program.");
  return escapeCall<VaultV3Info>({ [direct ? "directVault" : "vaultV3"]: { currentSlot: slot } }, acct.data);
}

/** Inspect an L1 mint to discover its owner program (SPL Token vs Token-2022) and decimals. */
export async function readMintProgram(solana: Solana, mintHex: string): Promise<{ programHex: string; decimals: number }> {
  const info = await solana.account(base58(mintHex));
  if (!info || info.data.length < 82) throw new Error(`SPL mint ${mintHex.slice(0, 12)}… not found on Solana.`);
  const TOKEN = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";
  const TOKEN_2022 = "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb";
  const programHex = info.owner === TOKEN_2022
    ? "06ddf6e1ee758fde18425dbce46ccddab61afc4d83b90d27febdf928d8a18bfc"
    : info.owner === TOKEN
      ? "06ddf6e1d765a193d9cbe146ceeb79ac1cb485ed5f5b37913a8cf5857eff00a9"
      : (() => { throw new Error(`Unsupported token program ${info.owner}`); })();
  return { programHex, decimals: info.data[44]! };
}

/** Fetch verified evidence from ONE surviving light client (`solana-squared follow --serve` or node),
 *  distinguishing clean "account does not exist" (null / 404) from transport or server errors (Z3). */
export async function fetchEvidenceFromLight(
  lightUrl: string,
  addresses: string[],
  notesAccountHex?: string,
): Promise<{
  accounts: Map<string, NodeAccount>;
  accountErrors: Map<string, string>;
  notesAccount?: NodeAccount | undefined;
  notesTold?: Record<string, unknown> | undefined;
  notesError?: string | undefined;
}> {
  const node = new Node(lightUrl);
  const accounts = new Map<string, NodeAccount>();
  const accountErrors = new Map<string, string>();
  const isMissing = (e: unknown) => {
    const m = e instanceof Error ? e.message : String(e);
    return /404|not found|no such/i.test(m);
  };
  await Promise.all(addresses.map(async addr => {
    try {
      const a = await node.lightAccount(addr);
      if (a?.opening_hex) accounts.set(addr, a);
    } catch (e) {
      if (!isMissing(e)) accountErrors.set(addr, e instanceof Error ? e.message : String(e));
    }
  }));
  let notesAccount: NodeAccount | undefined;
  let notesTold: Record<string, unknown> | undefined;
  let notesError: string | undefined;
  if (notesAccountHex) {
    const [naRes, ntRes] = await Promise.all([
      node.lightAccount(notesAccountHex).then(v => ({ ok: v, err: undefined as string | undefined }), e => ({ ok: null, err: isMissing(e) ? undefined : (e instanceof Error ? e.message : String(e)) })),
      node.lightNotes().then(v => ({ ok: v, err: undefined as string | undefined }), e => ({ ok: null, err: isMissing(e) ? undefined : (e instanceof Error ? e.message : String(e)) })),
    ]);
    if (naRes.ok?.opening_hex) notesAccount = naRes.ok;
    if (ntRes.ok) notesTold = ntRes.ok;
    notesError = naRes.err ?? ntRes.err;
  }
  return { accounts, accountErrors, notesAccount, notesTold, notesError };
}

/** Whether a file is the last state of a network, as a follower leaves it (`exit.ssq`), and not its coded stripes. */
export const isLastState = (file: Uint8Array): boolean => new TextDecoder().decode(file.subarray(0, 8)) === "SSQEND01";

/** What the file of a network that is gone says of these accounts and of the private notes: its last state, or its coded stripes, which are replayed. */
export async function replayZodaEvidence(
  blob: Uint8Array,
  addresses: string[],
  bridgedMints: { mint: string; decimals: number }[],
  notesAccountHex?: string,
) {
  return escapeCall<{
    stateRootHex: string;
    inbox: number;
    seq: number;
    accounts: {
      addressHex: string;
      lamports: string;
      nonce: string | null;
      vkHex?: string;
      tag: number;
      openingHex: string;
      bridged?: { mintHex: string; decimals: number; asset: string; amount: string; bridgeOpeningHex: string };
    }[];
    bridgeOpenings: { mintHex: string; decimals: number; asset: string; bridgeOpeningHex: string }[];
    notes?: { addressHex: string; openingHex: string; told: Record<string, unknown> };
  }>(
    {
      replayZoda: {
        accounts: addresses,
        notesAccountHex: notesAccountHex ?? null,
        bridgedMints: bridgedMints.map(m => ({ mintHex: m.mint, decimals: m.decimals })),
      },
    },
    blob,
  );
}

/** Extract ALL candidate openings (newest first) from a cached `solana2-way-out.json` for `vaultHex` (W7). */
export function openingsFromWayOut(w: WayOut | undefined, vaultHex: string): NodeAccount[] {
  if (!w || w.vault !== vaultHex || !Array.isArray(w.kept) || !w.kept.length) return [];
  return w.kept.map(p => ({
    seq: p.seq,
    lamports: p.lamports,
    nonce: p.nonce,
    account_hex: p.account_hex,
    opening_hex: p.opening_hex,
    package_hex: "",
    owner_hex: p.owner_hex,
    data_hex: p.data_hex,
    number: null,
    escape: p.escape,
    ...(p.bridged ? { bridged: p.bridged } : {}),
  }));
}

/** What opens the account under the vault's settled root. A node says it as the data of an escape, which begins with a byte for who shows it; its `opening_hex` is a light client's proof, of another shape. */
export const openingOf = (a: NodeAccount): string | undefined => a.escape?.self ? a.escape.self.slice(2) : a.opening_hex || undefined;

export type TxSigner = (unsignedWireHex: string) => Promise<string>;

async function freshBlockhashHex(solana: Solana): Promise<string> {
  return hex(unbase58_32(await solana.blockhash()));
}

/** Stamp a fresh blockhash right before signing EVERY tx (W8) so long chunked uploads never expire. */
export async function sendPlanned(solana: Solana, signTx: TxSigner, tx: PlannedTx): Promise<string> {
  if (tx.initializeBuffer) {
    const { address, owner } = tx.initializeBuffer;
    const existing = await solana.account(base58(address));
    if (existing?.data.length) {
      if (existing.owner !== base58(owner)) throw new Error("A different program owns this upload buffer.");
      return "";
    }
  }
  const bh = await freshBlockhashHex(solana);
  const stamped = await escapeCall<{ wireHex: string; messageHex: string }>({
    setBlockhash: { wireHex: tx.wireHex, blockhashHex: bh },
  });
  const signedHex = await signTx(stamped.wireHex);
  return solana.send(unhex(signedHex)).catch(e => { throw new Error(`${tx.label}: ${e instanceof Error ? e.message : String(e)}`); });
}

export type SubmitFailure = { label: string; error: string };

/** Execute a complete `FrozenEscapeBundle` directly from the browser on Solana L1.
 *  Continues past per-item errors, stamps fresh blockhashes per tx, fetches full VK bytes before
 *  iteration 0, and records open temporary PDAs for deterministic resume or rent reclamation. */
export async function submitFrozenBundle(opts: {
  network: Network;
  vault: VaultV3Info;
  bundle: FrozenEscapeBundle;
  payerHex: string;
  toHex: string;
  signTx: TxSigner;
  mintPrograms: Map<string, string>;
  skipSol: Set<string>;
  skipToken: Set<string>;
  skipNotes: Set<string>;
  missingAtas: Set<string>;
  sealedVkHex?: string | undefined;
  saltBase?: bigint;
  onTrackTemp?: (kind: "accountRun" | "noteRun" | "stage" | "consent", pdaHex: string) => void;
  onTrackBuffer?: (buf: TrackedBuffer) => void;
  onProgress?: (msg: string) => void;
}): Promise<{ signatures: string[]; failures: SubmitFailure[]; saltBase: bigint }> {
  const { network, vault, bundle, payerHex, toHex, signTx, mintPrograms, onProgress, onTrackTemp, onTrackBuffer } = opts;
  const direct = network.escape?.direct === true;
  const escapeVerifierHex = network.escape?.verifier;
  if (!escapeVerifierHex) throw new Error("This network descriptor does not pin an escape verifier program.");
  const solana = new Solana(network.rpc);
  const signatures: string[] = [];
  const failures: SubmitFailure[] = [];
  const createdAtas = new Set<string>();

  // Note saltBase is preserved across resumes so the ~1.8 SOL proof stage PDA resumes in place.
  let saltBase = opts.saltBase;
  if (saltBase === undefined) {
    const rnd = new Uint32Array(2);
    crypto.getRandomValues(rnd);
    saltBase = ((BigInt(rnd[0]!) << 20n) ^ BigInt(rnd[1]!)) & 0xffffffffffffn;
  }
  const initialSaltBase = saltBase;

  // Z1: Accounts & links always take a FRESH salt per attempt (their signature is fixed, zero proof
  // stage to lose) so resuming never collides with a consent run or receipt opened on an earlier try!
  const acctRnd = new Uint32Array(2);
  crypto.getRandomValues(acctRnd);
  let acctSalt = ((BigInt(acctRnd[0]!) << 20n) ^ BigInt(acctRnd[1]!)) & 0xffffffffffffn;

  // 1. Accounts + un-opened payment links (each isolated so one bad item never blocks the rest)
  const items: Array<{ label: string; item: SignedAccountEscape }> = [
    ...bundle.accounts.map((item, i) => ({ label: `Account #${i + 1} (${item.address_hex.slice(0, 8)}…)`, item })),
    ...bundle.links.map((item, i) => ({ label: `Payment link #${i + 1} (${item.address_hex.slice(0, 8)}…)`, item })),
  ];
  for (const { label, item } of items) {
    acctSalt += 100n;
    const itemSalt = Number(acctSalt & 0x1fffffffffffffn);
    const skipS = opts.skipSol.has(item.address_hex);
    const tokKey = item.bridged ? `${item.address_hex}:${item.bridged.mint_hex}` : "";
    const skipT = !item.bridged || opts.skipToken.has(tokKey);
    if (skipS && skipT) continue;
    const mintHex = item.bridged?.mint_hex;
    const needsAta = Boolean(!skipT && mintHex && opts.missingAtas.has(mintHex) && !createdAtas.has(mintHex));
    try {
      const blockhashHex = await freshBlockhashHex(solana);
      const planned = await escapeCall<PlanAccountOutput>({
        planAccount: {
          direct,
          instanceHex: network.instance,
          vaultHex: network.vault,
          bridgeHex: network.bridge,
          escapeVerifierHex,
          exitVerifierHex: network.escape?.exitVerifier ?? null,
          exitTier: network.escape?.exitTier ?? 1,
          stateRootHex: vault.stateRootHex,
          inbox: vault.inbox,
          payerHex,
          toHex,
          blockhashHex,
          salt: itemSalt,
          item,
          tokenProgramHex: mintHex ? mintPrograms.get(mintHex) ?? null : null,
          needsAta,
          skipSol: skipS,
          skipToken: skipT,
        },
      });
      for (const r of planned.consentRuns) onTrackTemp?.("consent", r);
      for (const r of planned.receiptRuns) onTrackTemp?.("accountRun", r);
      for (const b of planned.buffers) onTrackBuffer?.(b);
      for (const tx of planned.txs) {
        onProgress?.(`${label}: ${tx.label}…`);
        signatures.push(await sendPlanned(solana, signTx, tx));
      }
      if (needsAta && mintHex) createdAtas.add(mintHex);
    } catch (e) {
      failures.push({ label, error: e instanceof Error ? e.message : String(e) });
    }
  }

  // 2. Proved private notes (SOL + bridged tokens)
  const exitVerifierHex = network.escape?.exitVerifier;
  if (bundle.notes.length && !exitVerifierHex) {
    failures.push({ label: "Private notes", error: "This network descriptor does not pin a note exit verifier program." });
    return { signatures: signatures.filter(Boolean), failures, saltBase: initialSaltBase };
  }
  // Once the key of the note verifier is sealed it stays so: it is two megabytes, and is read no more.
  let sealed = opts.sealedVkHex;
  for (let ni = 0; ni < bundle.notes.length; ni++) {
    const note = bundle.notes[ni]!;
    saltBase += 200n;
    const noteSalt = Number(saltBase & 0x1fffffffffffffn);
    if (opts.skipNotes.has(note.nullifier_hex)) continue;
    const label = `Private note #${ni + 1} (${note.nullifier_hex.slice(0, 8)}…)`;
    const mintHex = note.mint_hex;
    const tokProg = mintHex ? mintPrograms.get(mintHex) ?? null : null;
    try {
      // W6: derive ALL four PDAs BEFORE iteration 0 so we inspect live on-chain VK/stage/run/nullifier first!
      const pdas = await escapeCall<{
        ownVkPdaHex: string;
        stagePdaHex: string;
        runPdaHex: string;
        nullifierPdaHex: string;
      }>({
        [direct ? "directNotePdas" : "notePdas"]: {
          ...(direct ? { notesAccountHex: network.escape?.notesAccount } : {}),
          vaultHex: network.vault,
          bridgeHex: network.bridge,
          escapeVerifierHex,
          exitVerifierHex: exitVerifierHex!,
          payerHex,
          salt: noteSalt,
          note,
        },
      });
      onTrackTemp?.("noteRun", pdas.runPdaHex);
      onTrackTemp?.("stage", pdas.stagePdaHex);

      let crankNonce = 0;
      let finished = false;
      for (let iter = 0; iter < 512; iter++) {
        const [vkInfo, stageInfo, runInfo, nfInfo] = await Promise.all([
          sealed ? Promise.resolve(undefined) : solana.account(base58(pdas.ownVkPdaHex)),
          solana.account(base58(pdas.stagePdaHex)),
          solana.account(base58(pdas.runPdaHex)),
          solana.account(base58(pdas.nullifierPdaHex)),
        ]);
        if (vkInfo && (await escapeCall<VkStatus>({ [direct ? "inspectDirectVk" : "inspectVk"]: {} }, vkInfo.data)).frozen) sealed = pdas.ownVkPdaHex;
        const blockhashHex = await freshBlockhashHex(solana);
        const needsAta = Boolean(mintHex && opts.missingAtas.has(mintHex) && !createdAtas.has(mintHex));
        const step = await escapeCall<{
          done: boolean;
          phase: string;
          vkPdaHex: string;
          stagePdaHex: string;
          runPdaHex: string;
          nullifierPdaHex: string;
          txs: PlannedTx[];
        }>({
          [direct ? "planDirectNoteStep" : "planNoteStep"]: {
            ...(direct ? { notesAccountHex: network.escape?.notesAccount, namedHex: network.escape?.named,
              instanceHex: network.instance, stateRootHex: vault.stateRootHex, inbox: vault.inbox } : {}),
            vaultHex: network.vault,
            bridgeHex: network.bridge,
            escapeVerifierHex,
            exitVerifierHex: exitVerifierHex!,
            payerHex,
            toHex,
            blockhashHex,
            salt: noteSalt,
            note,
            tokenProgramHex: tokProg,
            needsAta,
            sealedVkHex: sealed ?? null,
            // Pass FULL VK bytes and FULL run bytes so wire VK offsets + note run stage (`nw 7 == 3`) are checked (W6, Z1)!
            vkDataHex: vkInfo && !sealed ? hex(vkInfo.data) : "",
            stageDataHex: stageInfo ? hex(stageInfo.data) : "",
            runDataHex: runInfo ? hex(runInfo.data) : "",
            runExists: Boolean(runInfo && runInfo.data.length > 0),
            paid: Boolean(nfInfo && nfInfo.data.length >= 8),
            crankNonce: crankNonce++,
          },
        });
        if (step.done) {
          finished = true;
          break;
        }
        for (const tx of step.txs) {
          if (tx.initializeBuffer) onTrackBuffer?.({ pdaHex: tx.initializeBuffer.address, salt: 0 });
          onProgress?.(`${label} (${step.phase}): ${tx.label}…`);
          signatures.push(await sendPlanned(solana, signTx, tx));
        }
        if (step.phase === "ata" && mintHex) createdAtas.add(mintHex);
      }
      if (!finished) {
        throw new Error("Private note withdrawal did not finish within 512 verification steps.");
      }
    } catch (e) {
      failures.push({ label, error: e instanceof Error ? e.message : String(e) });
    }
  }
  return { signatures: signatures.filter(Boolean), failures, saltBase: initialSaltBase };
}

/** Reclaim rent from any open temporary receipt, proof-stage, consent, or buffer PDAs left by an interrupted run (W8, Z1). */
export async function reclaimEscapeRent(opts: {
  network: Network;
  session: Pick<ActiveEscapeSession, "payerHex" | "openBuffers" | "openAccountRuns" | "openNoteRuns" | "openConsentRuns" | "openStages">;
  signTx: TxSigner;
  keepStages?: boolean;
  onProgress?: (msg: string) => void;
}): Promise<string[]> {
  const { network, session, signTx, onProgress } = opts;
  const escapeVerifierHex = network.escape?.verifier;
  if (!escapeVerifierHex) throw new Error("No escape verifier program is pinned.");
  const solana = new Solana(network.rpc);
  const checkExisting = async (hexList: string[]) => {
    const uniq = Array.from(new Set(hexList.filter(Boolean)));
    const found: string[] = [];
    for (let i = 0; i < uniq.length; i += 100) {
      const slice = uniq.slice(i, i + 100);
      const infos = await solana.accounts(slice.map(h => base58(h)));
      slice.forEach((h, idx) => {
        if (infos[idx] && infos[idx]!.data.length > 0) found.push(h);
      });
    }
    return found;
  };
  const uniqBuffers = Array.from(new Map((session.openBuffers ?? []).map(b => [b.pdaHex, b])).values());
  const existingBufHex = new Set(await checkExisting(uniqBuffers.map(b => b.pdaHex)));
  const closeBuffers = uniqBuffers.filter(b => existingBufHex.has(b.pdaHex));
  const runCandidates = opts.keepStages
    ? (session.openAccountRuns ?? [])
    : [...(session.openAccountRuns ?? []), ...(session.openNoteRuns ?? [])];
  const [closeRuns, closeStages, closeConsentRuns] = await Promise.all([
    checkExisting(runCandidates),
    opts.keepStages ? Promise.resolve([]) : checkExisting(session.openStages ?? []),
    checkExisting(session.openConsentRuns ?? []),
  ]);
  if (!closeRuns.length && !closeStages.length && !closeConsentRuns.length && !closeBuffers.length) {
    return [];
  }
  const blockhashHex = await freshBlockhashHex(solana);
  const txs = await escapeCall<PlannedTx[]>({
    planCleanup: {
      direct: network.escape?.direct === true,
      escapeVerifierHex,
      exitVerifierHex: network.escape?.exitVerifier ?? null,
      payerHex: session.payerHex,
      blockhashHex,
      closeRuns,
      closeStages,
      closeConsentRuns,
      closeBuffers,
    },
  });
  const sigs: string[] = [];
  for (const tx of txs) {
    onProgress?.(`${tx.label}…`);
    sigs.push(await sendPlanned(solana, signTx, tx));
  }
  return sigs;
}

const B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
export function unbase58_32(s: string): Uint8Array {
  const out = new Uint8Array(32);
  for (const ch of s.trim()) {
    let carry = B58.indexOf(ch);
    if (carry < 0) throw new Error("Invalid Solana base58 address.");
    for (let i = 31; i >= 0; i--) {
      carry += out[i]! * 58;
      out[i] = carry & 0xff;
      carry >>= 8;
    }
    if (carry !== 0) throw new Error("Solana base58 address overflows 32 bytes.");
  }
  return out;
}
