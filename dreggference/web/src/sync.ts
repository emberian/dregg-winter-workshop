import { objectBoolean, objectNumber, objectString, objectValue } from "./api";
import type { JsonObject } from "./api";
import { addressToBytes32, base64ToBytes, bytesToBase64, bytesToHex, hexToBytes } from "./encoding";
import type { DiscoveredNote, PoiWitnessInput, QuadPathStep, VaultWasm, WalletDescriptor } from "./vault";

export type AssetKey = "wsol" | "usdc" | "dregg";

/**
 * Which note tree a leaf lives in. `pool5_l1` is the on-chain `DRGPOOL5` tree; `layerless_spine` holds
 * what the relay settles in its own ledger (fiat escrows and proceeds, and spine JoinSplits of
 * those notes). Leaf indices restart at 0 in each tree.
 */
export type LeafTree = "pool5_l1" | "layerless_spine";

export interface AssetInfo {
  key: AssetKey;
  symbol: string;
  mint: string;
  id: Uint8Array;
  decimals: number;
}

export interface NetworkInfo {
  raw: JsonObject;
  network: string | undefined;
  assets: Partial<Record<AssetKey, AssetInfo>>;
  poolRoot: Uint8Array | undefined;
  poolScope: Uint8Array | undefined;
  poolDepth: number;
  leafCount: number;
  spineLeafCount: number;
  spineTip: number;
  currentSlot?: bigint;
  cleanAssociationRoot: Uint8Array | undefined;
  badGapRoot: Uint8Array | undefined;
  relayer: Uint8Array | undefined;
  relayerOwnerRoot: Uint8Array | undefined;
  programId: string | undefined;
}

export interface JoinSplitPlacement {
  /** Display hint only. The vault checks every pair the same way. */
  atomicSwap?: boolean;
  firstIndex: bigint;
  commitments: [Uint8Array, Uint8Array];
  memoHash: Uint8Array;
  memos: [Uint8Array, Uint8Array];
  paths: [QuadPathStep[], QuadPathStep[]];
}

/** Roots, openings, PoI witnesses, and discovery memos of one note tree. */
export interface TreeSync {
  poolRoot: Uint8Array | undefined;
  leafCount: number | undefined;
  cleanAssociationRoot: Uint8Array | undefined;
  badGapRoot: Uint8Array | undefined;
  envelopes: Uint8Array[];
  placements: JoinSplitPlacement[];
  paths: Map<string, QuadPathStep[]>;
  associationWitnesses: unknown[];
}

export interface SyncInfo extends TreeSync {
  poolScope: Uint8Array | undefined;
  spineTip: number | undefined;
  poolDepth: number | undefined;
  poiDepth: number;
  spentNullifiers: Set<string>;
  /** The daemon's `spine_tree` section; absent from daemons that predate it. */
  spine: TreeSync | undefined;
}

function optionalBytes32(value: unknown, ...keys: string[]): Uint8Array | undefined {
  const encoded = objectString(value, ...keys);
  return encoded ? addressToBytes32(encoded) : undefined;
}

function safeCount(value: unknown, ...keys: string[]): number | undefined {
  const count = objectNumber(value, ...keys);
  if (count === undefined) return undefined;
  if (!Number.isSafeInteger(count) || count < 0) throw new Error("Daemon returned an invalid tree counter.");
  return count;
}

function assetInfo(key: AssetKey, value: unknown): AssetInfo {
  const symbol = key === "wsol" ? "wSOL" : key === "usdc" ? "USDC" : "DREGG";
  const mint = typeof value === "string" ? value : objectString(value, "mint", "address", "pubkey", "id");
  if (!mint) throw new Error(`Daemon status is missing the ${symbol} mint.`);
  const encodedId = typeof value === "object" && value !== null
    ? objectString(value, "asset_id", "assetId", "id_hex") ?? mint
    : mint;
  const defaults = { wsol: 9, usdc: 6, dregg: 9 } as const;
  const decimals = objectNumber(value, "decimals") ?? defaults[key];
  if (!Number.isInteger(decimals) || decimals < 0 || decimals > 18) throw new Error(`Invalid ${symbol} decimal count.`);
  return { key, symbol, mint, id: addressToBytes32(encodedId, `${symbol} asset ID`), decimals };
}

export function readNetworkStatus(raw: JsonObject): NetworkInfo {
  const network = objectString(raw, "network", "cluster");
  if (network && network !== "solana-devnet" && network !== "devnet") {
    throw new Error(`Refusing non-Devnet daemon network: ${network}`);
  }
  const assetsRaw = objectValue(raw, "assets");
  const assets: NetworkInfo["assets"] = {};
  for (const key of ["wsol", "usdc", "dregg"] as const) {
    const value = objectValue(assetsRaw, key);
    if (value !== undefined) assets[key] = assetInfo(key, value);
  }
  const poolDepth = safeCount(raw, "pool_depth", "pool5_depth") ?? 2;
  if (poolDepth !== 2 && poolDepth !== 12) throw new Error("Daemon returned an unsupported DRGPOOL5 depth.");
  const slot = objectString(raw, "current_slot", "slot");
  return {
    raw, network, assets, poolDepth,
    poolRoot: optionalBytes32(raw, "current_pool_root", "pool_root"),
    poolScope: optionalBytes32(raw, "pool_scope", "pool5_scope"),
    leafCount: safeCount(raw, "leaf_count", "leaves") ?? 0,
    spineLeafCount: safeCount(objectValue(raw, "spine_tree"), "leaf_count") ?? 0,
    spineTip: safeCount(raw, "spine_tip_height", "spine_tip") ?? 0,
    ...(slot && /^\d+$/.test(slot) ? { currentSlot: BigInt(slot) } : {}),
    cleanAssociationRoot: optionalBytes32(raw, "clean_assoc_root"),
    badGapRoot: optionalBytes32(raw, "bad_gap_root"),
    relayer: optionalBytes32(raw, "relayer", "relayer_pubkey", "relayer_account"),
    relayerOwnerRoot: optionalBytes32(raw, "relayer_owner_root", "relayer_owner_root5"),
    programId: objectString(raw, "dreggfi_program_id"),
  };
}

function wireBytes(value: unknown): Uint8Array {
  if (Array.isArray(value) && value.every((item) => typeof item === "number" && item >= 0 && item <= 255)) {
    return Uint8Array.from(value as number[]);
  }
  if (typeof value !== "string" || !value) throw new Error("Expected an encoded binary value.");
  const bare = value.startsWith("0x") ? value.slice(2) : value;
  if (/^(?:[0-9a-fA-F]{2})+$/.test(bare) && (value.startsWith("0x") || bare.startsWith("4452474449534332"))) {
    return hexToBytes(bare);
  }
  return base64ToBytes(value);
}

function parsePathStep(value: unknown): QuadPathStep {
  const position = objectNumber(value, "position", "pos");
  const rawSiblings = objectValue(value, "siblings");
  if (position === undefined || position < 0 || position > 3 || !Array.isArray(rawSiblings) || rawSiblings.length !== 3) {
    throw new Error("Malformed 4-ary Merkle path step.");
  }
  const siblings = rawSiblings.map((sibling) => {
    if (typeof sibling !== "string") throw new Error("Merkle siblings must be encoded strings.");
    return addressToBytes32(sibling, "Merkle sibling");
  });
  return { position, siblings: siblings as [Uint8Array, Uint8Array, Uint8Array] };
}

function parsePath(value: unknown): QuadPathStep[] {
  const wrapped = objectValue(value, "path") ?? objectValue(value, "steps") ?? value;
  if (Array.isArray(wrapped)) return wrapped.map(parsePathStep);
  const bytes = wireBytes(wrapped);
  if (bytes.length === 0 || bytes.length % 97 !== 0) throw new Error("Packed Merkle path length must be a non-zero multiple of 97 bytes.");
  const steps: QuadPathStep[] = [];
  for (let offset = 0; offset < bytes.length; offset += 97) {
    steps.push({
      position: bytes[offset]!,
      siblings: [bytes.slice(offset + 1, offset + 33), bytes.slice(offset + 33, offset + 65), bytes.slice(offset + 65, offset + 97)],
    });
  }
  return steps;
}

function readEnvelopes(raw: JsonObject): Uint8Array[] {
  const value = objectValue(raw, "drgdisc2_memos") ?? objectValue(raw, "memos") ?? objectValue(raw, "envelopes") ?? [];
  if (!Array.isArray(value)) throw new Error("Daemon sync memos must be an array.");
  return value.map((entry) => {
    const encoded = typeof entry === "string" || Array.isArray(entry)
      ? entry
      : objectValue(entry, "envelope") ?? objectValue(entry, "memo") ?? objectValue(entry, "drgdisc2_memo") ?? objectValue(entry, "data");
    return wireBytes(encoded);
  });
}

function readPaths(raw: JsonObject): Map<string, QuadPathStep[]> {
  const value = objectValue(raw, "paths") ?? objectValue(raw, "merkle_paths") ?? objectValue(raw, "pool_paths");
  const paths = new Map<string, QuadPathStep[]>();
  if (value === undefined) return paths;
  if (Array.isArray(value)) {
    for (const entry of value) {
      const leaf = objectString(entry, "leaf_index", "leaf_idx", "leaf");
      if (!leaf || !/^\d+$/.test(leaf)) throw new Error("Merkle path record is missing its leaf index.");
      paths.set(BigInt(leaf).toString(), parsePath(entry));
    }
    return paths;
  }
  if (typeof value === "object" && value !== null) {
    for (const [leaf, path] of Object.entries(value)) {
      if (!/^\d+$/.test(leaf)) throw new Error("Merkle path map has a non-numeric leaf index.");
      paths.set(BigInt(leaf).toString(), parsePath(path));
    }
    return paths;
  }
  throw new Error("Daemon sync paths must be an array or object map.");
}

function readSpent(raw: JsonObject): Set<string> {
  const value = objectValue(raw, "spent_nullifiers") ?? objectValue(raw, "spent") ?? [];
  if (!Array.isArray(value)) throw new Error("Spent nullifiers must be an array.");
  return new Set(value.map((item) => {
    if (typeof item !== "string") throw new Error("Spent nullifier must be a string.");
    return addressToBytes32(item, "Spent nullifier").reduce((hex, byte) => hex + byte.toString(16).padStart(2, "0"), "");
  }));
}

function readPlacements(raw: JsonObject, paths: TreeSync["paths"], count: number | undefined): JoinSplitPlacement[] {
  const pairs = objectValue(raw, "drgdisc3_pairs") ?? [];
  if (!Array.isArray(pairs)) throw new Error("Malformed JoinSplit placements.");
  return pairs.map((pair): JoinSplitPlacement => {
    const first = safeCount(pair, "first_leaf_index");
    const memos = objectValue(pair, "memos");
    if (first === undefined || count === undefined || first + 1 >= count ||
        !Array.isArray(memos) || memos.length !== 2) throw new Error("Invalid JoinSplit placement.");
    const path0 = paths.get(String(first));
    const path1 = paths.get(String(first + 1));
    if (!path0 || !path1) throw new Error("Both JoinSplit outputs need Merkle paths.");
    return {
      atomicSwap: objectBoolean(pair, "atomic_swap") === true,
      firstIndex: BigInt(first),
      commitments: [hexToBytes(objectString(pair, "cm_out0") ?? "", 32), hexToBytes(objectString(pair, "cm_out1") ?? "", 32)],
      memoHash: hexToBytes(objectString(pair, "memo_hash") ?? "", 32),
      memos: [wireBytes(memos[0]), wireBytes(memos[1])],
      paths: [path0, path1],
    };
  });
}

function readTree(raw: JsonObject): TreeSync {
  const paths = readPaths(raw);
  const leafCount = safeCount(raw, "leaf_count", "leaves");
  const association = objectValue(raw, "association_witnesses") ?? objectValue(raw, "poi_witnesses") ?? objectValue(raw, "association_paths") ?? [];
  if (!Array.isArray(association)) throw new Error("Association witnesses must be an array.");
  return {
    poolRoot: optionalBytes32(raw, "current_pool_root", "pool_root"),
    leafCount,
    cleanAssociationRoot: optionalBytes32(raw, "clean_assoc_root"),
    badGapRoot: optionalBytes32(raw, "bad_gap_root"),
    envelopes: readEnvelopes(raw),
    paths,
    placements: readPlacements(raw, paths, leafCount),
    associationWitnesses: association,
  };
}

export function readSync(raw: JsonObject): SyncInfo {
  const poiDepth = safeCount(raw, "poi_depth", "association_depth") ?? 2;
  if (![2, 6, 12].includes(poiDepth)) throw new Error("Daemon returned an unsupported association-tree depth.");
  const spineRaw = objectValue(raw, "spine_tree");
  if (spineRaw !== undefined && (typeof spineRaw !== "object" || spineRaw === null || Array.isArray(spineRaw))) {
    throw new Error("Daemon sync spine_tree must be an object.");
  }
  return {
    ...readTree(raw),
    poolScope: optionalBytes32(raw, "pool_scope", "pool5_scope"),
    spineTip: safeCount(raw, "spine_tip_height", "spine_tip"),
    poolDepth: safeCount(raw, "pool_depth", "pool5_depth"),
    poiDepth,
    spentNullifiers: readSpent(raw),
    spine: spineRaw === undefined ? undefined : readTree(spineRaw as JsonObject),
  };
}

/** Collect the daemon's bounded pages only while they refer to the same snapshot. */
export async function readSyncPages(load: (cursor: number) => Promise<JsonObject>): Promise<SyncInfo> {
  return collectPages(load);
}

async function collectPages(
  load: (cursor: number) => Promise<JsonObject>,
  consume?: (page: SyncInfo, cursor: number) => Promise<void>,
  replay?: { into: SyncInfo; before: number },
): Promise<SyncInfo> {
  let cursor = 0;
  let all = replay?.into;
  const id = (x?: Uint8Array) => x && bytesToHex(x);
  const changed = () => new Error("The note trees changed during sync. Refresh to read the new snapshot.");
  function checkTree(base: TreeSync, page: TreeSync): void {
    if (id(base.poolRoot) !== id(page.poolRoot) || base.leafCount !== page.leafCount ||
        id(base.cleanAssociationRoot) !== id(page.cleanAssociationRoot) || id(base.badGapRoot) !== id(page.badGapRoot)) throw changed();
  }
  function merge(base: TreeSync, page: TreeSync): void {
    base.envelopes.push(...page.envelopes);
    base.placements.push(...page.placements);
    base.associationWitnesses.push(...page.associationWitnesses);
    for (const [index, path] of page.paths) {
      if (!replay || !base.paths.has(index)) base.paths.set(index, path);
    }
  }
  for (;;) {
    const raw = await load(cursor);
    const page = readSync(raw);
    if ((safeCount(raw, "page_after") ?? 0) !== cursor) throw changed();
    if (all) {
      if (id(page.poolScope) !== id(all.poolScope) || page.poolDepth !== all.poolDepth ||
          page.poiDepth !== all.poiDepth || page.spineTip !== all.spineTip ||
          Boolean(page.spine) !== Boolean(all.spine)) throw changed();
      checkTree(all, page);
      if (all.spine && page.spine) checkTree(all.spine, page.spine);
    }
    await consume?.(page, cursor);
    if (!all) all = page;
    else {
      merge(all, page);
      if (all.spine && page.spine) merge(all.spine, page.spine);
      for (const nf of page.spentNullifiers) all.spentNullifiers.add(nf);
    }
    if (!objectBoolean(raw, "has_more")) {
      if (replay) throw changed();
      break;
    }
    const next = safeCount(raw, "next_cursor");
    if (next === undefined || next <= cursor) throw new Error("Invalid sync page cursor.");
    if (replay && next === replay.before) break;
    if (replay && next > replay.before) throw changed();
    cursor = next;
  }
  return all;
}

/** Bind both outputs and the destination tree before their actual placement is known. */
export async function sealTransfer(
  vault: VaultWasm, scope: Uint8Array, recipients: [WalletDescriptor, WalletDescriptor],
  outputs: [Uint8Array, Uint8Array], tree: LeafTree,
) {
  const memos = await vault.sealJoinSplitPair(scope, recipients, outputs, tree);
  return { memos, relayFields: { output_tree: tree, drgdisc3_memos: memos.map(bytesToBase64) } };
}

export type SendPlacement = { tree: LeafTree; firstIndex: bigint; swapHint?: boolean };
export type OwnedNote = DiscoveredNote & { tree: LeafTree; pairHash: string | null };

/** Only record pairs whose change slot we opened. A legacy envelope at
 * the same index must never count as evidence for a paired delivery. */
export async function scanTree(vault: VaultWasm, scope: Uint8Array, tree: LeafTree, depth: number, sync: TreeSync,
                               returns?: Map<string, SendPlacement>) {
  const found: OwnedNote[] = (await vault.scan(scope, sync.envelopes)).map(note => ({ ...note, tree, pairHash: null }));
  for (const pair of sync.placements) {
    if (!sync.poolRoot) throw new Error("JoinSplit discovery requires the tree root.");
    const opened = await vault.scanJoinSplitMemos(scope, tree, sync.poolRoot, depth, pair);
    const pairHash = bytesToHex(pair.memoHash);
    if (returns && opened.some(note => note.memoIndex === 1)) {
      // A wrong display hint must never suppress a match by exact hash.
      returns.set(pairHash, { tree, firstIndex: pair.firstIndex, ...(pair.atomicSwap && { swapHint: true }) });
    }
    for (const note of opened) found.push({ ...note, tree, pairHash });
  }
  return found;
}

/** Retain one page plus owned witnesses. Pairs include both paths, but
 * legacy memos and spent nullifiers paginate independently of leaf indices. */
export async function scanSyncPages(
  vault: VaultWasm, load: (cursor: number) => Promise<JsonObject>,
  defaults: Pick<NetworkInfo, "poolScope" | "poolDepth">,
) {
  const found: Awaited<ReturnType<typeof scanTree>> = [];
  const discovered: Record<LeafTree, Map<string, number>> = {
    pool5_l1: new Map(), layerless_spine: new Map(),
  };
  const ownedNullifiers = new Set<string>();
  const sendPlacements = new Map<string, SendPlacement>();
  let envelopeCount = 0;
  let sawSpent = false;
  let replayBefore = 0;

  function prune(page: SyncInfo, cursor: number, replay: boolean) {
    function retain(tree: LeafTree, data: TreeSync) {
      // On replay only recover witnesses for notes discovered *after* this
      // page. Never replace the paths already checked with a paired memo.
      const keep = (key: string) => {
        const first = discovered[tree].get(key);
        return first !== undefined && (!replay || first > cursor);
      };
      for (const key of data.paths.keys()) if (!keep(key)) data.paths.delete(key);
      data.associationWitnesses = data.associationWitnesses.filter(record => {
        const index = objectString(record, "deposit_leaf_idx", "deposit_leaf_index", "leaf_index", "leaf_idx");
        return index !== undefined && /^\d+$/.test(index) && keep(String(BigInt(index)));
      });
      data.envelopes = [];
      data.placements = [];
    }
    retain("pool5_l1", page);
    if (page.spine) retain("layerless_spine", page.spine);
    for (const nf of page.spentNullifiers) if (!ownedNullifiers.has(nf)) page.spentNullifiers.delete(nf);
  }

  const sync = await collectPages(load, async (page, cursor) => {
    const scope = page.poolScope ?? defaults.poolScope;
    if (!scope) throw new Error("The daemon must provide pool_scope.");
    const depth = page.poolDepth ?? defaults.poolDepth;
    const consume = async (tree: LeafTree, data: TreeSync) => {
      // Use public feed shape only. Even an empty wallet requests the same
      // prefix and never asks the daemon for a particular owned leaf.
      if (data.envelopes.length || (sawSpent && data.placements.length)) replayBefore = cursor;
      envelopeCount += data.envelopes.length + 2 * data.placements.length;
      for (const note of await scanTree(vault, scope, tree, depth, data, sendPlacements)) {
        const key = String(note.leafIndex);
        if (!discovered[tree].has(key)) discovered[tree].set(key, cursor);
        ownedNullifiers.add(bytesToHex(note.nullifier));
        found.push(note);
      }
    };
    await consume("pool5_l1", page);
    if (page.spine) await consume("layerless_spine", page.spine);
    sawSpent ||= page.spentNullifiers.size > 0;
    prune(page, cursor, false);
  });
  if (replayBefore) {
    await collectPages(load, async (page, cursor) => prune(page, cursor, true),
      { into: sync, before: replayBefore });
  }
  // Anyone can seal an envelope to a public descriptor. Check its actual
  // position after the last witness page, before it can affect a balance.
  // Paired deliveries already verified both paths inside the vault.
  for (const note of found) {
    if (note.pairHash || note.amount === 0n || note.appTag.some(Boolean)) continue;
    const tree = note.tree === "pool5_l1" ? sync : sync.spine;
    const path = tree?.paths.get(String(note.leafIndex));
    const scope = sync.poolScope ?? defaults.poolScope;
    if (!scope || !path || !tree?.poolRoot || tree.leafCount === undefined || note.leafIndex >= BigInt(tree.leafCount)) {
      throw new Error("A deposit is missing its position in this snapshot.");
    }
    await vault.openDeposit(scope, tree.poolRoot, sync.poolDepth ?? defaults.poolDepth, note.leafIndex, note.preimage, path);
  }
  return { sync, found, envelopeCount, sendPlacements };
}

function zeroPath(depth: number): QuadPathStep[] {
  return Array.from({ length: depth }, () => ({
    position: 0,
    siblings: [new Uint8Array(32), new Uint8Array(32), new Uint8Array(32)] as [Uint8Array, Uint8Array, Uint8Array],
  }));
}

export function associationWitness(
  records: unknown[], note: DiscoveredNote | undefined, isDummy: boolean,
  busSalt: Uint8Array, depth: number,
): PoiWitnessInput {
  if (isDummy || !note) {
    return {
      isDummy: true, noteCommitment: note?.commitment ?? new Uint8Array(32),
      depositLeafIndex: note?.leafIndex ?? 0n, busSalt, associationLeafIndex: 0n,
      cleanPath: zeroPath(depth), badGapLow: 0n, badGapHigh: 0n, gapSlotIndex: 0n, gapPath: zeroPath(depth),
    };
  }
  const record = records.find((candidate) => {
    const leaf = objectString(candidate, "deposit_leaf_idx", "deposit_leaf_index", "leaf_index", "leaf_idx");
    const commitment = objectString(candidate, "note_cm", "note_commitment", "commitment");
    const commitmentMatches = !commitment || addressToBytes32(commitment).every((byte, index) => byte === note.commitment[index]);
    return leaf !== undefined && BigInt(leaf) === note.leafIndex && commitmentMatches;
  });
  if (!record) throw new Error(`No association witness was returned for deposit leaf ${note.leafIndex}.`);
  const numberField = (...keys: string[]): bigint => {
    const value = objectString(record, ...keys);
    if (!value || !/^\d+$/.test(value)) throw new Error(`Association witness is missing ${keys[0]}.`);
    return BigInt(value);
  };
  const cleanPath = objectValue(record, "clean_path") ?? objectValue(record, "association_path");
  const gapPath = objectValue(record, "gap_path") ?? objectValue(record, "bad_gap_path");
  if (!cleanPath || !gapPath) throw new Error("Association witness requires both clean and bad-gap paths.");
  return {
    isDummy: false, noteCommitment: note.commitment, depositLeafIndex: note.leafIndex, busSalt,
    associationLeafIndex: numberField("assoc_leaf_idx", "association_leaf_idx", "assoc_leaf_index"),
    cleanPath: parsePath(cleanPath),
    badGapLow: numberField("bad_gap_lo", "bad_gap_low"),
    badGapHigh: numberField("bad_gap_hi", "bad_gap_high"),
    gapSlotIndex: numberField("gap_slot_idx", "gap_slot_index"),
    gapPath: parsePath(gapPath),
  };
}
