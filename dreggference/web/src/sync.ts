import { objectNumber, objectString, objectValue } from "./api";
import type { JsonObject } from "./api";
import { addressToBytes32, base64ToBytes, hexToBytes } from "./encoding";
import type { DiscoveredNote, PoiWitnessInput, QuadPathStep } from "./vault";

export type AssetKey = "wsol" | "usdc" | "dregg";

/**
 * Which note tree a leaf lives in. `pool5_l1` is the on-chain `DRGPOOL5` tree; `layerless_spine` holds
 * everything the daemon settles outside it (Layerless Spine JoinSplits, Dark CoW netting, fiat
 * settlements). Leaf indices restart at 0 in each tree.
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
  rpcUrl: string | undefined;
}

/** Roots, openings, PoI witnesses, and discovery memos of one note tree. */
export interface TreeSync {
  poolRoot: Uint8Array | undefined;
  leafCount: number | undefined;
  cleanAssociationRoot: Uint8Array | undefined;
  badGapRoot: Uint8Array | undefined;
  envelopes: Uint8Array[];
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
    rpcUrl: objectString(raw, "rpc_url"),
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

function readTree(raw: JsonObject): TreeSync {
  const association = objectValue(raw, "association_witnesses") ?? objectValue(raw, "poi_witnesses") ?? objectValue(raw, "association_paths") ?? [];
  if (!Array.isArray(association)) throw new Error("Association witnesses must be an array.");
  return {
    poolRoot: optionalBytes32(raw, "current_pool_root", "pool_root"),
    leafCount: safeCount(raw, "leaf_count", "leaves"),
    cleanAssociationRoot: optionalBytes32(raw, "clean_assoc_root"),
    badGapRoot: optionalBytes32(raw, "bad_gap_root"),
    envelopes: readEnvelopes(raw),
    paths: readPaths(raw),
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
