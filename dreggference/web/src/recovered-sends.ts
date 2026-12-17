import { bytesToHex, formatUnits } from "./encoding";
import type { AssetInfo, NetworkInfo, SendPlacement } from "./sync";
import type { DiscoveredNote } from "./vault";

export type RecoveredSend = SendPlacement & { reference: string; label: string };

/** Only scanTree's paired change receipts establish a reference. Owned notes
 * supply optional change amounts. Never infer a send from an index alone. */
export function recoveredSends(
  placements: ReadonlyMap<string, SendPlacement>,
  found: readonly DiscoveredNote[],
  assets: NetworkInfo["assets"],
): RecoveredSend[] {
  if (!placements.size) return [];
  const known = new Map<string, AssetInfo>();
  for (const asset of Object.values(assets)) known.set(bytesToHex(asset.id), asset);
  const change = new Map<string, string | undefined>();
  for (const note of found) {
    if (note.memoIndex !== 1) continue;
    const id = bytesToHex(note.assetId);
    const asset = known.get(id);
    const key = `${note.leafIndex}`;
    const label = asset
      ? `${formatUnits(note.amount, asset.decimals)} ${asset.symbol}`
      : `${note.amount} base units · asset ${id.slice(0, 8)}…`;
    // A legacy envelope can name the same position. Omit conflicting
    // hints instead of letting feed order select the displayed amount.
    change.set(key, change.has(key) && change.get(key) !== label ? undefined : label);
  }
  return Array.from(placements).filter(([, placement]) => !placement.swapHint).map(([reference, { firstIndex }]) => {
    const amount = change.get(`${firstIndex + 1n}`);
    const label = `Pool5 #${firstIndex}${amount ? " · change " + amount : ""} · ${reference.slice(0, 8)}…`;
    return { reference, label, firstIndex };
  }).sort((a, b) => {
    return a.firstIndex > b.firstIndex ? -1 : a.firstIndex < b.firstIndex ? 1 : 0;
  });
}
