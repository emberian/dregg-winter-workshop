// SPDX-License-Identifier: AGPL-3.0-or-later
import type { BearerPartition, Markets, NodeNames, NodeState, ProofMode, VenueStatus } from "./node.ts";

// Admission evidence only. A payment still needs its own checked receipt.
export type Method = "proof" | "unsupported" | "unknown";
export type Readiness = Exclude<Method, "proof"> | "awaiting_setup" | "available";
type Flags = { proved?: unknown; l1Proved?: unknown; settledBy?: unknown; settled_by?: unknown };

/** Older /network replies omit the method. Never let one positive field mask a refusal. */
export function settlementMethod(...sources: (Flags | undefined)[]): Method {
  let proof = false, unsupported = false;
  for (const s of sources) {
    if (!s) continue;
    for (const flag of [s.proved, s.l1Proved]) {
      if (flag === true) proof = true;
      else if (flag === false) unsupported = true;
      else if (flag !== undefined) return "unknown";
    }
    for (const method of [s.settledBy, s.settled_by]) {
      if (method === "proof") proof = true;
      else if (method === "committee") unsupported = true;
      else if (method !== undefined) return "unknown";
    }
  }
  return proof === unsupported ? "unknown" : proof ? "proof" : "unsupported";
}

/** The status and the header must describe the same network visit. The vault
 * settlement counter is separate from the sequence of certified headers. */
export function snapshotMethod(network: Flags, status: Flags & {
  vault?: { frozen?: boolean } | null; batches?: number | null; certified_seq?: number | null;
} | undefined, state: Pick<NodeState, "batches" | "l1Proved">): Method {
  if (!status) return "unknown";
  const method = settlementMethod(network, status);
  if (method !== "proof") return method;
  if (status.vault?.frozen || (state.l1Proved !== undefined && state.l1Proved !== true)) return "unknown";
  if (typeof state.batches !== "string" || !/^(0|[1-9][0-9]*)$/.test(state.batches)) return "unknown";
  // New nodes report the exact state served to wallets, even when their
  // latest certified header has advanced beyond that snapshot.
  const batches = status.batches !== undefined ? status.batches :
    status.certified_seq === undefined ? undefined : (status.certified_seq ?? -1) + 1;
  if (batches !== undefined && (!Number.isSafeInteger(batches) || state.batches !== String(batches))) return "unknown";
  return "proof";
}

type Rows = readonly { venue: string; address: string; proofMode?: unknown; l1Proved?: unknown }[];
type Snapshot = { l1Proved?: unknown; venueProofs?: Rows };
const modes = ["unproved", "circuit_checked", "l1_proof"] as const;

/** An index has at most one row per (operation, account). A direct mode on
 * the selected account is also usable on older nodes without an index. */
export function venueMode(direct: unknown, rows: Rows | undefined, address?: string, venue?: string): ProofMode | undefined {
  if (rows !== undefined && !Array.isArray(rows)) return;
  const matches = rows?.filter(r => r && r.venue === venue && (address === undefined || r.address === address));
  if (matches && matches.length > 1) return;
  const row = matches?.[0];
  if (row && (row.proofMode === undefined || (row.l1Proved !== undefined && row.l1Proved !== true))) return;
  const reported = [direct, row?.proofMode].filter(m => m !== undefined);
  if (reported.some(m => !modes.includes(m as ProofMode))) return;
  return modes.find(m => reported.includes(m));
}

/** Both /markets and /state can carry the index. Check each supplied index,
 * including an empty one, instead of preferring the first positive reply. */
export function actionReadiness(method: Method, venue: string, address: string | undefined,
  target: (VenueStatus & { address?: string; account?: string; escrow?: string; of?: { address: string } }) | undefined, ...snapshots: Snapshot[]): Readiness {
  if (method !== "proof") return method;
  if (!venue || typeof address !== "string" || !/^(?!0{64}$)[0-9a-f]{64}$/.test(address)) return "unknown";
  const bound = target?.address ?? target?.account ?? target?.escrow ?? target?.of?.address;
  if (bound !== undefined && bound !== address) return "unknown";
  if (settlementMethod({ proved: true }, target, ...snapshots) !== "proof") return "unknown";
  // A bearer issuer also has a "claims" row. Only the private market's
  // own direct mode can establish support for its note operations.
  if (venue === "claims" && target && target.proofMode === undefined) return "unknown";
  let mode = target?.proofMode;
  for (const snapshot of snapshots) {
    if (snapshot.venueProofs === undefined) continue;
    const row = venueMode(undefined, snapshot.venueProofs, address, venue);
    if (!row || (mode !== undefined && mode !== row)) return "unknown";
    mode = row;
  }
  if (mode === "l1_proof") return "available";
  return mode === "unproved" || mode === "circuit_checked" ? "unsupported" : "unknown";
}

/** A first offer opens an account. The node advertises the creation
 * mode separately and only lists orderbook rows for existing books. */
export function canOpenBook(method: Method, state: NodeState | undefined, markets: Markets, address: string, shared: boolean) {
  const offer = shared ? markets.openSharedBook : { address, proofMode: markets.ownBookProofMode };
  if (!state?.slot || state.slot !== markets.slot || !offer || offer.address !== address || offer.proofMode !== "l1_proof") return false;
  if (markets.books.some(b => b.address === address)) return false;
  for (const s of [state, markets]) {
    if (s.l1Proved !== undefined && s.l1Proved !== true) return false;
    if (s.venueProofs !== undefined && (!Array.isArray(s.venueProofs) || s.venueProofs.some(r => r?.address === address))) return false;
  }
  return actionReadiness(method, "orderbook", address, { address, proofMode: offer.proofMode }) === "available";
}

/** The bid goes to the public hall. Its issuer and the private market it
 * follows are different accounts and cannot supply the hall's row. */
export function publicHallReady(method: Method, state: NodeState, markets: Markets, listing: BearerPartition): boolean {
  const hall = listing.hall;
  return !!hall && listing.proofMode === "l1_proof" && hall.proofMode === "l1_proof" &&
    settlementMethod({ proved: true }, listing) === "proof" && !!markets.venueProofs && !!state.slot && state.slot === markets.slot &&
    actionReadiness(method, "hall", hall.address, hall, state, markets) === "available";
}

export function registrationReadiness(method: Method, state: Snapshot, names: Pick<NodeNames, "key_hex" | "v2"> | null | undefined): Readiness {
  if (method !== "proof") return method;
  if (names?.v2 === null) return "awaiting_setup";
  const setup = names?.v2;
  if (!names || !setup || typeof setup !== "object") return "unknown";
  // The node uses a JSON number for nextSlot. Older clients serialize it as a decimal string.
  const slot: unknown = setup.nextSlot;
  if (typeof slot === "number" ? !Number.isSafeInteger(slot) || slot < 0 :
      typeof slot !== "string" || !/^(0|[1-9][0-9]*)$/.test(slot)) return "unknown";
  if (!/^[0-9a-f]{64}$/.test(setup.scope) || !/^[0-9a-f]{64}$/.test(setup.snapshot) ||
      !/^[0-9a-f]{100}$/.test(setup.dirStateCommit)) return "unknown";
  return actionReadiness(method, "directoryV2", names.key_hex, undefined, state);
}

type Deployment = { vault: string; anchor: string; instance: string; sequencer: string };

/** The wallet may change its pin while an action is reading the account. */
export function sameDeployment(start: Deployment, current: Deployment | undefined): boolean {
  return !!current && start.vault === current.vault && start.anchor === current.anchor &&
    start.instance === current.instance && start.sequencer === current.sequencer;
}
