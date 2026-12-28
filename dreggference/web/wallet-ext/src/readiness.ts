// SPDX-License-Identifier: AGPL-3.0-or-later
import type { NodeNames, ProofMode, VenueStatus } from "./node.ts";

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

type Rows = readonly { venue: string; address: string; proofMode?: unknown; l1Proved?: unknown }[];
type Snapshot = { l1Proved?: unknown; venueProofs?: Rows };
const modes = ["unproved", "circuit_checked", "l1_proof"] as const;

/** An index has at most one row per (operation, account). A direct mode on
 * the selected account is also usable on older nodes without an index. */
export function venueMode(direct: unknown, rows: Rows | undefined, address?: string, venue?: string): ProofMode | undefined {
  if (rows !== undefined && !Array.isArray(rows)) return;
  const matches = rows?.filter(r => r && r.venue === venue && (address === undefined || r.address === address));
  const row = matches?.[0];
  if (row && (matches!.length !== 1 || row.proofMode === undefined || (row.l1Proved !== undefined && row.l1Proved !== true))) return;
  const reported = [direct, row?.proofMode].filter(m => m !== undefined);
  if (reported.some(m => !modes.includes(m as ProofMode))) return;
  return modes.find(m => reported.includes(m));
}

/** Both /markets and /state can carry the index. Check each supplied index,
 * including an empty one, instead of preferring the first positive reply. */
export function actionReadiness(method: Method, venue: string, address: string | undefined,
  target: VenueStatus | undefined, ...snapshots: Snapshot[]): Readiness {
  if (method !== "proof") return method;
  if (!venue || !address || !/^(?!0{64}$)[0-9a-f]{64}$/.test(address)) return "unknown";
  if (settlementMethod({ proved: true }, target, ...snapshots) !== "proof") return "unknown";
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

export function registrationReadiness(method: Method, state: Snapshot, names: Pick<NodeNames, "key_hex" | "v2"> | null | undefined): Readiness {
  if (method !== "proof") return method;
  if (names?.v2 === null) return "awaiting_setup";
  if (!names?.v2 || typeof names.v2 !== "object") return "unknown";
  return actionReadiness(method, "directoryV2", names.key_hex, undefined, state);
}

type Deployment = { vault: string; anchor: string; instance: string; sequencer: string };

/** The wallet may change its pin while an action is reading the account. */
export function sameDeployment(start: Deployment, current: Deployment | undefined): boolean {
  return !!current && start.vault === current.vault && start.anchor === current.anchor &&
    start.instance === current.instance && start.sequencer === current.sequencer;
}
