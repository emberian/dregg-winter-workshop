// SPDX-License-Identifier: AGPL-3.0-or-later
import type { NodeState, ProofMode } from "../../wallet-ext/src/node";
import type { Thing } from "../objects";

/** Flow shares the notes account with other operations. A pool or a different
 * venue at the same address cannot vouch for this order. */
export function flowProof(state: Pick<NodeState, "of" | "venueProofs" | "l1Proved"> | undefined) {
  const of = state?.of;
  if (!of?.account || state?.l1Proved === false || of.l1Proved === false) return false;
  const rows = state?.venueProofs?.filter(v => v.venue === "flowCurve" && v.address === of.account);
  if (rows?.length && (rows.length !== 1 || rows[0]?.proofMode !== "l1_proof")) return false;
  return (of.proofMode ?? rows?.[0]?.proofMode) === "l1_proof";
}

/** Whether an act on a venue can settle on this network. Where proofs settle, the node takes none that its proof does not cover (`Env::trades_here`). */
export function takesActs(proved: boolean, mode: unknown): boolean {
  return !proved || mode === "l1_proof";
}

const MODE_RANK: Record<ProofMode, number> = {
  unproved: 0,
  circuit_checked: 1,
  l1_proof: 2,
};

function knownProofMode(mode: unknown): ProofMode | undefined {
  return typeof mode === "string" && Object.hasOwn(MODE_RANK, mode) ? (mode as ProofMode) : undefined;
}

/** Resolve a venue's reported proof mode from its direct field and its own `(venue, address)` row in `venueProofs`.
 *  When `address` is provided, never fall back to another account that happens to share the same venue name.
 *  When both `direct` and the exact row are present, take the weaker mode so a stale field can never overstate verification. */
export function venueProofMode(
  direct: unknown,
  venueProofs: readonly { venue: string; address: string; proofMode?: unknown }[] | undefined,
  address?: string,
  venue?: string,
): unknown {
  const row = venueProofs
    ? address
      ? venueProofs.find(v => v.address === address && (!venue || v.venue === venue))
      : venue
        ? venueProofs.find(v => v.venue === venue)
        : undefined
    : undefined;
  const fromRow = row?.proofMode;
  if (direct !== undefined && fromRow !== undefined) {
    const a = knownProofMode(direct), b = knownProofMode(fromRow);
    if (!a) return direct;
    if (!b) return fromRow;
    return MODE_RANK[a] <= MODE_RANK[b] ? a : b;
  }
  return direct !== undefined ? direct : fromRow;
}

/** Whether a PolytopeMargin cover has verified collateral proof (`bands4`). On a proof-settled network, only `l1_proof` counts as verified; on non-proof networks, `circuit_checked` also counts. */
export function isCoverVerified(mode: unknown, bands4Proven?: boolean, onProofNetwork = false): boolean {
  if (bands4Proven !== true) return false;
  return onProofNetwork ? mode === "l1_proof" : (mode === "l1_proof" || mode === "circuit_checked");
}

/** Standard notice when a venue is not yet proved on a proof-settled network. */
export function unprovedNotice(what: string): string {
  return `Not yet proved on this network — ${what} requires an L1 proof.`;
}

/** Whether a venue accepts writes on this network, checking both its direct mode and `venueProofs`. */
export function venueTakesActs(
  proved: boolean,
  direct: unknown,
  venueProofs?: readonly { venue: string; address: string; proofMode?: unknown }[],
  address?: string,
  venue?: string,
  l1Proved?: boolean,
): boolean {
  if (!proved) return true;
  if (l1Proved === false) return false;
  return takesActs(true, venueProofMode(direct, venueProofs, address, venue));
}

const labels = {
  l1_proof: "Settled in L1 batch proof",
  circuit_checked: "Verified by venue circuit",
  unproved: "Outside the L1 batch proof",
} satisfies Record<ProofMode, string>;

const unprovedLabels = {
  l1_proof: "No L1 settlement proof",
  circuit_checked: "Verified by venue circuit (no L1 settlement proof)",
  unproved: "No settlement proof",
} satisfies Record<ProofMode, string>;

/** A node reports how the venue settles. This says nothing about finality of a pending order.
 * When `l1Proved === false`, qualify every mode so an unproved committee-settled L1 vault
 * is never presented as proof-settled. */
export function settlementLabel(mode: unknown, l1Proved?: boolean): string {
  if (typeof mode !== "string" || !Object.hasOwn(labels, mode)) {
    return "Settlement mode not reported by node";
  }
  const table = l1Proved === false ? unprovedLabels : labels;
  return table[mode as ProofMode];
}

/** Keep the mode with the exact snapshot used to display the position, including after a node switch. */
export function venueSettlement(t: Thing, l1Proved?: boolean): string | undefined {
  switch (t.kind) {
    case "pool": case "proved": return settlementLabel(t.holds?.proofMode, l1Proved ?? t.holds?.l1Proved);
    case "notes": case "clmm": case "book": case "hall": case "claims":
    case "dark-ladder": case "scoring-dealer": case "polytope-margin": case "autopoietic-venue":
    case "contract": case "kernel": return settlementLabel(t.of.proofMode, l1Proved ?? (t.of as { l1Proved?: boolean }).l1Proved);
    default: return undefined;
  }
}
