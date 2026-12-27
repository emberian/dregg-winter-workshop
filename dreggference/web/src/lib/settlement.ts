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

const labels = {
  l1_proof: "Settled in L1 batch proof",
  circuit_checked: "Verified by venue circuit",
  committee_checked: "Committee-checked (not yet in L1 batch proof)",
} satisfies Record<ProofMode, string>;

const unprovedLabels = {
  l1_proof: "L1 settled by committee (not proof)",
  circuit_checked: "Verified by venue circuit (L1 settled by committee, not proof)",
  committee_checked: "Committee-checked (L1 settled by committee, not proof)",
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
    case "dark-ladder": case "scoring-dealer": case "polytope-margin":
    case "contract": case "kernel": return settlementLabel(t.of.proofMode, l1Proved ?? (t.of as { l1Proved?: boolean }).l1Proved);
    default: return undefined;
  }
}
