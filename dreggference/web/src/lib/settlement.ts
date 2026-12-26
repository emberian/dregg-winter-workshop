// SPDX-License-Identifier: AGPL-3.0-or-later
import type { ProofMode } from "../../wallet-ext/src/node";
import type { Thing } from "../objects";

const labels = {
  l1_proof: "Settled in L1 batch proof",
  circuit_checked: "Verified by venue circuit",
  committee_checked: "Committee-checked (not yet in L1 batch proof)",
  indicative_only: "Indicative preview queue — no assets move",
} satisfies Record<ProofMode, string>;

/** A node reports how the venue settles. This says nothing about finality of a pending order. */
export function settlementLabel(mode: unknown): string {
  return typeof mode === "string" && Object.hasOwn(labels, mode)
    ? labels[mode as ProofMode] : "Settlement mode not reported by node";
}

/** Keep the mode with the exact snapshot used to display the position, including after a node switch. */
export function venueSettlement(t: Thing): string | undefined {
  switch (t.kind) {
    case "pool": case "proved": return settlementLabel(t.holds?.proofMode);
    case "notes": case "clmm": case "book": case "hall": case "claims":
    case "dark-ladder": case "scoring-dealer": case "polytope-margin":
    case "contract": case "kernel": return settlementLabel(t.of.proofMode);
    default: return undefined;
  }
}
