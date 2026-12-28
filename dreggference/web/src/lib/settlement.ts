// SPDX-License-Identifier: AGPL-3.0-or-later
import type { Markets, NodeState, ProofMode, VenueStatus } from "../../wallet-ext/src/node";
import type { Thing } from "../objects";
import type { Chain } from "../chain";
import { actionReadiness, type Method, type Readiness, settlementMethod, snapshotMethod, venueMode } from "../../wallet-ext/src/readiness.ts";

export const methodLabel = {
  proof: "Proof settlement",
  unsupported: "No proof settlement",
  unknown: "Settlement method unknown",
};

/** Only the current connection supplies a method. A cached descriptor remains useful for exits. */
export function networkMethod(chain: Chain): Method {
  if (chain.unsupported?.()) return "unsupported";
  if (chain.link().is !== "up" || !chain.network()) return "unknown";
  return settlementMethod(chain.network(), chain.status());
}

export function actionMethod(chain: Chain): Method {
  const s = chain.state(), status = chain.status(), network = chain.network(), light = chain.light?.();
  if (!s || !status || !network || chain.link().is !== "up" || (light && "error" in light)) return "unknown";
  if (s.light && (!light || light.postState !== s.commitment || String(Number(light.seq) + 1) !== s.batches)) return "unknown";
  return snapshotMethod(network, status, s);
}

export function marketReady(chain: Chain, markets: Markets, venue: string, address: string | undefined, target: VenueStatus | undefined) {
  const state = chain.state();
  return !!state && !!target && chain.runs().markets && !!state.slot && state.slot === markets.slot &&
    actionReadiness(actionMethod(chain), venue, address, target, state, markets) === "available";
}

/** Flow shares the notes account with other operations. A pool or a different
 * venue at the same address cannot vouch for this order. */
export function flowReadiness(state: Pick<NodeState, "of" | "venueProofs" | "l1Proved"> | undefined): Readiness {
  const of = state?.of;
  return of && state ? actionReadiness("proof", "flowCurve", of.account, of, state) : "unknown";
}
export const flowProof = (state: Parameters<typeof flowReadiness>[0]) => flowReadiness(state) === "available";

/** A network without positive proof evidence offers no trading fallback. */
export function takesActs(proved: boolean, mode: unknown): boolean {
  return proved === true && mode === "l1_proof";
}

export { venueMode as venueProofMode };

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
  if (!venue || !proved || (l1Proved !== undefined && l1Proved !== true)) return false;
  const target = direct === undefined ? undefined : { proofMode: direct as ProofMode };
  return actionReadiness("proof", venue, address, target, venueProofs === undefined ? {} : { venueProofs }) === "available";
}

const labels = {
  l1_proof: "Node reports L1 batch proof support",
  circuit_checked: "Node reports a venue circuit check",
  unproved: "Outside the L1 batch proof",
} satisfies Record<ProofMode, string>;

const unprovedLabels = {
  l1_proof: "No L1 settlement proof",
  circuit_checked: "Node reports a venue circuit check (no L1 settlement proof)",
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

/** Whether the node says that no proof covers the venue, so nobody can trade in it here. A node that says nothing of it leaves that open. */
export const outsideProof = (t: Thing): boolean => venueSettlement(t) === labels.unproved;

/** Keep the mode with the exact snapshot used to display the position, including after a node switch. */
export function venueSettlement(t: Thing, l1Proved?: boolean): string | undefined {
  const reported = (v?: VenueStatus | null) => settlementLabel(v?.proofMode, l1Proved === false ? false : v?.l1Proved);
  switch (t.kind) {
    case "pool": case "proved": return reported(t.holds);
    case "notes": case "clmm": case "book": case "hall": case "claims":
    case "dark-ladder": case "scoring-dealer": case "polytope-margin": case "autopoietic-venue":
    case "contract": case "kernel": return reported(t.of);
    default: return undefined;
  }
}
