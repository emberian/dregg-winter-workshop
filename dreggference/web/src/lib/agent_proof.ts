// SPDX-License-Identifier: AGPL-3.0-or-later
import type { NodeState } from "../../wallet-ext/src/node";

/** The network may have both native and proof-bound accounts. Only the
 * policy of this agent on this snapshot says how its moves are checked. */
export function agentProof(state: Pick<NodeState, "l1Proved" | "venueProofs"> | undefined, address: string) {
  if (!state?.l1Proved || !/^(?!0{64}$)[0-9a-f]{64}$/.test(address)) return false;
  const rows = state.venueProofs?.filter(row => row.venue === "agent" && row.address === address);
  return rows?.length === 1 && rows[0]?.l1Proved === true && rows[0].proofMode === "l1_proof";
}
