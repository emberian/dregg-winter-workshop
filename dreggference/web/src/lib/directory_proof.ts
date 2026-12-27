// SPDX-License-Identifier: AGPL-3.0-or-later
import type { NodeState } from "../../wallet-ext/src/node";

// Check the requested operation at the exact account. Registration,
// minting and handover can use different proofs under the same key.
export type DirectoryService = "directory" | "directoryV2" | "studio" | "studioMove" | "credentials";
export function directoryProof(state: Pick<NodeState, "venueProofs"> | undefined, address: string | undefined, venue: DirectoryService) {
  if (!address || !/^(?!0{64}$)[0-9a-f]{64}$/.test(address)) return false;
  const policies = state?.venueProofs?.filter(p => p.venue === venue && p.address === address);
  return policies?.length === 1 && policies[0]?.proofMode === "l1_proof";
}
