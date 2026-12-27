// SPDX-License-Identifier: AGPL-3.0-or-later
import type { NodeState } from "../../wallet-ext/src/node";

// The wallet registers a legacy name. A v2 notary policy cannot attest
// that request, even when both directories share an account.
export type DirectoryService = "directory" | "directoryV2" | "studio" | "credentials";
export function directoryProof(state: Pick<NodeState, "venueProofs"> | undefined, address: string | undefined, venue: DirectoryService) {
  if (!address || !/^(?!0{64}$)[0-9a-f]{64}$/.test(address)) return false;
  const policies = state?.venueProofs?.filter(p => p.venue === venue && p.address === address);
  return policies?.length === 1 && policies[0]?.proofMode === "l1_proof";
}
