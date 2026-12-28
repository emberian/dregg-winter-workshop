// SPDX-License-Identifier: AGPL-3.0-or-later
import type { NodeState } from "../../wallet-ext/src/node";

import { actionReadiness } from "../../wallet-ext/src/readiness.ts";

// Check the requested operation at the exact account. Registration,
// minting and handover can use different proofs under the same key.
export type DirectoryService = "directoryV2" | "studio" | "studioMove" | "credentials";
export function directoryProof(state: Pick<NodeState, "venueProofs"> | undefined, address: string | undefined, venue: DirectoryService) {
  return !!state && actionReadiness("proof", venue, address, undefined, state) === "available";
}
