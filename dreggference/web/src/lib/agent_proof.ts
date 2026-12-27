// SPDX-License-Identifier: AGPL-3.0-or-later
import type { AgentBeacon, NodeState } from "../../wallet-ext/src/node";

const HEX32 = /^(?!0{64}$)[0-9a-f]{64}$/;
const ANY_HEX32 = /^[0-9a-f]{64}$/i;

/** The network may have both native and proof-bound accounts. Only the
 * policy of this agent on this snapshot says how its moves are checked. */
export function agentProof(state: Pick<NodeState, "l1Proved" | "venueProofs"> | undefined, address: string) {
  if (!state?.l1Proved || !HEX32.test(address)) return false;
  const rows = state.venueProofs?.filter(row => row.venue === "agent" && row.address === address);
  return rows?.length === 1 && rows[0]?.l1Proved === true && rows[0].proofMode === "l1_proof";
}

/** Validate a beacon descriptor from `/network` or `/agents`. */
export function parseAgentBeacon(raw: unknown): AgentBeacon | undefined {
  if (!raw || typeof raw !== "object" || Array.isArray(raw)) return undefined;
  const b = raw as Record<string, unknown>;
  const depth = b.depth;
  if (typeof depth !== "number" || !Number.isInteger(depth) || depth < 1 || depth > 32) return undefined;
  if (!Array.isArray(b.roots) || b.roots.length < 1 || b.roots.length > 8) return undefined;
  if (!b.roots.every((r): r is string => typeof r === "string" && ANY_HEX32.test(r))) return undefined;
  const roots = b.roots.map(r => r.toLowerCase());
  let holders: number[][] | undefined;
  if (b.holders !== undefined) {
    if (!Array.isArray(b.holders) || b.holders.length !== roots.length) return undefined;
    holders = [];
    for (const group of b.holders) {
      if (!Array.isArray(group) || group.length === 0 || !group.every((s): s is number => typeof s === "number" && Number.isInteger(s) && s >= 0)) {
        return undefined;
      }
      holders.push(group);
    }
  }
  return holders ? { depth, roots, holders } : { depth, roots };
}

export type AgentBeaconSummary = {
  depth: number;
  lastCutSlot: bigint;
  roots: string[];
  holders?: number[][];
  matchesNetwork: boolean;
  rootsLabel: string;
  holdersLabel: string;
  singleRootWarning?: string;
  multiRootNote?: string;
};

/** Summarize whose beacon roots an agent draws from, how many trees it uses, and its single-root trust boundary.
 * Only `depth` and `roots` are committed in the agent's terms; `holders` is reported by the node. */
export function describeAgentBeacon(
  beacon: AgentBeacon | undefined,
  networkBeacon: AgentBeacon | undefined,
): AgentBeaconSummary | undefined {
  const b = parseAgentBeacon(beacon);
  if (!b) return undefined;
  const net = parseAgentBeacon(networkBeacon);
  const lastCutSlot = (1n << BigInt(b.depth)) - 2n;
  const matchesNetwork = !!net
    && net.depth === b.depth
    && net.roots.length === b.roots.length
    && b.roots.every((r, i) => r === net.roots[i]);
  const holders = b.holders ?? (matchesNetwork ? net?.holders : undefined);
  const countText = `${b.roots.length} ${b.roots.length === 1 ? "root" : "roots"}`;
  const rootsLabel = `${countText} (depth ${b.depth}, cuts through slot ${lastCutSlot.toLocaleString("en-US")})`;

  let holdersLabel: string;
  let multiRootNote: string | undefined;
  if (matchesNetwork && holders) {
    const groups = holders.map(g => new Set(g));
    const seats = [...new Set(groups.flatMap(g => [...g]))].sort((a, c) => a - c);
    const seatList = seats.map(s => `#${s}`).join(", ");
    if (b.roots.length === 1) {
      holdersLabel = seats.length === 1
        ? `Network committee seat ${seatList} (1 tree, according to this node)`
        : `Network committee seats ${seatList} (shared 1 tree, according to this node)`;
    } else {
      holdersLabel = `Network committee (${seats.length} seats: ${seatList}; ${b.roots.length} trees, according to this node)`;
      // Exact set-cover threshold over the deduplicated holder groups:
      // 1) every group has >= 2 distinct seats (no single seat offline blocks a tree);
      // 2) no single seat belongs to every group (no single seat knows all draws beforehand);
      // 3) every k-subset of `seats` hits every group iff k >= seats.length - minGroupSize + 1.
      const minGroupSize = Math.min(...groups.map(g => g.size));
      const noSingleBlocks = minGroupSize >= 2;
      const noSingleKnowsAll = seats.every(s => groups.some(g => !g.has(s)));
      if (seats.length >= 2 && noSingleBlocks && noSingleKnowsAll) {
        const openThreshold = seats.length - minGroupSize + 1;
        multiRootNote = `According to this node, any ${openThreshold} of the ${seats.length} seats open every slot; no single seat holds every tree or can stop an episode alone. If one machine dealt all seeds at setup, its operator knows every draw.`;
      }
    }
  } else if (matchesNetwork) {
    holdersLabel = `This network’s committee beacon (${countText}, according to this node)`;
  } else if (holders) {
    const seats = [...new Set(holders.flat())].sort((a, c) => a - c);
    holdersLabel = `Custom beacon (${countText}; holders ${seats.map(s => `#${s}`).join(", ")}, according to this node)`;
  } else {
    holdersLabel = `External beacon (not this network’s committee; ${countText})`;
  }

  const singleRootWarning = b.roots.length === 1
    ? "This beacon has one root: whoever holds its seed knows every future draw beforehand and can withhold a slot’s secret to stop an episode."
    : undefined;

  return {
    depth: b.depth,
    lastCutSlot,
    roots: b.roots,
    ...(holders ? { holders } : {}),
    matchesNetwork,
    rootsLabel,
    holdersLabel,
    ...(singleRootWarning ? { singleRootWarning } : {}),
    ...(multiRootNote ? { multiRootNote } : {}),
  };
}
