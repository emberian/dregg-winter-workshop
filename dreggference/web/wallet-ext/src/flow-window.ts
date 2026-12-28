// SPDX-License-Identifier: AGPL-3.0-or-later
// Coverage concerns the next proposed batch. A slot, latest certificate
// or count of vault settlements can each name a different point.
import type { NextBatch } from "./node.ts";

export type FlowWindow = { first: string; endExclusive: string; required?: boolean };
export type FlowDecision = {
  first: string | null; end_exclusive: string | null; next_seq: string;
  covered: boolean; refused: string | null;
};

const index = (n: unknown): n is string => typeof n === "string" && /^(0|[1-9][0-9]{0,19})$/.test(n) && BigInt(n) < 1n << 64n;

export function readFlowWindow(raw: unknown): FlowWindow {
  const { first, endExclusive, required } = (raw ?? {}) as Partial<FlowWindow>;
  if (!index(first) || !index(endExclusive) || BigInt(first) >= BigInt(endExclusive) ||
      (required !== undefined && typeof required !== "boolean")) throw new Error("Invalid private order window.");
  return { first, endExclusive, ...(required !== undefined && { required }) };
}

export const unavailable = "Cannot check the next private order batch. Wait for the network to update.";

/** A veto only. Proof support, wallet policy and node admission still apply.
 *  Older gateways omit flow_window, so keep the network's own interval. */
export function orderStop(w: FlowWindow, next: NextBatch, batches: string): string | undefined {
  if (!index(next.seq) || !index(batches) || BigInt(next.seq) < BigInt(batches)) return unavailable;
  const n = BigInt(next.seq), first = BigInt(w.first), end = BigInt(w.endExclusive);
  const current = n >= first && n < end, live = next.flow_window;
  if (live !== undefined && (!live || live.next_seq !== next.seq || live.first !== w.first ||
      live.end_exclusive !== w.endExclusive || live.covered !== current ||
      (live.refused !== null && (typeof live.refused !== "string" || !live.refused)))) return unavailable;
  // A pre-upgrade network need not say whether coverage is mandatory.
  // Outside its interval require explicit admission from the producer.
  if (!current && (w.required === true || live?.refused || (w.required === undefined && !live))) {
    return n < first ? "Private orders open at batch " + first + ". The next batch is " + n + "."
      : "The private order window ended at batch " + (end - 1n) + ". The network needs new keys to accept orders.";
  }
  if (live?.refused) return "The producer cannot accept private orders for batch " + n + ".";
}
