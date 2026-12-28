// SPDX-License-Identifier: AGPL-3.0-or-later
import type { Status } from "../chain";

export type SettlementProgress = { done: boolean; progress: string };
const index = (n: unknown): n is number => Number.isSafeInteger(n) && (n as number) >= 0;

/** Vault seq is the first unsettled batch. A span may settle several at
 * once. A proof job can explain a wait but never advances that cursor. */
export function settlementProgress(seq: number, status: Status | undefined, online: boolean): SettlementProgress {
  const vault = status?.vault;
  const unknown = { done: false, progress: "Settlement status unavailable" };
  if (!vault || !index(vault.seq) || !index(seq)) return unknown;
  if (vault.seq > seq) return { done: true, progress: "Settled" };
  if (!online) return unknown;
  if (vault.frozen) return { done: false, progress: "Vault frozen" };
  const ahead = seq - vault.seq;
  const order = ahead === 1 ? "1 earlier batch pending" : ahead + " earlier batches pending";
  const active = Array.isArray(status?.proving) && status.proving.some(job =>
    index(job?.first) && index(job.last) && job.first <= seq && seq <= job.last &&
    Array.isArray(job.provers) && job.provers.length > 0);
  const work = active ? "Proof in progress" : "Awaiting settlement";
  return { done: false, progress: ahead ? work + " · " + order : work };
}
