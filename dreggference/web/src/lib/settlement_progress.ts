// SPDX-License-Identifier: AGPL-3.0-or-later
import type { ProofTask, Status } from "../chain";

export type SettlementProgress = { done: boolean; progress: string };
const index = (n: unknown): n is number => Number.isSafeInteger(n) && (n as number) >= 0;

/** Several settlements may arrive between reads. Link to the last one
 * without implying that one proof covered the whole interval. */
export function settledRange(first: number | undefined, next: number | undefined) {
  if (!index(first) || !index(next) || next <= first) return;
  const seq = next - 1;
  const text = first === seq ? `Solana settled batch ${seq}` : `Solana settled batches ${first}–${seq}`;
  return { text, seq };
}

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
  const covers = (job: ProofTask) => index(job?.first) && index(job.last) && job.first <= seq && seq <= job.last;
  const active = Array.isArray(status?.proving) && status.proving.some(job =>
    covers(job) && Array.isArray(job.provers) && job.provers.some(index));
  const requested = Array.isArray(status?.to_prove) && status.to_prove.some(covers);
  const work = active ? "Proof in progress" : requested ? "Proof requested" : "Awaiting settlement";
  return { done: false, progress: ahead ? work + " · " + order : work };
}
