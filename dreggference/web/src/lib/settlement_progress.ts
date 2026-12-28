// SPDX-License-Identifier: AGPL-3.0-or-later
import type { ProofTask, ProofWork, Status } from "../chain";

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

const covers = (job: ProofTask, seq: number) =>
  index(job?.first) && index(job.last) && job.first <= seq && seq <= job.last;

function running(status: Status | undefined, seq: number): ProofWork | undefined {
  if (!Array.isArray(status?.proving)) return;
  return status.proving.find(job => covers(job, seq) && Array.isArray(job.provers) && job.provers.some(index));
}

// The sequencer reports time held by the active worker, not time left.
// Whole minutes keep live status announcements quiet on short jobs.
const age = (job?: ProofWork) => index(job?.for_ms) ? Math.floor(job.for_ms / 60_000) : 0;

/** The first unsettled batch can monopolize a prover before an account
 * exists. Never assign the visitor to that batch or promise a finish time. */
export function pendingProof(status: Status | undefined, online: boolean) {
  const vault = status?.vault;
  if (!online || !vault || vault.frozen || !index(vault.seq)) return;
  const minutes = age(running(status, vault.seq));
  if (minutes) return { seq: vault.seq, minutes };
}

/** A public venue receipt must match the actual order even if the vault
 * cursor has moved on. A new cursor alone may never dismiss the toast. */
export function orderProgress(at: SettlementProgress, payment?: { settled?: boolean }): SettlementProgress {
  if (!payment) return at;
  if (payment.settled === true) return { done: true, progress: "Settled" };
  return at.done ? { done: false, progress: "Waiting for the wallet to verify this order" } : at;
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
  const active = running(status, seq);
  const requested = Array.isArray(status?.to_prove) && status.to_prove.some(job => covers(job, seq));
  let work = active ? "Proof in progress" : requested ? "Proof requested" : "Awaiting settlement";
  const minutes = age(active);
  if (minutes) work += " for " + minutes + " min";
  if (ahead && !active) {
    const earlier = pendingProof(status, online);
    if (earlier) return { done: false, progress: work + " · Proving batch " + earlier.seq + " for " + earlier.minutes + " min" };
  }
  return { done: false, progress: ahead ? work + " · " + order : work };
}
