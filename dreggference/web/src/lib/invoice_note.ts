// SPDX-License-Identifier: AGPL-3.0-or-later
import type { Overview } from "../../wallet-ext/src/ledger";

// A local selection, never a source of payment authority. It lives only
// for this wallet session and doesn't put a commitment in the URL.
export type InvoiceNote = {
  holder: string; vault: string; anchor: string; commitment: string; amount: string; landing: number;
};

export function invoiceHolding(target: InvoiceNote, view: Pick<Overview, "batch" | "notes" | "recordsWhole"> | undefined,
  current: { holder: string | undefined; vault: string | undefined; anchor: string | undefined;
    batches: string | undefined; commitment: string | undefined; showing: boolean }) {
  if (!current.showing || target.holder !== current.holder || target.vault !== current.vault || target.anchor !== current.anchor)
    return;
  const batch = view?.batch;
  if (!view || !batch || "error" in batch || !/^(0|[1-9]\d*)$/.test(batch.seq) ||
      batch.postState !== current.commitment || String(BigInt(batch.seq) + 1n) !== current.batches ||
      BigInt(batch.seq) < BigInt(target.landing))
    return { text: "Waiting for a current wallet reading." };
  const matches = view.notes.filter(n => n.commitment === target.commitment);
  const note = matches[0];
  if (!note) return { text: view.recordsWhole === false
    ? "The wallet is still missing part of the payment history."
    : "The wallet did not find this note in its current list." };
  if (matches.length !== 1 || note.asset !== "0" || note.amount !== target.amount ||
      typeof note.spent !== "boolean" || !/^(0|[1-9]\d*)$/.test(note.leafIndex))
    return { text: "The wallet could not identify a unique matching note." };
  return { note, text: "Note " + note.leafIndex + " is listed as " + (note.spent ? "spent" : "unspent") +
    " in your wallet at batch " + batch.seq + "." };
}
