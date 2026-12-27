// SPDX-License-Identifier: AGPL-3.0-or-later

/** The parts of the toolbar's page that a network has. Accounts under one-time keys and private notes are two things, and a network may have both. */
export type Part = "faucet" | "give" | "grab" | "links" | "notes" | "claims" | "swap" | "exit" | "order";
export function partsOf(n: { oneTime: boolean; notes: boolean }): ReadonlySet<Part> {
  return new Set<Part>([
    "faucet",
    ...(n.oneTime ? ["give", "grab", "links"] as const : []),
    ...(n.notes ? ["notes", "claims", "swap", "exit"] as const : []),
    // A pool order in the open is signed with the account's Ed25519 key. Where Solana checks proofs, it reads no such order.
    ...(n.notes && !n.oneTime ? ["order"] as const : []),
  ]);
}
