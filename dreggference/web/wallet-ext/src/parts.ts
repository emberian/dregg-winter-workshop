// SPDX-License-Identifier: AGPL-3.0-or-later

/** The parts of the toolbar's page that a network has: those of an account, and those of private notes where it has them. */
export type Part = "faucet" | "give" | "grab" | "links" | "notes" | "claims" | "swap" | "exit";
export function partsOf(n: { notes: boolean }): ReadonlySet<Part> {
  return new Set<Part>([
    "faucet", "give", "grab", "links",
    ...(n.notes ? ["notes", "claims", "swap", "exit"] as const : []),
  ]);
}
