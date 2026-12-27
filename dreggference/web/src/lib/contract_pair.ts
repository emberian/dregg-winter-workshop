// SPDX-License-Identifier: AGPL-3.0-or-later
// Match the two public leg types before selecting the larger, rate-limited
// /improve route. Rust checks their balances, signatures and proof.
export function contractPair(action: unknown): boolean {
  type Tx = { kind?: string; legs?: unknown; then?: Tx };
  const envelope = action as Tx | null;
  const tx = envelope?.kind === "change_key" ? envelope.then : envelope;
  if (!tx || tx.kind !== "across_instances" || tx.then != null) return false;
  const legs = tx.legs;
  if (!Array.isArray(legs) || legs.length !== 2) return false;
  const tags = legs.map(l => Object.keys(l?.shown ?? {}));
  return tags.every(t => t.length === 1) && tags.some(t => t[0] === "Contract") && tags.some(t => t[0] === "OneTime");
}
