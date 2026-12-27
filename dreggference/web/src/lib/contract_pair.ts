// SPDX-License-Identifier: AGPL-3.0-or-later
// Match the two public leg types before selecting the larger, rate-limited
// /improve route. Rust checks their balances, signatures and proof.
export function contractPair(action: unknown): boolean {
  const legs = (action as { legs?: unknown } | null)?.legs;
  if (!Array.isArray(legs) || legs.length !== 2) return false;
  const tags = legs.map(l => Object.keys(l?.shown ?? {}));
  return tags.every(t => t.length === 1) && tags.some(t => t[0] === "Contract") && tags.some(t => t[0] === "OneTime");
}
