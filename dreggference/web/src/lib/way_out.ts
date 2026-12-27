// SPDX-License-Identifier: AGPL-3.0-or-later

/** Where money goes on a page that takes it. */
export type Into = "account" | "notes" | "link" | "trade";
/** What a wallet's keys are made again of. Nothing is said for certain before that is known. */
export type Keys = "code" | "passkey" | undefined;

/** To whoever is about to make a wallet whose keys a passkey makes. */
export const NEW_PASSKEY = "Most passkeys make the account’s keys. There is then no recovery code: if the passkey is lost, or this network stops for good, no command takes the SOL out yet.";

/** What becomes of it when nobody runs the network any more and its vault is frozen (docs/guide/architecture.md, "What you keep when everybody is gone"). */
export function wayOut(into: Into, keys: Keys): string {
  const over = "If this network stops for good, ", none = "no command takes SOL out of an account that a passkey made yet, or out of its private notes";
  if (into === "link") return over + "no command takes out a payment that nobody had claimed by the last settled batch. Take it back before then.";
  if (into === "trade") return over + "what lies in a pool, order book, hall, market, bounty or agent has no way out. SOL in an account or private notes has one with the wallet’s recovery code"
    + (keys === "code" ? "." : keys === "passkey" ? ", and a wallet that a passkey made has none." : ". A wallet that a passkey made has none.");
  if (keys === "passkey") return over + none + ". Keep no more here than you can lose.";
  const what = into === "notes" ? "SOL in private notes" : "SOL in this account", by = "and a copy of the last settled records. This page can’t do it.";
  return keys === "code" ? `${over}${what} can go back to Solana by a command, with your recovery code ${by}`
    : `${over}${what} has a way back to Solana only if you have the wallet’s recovery code: by a command, with the code ${by} A wallet that a passkey made has no code, and no way out yet.`;
}
