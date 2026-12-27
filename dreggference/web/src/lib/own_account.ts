// SPDX-License-Identifier: AGPL-3.0-or-later

/** Lamports the network takes for a payment out of a public account. */
export const PAYMENT_FEE = 5_000n;

type Kept = Pick<Storage, "getItem" | "setItem">;
type Settles = { done: boolean; seconds: number };
const SETTLED = "solana2/account-settled/";

/** Whether an account's address may be given out: once Solana has settled some batch that has the account, and from then on.
 *  `since` is the batch at which this page load first read the account. It is a later one after every reload, so what was settled once is kept. */
export function addressGate(kept: Kept, network: { vault: string; instance: string } | null | undefined, address: string | undefined, since: number | undefined, settles: (seq: number) => Settles): Settles {
  if (!network || !address) return { done: false, seconds: 0 };
  const key = SETTLED + network.vault + "/" + network.instance + "/" + address;
  // A browser that keeps nothing asks Solana's progress each time.
  try { if (kept.getItem(key) === "1") return { done: true, seconds: 0 }; } catch { /* as if nothing was kept */ }
  if (since === undefined) return { done: false, seconds: 0 };
  const at = settles(since);
  if (at.done) try { kept.setItem(key, "1"); } catch { /* the next load asks again */ }
  return at;
}

/** The most that a public account can pay out, its fee taken off. */
export const mostOut = (balance: bigint) => balance > PAYMENT_FEE ? balance - PAYMENT_FEE : 0n;

/** Step 5 on the overview: never claim only the sum is opened before the node reports `exit.legs === false`. */
export function swapPrivacySummary(legs: boolean | undefined): string {
  if (legs === true) return "Everybody in a batch gets one price. The sum of the orders is public, and the producers read yours.";
  if (legs === false) return "Everybody in a batch gets one price. Only the sum of the orders is opened.";
  return "Everybody in a batch gets one price.";
}
