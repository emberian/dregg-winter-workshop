// SPDX-License-Identifier: AGPL-3.0-or-later
// What Solana has to be shown of an account when its network is gone: the account's record and the path from it to the root of the ledger that the vault settled last. Every batch
// makes another path, so a wallet keeps one of each of the last batches that it saw, and has the right one as long as it looked after the last batch that settled (Lean
// `SolanaSquaredBook.Follow`, `holder_leaves_with_a_page`). None of it is secret but whose account it is. `solana-squared escape --kept` takes the account out by it.
import type { NodeAccount } from "./node.ts";

export type Page = Pick<NodeAccount, "owner_hex" | "data_hex" | "escape" | "bridged"> & { seq: string; lamports: string; nonce: string | null; account_hex: string; opening_hex: string };
/** `kept`: the newest first. */
export type WayOut = { vault: string; address: string; kept: Page[] };

/** How many batches' are kept. One that has not settled may never, and then an older one counts. */
const MOST = 8;

/** `had` with what the node showed, and the module checked, of the account at `address`: nothing when that says nothing new. */
export function withPage(had: WayOut | undefined, vault: string, address: string, a: NodeAccount): WayOut | undefined {
  const { seq, lamports, nonce = null, account_hex, opening_hex, owner_hex, data_hex, escape, bridged } = a;
  if (seq === undefined || lamports === undefined || account_hex === undefined || opening_hex === undefined) return undefined;
  const old = had?.vault === vault && had.address === address ? had.kept : [];
  if (old.some(p => p.seq === seq && p.opening_hex === opening_hex)) return undefined;
  const now: Page = { seq, lamports, nonce, account_hex, opening_hex, owner_hex, data_hex, escape, ...(bridged ? { bridged } : {}) };
  return { vault, address, kept: [now, ...old.filter(p => p.seq !== seq)].sort((a, b) => Number(BigInt(b.seq) - BigInt(a.seq))).slice(0, MOST) };
}
