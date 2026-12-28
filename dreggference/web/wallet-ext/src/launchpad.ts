// SPDX-License-Identifier: AGPL-3.0-or-later
// Token launches as a node lists them, and the arithmetic of their curve. What the node says is not believed where money goes: the wallet's module checks that a trade is of the pocket that the user saw and
// within what was approved, and signs that and nothing else.

/** What anybody may know of a wallet's pocket, by the wallet's own module. */
export type LaunchPlace = { signer: string; signerKey: string; publicKey: string; owner: string; exitKey: string };
/** `parked`: tokens that stayed when the pocket's SOL was taken out. `opened` and `turns` count what the launch and the pocket did. */
export type LaunchPocket = { index: number; signer: string; cash: string; tokens: string; opened: string; turns: string; session: string; exitKey: string; parked: boolean };
export type Launch = {
  symbol: string; number: number; home: string; nonce: string; commitment: string; asset: string; creator: string;
  virtualSol: string; virtualTokens: string; supply: string; goal: string;
  /** Lamports that a new pocket holds at the least. */
  least: string; sol: string; tokens: string; grant: string; trades: string; cliffSlot: string;
  /** After it graduated: lamports for a token, and how many tokens the pool still buys back. */
  pool: { bid: string; ask: string; buys: string } | null;
  pockets: LaunchPocket[]; nextIndex: number | null;
  mine?: LaunchPocket[]; byMe?: boolean;
};
export type Launches = { next: { number: number; home: string } | null; venues: Launch[]; /** Lamports for the next one. */ fee: string; epochSlots: string };

export const SYMBOL = /^[A-Z][A-Z0-9]{1,9}$/;
const digest = (s: unknown) => typeof s === "string" && /^[0-9a-f]{64}$/.test(s), count = (s: unknown) => typeof s === "string" && /^(0|[1-9][0-9]{0,19})$/.test(s);
const place = (n: unknown, below: number) => Number.isInteger(n) && (n as number) >= 0 && (n as number) < below;

export function launches(raw: unknown): Launches {
  const d = raw as Launches, bad = () => new Error("The node returned an invalid list of launches.");
  if (!d || typeof d !== "object" || !Array.isArray(d.venues) || !count(d.epochSlots) || !count(d.fee) || (d.next !== null && (!digest(d.next?.home) || !place(d.next?.number, 64)))) throw bad();
  for (const v of d.venues)
    if (!v || !SYMBOL.test(v.symbol) || !place(v.number, 64) || ![v.home, v.commitment, v.creator].every(digest) || !Array.isArray(v.pockets) || (v.nextIndex !== null && !place(v.nextIndex, 128)) ||
        ![v.nonce, v.asset, v.virtualSol, v.virtualTokens, v.supply, v.goal, v.least, v.sol, v.tokens, v.grant, v.trades, v.cliffSlot].every(count) || (v.pool !== null && ![v.pool?.bid, v.pool?.ask, v.pool?.buys].every(count)) ||
        v.pockets.some(p => !place(p.index, 128) || !digest(p.signer) || ![p.cash, p.tokens, p.opened, p.turns].every(count) || typeof p.parked !== "boolean" || !(p.parked || (digest(p.session) && digest(p.exitKey))))) throw bad();
  if (new Set(d.venues.map(v => v.symbol)).size !== d.venues.length) throw bad();
  return d;
}

/** Lamports that `tokens` cost now, or, when negative, bring. `undefined` where the market does not have them. */
export function price(v: Launch, tokens: bigint): bigint | undefined {
  if (tokens === 0n) return;
  if (v.pool) {
    // The pool keeps one lamport of each trade.
    if (tokens > 0n) return tokens < BigInt(v.tokens) ? tokens * BigInt(v.pool.ask) + 1n : undefined;
    return -tokens <= BigInt(v.pool.buys) ? -tokens * BigInt(v.pool.bid) - 1n : undefined;
  }
  const x = BigInt(v.virtualSol) + BigInt(v.sol), y = BigInt(v.virtualTokens) + BigInt(v.tokens), left = y - tokens;
  if (BigInt(v.tokens) - tokens <= 0n) return;
  const after = (x * y + left - 1n) / left;
  // A creator who sells the kept tokens takes SOL that others paid in, and then there is none for the last of theirs.
  if (after < BigInt(v.virtualSol)) return;
  return tokens > 0n ? after - x : x - after;
}

/** The most tokens that `lamports` buy now. */
export function affordable(v: Launch, lamports: bigint): bigint {
  let some = 0n, over = BigInt(v.tokens);
  while (over - some > 1n) { const mid = (some + over) / 2n, p = price(v, mid); if (p !== undefined && p <= lamports) some = mid; else over = mid; }
  return some;
}

/** What is approved beside the price that was shown: another trade may come first. */
export const slack = (tokens: bigint, shown: bigint): bigint => tokens > 0n ? shown + shown / 50n + 1n : shown > 0n ? shown - shown / 50n : 0n;
