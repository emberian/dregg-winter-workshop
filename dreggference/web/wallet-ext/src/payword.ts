// SPDX-License-Identifier: AGPL-3.0-or-later
// A private envelope for a DTIK0001 tick and the witness its recipient needs.
// The wallet verifies the channel commitment, owner, scope and chain before proving.
export type Tab = {
  vault: string; account: string; commitment: string; asset: string; deposit: string;
  maxTicks: string; unitPrice: string; expirySlot: string; payeeOwnerRoot: string; nonce: string;
  chanSecret: string; saltIn: string; payRoot: string; payerRefundOwnerRoot: string;
  refundAddress: string; refundCoins: string; k: string;
};
export type SavedTab = Tab & { refundNonce: string; frame?: string };
export const nonce = () => String(crypto.getRandomValues(new BigUint64Array(1))[0]!);

export function request(text: string) {
  const m = /^DRGPAYW\/v1\/request\/([0-9a-f]{64})\/(0|[1-9][0-9]{0,19})$/.exec(text.trim());
  if (!m || BigInt(m[2]!) > 0xffff_ffff_ffff_ffffn) throw new Error("Paste a tab request from the recipient.");
  return { payeeOwnerRoot: m[1]!, nonce: m[2]! };
}

export function envelope(tab: SavedTab): string {
  const { refundNonce: _, ...tick } = tab;
  return tick.frame ? "DRGPAYW/v1/" + JSON.stringify(tick) : "";
}

function count(x: unknown): x is string {
  return typeof x === "string" && /^(?:[1-9]|1[0-6])$/.test(x);
}

export function readTick(input: string): Tab & { frame: string } {
  const text = input.trim(), tag = "DRGPAYW/v1/";
  if (text.startsWith(tag) && text.length < 16384) {
    const tick = JSON.parse(text.slice(tag.length)) as Tab & { frame: string };
    if (tick && typeof tick === "object" && count(tick.k) && count(tick.maxTicks) && Number(tick.k) <= Number(tick.maxTicks)
      && typeof tick.frame === "string" && /^4454494b30303031[0-9a-f]{200}$/.test(tick.frame)
      && Object.values(tick).every(x => typeof x === "string")) return tick;
  }
  throw new Error("Paste a DRGPAYW/v1 payment tick.");
}

/** Never pass the untrusted envelope through as a wallet request. */
export function closeFields(t: Tab, state: { slot: string; of: { account: string; leaves?: unknown } }, vault: string) {
  const { of, slot } = state;
  if (t.vault !== vault || t.account !== of.account) throw new Error("This tab belongs to another network or pool.");
  const i = Array.isArray(of.leaves) ? of.leaves.indexOf(t.commitment) : -1;
  if (i < 0) throw new Error("This wallet has not seen the channel note yet.");
  const { asset, deposit, maxTicks, unitPrice, expirySlot, chanSecret, saltIn, payRoot, payeeOwnerRoot, payerRefundOwnerRoot, refundAddress, refundCoins } = t;
  return { of, currentSlot: slot, leafIndex: String(i), asset, deposit, maxTicks, unitPrice, expirySlot, chanSecret, saltIn, payRoot, payeeOwnerRoot, payerRefundOwnerRoot, refundAddress, refundCoins };
}
