import { concatBytes, randomBytes, textBytes } from "./encoding";
import type { EvmNote } from "./vault";

// The two endpoints must already share a fresh, authenticated 256-bit secret.
// Possession authenticates a session, not a human identity or a funding claim.
export type QuoteContext = {
  scope: Uint8Array;
  session: Uint8Array;
  expiry: bigint;
  owners: readonly [Uint8Array, Uint8Array];
  issuer: 0 | 1;
};
export type QuoteTerms = { asset: Uint8Array; amount: bigint };

function check(ok: boolean): asserts ok {
  if (!ok) throw new Error("Invalid private quote");
}

function associated(c: QuoteContext, terms: QuoteTerms) {
  check(c.scope.length === 32 && c.session.length === 32 && c.owners.length === 2 &&
    c.owners.every(owner => owner.length === 32) && (c.issuer === 0 || c.issuer === 1) &&
    c.expiry > 0n && c.expiry < (1n << 64n) && terms.asset.length === 32 &&
    terms.amount > 0n && terms.amount < (1n << 128n));
  const words = new Uint8Array(24);
  const v = new DataView(words.buffer);
  v.setBigUint64(0, c.expiry);
  v.setBigUint64(8, terms.amount >> 64n);
  v.setBigUint64(16, terms.amount & ((1n << 64n) - 1n));
  // Each peer independently knows these terms. They are authenticated
  // locally and never included in the relayed ciphertext.
  return new Uint8Array(concatBytes(textBytes("DRGPOOL5/EVM/RFQ/invoice/v1"),
    c.scope, c.session, ...c.owners, Uint8Array.of(c.issuer), terms.asset, words));
}

export function quoteChannel(secret: Uint8Array) {
  check(secret.length === 32);
  return crypto.subtle.importKey("raw", new Uint8Array(secret), "AES-GCM", false, ["encrypt", "decrypt"]);
}

export async function issueInvoice(channel: CryptoKey, context: QuoteContext, terms: QuoteTerms) {
  const additionalData = associated(context, terms);
  const note: EvmNote = { ownerRoot: context.owners[context.issuer].slice(),
    amount: terms.amount, salt: randomBytes(24) };
  const iv = new Uint8Array(randomBytes(12));
  const encrypted = await crypto.subtle.encrypt({ name: "AES-GCM", iv, additionalData },
    channel, new Uint8Array(note.salt));
  return { note, frame: concatBytes(iv, new Uint8Array(encrypted)) };
}

export async function acceptInvoice(channel: CryptoKey, context: QuoteContext,
  terms: QuoteTerms, frame: Uint8Array): Promise<EvmNote> {
  check(frame.length === 52);
  const additionalData = associated(context, terms);
  const ownerRoot = context.owners[context.issuer].slice();
  const amount = terms.amount;
  const raw = await crypto.subtle.decrypt({
    name: "AES-GCM", iv: new Uint8Array(frame.subarray(0, 12)), additionalData
  }, channel, new Uint8Array(frame.subarray(12)));
  return { ownerRoot, amount, salt: new Uint8Array(raw) };
}
