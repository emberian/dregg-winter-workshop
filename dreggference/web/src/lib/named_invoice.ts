// SPDX-License-Identifier: AGPL-3.0-or-later
// named_crosschain_invoice::signing_input. Only the ordinary Plan enters OrderEscrow.
import { keccak_256 } from "@noble/hashes/sha3.js";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { concat, hex, unhex } from "../../wallet-ext/src/wire.ts";
import { fundCall, invoice, memoDigest, orderId, scope, terms, typedDigest, type Plan } from "../evm_onboarding.ts";
import { parseNameLocator } from "./zooko_resolver.ts";

const text = (s: string) => new TextEncoder().encode(s);
const context = text("solana-squared/named-crosschain-invoice/v1");
const hash = (...parts: Uint8Array[]) => keccak_256(concat(parts));
const turbo = (...parts: Uint8Array[]) => turboshake256(concat(parts), { D: 0x1f, dkLen: 50 });
function le(value: bigint) {
  if (value < 0n || value >= 1n << 64n) throw new Error("Value exceeds the unsigned 64-bit range.");
  return unhex(value.toString(16).padStart(16, "0")).reverse();
}
const digest = (tag: string, ...parts: Uint8Array[]) =>
  turbo(...[text(tag), ...parts].flatMap(b => [le(BigInt(b.length)), b]));
function fixed(s: string, n: number, name: string, nonzero = true) {
  const raw = s.replace(/^0x/i, "").toLowerCase();
  if (raw.length !== n * 2 || !/^[0-9a-f]+$/.test(raw) || (nonzero && /^0+$/.test(raw)))
    throw new Error("Check " + name + " (" + n + " bytes in hex).");
  return unhex(raw);
}

export type NamedRoute = {
  chainId: 1 | 8453; escrow: string; gate: string; program: string; genesis: string; vault: string; notes: string;
};
export type InvoiceRequest = {
  name: string; owner: string; principalPin: string; minRecordSeq: bigint; route: NamedRoute;
  maker: string; amount: bigint; lamports: bigint; fee: bigint; back: string; expiry: bigint; nullifier: string;
};
export type DiscoveryRecord = { commitment: string; ciphertext: string; body: string };

export function invoiceNameKey(name: string, owner: string) {
  const mode = parseNameLocator(name);
  const scoped = mode.kind === "ScopedPublic" && mode.slot === "pay" && mode.path.length === 1;
  if (!scoped && mode.kind !== "GlobalHandle") throw new Error("Enter @handle or @org/pay.");
  const label = text(mode.kind === "GlobalHandle" ? mode.handle : "pay");
  const padded = new Uint8Array(64);
  padded.set(label);
  const tag = scoped ? [text("DRGNAME/SCOPED-PUBLIC-KEY/v1"), fixed(owner, 32, "organization root")] : [text("DRGNAME/KEY/v1")];
  const key = turbo(...tag, le(BigInt(label.length)), padded);
  if (key.every(x => !x) || key.every(x => x === 255)) throw new Error("Reserved directory key.");
  return key;
}

/** Ledger home_of(short(vk), None, short(commitment), 0), TAG_PLAIN = 5. */
function boxAddress(state: Uint8Array) {
  const zero = new Uint8Array(32), tag = zero.slice();
  tag[0] = 5;
  const vk = digest("solana-squared.vk.note-box/v2").slice(0, 32);
  const commitment = digest("solana-squared.note-box/state/v1", state).slice(0, 32);
  let address = zero;
  for (const block of [vk, zero, commitment, tag]) address = turbo(address, block).slice(0, 32);
  return address;
}

/** Use the record produced by the wallet's Pay call for this payment address and net amount.
 * This preview cannot authenticate a supplied note opening or the directory checkpoint. */
export function namedInvoice(r: InvoiceRequest, payment: string, record: DiscoveryRecord, now: bigint) {
  const route = r.route;
  if (route.chainId !== 1 && route.chainId !== 8453) throw new Error("Choose Ethereum or Base.");
  if (r.expiry <= now || r.expiry > 0xffffffffn) throw new Error("Choose a future expiry within the escrow deadline range.");
  if (r.lamports <= 0n || r.fee < 0n || r.lamports + r.fee >= 1n << 62n) throw new Error("Check the note amount and landing fee.");
  const address = fixed(route.escrow, 20, "escrow"), gate = fixed(route.gate, 20, "gate");
  if (hex(address) === hex(gate)) throw new Error("The escrow and gate must differ.");
  const chainId = BigInt(route.chainId);
  const origin = hash(text("DRGXC/ORIGIN/v1"), new Uint8Array(24), le(chainId).reverse(), new Uint8Array(12), gate);
  const target = scope(fixed(route.program, 32, "program"), fixed(route.genesis, 32, "genesis"), fixed(route.vault, 32, "vault"));
  const note = fixed(record.commitment, 32, "note commitment");
  const memo = memoDigest(fixed(record.ciphertext, 1584, "record ciphertext", false), fixed(record.body, 40, "record body", false));
  if (!memo.some(Boolean)) throw new Error("Missing record digest.");
  const box = concat([fixed(route.notes, 32, "notes account"), note, le(r.lamports), le(r.fee), memo]);
  const plan: Plan = { origin, maker: fixed(r.maker, 20, "maker"), wei: r.amount, scope: target,
    lamports: r.lamports + r.fee, account: boxAddress(box), back: fixed(r.back, 32, "refund address"),
    expiry: r.expiry, nullifier: fixed(r.nullifier, 32, "nullifier"), note, memo };
  const order = typedDigest(plan, { chainId, address, origin });
  const nameKey = invoiceNameKey(r.name, r.owner), pin = fixed(r.principalPin, 32, "billing key pin");
  const addressDigest = hash(fixed(payment, 1584, "payment address"));
  const message = hash(context, nameKey, pin, le(r.minRecordSeq), new Uint8Array(20), addressDigest, order);
  return { plan, box, nameKey, pin, message, addressDigest, order, terms: terms(plan), invoice: invoice(plan), id: orderId(plan),
    transaction: { chainId: route.chainId, from: "0x" + hex(plan.maker), to: "0x" + hex(address),
      value: "0x" + r.amount.toString(16), data: "0x" + hex(fundCall(plan)) } };
}
export type NamedCrosschainInvoice = ReturnType<typeof namedInvoice>;

/** Check only the independently pinned billing signature, without importing a signing seed. */
export async function checkBillingSignature(bill: NamedCrosschainInvoice, publicKey: string, signature: string) {
  const key = fixed(publicKey, 1312, "ML-DSA-44 public key"), sig = fixed(signature, 2420, "ML-DSA-44 signature");
  const principal = digest("bushel.id.principal.v1", digest("bushel.id.principal.key.v1", key));
  if (hex(principal.slice(0, 32)) !== hex(bill.pin)) return false;
  const { ml_dsa44 } = await import("@noble/post-quantum/ml-dsa.js");
  return ml_dsa44.verify(sig, bill.message, key, { context });
}
