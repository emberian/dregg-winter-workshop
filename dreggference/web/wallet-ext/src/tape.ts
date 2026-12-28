// SPDX-License-Identifier: AGPL-3.0-or-later
// A certified batch as a node keeps it: what of it the committee signed, and which transactions its published data has. The data is the tape that the ledger's program ran on
// (`solana_squared::step`), read here by both the wallet and the explorer.
import { Reader, concat, unhex } from "./wire.ts";

/** Of `GET /light/batch/<seq>`, what a batch is checked by. */
export type Published = { handoffs_hex: string; header_hex: string; cert_hex: string; data_hex: string; availability_hex: string };

/** What the wallet's module checks: the hand-overs from the committee it pins to the batch's, the header, its certificate and its sample in the light client's form (`light::Package`), and then the published bytes. */
export function evidence(b: Published): { package: Uint8Array; data: Uint8Array } {
  return { package: lightPackage(b, unhex(b.availability_hex)), data: unhex(b.data_hex) };
}

/** The framed availability sample is identical on both routes. Only a
 * full batch carries the separate published transaction data. */
export function lightPackage(b: Pick<Published, "cert_hex" | "handoffs_hex" | "header_hex">, av: Uint8Array) {
  const cert = new Reader(b.cert_hex), out: Uint8Array[] = [unhex(b.handoffs_hex), unhex(b.header_hex)];
  const members = cert.u32(), keys = cert.take(32 * members), staked = cert.u32(), stakes = cert.take(8 * staked), signers = cert.u32();
  // A roster that names stakes names one for each member.
  if (staked && staked !== members) throw new Error("The node's certificate names stakes of others than its members.");
  out.push(Uint8Array.of(members, signers), keys, Uint8Array.of(staked ? 1 : 0), stakes);
  for (let i = 0; i < signers; i++) out.push(Uint8Array.of(cert.u32()), cert.take(64));
  // word_vars and published, then the little-endian u32 sample length.
  if (av.length < 55 || av.length > 55 + (16 << 20) ||
      new DataView(av.buffer, av.byteOffset, av.byteLength).getUint32(51, true) !== av.length - 55)
    throw new Error("Invalid batch sample length.");
  out.push(av.subarray(0, 51), av.subarray(55));
  return concat(out);
}

/** The words of each kind of item after its tag. */
export const LENGTH: Record<number, number> = { 4: 0, 5: 32, 6: 12, 7: 24, 8: 36, 9: 16, 10: 4, 11: 36, 12: 20, 13: 16, 14: 20, 15: 8, 16: 32, 17: 16, 18: 44, 19: 36, 20: 16, 21: 4 };

/** The digests of the transactions of a batch, in order, each once however often it was handed in: the ledger does none twice. */
export function transactions(data: string): string[] {
  const words = data.length / 16, view = new DataView(unhex(data).buffer), out: string[] = [];
  // Past the header's cells.
  for (let t = 20; t + 4 <= words;) {
    const tag = Number(view.getBigUint64(8 * t, true)), length = LENGTH[tag];
    if (tag === 3) return out;
    if (length === undefined) throw new Error("The batch has an item of a kind this wallet does not know (" + tag + ").");
    if (tag === 6) out.push(data.slice(16 * (t + 4), 16 * (t + 8)));
    t += 4 + length;
  }
  throw new Error("The batch's data ends within an item.");
}

export type Item =
  | { is: "deposit"; to: string; lamports: bigint; made: boolean }
  | { is: "returned"; lamports: bigint }
  | { is: "tokens"; to: string; back: string; mint: string; amount: bigint; decimals: number }
  | { is: "brought"; to: string; mint: string; amount: bigint; decimals: number }
  | { is: "sent"; to: string; mint: string; amount: bigint; decimals: number }
  | { is: "arrival"; account: string; lamports: bigint }
  | { is: "call"; from: string; lamports: bigint }
  | { is: "account"; account: string; was: Holds; now: Holds }
  | { is: "leg"; account: string; key: string; floor: string | null; nonce: bigint; lamports: bigint; asset: string; amount: bigint; signed: boolean; until: bigint }
  | { is: "exit"; to: string; lamports: bigint }
  | { is: "fee"; lamports: bigint }
  | { is: "drawn"; to: string; lamports: bigint }
  | { is: "created"; account: string | null; key: string; floor: string | null }
  | { is: "upgrade"; account: string; from: string; to: string; floor: string | null; nonce: bigint };
export type Holds = { lamports: bigint; asset: string; tokens: bigint } | null;
/** One transaction, or what the ledger did outside of any. */
export type Step = { digest: string | null; items: Item[]; salt?: string };

/** Whoever settles a batch, as the vault has them: the bytes `SSQ exit to whoever settled this` (`bridge_vault::SETTLER`). */
const SETTLER = "535351206578697420746f2077686f6576657220736574746c65642074686973";
const NONE = "0".repeat(64), PLAIN = "01" + "0".repeat(62);

/** `at` is the address of the account that a wallet makes under a key (`ledger_run::home_of`). Of one made with a floor, another state or another number it is not known here. */
export function steps(data: string, at: (key: string) => string): Step[] {
  const words = data.length / 16, view = new DataView(unhex(data).buffer), out: Step[] = [];
  const w = (i: number) => { if (i >= words) throw new Error("The batch's data ends within an item."); return view.getBigUint64(8 * i, true); };
  const root = (i: number) => { w(i + 3); return data.slice(16 * i, 16 * i + 64); };
  const signed = (i: number) => BigInt.asIntN(64, w(i)), named = (i: number) => root(i) === NONE ? null : root(i);
  const holds = (i: number): Holds => w(i) === 0n ? null : { lamports: w(i + 1), asset: String(w(i + 2)), tokens: w(i + 3) };
  // In ledger_run::leg_how only the low KEY_DEPTH bits after the signature bit
  // count skipped nonces. The upper bits give the lifetime in slots. A change
  // of key has no expiry and uses the whole word above the signature bit.
  const count = (i: number, leg: boolean) => {
    const initial = w(i + 9), how = w(i + 31) >> 1n;
    const nonce = initial + (leg ? how & 1023n : how);
    if (nonce >> 10n !== initial >> 10n || nonce === (1n << 64n) - 1n) throw new Error("The account nonce is outside the key generation.");
    return nonce;
  };
  /** The decimals beside the kind of a token. */
  const decimals = (i: number) => {
    const n = Number(w(i) >> 8n);
    if (n > 255) throw new Error("The token has more than 255 decimals.");
    return n;
  };
  // Batch::new publishes the starting slot. Each Batch::tick advances it before later legs.
  let slot = w(15);
  let open: Step | undefined;
  const put = (item: Item) => { if (open) open.items.push(item); else out.push({ digest: null, items: [item] }); };
  // Past the header's cells.
  for (let t = 20; ;) {
    const tag = Number(w(t)), i = t + 4;
    if (tag === 3) { w(t + 3); return out; }
    const length = LENGTH[tag];
    if (length === undefined) throw new Error("The batch has an item of a kind this page does not know (" + tag + ").");
    switch (tag) {
      case 4: slot++; break;
      case 5: put({ is: "deposit", to: root(i), lamports: w(i + 24), made: false }); break;
      case 6: out.push(open = { digest: root(i), salt: root(i + 4), items: [] }); break;
      case 7: put({ is: "account", account: root(i), was: w(i + 21) ? holds(i + 8) : null, now: holds(i + 16) }); break;
      case 8: put({ is: "leg", account: root(i), key: root(i + 4), floor: named(i + 12), nonce: count(i, true), lamports: signed(i + 28), asset: String(w(i + 29)),
        amount: signed(i + 30), signed: (w(i + 31) & 1n) === 1n, until: slot + (w(i + 31) >> 11n) }); break;
      case 9: put({ is: "exit", to: root(i), lamports: w(i + 12) }); break;
      case 10: put({ is: "fee", lamports: w(i) }); open = undefined; break;
      case 11: put({ is: "upgrade", account: root(i), from: root(i + 4), to: root(i + 24), floor: named(i + 12), nonce: count(i, false) }); break;
      case 12: put({ is: "deposit", to: root(i), lamports: w(i + 12), made: w(i + 14) === 0n }); break;
      case 13: put({ is: "arrival", account: root(i), lamports: w(i + 4) }); break;
      case 14: put({ is: "created", account: w(i + 14) === 0n && w(i + 15) === 0n && root(i + 8) === PLAIN ? at(root(i)) : null, key: root(i), floor: w(i + 14) ? named(i + 4) : null }); break;
      case 16: out.push(open = { digest: root(i + 24), items: [{ is: "call", from: root(i), lamports: w(i + 12) }] }); break;
      case 21: put({ is: "drawn", to: SETTLER, lamports: w(i) }); break;
      case 17: put({ is: "returned", lamports: w(i + 12) }); break;
      case 18: put({ is: "tokens", to: root(i), back: root(i + 24), mint: root(i + 28), amount: w(i + 32), decimals: decimals(i + 33) }); break;
      case 19: put({ is: "brought", to: root(i), mint: root(i + 28), amount: w(i + 32), decimals: decimals(i + 33) }); break;
      case 20: put({ is: "sent", to: root(i), mint: root(i + 8), amount: w(i + 12), decimals: decimals(i + 13) }); break;
    }
    t = i + length;
  }
}
