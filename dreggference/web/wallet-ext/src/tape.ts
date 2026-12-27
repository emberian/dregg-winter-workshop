// SPDX-License-Identifier: AGPL-3.0-or-later
// A certified batch as a node keeps it: what of it the committee signed, and which transactions its published data has. The data is the tape that the ledger's program ran on
// (`solana_squared::step`), and what each item says is read in `web/src/batch.ts`.
import { Reader, concat, unhex } from "./wire.ts";

/** Of `GET /light/batch/<seq>`, what a batch is checked by. */
export type Published = { handoffs_hex: string; header_hex: string; cert_hex: string; data_hex: string; availability_hex: string };

/** What the wallet's module checks: the hand-overs from the committee it pins to the batch's, the header, its certificate and its sample in the light client's form (`light::Package`), and then the published bytes. */
export function evidence(b: Published): { package: Uint8Array; data: Uint8Array } {
  const cert = new Reader(b.cert_hex), av = new Reader(b.availability_hex), out: Uint8Array[] = [unhex(b.handoffs_hex), unhex(b.header_hex)];
  const members = cert.u32(), keys = cert.take(32 * members), staked = cert.u32(), stakes = cert.take(8 * staked), signers = cert.u32();
  // A roster that names stakes names one for each member.
  if (staked && staked !== members) throw new Error("The node's certificate names stakes of others than its members.");
  out.push(Uint8Array.of(members, signers), keys, Uint8Array.of(staked ? 1 : 0), stakes);
  for (let i = 0; i < signers; i++) out.push(Uint8Array.of(cert.u32()), cert.take(64));
  out.push(av.take(51));
  out.push(av.take(av.u32()));
  return { package: concat(out), data: unhex(b.data_hex) };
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
