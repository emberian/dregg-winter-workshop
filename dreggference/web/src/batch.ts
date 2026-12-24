// SPDX-License-Identifier: AGPL-3.0-or-later
// A certified batch as a node keeps it: its header, its certificate, and the published data, which is the tape the ledger's
// program ran on (`solana_squared::step`, `Batch::perform` and its neighbours write it). Read here into what the batch did.
import { unhex } from "../wallet-ext/src/wire";
import type { Made } from "./chain";
import { Reader, concat } from "./format";

/** `GET /light/batch/<seq>`. */
export type RawBatch = { seq: string; handoffs_hex: string; header_hex: string; cert_hex: string; data_hex: string; availability_hex: string; settled: boolean;
  exits: { recipient_hex: string; lamports: string; kind: number; what_hex: string }[]; accounts: { address_hex: string; owner_hex: string; data_hex: string }[] } & Made;

export type Header = { instance: string; epoch: bigint; seq: bigint; prevState: string; postState: string; zoda: string; inbox: bigint; inboxChain: string; exitsRoot: string; exitsTotal: bigint };
/** `bridge_vault::Header`. */
export function header(hex: string): Header {
  const r = new Reader(hex);
  return { instance: r.hex(32), epoch: r.u64(), seq: r.u64(), prevState: r.hex(50), postState: r.hex(50), zoda: r.hex(144), inbox: r.u64(), inboxChain: r.hex(32), exitsRoot: r.hex(32), exitsTotal: r.u64() };
}

/** What the wallet's module checks: the hand-overs from the committee it pins to the batch's, the header, its certificate and its sample in the light client's form (`light::Package`), and then the published bytes. */
export function evidence(b: RawBatch): { package: Uint8Array; data: Uint8Array } {
  const cert = new Reader(b.cert_hex), av = new Reader(b.availability_hex), out: Uint8Array[] = [unhex(b.handoffs_hex), unhex(b.header_hex)];
  const members = cert.u32(), keys = cert.take(32 * members), signers = cert.u32();
  out.push(Uint8Array.of(members, signers), keys);
  for (let i = 0; i < signers; i++) out.push(Uint8Array.of(cert.u32()), cert.take(64));
  out.push(av.take(51));
  out.push(av.take(av.u32()));
  return { package: concat(out), data: unhex(b.data_hex) };
}

export type Item =
  | { is: "deposit"; to: string; lamports: bigint; made: boolean }
  | { is: "returned"; lamports: bigint }
  | { is: "arrival"; account: string; lamports: bigint }
  | { is: "call"; from: string; lamports: bigint }
  | { is: "account"; account: string; was: Holds; now: Holds }
  | { is: "leg"; account: string; key: string; floor: string | null; nonce: bigint; lamports: bigint; asset: string; amount: bigint; signed: boolean }
  | { is: "exit"; to: string; lamports: bigint }
  | { is: "fee"; lamports: bigint }
  | { is: "created"; account: string | null; key: string; floor: string | null }
  | { is: "upgrade"; account: string; from: string; to: string; floor: string | null; nonce: bigint };
export type Holds = { lamports: bigint; asset: string; tokens: bigint } | null;
/** One transaction, or what the ledger did outside of any. */
export type Step = { digest: string | null; items: Item[] };

const NONE = "0".repeat(64), PLAIN = "01" + "0".repeat(62);
/** The words of each kind of item after its tag. */
const LENGTH: Record<number, number> = { 4: 0, 5: 32, 6: 12, 7: 24, 8: 36, 9: 16, 10: 4, 11: 36, 12: 20, 13: 40, 14: 20, 15: 8, 16: 32, 17: 16, 18: 16 };

/** `at` is the address of the account that a wallet makes under a key (`ledger_run::home_of`). Of one made with a floor, another state or another number it is not known here. */
export function steps(data: string, at: (key: string) => string): Step[] {
  const words = data.length / 16, view = new DataView(unhex(data).buffer), out: Step[] = [];
  const w = (i: number) => { if (i >= words) throw new Error("The batch's data ends within an item."); return view.getBigUint64(8 * i, true); };
  const root = (i: number) => { w(i + 3); return data.slice(16 * i, 16 * i + 64); };
  const signed = (i: number) => BigInt.asIntN(64, w(i)), named = (i: number) => root(i) === NONE ? null : root(i);
  const holds = (i: number): Holds => w(i) === 0n ? null : { lamports: w(i + 1), asset: String(w(i + 2)), tokens: w(i + 3) };
  /** The nonce that an update is for: the account's, and as many after it as the word says that also says how it is authorized. */
  const count = (i: number) => w(i + 9) + (w(i + 31) >> 1n);
  let open: Step | undefined;
  const put = (item: Item) => { if (open) open.items.push(item); else out.push({ digest: null, items: [item] }); };
  // Past the header's cells.
  for (let t = 20; ;) {
    const tag = Number(w(t)), i = t + 4;
    if (tag === 3) return out;
    const length = LENGTH[tag];
    if (length === undefined) throw new Error("The batch has an item of a kind this page does not know (" + tag + ").");
    switch (tag) {
      case 5: put({ is: "deposit", to: root(i), lamports: w(i + 24), made: false }); break;
      case 6: out.push(open = { digest: root(i), items: [] }); break;
      case 7: put({ is: "account", account: root(i), was: w(i + 21) ? holds(i + 8) : null, now: holds(i + 16) }); break;
      case 8: put({ is: "leg", account: root(i), key: root(i + 4), floor: named(i + 12), nonce: count(i), lamports: signed(i + 28), asset: String(w(i + 29)), amount: signed(i + 30), signed: (w(i + 31) & 1n) === 1n }); break;
      case 9: put({ is: "exit", to: root(i), lamports: w(i + 12) }); break;
      case 10: put({ is: "fee", lamports: w(i) }); open = undefined; break;
      case 11: put({ is: "upgrade", account: root(i), from: root(i + 4), to: root(i + 24), floor: named(i + 12), nonce: count(i) }); break;
      case 12: put({ is: "deposit", to: root(i), lamports: w(i + 12), made: w(i + 14) === 0n }); break;
      case 13: put({ is: "returned", lamports: w(i + 28) }); break;
      case 14: put({ is: "created", account: w(i + 14) === 0n && w(i + 15) === 0n && root(i + 8) === PLAIN ? at(root(i)) : null, key: root(i), floor: w(i + 14) ? named(i + 4) : null }); break;
      case 16: out.push(open = { digest: root(i + 24), items: [{ is: "call", from: root(i), lamports: w(i + 12) }] }); break;
      case 17: put({ is: "returned", lamports: w(i + 12) }); break;
      case 18: put({ is: "arrival", account: root(i), lamports: w(i + 4) }); break;
    }
    t = i + length;
  }
}

/** The key of an account and its floor, from the opening that the module has checked (`wind_out::account`, `step::record`). */
export function rule(opening: string): { key: string; floor: string | null } | null {
  const block = (i: number) => opening.slice(2 * (1 + 96 + 32 * i), 2 * (1 + 96 + 32 * (i + 1))), kind = parseInt(block(2).slice(0, 2), 16);
  return kind === 5 ? { key: block(1), floor: null } : kind === 6 ? { key: block(1), floor: block(3) } : null;
}
