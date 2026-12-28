// SPDX-License-Identifier: AGPL-3.0-or-later
// A certified batch as a node keeps it: its header, its certificate, and the published data, which is the tape the ledger's
// program ran on (`solana_squared::step`, `Batch::perform` and its neighbours write it). Read here into what the batch did.
import { LENGTH } from "../wallet-ext/src/tape.ts";
import { Reader, unhex } from "../wallet-ext/src/wire.ts";
import type { Directory, Thing } from "./objects";
import type { Made } from "./chain";

export { evidence } from "../wallet-ext/src/tape.ts";

/** `GET /light/batch/<seq>`. */
export type RawBatch = { seq: string; handoffs_hex: string; header_hex: string; cert_hex: string; data_hex: string; availability_hex: string; settled: boolean;
  exits: { recipient_hex: string; lamports: string; tokens?: string | null; kind: number; what_hex: string }[]; accounts: { address_hex: string; owner_hex: string; data_hex: string }[] } & Made;

export type Header = { instance: string; epoch: bigint; seq: bigint; prevState: string; postState: string; zoda: string; inbox: bigint; inboxChain: string; exitsRoot: string; exitsTotal: bigint };
/** `bridge_vault::Header`. */
export function header(hex: string): Header {
  const r = new Reader(hex);
  return { instance: r.hex(32), epoch: r.u64(), seq: r.u64(), prevState: r.hex(50), postState: r.hex(50), zoda: r.hex(144), inbox: r.u64(), inboxChain: r.hex(32), exitsRoot: r.hex(32), exitsTotal: r.u64() };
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
  | { is: "leg"; account: string; key: string; floor: string | null; nonce: bigint; lamports: bigint; asset: string; amount: bigint; signed: boolean }
  | { is: "exit"; to: string; lamports: bigint }
  | { is: "fee"; lamports: bigint }
  | { is: "drawn"; to: string; lamports: bigint }
  | { is: "created"; account: string | null; key: string; floor: string | null }
  | { is: "upgrade"; account: string; from: string; to: string; floor: string | null; nonce: bigint };
export type Holds = { lamports: bigint; asset: string; tokens: bigint } | null;
/** One transaction, or what the ledger did outside of any. */
export type Step = { digest: string | null; items: Item[]; salt?: string };

/** The tape contains effects, not the mempool JSON. Match the transaction shape as
 * well as the named venue. Salts are hints, never independent proof of intent.
 * Look up the current directory at render time: the tape may arrive first. */
export function objectActs(step: Step, at: Directory["at"]) {
  const legs = step.items.filter(i => i.is === "leg");
  const exits = step.items.some(i => i.is === "exit");
  // markets.rs and book.rs put an eight-byte domain in the second salt word.
  const domain = step.salt && new TextDecoder().decode(unhex(step.salt.slice(16, 32)));
  const result: { thing: Thing; act: string; detail?: string }[] = [];
  for (const [index, leg] of legs.entries()) {
    const thing = at(leg.account);
    if (!thing) continue;
    const venue = index === 0 && domain === "ssq-venu" && step.salt?.slice(32) === leg.account.slice(0, 32);
    const out = leg.lamports < 0n || leg.amount < 0n;
    switch (thing.kind) {
      case "book":
        if (venue) result.push({ thing, act: "Order in", detail: "May include maker quotes" });
        break;
      case "clmm":
        if (venue) result.push({ thing, act: "Order in" });
        else if (step.salt && domain !== "ssq-venu" && !exits && (legs.length === 1 || legs.length === 2 && (index === 1 || out)))
          result.push({ thing, act: "Range in" });
        break;
      case "notes":
        if (domain === "ssq-renw" || domain === "ssq-cons") result.push({ thing, act: domain === "ssq-renw" ? "Note renewal in" : "Note consolidation in" });
        else if (out || domain === "ssq-flow") result.push({ thing, act: "Shielded spend in" });
        else if (leg.lamports > 0n || leg.amount > 0n) result.push({ thing, act: "Deposit into" });
        break;
      case "agent":
        if (index === 1 && legs.length === 2 && !out && leg.amount === 0n && !exits) {
          // Mail and funding have the same parties. The current inbox may already have been cut.
          const matches = thing.of.inbox.some(l => l.from === legs[0]!.account && BigInt(l.fee) === leg.lamports);
          result.push(matches ? { thing, act: "Letter to", detail: "Inbox match, possibly funding" } : { thing, act: "Letter or funding to" });
        }
        break;
      case "contract":
      case "kernel":
        if (index === 0 && legs.length === 2 && leg.lamports < 0n && legs[1]!.lamports === -leg.lamports && !exits)
          result.push({ thing, act: "Bounty improvement on" });
        break;
      case "proved":
      case "pool":
        if (index === 0 && domain === "ssq-net\0") result.push({ thing, act: "Order in" });
        break;
      case "hall": result.push({ thing, act: domain === "ssq-hall" ? "Clearing in" : "Order activity in" }); break;
      case "claims": result.push({ thing, act: "Claim activity in" }); break;
    }
  }
  return result;
}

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
  let open: Step | undefined;
  const put = (item: Item) => { if (open) open.items.push(item); else out.push({ digest: null, items: [item] }); };
  // Past the header's cells.
  for (let t = 20; ;) {
    const tag = Number(w(t)), i = t + 4;
    if (tag === 3) { w(t + 3); return out; }
    const length = LENGTH[tag];
    if (length === undefined) throw new Error("The batch has an item of a kind this page does not know (" + tag + ").");
    switch (tag) {
      case 5: put({ is: "deposit", to: root(i), lamports: w(i + 24), made: false }); break;
      case 6: out.push(open = { digest: root(i), salt: root(i + 4), items: [] }); break;
      case 7: put({ is: "account", account: root(i), was: w(i + 21) ? holds(i + 8) : null, now: holds(i + 16) }); break;
      case 8: put({ is: "leg", account: root(i), key: root(i + 4), floor: named(i + 12), nonce: count(i, true), lamports: signed(i + 28), asset: String(w(i + 29)), amount: signed(i + 30), signed: (w(i + 31) & 1n) === 1n }); break;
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

/** The key of an account and its floor, from the opening that the module has checked (`wind_out::account`, `step::record`). */
export function rule(opening: string): { key: string; floor: string | null } | null {
  const block = (i: number) => opening.slice(2 * (1 + 96 + 32 * i), 2 * (1 + 96 + 32 * (i + 1))), kind = parseInt(block(2).slice(0, 2), 16);
  return kind === 5 ? { key: block(1), floor: null } : kind === 6 ? { key: block(1), floor: block(3) } : null;
}
