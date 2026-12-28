// SPDX-License-Identifier: AGPL-3.0-or-later
// A certified batch as a node keeps it: its header, its certificate, and the published data, which is the tape the ledger's
// program ran on (`solana_squared::step`, `Batch::perform` and its neighbours write it). Read here into what the batch did.
import type { Step } from "../wallet-ext/src/tape.ts";
import { Reader, unhex } from "../wallet-ext/src/wire.ts";
import type { Directory, Thing } from "./objects";
import type { Made } from "./chain";

export { evidence, steps, type Item, type Step, type Holds } from "../wallet-ext/src/tape.ts";

/** `GET /light/batch/<seq>`. */
export type RawBatch = { seq: string; handoffs_hex: string; header_hex: string; cert_hex: string; data_hex: string; availability_hex: string; settled: boolean;
  exits: { recipient_hex: string; lamports: string; tokens?: string | null; kind: number; what_hex: string }[]; accounts: { address_hex: string; owner_hex: string; data_hex: string }[] } & Made;

export type Header = { instance: string; epoch: bigint; seq: bigint; prevState: string; postState: string; zoda: string; inbox: bigint; inboxChain: string; exitsRoot: string; exitsTotal: bigint };
/** `bridge_vault::Header`. */
export function header(hex: string): Header {
  const r = new Reader(hex);
  return { instance: r.hex(32), epoch: r.u64(), seq: r.u64(), prevState: r.hex(50), postState: r.hex(50), zoda: r.hex(144), inbox: r.u64(), inboxChain: r.hex(32), exitsRoot: r.hex(32), exitsTotal: r.u64() };
}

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

/** The key of an account and its floor, from the opening that the module has checked (`wind_out::account`, `step::record`). */
export function rule(opening: string): { key: string; floor: string | null } | null {
  const block = (i: number) => opening.slice(2 * (1 + 96 + 32 * i), 2 * (1 + 96 + 32 * (i + 1))), kind = parseInt(block(2).slice(0, 2), 16);
  return kind === 5 ? { key: block(1), floor: null } : kind === 6 ? { key: block(1), floor: block(3) } : null;
}
