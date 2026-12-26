// SPDX-License-Identifier: AGPL-3.0-or-later
// A reader's check of a disclosure (`wallet-wasm/src/disclose.rs`): the wallet's module checks all of it but the proofs, and the prover's module
// those. It takes no key, so a page that is shown something can run it.
import type { Core } from "./core.ts";
import type { Prove } from "./prover.ts";
import { unhex } from "./wire.ts";

export type Opening = { commitment: string; leafIndex: string; asset: string; amount: string; ownerRoot: string; salt: string; name: string };
export type Statement = { audience: string; challenge: string; expires: string; anchor: string; depth: number; cleanRoot: string; badGapRoot: string; profile: string;
  /** Of each note that is shown innocent, its name for this reader and this challenge. */
  names: string[]; openings: Opening[] };
export type Disclosure = { statement: Statement; proofs: string[]; publicKey: string | null; signature: string | null };
/** What the reader asked, and what it goes by: a root of the account's notes that it knows, and the roots of the sets it trusts. */
export type Expected = { audience: string; challenge: string; anchor: string; depth: number; cleanRoot: string; badGapRoot: string; profile: string };

/** How many innocent notes, and how many whole ones, `d` shows. It throws when any of it does not hold. */
export async function verifyDisclosure(core: Core, prove: Prove, d: Disclosure, asked: Expected, now = Date.now()): Promise<{ innocent: number; opened: number }> {
  const s = d.statement;
  for (const k of ["audience", "challenge", "anchor", "depth", "cleanRoot", "badGapRoot", "profile"] as const) if (s[k] !== asked[k]) throw new Error("The disclosure is for something else than was asked: " + k + ".");
  if (BigInt(s.expires) * 1000n < BigInt(now)) throw new Error("The disclosure is no longer good.");
  const { checks, innocent, opened } = core.call<{ innocent: number; opened: number; checks: string[] }>({ verifyDisclosure: { disclosure: d } });
  for (const c of checks) await prove(unhex(c));
  return { innocent, opened };
}
