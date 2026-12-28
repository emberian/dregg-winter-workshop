// SPDX-License-Identifier: AGPL-3.0-or-later
// Credentials beside the wallet's module (`wallet-wasm/src/credentials.rs`): what a node says of them, in the module's words, and what a page
// does with them at a node's doors. A node gives an issuer's list whole, so asking for it says nothing of who asks.
import type { Node } from "./node.ts";

/** A credential as the wallet keeps it, sealed. All of it but the issuer and the schema stays on this device, until the user shows some of it. */
export type Credential = { issuer: string; schema: string; attrs: string[]; blind: string; slot: string };
/** What a site is told of one: not its attributes and not its place. `standing` is `null` when the issuer's list does not have it now. */
export type CredentialSummary = { issuer: string; schema: string; standing: Standing | null };
/** The issuer's era, and how many are in its list. */
export type Standing = { era: string; among: number };

/** What a venue asks (`solana_squared::credentials::CredentialPolicy`), and what a wallet is asked to show it for. */
export type Policy = { venue: string; issuer: string; schema: string; mustShow: string; shown: string[]; range: [string, string]; association: number | null; profile: string };
export type Act = { faucet: { day: string; to: string } } | { vote: { poll: string; choice: string; question: string; option: string } } | { once: { kind: string; window: string; subject: string } };
/** What leaves the device: `admission` is for the venue, and has the tag in it. */
export type Presented = { admission: string; tag: string; scope: string; subject: string };

/** An issuer's list and a venue's association sets as the module reads them. */
export type Tree = { era: string; leaves: string[]; attestation: { issuerEpoch: string; credRoot: string; signature: string } };
export type Sets = { depth: number; clean: [string, string][]; bad: string[] };

/** The same from a node (`GET /credentials`, `/credentials/tree`). */
export type NodePolicy = { venue: string; schema: string; must_show: string; shown: string[]; range: [string, string]; association: number | null; profile: string };
export type NodeDesk = { account?: string; issuer: string; schema: string; era: string; enrolled: number; venues: { faucet: NodePolicy; poll: NodePolicy };
  faucet: { window: string; lamports: string | null; acted: number }; poll: { id: string; question: string; options: string[]; tally: number[]; acted: number } };
export type NodeTree = { era: string; leaves: string[]; attestation: { issuer_epoch: string; cred_root: string; signature: string } };

export const policyOf = (issuer: string, p: NodePolicy): Policy =>
  ({ venue: p.venue, issuer, schema: p.schema, mustShow: p.must_show, shown: p.shown, range: p.range, association: p.association, profile: p.profile });
export const treeOf = ({ era, leaves, attestation: a }: NodeTree): Tree => ({ era, leaves, attestation: { issuerEpoch: a.issuer_epoch, credRoot: a.cred_root, signature: a.signature } });

/** The attributes of the demonstration issuer's schema, in order. */
export const DEMO_SCHEMA = String(0x5351_4944_0000_0001n);
export type DemoAttributes = { age: number; region: number; human: boolean; accredited: boolean };
/** Six numbers for the demonstration issuer: with them the day, and a serial number that nobody else has. */
export function demoAttributes(a: DemoAttributes): string[] {
  const serial = crypto.getRandomValues(new BigUint64Array(1))[0]!;
  return [a.age, a.region, a.human ? 1 : 0, a.accredited ? 1 : 0, Math.floor(Date.now() / 86_400_000)].map(String).concat(String(serial));
}

/** Who holds credentials: the wallet itself, or a page of ours that asks it through its Wallet Standard features. */
export interface Holder {
  /** Have the user approve what is shown, and the device prove it. */
  present(request: { policy: Policy; act: Act; boundAccount?: string }): Promise<Presented>;
}

const STALE_CREDENTIAL_LIST = /renewed its list|CredRootMismatch|Stale/i;

/** The doors of a node's network where a credential acts once. Each answers what the node said, beside what was handed in. */
export class Doors {
  readonly node: Node;
  readonly holder: Holder;
  constructor(node: Node, holder: Holder) { this.node = node; this.holder = holder; }

  look(): Promise<NodeDesk> { return this.node.credentials(); }

  // A new enrollment can invalidate the path between proving and submission.
  // The holder fetches a fresh tree on each presentation. Keep what the user
  // chose fixed, even if /credentials now advertises another door or day.
  async #submit<T extends object>(request: Parameters<Holder["present"]>[0], send: (admission: string) => Promise<T>): Promise<T & { handed: Presented }> {
    for (let attempt = 0; ; attempt++) {
      const handed = await this.holder.present(request);
      try {
        return { ...await send(handed.admission), handed };
      } catch (e) {
        if (attempt >= 2 || !STALE_CREDENTIAL_LIST.test(e instanceof Error ? e.message : String(e))) throw e;
      }
    }
  }

  /** Have the faucet pay the account at `to`, in hex, once a day for each credential. */
  async claim(to: string, shown?: NodeDesk): Promise<{ handed: Presented; tag: string; paid: Record<string, unknown> }> {
    const { account, issuer, venues, faucet } = shown ?? await this.look();
    const day = faucet.window, amount = faucet.lamports;
    if (!amount || !/^[1-9][0-9]*$/.test(amount) || BigInt(amount) >= 1n << 64n)
      throw new Error("This faucet does not offer a daily payment.");
    const reply = await this.#submit(
      { policy: policyOf(issuer, venues.faucet), act: { faucet: { day, to } }, ...(account ? { boundAccount: account } : {}) },
      admission => this.node.claimOnce({ kind: "faucet", window: day, to, admission }),
    );
    // An admission can count even when payment is interrupted. Never submit
    // another claim as a result of a missing or inconsistent payment reply.
    const signature = reply.paid?.signature;
    if (!/^[0-9a-f]{64}$/.test(reply.tag) || reply.tag !== reply.handed.tag ||
        reply.paid?.lamports !== amount || reply.paid.above !== "0" ||
        typeof signature !== "string" || !/^[1-9A-HJ-NP-Za-km-z]{64,88}$/.test(signature))
      throw new Error("The faucet reply does not match the claim. Check the receiving account before trying again.");
    return reply;
  }

  /** Vote for the option with this number, from zero, once for each credential. */
  async vote(choice: number, shown?: NodeDesk): Promise<{ handed: Presented; tag: string; tally: number[] }> {
    const { account, issuer, venues, poll } = shown ?? await this.look();
    const { id, question } = poll, option = poll.options[choice];
    if (option === undefined) throw new Error("The poll has no such option.");
    return this.#submit(
      { policy: policyOf(issuer, venues.poll), act: { vote: { poll: id, choice: String(choice), question, option } }, ...(account ? { boundAccount: account } : {}) },
      admission => this.node.vote({ poll: id, choice, admission }),
    );
  }
}
