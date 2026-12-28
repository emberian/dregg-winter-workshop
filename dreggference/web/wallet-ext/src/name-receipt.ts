// SPDX-License-Identifier: AGPL-3.0-or-later
// A direct directory lease has two observations. A certified payment is
// historical. A lookup says who holds this record at the snapshot it opened.
import type { Found } from "./names.ts";
import type { CheckedReceipt } from "./name-tree.ts";
import type { PageStore } from "./page-records.ts";
import type { Network } from "./wallet.ts";
import { steps } from "./tape.ts";
import { hex } from "./wire.ts";

export type Lease = {
  scope: string; principalPin: string; nameKey: string; expiry: string;
  directory: string; treasury: string; price: string; tx: string; nonce: string; key: string; until: string; from: string;
  cursor?: string;
  /** A checked record already exists. Do not offer to submit over it. */
  occupied?: boolean;
};

export async function leaseScope(n: Network, here: string, me: string): Promise<string> {
  const identity = JSON.stringify([n.vault, n.bridge, n.chain, n.instance, n.anchor, here, me]);
  return hex(new Uint8Array(await crypto.subtle.digest("SHA-256", new TextEncoder().encode(identity))));
}

// book.rs pays the lease by a value exit, with a zero directory leg.
// The digest alone does not identify the signed nonce or the payer debit.
export function paidLease(p: Lease, here: string, tape: string, at: (key: string) => string): boolean {
  const cost = BigInt(p.price);
  return steps(tape, at).some(t => {
    if (t.digest !== p.tx) return false;
    const legs = t.items.filter(x => x.is === "leg"), exits = t.items.filter(x => x.is === "exit");
    const [payer, directory] = legs;
    return legs.length === 2 && payer?.account === here && payer.signed && payer.nonce === BigInt(p.nonce) &&
      payer.key === p.key && payer.until === BigInt(p.until) &&
      payer.lamports === -cost && directory?.account === p.directory && !directory.signed && directory.lamports === 0n &&
      legs.every(l => l.asset === "0" && l.amount === 0n) &&
      exits.length === 1 && exits[0]?.to === p.treasury && exits[0].lamports === cost &&
      t.items.some(x => x.is === "fee" && x.lamports === 0n);
  });
}

export function leaseOwner(p: Lease, name: string, here: string, me: string, found: Found, checked: CheckedReceipt) {
  const r = checked.place;
  if (!r || !("handle" in checked.name) || "origin" in checked.name || checked.name.handle !== name ||
      checked.path.length || checked.slot || r.mode !== 2 || r.key !== p.nameKey ||
      found.name !== name || found.warning || found.owner !== r.owner || found.changes !== r.sequence ||
      found.account !== r.account || found.solana !== r.solana) return;
  if (r.owner !== p.principalPin) return "another";
  return r.sequence === "1" && r.expiry === p.expiry && r.account === here && r.solana === me ? "ours" : "changed";
}

// Keep the exact signed bytes only in the wallet's encrypted upload store.
// They are never an Activity field. Do not re-encode u64 values via JSON.parse.
type Packet = { leaseId?: string; operation?: string };
const packets = async (store: PageStore) => (await store.get("name-registrations") ?? []) as Packet[];
export async function leasePacket(store: PageStore, id: string) {
  return (await packets(store)).find(x => x.leaseId === id)?.operation;
}
export async function saveLeasePacket(store: PageStore, id: string, operation?: string) {
  const write = async () => {
    const prior = await packets(store), keep = prior.filter(x => x.leaseId !== id);
    if (operation) keep.push({ leaseId: id, operation });
    else if (prior.length === keep.length) return;
    await store.set("name-registrations", keep);
    if (operation && await leasePacket(store, id) !== operation) throw new Error("Could not save the signed registration.");
  };
  if (globalThis.navigator?.locks) await navigator.locks.request("solana2/name-registrations", write);
  else await write();
}
