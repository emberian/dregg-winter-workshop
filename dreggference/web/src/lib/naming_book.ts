// SPDX-License-Identifier: AGPL-3.0-or-later
// Worker side only. A Book is the opaque WASM snapshot and its digest. Never put
// decrypted records, pin labels, or exception text from the desk on the page port.
import type { Book, Found, Look, Names, Pin } from "../../wallet-ext/src/names.ts";
import { openText, sealText } from "../../wallet-ext/src/vault.ts";
import { checkPetname, resolveZooko, shadow, type EdgeName, type PhishingShadowRefusal, type Route } from "./zooko_resolver.ts";

import type { Exchange, ExchangeResult, LivingReader } from "./naming_v2.ts";

type Saved = { book: Book; edges: EdgeName[] };
export type StorageInput = { sealed: string | null; previous: string | null; legacy: string | null };
export type Contact = Pick<Pin, "name" | "owner">;
type Reviewed = Pick<Found, "name" | "owner" | "changes">;
export type Person = Found & { saved: boolean; via: "LocalPetname" | "EdgeName" | "DirectoryName"; slot?: "pay" | "sol" };
export type Lookup =
  | { kind: "Lookup"; of: Person | null | undefined; looks: Look[]; names: number }
  | PhishingShadowRefusal
  | Extract<Route, { kind: "WebAttested" | "ScopedPublic" | "Direct" }>
  | { kind: "ScopedSecret"; depth: number };

export type Operation =
  | { kind: "v2"; input: Exchange }
  | { kind: "contacts" }
  | { kind: "save"; label: string; reviewed: Reviewed }
  | { kind: "remove"; owner: string }
  | { kind: "lookup"; text: string }
  | { kind: "seal"; payment: string; seed: string };
export type Request = { op: Operation; storage?: StorageInput };
export type Response = { result: Lookup | ExchangeResult | { kind: "contacts"; contacts: Contact[] } | { kind: "sealed"; envelope: string }; write?: string };
export type Custody = { key: CryptoKey; scope: string };

const damaged = "Saved contacts could not be opened. Check the wallet and network before looking anyone up.";

export async function encryptBook({ key, scope }: Custody, saved: Saved): Promise<string> {
  return JSON.stringify(await sealText(key, "names/v2/" + scope, JSON.stringify(saved)));
}

export async function decryptBook({ key, scope }: Custody, value: string): Promise<Saved> {
  try {
    const saved: Saved = JSON.parse(await openText(key, "names/v2/" + scope, JSON.parse(value)));
    if (!saved.book?.digest || !saved.book.snapshot || !Array.isArray(saved.edges)) throw new Error();
    return saved;
  } catch { throw new Error(damaged); }
}

async function restore(custody: Custody, input: StorageInput): Promise<Saved | undefined> {
  let saved = input.sealed === null ? undefined : await decryptBook(custody, input.sealed);
  // Import only the real Book format. Require WASM to verify the digest and rebuild
  // its indexes before acknowledging migration. A crash between write and wipe is safe.
  for (const raw of [input.previous, input.legacy]) {
    if (raw === null) continue;
    const parsed = JSON.parse(raw);
    const old = parsed?.ciphertext ? JSON.parse(await openText(custody.key, "people", parsed)) : parsed;
    const book: Book = old?.book ?? old;
    if (typeof book?.snapshot !== "string" || !book.snapshot || typeof book.digest !== "string" || !/^[a-f0-9]{64}$/.test(book.digest))
      throw new Error(damaged);
    if (saved && (saved.book.snapshot !== book.snapshot || saved.book.digest !== book.digest)) throw new Error(damaged);
    saved ??= { book, edges: [] };
  }
  return saved;
}

type Read = (name: string) => Promise<(Found & { edge_label?: string | null }) | null | undefined>;
type Desk = Pick<Names, "open" | "pin" | "pins" | "unpin" | "seal" | "looks" | "names">;
const refused = (source: PhishingShadowRefusal["source"]): PhishingShadowRefusal =>
  ({ kind: "PhishingShadowRefusal", source, match: "principal" });

/** Serial dispatch is essential. WASM pins the last verified record and advances its
 * sequence on lookup. Reopen persisted state before each turn, including after a failed write. */
export class NamingBook {
  private last: Reviewed | undefined;
  private readonly desk: Desk;
  private readonly read: Read;
  private readonly custody: Custody | undefined;

  private readonly living: LivingReader | undefined;

  constructor(desk: Desk, read: Read, custody?: Custody, living?: LivingReader) {
    this.living = living;
    this.desk = desk;
    this.read = read;
    this.custody = custody;
  }

  async handle({ op, storage }: Request): Promise<Response> {
    const { desk, custody } = this;
    if (op.kind === "seal") {
      try { return { result: { kind: "sealed", envelope: await desk.seal(op.payment, op.seed) } }; }
      catch { throw new Error("Could not seal the payment."); }
    }
    if (Boolean(custody) !== Boolean(storage) || (!custody && op.kind !== "lookup" && op.kind !== "v2")) throw new Error("Open your wallet first.");
    let saved: Saved | undefined, pins: Pin[];
    try {
      if (custody && storage) saved = await restore(custody, storage);
      pins = saved ? (await desk.open(saved.book)).pins : [];
    } catch { throw new Error(damaged); }
    if (op.kind === "v2") {
      this.last = undefined;
      if (!this.living) throw new Error("No v2 reader is available.");
      return { result: await this.living.exchange(op.input, pins) };
    }
    const edges = saved?.edges ?? [];
    let dirty = !!storage && (storage.previous !== null || storage.legacy !== null);
    const finish = async (result: Response["result"]): Promise<Response> => {
      if (!custody || !dirty) return { result };
      try {
        const { book } = await desk.pins();
        return { result, write: await encryptBook(custody, { book, edges }) };
      } catch { throw new Error("Could not seal the contact list."); }
    };
    if (op.kind === "lookup") {
      this.last = undefined;
      const route = resolveZooko(op.text, pins, edges);
      switch (route.kind) {
        case "ScopedSecret": return finish({ kind: route.kind, depth: route.path.length });
        case "Direct": case "WebAttested": case "PhishingShadowRefusal": return finish(route);
        case "ScopedPublic":
          // These two direct slots already exist on certified Solana² records.
          // Never project an owner's endpoints onto a child mount or another slot.
          if (route.path.length !== 1 || route.owner.length === 64 || (route.slot !== "pay" && route.slot !== "sol")) return finish(route);
      }
      const name = route.kind === "ScopedPublic" ? route.owner : route.name;
      let found: Awaited<ReturnType<Read>>;
      try {
        if (!saved) await desk.open(undefined);
        found = await this.read(name);
      }
      catch { throw new Error("The directory lookup failed or disagrees with a saved contact. Check the network and contact."); }
      const via = route.kind === "ScopedPublic" ? "DirectoryName" : route.kind;
      const lookup = (of: Person | undefined | null) => finish({ kind: "Lookup", of, looks: desk.looks, names: desk.names });
      if (!found) {
        if (via !== "DirectoryName" || pins.some(p => p.name === name)) throw new Error("The saved identity is missing from this directory.");
        return lookup(found);
      }
      const { owner, changes, account, solana, payment, edge_label } = found;
      if (found.name !== name || found.warning || pins.some(p => p.name === name && p.owner !== owner)) return finish(refused("DirectoryName"));
      if ((route.kind === "EdgeName" || route.kind === "LocalPetname") && route.owner !== owner)
        return finish(refused(route.kind === "EdgeName" ? "EdgeName" : "DirectoryName"));
      const conflict = shadow(pins, "DirectoryName", name, owner) || (edge_label && shadow(pins, "EdgeName", edge_label, owner));
      if (conflict) return finish(conflict);
      // Only a verified record can populate the cache. A v1 record carries no edge.
      const index = edges.findIndex(e => e.name === name), old = edges[index];
      if (old && (old.principal_pin !== owner || !/^\d{1,20}$/.test(old.changes) || !/^\d{1,20}$/.test(changes) ||
          BigInt(old.changes) > BigInt(changes) ||
          (old.changes === changes && edge_label !== old.label))) return finish(refused("EdgeName"));
      if (route.kind === "EdgeName" && edge_label?.toLowerCase() !== old?.label.toLowerCase()) return finish(refused("EdgeName"));
      if (old && !edge_label) { edges.splice(index, 1); dirty = true; }
      if (edge_label && (!old || old.changes !== changes)) {
        edges.splice(index < 0 ? edges.length : index, old ? 1 : 0, { label: checkPetname(edge_label), name, principal_pin: owner, changes });
        dirty = true;
      }
      const pinned = found.petname !== null;
      dirty ||= pinned;
      this.last = { name, owner, changes };
      const slot = route.kind === "ScopedPublic" ? route.slot : undefined;
      return lookup({ name, owner, changes, via: pinned ? "LocalPetname" : via, ...(slot === "pay" || slot === "sol" ? { slot } : {}),
        account: slot ? null : account, payment: slot === "sol" ? null : payment,
        solana: slot === "pay" ? null : solana, petname: null, warning: null, saved: pinned });
    }
    if (op.kind === "save") {
      const { reviewed } = op;
      if (!this.last || reviewed.name !== this.last.name || reviewed.owner !== this.last.owner || reviewed.changes !== this.last.changes)
        throw new Error("Look up the contact again before saving.");
      this.last = undefined;
      const label = checkPetname(op.label);
      if (shadow(pins, "DirectoryName", label, reviewed.owner)) throw new Error("That looks like another saved contact.");
      try {
        if (!saved) await desk.open(undefined);
        pins = (await desk.pin(label)).pins;
      }
      catch { throw new Error("This contact or a similar name is already saved."); }
      dirty = true;
    } else if (op.kind === "remove") {
      this.last = undefined;
      const pin = pins.find(p => p.owner === op.owner);
      if (!pin) throw new Error("That contact has changed. Reload contacts.");
      try { pins = (await desk.unpin(pin.petname)).pins; }
      catch { throw new Error("Could not remove the saved contact."); }
      dirty = true;
    }
    return finish({ kind: "contacts", contacts: pins.map(({ name, owner }) => ({ name, owner })) });
  }
}
