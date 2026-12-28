// SPDX-License-Identifier: AGPL-3.0-or-later
// Worker side only. A Book is the opaque WASM snapshot and its digest. Never put
// decrypted records, pin labels, or exception text from the desk on the page port.
import type { Book, Found, Look, Names, Nobody, Pin } from "../../wallet-ext/src/names.ts";
import { type Asked, type CheckedReceipt, type Ended, type Shown, asked, childOf, frontAndPath, nameOf } from "../../wallet-ext/src/name-tree.ts";
import { openText, sealText } from "../../wallet-ext/src/vault.ts";
import { checkPetname, resolveZooko, shadow, type EdgeName, type PhishingShadowRefusal, type Route } from "./zooko_resolver.ts";

import { contactRoots, type ContactRoots } from "./naming_storage.ts";
import type { Exchange, ExchangeResult, LivingReader } from "./naming_v2.ts";

type Saved = { book: Book; edges: EdgeName[] };
/** `witness` is the sealed anchor of the last turn. The page keeps it apart from the wallet's database. */
export type StorageInput = { sealed: string | null; previous: string | null; witness: string | null };
export type Contact = Pick<Pin, "name" | "owner">;
type Reviewed = Pick<Found, "name" | "owner" | "changes">;
export type Person = Found & { saved: boolean; via: "LocalPetname" | "EdgeName" | "DirectoryName"; slot?: string };
export type Lookup =
  | { kind: "Lookup"; of: Person | null | undefined; looks: Look[]; names: number }
  /** A path that leads to nobody. `names` is the name and each segment. */
  | { kind: "Ended"; names: string[]; ended: Ended; receipt: Shown; looks: Look[] }
  | PhishingShadowRefusal
  | Extract<Route, { kind: "WebAttested" | "ScopedPublic" | "Direct" }>
  | { kind: "ScopedSecret"; depth: number };

/** A registered owner path can contain slashes and end in a slot label.
 * The editor knows its full key. A typed address still follows mounts. */
export type LookupTarget = string | { registered: string };

function lookupRoute(target: LookupTarget, pins: Pin[], edges: EdgeName[]) {
  if (typeof target === "string") return resolveZooko(target, pins, edges);
  const { child: owner, path } = childOf(target.registered);
  const what: Asked = { root: { owner, path }, path: [], slot: "" };
  return { kind: "walk" as const, what };
}

export type Operation =
  | { kind: "v2"; input: Exchange }
  | { kind: "contacts" }
  | { kind: "save"; label: string; reviewed: Reviewed }
  | { kind: "remove"; owner: string }
  | { kind: "lookup"; text: LookupTarget }
  /** A guest repeats a public receipt's exact query. Keep the owner's own path
   * apart from mounts, and keep a checked absence even for a bare handle. */
  | { kind: "walk"; what: Asked }
  | { kind: "check"; header: string; receipt: Uint8Array }
  /** Fetch what a look-up begins with. The answer is an empty list of contacts, whatever there is. */
  | { kind: "prepare" };
/** `seen` is the witness that the Cipherclerk worker holds in memory. It outlives a naming worker. */
export type Request = { op: Operation; storage?: StorageInput; seen?: string };
export type Response = { result: Lookup | ExchangeResult | { kind: "contacts"; contacts: Contact[] } | { kind: "receipt"; checked: CheckedReceipt }; migrated?: boolean; witness?: string };
export type Custody = { key: CryptoKey; scope: string };

const damaged = "Saved contacts could not be opened. Check the wallet and network before looking anyone up.";

type Anchor = { book_epoch: number; book_digest: string };
type Root = Anchor & { saved: Saved; sources: string[] };
const rollback = "ContactsRolledBack: the wallet's saved contacts are missing or older than the last ones it used. Nobody was looked up. If this browser cleared them, sign out and in again to start a new list.";

async function digest(value: unknown) {
  const bytes = await crypto.subtle.digest("SHA-256", new TextEncoder().encode(JSON.stringify(value)));
  return Array.from(new Uint8Array(bytes), b => b.toString(16).padStart(2, "0")).join("");
}

// The epoch is authenticated both in the envelope's associated data and
// inside the worker's root. Keep the book, edge cache and anchor atomic.
//
// Three floors stop an older or missing root: this worker's memory, the witness
// in the Cipherclerk worker's memory, and the sealed witness in localStorage.
// The witness is written after the root, so a crash leaves it behind and never
// ahead. A script of this origin that clears or restores both stores and then
// restarts the wallet is not detected. That needs a checkpoint off this browser.
async function sealRoot({ key, scope }: Custody, root: Root) {
  const { saved, ...anchor } = root;
  if (!Number.isSafeInteger(anchor.book_epoch) || anchor.book_epoch < 1) throw new Error(damaged);
  const head = await sealText(key, "names/anchor/v3/" + scope, JSON.stringify(anchor));
  const body = await sealText(key, "names/book/v3/" + scope + "/" + anchor.book_epoch, JSON.stringify(saved));
  return JSON.stringify([head, body]);
}

async function openRoot({ key, scope }: Custody, value: string): Promise<Root> {
  const [head, body] = JSON.parse(value);
  const anchor: Omit<Root, "saved"> = JSON.parse(await openText(key, "names/anchor/v3/" + scope, head));
  const epoch = anchor.book_epoch;
  if (!Number.isSafeInteger(epoch) || epoch < 1 || !Array.isArray(anchor.sources)) throw new Error(damaged);
  const saved: Saved = JSON.parse(await openText(key, "names/book/v3/" + scope + "/" + epoch, body));
  if (!saved.book?.snapshot || !Array.isArray(saved.edges) || anchor.book_digest !== await digest(saved)) throw new Error(damaged);
  return { ...anchor, saved };
}

const witnessOf = (scope: string) => "names/witness/v3/" + scope;

async function openWitness({ key, scope }: Custody, value: string): Promise<Anchor> {
  const { book_epoch, book_digest }: Anchor = JSON.parse(await openText(key, witnessOf(scope), JSON.parse(value)));
  if (!Number.isSafeInteger(book_epoch) || book_epoch < 1 || typeof book_digest !== "string") throw new Error(damaged);
  return { book_epoch, book_digest };
}

const same = (a: Anchor | undefined, b: Anchor) => a?.book_epoch === b.book_epoch && a.book_digest === b.book_digest;
const reaches = (root: Anchor | undefined, floor: Anchor) => root !== undefined && (root.book_epoch > floor.book_epoch || same(root, floor));

async function sources(input: StorageInput) {
  const values = [input.sealed, input.previous];
  return Promise.all(values.flatMap((value, i) => value === null ? [] : [digest([i, value])]));
}

async function decryptBook({ key, scope }: Custody, value: string): Promise<Saved> {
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
  if (input.previous !== null) {
    const parsed = JSON.parse(input.previous);
    if (typeof parsed?.ciphertext !== "string" || typeof parsed.iv !== "string") throw new Error(damaged);
    const old = JSON.parse(await openText(custody.key, "people", parsed));
    const book: Book = old?.book ?? old;
    if (typeof book?.snapshot !== "string" || !book.snapshot || typeof book.digest !== "string" || !/^[a-f0-9]{64}$/.test(book.digest))
      throw new Error(damaged);
    if (saved && (saved.book.snapshot !== book.snapshot || saved.book.digest !== book.digest)) throw new Error(damaged);
    saved ??= { book, edges: [] };
  }
  return saved;
}

type Read = (name: string) => Promise<(Found & { edge_label?: string | null }) | null | undefined>;
type Walk = (what: Asked) => Promise<Found | Nobody>;
type Desk = Pick<Names, "open" | "pin" | "pins" | "unpin" | "check" | "looks" | "names">;
const allowed = (label: string) => { try { return checkPetname(label) === label; } catch { return false; } };
const refused = (source: PhishingShadowRefusal["source"]): PhishingShadowRefusal =>
  ({ kind: "PhishingShadowRefusal", source, match: "principal" });

/** Serial dispatch is essential. WASM pins the last verified record and advances its
 * sequence on lookup. Reopen persisted state before each turn, including after a failed write. */
export class NamingBook {
  private last: Reviewed | undefined;
  private readonly desk: Desk;
  private readonly read: Read;
  private readonly custody: Custody | undefined;

  private anchor: Anchor | undefined;
  private readonly roots: ContactRoots;
  private readonly living: LivingReader | undefined;
  private readonly walk: Walk | undefined;
  private readonly prepare: (() => Promise<void>) | undefined;

  constructor(desk: Desk, read: Read, custody?: Custody, living?: LivingReader, roots: ContactRoots = contactRoots, walk?: Walk, prepare?: () => Promise<void>) {
    this.walk = walk;
    this.prepare = prepare;
    this.roots = roots;
    this.living = living;
    this.desk = desk;
    this.read = read;
    this.custody = custody;
  }

  async handle({ op, storage, seen }: Request): Promise<Response> {
    const { desk, custody } = this;
    if (op.kind === "check") return { result: { kind: "receipt", checked: await desk.check(op.header, op.receipt) } };
    if (op.kind === "prepare") { await this.prepare?.(); return { result: { kind: "contacts", contacts: [] } }; }
    if (op.kind === "walk" && custody) throw new Error("Use a separate directory reader.");
    if (Boolean(custody) !== Boolean(storage) || (!custody && op.kind !== "lookup" && op.kind !== "walk" && op.kind !== "v2")) throw new Error("Open your wallet first.");
    let saved: Saved | undefined, pins: Pin[], prior: string | undefined, root: Root | undefined;
    let imports: string[] = [], witness: Anchor | undefined;
    try {
      if (custody && storage) {
        prior = await this.roots.read(custody.scope);
        if (prior !== undefined) root = await openRoot(custody, prior);
        if (storage.witness !== null) witness = await openWitness(custody, storage.witness);
        for (const floor of [this.anchor, witness, seen === undefined ? undefined : await openWitness(custody, seen)])
          if (floor && !reaches(root, floor)) throw new Error(rollback);
        if (root) {
          if (this.anchor?.book_epoch !== root.book_epoch) this.last = undefined;
          this.anchor = { book_epoch: root.book_epoch, book_digest: root.book_digest };
        }
        imports = await sources(storage);
        // A crash during cleanup can leave some of the exact original inputs.
        // Never reopen them or replace an initialized root.
        if (root && imports.some(source => !root!.sources.includes(source))) throw new Error(rollback);
        saved = root ? root.saved : await restore(custody, storage);
        // A wallet that never kept anybody has no book to open: every page with an account asks, and the module that reads books is megabytes.
        // The floors above have refused a book that is gone. The first turn that needs the module makes the first root.
        if (op.kind === "contacts" && !root && !saved) return { result: { kind: "contacts", contacts: [] } };
      }
      pins = custody ? (await desk.open(saved?.book)).pins : [];
    } catch (error) {
      this.last = undefined;
      throw new Error(error instanceof Error && error.message === rollback ? rollback : damaged);
    }
    // Older books can hold labels that `checkPetname` now refuses. No query selects
    // such a label, for `parseNameLocator` applies the same rule. Keep the pin: its
    // owner still vetoes. A cached edge is only a hint, so drop it.
    const edges = (saved?.edges ?? []).filter(e => allowed(e.label));
    let dirty = !root || edges.length !== root.saved.edges.length;
    const finish = async (result: Response["result"]): Promise<Response> => {
      if (!custody) return { result };
      try {
        let next = prior, anchor = root;
        if (dirty) {
          const { book } = await desk.pins();
          const saved = { book, edges };
          anchor = { book_epoch: (root?.book_epoch ?? 0) + 1, book_digest: await digest(saved), saved,
            sources: root?.sources ?? imports };
          next = await sealRoot(custody, anchor);
        }
        if (!anchor || next === undefined) throw new Error(damaged);
        const kept = same(witness, anchor) ? storage!.witness! : JSON.stringify(await sealText(custody.key, witnessOf(custody.scope),
          JSON.stringify({ book_epoch: anchor.book_epoch, book_digest: anchor.book_digest } satisfies Anchor)));
        // Recheck even on a read-only turn, before returning any endpoint.
        await this.roots.commit(custody.scope, prior, next);
        this.anchor = { book_epoch: anchor.book_epoch, book_digest: anchor.book_digest };
        return { result, migrated: imports.length > 0, witness: kept };
      } catch {
        this.last = undefined;
        throw new Error("Could not commit the contact list. Reload contacts.");
      }
    };
    if (op.kind === "v2") {
      this.last = undefined;
      if (!this.living) throw new Error("No v2 reader is available.");
      return finish(await this.living.exchange(op.input, pins));
    }
    if (op.kind === "lookup" || op.kind === "walk") {
      this.last = undefined;
      const route = op.kind === "walk" ? op : lookupRoute(op.text, pins, edges);
      switch (route.kind) {
        case "ScopedSecret": return finish({ kind: route.kind, depth: route.path.length });
        case "Direct": case "WebAttested": case "PhishingShadowRefusal": return finish(route);
        case "walk": case "ScopedPublic":
          if (!this.walk) throw new Error("No reader of the directory is available.");
          {
            const what = route.kind === "walk" ? route.what : asked(route.owner, route.path), names = frontAndPath(what);
            if (!custody) await desk.open(undefined);
            // The sentence that a path ends with is the answer. An error is of the node or its directory.
            const got = await this.walk(what).catch(() => { throw new Error("The directory lookup failed. Check the network and try again."); });
            if ("ended" in got) return finish({ kind: "Ended", names, ended: got.ended, receipt: got.receipt, looks: desk.looks });
            // Whoever is at the front decides all that follows. So a saved contact holds for the front of a path as for the name by itself, and for its end.
            const name = nameOf(what), front = names[0]!, root = got.root;
            if (root === undefined || got.warning) return finish(refused("DirectoryName"));
            const conflict = shadow(pins, "DirectoryName", front, root) || shadow(pins, "DirectoryName", name, got.owner);
            if (conflict) return finish(conflict);
            return finish({ kind: "Lookup", looks: desk.looks, names: desk.names,
              of: { ...got, name, via: "DirectoryName", saved: false, warning: null, petname: null, ...(what.slot ? { slot: what.slot } : {}) } });
          }
      }
      const name = route.name;
      let found: Awaited<ReturnType<Read>>;
      try {
        if (!custody) await desk.open(undefined);
        found = await this.read(name);
      }
      catch { throw new Error("The directory lookup failed or disagrees with a saved contact. Check the network and contact."); }
      const via = route.kind;
      const lookup = (of: Person | undefined | null) => finish({ kind: "Lookup", of, looks: desk.looks, names: desk.names });
      if (!found) {
        if (via !== "DirectoryName" || pins.some(p => p.name === name)) throw new Error("The saved identity is missing from this directory.");
        return lookup(found);
      }
      const { owner, changes, account, solana, payment, edge_label } = found;
      if (found.name !== name || found.warning || pins.some(p => p.name === name && p.owner !== owner)) return finish(refused("DirectoryName"));
      if ((route.kind === "EdgeName" || route.kind === "LocalPetname") && route.owner !== owner)
        return finish(refused(route.kind === "EdgeName" ? "EdgeName" : "DirectoryName"));
      if (edge_label != null && !allowed(edge_label)) return finish(refused("EdgeName"));
      const conflict = shadow(pins, "DirectoryName", name, owner) || (edge_label && shadow(pins, "EdgeName", edge_label, owner));
      if (conflict) return finish(conflict);
      // Only a verified record can populate the cache.
      const index = edges.findIndex(e => e.name === name), old = edges[index];
      if (old && (old.principal_pin !== owner || !/^\d{1,20}$/.test(old.changes) || !/^\d{1,20}$/.test(changes) ||
          BigInt(old.changes) > BigInt(changes) ||
          (old.changes === changes && edge_label !== old.label))) return finish(refused("EdgeName"));
      if (route.kind === "EdgeName" && edge_label?.toLowerCase() !== old?.label.toLowerCase()) return finish(refused("EdgeName"));
      if (old && !edge_label) { edges.splice(index, 1); dirty = true; }
      if (edge_label && (!old || old.changes !== changes)) {
        edges.splice(index < 0 ? edges.length : index, old ? 1 : 0, { label: edge_label, name, principal_pin: owner, changes });
        dirty = true;
      }
      const pinned = found.petname !== null;
      dirty ||= pinned;
      this.last = { name, owner, changes };
      const { place, end, receipt } = found;
      return lookup({ name, owner, changes, via: pinned ? "LocalPetname" : via, account, payment, solana, petname: null, warning: null, saved: pinned,
        ...(place ? { place } : {}), ...(end !== undefined ? { end } : {}), ...(receipt ? { receipt } : {}) });
    }
    if (op.kind === "save") {
      const { reviewed } = op;
      if (!this.last || reviewed.name !== this.last.name || reviewed.owner !== this.last.owner || reviewed.changes !== this.last.changes)
        throw new Error("Look up the contact again before saving.");
      this.last = undefined;
      const label = checkPetname(op.label);
      if (shadow(pins, "DirectoryName", label, reviewed.owner)) throw new Error("That looks like another saved contact.");
      try {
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
