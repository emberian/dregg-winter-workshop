// SPDX-License-Identifier: AGPL-3.0-or-later
// Names on a ledger, for whoever looks one up (`names-wasm`). The module gets the state of the directory's account, which the wallet's module has checked under a certified header, and every
// answer of the node is checked against it. What the node learns is that somebody looked, and not for whom: the committee evaluates a blinded name, and the record is read here, from all of them.
import type { Core } from "./core.ts";
import type { Answer } from "./module.ts";
export interface NamesDesk {
  call<T>(request: string | Record<string, unknown>, blob?: Uint8Array): Answer<T> | Promise<Answer<T>>;
}
import { framedShare } from "./name-registration.ts";
import { Changed, type Node, type NodeNames, Unanswered } from "./node.ts";
import type { Network } from "./wallet.ts";
import { concat, hex, unhex } from "./wire.ts";
import { type Asked, type CheckedReceipt, type Ended, type Place, type Shown, type Slot, type Walked, asked, frontAndPath, nameOf, why } from "./name-tree.ts";

/** What a name says. `petname` is what the user calls them; `warning` says why they should not go by what they saved. */
export type Found = { name: string; account: string | null; solana: string | null; payment: string | null; owner: string; changes: string; petname: string | null; warning: string | null; edge_label?: string | null;
  /** The record that a path led to, the slot that was asked for, and the receipt of the look-up. */
  place?: Place; end?: Slot | null; receipt?: Shown; root?: string };
/** A path that ends before its last segment. */
export type Nobody = { ended: Ended; receipt: Shown };
export type Pin = { petname: string; name: string | null; owner: string };
export type Book = { digest: string; snapshot: string };

const random = () => hex(crypto.getRandomValues(new Uint8Array(32)));
const V2_EVAL = "/names/v2/blind-eval";

// A hiding proof's wire length varies. Keep both directions fixed all the
// way to the seat. Byte 51 reserves bit zero for the gateway's hop.
const LOOKUP_BYTES = 512 * 1024, ANSWER_BYTES = 400 * 1024;
function lookupRequest(committee: Uint8Array, seat: number, request: Uint8Array): Uint8Array {
  if (committee.length !== 50 || !request.length || request.length > LOOKUP_BYTES - 4) throw new Error("Invalid lookup request.");
  const out = new Uint8Array(52 + LOOKUP_BYTES);
  out.set(committee);
  out[50] = seat;
  out[51] = 2;
  new DataView(out.buffer).setUint32(52, request.length, true);
  out.set(request, 56);
  return out;
}

function lookupAnswer(frame: Uint8Array): Uint8Array {
  if (frame.length !== ANSWER_BYTES) throw new Error("Invalid lookup answer size.");
  const n = new DataView(frame.buffer, frame.byteOffset, 4).getUint32(0, true);
  if (!n || n > ANSWER_BYTES - 4 || frame.subarray(4 + n).some(b => b !== 0)) throw new Error("Invalid lookup answer padding.");
  return frame.subarray(4, 4 + n);
}

type V2Terms = { committee: string; total: number; threshold: number };
async function sha256Hex(bytes: Uint8Array): Promise<string> {
  return hex(new Uint8Array(await crypto.subtle.digest("SHA-256", bytes as BufferSource)));
}

/** Enumerate `k`-seat quorums of `0..n` in lexicographic order, capped so large committees remain bounded. */
function quorumsOf(n: number, k: number, cap = 32): number[][] {
  const out: number[][] = [];
  const cur: number[] = [];
  const walk = (start: number) => {
    if (out.length >= cap) return;
    if (cur.length === k) { out.push(cur.slice()); return; }
    for (let i = start; i <= n - (k - cur.length); ++i) {
      cur.push(i);
      walk(i + 1);
      cur.pop();
    }
  };
  if (k >= 1 && k <= n) walk(0);
  return out;
}

/** What the node was asked while a name was looked up: a request, and the bytes each way. */
export type Look = { what: string; up: number; down: number };

/** The names of one ledger. */
export class Names {
  readonly #load: () => Promise<NamesDesk>;
  #module: Promise<NamesDesk> | undefined;
  #turn: Promise<unknown> = Promise.resolve();
  /** All that the node was asked for the last look-up, and how many names the directory has. */
  looks: Look[] = [];
  names = 0;
  /** The snapshot that was read last. Its pin is its digest. */
  #snapshot: { pin: string; bytes: Uint8Array } | undefined;
  constructor(load: () => Promise<NamesDesk>) { this.#load = load; }

  #names(): Promise<NamesDesk> { return this.#module ??= this.#load().catch(e => { this.#module = undefined; throw e; }); }

  async #octets(node: Node, what: string, body?: Uint8Array): Promise<Uint8Array> {
    const got = await node.octets(what, body);
    this.looks.push({ what: (body ? "POST " : "GET ") + what, up: body?.length ?? 0, down: got.length });
    return got;
  }

  /** Check the state of the directory's account against the pinned anchor, and what it opens to. False where the node says that no batch is certified yet. */
  async #verifyAccountRoot(m: NamesDesk, core: Core, at: NodeNames, n: Network): Promise<boolean> {
    const a = at.account;
    if (a === null) return false;
    const opening = a.escape.self ?? a.escape.signer ?? a.escape.one_time ?? a.escape.owner;
    if (!opening) throw new Error("The node does not open the directory's account.");
    const shown = core.call<{ commitment: string | null }>({ verifyAccount: { anchor: n.anchor, account: { address: at.key_hex, opening, held: null } } }, unhex(a.package_hex));
    const state = shown.commitment?.slice(0, 64) ?? "";
    await m.call({ root: { account: at.key_hex, state, instance: n.instance, boundFrame: at.boundFrame } });
    return true;
  }

  /** Fetch what every look-up begins with, whatever the name: the module and the directory as it is now. For a page where a name is being written. */
  prepare(node: Node): Promise<void> {
    const run = this.#turn.then(async () => {
      const [view] = await Promise.all([node.nameParams(), this.#names()]), pin = view.v2?.snapshot;
      if (!pin || this.#snapshot?.pin === pin) return;
      const bytes = await node.octets("/names/v2/snapshot");
      // One of another moment is no use, and the look-up fetches its own.
      if (await sha256Hex(bytes) === pin) this.#snapshot = { pin, bytes };
    });
    this.#turn = run.catch(() => {});
    return run;
  }

  /** Look `name` up. `null`: nobody has it, as the gap between its neighbours shows. `undefined`: the node says that no name was registered yet. One look-up at a time. */
  find(name: string, core: Core, node: Node, n: Network): Promise<Found | null | undefined> {
    if (name.includes("/")) {
      const [front, ...path] = name.split("/"), what = asked(front!, path);
      return this.walk(what, core, node, n).then(got => {
        if ("ended" in got) throw new Error(why(frontAndPath(what), got.ended));
        return got;
      });
    }
    const run = this.#turn.then(() => this.#find(name, core, node, n));
    this.#turn = run.catch(() => {});
    return run;
  }
  /** Go down a path of names. Each record on it is read from the snapshot of the directory, which has all of them sealed and is checked under the certified account: the node is
   * told of none, nor how many there are. For the key of a handle the directory's committee is asked, blindly. */
  walk(what: Asked, core: Core, node: Node, n: Network): Promise<Found | Nobody> {
    const run = this.#turn.then(async () => {
      const m = await this.#names();
      for (let tries = 1; ; tries++) {
        this.looks = [];
        try {
          const got = await this.#ask(m, core, node, n, what);
          if (!got) throw new Error("This network has no certified directory.");
          return got;
        } catch (e) { if (tries === 3 || !(e instanceof Changed)) throw e; }
      }
    });
    this.#turn = run.catch(() => {});
    return run;
  }

  async #find(name: string, core: Core, node: Node, n: Network): Promise<Found | null | undefined> {
    const m = await this.#names();
    // The directory may change between two answers. Then all begins again.
    for (let tries = 1; ; tries++) {
      this.looks = [];
      try { return this.#one(await this.#ask(m, core, node, n, name)); }
      catch (e) { if (tries === 3 || !(e instanceof Changed)) throw e; }
    }
  }

  /** Of one handle: nobody has it. */
  #one(got: Found | Nobody | undefined): Found | null | undefined {
    if (!got || !("ended" in got)) return got;
    if (got.ended.why === "absent") return null;
    throw new Error(got.ended.why === "lapsed" ? "The lease of this name is over." : "The record of this name does not read.");
  }

  /** Authenticate `/names/v2/params` against the certified account opening,
   *  verify `/names/v2/snapshot` (`DRGACT05`) against the pinned SHA-256 and certified account commitment,
   *  run a 1-round blind TOPRF evaluation across `threshold` seats, and read the record in the snapshot, which has every
   *  one of them sealed. A private query for it (`POST /names/v2/ask/<snapshot>`) told nothing more and took 16 of 27 s. */
  async #ask(m: NamesDesk, core: Core, node: Node, n: Network, what: Asked | string): Promise<Found | Nobody | undefined> {
    // The params endpoint includes the full GetNames opening. Read it anew
    // for every attempt, including after a snapshot change.
    this.names = 0;
    let view: Awaited<ReturnType<Node["nameParams"]>>;
    try { view = await node.nameParams(); }
    catch (error) {
      if (error instanceof Unanswered) throw error;
      // A node without the service may still report setup status. This
      // diagnostic can never establish a name, absence or an owner.
      const at = await node.names();
      this.looks.push({ what: "GET /names", up: 0, down: JSON.stringify(at).length });
      if (!at.account || !at.v2) return undefined;
      throw error;
    }
    this.looks.push({ what: "GET /names/v2/params", up: 0, down: JSON.stringify(view).length });
    if (!await this.#verifyAccountRoot(m, core, view, n) || !view.v2 || !view.account) throw new Error("This network has no certified directory.");
    if (typeof view.params !== "string" || view.params.length > 16 << 20) throw new Error("Invalid committee parameters.");
    const params = unhex(view.params);
    const verifyTerms = async () => (await m.call<V2Terms>(
      { v2: { terms: { v2: view.v2, boundFrame: view.boundFrame } } },
      params,
    )).ok;
    const quote = await verifyTerms();
    if (view.seats.length !== quote.total || view.seats.some((s, i) => s.id !== i || s.path !== V2_EVAL)) {
      throw new Error("Invalid directory seat routes.");
    }
    const snapPin = view.v2.snapshot;
    if (!/^[0-9a-f]{64}$/.test(snapPin)) throw new Error("Invalid directory snapshot pin.");
    this.names = Number(view.v2.count ?? 0);
    if (this.#snapshot?.pin !== snapPin) {
      const bytes = await this.#octets(node, "/names/v2/snapshot");
      if (await sha256Hex(bytes) !== snapPin) throw new Changed("The directory snapshot changed.");
      this.#snapshot = { pin: snapPin, bytes };
    }
    const snapshot = this.#snapshot.bytes;

    const { root, path, slot } = typeof what === "string" ? { root: { handle: what }, path: [] as string[], slot: "" } : what, full = typeof what === "string" ? what : nameOf(what);
    const a = view.account, opening = a.escape.self ?? a.escape.signer ?? a.escape.one_time ?? a.escape.owner;
    // Every record is in the snapshot, sealed. So the way down is not asked for, and what it was goes into a receipt.
    const down = async (): Promise<Found | Nobody> => {
      const { ok, blob } = await m.call<Walked>({ v2: { walk: { path, slot, batch: String(a.seq), opening: opening!.slice(2) } } }), receipt: Shown = { batch: String(a.seq), bytes: blob };
      if (ok.ended) return { ended: ok.ended, receipt };
      const { place, end } = ok, is = (name: string) => !slot || slot === name;
      return { name: full, account: is("account") ? place.account : null, solana: is("sol") ? place.solana : null, payment: is("pay") ? place.payment : null, owner: place.owner, changes: place.sequence, petname: ok.petname ?? null, warning: ok.warning ?? null, ...(ok.edgeLabel != null ? { edge_label: ok.edgeLabel } : {}), place, end, receipt, root: ok.root };
    };
    if ("owner" in root) {
      try {
        await m.call({ v2: { begin: { instance: n.instance, locator: { kind: "ScopedPublic", owner: root.owner, path: root.path }, random: random(), pin: snapPin } } }, snapshot);
        return await down();
      } finally { try { await m.call({ v2: "cancel" }); } catch { /* ignore cleanup failure */ } }
    }
    // The key of a handle is what the committee made of it before, for as long as that is the committee.
    const named = { instance: n.instance, locator: { kind: "GlobalHandle", handle: root.handle }, pin: snapPin };
    if ((await m.call<{ step: string }>({ v2: { recall: { ...named, random: random() } } }, snapshot)).ok.step === "ready") {
      try { return await down(); } finally { try { await m.call({ v2: "cancel" }); } catch { /* ignore cleanup failure */ } }
    }
    const committeePin = unhex(quote.committee), excluded = new Set<number>();
    const quorums = quorumsOf(quote.total, quote.threshold);
    try {
      let unblinded = false, tried = 0;
      for (const seats of quorums) {
        if (seats.some(id => excluded.has(id))) continue;
        if (tried++ > 0) await verifyTerms();
        const mask = seats.reduce((acc, i) => acc | (1 << i), 0);
        const owner = (await m.call({ v2: { ticket: { random: random(), seats } } })).blob;
        const grant = await this.#octets(node, "/names/v2/ticket", concat([committeePin, Uint8Array.of(mask & 0xff, (mask >> 8) & 0xff), owner]));
        const request = (await m.call(
          { v2: { begin: { ...named, random: random(), grant: hex(grant) } } },
          snapshot,
        )).blob;
        const responses = await Promise.all(seats.map(async id => {
          try {
            const r = lookupAnswer(await this.#octets(node, V2_EVAL, lookupRequest(committeePin, id, request)));
            if (!framedShare(r, id)) throw new Error();
            return r;
          } catch {
            excluded.add(id);
            return new Uint8Array();
          }
        }));
        if (!responses.some(x => !x.length)) {
          try {
            const reply = (await m.call<{ step: string; seat?: number }>({ v2: "unblind" }, concat(responses))).ok;
            if (reply.step === "ready") { unblinded = true; break; }
            if (reply.step === "retry" && typeof reply.seat === "number") excluded.add(reply.seat);
          } catch {
            // A lying seat returned a well-framed corrupt share; advance to the next quorum
            // rather than falsely banning an honest seat in this quorum.
          }
        }
        try { await m.call({ v2: "cancel" }); } catch { /* reset reader state before next seat quorum */ }
      }
      if (!unblinded) throw new Error("Directory seats were busy or unavailable.");

      return await down();
    } finally {
      try { await m.call({ v2: "cancel" }); } catch { /* ignore cleanup failure */ }
    }
  }

  /** What a receipt shows under a batch's header, which the caller has checked. */
  async check(header: string, receipt: Uint8Array): Promise<CheckedReceipt> { return (await (await this.#names()).call<CheckedReceipt>({ v2: { check: { header } } }, receipt)).ok; }

  // --- What the user calls people ---

  async #book(ask: Record<string, unknown> | string, blob?: Uint8Array): Promise<{ pins: Pin[]; book: Book }> {
    const r = await (await this.#names()).call<{ pins: Pin[]; digest: string }>(ask, blob);
    return { pins: r.ok.pins, book: { digest: r.ok.digest, snapshot: hex(r.blob) } };
  }
  open(b: Book | undefined) { return this.#book({ book: { digest: b?.digest ?? null } }, b ? unhex(b.snapshot) : undefined); }
  /** Save whoever was found last as `petname`; `again` where the user has made sure that the name's new owner is who they mean. */
  pin(petname: string, again = false) { return this.#book(again ? { repin: { petname } } : { pin: { petname } }); }
  unpin(petname: string) { return this.#book({ unpin: { petname } }); }
  /** The book as it is: a look-up moves what the user has seen of a name forward. */
  pins() { return this.#book("pins"); }
}
