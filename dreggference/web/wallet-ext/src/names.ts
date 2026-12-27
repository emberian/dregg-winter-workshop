// SPDX-License-Identifier: AGPL-3.0-or-later
// Names on a ledger, for whoever looks one up (`names-wasm`). The module gets the directory's root from an account that the wallet's module has checked under a
// certified header, and every answer of the node is checked against it. What the node learns is that somebody looked, and not for whom: either this reads the
// whole directory, or it asks for two rows under a key of its own, and which of the two goes by the directory's size alone.
import type { Core } from "./core.ts";
import type { Answer } from "./module.ts";
export interface NamesDesk {
  call<T>(request: string | Record<string, unknown>, blob?: Uint8Array): Answer<T> | Promise<Answer<T>>;
}
import { Changed, type Node, type NodeNames } from "./node.ts";
import type { Network } from "./wallet.ts";
import { concat, hex, unhex } from "./wire.ts";

/** What a name says. `petname` is what the user calls them; `warning` says why they should not go by what they saved. */
export type Found = { name: string; account: string | null; solana: string | null; payment: string | null; owner: string; changes: string; petname: string | null; warning: string | null; edge_label?: string | null };
export type Pin = { petname: string; name: string | null; owner: string };
export type Book = { digest: string; snapshot: string };

const random = () => hex(crypto.getRandomValues(new Uint8Array(32)));
const V2_EVAL = "/names/v2/blind-eval";
const ZERO_COMMITTEE = "00".repeat(50);

type V2Terms = { committee: string; total: number; threshold: number };
type V2Opened =
  | { step: "absent" }
  | { step: "opened"; pinned: boolean; principal: string; sequence: string; account?: string | null; solana?: string | null; payment?: string | null; edgeLabel?: string | null };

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
  /** What this reader's key goes by at the node, for the root it was left under. */
  #reader: { root: string; id: Uint8Array } | undefined;
  /** The node has given this reader a row that does not check. It is asked nothing more in private: what it sees of a reader who comes back would tell it of the name. */
  #wary = false;
  #turn: Promise<unknown> = Promise.resolve();
  /** All that the node was asked for the last look-up, and how many names the directory has. */
  looks: Look[] = [];
  names = 0;
  constructor(load: () => Promise<NamesDesk>) { this.#load = load; }

  #names(): Promise<NamesDesk> { return this.#module ??= this.#load().catch(e => { this.#module = undefined; throw e; }); }

  async #octets(node: Node, what: string, body?: Uint8Array): Promise<Uint8Array> {
    const got = await node.octets(what, body);
    this.looks.push({ what: (body ? "POST " : "GET ") + what, up: body?.length ?? 0, down: got.length });
    return got;
  }

  /** Verify a certified `/names` or `/names/v2/params` account opening against the pinned ledger anchor. */
  async #verifyAccountRoot(m: NamesDesk, core: Core, at: NodeNames, n: Network): Promise<{ root: string; state: string; at: NodeNames } | null> {
    const a = at.account;
    if (a === null) return null;
    const opening = a.escape.self ?? a.escape.signer ?? a.escape.one_time ?? a.escape.owner;
    if (!opening) throw new Error("The node does not open the directory's account.");
    const shown = core.call<{ commitment: string | null }>({ verifyAccount: { anchor: n.anchor, account: { address: at.key_hex, opening, held: null } } }, unhex(a.package_hex));
    const state = shown.commitment?.slice(0, 64) ?? "";
    const boundFrame = (at as { boundFrame?: unknown }).boundFrame;
    const { root } = (await m.call<{ root: string }>({ root: { root: at.root_hex, lettersChain: at.letters_chain_hex, letters: String(at.letters), studio: at.studio_hex, doors: at.doors_hex, account: at.key_hex, state, instance: n.instance, ...(boundFrame !== undefined ? { boundFrame } : {}) } })).ok;
    return { root, state, at };
  }

  /** The directory as the last certified batch left it: `null` where the node says that nobody has a name yet, which nothing proves. */
  async #root(m: NamesDesk, core: Core, node: Node, n: Network): Promise<{ root: string; at: NodeNames } | null> {
    const at = await node.names();
    this.looks.push({ what: "GET /names", up: 0, down: JSON.stringify(at).length });
    this.names = at.v2?.count ? Number(at.v2.count) : at.names;
    return this.#verifyAccountRoot(m, core, at, n);
  }

  /** Look `name` up. `null`: nobody has it, as the gap between its neighbours shows. `undefined`: the node says that no name was registered yet. One look-up at a time. */
  find(name: string, core: Core, node: Node, n: Network): Promise<Found | null | undefined> {
    const run = this.#turn.then(() => this.#find(name, core, node, n));
    this.#turn = run.catch(() => {});
    return run;
  }
  async #find(name: string, core: Core, node: Node, n: Network): Promise<Found | null | undefined> {
    const m = await this.#names();
    this.looks = [];
    // The directory may change between two answers. Then all begins again.
    for (let tries = 1; ; tries++) {
      try {
        const now = await this.#root(m, core, node, n);
        if (!now) return undefined;
        const hasBoundFrame = (now.at as { boundFrame?: unknown }).boundFrame !== undefined;
        if (hasBoundFrame) {
          // On a bound-key directory account, legacy v1 `root_hex` is NOT committed in
          // `Frame::commitment()`. Never trust node-reported `v2.count` or `names`, and
          // never fall back to `/names/whole` or `/names/ask`.
          return await this.#findV2(m, core, node, n, name, true);
        }
        const v2 = now.at.v2;
        if (v2 && v2.toprfKeyCommit && v2.toprfKeyCommit !== ZERO_COMMITTEE) {
          const v2Count = Number(v2.count ?? 0);
          if (v2Count > 0) {
            const foundV2 = await this.#findV2(m, core, node, n, name, false);
            if (foundV2 || now.at.names === 0) return foundV2;
          } else if (now.at.names === 0) {
            return undefined;
          }
        }
        if (!now.at.private || this.#wary) {
          await m.call("whole", await this.#octets(node, "/names/whole"));
          return (await m.call<Found | null>({ find: { name } })).ok;
        }
        return await this.#ask(m, node, now.root, name);
      } catch (e) {
        // The node may only have let go of this reader's key, or the v2 snapshot moved.
        this.#reader = undefined;
        if (tries === 3 || !(e instanceof Changed || this.#wary)) throw e;
      }
    }
  }

  /** Trustless directory v2 lookup: authenticate `/names/v2/params` against the certified account opening,
   *  verify `/names/v2/snapshot` (`DRGACT05`) against the pinned SHA-256 and certified account commitment,
   *  run a 1-round blind TOPRF evaluation across `threshold` seats, and execute a stateless 3-table vPIR
   *  query at `POST /names/v2/ask/<snapshot>`. */
  async #findV2(m: NamesDesk, core: Core, node: Node, n: Network, name: string, requireBound: boolean): Promise<Found | null> {
    const view = await node.nameParams();
    this.looks.push({ what: "GET /names/v2/params", up: 0, down: JSON.stringify(view).length });
    if (!view.account || !view.v2) throw new Error("This network has no certified directory.");
    const boundFrame = (view as { boundFrame?: unknown }).boundFrame;
    if (requireBound && boundFrame === undefined) throw new Error("Missing certified bound directory frame.");
    const verified = await this.#verifyAccountRoot(m, core, view, n);
    if (!verified) throw new Error("This network has no certified directory.");
    if (typeof view.params !== "string" || view.params.length > 16 << 20) throw new Error("Invalid committee parameters.");
    const params = unhex(view.params);
    const verifyTerms = async () => (await m.call<V2Terms>(
      { v2: { terms: { instance: n.instance, lettersChain: view.letters_chain_hex, v2: view.v2, ...(boundFrame !== undefined ? { boundFrame, state: verified.state } : {}) } } },
      params,
    )).ok;
    const quote = await verifyTerms();
    if (view.seats.length !== quote.total || view.seats.some((s, i) => s.id !== i || s.path !== V2_EVAL)) {
      throw new Error("Invalid directory seat routes.");
    }
    const snapPin = view.v2.snapshot;
    if (!/^[0-9a-f]{64}$/.test(snapPin)) throw new Error("Invalid directory snapshot pin.");
    this.names = Number(view.v2.count ?? 0);
    const snapshot = await this.#octets(node, "/names/v2/snapshot");
    if (await sha256Hex(snapshot) !== snapPin) throw new Changed("The directory snapshot changed.");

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
          { v2: { begin: { instance: n.instance, locator: { kind: "GlobalHandle", handle: name }, random: random(), pin: snapPin, grant: hex(grant) } } },
          snapshot,
        )).blob;
        const responses = await Promise.all(seats.map(async id => {
          try {
            const r = await this.#octets(node, V2_EVAL, concat([committeePin, Uint8Array.of(id, 0), request]));
            if (r.length !== 10 + 8 * 256 + 256 + 25 * 8 * 256 || r[8] !== id || r[9] !== 0) throw new Error();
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

      const query = (await m.call({ v2: { ask: { random: random() } } })).blob;
      const reply = await this.#octets(node, "/names/v2/ask/" + snapPin, query);
      const opened = (await m.call<V2Opened>({ v2: "finish" }, reply)).ok;
      if (opened.step === "absent") return null;
      if (opened.step !== "opened" || !opened.pinned) throw new Error("The directory reply did not verify.");
      return {
        name,
        account: opened.account ?? null,
        solana: opened.solana ?? null,
        payment: opened.payment ?? null,
        owner: opened.principal,
        changes: opened.sequence,
        petname: null,
        warning: null,
        ...(opened.edgeLabel != null ? { edge_label: opened.edgeLabel } : {}),
      };
    } finally {
      try { await m.call({ v2: "cancel" }); } catch { /* ignore cleanup failure */ }
    }
  }

  async #ask(m: NamesDesk, node: Node, root: string, name: string): Promise<Found | null> {
    if (this.#reader?.root !== root || !(await m.call<boolean>("good")).ok) {
      await m.call("tables", await this.#octets(node, "/names/tables"));
      const { blob: key } = await m.call({ keys: { random: random() } });
      this.#reader = { root, id: await this.#octets(node, "/names/key", key) };
    }
    const id = this.#reader.id, row = (table: number, q: Uint8Array) => this.#octets(node, "/names/ask", joined(id, Uint8Array.of(table), q));
    const first = (await m.call({ ask: { name } })).blob, second = (await m.call("record", await row(0, first))).blob;
    const last = await row(1, second);
    try { return (await m.call<Found | null>("finish", last)).ok; } finally { this.#wary = !(await m.call<boolean>("good")).ok && !(await m.call<boolean>("spent")).ok; }
  }

  /** A payment link, sealed to whoever `payment` is an address of. */
  async seal(payment: string, seed: string): Promise<string> { return hex((await (await this.#names()).call({ seal: { to: payment, seed, random: random() } })).blob); }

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

function joined(...parts: Uint8Array[]): Uint8Array {
  const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0));
  let at = 0;
  for (const p of parts) { out.set(p, at); at += p.length; }
  return out;
}
