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
import { hex, unhex } from "./wire.ts";

/** What a name says. `petname` is what the user calls them; `warning` says why they should not go by what they saved. */
export type Found = { name: string; account: string | null; solana: string | null; payment: string | null; owner: string; changes: string; petname: string | null; warning: string | null };
export type Pin = { petname: string; name: string | null; owner: string };
export type Book = { digest: string; snapshot: string };

const random = () => hex(crypto.getRandomValues(new Uint8Array(32)));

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

  /** The directory as the last certified batch left it: `null` where the node says that nobody has a name yet, which nothing proves. */
  async #root(m: NamesDesk, core: Core, node: Node, n: Network): Promise<{ root: string; at: NodeNames } | null> {
    const at = await node.names(), a = at.account;
    this.looks.push({ what: "GET /names", up: 0, down: JSON.stringify(at).length });
    this.names = at.names;
    if (a === null) return null;
    const opening = a.escape.self ?? a.escape.signer ?? a.escape.one_time ?? a.escape.owner;
    if (!opening) throw new Error("The node does not open the directory's account.");
    const shown = core.call<{ commitment: string | null }>({ verifyAccount: { anchor: n.anchor, account: { address: at.key_hex, opening, held: null } } }, unhex(a.package_hex));
    const { root } = (await m.call<{ root: string }>({ root: { root: at.root_hex, lettersChain: at.letters_chain_hex, letters: at.letters, studio: at.studio_hex, doors: at.doors_hex, account: at.key_hex, state: shown.commitment?.slice(0, 64) ?? "", instance: n.instance } })).ok;
    return { root, at };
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
        if (!now.at.private || this.#wary) {
          await m.call("whole", await this.#octets(node, "/names/whole"));
          return (await m.call<Found | null>({ find: { name } })).ok;
        }
        return await this.#ask(m, node, now.root, name);
      } catch (e) {
        // The node may only have let go of this reader's key.
        this.#reader = undefined;
        if (tries === 3 || !(e instanceof Changed || this.#wary)) throw e;
      }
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
