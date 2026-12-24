// SPDX-License-Identifier: AGPL-3.0-or-later
// The studio's generative pieces, for whoever looks at them, mints one, or proves something of one (`art-wasm`). A picture is drawn and a proof made in that module, on
// this device: a seed goes into it and into no request to the node. The studio that the node shows is taken when it has the state of the ledger's account, which the
// wallet's module has checked under a certified header.
import type { Core } from "./core.ts";
import type { Answer } from "./module.ts";
import type { Node, NodeStudio } from "./node.ts";
import type { Network } from "./wallet.ts";
import { hex, unhex } from "./wire.ts";

/** The programs that draw, by their numbers. */
export const KINDS = ["Agate", "Bloom", "Weave"] as const;
/** Which program draws, a seed of 32 bytes in hex, and a palette and a detail below 16. */
export type Secret = { kind: number; seed: string; palette: number; detail: number };
/** 32 colours in hex: 16 from dark to light, and 16 some of the way back. */
export type Palette = { name: string; colours: string[] };
/** What a proof of a trait says, in a file that a piece's holder sends to whoever asked: that trait `trait` is from `least` to `most`. */
export type Claim = { studio: string; piece: number; trait: number; least: number; most: number; for: string; level: number; proof: string };
export type Program = { name: string; elfBytes: number; elfSha256: string; instructions: number; key: string; words: number };
/** A piece as everybody sees it. */
export type Piece = { number: number; kind: number; shown: boolean; moves: number; art: string; process: string; record: string; envelope: string };
/** What its holder has of it, as the holder's wallet says. */
export type Mine = { number: string; contentKey: string; traitWord: string; traitSalt: string };
export type Held = Piece & { mine: Mine | null };
/** The traits by their numbers: the rarity, the light pixels in 256ths, the detail, the palette. */
export const traitsOf = (word: string): number[] => [0, 8, 16, 24].map(at => Number(BigInt(word) >> BigInt(at) & 0xffn));

/** What a proof was made on: threads of the processor, and the name of a GPU or null. */
export type Proved<T> = Answer<T> & { ms: number; checkMs: number; gpu: string | null; threads: number };
export type Asked = { request: string | Record<string, unknown>; blob?: Uint8Array };
/** The module, wherever it runs. */
export interface Runner {
  /** One that stays, for looks: it keeps the studio it was given. */
  ask<T>(a: Asked): Promise<Answer<T>>;
  /** One of its own for a proof, which goes with all its memory when the proof is made: `before` prepares it, `prove` is what takes long, and `check` is given the proof. A request that can use the
   *  GPU says so by a field `gpu`, which this fills in. */
  prove<T>(a: { before?: Asked; prove: Asked & { request: Record<string, Record<string, unknown>> }; check?: Asked }): Promise<Proved<T>>;
}

const random = () => hex(crypto.getRandomValues(new Uint8Array(32)));
const LEVELS: Record<string, number> = { everyday80: 0, standard128: 1 };

export class Pieces {
  readonly run: Runner;
  /** The most pieces that the network keeps, once it was asked. */
  room: number | undefined;
  #whole: { state: string; bytes: Uint8Array; request: Record<string, unknown>; all: Piece[] } | undefined;
  constructor(run: Runner) { this.run = run; }

  programs(): Promise<Program[]> { return this.run.ask<Program[]>({ request: "programs" }).then(a => a.ok); }
  palettes(): Promise<Palette[]> { return this.run.ask<Palette[]>({ request: "palettes" }).then(a => a.ok); }
  elf(which: number): Promise<Uint8Array> { return this.run.ask({ request: { elf: { which } } }).then(a => a.blob); }
  /** The picture of a secret, and its traits: nothing of it leaves this device. */
  async draw({ kind, ...secret }: Secret): Promise<{ pixels: Uint8Array; traits: number[]; process: string }> {
    const a = await this.run.ask<{ traits: string; process: string }>({ request: { draw: { kind, secret } } });
    return { pixels: a.blob, traits: traitsOf(a.ok.traits), process: a.ok.process };
  }

  async at(node: Node, n: Network): Promise<{ instance: string; level: number }> { return { instance: n.instance, level: this.#level((await node.studio()).profile) }; }
  #level(profile: string): number {
    const level = LEVELS[profile];
    if (level === undefined) throw new Error("The network's proofs are of a level that this page does not know.");
    return level;
  }

  /** The pieces after the last certified batch. The node may have another batch by the time it gives the second answer. Then both are asked for again. */
  async all(core: Core, node: Node, n: Network): Promise<Piece[]> {
    for (let tries = 1; ; tries++) {
      try {
        const at: NodeStudio = await node.studio(), a = at.account;
        this.room = at.room;
        // Where nobody has a name or a piece there is no account, which nothing proves.
        if (a === null) { this.#whole = undefined; return []; }
        const opening = a.escape.self ?? a.escape.signer ?? a.escape.one_time ?? a.escape.owner;
        if (!opening) throw new Error("The node does not open the studio's account.");
        const state = core.call<{ commitment: string | null }>({ verifyAccount: { anchor: n.anchor, account: { address: at.key_hex, opening, held: null } } }, unhex(a.package_hex)).commitment?.slice(0, 64) ?? "";
        if (this.#whole?.state === state) return this.#whole.all;
        const bytes = await node.octets("/studio/whole"), request = { studio: { names: at.names_hex, doors: at.doors_hex, account: at.key_hex, state } };
        const all = (await this.run.ask<Piece[]>({ request, blob: bytes })).ok;
        this.#whole = { state, bytes, request, all };
        return all;
      } catch (e) { if (tries === 3) throw e; await new Promise(r => setTimeout(r, 400)); }
    }
  }

  picture(p: Held): Promise<Uint8Array> { return this.run.ask({ request: { picture: { number: p.number, contentKey: p.mine?.contentKey ?? null } } }).then(a => a.blob); }

  /** Prove the piece of `secret`, for the payment address `to`: what the node takes. */
  async mint({ kind, ...secret }: Secret, shown: boolean, to: string, at: { instance: string; level: number }): Promise<Proved<{ process: string; proofBytes: number }>> {
    return this.run.prove({ prove: { request: { mint: { kind, secret, shown, to, at, random: random() } } }, check: { request: { check: { at } } } });
  }

  /** Check a piece's proof as a member of the committee does, from the node's copy of it. */
  async provenance(p: Piece, node: Node, at: { instance: string; level: number }): Promise<{ proofBytes: number; ms: number }> {
    const proof = await node.octets("/studio/proof/" + p.process), from = performance.now();
    const { ok } = await this.run.ask<{ proofBytes: number }>({ request: { provenance: { number: p.number, at } }, blob: proof });
    return { ...ok, ms: performance.now() - from };
  }

  /** Prove that trait `which` of a piece is from the one bound to the other, for `asked`. */
  async trait(p: Held, which: number, [least, most]: readonly [number, number], asked: string, level: number): Promise<Proved<null>> {
    if (!p.mine || !this.#whole) throw new Error("Only the holder of a piece can prove something of it.");
    return this.run.prove({ before: { request: this.#whole.request, blob: this.#whole.bytes },
      prove: { request: { trait: { number: p.number, traitWord: p.mine.traitWord, traitSalt: p.mine.traitSalt, which, least, most, asked, level, random: random() } } },
      check: { request: { checkTrait: { number: p.number, which, least, most, asked, level } } } });
  }
  async checkTrait(number: number, which: number, [least, most]: readonly [number, number], asked: string, level: number, proof: Uint8Array): Promise<void> {
    await this.run.ask({ request: { checkTrait: { number, which, least, most, asked, level } }, blob: proof });
  }
}
