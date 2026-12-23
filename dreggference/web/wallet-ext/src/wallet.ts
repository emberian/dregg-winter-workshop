// SPDX-License-Identifier: AGPL-3.0-or-later
// The wallet, wherever it runs: the extension's service worker and the embedded provider differ in where they store, how they ask
// the user and nothing else. The seed is on disk only as `vault.ts` seals it, and in memory only inside the module of `core.ts`.
import type { Account, Core, Review } from "./core.ts";
import { type Attempt, type Kind, type Method, type Permissions, allowed, readPermissions } from "./gate.ts";
import type { Prove } from "./prover.ts";
import { type Kept, type Sealed, backupOf, open, openHere, seal, sealHere, seedOf } from "./vault.ts";
import { Node, baseUrl } from "./node.ts";
import { encode, hex, unhex } from "./wire.ts";

/** Test networks only: the wallet signs for no other chain. */
export const CHAINS = ["solana:devnet", "solana:localnet"] as const;
export const LOCK_MINUTES = 10;

export type Store = { get(key: string): Promise<unknown>; set(key: string, value: unknown): Promise<void> };
/** Ask the user. After a yes the question stays in sight until `work` ends. */
export type Ask = <T>(kind: Kind, details: unknown, attempt?: Attempt, work?: Promise<unknown>) => Promise<T | undefined>;

/** The deployment the user pinned. The wallet asks these two and nobody else (`ledger.ts`), and tells a connected page of them. */
export type Network = {
  /** `rpc` is Solana's, `sequencer` a node that serves wallets. */
  name: string; rpc: string; sequencer: string;
  /** The L1 vault's program and its address, the digest of the instance's configuration, its name in a step ledger, and the committee's first entry. */
  bridge: string; vault: string; chain: string; instance: string; anchor: string;
  /** Where the ledger runs Solana programs: what its messages are known by, and the programs, each fixed for good at its address on L1. */
  solana: string | null; programs: string[];
  /** Whether L1 checks the ledger's signatures inside a proof, which reads one-time keys and no others. */
  oneTime: boolean;
};
const SHAPE: Record<Exclude<keyof Network, "name" | "rpc" | "sequencer" | "solana" | "programs" | "oneTime">, number> = { bridge: 32, vault: 32, chain: 50, instance: 32, anchor: 156 };

export function readNetwork(v: unknown): Network {
  const n = v as Record<string, unknown> | null;
  if (!n || typeof n !== "object" || typeof n.name !== "string" || !n.name.trim() || n.name.length > 64) throw new Error("A network has a name.");
  const of = (x: unknown, bytes: number) => typeof x === "string" && x.length === 2 * bytes && /^[0-9a-f]+$/.test(x);
  for (const [k, bytes] of Object.entries(SHAPE)) if (!of(n[k], bytes)) throw new Error(k + " is not " + bytes + " bytes in hex.");
  const solana = n.solana ?? null, programs = n.programs ?? [], oneTime = n.oneTime ?? false;
  if (typeof oneTime !== "boolean") throw new Error("oneTime is not true or false.");
  if (solana !== null && !of(solana, 50)) throw new Error("solana is not 50 bytes in hex.");
  if (!Array.isArray(programs) || programs.length > 64 || !programs.every(p => of(p, 32)) || (programs.length > 0 && solana === null)) throw new Error("programs is not a list of addresses in hex.");
  return { name: n.name, rpc: baseUrl(n.rpc, "rpc"), sequencer: baseUrl(n.sequencer, "sequencer"), ...Object.fromEntries(Object.keys(SHAPE).map(k => [k, n[k]])), solana, programs, oneTime } as Network;
}

/** What a page asks. `account` is the address it was given. */
export type PageRequest =
  | { method: "connect"; silent?: boolean }
  | { method: "disconnect" }
  | { method: "sign"; account: string; chain?: string; request: Record<string, unknown> }
  | { method: "verifyZodaLight"; package: string }
  | { method: "verifyRecovery"; recovery: Record<string, unknown> }
  | { method: "oneTimeKey" }
  | { method: "receive"; nonce: string }
  | { method: "notes"; of: ShieldedAccount }
  | { method: "requestDisclosure"; about: DisclosureRequest };

/** A shielded account as everybody sees it (`wallet-wasm/src/spend.rs` `Shielded`): bytes in hex or as `Uint8Array`, numbers as decimal strings or `bigint`. */
export type ShieldedAccount = Record<string, unknown>;
/** One of this wallet's notes in it. */
export type Holding = { commitment: string; leafIndex: string; asset: string; amount: string; spent: boolean };

/** What a recovery comes to: `why` it cannot finish, or `null`. */
export type Recovered = { lane: string; refused: (string | null)[]; why: string | null; devices: { keys: string[]; need: number; freeze: number }; after: string | null };

export type PathStep = { position: number; siblings: string[] };
export type Innocence = { cleanPath: PathStep[]; gap: [string, string]; gapPath: PathStep[] };
/** A site shows the records it asks about. The wallet finds its own among them. */
export type DisclosureRequest = { challenge: string; expires: string; scope: string; cleanRoot: string; badGapRoot: string;
  candidates: { record: Record<string, unknown>; innocence?: Innocence }[] };
export type Choice = { commitment: string; innocence: boolean; opening: boolean };
type Found = { commitment: string; leafIndex: string; asset: string; amount: string; salt: string; ownerRoot: string };

/** One-time keys that signed: of `account`, the key `nonce`, on `digest`. */
type Use = { account: string; nonce: string; digest: string };
/** Messages one key may sign. A second is for an update whose batch went without it: it shows secrets, and leaves 128 bits. A third would not. */
const A_KEY = 2;

const METHOD_OF: Record<string, Method> = { message: "signMessage", transaction: "signTransaction", shieldedSwap: "spendNotes", shieldedExit: "spendNotes", shieldedRenew: "spendNotes" };
const random = () => crypto.getRandomValues(new Uint8Array(32));
const OWN = "This wallet";
const DECLINED = "The request was declined.";

export class Wallet {
  readonly core: Core;
  readonly store: Store;
  readonly ask: Ask;
  readonly prove: Prove;
  /** Called whenever the keys are used, to put off the lock. */
  readonly used: () => void;
  #account: Account | undefined;
  /** One change of what is stored at a time. */
  #writes: Promise<unknown> = Promise.resolve();
  constructor(core: Core, store: Store, ask: Ask, prove: Prove, used: () => void = () => {}) {
    this.core = core; this.store = store; this.ask = ask; this.prove = prove; this.used = used;
  }

  get account(): Account | undefined { return this.#account; }
  async exists(): Promise<boolean> { return await this.store.get("vault") !== undefined; }

  #write<T>(f: () => Promise<T>): Promise<T> {
    const done = this.#writes.then(f);
    this.#writes = done.catch(() => {});
    return done;
  }

  #take(seed: Uint8Array): void {
    this.core.open(seed);
    this.#account = this.core.call<Account>("account");
    this.used();
  }

  /** Make the vault of the recovery code `backup`. There is no wallet without a passphrase. */
  create(backup: string, passphrase: string, passkey?: Parameters<typeof seal>[2]): Promise<void> {
    return this.#write(async () => {
      if (await this.exists()) throw new Error("There is a vault already.");
      const seed = await seedOf(backup);
      try {
        await this.store.set("vault", await seal(seed, passphrase, passkey));
        this.#take(seed);
      } finally { seed.fill(0); }
    });
  }

  /** In a page of ours: keep `seed` under this browser's own key, in place of any wallet that was here. */
  keep(seed: Uint8Array): Promise<void> {
    return this.#write(async () => {
      await this.store.set("vault", await sealHere(seed));
      this.#take(seed);
    });
  }
  /** What a page of ours keeps, where it is no passphrase's. */
  async kept(): Promise<Kept | undefined> {
    const v = await this.store.get("vault") as Sealed | Kept | undefined;
    return v?.v === 2 ? v : undefined;
  }
  /** The recovery code of a wallet that this browser keeps. */
  async backup(): Promise<string> {
    const kept = await this.kept();
    if (!kept) throw new Error("This wallet showed its recovery code when it was made, and does not show it again.");
    const seed = await openHere(kept);
    try { return await backupOf(seed); } finally { seed.fill(0); }
  }

  async passkey(): Promise<Sealed["passkey"]> { return (await this.store.get("vault") as Sealed | undefined)?.passkey; }

  async unlock(passphrase: string, prf?: string): Promise<void> {
    const sealed = await this.store.get("vault") as Sealed | undefined;
    if (!sealed) throw new Error("Set the wallet up first: open it from the toolbar.");
    this.#take(await open(sealed, passphrase, prf === undefined ? undefined : unhex(prf)));
  }

  /** Wipe the keys. */
  lock(): void { this.#account = undefined; this.core.lock(); }

  // --- Permissions and the network ---

  async permissions(): Promise<Permissions> { return readPermissions(await this.store.get("permissions")); }

  forget(origin: string): Promise<void> {
    return this.#write(async () => {
      const { [origin]: _, ...rest } = await this.permissions();
      await this.store.set("permissions", rest);
    });
  }

  async network(): Promise<Network | undefined> {
    const n = await this.store.get("network");
    return n === undefined ? undefined : readNetwork(n);
  }

  /** Pin another deployment, when the user has seen what changes. Every site's permissions end with the old one. */
  async setNetwork(v: unknown): Promise<boolean> {
    const next = readNetwork(v), now = await this.network();
    const anchor = this.core.call<{ instance: string }>({ anchor: { anchor: next.anchor } });
    if (anchor.instance !== next.vault) throw new Error("The committee's entry is of another vault.");
    const said = (n: Network | undefined, k: keyof Network) => { const v = n?.[k]; return v === undefined ? null : Array.isArray(v) ? v.join("\n") || "none" : v ?? "none"; };
    const diff = (Object.keys(next) as (keyof Network)[]).map(k => ({ field: k, from: said(now, k), to: said(next, k)! })).filter(d => d.from !== d.to && !(d.from === null && d.to === "none"));
    if (!diff.length) return true;
    if (await this.ask<boolean>("network", { diff, anchor }) !== true) return false;
    await this.#write(async () => { await this.store.set("permissions", {}); await this.store.set("network", next); });
    return true;
  }

  /** Pin the network that the node at `url` is of, when the user has seen it. The wallet goes on asking that very URL, whatever the node calls itself. */
  async connect(url: string): Promise<boolean> {
    const node = new Node(url);
    return this.setNetwork({ ...await node.network(), sequencer: node.url });
  }

  async #allow(origin: string, method: Method): Promise<void> {
    if (allowed(await this.permissions(), origin, method, Date.now())) return;
    if (await this.ask<boolean>("permission", { origin, method }) !== true) throw new Error(DECLINED);
    await this.#write(async () => {
      const p = await this.permissions();
      await this.store.set("permissions", { ...p, [origin]: { ...p[origin], [method]: Date.now() } });
    });
  }

  async #unlocked(origin: string): Promise<Account> {
    const kept = this.#account ? undefined : await this.kept();
    if (kept) {
      const seed = await openHere(kept);
      try { this.#take(seed); } finally { seed.fill(0); }
    }
    if (!this.#account) {
      if (!await this.exists()) throw new Error("Set the wallet up first: open it from the toolbar.");
      const attempt: Attempt = async x => {
        const { passphrase, prf } = x as { passphrase: string; prf?: string };
        await this.unlock(String(passphrase), prf);
      };
      await this.ask("unlock", { origin, passkey: await this.passkey() }, attempt);
    }
    if (!this.#account) throw new Error("The wallet is locked.");
    this.used();
    return this.#account;
  }

  // --- What pages ask ---

  async serve(origin: string, r: PageRequest): Promise<unknown> {
    const connected = allowed(await this.permissions(), origin, "connect", Date.now());
    if (r.method === "connect") {
      if (r.silent && (!connected || !this.#account)) return { accounts: [] };
      await this.#allow(origin, "connect");
      const { rpc, sequencer, name, vault } = await this.network() ?? {};
      return { accounts: [await this.#unlocked(origin)], network: rpc === undefined ? null : { name, rpc, sequencer, vault } };
    }
    if (r.method === "disconnect") return this.forget(origin);
    if (!connected) throw new Error("Connect this site first.");
    switch (r.method) {
      // As public as the address: anybody sees what an account of the ledger is under.
      case "oneTimeKey": await this.#unlocked(origin); return this.oneTimeKey();
      case "verifyZodaLight": {
        const pinned = (await this.network())?.anchor;
        if (!pinned) throw new Error("No committee is pinned in the wallet's settings.");
        return this.core.call({ verifyLight: { anchor: pinned } }, unhex(String(r.package)));
      }
      case "verifyRecovery": return this.core.call({ recovery: r.recovery });
      case "receive":
        await this.#allow(origin, "receive");
        await this.#unlocked(origin);
        return this.core.call({ address: { nonce: r.nonce } });
      case "notes":
        await this.#allow(origin, "viewNotes");
        await this.#unlocked(origin);
        return this.holdings(r.of);
      case "requestDisclosure": return this.#disclose(origin, r.about);
      case "sign": return this.#sign(origin, r);
      default: throw new Error("Not a request this wallet knows.");
    }
  }

  async #sign(origin: string, r: PageRequest & { method: "sign" }): Promise<unknown> {
    if (r.chain !== undefined && !(CHAINS as readonly string[]).includes(r.chain)) throw new Error("This wallet signs for Solana test networks only.");
    // A copy: what is reviewed is what is signed.
    const request = JSON.parse(JSON.stringify(r.request)) as typeof r.request;
    await this.#allow(origin, METHOD_OF[Object.keys(request)[0] ?? ""] ?? "signPqLeg");
    const { address } = await this.#unlocked(origin);
    if (r.account !== address) throw new Error("Unknown account.");
    return this.#approved(origin, request);
  }

  /** What the wallet's own page asks for. It is read, shown and approved as a site's request is; the site is the wallet. */
  async approve(request: Record<string, unknown>): Promise<Record<string, unknown>> {
    await this.#unlocked(OWN);
    return this.#approved(OWN, JSON.parse(JSON.stringify(encode(request))) as Record<string, unknown>);
  }

  async #approved(origin: string, request: Record<string, unknown>): Promise<Record<string, unknown>> {
    const pins = await this.pins(), name = (await this.network())?.name ?? null;
    const review = this.core.call<Review>({ review: { request, pins } });
    // A proof authorizes a spend of a note, made here and now, while the user looks on.
    const proves = METHOD_OF[Object.keys(request)[0] ?? ""] === "spendNotes";
    let done!: () => void;
    const work = new Promise<void>(r => { done = r; });
    try {
      const shown = await this.ask<string>("intent", { origin, review, network: name, proves }, undefined, proves ? work : undefined);
      if (review.refused !== null) throw new Error("Blind signing refused: " + review.refused + ".");
      if (shown !== review.shown) throw new Error(DECLINED);
      const update = request.update as Record<string, unknown> | undefined;
      // Where it goes now. The batch may have moved on while the user read.
      if (update) update.slot = await this.#slot();
      const signed = this.core.call<Record<string, unknown>>({ authorize: { request, pins, shown, random: random() } }), job = this.core.takeJob();
      if (update) await this.#count(signed.uses as Use[]);
      return job ? { ...signed, spend: hex(await this.prove(job)) } : signed;
    } finally { done(); }
  }

  /** What the wallet's account is under where the ledger takes one-time keys. */
  async oneTimeKey(): Promise<string> { return this.core.call<string>("oneTimeKey"); }

  async #slot(): Promise<string> {
    const n = await this.network();
    if (!n) throw new Error("No network is pinned.");
    return (await new Node(n.sequencer).next()).slot;
  }

  /** Keep what the keys signed, before anybody is given it. A key that has signed all it may signs nothing else. */
  #count(uses: readonly Use[]): Promise<void> {
    return this.#write(async () => {
      const vault = (await this.network())?.vault ?? "", all = (await this.store.get("oneTime") ?? {}) as Record<string, Record<string, string[]>>;
      for (const { account, nonce, digest } of uses) {
        const of = all[vault + "/" + account] ??= {}, on = of[nonce] ??= [];
        if (Object.keys(of).some(n => BigInt(n) > BigInt(nonce))) throw new Error("The node shows an older state of the account than the wallet has signed for. Nothing was signed.");
        if (on.includes(digest)) continue;
        if (on.length >= A_KEY) throw new Error("The account's next one-time key has signed " + A_KEY + " updates that no batch took. It signs no other. Nothing was signed.");
        on.push(digest);
        for (const n of Object.keys(of)) if (BigInt(n) + 4n < BigInt(nonce)) delete of[n];
      }
      await this.store.set("oneTime", all);
    });
  }

  async holdings(of: ShieldedAccount): Promise<Holding[]> { return this.core.call({ holdings: { of, pins: await this.pins() } }); }
  async receive(nonce: bigint): Promise<string> { return this.core.call<{ address: string }>({ address: { nonce: String(nonce) } }).address; }

  async pins(): Promise<Record<string, unknown>> {
    const n = await this.network();
    return n ? { bridge: n.bridge, vault: n.vault, chain: n.chain, instance: n.instance, solana: n.solana, programs: n.programs } : { programs: [] };
  }

  async #disclose(origin: string, about: DisclosureRequest): Promise<unknown> {
    await this.#allow(origin, "requestDisclosure");
    await this.#unlocked(origin);
    if (BigInt(about.expires) > BigInt(Math.floor(Date.now() / 1000) + 24 * 3600)) throw new Error("A disclosure is good for a day at most.");
    const mine = this.core.call<Found[]>({ scan: { records: about.candidates.map(c => c.record), scope: about.scope } });
    if (!mine.length) throw new Error("None of these notes is this wallet's.");
    const paths = new Map(about.candidates.map(c => [c.record.commitment as string, c.innocence]));
    const statement = (choices: readonly Choice[]) => ({ audience: origin, challenge: about.challenge, expires: about.expires, scope: about.scope,
      cleanRoot: about.cleanRoot, badGapRoot: about.badGapRoot, items: mine.flatMap(n => {
        const c = choices.find(c => c.commitment === n.commitment);
        return c ? [{ commitment: n.commitment, leafIndex: n.leafIndex, innocence: c.innocence ? paths.get(n.commitment) ?? null : null,
          opening: c.opening ? { asset: n.asset, amount: n.amount, ownerRoot: n.ownerRoot, salt: n.salt } : null }] : [];
      }) });
    const read = (choices: readonly Choice[]) => this.core.call<Review>({ discloseReview: { request: statement(choices) } });
    const answer = await this.ask<{ choices: Choice[]; shown: string }>("disclosure",
      { origin, notes: mine.map(n => ({ commitment: n.commitment, leafIndex: n.leafIndex, asset: n.asset, amount: n.amount, innocence: paths.get(n.commitment) !== undefined })) },
      async x => read(x as Choice[]));
    if (!answer) throw new Error(DECLINED);
    return this.core.call({ disclose: { request: statement(answer.choices), shown: answer.shown, random: random() } });
  }
}
