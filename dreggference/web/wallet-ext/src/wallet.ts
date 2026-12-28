// SPDX-License-Identifier: AGPL-3.0-or-later
// The wallet, wherever it runs: the extension's service worker and the embedded provider differ in where they store, how they ask
// the user and nothing else. The seed is on disk only as `vault.ts` seals it, and in memory only inside the module of `core.ts`.
import { type LaunchPlace, launches as parseLaunches } from "./launchpad.ts";
import { type PortRequest, preparePortExit } from "./frozen-port.ts";
import { readFlow, type SavedFlow, type Terms } from "./flow-receipt.ts";
import { directoryTerms, evaluateName, type DirectoryQuote } from "./name-registration.ts";
import { readFlowWindow, type FlowWindow } from "./flow-window.ts";
import { settlementMethod } from "./readiness.ts";
import type { Desk } from "./module.ts";
import type { Account, Core, Review } from "./core.ts";
import { type Act, type Credential, type CredentialSummary, type Policy, type Presented, type Sets, type Standing, treeOf } from "./credentials.ts";
import type { Disclosure } from "./disclosure.ts";
import { type Attempt, type Kind, type Method, type Permissions, allowed, readPermissions } from "./gate.ts";
import type { Mine } from "./pieces.ts";
import { type AuthorityRegistration, type SignedAssertion, checkAssertion } from "./passkey.ts";
import type { Prove } from "./prover.ts";
import type { Resume } from "./record-history.ts";
import { type BucketStore, decodeBucketsFromRows, syncShieldedBuckets, verificationBuckets, verifyBucketTable } from "./bucket-history.ts";
import { type Closed, type Gated, type Kept, type OfPasskey, type Passkey, type Sealed, backupOf, idOf, ofPasskey, open, openHere, openText, seal, sealGated, sealHere, sealText, sealedIn, seedOf, signerOf, storeKey } from "./vault.ts";
import { type AdvertisedRelays, type L1ProofsStatus, FORCED_FOR, SIGNED_FOR, Node, NotTaken, Solana, Unanswered, Unconfirmed, baseUrl, clusterOf, isLoopbackUrl, knownBehindRelays, privateNodeUrl, transportStatus, U64, words } from "./node.ts";
import { type TibeMasterPk, encodeSealedPayload, readTibeMasterPk, reviewSealedHolds, sealOfflineOrderWithTibe, sealOfflineWithTibe, tibeBatchIdBytes } from "./tibe.ts";
import { base58, concat, encode, framed, hex, unhex } from "./wire.ts";

export type { TibeMasterPk };

/** Test networks only: the wallet signs for no other chain. */
export const CHAINS = ["solana:devnet", "solana:localnet"] as const;
export const LOCK_MINUTES = 10;

export type Store = { get(key: string): Promise<unknown>; set(key: string, value: unknown): Promise<void> };
/** Ask the user. After a yes the question stays in sight until `work` ends. */
export type Ask = <T>(kind: Kind, details: unknown, attempt?: Attempt, work?: Promise<unknown>) => Promise<T | undefined>;

/** The deployment the user pinned. The wallet asks these two and nobody else (`ledger.ts`), and tells a connected page of them. */
export type BridgedMint = { mint: string; decimals: number; asset: string };
export type Network = {
  bridgedMints?: BridgedMint[];
  /** `rpc` is Solana's, `sequencer` a node that serves wallets. */
  name: string; rpc: string; sequencer: string;
  /** Independent, locally pinned relay gateways in mirror order (2-hop or 3-hop dregg-onion). */
  syncMirrors?: string[];
  /** Seat-vouched dregg-onion relays advertised by `/network`, or `null` when none exist. */
  relays?: AdvertisedRelays | null;
  /** Locally verified loopback `onion-gateway` URL used by default for private reads & writes. */
  onionGateway?: string;
  /** The L1 vault's program and its address, the digest of the instance's configuration, its name in a step ledger, and the committee's first entry. */
  bridge: string; vault: string; chain: string; instance: string; anchor: string;
  /** Where the ledger runs Solana programs: what its messages are known by, and the programs, each fixed for good at its address on L1. */
  solana: string | null; programs: string[];
  /** Whether L1 checks the ledger's signatures inside a proof, which reads one-time keys and no others. */
  oneTime: boolean;
  /** Whether the network has private notes, and a pool that they trade with. */
  notes: boolean;
  /** Whom orders are sealed to until their batch is locked, by their digest; `null` where none are. */
  sealers: string | null;
  /** Whom envelopes are sealed to under tickets that are used once, by the digest of their slab (`slot_encrypt::TicketSlab`); `null` where the network opens none. */
  tickets: string | null;
  /** Compact `pqtr-c1` Lattice TIBE master public key (`SSQTIBE1`, 0 `.reg` files, 0 `GetSlotColumns` / ticket round-trips). */
  tibeMasterPk?: TibeMasterPk;
  /** The members' nodes. Whoever the sequencer refuses asks them what a sealed entry of Solana's queue is sealed to. */
  members?: string[];
  /** Whether L1 settles batches by checking proofs (as opposed to committee signatures). */
  proved?: boolean;
  /** L1 proof room metadata, when reported by the node (`/network` or `/status`). */
  l1Proofs?: L1ProofsStatus;
  /** The pinned sequencer may act as settlement keeper and read submitted order terms. */
  flow?: { proofWindow?: FlowWindow; epochKey: string; base: string; step: string; size: string; keeper: string };
  /** Bridged SPL / Token-2022 mints registered on this network. */
  /** Pinned frozen-vault escape programs and note-escape metadata. */
  escape?: { direct?: boolean; named?: string; authority?: string; verifier: string; circuit?: string; exitVerifier?: string; exitTier?: number; notesAccount?: string; poolAsset?: string; notesKeyShown?: string; sealer?: string };
};
const SHAPE: Record<Exclude<keyof Network, "syncMirrors" | "relays" | "onionGateway" | "name" | "rpc" | "sequencer" | "solana" | "programs" | "oneTime" | "notes" | "sealers" | "tickets" | "tibeMasterPk" | "flow" | "members" | "proved" | "l1Proofs" | "bridgedMints" | "escape">, number> = { bridge: 32, vault: 32, chain: 50, instance: 32, anchor: 156 };

export function readNetwork(v: unknown): Network {
  const n = v as Record<string, unknown> | null;
  if (!n || typeof n !== "object" || typeof n.name !== "string" || !n.name.trim() || n.name.length > 64) throw new Error("A network has a name.");
  const of = (x: unknown, bytes: number): x is string => typeof x === "string" && x.length === 2 * bytes && /^[0-9a-f]+$/.test(x);
  for (const [k, bytes] of Object.entries(SHAPE)) if (!of(n[k], bytes)) throw new Error(k + " is not " + bytes + " bytes in hex.");
  const solana = n.solana ?? null, programs = n.programs ?? [], oneTime = n.oneTime ?? false, notes = n.notes ?? !oneTime, sealers = n.sealers ?? null, tickets = n.tickets ?? null;
  if (typeof oneTime !== "boolean" || typeof notes !== "boolean") throw new Error("oneTime or notes is not true or false.");
  if (solana !== null && !of(solana, 50)) throw new Error("solana is not 50 bytes in hex.");
  if (sealers !== null && !of(sealers, 32)) throw new Error("sealers is not 32 bytes in hex.");
  if (tickets !== null && !of(tickets, 32)) throw new Error("tickets is not 32 bytes in hex.");
  if (!Array.isArray(programs) || programs.length > 64 || !programs.every(p => of(p, 32)) || (programs.length > 0 && solana === null)) throw new Error("programs is not a list of addresses in hex.");
  const bridgedMints = n.bridgedMints ?? [];
  if (!Array.isArray(bridgedMints) || bridgedMints.length > 256 || !bridgedMints.every(m => m && of(m.mint, 32) && !/^0+$/.test(m.mint) &&
      Number.isInteger(m.decimals) && m.decimals >= 0 && m.decimals <= 255 && typeof m.asset === "string" && /^[1-9][0-9]{0,19}$/.test(m.asset) &&
      BigInt(m.asset) >> 48n === 0x351dn) || new Set(bridgedMints.map(m => m.mint)).size !== bridgedMints.length ||
      new Set(bridgedMints.map(m => m.asset)).size !== bridgedMints.length) throw new Error("Invalid bridged mint list.");
  const sequencer = baseUrl(n.sequencer, "sequencer");
  let onionGateway: string | undefined;
  if (n.onionGateway != null) {
    onionGateway = baseUrl(n.onionGateway, "onion gateway");
    if (!isLoopbackUrl(onionGateway)) throw new Error("An onion gateway must run on this machine.");
  }
  let relays: AdvertisedRelays | null | undefined;
  if (n.relays === null) {
    relays = null;
  } else if (n.relays !== undefined) {
    const r = n.relays as Record<string, unknown> | null;
    const endpoint = (x: unknown, withSeat: boolean) => {
      const e = x as Record<string, unknown> | null;
      if (!e || typeof e !== "object" || typeof e.addr !== "string" || !e.addr.trim() ||
          typeof e.key !== "string" || !/^[0-9a-f]{64,4096}$/.test(e.key)) throw new Error("Invalid relay endpoint.");
      if (withSeat && (typeof e.seat !== "number" || !Number.isInteger(e.seat) || e.seat < 0)) throw new Error("Invalid relay seat.");
      return { ...(withSeat ? { seat: e.seat as number } : {}), addr: e.addr, key: e.key };
    };
    if (!r || typeof r !== "object" || Array.isArray(r) || typeof r.hops !== "number" || !Number.isInteger(r.hops) || r.hops < 2 || r.hops > 8) {
      throw new Error("Invalid relay descriptor.");
    }
    const first = endpoint(r.first, true) as AdvertisedRelays["first"];
    const second = endpoint(r.second, true) as AdvertisedRelays["second"];
    const door = endpoint(r.door, false) as AdvertisedRelays["door"];
    let gateway: string | undefined;
    if (r.gateway != null) {
      gateway = baseUrl(r.gateway, "relay gateway");
      if (!isLoopbackUrl(gateway)) throw new Error("A relay gateway must run on this machine.");
    }
    relays = { hops: r.hops, first, second, door, ...(gateway ? { gateway } : {}) };
  }
  let syncMirrors: string[] | undefined;
  if (n.syncMirrors !== undefined) {
    if (!Array.isArray(n.syncMirrors) || n.syncMirrors.length < 2 || n.syncMirrors.length > 32) throw new Error("Choose 2 to 32 mirrors.");
    syncMirrors = n.syncMirrors.map(v => baseUrl(v, "mirror"));
    const primary = onionGateway ?? sequencer;
    const all = [primary, ...syncMirrors];
    if (new Set(all).size !== all.length || all.some(v => !isLoopbackUrl(v))) {
      throw new Error("Private discovery requires distinct local gateways.");
    }
  }
  let members: string[] | undefined;
  if (n.members != null) {
    if (!Array.isArray(n.members) || n.members.length > 2048) throw new Error("Invalid members' nodes.");
    members = [...new Set(n.members.map(v => baseUrl(v, "member's address")))];
  }
  const proved = settlementMethod(n) === "proof" ? true : undefined;
  if (!proved && [n.proved, n.l1Proved, n.settledBy, n.settled_by].some(v => v !== undefined))
    throw new Error("This wallet requires consistent proof settlement.");
  let l1Proofs: L1ProofsStatus | undefined;
  const rawProofs = n.l1Proofs ?? n.l1_proofs;
  if (rawProofs != null) {
    if (typeof rawProofs !== "object" || Array.isArray(rawProofs)) throw new Error("Invalid L1 proofs descriptor.");
    const p = rawProofs as Record<string, unknown>;
    if (typeof p.room !== "string" || !p.room.trim() || p.room.length > 64) throw new Error("Invalid L1 proofs room.");
    if (p.target !== undefined && typeof p.target !== "string") throw new Error("Invalid L1 proofs target.");
    if (p.log_inv_rate !== undefined && (typeof p.log_inv_rate !== "number" || !Number.isInteger(p.log_inv_rate) || p.log_inv_rate < 0)) throw new Error("Invalid L1 proofs rate.");
    let venues: { venue: string; vk: string }[] | undefined;
    if (p.venues !== undefined) {
      if (!Array.isArray(p.venues) || p.venues.length > 64) throw new Error("Invalid L1 proofs venues.");
      venues = p.venues.map(item => {
        const v = item as Record<string, unknown> | null;
        if (!v || typeof v !== "object" || typeof v.venue !== "string" || !v.venue.trim() || !of(v.vk, 32)) throw new Error("Invalid L1 proof venue entry.");
        return { venue: v.venue, vk: v.vk };
      });
    }
    l1Proofs = { room: p.room, ...(p.target !== undefined ? { target: p.target } : {}), ...(p.log_inv_rate !== undefined ? { log_inv_rate: p.log_inv_rate } : {}), ...(venues ? { venues } : {}) };
  }
  let flow: Network["flow"];
  if (n.flow != null) {
    const f = n.flow as Record<string, unknown>;
    const quantity = (k: string) => {
      const v = f[k];
      if (typeof v !== "string" || !/^[1-9][0-9]{0,19}$/.test(v) || BigInt(v) > 0xffffffffffffffffn) throw new Error("Invalid flow ladder " + k + ".");
      return v;
    };
    if (typeof f.epochKey !== "string" || f.epochKey.length > 2 * (1 << 20) || !/^464c4f574b455931(?:[0-9a-f]{2})+$/.test(f.epochKey)) throw new Error("Invalid flow epoch key.");
    if (f.keeper !== "sequencer" && f.keeper !== sequencer) throw new Error("The flow market must name the pinned sequencer as its keeper.");
    flow = { ...(f.proofWindow != null && { proofWindow: readFlowWindow(f.proofWindow) }), epochKey: f.epochKey, base: quantity("base"), step: quantity("step"), size: quantity("size"), keeper: sequencer };
  }
  const rawTibe = n.tibeMasterPk ?? n.tibe_master_pk
    ?? (n.tibe && typeof n.tibe === "object" && !Array.isArray(n.tibe)
      && ("mpkHex" in (n.tibe as Record<string, unknown>) || "mpk_hex" in (n.tibe as Record<string, unknown>))
      ? n.tibe : undefined);
  const tibeMasterPk = rawTibe != null ? readTibeMasterPk(rawTibe) : undefined;
  let escape: Network["escape"];
  if (n.escape && typeof n.escape === "object" && !Array.isArray(n.escape)) {
    const e = n.escape as Record<string, unknown>;
    const direct = e.direct === true;
    if (direct && (e.verifier !== n.bridge || typeof e.named !== "string" || !/^(?:[0-9a-f]{2})+$/.test(e.named))) {
      throw new Error("The direct exit must name the pinned bridge and its ledger.");
    }
    if (of(e.verifier, 32) && (direct || of(e.circuit, 32))) {
      escape = {
        verifier: e.verifier,
        ...(direct ? { direct, named: String(e.named), ...(of(e.authority, 32) ? { authority: e.authority } : {}) }
          : { circuit: String(e.circuit) }),
        ...(of(e.exitVerifier, 32) ? { exitVerifier: e.exitVerifier } : {}),
        ...(typeof e.exitTier === "number" ? { exitTier: e.exitTier } : {}),
        ...(of(e.notesAccount, 32) ? { notesAccount: e.notesAccount } : {}),
        ...(typeof e.poolAsset === "string" ? { poolAsset: e.poolAsset } : {}),
        ...(typeof e.notesKeyShown === "string" && /^[0-9a-f]+$/.test(e.notesKeyShown) ? { notesKeyShown: e.notesKeyShown } : {}),
        ...(of(e.sealer, 32) ? { sealer: e.sealer } : {}),
      };
    }
  }
  return { ...(syncMirrors ? { syncMirrors } : {}), ...(relays !== undefined ? { relays } : {}), ...(onionGateway ? { onionGateway } : {}), ...(tibeMasterPk ? { tibeMasterPk } : {}), ...(members?.length ? { members } : {}), ...(proved !== undefined ? { proved } : {}), ...(l1Proofs ? { l1Proofs } : {}), ...(flow ? { flow } : {}), ...(bridgedMints.length ? { bridgedMints } : {}), ...(escape ? { escape } : {}), name: n.name, rpc: baseUrl(n.rpc, "rpc"), sequencer, ...Object.fromEntries(Object.keys(SHAPE).map(k => [k, n[k]])), solana, programs, oneTime, notes, sealers, tickets } as Network;
}

/** A network as its node says it. Somebody who writes one down may leave out how its accounts sign and whether it has private notes, and a node may not: the wallet would guess. */
export function networkOf(said: Record<string, unknown>): Network {
  for (const k of ["oneTime", "notes"]) if (said[k] === undefined) throw new Error(`The node does not say ${k} of its network.`);
  return readNetwork(said);
}

/** What a page asks. `account` is the address it was given. */
export type PageRequest =
  | { method: "connect"; silent?: boolean }
  | { method: "disconnect" }
  | { method: "sign"; account: string; chain?: string; request: Record<string, unknown> }
  | { method: "verifyZodaLight"; package: string }
  | { method: "verifyRecovery"; recovery: Record<string, unknown> }
  | { method: "oneTimeKey" }
  | { method: "holdsKey"; key: string; nonce: string }
  | { method: "madeOneTime" }
  | { method: "portDevice" }
  | { method: "portDevices" }
  | { method: "receive"; nonce: string }
  | { method: "notes"; of: ShieldedAccount }
  | { method: "scanNotes"; records: readonly Record<string, unknown>[]; scope: string }
  | { method: "syncedNotes"; of: ShieldedAccount; sync?: Resume }
  | { method: "claims"; of: Record<string, unknown> }
  | { method: "pieces"; pieces: readonly SeenPiece[] }
  | { method: "requestDisclosure"; about: DisclosureRequest }
  | { method: "credentials" }
  | { method: "enroll"; attrs: string[] }
  | { method: "present"; policy: Policy; act: Act; boundAccount?: string };

/** A piece of the studio in bytes: `collection::Record` and `collection::Envelope`. */
export type SeenPiece = { number: string; record: string; envelope: string };

/** A shielded account as everybody sees it (`wallet-wasm/src/spend.rs` `Shielded`): bytes in hex or as `Uint8Array`, numbers as decimal strings or `bigint`. */
export type ShieldedAccount = Record<string, unknown>;
/** A note of this wallet in a market of claims, by the leg's place. */
export type Claim = { leg: number; amount: string; commitment: string };
/** One of this wallet's notes in it. */
export type Holding = { commitment: string; leafIndex: string; asset: string; amount: string; spent: boolean };

/** What a recovery comes to: `why` it cannot finish, or `null`. */
export type Recovered = { lane: string; refused: (string | null)[]; why: string | null; devices: { keys: string[]; need: number; freeze: number }; after: string | null };

/** A site shows the whole account that it asks about, and the association sets it goes by. The wallet finds its own notes, and makes their paths itself. */
export type DisclosureRequest = { challenge: string; expires: string; of: ShieldedAccount; sets: Sets; cleanRoot: string; badGapRoot: string };
/** A note to show: whole, or that it is innocent. */
export type Choice = { commitment: string; opening: boolean };
/** A note that can be shown, and whether the sets take it. */
export type Disclosable = { commitment: string; leafIndex: string; asset: string; amount: string; innocent: boolean };

/** One-time keys that signed: of `account`, the key `nonce`, on `digest`. */
type Use = { account: string; nonce: string; digest: string };
/** What the wallet's one-time keys signed: of an account in a vault, by nonce, the digest. */
type SignedFor = Record<string, Record<string, string>>;
type LaunchTurn = { place: { home: string; index: string; opened: string }; symbol: string; cash: string; tokens: string; turns: string; act: { trade?: { tokens: string; limit: string }; release?: null; redeem?: null } };
/** One page of a site at a time: they share what is stored, and each of them could sign for the same nonce. */
const alone = <T>(f: () => Promise<T>): Promise<T> => globalThis.navigator?.locks ? navigator.locks.request("solana2-one-time-keys", f) as Promise<T> : f();

const METHOD_OF: Record<string, Method> = { launchFund: "spendNotes", launchTurn: "signMessage", launchPlace: "signMessage", launchClose: "signMessage", message: "signMessage", transaction: "signTransaction", custody: "signTransaction", submitFlowOrder: "spendNotes", flowReceipt: "spendNotes", settleFlowOrder: "spendNotes", shieldedExit: "spendNotes", shieldedRenew: "spendNotes", payWordOpen: "spendNotes", payWordTick: "spendNotes", payWordSettle: "spendNotes", shieldedPay: "spendNotes", shieldedConsolidate: "spendNotes", present: "credentials", shieldedBasket: "spendNotes",
  claimsSplit: "spendNotes", claimsMerge: "spendNotes", claimsRedeem: "spendNotes", claimsPay: "spendNotes", claimsOrder: "spendNotes", claimsTake: "spendNotes" };
const random = () => crypto.getRandomValues(new Uint8Array(32));
const OWN = "This wallet";
const DECLINED = "The request was declined.";

/** A names reader, and when it has what the committee makes of the name that is being registered. */
type Evaluated = { desk: Desk; ready: Promise<void> };
type SubmittedFlow = { saved?: SavedFlow; keeper: string; pin?: string; delegated?: boolean; clearingFee?: string; until: string; spend: string; nullifier: string; secondNullifier?: string; body: Record<string, unknown> };

/** Bind local recovery to the wallet and market that can read this opening.
 * Keep the (potentially large) epoch key out of activity. */
export async function flowPin(n: Network, address: string): Promise<string> {
  const f = n.flow;
  const scope = [address, n.bridge, n.vault, n.chain, n.instance, n.anchor, f?.keeper, f?.epochKey, f?.base, f?.step, f?.size];
  return hex(new Uint8Array(await crypto.subtle.digest("SHA-256", new TextEncoder().encode(JSON.stringify(scope)))));
}

/** A metered exchange with a separately pinned committee. Independent
 * seats receive only the blinded request. Return concatenated seat shares. */
export type BlindEvaluation = { automatic: true; committee: string; origin?: string } | {
  committee: string;
  params: Uint8Array;
  ticket: string;
  origin?: string;
  evaluate(request: Uint8Array): Promise<Uint8Array>;
};

export class Wallet {
  readonly core: Core;
  /** The module that reads names and notes. One that `proves` has threads, and is closed after it. */
  readonly #noteReader: ((proves?: boolean) => Promise<Desk>) | undefined;
  readonly #evaluating = new WeakSet<Desk>();
  readonly store: Store;
  readonly ask: Ask;
  readonly prove: Prove;
  /** Called whenever the keys are used, to put off the lock. */
  readonly used: () => void;
  /** Whether the pages it serves are the wallet's own, and may know why nothing is shown. Another site is not told: that somebody is too young is an answer too. */
  readonly own: boolean;
  readonly #bucketStore: BucketStore | undefined;
  #account: Account | undefined;
  /** Ask a passkey, by its id, to sign a challenge. Where nobody can, a wallet that asks for one is not made or opened. */
  readonly #assert: ((id: Uint8Array, challenge: Uint8Array) => Promise<SignedAssertion>) | undefined;
  /** The ciphertext of the gated wallet that is open. */
  #passed: string | undefined;
  /** Tickets already leased by this wallet instance, blocking node-driven ticket replay. */
  readonly #usedTickets = new Set<string>();
  /** One change of what is stored at a time. */
  #writes: Promise<unknown> = Promise.resolve();
  constructor(core: Core, store: Store, ask: Ask, prove: Prove, used: () => void = () => {}, own = false, sign?: (id: Uint8Array, challenge: Uint8Array) => Promise<SignedAssertion>, noteReader?: (proves?: boolean) => Promise<Desk>, bucketStore?: BucketStore) {
    this.#bucketStore = bucketStore;
    this.#noteReader = noteReader;
    this.core = core; this.store = store; this.ask = ask; this.prove = prove; this.used = used; this.own = own; this.#assert = sign;
  }

  get account(): Account | undefined { return this.#account; }
  async exists(): Promise<boolean> { return await this.store.get("vault") !== undefined; }

  #write<T>(f: () => Promise<T>): Promise<T> {
    const done = this.#writes.then(f);
    this.#writes = done.catch(() => {});
    return done;
  }

  #stored(): Promise<Sealed | Kept | OfPasskey | Gated | undefined> { return this.store.get("vault") as Promise<Sealed | Kept | OfPasskey | Gated | undefined>; }

  #take(seed: Uint8Array): void { this.#opened(() => this.core.open(seed)); }
  #opened(take: () => void): void {
    take();
    this.#passed = undefined;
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

  /** The wallet that a passkey alone opens, from what it answered to `prfSalt`. What is stored says which passkey to ask. In a page of ours it takes the place of
   *  any wallet that was here. */
  keepPasskey(p: Passkey & { auth: Uint8Array }, replace = false): Promise<void> {
    return this.#write(async () => {
      try {
        const was = await this.#stored();
        if (was?.v === 4) throw new Error("This browser stores a wallet that another passkey opens. Open it, save its recovery code and sign out first.");
        if (!replace && was) throw new Error("There is a vault already.");
        this.core.call({ checkPrfContext: { rp: location.hostname, extensionOrigin: location.protocol === "chrome-extension:" ? location.origin : undefined, salt: p.salt } }, p.auth);
        this.#opened(() => this.core.openPrf(p.prf, p.id));
        try { await this.store.set("vault", ofPasskey(p)); } catch (e) { this.lock(); throw e; }
      } finally { p.prf.fill(0); }
    });
  }
  /** What the passkeys of the site `rp` are asked with. */
  prfSalt(rp: string): Uint8Array { return unhex(this.core.call<string>({ prfSalt: { rp } })); }

  /** In a page of ours: make a wallet that this browser stores and that opens once the passkey `of` has signed. Nothing is stored before it has signed the first time. */
  keepGated(of: AuthorityRegistration): Promise<void> {
    return this.#write(async () => {
      const free = async () => { if (await this.exists()) throw new Error("This browser has a wallet already. Save its recovery code and sign out first."); };
      await free();
      await this.#signed(of);
      await free();
      const seed = random();
      try {
        const v = await sealGated(seed, of);
        await this.store.set("vault", v);
        this.#take(seed);
        this.#passed = v.ciphertext;
      } finally { seed.fill(0); }
    });
  }
  async #signed({ id, xy }: AuthorityRegistration): Promise<void> {
    if (!this.#assert) throw new Error("This wallet cannot ask a passkey to sign.");
    const challenge = random();
    await checkAssertion(xy, challenge, await this.#assert(id, challenge));
  }
  async #unlockGated(v: Gated): Promise<void> {
    await this.#signed(signerOf(v));
    const now = await this.#stored();
    if (now?.v !== 4 || now.ciphertext !== v.ciphertext) throw new Error("Another wallet took this one's place. Try again.");
    const seed = await openHere(v);
    try { this.#take(seed); } finally { seed.fill(0); }
    this.#passed = v.ciphertext;
  }
  /** Whether a passkey is asked before the wallet opens, and whether it also makes the wallet's keys: then there is no recovery code. */
  async asks(): Promise<{ makes: boolean } | undefined> {
    const v = await this.#stored();
    return v?.v === 3 || v?.v === 4 ? { makes: v.v === 3 } : undefined;
  }

  /** In a page of ours: keep `seed` under this browser's own key, in place of any wallet that was here. */
  keep(seed: Uint8Array): Promise<void> {
    return this.#write(async () => {
      if (seed.length !== 32) throw new Error("A seed is 32 bytes.");
      await this.store.set("vault", await sealHere(seed));
      this.#take(seed);
    });
  }
  /** What a page of ours keeps, where it is no passphrase's. */
  async kept(): Promise<Kept | undefined> {
    const v = await this.#stored();
    return v?.v === 2 ? v : undefined;
  }
  /** The recovery code of a wallet that this browser keeps. */
  async backup(): Promise<string> {
    const kept = await this.#stored();
    if (kept?.v === 3) throw new Error("This wallet has no recovery code: its passkey opens it.");
    // What the passkey was asked for is this too: the code is the wallet.
    if (kept?.v === 4 && (!this.#account || this.#passed !== kept.ciphertext)) throw new Error("The wallet is locked.");
    if (!kept || kept.v === 1) throw new Error("This wallet showed its recovery code when it was made, and does not show it again.");
    const seed = await openHere(kept);
    try { return await backupOf(seed); } finally { seed.fill(0); }
  }

  /** The passkey that the wallet asks for, and whether it needs nothing beside it. */
  async passkey(): Promise<{ passkey: Sealed["passkey"] | null; alone: boolean; stored?: boolean }> {
    const v = await this.#stored();
    if (v?.v === 4) return { passkey: null, alone: true, stored: true };
    return { passkey: v && "passkey" in v ? v.passkey ?? null : null, alone: v?.v === 3 };
  }

  async unlock(passphrase: string, prf?: string | Uint8Array, auth?: string | Uint8Array): Promise<void> {
    const sealed = await this.#stored();
    if (!sealed || sealed.v === 2) throw new Error("Set the wallet up first: open it from the toolbar.");
    if (sealed.v === 4) return this.#unlockGated(sealed);
    if (sealed.v === 3) {
      if (prf === undefined) throw new Error("This wallet opens with its passkey.");
      if (!auth) throw new Error("Missing authenticator data.");
      this.core.call({ checkPrfContext: { rp: location.hostname, extensionOrigin: location.protocol === "chrome-extension:" ? location.origin : undefined, salt: Uint8Array.from(atob(sealed.passkey.salt), c => c.charCodeAt(0)) } }, typeof auth === "string" ? unhex(auth) : auth);
      return this.#opened(() => this.core.openPrf(typeof prf === "string" ? unhex(prf) : prf, idOf(sealed)));
    }
    this.#take(await open(sealed, passphrase, typeof prf === "string" ? unhex(prf) : prf));
  }

  /** Wipe the keys and close any warm prover session/worker. */
  lock(): Promise<void> { this.#account = undefined; this.#passed = undefined; this.core.lock(); return Promise.resolve(this.prove.close?.()); }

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
    const said = (n: Network | undefined, k: keyof Network) => { const v = n?.[k]; return v === undefined ? null : Array.isArray(v) ? v.join("\n") || "none" : typeof v === "object" && v !== null ? JSON.stringify(v) : v ?? "none"; };
    const diff = ([...new Set([...Object.keys(now ?? {}), ...Object.keys(next)])] as (keyof Network)[]).map(k => ({ field: k, from: said(now, k), to: said(next, k) ?? "none" })).filter(d => d.from !== d.to && !(d.from === null && d.to === "none"));
    if (!diff.length) return true;
    if (await this.ask<boolean>("network", { diff, anchor }) !== true) return false;
    await this.#write(async () => { await this.store.set("permissions", {}); await this.store.set("network", next); });
    if (now?.syncMirrors && this.#account) this.lock();
    return true;
  }

  /** Pin the network that the node at `url` is of, when the user has seen it. The wallet goes on asking that very URL, whatever the node calls itself. */
  async connect(url: string): Promise<boolean> {
    const node = new Node(url);
    const [net, status] = await Promise.all([node.network(), node.status().catch(() => undefined)]);
    const l1Proofs = net.l1Proofs ?? net.l1_proofs ?? status?.l1_proofs;
    const proved = settlementMethod(net, status) === "proof" ? true : undefined;
    if (!proved && (status?.settled_by !== undefined || status?.l1Proved !== undefined))
      throw new Error("The node does not report consistent proof settlement.");
    const parsed = networkOf({ ...net, ...(proved !== undefined ? { proved } : {}), ...(l1Proofs ? { l1Proofs } : {}), sequencer: node.url });
    const transport = await transportStatus(parsed.sequencer, parsed.relays, parsed.onionGateway, { vault: parsed.vault, anchor: parsed.anchor });
    const pinned = transport.mode === "onion" && transport.gateway !== parsed.sequencer
      ? { ...parsed, onionGateway: transport.gateway }
      : parsed;
    return this.setNetwork(pinned);
  }

  async #allow(origin: string, method: Method): Promise<void> {
    if (allowed(await this.permissions(), origin, method, Date.now())) return;
    if (await this.ask<boolean>("permission", { origin, method }) !== true) throw new Error(DECLINED);
    await this.#write(async () => {
      const p = await this.permissions();
      await this.store.set("permissions", { ...p, [origin]: { ...p[origin], [method]: Date.now() } });
    });
  }

  /** Reopen a browser-kept (`v === 2`) wallet if no account is loaded in this worker yet. */
  async reopenKept(): Promise<Account | undefined> {
    if (this.#account) return this.#account;
    const kept = await this.kept();
    if (!kept) return undefined;
    const seed = await openHere(kept);
    try { this.#take(seed); } finally { seed.fill(0); }
    return this.#account;
  }

  async #unlocked(origin: string): Promise<Account> {
    await this.reopenKept();
    if (!this.#account) {
      if (!await this.exists()) throw new Error("Set the wallet up first: open it from the toolbar.");
      const attempt: Attempt = async x => {
        const { passphrase, prf, auth } = x as { passphrase?: string; prf?: string | Uint8Array; auth?: string | Uint8Array };
        await this.unlock(String(passphrase ?? ""), prf, auth);
      };
      await this.ask("unlock", { origin, ...await this.passkey() }, attempt);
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
      case "holdsKey": await this.#unlocked(origin); return this.holdsKey(r.key, r.nonce);
      // Another site's word for it is not taken: its account gets its next key first, which is right whoever made it.
      case "madeOneTime": await this.#unlocked(origin); if (this.own) await this.madeOneTime(); return null;
      // The key of a device is in the terms of its wallet of three, which whoever has them reads. A new one is one more tree that this wallet keeps count of.
      case "portDevice": await this.#allow(origin, "signPqLeg"); await this.#unlocked(origin); return this.portDevice();
      case "portDevices": await this.#unlocked(origin); return this.portDevices();
      case "verifyZodaLight": {
        const pinned = (await this.network())?.anchor;
        if (!pinned) throw new Error("No committee is pinned in the wallet's settings.");
        return this.core.call({ verifyLight: { anchor: pinned } }, unhex(String(r.package)));
      }
      case "verifyRecovery": return this.core.call({ recovery: r.recovery });
      case "receive":
        await this.#allow(origin, "receive");
        await this.#unlocked(origin);
        return this.#receiving(r.nonce);
      case "notes":
      case "syncedNotes":
        await this.#allow(origin, "viewNotes");
        await this.#unlocked(origin);
        return r.method === "syncedNotes" ? this.#synced(r.of, r.sync) : this.holdings(r.of);
      case "scanNotes":
        await this.#allow(origin, "viewNotes");
        await this.#unlocked(origin);
        return this.core.call({ scan: { records: r.records, scope: r.scope } });
      case "claims":
        await this.#allow(origin, "viewNotes");
        await this.#unlocked(origin);
        return this.claims(r.of);
      case "pieces":
        await this.#allow(origin, "viewNotes");
        await this.#unlocked(origin);
        return this.pieces(r.pieces);
      case "requestDisclosure": return this.#disclose(origin, r.about);
      case "credentials":
        await this.#allow(origin, "credentials");
        await this.#unlocked(origin);
        return this.summaries();
      case "enroll":
        await this.#allow(origin, "credentials");
        await this.#unlocked(origin);
        return this.enroll(r.attrs);
      case "present":
        await this.#allow(origin, "credentials");
        await this.#unlocked(origin);
        return this.#present(origin, JSON.parse(JSON.stringify({ policy: r.policy, act: r.act, ...(r.boundAccount ? { boundAccount: r.boundAccount } : {}) })) as { policy: Policy; act: Act; boundAccount?: string });
      case "sign": return this.#sign(origin, r);
      default: throw new Error("Not a request this wallet knows.");
    }
  }

  async #sign(origin: string, r: PageRequest & { method: "sign" }): Promise<unknown> {
    // A copy: what is reviewed is what is signed.
    const request = JSON.parse(JSON.stringify(r.request)) as typeof r.request;
    const kind = Object.keys(request)[0] ?? "";
    if (kind === "present") throw new Error("Not a request this wallet knows.");
    // A Solana transaction does not say which cluster it is for, so whoever asks has to.
    if ((kind === "transaction" || kind === "custody" || r.chain !== undefined) && !(CHAINS as readonly (string | undefined)[]).includes(r.chain))
      throw new Error(r.chain === undefined ? "This wallet signs for Solana test networks only, and the site does not say which network the transaction is for." : "This wallet signs for Solana test networks only.");
    await this.#allow(origin, METHOD_OF[kind] ?? "signPqLeg");
    const { address } = await this.#unlocked(origin);
    if (r.account !== address) throw new Error("Unknown account.");
    return this.#approved(origin, request, r.chain);
  }

  /** What the wallet's own page asks for. It is read, shown and approved as a site's request is; the site is the wallet. */
  async approve(request: Record<string, unknown>): Promise<Record<string, unknown>> {
    await this.#unlocked(OWN);
    return this.#approved(OWN, JSON.parse(JSON.stringify(encode(request))) as Record<string, unknown>);
  }

  async directoryQuote(): Promise<DirectoryQuote> {
    const network = await this.network();
    if (!network || !this.#noteReader) throw new Error("Open the embedded wallet for this network.");
    const reader = await this.#noteReader();
    if (this.#evaluating.has(reader)) throw new Error("A registration is already in progress.");
    return (await directoryTerms(this.core, reader, network)).quote;
  }

  /** An embedded wallet keeps its blind and the approved owner job in
   * the same names reader. No caller-supplied function sees the job. */
  async approveEvaluatedName(request: Record<string, unknown>, exchange: BlindEvaluation): Promise<Record<string, unknown>> {
    await this.#unlocked(OWN);
    if (!this.#noteReader || Object.keys(request).length !== 1 || !request.name) throw new Error("No local directory reader.");
    const req = JSON.parse(JSON.stringify(encode(request))) as Record<string, unknown>;
    const { name: handle, origin: reqOrigin, v2 } = req.name as { name: string; origin?: string; v2: Record<string, unknown> };
    if (!v2 || !["web_attested", "global_handle"].includes(String(v2.mode)) ||
        v2.toprfKeyCommit !== exchange.committee || (v2.mode === "web_attested") !== !!exchange.origin ||
        (reqOrigin !== undefined && reqOrigin !== exchange.origin))
      throw new Error("Wrong committee or origin for this name.");
    if (exchange.origin && reqOrigin === undefined) (req.name as Record<string, unknown>).origin = exchange.origin;
    const net = await this.network();
    if (!net) throw new Error("No network is pinned.");
    const reader = await this.#noteReader(true);
    if (this.#evaluating.has(reader)) throw new Error("This reader is already evaluating another name.");
    const locator = exchange.origin ? { kind: "WebAttested", handle, origin: exchange.origin } : { kind: "GlobalHandle", handle };
    this.#evaluating.add(reader);
    const unchanged = async () => {
      const current = await this.network();
      if (current?.instance !== net.instance || current.vault !== net.vault) throw new Error("The pinned directory changed.");
    };
    try {
      if ("automatic" in exchange) {
        const info = await directoryTerms(this.core, reader, net);
        if (info.quote.committee !== exchange.committee || (exchange.origin ? !info.quote.web : info.quote.lamports === "0"))
          throw new Error("This registration is unavailable under the current directory terms.");
        // The committee takes seconds, in which the user reads what they are to approve. It is told no name, and what it answers is used only once they have.
        const ready = evaluateName(reader, net, info, locator).then(unchanged);
        ready.catch(() => {});
        try { return await this.#approved(OWN, req, undefined, { desk: reader, ready }); }
        // Its next answer would find the reader closed.
        finally { await ready.catch(() => {}); }
      }
      const blind = reader.call<{ step: string }>({ v2: { begin: {
        instance: net.instance, locator, random: hex(crypto.getRandomValues(new Uint8Array(32))), committee: exchange.committee, token: exchange.ticket,
      } } }, exchange.params);
      if (blind.ok.step !== "blind") throw new Error("No blind request.");
      const shares = await exchange.evaluate(blind.blob);
      if (reader.call<{ step: string }>({ v2: "unblind" }, shares).ok.step !== "ready")
        throw new Error("Incomplete directory evaluation.");
      await unchanged();
      return await this.#approved(OWN, req, undefined, { desk: reader, ready: Promise.resolve() });
    } finally {
      this.#evaluating.delete(reader);
      reader.call({ v2: "cancel" });
      reader.close();
    }
  }

  // The page and the signing wallet have separate encrypted stores. Before
  // sending an order, leave just its identifiers here until the page has
  // durably recorded them beside the terms. This never submits a request.
  async #flowReceipt(origin: string, id: unknown, change?: SubmittedFlow | null, intent?: unknown, inspect = false): Promise<Record<string, unknown>> {
    if (typeof id !== "string" || !/^[0-9a-f-]{36}$/.test(id)) throw new Error("Invalid order receipt identifier.");
    const network = await this.network(), account = this.account;
    if (!network || !account) throw new Error("No open wallet and pinned network.");
    const scope = new TextEncoder().encode(JSON.stringify([origin, account.address, network.vault]));
    const store = this.lists(), key = "flow-receipts/" + hex(new Uint8Array(await crypto.subtle.digest("SHA-256", scope)));
    const archive = key + "/" + id;
    if (inspect) {
      const saved = await store.get(archive) as SavedFlow | undefined;
      if (!saved) return {};
      const outcome = await readFlow(this.core, network, saved);
      if (account.address !== this.account?.address || (await this.network())?.vault !== network.vault ||
          outcome.intent !== saved.statement.slice(192, 256)) throw new Error("The order or wallet changed.");
      // Retire only this exact pending packet. A new order with the same
      // terms can occupy the same slot by the time the read finishes.
      if (outcome.state === "credited" || outcome.state === "entitled") {
        await navigator.locks.request(saved.pendingKey, async () => {
          const pending = await store.get(saved.pendingKey) as SubmittedFlow | null;
          if (pending?.spend.slice(0, 384) === saved.statement) await store.set(saved.pendingKey, null);
        });
      }
      return { outcome, order: saved.order, keeperPin: saved.keeperPin, nullifier: saved.statement.slice(64, 128),
        ...(saved.two ? { secondNullifier: saved.statement.slice(128, 192) } : {}) };
    }
    return navigator.locks.request(key, async () => {
      const entries = (await store.get(key) ?? {}) as Record<string, Record<string, unknown>>;
      const saved = entries[id];
      const pin = change?.pin ?? saved?.pin;
      if (pin && pin !== await flowPin(network, account.address)) throw new Error("The pinned flow market changed.");
      if (change === undefined) {
        if (!saved) return {};
        const { intent, nullifier, secondNullifier, until } = saved;
        return { intent, nullifier, secondNullifier, until };
      }
      if (saved && pin && (saved.intent !== (change ? change.spend.slice(192, 256) : intent) || (change && saved.pin !== change.pin))) {
        throw new Error("The receipt belongs to another order.");
      }
      if (change?.saved) {
        const old = await store.get(archive) as SavedFlow | undefined;
        if (old && old.statement !== change.saved.statement) throw new Error("The receipt belongs to another order.");
        if (!old) await store.set(archive, { ...change.saved, keeperPin: change.pin });
      }
      if (!saved && change === null) return {};
      if (change === null) delete entries[id];
      else entries[id] = { intent: change.spend.slice(192, 256), nullifier: change.nullifier, secondNullifier: change.secondNullifier, until: change.until, pin: change.pin };
      await store.set(key, entries);
      return {};
    });
  }

  async #approved(origin: string, request: Record<string, unknown>, chain?: string, reader?: Evaluated): Promise<Record<string, unknown>> {
    // Offline zero-round-trip Lattice TIBE sealing via `prover-wasm` (`SSQTIBE1`, 0 B in `wallet.wasm`).
    if ("sealTibe" in request) {
      if (Object.keys(request).length !== 1) throw new Error("Not a request this wallet knows.");
      const spec = request.sealTibe as Record<string, unknown> | null;
      if (!spec || typeof spec !== "object" || Array.isArray(spec)) throw new Error("Invalid Lattice TIBE sealing request.");
      const network = await this.network();
      if (!network?.tibeMasterPk) throw new Error("This network does not advertise a Lattice TIBE master public key.");
      if ("holds" in spec) {
        return this.#sealTibeEnvelope(origin, network, spec.holds as Record<string, unknown>, spec.epoch as bigint | number | string | undefined, spec.seq as bigint | number | string | undefined);
      }
      const laneHex = String(spec.lane ?? ""), anchorHex = String(spec.anchor ?? "");
      const payerHex = typeof spec.payer === "string" ? spec.payer : this.#account?.publicKey ?? "";
      const ptHex = String(spec.plaintext ?? "");
      if (!payerHex || !/^(?:[0-9a-f]{2})+$/.test(ptHex)) throw new Error("Invalid Lattice TIBE order sealing parameters.");
      const sealed = await sealOfflineOrderWithTibe(this.prove, network.tibeMasterPk, {
        laneHex, anchorHex, payerHex, plaintext: unhex(ptHex), seed: random(),
      });
      return {
        mode: "lattice_tibe",
        lane: sealed.laneHex,
        ticket: sealed.ticket,
        mpkDigest: network.tibeMasterPk.mpkDigest,
        id: hex(sealed.idBytes),
        aad: hex(sealed.aad),
        ciphertext: hex(sealed.ciphertext),
      };
    }
    // The page can check evidence but has no keys. Prefer zero-round-trip offline Lattice TIBE
    // (`SSQTIBE1` in `prover-wasm`, 0 B in `wallet.wasm`) when `tibeMasterPk` is advertised without
    // legacy GGM tickets; otherwise obtain a single-use GGM ticket lease on the pinned node.
    if ("submitSealedEnvelope" in request) {
      if (Object.keys(request).length !== 1) throw new Error("Not a request this wallet knows.");
      const envelope = request.submitSealedEnvelope as Record<string, unknown> | null;
      if (!envelope || typeof envelope !== "object" || Array.isArray(envelope) || !envelope.holds || Object.keys(envelope).length !== 1) {
        throw new Error("A sealed envelope request must provide only holds and must not supply a ticket lease or nonce.");
      }
      const network = await this.network();
      if (network?.tibeMasterPk && !network.tickets) {
        return this.#sealTibeEnvelope(origin, network, envelope.holds as Record<string, unknown>);
      }
      if (!network?.tickets) throw new Error("This network does not issue sealed tickets.");
      const nonce = hex(crypto.getRandomValues(new Uint8Array(32))), owner = this.core.call<string>({ ticketOwner: { nonce } });
      const { slab, ticket, columns, by, lease } = await new Node(network.sequencer).ticket(owner);
      if (lease?.owner !== owner) throw new Error("The node did not lease this ticket to the wallet.");
      if (!Number.isSafeInteger(ticket) || ticket < 0 || !slab || typeof slab !== "object") {
        throw new Error("The node returned a malformed sealed ticket.");
      }
      const ticketKey = `${network.vault}/${String(slab.epoch ?? "")}/${String(slab.slab ?? "")}/${ticket}`;
      if (this.#usedTickets.has(ticketKey)) throw new Error("The node offered a sealed ticket that this wallet already used.");
      this.#usedTickets.add(ticketKey);
      request = { submitSealedEnvelope: { holds: envelope.holds, slab, by: by ?? null, ticket, columns, token: null, lease, nonce } };
    }
    if (request.launchPlace || request.launchClose) {
      // The first names the wallet's account in a launch, which is made so that nobody else knows whose it is. The second pays the wallet's own notes.
      if (!this.own && origin !== OWN) throw new Error("A site does not see which pockets of a launch are this wallet's.");
      const [kind, { made, ...of }] = Object.entries(request)[0] as [string, Record<string, unknown>];
      const told = this.core.call<Record<string, unknown>>({ [kind]: { ...of, pins: await this.pins() } });
      // The wallet has just made that account, so nothing was signed for it. Of one that it finds there it does not know that.
      if (made === true) await this.#write(() => alone(async () => {
        const all = (await this.store.get("signed") ?? {}) as SignedFor;
        all[(await this.network())!.vault + "/" + String(told.signer)] ??= {};
        await this.store.set("signed", all);
      }));
      return told;
    }
    if (request.flowReceipt && Object.keys(request).length === 1) {
      const { id, recorded, intent, inspect } = request.flowReceipt as { id: unknown; recorded?: boolean; intent?: unknown; inspect?: boolean };
      return this.#flowReceipt(origin, id, recorded === true ? null : undefined, intent, inspect === true);
    }
    if (request.submitFlowOrder) {
      const flow = request.submitFlowOrder as Record<string, unknown>, network = await this.network(), account = this.account;
      if (!network?.flow || !account) throw new Error("No open wallet and pinned flow keeper.");
      const { receiptId, receiptPin, retryIntent } = flow;
      // Local bookkeeping, never part of the order or its proof.
      delete flow.receiptId;
      delete flow.receiptPin;
      delete flow.retryIntent;
      const pin = flow.useKeeper === true ? await flowPin(network, account.address) : undefined;
      if (receiptPin !== undefined && receiptPin !== pin) throw new Error("The pinned flow market changed.");
      const remember = async (order: SubmittedFlow) => {
        // Keep the old lookup key. Switching proof receivers cannot turn a
        // pending spend into permission to sign another order. After the
        // six 32-byte words of Spend, a recursive proof starts SSQZKU1P.
        const recursive = order.spend.slice(384, 400) === "5353515a4b553150";
        if (recursive !== (flow.recursiveSpend === true)) throw new Unconfirmed("Different spend proof for this order.");
        if (retryIntent !== undefined && retryIntent !== order.spend.slice(192, 256)) throw new Unconfirmed("A different order is pending.");
        if (pin) {
          const current = await this.network();
          if (!current || !this.account || await flowPin(current, this.account.address) !== pin || (order.pin && order.pin !== pin)) {
            throw new Unconfirmed("The wallet, network, keeper or epoch key changed.");
          }
          order.pin = pin;
        }
        if (receiptId !== undefined) await this.#flowReceipt(origin, receiptId, order);
      };
      // A change of keeper or key must find the old spend before authorizing
      // another. Older wallets included both in the journal address.
      const address = async (market: Network["flow"] | null) => {
        const terms = [origin, account.address, network.vault, network.anchor, market, flow.collectForMe === true ? "delegate" : flow.useKeeper === true, flow.tradeNow === true ? "trade_now" : "private", flow.sell, flow.amount, flow.least, flow.to ?? null, (flow.gate as { policy?: unknown } | undefined)?.policy ?? null];
        return "pending-flow/" + hex(new Uint8Array(await crypto.subtle.digest("SHA-256", new TextEncoder().encode(JSON.stringify(terms)))));
      };
      const key = await address(null);
      const store = this.lists();
      const submit = async () => {
        const held = await store.get(key) as SubmittedFlow | null | undefined;
        if (held) return this.#submitFlow(store, key, held, true, remember);
        const old = await address(network.flow), earlier = await store.get(old) as SubmittedFlow | null | undefined;
        if (earlier) return this.#submitFlow(store, old, earlier, true, remember);
        if (retryIntent !== undefined) throw new Unconfirmed("The wallet has no pending packet for this order.");
        return this.#authorize(origin, request, chain, { store, key, remember });
      };
      return navigator.locks.request(key, submit);
    }
    return this.#authorize(origin, request, chain, undefined, reader);
  }

  /** Seal `holds` completely offline in 0 network round-trips via `prover-wasm`'s `SSQTIBE1` sealer (`0 B` in `wallet.wasm`). */
  async #sealTibeEnvelope(
    origin: string,
    network: Network,
    holds: Record<string, unknown>,
    epoch: bigint | number | string = 0n,
    seq: bigint | number | string = 0n,
  ): Promise<Record<string, unknown>> {
    const mpk = network.tibeMasterPk!;
    const payload = encodeSealedPayload(holds);
    const nonce = random();
    const idBytes = tibeBatchIdBytes(network.vault, epoch, seq, hex(nonce));
    const aad = concat([new TextEncoder().encode("ssq/tibe-env/v1"), unhex(network.vault)]);
    const review = reviewSealedHolds(holds, mpk, payload, idBytes);
    let done!: () => void;
    const work = new Promise<void>(r => { done = r; });
    try {
      const shown = await this.ask<string>("intent", { origin, review, network: network.name, proves: true, presents: false, submitsFlow: false }, undefined, work);
      if (shown !== review.shown) throw new Error(DECLINED);
      const ciphertext = await sealOfflineWithTibe(this.prove, mpk, { idBytes, aad, plaintext: payload, seed: random() });
      return {
        mode: "lattice_tibe",
        envelope: hex(ciphertext),
        mpkDigest: mpk.mpkDigest,
        id: hex(idBytes),
        aad: hex(aad),
      };
    } finally { done(); }
  }

  /** Ask the owner what to do when a private flow order's wait has run out. No node decides this. */
  async askFlowWait(details: { nonPublic: number; publicMaker: number; needed: number; expired: boolean }): Promise<"wait" | "trade_now" | "take_back" | null> {
    const answer = await this.ask<"wait" | "trade_now" | "take_back" | null>("flowWait", details);
    return answer === "wait" || answer === "trade_now" || answer === "take_back" ? answer : null;
  }

  async #submitFlow(store: Store, key: string, order: SubmittedFlow, recovering: boolean, remember: (order: SubmittedFlow) => Promise<void>): Promise<Record<string, unknown>> {
    const net = await this.network(), current = net?.flow;
    if (!net || !current) throw new Error("No pinned flow market.");
    if (current.keeper !== order.keeper || current.epochKey !== order.body.epochKey) {
      throw new Error("The pinned flow keeper or epoch key changed. Check the original order after it expires.");
    }
    await remember(order);
    const node = new Node(current.keeper === net.sequencer ? await privateNodeUrl(net) : current.keeper);
    const receipt = (settled: unknown) => ({
      spend: order.spend, nullifier: order.nullifier, secondNullifier: order.secondNullifier, until: order.until, clearingFee: order.clearingFee ?? "0", settled,
    });
    if (recovering) {
      const state = await node.state().catch(e => {
        if (order.pin && e instanceof Unanswered) throw new Unconfirmed(e.message);
        throw e;
      });
      const escrowCm = order.spend.slice(192, 256);
      if (order.pin) {
        // The node's list can stop a retry. It cannot establish a payout.
        if (!state.of || !state.light) return receipt({ unanswered: true });
        const checked = this.core.call<{ seq: string; postState: string }>({ verifyLight: { anchor: net.anchor } }, unhex(state.light));
        if (checked.postState !== state.commitment || BigInt(checked.seq) + 1n !== BigInt(state.batches) ||
            state.pendingFlowSettles?.some(c => c.escrowCm === escrowCm) ||
            [order.nullifier, order.secondNullifier].some(n => n && (state.of!.spent.includes(n) || state.openedNotes?.includes(n)))) {
          return receipt({ unanswered: true });
        }
      }
      // A cleared order has already spent its inputs, but its owner can still collect both outputs.
      if (!order.pin && state.pendingFlowSettles?.some(c => c.escrowCm === escrowCm)) {
        await store.set(key, null);
        return receipt({ pendingSelfSettle: true, escrowCm });
      }
      const waiting = state.window.find(w => w.intent === escrowCm);
      if (waiting) {
        if (waiting.until !== order.until) return receipt({ unanswered: true });
        await store.set(key, null);
        return receipt(waiting.shut ? { shut: true } : { waits: true });
      }
      // Expiry only rules out a fresh offer. A spend or a missing
      // listing cannot establish the fate of this particular packet.
      // An empty window cannot tell us whether the node still has the
      // first request. Recovery is read-only for every collection mode.
      return receipt({ unanswered: true });
    }
    // The compact evidence was written separately before the first POST.
    const { saved, ...packet } = order;
    await store.set(key, packet);
    try {
      const settled = await node.desk(order.delegated ? "/swap/keeper" : "/swap", order.body, net.vault);
      await store.set(key, null);
      return receipt(settled);
    } catch (e) {
      // /swap carries a FlowCurve spend and admission. The ledger rejects these
      // inside epoch envelopes. Keep the exact packet for reconciliation, even
      // on a V3 network, and never replace a private spend with a public order.
      if (e instanceof Unanswered) return receipt({ unanswered: true });
      throw e;
    }
  }

  async #authorize(origin: string, request: Record<string, unknown>, chain?: string, journal?: { store: Store; key: string; remember: (order: SubmittedFlow) => Promise<void> }, reader?: Evaluated): Promise<Record<string, unknown>> {
    const pins = await this.pins(), name = (await this.network())?.name ?? null;
    if ("portExit" in request) {
      if (Object.keys(request).length !== 1 || !navigator.locks) throw new Error("A port withdrawal requires exclusive access to its signing history.");
      const input = request.portExit as PortRequest, account = this.account, net = await this.network();
      const current = async () => {
        const now = await this.network();
        if (!account || this.account !== account || JSON.stringify(now) !== JSON.stringify(net))
          throw new Error("The wallet or network changed. Review the withdrawal again.");
      };
      const prepare = (shown?: string) => preparePortExit(this.core, this.store, net, pins, input, current, shown);
      const { review } = await prepare();
      const shown = await this.ask<string>("intent", { origin, review, network: name });
      if (!shown || shown !== review.shown) throw new Error(DECLINED);
      return this.#write(() => alone(async () => {
        await current();
        const { portExit } = await prepare(shown);
        await current();
        return this.core.call<Record<string, unknown>>({ authorize: { request: { portExit }, pins, shown, random: random() } });
      }));
    }
    const op = (request.custody as { operation?: Record<string, unknown> } | undefined)?.operation;
    if (op?.postProgram !== undefined) {
      const n = await this.network();
      if (!this.own || chain !== "solana:localnet" || !n || !isLoopbackUrl(n.rpc) || !isLoopbackUrl(n.sequencer) ||
          n.proved !== true || n.l1Proofs?.room !== "custody-span" || n.vault !== pins.vault || n.solana !== pins.solana)
        throw new Error("Paid program entries require the embedded wallet on a local custody span.");
    }
    if (request.settleFlowOrder) {
      // Ask for the public list, never an individual escrow. The wallet verifies the
      // entire list against the account opening before computing either payout.
      const order = request.settleFlowOrder as { of?: { account?: string } };
      const address = order.of?.account, anchor = pins.anchor;
      const net = await this.network(), flow = pins.flow as Network["flow"];
      if (!net || !address || !anchor || !flow) throw new Error("No pinned flow account.");
      const node = new Node(flow.keeper === net.sequencer ? await privateNodeUrl(net) : flow.keeper);
      const cursor = this.core.call<string>({ bucketCursor: { anchor, address } });
      const [state, b] = await Promise.all([node.state(), this.#buckets(net, node, cursor)]);
      if (state.of?.account !== address || !state.flowPendingBase || !state.pendingFlowSettles?.length || !b.account?.escape.self) {
        throw new Error("No pending clearing with a certified account opening.");
      }
      const pending = { account: { address, opening: b.account.escape.self, held: null }, package: b.account.package_hex,
        notes: b.notes_hex, base: state.flowPendingBase, entries: state.pendingFlowSettles };
      request = { ...request, settleFlowOrder: { ...order, pending } };
    }
    const openingTab = request.payWordOpen as { expirySlot: string } | undefined;
    const issue = request.payWordTick as { expirySlot: string; currentSlot: string } | undefined;
    const settle = request.payWordSettle as { currentSlot: string } | undefined;
    if (issue || settle) (issue ?? settle)!.currentSlot = await this.#slot();
    if (openingTab && BigInt(openingTab.expirySlot) <= BigInt(await this.#slot())) throw new Error("Choose a future expiry slot.");
    const update = request.update as Record<string, unknown> | undefined;
    if (update) {
      await this.#knows(update);
      // A capped approval binds its last slot. Honor an earlier caller
      // deadline and never move it while the approval dialog is open.
      update.maxFee ??= update.fee;
      // What goes through Solana's queue takes longer than the way through a node. No other page has a signature that lives so long.
      const now = BigInt(await this.#slot()), asked = BigInt(String(update.until ?? 0));
      const last = now + (origin === OWN || this.own ? asked > now + FORCED_FOR ? FORCED_FOR : asked > now + SIGNED_FOR ? asked - now : SIGNED_FOR : SIGNED_FOR);
      const requested = BigInt(String(update.until ?? 0));
      update.until = String(requested === 0n || last < requested ? last : requested);
    }
    const port = request.port as Record<string, unknown> | undefined;
    if (port) await this.#knowsPort(port);
    let nameV2: Record<string, unknown> | undefined;
    if (request.name && typeof request.name === "object" && !Array.isArray(request.name) && "v2" in request.name) {
      const { v2, ...plain } = request.name as Record<string, unknown>;
      if (!v2 || typeof v2 !== "object" || Array.isArray(v2)) throw new Error("Invalid directory v2 options.");
      nameV2 = v2 as Record<string, unknown>;
      const mode = typeof nameV2.mode === "string" ? nameV2.mode : "scoped_public";
      request = { ...request, name: { ...plain, mode } };
    }
    const review = this.core.call<Review>({ review: { request, pins } });
    // A proof authorizes a spend of a note, the taking of a name and the move of a piece, and shows what is shown of a credential. It is made here and now, while the user looks on.
    const kind = Object.keys(request)[0] ?? "", presents = kind === "present", proves = presents || (METHOD_OF[kind] === "spendNotes" && kind !== "payWordTick") || kind === "name" || kind === "piece" || kind === "frozenExit";
    if ((kind === "transaction" || kind === "custody") && review.refused === null) await this.#onPinned(review, chain, origin === OWN || this.own);
    let done!: () => void;
    const work = new Promise<void>(r => { done = r; });
    // A private order's proof takes seconds. In the wallet's own page it begins while the user reads the review that it is made for. It leaves this wallet only with their approval of that very
    // text, and is dropped without it.
    const ahead = kind === "submitFlowOrder" && review.refused === null && (this.own || origin === OWN) ? (() => {
      const signed = this.core.call<Record<string, unknown>>({ authorize: { request, pins, shown: review.shown, random: random() } }), job = this.core.takeJob();
      if (!job) throw new Error("No flow proof was prepared.");
      const proved = this.prove(job);
      proved.catch(() => {});
      return { signed, proved };
    })() : undefined;
    try {
      // An order that cleared is settled without another question, in the wallet's own page: the user approved whom it pays and at what limit, and this names nobody else and spends nothing.
      const shown = kind === "settleFlowOrder" && review.refused === null && (this.own || origin === OWN) ? review.shown : await this.ask<string>("intent", {
        origin, review, network: name, proves, presents, submitsFlow: kind === "submitFlowOrder", paysNotes: kind === "shieldedPay",
      }, undefined, proves ? work : undefined);
      if (review.refused !== null && presents && !this.own && origin !== OWN) throw new Error(DECLINED);
      if (review.refused !== null) throw new Error(presents || this.own || origin === OWN ? review.refused.charAt(0).toUpperCase() + review.refused.slice(1) + "." : "Blind signing refused: " + review.refused + ".");
      if (shown !== review.shown) throw new Error(DECLINED);
      if (kind === "launchTurn") return await this.#launchTurn(request.launchTurn as LaunchTurn, pins, shown);
      const what = update?.what as Record<string, unknown> | undefined;
      const network = what?.shield || what?.shieldReturn ? await this.network() : undefined;
      const detection = network?.syncMirrors && network.vault === pins.vault ? await this.#plan(network) : undefined;
      const authorize = () => this.core.call<Record<string, unknown>>({ authorize: { request, pins, shown, random: random() } });
      if ((openingTab || issue) && BigInt(await this.#slot()) >= BigInt((openingTab ?? issue)!.expirySlot)) throw new Error("This tab has expired.");
      if (update && BigInt(await this.#slot()) > BigInt(String(update.until))) throw new Error("This fee approval has expired. Review the payment again.");
      if (kind === "sealedBasket") {
        const order = request.sealedBasket as { lane: string; anchor: string; pair: number };
        const n = await this.network();
        if (!n) throw new Error("No network is pinned.");
        const live = await new Node(n.sequencer).slotKeys();
        if (live.lane_hex !== order.lane || live.anchor_hex !== order.anchor || live.pair !== order.pair) {
          throw new Error("The approved round ended. Review a new order before sealing.");
        }
      }
      const signed = update || port ? await this.#write(() => alone(async () => {
        const all = update ? await this.#knows(update) : await this.#knowsPort(port!), signed = authorize();
        await this.#keepUses(all, signed.uses as Use[]);
        return signed;
      })) : kind === "frozenExit" ? await this.#write(() => alone(async () => {
        // Enforce single-use on one-time keys across frozen-vault withdrawals (one-time-keys.md):
        // key persistent records by `(vault, vk)` (never caller-supplied address!), refuse any
        // second destination BEFORE signing, and name the previously signed address on conflict.
        const fx = request.frozenExit as { to: string; account?: { address: string; oneTime?: boolean; vk?: string | null; nonce?: string | null } | null; links?: string[] | null };
        const vault = String(pins.vault ?? "");
        const prev = (await this.store.get("frozen-exit-otk") ?? {}) as Record<string, { to: string; auth: Record<string, unknown> }>;
        const fmtDest = (h: string) => /^[0-9a-f]{64}$/i.test(h) ? base58(h) : h;
        let cachedAcc: Record<string, unknown> | undefined;
        let accVkKey: string | undefined;
        let nextAccount = fx.account ?? null;
        if (fx.account?.oneTime) {
          const vkHex = (typeof fx.account.vk === "string" && /^[0-9a-f]{64}$/i.test(fx.account.vk))
            ? fx.account.vk.toLowerCase()
            : (await this.oneTimeKey()).toLowerCase();
          accVkKey = `${vault}:vk:${vkHex}`;
          const old = prev[accVkKey];
          if (old && old.to !== fx.to) {
            throw new Error(`This one-time key already signed a frozen-vault withdrawal to ${fmtDest(old.to)}. A one-time key must never sign two destinations; retry with ${fmtDest(old.to)}.`);
          }
          if (old) {
            cachedAcc = old.auth;
            nextAccount = null;
          }
        }
        const cachedLinks: Record<string, unknown>[] = [];
        let remainingLinkSeeds: string[] | null = null;
        if (Array.isArray(fx.links) && fx.links.length) {
          const freshSeeds: string[] = [];
          for (const seed of fx.links) {
            const info = this.core.call<{ address: string; key: string }>({ link: { vault, seed } });
            const lk = `${vault}:vk:${info.key.toLowerCase()}`;
            const old = prev[lk];
            if (old && old.to !== fx.to) {
              throw new Error(`This payment link already signed a frozen-vault withdrawal to ${fmtDest(old.to)}. Retry with ${fmtDest(old.to)}.`);
            }
            if (old) cachedLinks.push(old.auth);
            else freshSeeds.push(seed);
          }
          remainingLinkSeeds = freshSeeds.length ? freshSeeds : null;
        }
        const changed = nextAccount !== (fx.account ?? null) || cachedLinks.length > 0;
        const reqToRun = changed ? { frozenExit: { ...fx, account: nextAccount, links: remainingLinkSeeds } } : request;
        const signedNow = !changed
          ? authorize()
          : (() => {
              const rev2 = this.core.call<Review>({ review: { request: reqToRun, pins } });
              if (rev2.refused !== null) throw new Error(rev2.refused);
              return this.core.call<Record<string, unknown>>({ authorize: { request: reqToRun, pins, shown: rev2.shown, random: random() } });
            })();
        let dirty = false;
        if (fx.account?.oneTime && !cachedAcc && signedNow.account && typeof signedNow.account === "object") {
          const authObj = signedNow.account as Record<string, unknown>;
          const realVk = String(authObj.vk_hex ?? "").toLowerCase();
          const storeKey = `${vault}:vk:${realVk}`;
          const old = prev[storeKey];
          if (old && old.to !== fx.to) {
            throw new Error(`This one-time key already signed a frozen-vault withdrawal to ${fmtDest(old.to)}. Retry with ${fmtDest(old.to)}.`);
          }
          prev[storeKey] = { to: fx.to, auth: authObj };
          if (accVkKey && accVkKey !== storeKey) prev[accVkKey] = { to: fx.to, auth: authObj };
          dirty = true;
        }
        const newlySignedLinks = Array.isArray(signedNow.links) ? (signedNow.links as Record<string, unknown>[]) : [];
        for (const l of newlySignedLinks) {
          const lk = `${vault}:vk:${String(l.vk_hex ?? "").toLowerCase()}`;
          const old = prev[lk];
          if (old && old.to !== fx.to) {
            throw new Error(`This payment link already signed a frozen-vault withdrawal to ${fmtDest(old.to)}. Retry with ${fmtDest(old.to)}.`);
          }
          if (!old) { prev[lk] = { to: fx.to, auth: l }; dirty = true; }
        }
        if (dirty) await this.store.set("frozen-exit-otk", prev);
        return {
          ...signedNow,
          ...(cachedAcc ? { account: cachedAcc } : {}),
          links: [...cachedLinks, ...newlySignedLinks],
        } as Record<string, unknown>;
      })) : ahead ? ahead.signed : authorize(), job = ahead ? undefined : this.core.takeJob();
      if (detection) {
        const attach = (asset: string, paid: { record: { ciphertext: string } }) => {
          const { blob } = detection.reader.call({ mirror: { deposit: { suffix: detection.suffix, asset, paid } } });
          paid.record.ciphertext = hex(blob);
        };
        if (signed.paid) attach("0", signed.paid as Parameters<typeof attach>[1]);
        if (signed.returned) for (const [asset, paid] of signed.returned as Parameters<typeof attach>[]) attach(asset, paid);
      }
      if (!job && !ahead && kind === "settleFlowOrder") throw new Error("No flow proof was prepared.");
      if (!job && !ahead) return signed;
      let proved: Uint8Array;
      if (nameV2 && job) {
        const enc = new TextEncoder(), metaBytes = enc.encode(JSON.stringify(nameV2));
        const wrapped = new Uint8Array(12 + metaBytes.length + job.length);
        wrapped.set(enc.encode("DRGNV2J1"));
        new DataView(wrapped.buffer).setUint32(8, metaBytes.length, true);
        wrapped.set(metaBytes, 12);
        wrapped.set(job, 12 + metaBytes.length);
        job.fill(0);
        try {
          await reader?.ready;
          proved = reader ? reader.desk.call({ v2: "register" }, wrapped).blob : await this.prove(wrapped);
        } finally {
          // A worker prover can take ownership of the ArrayBuffer and
          // wipe it there. Only clear a buffer still attached here.
          if (wrapped.byteLength) wrapped.fill(0);
        }
        return { ...signed, v2: JSON.parse(new TextDecoder().decode(proved)) as Record<string, unknown> };
      }
      proved = await (ahead ? ahead.proved : this.prove(job!));
      if (kind === "payWordSettle") return { ...signed, settlement: hex(proved) };
      if (kind === "frozenExit") {
        return { ...signed, provedNotes: JSON.parse(new TextDecoder().decode(proved)) as Record<string, unknown>[] };
      }
      if (kind === "submitFlowOrder") {
        const flow = pins.flow as Network["flow"];
        if (!flow || typeof signed.flowCiphertext !== "string") throw new Error("The approved order has no flow market or ciphertext.");
        const parts = framed(proved);
        if (parts.length !== 2 || parts.some(p => !p.length)) throw new Error("Incomplete flow proof.");
        const spend = hex(parts[0]!);
        const flowAdmit = hex(parts[1]!);
        if (!journal) throw new Error("No flow submission journal.");
        const swap = request.submitFlowOrder as Terms & { of: { account: string; leaves: string[] } };
        const delegated = swap.collectForMe === true;
        if ((delegated || swap.useKeeper === true) && typeof signed.keeperCap !== "string") throw new Error("This wallet cannot delegate collection.");
        if ((swap.useKeeper === true || swap.recursiveSpend === true) && spend.slice(192, 256) !== (signed.payout as { commitment?: string } | undefined)?.commitment) {
          throw new Error("The flow proof is for another escrow.");
        }
        const body = { venueId: signed.venueId, flowCiphertext: signed.flowCiphertext,
          until: signed.until, spend, flowAdmit, epochKey: flow.epochKey,
          ...(typeof signed.crowd === "string" ? { crowd: signed.crowd } : {}),
          ...((delegated || swap.useKeeper === true) && typeof signed.keeperCap === "string" ? { keeperCap: signed.keeperCap } : {}),
          payout: signed.payout, change: signed.change };
        const { sell, amount, least, to, until } = swap;
        const saved: SavedFlow = {
          pins, account: swap.of?.account, before: swap.of?.leaves?.length, statement: spend.slice(0, 384),
          order: { sell, amount, least, until, ...(to ? { to } : {}), tradeNow: swap.tradeNow === true,
            collectForMe: delegated, useKeeper: swap.useKeeper === true, ...(swap.recursiveSpend === true && { recursiveSpend: true }) },
          shown, two: typeof signed.secondNullifier === "string", fee: String(signed.clearingFee), pendingKey: journal.key,
        };
        return this.#submitFlow(journal.store, journal.key, { saved, keeper: flow.keeper, delegated, clearingFee: String(signed.clearingFee ?? "0"), until: String(signed.until), spend, nullifier: String(signed.nullifier),
          ...(typeof signed.secondNullifier === "string" ? { secondNullifier: signed.secondNullifier } : {}), body }, false, journal.remember);
      }
      if (kind === "settleFlowOrder") {
        const parts = framed(proved);
        const money = signed.moneyRecord as { commitment: string; sealed: string };
        const goods = signed.goodsRecord as typeof money;
        const expected = [signed.escrowCm, money.commitment, goods.commitment, money.sealed, goods.sealed];
        if (parts.length !== 6 || !parts[5]!.length || expected.some((v, i) =>
          parts[i]!.length !== (i < 3 ? 32 : 24) || hex(parts[i]!) !== v)) {
          throw new Error("The settlement proof does not match the approved payouts.");
        }
        return { escrowCm: signed.escrowCm, moneyRecord: money, goodsRecord: goods, proof: hex(parts[5]!) };
      }
      if (presents) return { ...signed, admission: hex(proved) };
      if (kind.startsWith("claims")) return { ...signed, proofs: framed(proved).map(hex) };
      if (kind === "shieldedConsolidate") {
        if (!proved.length) throw new Error("Incomplete consolidation proof.");
        return { ...signed, consolidation: hex(proved) };
      }
      if (kind === "piece") {
        // `art-wasm` bundles the hiding WordGuest proof beside `Given::On` under `SSQMVW01`.
        if (proved.length >= 12 && new TextDecoder().decode(proved.subarray(0, 8)) === "SSQMVW01") {
          const givenLen = new DataView(proved.buffer, proved.byteOffset + 8, 4).getUint32(0, true);
          if (givenLen === 0 || 12 + givenLen >= proved.length) throw new Error("Incomplete piece handover proof.");
          return { ...signed, spend: hex(proved.subarray(12, 12 + givenLen)), wordProof: hex(proved.subarray(12 + givenLen)) };
        }
        return { ...signed, spend: hex(proved) };
      }
      return { ...signed, spend: hex(proved) };
    } finally { done(); }
  }

  /** Whether a transaction is for the Solana of the pinned network, and that is a test network. It says nothing of it but its blockhash, so `chain` is only the site's word: what the site calls
   *  a test network may be mainnet. The wallet's own pages took the blockhash from that Solana themselves (`own`). */
  async #onPinned({ blockhash }: Review, chain: string | undefined, own: boolean): Promise<void> {
    const n = await this.network();
    if (!n) throw new Error("No network is pinned, so this wallet cannot tell which Solana the transaction is for.");
    const is = await clusterOf(n);
    if (chain !== undefined && chain !== is) throw new Error(`The site says that this is for ${chain}, and the pinned network is on ${is}.`);
    if (!own && blockhash && !await new Solana(n.rpc, n.sequencer).recent(base58(blockhash))) throw new Error("This transaction is not for the Solana of the pinned network, or it is too old: its blockhash is none of the recent ones there.");
  }

  /** What the wallet's account is under where the ledger takes one-time keys. */
  async oneTimeKey(): Promise<string> { return this.core.call<string>({ oneTimeKeyIn: { vault: (await this.network())?.vault } }); }
  /** Whether its account is under `key` when it has counted to `nonce`: the first key, or one that it went on to. */
  async holdsKey(key: string, nonce: string): Promise<boolean> { return this.core.call<boolean>({ holdsOneTime: { vault: (await this.network())?.vault, key, nonce } }); }

  async #slot(): Promise<string> {
    const n = await this.network();
    if (!n) throw new Error("No network is pinned.");
    return (await new Node(n.sequencer).next()).slot;
  }

  /** Tell `update` for which nonces the wallet signed in its account, and in a link's. The module takes one that nothing was signed for (`step/keys.rs` `plan`): a one-time key signs one message, and what
   *  no batch took up to its last slot is signed again with the next. Of an account that this wallet did not make it knows nothing until it has signed: the account gets its next key first. */
  async #knows(update: Record<string, unknown>): Promise<SignedFor> {
    const vault = (await this.network())?.vault, all = (await this.store.get("signed") ?? {}) as SignedFor;
    if (!vault) throw new Error("No network is pinned.");
    const of = (account: string) => { const l = all[vault + "/" + account]; return l && Object.keys(l); };
    update.signed = of(this.core.call<string>({ accountAt: { key: await this.oneTimeKey() } }));
    const link = Object.values(update.what as Record<string, { link?: Record<string, unknown> } | null>)[0]?.link;
    if (link) link.signed = of(this.core.call<{ address: string }>({ link: { vault, seed: link.seed } }).address);
    return all;
  }

  /** Until the slot `slot` is over. */
  async #over(node: Node, slot: string): Promise<void> {
    for (const end = Date.now() + 60_000; ; await new Promise(r => setTimeout(r, 300))) {
      const next = await node.next().catch(() => undefined);
      if (next && BigInt(next.slot) > BigInt(slot)) return;
      if (Date.now() > end) throw new Error("The network makes no batch.");
    }
  }

  /** An approved act in a launch. The signature is of the launch's whole state after it, in one slot. So the node is asked for that state once the user has said yes, and once more
   *  for each time that somebody else was first: within what was approved, which the wallet's module checks. A signature for a slot that is over does nothing. */
  async #launchTurn(turn: LaunchTurn, pins: Record<string, unknown>, shown: string): Promise<Record<string, unknown>> {
    const n = (await this.network())!, node = new Node(await privateNodeUrl(n));
    const { place: at, act } = turn, home = words(at.home), index = Number(at.index);
    const kind = Object.keys(act)[0] as "trade" | "release" | "redeem", tokens = act.trade && new U64(act.trade.tokens);
    const look = async () => parseLaunches(await node.launches()).venues.find(v => v.home === at.home);
    for (let tries = 0, changes = 0; ; tries++) {
      const { slot } = await node.next(), salt = hex(crypto.getRandomValues(new Uint8Array(32))), venue = await look();
      if (!venue) throw new Error("The node does not know this launch.");
      const place = act.redeem === undefined ? at : { ...at, opened: venue.nonce };
      const mine = this.core.call<LaunchPlace>({ launchPlace: { place, pins } });
      const keys = { public_key: words(mine.publicKey), exit_key: words(mine.exitKey), view: [place.opened, 0n, 0n, 0n].map(x => new U64(x)) };
      const ask = { home, index, slot: new U64(slot), next_salt: words(salt), act: tokens ? { trade: tokens } : kind === "release" ? kind : { redeem: keys } };
      const state = await node.launch<Record<string, unknown>>("prepare", ask);
      const signed = await this.#write(() => alone(async () => {
        const all = (await this.store.get("signed") ?? {}) as SignedFor, list = all[n.vault + "/" + mine.signer], was = list ? Object.keys(list) : null;
        const request = { launchTurn: { ...turn, place, state: { ...state, salt, signed: was } } };
        const s = this.core.call<{ auth: string | null; change: { account: string; next: string; auth: string } | null; uses: Use[] }>({ authorize: { request, pins, shown, random: random() } });
        await this.#keepUses(all, s.uses);
        return s;
      }));
      if (signed.change) {
        // This browser does not know all that the account signed: it was made on another device, or this one forgot. So the account gets its next key first.
        if (changes++ === 3) throw new Error("This wallet trades here from another device. Try again in a moment.");
        const { account, next, auth } = signed.change;
        await node.submit({ kind: "change_key", account: words(account), next: words(next), auth_hex: auth, then: null }).catch(e => { if (e instanceof Unanswered) throw e; });
        // Until the node has the account under its next key.
        for (const end = Date.now() + 10_000; Date.now() < end && (await node.launch<{ signerKey: string }>("prepare", ask)).signerKey !== next;) await new Promise(r => setTimeout(r, 300));
        tries--;
        continue;
      }
      const auth = { auth_hex: signed.auth }, now = (state.now as string[]).join();
      try {
        const receipt = await node.launch<Record<string, unknown>>(kind, { number: venue.number, home, nonce: new U64(String(state.nonce)), index,
          operation: { op: kind, ...(tokens ? { tokens, next_salt: words(salt) } : kind === "release" ? { next_salt: words(salt) } : { ...keys, salt: words(salt) }), ...auth } });
        return { seq: String(receipt.seq), was: state.was, now: state.now };
      } catch (e) {
        // Whether it was done is seen in the launch, when the slot that it was signed for is over.
        // The door is busy: nothing was looked at, and asking again at once makes it worse.
        if (e instanceof NotTaken) throw e;
        // Refused in so many words, it is in no batch: somebody was first, and the node shows that a moment later. Without an answer it may be in the batch of its slot.
        if (e instanceof Unanswered) await this.#over(node, slot).catch(() => { throw e; });
        else for (const end = Date.now() + 5_000; Date.now() < end && (await look())?.nonce === venue.nonce;) await new Promise(r => setTimeout(r, 300));
        const p = (await look())?.pockets.find(p => p.index === index);
        if (p && !p.parked && [p.cash, p.tokens, p.turns].join() === now) return { was: state.was, now: state.now };
        if (tries >= 7) throw e;
      }
    }
  }

  /** The wallet has made its account under one-time keys in the pinned network, which had none there: so nothing was signed for it. */
  madeOneTime(): Promise<void> {
    return this.#write(() => alone(async () => {
      const all = (await this.store.get("signed") ?? {}) as SignedFor, account = this.core.call<string>({ accountAt: { key: await this.oneTimeKey() } });
      all[(await this.network())!.vault + "/" + account] ??= {};
      await this.store.set("signed", all);
    }));
  }

  /** A new tree of one-time keys, with which this wallet is a device of one wallet of three (`port.ts`): its key, which that wallet's terms name for good. Which tree it is is drawn, so
   *  another copy of this wallet's seed does not come to the same one, and from here on the wallet keeps what the tree signed. Whoever loses that list has lost the device: the seed makes the
   *  tree again and does not say which of its keys have signed. */
  portDevice(): Promise<string> {
    return this.#write(() => alone(async () => {
      const vault = (await this.network())?.vault;
      if (!vault) throw new Error("No network is pinned.");
      const tree = String(crypto.getRandomValues(new BigUint64Array(1))[0]!), device = this.core.call<string>({ portDevice: { vault, tree } });
      const all = (await this.store.get("signed") ?? {}) as SignedFor, trees = (await this.store.get("devices") ?? {}) as Record<string, string>;
      trees[vault + "/" + device] = tree;
      all[vault + "/" + device] ??= {};
      await this.store.set("devices", trees);
      await this.store.set("signed", all);
      return device;
    }));
  }

  /** The keys of those trees in the pinned network, each with the last count that it signed for. */
  async portDevices(): Promise<{ device: string; signed: string | null }[]> {
    const vault = (await this.network())?.vault, all = (await this.store.get("signed") ?? {}) as SignedFor, trees = (await this.store.get("devices") ?? {}) as Record<string, string>;
    if (!vault) return [];
    return Object.keys(trees).filter(at => at.startsWith(vault + "/")).map(at => {
      const counts = Object.keys(all[at] ?? {}).map(BigInt);
      return { device: at.slice(vault.length + 1), signed: counts.length ? String(counts.reduce((a, b) => a > b ? a : b)) : null };
    });
  }

  /** Tell a turn of a wallet of three devices which of this wallet's trees its device is, and what that tree signed. The module signs for a count that the tree signed nothing else for
   *  (`wallet-wasm/src/port.rs`). A tree whose list is not here signs nothing: its account has no other key to go on to. */
  async #knowsPort(port: Record<string, unknown>): Promise<SignedFor> {
    const vault = (await this.network())?.vault, all = (await this.store.get("signed") ?? {}) as SignedFor, trees = (await this.store.get("devices") ?? {}) as Record<string, string>;
    if (!vault) throw new Error("No network is pinned.");
    const at = vault + "/" + String(port.device), tree = trees[at], of = all[at];
    if (tree === undefined || !of) throw new Error("This wallet has no such device key here, or no list of what it signed. A one-time key that signs two turns lets others sign in its name, so nothing is signed.");
    port.tree = tree;
    port.signed = Object.entries(of);
    return all;
  }

  /** Keep what the keys signed, before anybody is given it. */
  async #keepUses(all: SignedFor, uses: readonly Use[]): Promise<void> {
    const vault = (await this.network())!.vault;
    for (const { account, nonce, digest } of uses) {
      const of = all[vault + "/" + account] ??= {};
      if (of[nonce] !== undefined && of[nonce] !== digest) throw new Error("This one-time key has signed something else. Nothing was signed.");
      of[nonce] = digest;
      // Of what is long over the last is enough: it says that the account was here.
      const old = Object.keys(of).filter(n => BigInt(n) + 2048n < BigInt(nonce));
      for (const n of old) delete of[n];
    }
    await this.store.set("signed", all);
  }

  /** The pieces of the studio among `pieces` that this wallet holds. */
  async pieces(pieces: readonly SeenPiece[]): Promise<Mine[]> { return this.core.call({ pieces: { pieces: pieces.map(({ number, record, envelope }) => ({ number, record, envelope })) } }); }

  /** What it has of a market whose claims add up, among the notes that the market has. */
  async claims(of: Record<string, unknown>): Promise<Claim[]> { return this.core.call({ claimHoldings: { of, pins: await this.pins() } }); }
  /** The profile is pinned by the wallet. Never query a direct node as a
   * fallback after a refusal. Local gateways hold independent 2-hop or 3-hop onion routes. */
  async #syncRoutes(n: Network) {
    const primary = await privateNodeUrl(n);
    const routes = [primary, ...n.syncMirrors!].map(url => new Node(url));
    const identities = await Promise.all(routes.map(async node => {
      const data = JSON.parse(new TextDecoder().decode(await node.octets("/relays")));
      const hops = data?.ok?.relays;
      if ((hops !== 2 && hops !== 3) || data?.ok?.healthy === false || !/^[0-9a-f]{64}$/.test(data.ok?.worker)) {
        throw new Error("Private discovery needs at least two-hop onion gateways.");
      }
      return data.ok.worker as string;
    }));
    if (new Set(identities).size !== routes.length) throw new Error("Each mirror needs a separate worker key.");
    return routes;
  }

  /** Derive one independent split-key FMD detection subkey per mirror without exporting the
   * wallet's view or spend key. Each mirror receives only its own 83-byte `[epoch || ServerDetectionKey]`. */
  async provisionMirrorKeys(mirrors: number): Promise<{ epoch: string; pin: string; capabilities: { mirror: number; bytes: Uint8Array }[] }> {
    if (!Number.isInteger(mirrors) || mirrors < 2 || mirrors > 32) throw new Error("Choose 2 to 32 mirrors.");
    const n = await this.network();
    if (!n) throw new Error("No network is pinned.");
    if (!this.#noteReader) throw new Error("This wallet has no private note reader.");
    const server = new Node(await privateNodeUrl(n));
    const root = JSON.parse(new TextDecoder().decode(await server.octets("/sync/root"))).ok;
    if (!root || !/^[0-9]{1,20}$/.test(root.epoch)) throw new Error("No certified note epoch.");
    const { epoch, pin, certificate } = root;
    const reader = await this.#noteReader();
    this.core.call({ mirrorKey: { anchor: n.anchor, now: String(Math.floor(Date.now() / 1000)), epoch, pin, certificate } });
    const grant = this.core.takeJob();
    if (!grant) throw new Error("Missing local detection key.");
    try {
      const capabilities = Array.from({ length: mirrors }, (_, index) => ({
        mirror: index,
        bytes: reader.call({ mirror: { capability: { mirrors, index } } }, grant).blob,
      }));
      return { epoch, pin, capabilities };
    } finally { grant.fill(0); }
  }

  /** Retrieve nullifier buckets via active 4-probe StreamReinsPire vPIR (`POST /sync/buckets/vpir/<epoch>`)
   * whenever the private reader is loaded and the node exposes `/sync/buckets/root`, falling back to
   * uniform `/pool/buckets` (with `from=0` behind relays) on older nodes. */
  async #buckets(n: Network, server: Node, from: string): Promise<{ first_epoch: string; from: string; epoch: string; notes_hex: string; buckets: string[][]; account: import("./node.ts").NodeAccount | null }> {
    const useVpir = !!this.#noteReader && (!!n.syncMirrors || knownBehindRelays(server.url));
    if (!useVpir) return server.buckets(from);
    let root: import("./node.ts").SyncBucketsRoot;
    try {
      root = await server.syncBucketsRoot();
    } catch (e) {
      if (e instanceof Error && /unknown sync request|no such thing here|HTTP 404/i.test(e.message)) {
        return server.buckets(from);
      }
      throw e;
    }
    const first = BigInt(root.first_epoch), end = BigInt(root.epoch);
    const want = BigInt(from), askFrom = want > first ? want : first;
    const epochOffset = Number(askFrom - first);
    const startRow = root.offsets[epochOffset] ?? 0;
    const endRow = root.offsets[root.offsets.length - 1] ?? root.row_count;
    if (askFrom > end || !Array.isArray(root.offsets) || epochOffset >= root.offsets.length - 1 || endRow <= startRow || endRow > root.row_count) {
      throw new Error("Invalid nullifier bucket epoch layout.");
    }
    const reader = await this.#noteReader!();
    const table = await server.syncBucketsTable(root.epoch);
    const { rowWidth } = verifyBucketTable({ vault: n.vault, firstEpoch: root.first_epoch, epoch: root.epoch, seq: root.seq, notes: root.notes_hex, pin: root.pin }, table);
    if (rowWidth !== root.row_width) throw new Error("Unexpected nullifier bucket row width.");
    const needed = Array.from({ length: Math.max(0, endRow - startRow) }, (_, i) => startRow + i);
    const width = rowWidth;
    const recovered = new Uint8Array(needed.length * width);
    // Always send fixed-width 16-row active vPIR batches so row counts and requested epochs stay hidden.
    for (let offset = 0; offset < Math.max(1, needed.length); offset += 16) {
      const slice = needed.slice(offset, offset + 16);
      const picks = Array.from({ length: 16 }, (_, i) => slice[i] ?? 0);
      const random = hex(crypto.getRandomValues(new Uint8Array(32)));
      const ask = reader.call({ noteRead: { pin: root.pin, random, width, picks } }, table);
      const { blob } = reader.call("noteFinish", await server.syncBucketsVpir(root.epoch, ask.blob));
      if (blob.length !== width * picks.length || blob.some((b, i) => b !== table[picks[Math.floor(i / width)]! * width + i % width])) {
        throw new Error("The private nullifier bucket reply disagrees with the certified bucket table.");
      }
      for (let i = 0; i < slice.length; i++) {
        recovered.set(blob.subarray(i * width, (i + 1) * width), (offset + i) * width);
      }
    }
    const buckets = decodeBucketsFromRows(askFrom.toString(), end.toString(), recovered);
    return { first_epoch: root.first_epoch, from: askFrom.toString(), epoch: root.epoch, notes_hex: root.notes_hex, buckets, account: root.account };
  }

  async #plan(n: Network, history?: ShieldedAccount) {
    const routes = await this.#syncRoutes(n), server = routes[0]!;
    const of = history ?? (await server.state()).of;
    if (!of || !Array.isArray(of.records) || of.recordsWhole !== true) throw new Error("Incomplete payment history.");
    const records = of.records;
    const root = JSON.parse(new TextDecoder().decode(await server.octets("/sync/root"))).ok;
    if (!root || !/^[0-9]{1,20}$/.test(root.epoch)) throw new Error("No certified note epoch.");
    const { epoch, seq, pin, certificate } = root;
    const replies = await Promise.all(routes.slice(1).map(async (mirror, i) => hex(await mirror.octets(`/sync/fmd/${i}/${epoch}`))));
    if (!this.#noteReader) throw new Error("This wallet has no private note reader.");
    const reader = await this.#noteReader();
    // The wallet certifies the pin. Its only export to the locally packaged
    // reader is a short-lived binary job for this vault and epoch.
    this.core.call({ mirrorKey: { anchor: n.anchor, now: String(Math.floor(Date.now() / 1000)), epoch, pin, certificate } });
    const grant = this.core.takeJob();
    if (!grant) throw new Error("Missing local detection key.");
    try {
      const { ok, blob: table } = reader.call<{ indices: number[]; suffix: string }>({ mirror: { plan: {
        seq, leaves: of.leaves, spent: of.spent, records, replies,
      } } }, grant);
      return { epoch, pin, ...ok, table, records, server, reader };
    } finally { grant.fill(0); }
  }

  async #active(n: Network, of: ShieldedAccount): Promise<ShieldedAccount> {
    const { epoch, pin, indices, table, records, server, reader } = await this.#plan(n, of);
    if (!records.length) return of;
    const width = table.length / records.length;
    const picks = Array.from({ length: 16 }, (_, i) => indices[i] ?? 0);
    const random = hex(crypto.getRandomValues(new Uint8Array(32)));
    const ask = reader.call({ noteRead: { pin, random, width, picks } }, table);
    const { blob } = reader.call("noteFinish", await server.octets("/sync/vpir/" + epoch, ask.blob));
    if (blob.length !== width * picks.length || blob.some((b, i) => b !== table[picks[Math.floor(i / width)]! * width + i % width])) {
      throw new Error("The private reply disagrees with the certified payment archive.");
    }
    // Extra hits, including all legacy entries, are recovered from the
    // authenticated setup snapshot without changing the traffic shape.
    const chosen = indices.map((at, slot) => {
      if (slot >= picks.length) return records[at];
      const row = blob.subarray(slot * width, (slot + 1) * width);
      // commitment | position | diversified KEM | body | memo size | memo
      const end = width - 65, length = row[width - 25]!;
      return { commitment: hex(row.subarray(0, 32)), leafIndex: String(new DataView(row.buffer, row.byteOffset).getBigUint64(32, true)),
        ciphertext: hex(row.subarray(40, end)), body: hex(row.subarray(end, end + 40)),
        sealed: length ? hex(row.subarray(width - 24, width - 24 + length)) : null };
    });
    return { ...of, records: chosen };
  }

  async #receiving(nonce: string): Promise<{ address: string; ownerRoot: string }> {
    const n = await this.network();
    if (!n?.syncMirrors) return this.core.call({ address: { nonce } });
    // A bare epoch number from the node cannot choose the receiving keys.
    if (!this.#noteReader) throw new Error("This wallet has no private note reader.");
    const { suffix } = await this.#plan(n);
    const base = this.core.call<{ address: string; ownerRoot: string }>({ address: { nonce } });
    return { ...base, address: base.address + suffix };
  }

  #sync: Promise<unknown> = Promise.resolve();
  holdings(of: ShieldedAccount): Promise<Holding[]> { return this.#synced(of); }
  #synced(of: ShieldedAccount): Promise<Holding[]>;
  #synced(of: ShieldedAccount, sync: Resume | undefined): Promise<Holding[] | [string, Holding[]] | null>;
  #synced(of: ShieldedAccount, sync?: Resume): Promise<Holding[] | [string, Holding[]] | null> {
    const run = this.#sync.then(async () => {
      const n = await this.network();
      if (!n) throw new Error("No network is pinned.");
      const pins = await this.pins();
      if (n.syncMirrors) {
        if (sync && (sync.prefix !== null || sync.from.some(x => x !== 0))) return null;
        of = await this.#active(n, of);
      }
      const result = sync && this.core.call<[string, [Holding[], string]] | null>({ syncRecords: { of, pins, from: sync.from, prefix: sync.prefix } });
      if (result === null) return null;
      const [holdings, scope] = result?.[1] ?? this.core.call<[Holding[], string]>({ holdingsWithScope: { of, pins } });
      const answer = (checked: Holding[]): Holding[] | [string, Holding[]] => result ? [result[0], checked] : checked;
      const address = of.account, anchor = n.anchor;
      const pool = anchor + "/" + address;
      const server = new Node(await privateNodeUrl(n));
      const checked = await syncShieldedBuckets<Holding[]>({
        pool, ...(this.#bucketStore && { store: this.#bucketStore }),
        cursor: this.core.call<string>({ bucketCursor: { anchor, address } }),
        hasHoldings: holdings.length > 0,
        fetchBuckets: from => this.#buckets(n, server, from),
        verify: (resume, b, opening) => {
          const batch = { anchor, account: { address, opening, held: null }, first: b.first_epoch, ...verificationBuckets(resume, b), epoch: b.epoch, notes: b.notes_hex };
          return this.core.call<Holding[]>({ syncBuckets: { batch, holdings, scope } }, unhex(b.account!.package_hex));
        },
      });
      if (checked === null) return answer([]);
      return answer(checked);
    });
    this.#sync = run.catch(() => {});
    return run;
  }
  async receive(nonce: bigint): Promise<string> { return (await this.#receiving(String(nonce))).address; }

  // --- Credentials ---

  /** The credentials that the wallet keeps, whole. No site gets this. */
  async credentials(): Promise<Credential[]> {
    const closed = await this.store.get("credentials") as Closed | undefined;
    return closed === undefined ? [] : JSON.parse(await openText(await this.storeKey(), "credentials", closed)) as Credential[];
  }
  /** The key of what the wallet stores beside its vault. Only an open wallet has it. */
  storeKey(): Promise<CryptoKey> { return storeKey(unhex(this.core.call<string>("storeKey"))); }
  /** Where its ledger notes what it did: nobody reads it while the wallet is locked. */
  lists(): Store { return sealedIn(this.store, this.storeKey()); }
  async #keep(l: readonly Credential[]): Promise<void> { await this.store.set("credentials", await sealText(await this.storeKey(), "credentials", JSON.stringify(l))); }

  async #node(): Promise<Node> {
    const n = await this.network();
    if (!n) throw new Error("No network is pinned.");
    return new Node(await privateNodeUrl(n));
  }

  /** What a site is told of them: how each stands with its issuer, by the list that the pinned network's node has. */
  async summaries(): Promise<CredentialSummary[]> {
    const all = await this.credentials();
    if (!all.length) return [];
    const tree = treeOf(await (await this.#node()).issuerList());
    let standings: (Standing | null)[];
    try {
      standings = this.core.call({ standings: { credentials: all, tree } });
    } catch {
      // An older module, or one unreadable credential. Preserve the other entries.
      standings = all.map(credential => {
        try { return this.core.call<Standing>({ standing: { credential, tree } }); } catch { return null; }
      });
    }
    return all.map((c, i) => ({ issuer: c.issuer, schema: c.schema, standing: standings[i] ?? null }));
  }

  /** Have the pinned network's demonstration issuer enroll `attrs`, under a blinding factor that is made here, and keep the credential. The issuer is told the attributes: it
   *  is who vouches for them. Of the blinding factor it gets a hash, so it knows no tag of the credential. */
  async enroll(attrs: readonly string[]): Promise<Standing> {
    const node = await this.#node(), { issuer, schema } = await node.credentials(), blind = hex(crypto.getRandomValues(new Uint8Array(24)));
    const { slot } = await node.enroll({ attrs: [...attrs], hold: this.core.call<string>({ hold: { blind } }) }), credential: Credential = { issuer, schema, attrs: [...attrs], blind, slot };
    // Kept before anything else can fail: nobody makes the blinding factor again.
    await this.#write(async () => this.#keep([credential, ...await this.credentials()]));
    return this.core.call<Standing>({ standing: { credential, tree: treeOf(await node.issuerList()) } });
  }

  /** Forget the credential at a place in its issuer's list. */
  drop(slot: string): Promise<void> { return this.#write(async () => this.#keep((await this.credentials()).filter(c => c.slot !== slot))); }

  /** The newest credential of the policy's issuer and schema, with the issuer's list to find its path in. */
  async #holding(policy: Policy): Promise<{ credential: Credential; tree: ReturnType<typeof treeOf> }> {
    const credential = (await this.credentials()).find(c => c.issuer === policy.issuer && c.schema === policy.schema);
    if (!credential) throw new Error("This wallet has no credential of the issuer that is asked for.");
    return { credential, tree: treeOf(await (await this.#node()).issuerList()) };
  }

  /** Show what `policy` asks, for `act`. The user is told of each attribute what becomes of it. */
  async present(request: { policy: Policy; act: Act; boundAccount?: string }): Promise<Presented> {
    await this.#unlocked(OWN);
    return this.#present(OWN, request);
  }
  /** The credentials for the wallet's own page, which opens a wallet that this browser keeps. */
  async whole(): Promise<Credential[]> {
    await this.#unlocked(OWN);
    return this.credentials();
  }
  /** What a presentation would show, read as it is before the user approves it. Nothing is proved. */
  async preview({ policy, act }: { policy: Policy; act: Act }): Promise<Review> {
    await this.#unlocked(OWN);
    return this.core.call<Review>({ review: { request: { present: { policy, act, ...await this.#holding(policy) } }, pins: await this.pins() } });
  }
  async #present(origin: string, { policy, act, boundAccount }: { policy: Policy; act: Act; boundAccount?: string }): Promise<Presented> {
    return await this.#approved(origin, { present: { policy, act, ...(boundAccount ? { boundAccount } : {}), ...await this.#holding(policy) } }) as Presented;
  }

  async pins(): Promise<Record<string, unknown>> {
    const n = await this.network();
    return n ? { bridge: n.bridge, vault: n.vault, chain: n.chain, instance: n.instance, solana: n.solana, programs: n.programs, sealers: n.sealers, tickets: n.tickets ?? null, anchor: n.anchor, ...(n.flow ? { flow: { epochKey: n.flow.epochKey, base: n.flow.base, step: n.flow.step, size: n.flow.size, keeper: n.flow.keeper } } : {}), ...(n.escape ? { ...(n.escape.direct ? { direct: true } : { escape: n.escape.verifier }), ...(n.escape.exitVerifier ? { exitVerifier: n.escape.exitVerifier } : {}) } : {}) } : { programs: [] };
  }

  async #disclose(origin: string, about: DisclosureRequest): Promise<Disclosure> {
    await this.#allow(origin, "requestDisclosure");
    await this.#unlocked(origin);
    if (BigInt(about.expires) > BigInt(Math.floor(Date.now() / 1000) + 24 * 3600)) throw new Error("A disclosure is good for a day at most.");
    // A copy: what is reviewed is what is shown.
    const { of, sets, cleanRoot, badGapRoot, challenge, expires } = JSON.parse(JSON.stringify(about)) as DisclosureRequest, pins = await this.pins();
    const notes = this.core.call<Disclosable[]>({ disclosable: { of, pins, sets } });
    if (!notes.length) throw new Error("None of these notes is this wallet's.");
    const request = (choices: readonly Choice[]) => ({ audience: origin, challenge, expires, of, sets, cleanRoot, badGapRoot, choices: choices.map(({ commitment, opening }) => ({ commitment, opening })) });
    let done!: () => void;
    const work = new Promise<void>(r => { done = r; });
    try {
      const answer = await this.ask<{ choices: Choice[]; shown: string }>("disclosure", { origin, notes },
        async x => this.core.call<Review>({ discloseReview: { request: request(x as Choice[]), pins } }), work);
      if (!answer) throw new Error(DECLINED);
      const made = this.core.call<Disclosure>({ disclose: { request: request(answer.choices), pins, shown: answer.shown, random: random() } }), job = this.core.takeJob();
      return job ? { ...made, proofs: framed(await this.prove(job)).map(hex) } : made;
    } finally { done(); }
  }
}
