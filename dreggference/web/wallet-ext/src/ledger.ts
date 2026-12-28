// SPDX-License-Identifier: AGPL-3.0-or-later
// What the wallet itself does with the pinned network: it asks the node and Solana, checks what they say with its own module, and sends
// what the user approved. Everything that is signed or proved goes through `Wallet.approve`, which shows it first.
//
// The node is not believed: a state counts when the pinned committee signed its header, and an account when it opens under that header.
// The list of notes is the node's word. One that is made up cannot be spent, and one kept back is missing here.
import { type SavedTab, closeFields, nonce as tabNonce, readTick, request as tabRecipient } from "./payword.ts";
import { actionReadiness, canOpenBook, publicHallReady, registrationReadiness, sameDeployment, snapshotMethod, venueMode } from "./readiness.ts";
import { sharedTerms, verifySharedBook } from "./checked-book.ts";
import { compareOrders, sharedQuote, type BookSnapshot, type Review } from "./order-floor.ts";
import { quoteKind } from "../../src/lib/public_quotes.ts";
import { orderStop } from "./flow-window.ts";
import { flowQuote } from "../../src/flow-order.ts";
import { type ClaimsEnded, type Contract, type DarkLadder, type HallResult, type LadderClear, type LeasePayment, type Markets, type Agent, Node, type NodeAccount, type NodeBatch, type NameV2Op, type NodeNamesV2, type NodeState, NotTaken, type ProgramQuote, type PolytopeCover, type ProofMode, SIGNED_FOR, FORCED_FOR, Solana, U64, Unanswered, Unconfirmed, unconfirmed, type VenueProof, type VenueSettlement, type VenueStatus, actionJson, behindRelays, privateNodeUrl, words } from "./node.ts";
import { polytopeClosedCommitment, polytopeEscrow, polytopeHalfCommitment } from "./polytope.ts";
import { CLEAN_VAULT_BYTES, CleanVault, inParts, registrationUpload, verifiedWindow, type Upload, type Enqueued, valueExitProof } from "./custody.ts";
import type { Core } from "./core.ts";
import { interchain, type Prove } from "./prover.ts";
import { type Lease, leaseOwner, leasePacket, leaseScope, paidLease, saveLeasePacket } from "./name-receipt.ts";
import type { Book, Found, Names, Pin } from "./names.ts";
import type { Written } from "./name-tree.ts";
import type { Held, Mine, Pieces, Proved, Secret } from "./pieces.ts";
import type { PageStore } from "./page-records.ts";
import type { BlindEvaluation, Claim, Holding, BridgedMint, Network, SeenPiece, ShieldedAccount, Store } from "./wallet.ts";
import { describeFlow, type FlowOutcome, type Terms as FlowTerms } from "./flow-receipt.ts";
import { flowPin } from "./wallet.ts";
import { checkFunding, matches, prepare, prepareImprove, prizeFor, schedulePayment, type Floor, type Funding } from "./praod.ts";
import { type CallAccount, acceptsTokenAccounts, callMessage, programPrice } from "./programs.ts";
import { bookOrder, offerReturns, requireCollection, type Collection, paymentDelta, type BookMovement, type BookSlip } from "./book-receipt.ts";
import { checkFields, portfolioOrder, type PortfolioIntent } from "./portfolio-order.ts";
import { marginDelta, marginPayment, signedMargin, type Payment as VenuePayment, type PortfolioReview } from "./portfolio-payment.ts";
import { evidence, steps, transactions } from "./tape.ts";
import { type Launch, type LaunchPlace, type LaunchPocket, type Launches, launches as parseLaunches } from "./launchpad.ts";
import { Reader, address32, base58, concat, hex, unhex } from "./wire.ts";
import { type WayOut, withPage } from "./wayout.ts";

type Checked = { digest: string; seq: string; postState: string; signers: number; soundnessBits: number };
/** An account under a header of the committee's. */
type Shown = { seq: string; lamports: string; asset: string; tokens: string; nonce: string | null; commitment: string | null; mine: boolean; under: string | null; plain: boolean; held: { owner: string; data: string; number: string | null } | null };

/** Lamports the ledger is paid for an order or an exit. */
const FEE = 5_000n;
/** Must stay in sync with `NEED_TWO_NOTES` in `wallet-ext/wallet-wasm/src/spend.rs`. */
const NEED_TWO_NOTES = "need at least 2 unspent notes of this asset to merge";
/** Slots of the ledger, one a batch, that an offer is good for. */
const GOOD_FOR = 20n;
/** What the wallet answers when its account goes over to its next one-time key. */
type Change = { account: string; next: string; auth: string };
/** How the ledger says that another key has the place of that one (`solana_squared_node::holder::TAKEN`), or that another device already moved the account past this nonce.
 *  Where another device used the account in the open batch (`Batch::may_change`) or a just-closed batch the light client has not shown yet, wait for the next batch or moved account after the first refusal and sign anew. */
const TAKEN = /another has the place of this key/;
const STALE_NONCE = /a nonce that the account has gone past/;
const ELSEWHERE = "This wallet is paying from another device. Try again in a moment.";
/** How many open payment links `overview()` checks by default (the rest stay listed and are checked when shown). */
export const SHOWN_LINKS = 5;
export type LinkCheck = number | readonly string[] | "all";
/** What becomes of a link that two open at once: one has what was in it. */
const LOST = "Somebody else was faster and has taken what was in this link.";
/** Shown when a note lookup misses while a freshly restarted node has not loaded every payment record yet (`recordsWhole === false`). */
const PARTIAL_NOTES = "This node does not have every payment record yet. Wait a moment and try again.";
/** How often a payment is signed again because the account went on by something else. */
const AGAIN = 6;
/** `action`, and before it in the same batch the change of key that it was signed with. */
const changed = (change: Change | null, action: Record<string, unknown>) => change === null ? action : { kind: "change_key", account: words(change.account), next: words(change.next), auth_hex: change.auth, then: action };
/** Slots a private offer waits for its price. */
const WAITS = 1_500n;
/** Default minimum non-public orders in a private flow batch (standing maker not counted). */
export const LEAST_PRIVATE_ORDERS = 3;
/** Milliseconds before a waiting private order prompts its owner to wait on, trade now, or take it back. */
export const FLOW_WAIT_ASK_MS = 15_000;
export type VenueOrderAction =
  | { do: "lock"; shares: bigint; open_at?: number | null }
  | { do: "burn"; epoch: bigint; shares: bigint }
  | { do: "tick" }
  | { do: "endow"; amount: bigint }
  | { do: "trade"; delta_lots: bigint }
  | { do: "residual"; sell: boolean; amount: bigint }
  | { do: "mint"; units: bigint }
  | { do: "merge"; units: bigint }
  | { do: "redeem"; kind: number; units: bigint };

export type VenueOrderQuote = {
  tx: string; holder: string; home: string; message_hex: string; nonce: string;
  slot: string; until: string; keys: string[]; lamports: string; asset: string; amount: string;
  rights: { kind: string; asset: string; balance: string; change: string }[];
  proofMode?: ProofMode;
};

export type PolytopeSettlePreview = {
  liabilityOwed: string;
  excessCollateralRefund: string;
  extraLamportsReturned: string;
  accounts: readonly { address: string; lamports: string }[];
};

function wireVenueAction(a: VenueOrderAction): Record<string, unknown> {
  switch (a.do) {
    case "lock": return { do: "lock", shares: new U64(a.shares), open_at: a.open_at ?? null };
    case "burn": return { do: "burn", epoch: new U64(a.epoch), shares: new U64(a.shares) };
    case "tick": return { do: "tick" };
    case "endow": return { do: "endow", amount: new U64(a.amount) };
    case "trade": return { do: "trade", delta_lots: new U64(a.delta_lots) };
    case "residual": return { do: "residual", sell: a.sell, amount: new U64(a.amount) };
    case "mint": return { do: "mint", units: new U64(a.units) };
    case "merge": return { do: "merge", units: new U64(a.units) };
    case "redeem": return { do: "redeem", kind: a.kind, units: new U64(a.units) };
  }
}

/** The state an account is made with that a key alone signs for. It says nothing. */
const PLAIN = "01" + "00".repeat(31), PLAIN_STATE = PLAIN + "00".repeat(18);

type TokenExit = { mint: string; amount: string; decimals: number };
type LinkTokens = [asset: string, amount: string];
type BeforeOrder = (account: string, venue: string, key: string, tx: string, nonce: string, until: string) => Promise<void>;
type Remembered = string | { name: string; scope: string };
export type Entry = {
  lease?: Lease | undefined;
  venuePayment?: VenuePayment | undefined;
  /** A public taker order, recorded before POST. The quote is never a receipt. */
  publicOrder?: { venue: "clmm" | "book"; address: string; sell: boolean; amount: string; asset: string };
  id: string; at: number; title: string; status: "working" | "done" | "failed" | "unconfirmed"; detail: string;
  /** The batch that has it. */
  seq?: string | undefined;
  /** Lamports that came into the wallet's account by it, or went out: decimal, with a sign. */
  moved?: string | undefined;
  /** What Solana ran for it. */
  signature?: string;
  /** A forced L1 entry, before the ledger executes it. */
  inboxSeq?: string;
  inbox?: string;
  /** SOL or tokens on their way to L1. A token exit pays zero lamports. */
  exit?: { token?: TokenExit; to: string; lamports: string; index: number; claimed: boolean; ofNote?: boolean };
  /** The same before a batch is known to have it: noted before the action is handed in, so that no lost answer and no closed page loses it. The batches from `from` on
   *  are still to be looked through, up to `until`. */
  leaving?: { token?: TokenExit; to: string; lamports: string; from: string; until: string; ofNote: boolean } | undefined;
  /** Lamports in an account that this seed opens, for whoever has it. */
  link?: { tokens?: LinkTokens; seed: string; lamports: string; taken: boolean };
  /** Saved before the signing wallet can send the order. Match its local receipt after an interruption. */
  draft?: { sell: boolean; amount: string; least: string; to?: string; delegated?: boolean; useKeeper?: boolean; recursiveSpend?: boolean; tradeNow?: boolean } | undefined;
  /** A per-leg vault discloses the opening to this pinned keeper at submission. */
  keeperPin?: string;
  /** What the signing wallet established at this particular finalized root. */
  flowOutcome?: FlowOutcome;
  /** An offer of a shielded note, by the intent's commitment and the note's nullifier. `gone`: its note is spent, or no batch fills it any more. */
  offer?: { intent: string; nullifier: string; secondNullifier?: string; to?: string; sell: boolean; amount: string; least: string; until: string; delegated?: boolean; useKeeper?: boolean; recursiveSpend?: boolean; tradeNow?: boolean; waitUntilMs?: number; recovery?: "pending" | "listed"; gone?: boolean };
  /** The name that was paid or taken, and of one that was paid the key that it went by. */
  name?: string; owner?: string;
  /** Deposits in the hall of baskets that this wallet has not taken out. */
  hall?: { deposit: string; batch: string; taken: boolean };
  /** Lamports locked for a payment on an EVM chain. */
  outbound?: Outbound;
  proof?: VenueProof;
};
/** What the wallet makes of an order that leaves for another chain (`wallet-wasm/src/outbound.rs`), and what the page asked for. With it anybody can have the lamports sent on, to whoever has the
 *  receipt of the payment, or back to this wallet's note, and to nobody else. Bytes are hex, numbers decimal. */
export type Outbound = {
  asked: { chainId: string; delivery: string; recipient: string; asset: string; amount: string; expiry: string; lamports: string };
  terms: string; salt: string; account: string; funded: string; order: string; slot: string; call: string; owner: string; noteSalt: string; back: string;
  record: { commitment: string; ciphertext: string; body: string };
  /** The account paid: the receipt's holder, or this wallet. */
  closed?: true;
};
/** What a final block of the chain shows of an order that nobody paid: its header, and the nodes of `eth_getProof` for the contract and for the receipt's slot, from the root down. */
export type Unpaid = { header: string; account: readonly string[]; storage: readonly string[] };
/** An offer that no batch has filled yet. Its note is not spent. `over`: no batch fills it any more. */
export type Waiting = { id: string; sell: boolean; amount: string; least: string; until: string; over: boolean; cleared?: boolean; unknown?: boolean; /** Its sum was opened and paid nobody: the note is in no other, and has to be taken back before it is offered again. */ opened?: boolean; /** Owner's wait ran out without clearing; ask wait on / trade now / take back (never fall back silently). */ waited?: boolean; waitUntilMs?: number; tradeNow?: boolean; windowTotal?: number; windowNonPublic?: number; windowPublicMaker?: number };
export type Payment = { tokens?: LinkTokens; id: string; seed: string; lamports: string; taken: boolean };
/** `ofNote`: a note paid it. Whoever then asks Solana for the payment signs for it there, beside the address that is paid. */
export type Exit = { token?: TokenExit; id: string; seq: string; to: string; lamports: string; settled: boolean; claimed: boolean; ofNote: boolean };
type Or<T> = T | { error: string };
export type Overview = {
  network: { name: string; node: string };
  batch: Or<{ seq: string; postState: string; signers: number; soundnessBits: number; bytes: number } | null>;
  notes: Holding[]; asset: string | null; pool: NodeState["pool"];
  /** Whether the node's shielded archive has every payment record (`of.recordsWhole`). */
  recordsWhole?: boolean;
  /** Whether a private order has to name its terms, which every producer then reads. */
  told: boolean;
  /** The wallet's account in the ledger: `null` when the node says there is none. */
  account: Or<Shown | null>;
  solana: Or<{ balance: string; settled: string }>;
  exits: Exit[]; links: Payment[]; waiting: Waiting[]; activity: Entry[];
  /** The names that this wallet took. */
  names: string[];
};
export type TokenSource = { amount: bigint; ata: string; program: string };
export type Crossing = { where: string; solana: { owner: string; lamports: string; bytes: number } | null; shell: { phase: string; owner: string; number: string } | null; ledger: Shown | null };

/** Somebody whose Solana address pays for a transaction there: the wallet itself, or another that the user holds. */
export type Payer = {
  publicKey: string;
  sign(transaction: string): Promise<string>;
  signAll?(transactions: readonly string[]): Promise<string[]>;
};

/** A name as it was typed: `@Alice` is `alice`. */
export function named(text: string): string {
  const name = text.trim().replace(/^@/, "").toLowerCase();
  if (!/^[a-z0-9][a-z0-9-]{1,61}[a-z0-9]$/.test(name)) throw new Error("A name has 3 to 63 letters, digits and hyphens, with no hyphen at either end.");
  return name;
}

const PATH_SEGMENT = /^[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?$/;
const WEB_HANDLE = /^[a-z0-9](?:[a-z0-9._-]{0,125}[a-z0-9])?$/;

function isWebDomain(host: string): boolean {
  return host.length >= 4 && host.length <= 253 && host.includes(".") && host.split(".").every(label => PATH_SEGMENT.test(label));
}

/** Normalize and validate a directory v2 locator according to its mode:
 *  - `global_handle`: v1 bare handle (`3..=63` `[a-z0-9-]`).
 *  - `scoped_public` / `scoped_secret`: canonical `/`-separated path (`@org/pay`, `@org/agent`).
 *  - `web_attested`: dotted domain / Bluesky handle / `github:<user>` / `bsky:<user>` / `web:<origin>/<handle>`. */
export function namedV2(text: string, opts: Pick<TakeNameV2Options, "mode" | "evaluation">): { name: string; origin?: string } {
  const mode = opts.mode ?? "scoped_public", raw = text.trim();
  if (mode === "global_handle") return { name: named(raw) };
  if (mode === "scoped_public" || mode === "scoped_secret") {
    const path = raw.replace(/^@/, "").toLowerCase();
    if (!path || path.length > 255 || !path.split("/").every(seg => PATH_SEGMENT.test(seg))) {
      throw new Error("A scoped path has 1 to 255 bytes of /-separated lowercase labels (e.g. @org/pay).");
    }
    return { name: path };
  }
  if (mode === "web_attested") {
    let handle = raw, inferred: string | undefined;
    const lower = raw.toLowerCase();
    if (lower.startsWith("github:")) {
      inferred = "github.com";
      handle = raw.slice(7);
    } else if (lower.startsWith("bsky:")) {
      inferred = "bsky.network";
      const acct = raw.slice(5).toLowerCase();
      handle = acct.includes(".") ? acct : `${acct}.bsky.social`;
    } else if (lower.startsWith("web:")) {
      const parts = raw.slice(4).replace(/^https:\/\//i, "").split("/");
      if (parts.length !== 2) throw new Error("Use web:site/handle for a web identity.");
      inferred = parts[0]!.toLowerCase();
      handle = parts[1]!;
    } else {
      handle = raw.replace(/^@/, "");
      const h = handle.toLowerCase();
      if (!opts.evaluation?.origin) {
        if (h.endsWith(".bsky.social")) inferred = "bsky.network";
        else if (isWebDomain(h)) inferred = h;
      }
    }
    handle = handle.toLowerCase();
    if (!handle || handle.length > 127 || !WEB_HANDLE.test(handle)) {
      throw new Error("A web handle has 1 to 127 lowercase letters, digits, dots, underscores or hyphens.");
    }
    const explicit = opts.evaluation?.origin?.trim().toLowerCase();
    if (inferred && explicit && inferred !== explicit) {
      throw new Error("Web handle origin does not match the evaluation origin.");
    }
    const origin = explicit ?? inferred;
    if (origin !== undefined && !isWebDomain(origin)) {
      throw new Error("A web origin must be a lowercase domain.");
    }
    return origin ? { name: handle, origin } : { name: handle };
  }
  throw new Error("Unsupported directory v2 mode.");
}

const said = (e: unknown) => e instanceof Error ? e.message : String(e);
const failing = <T>(p: Promise<T>): Promise<Or<T>> => p.catch(e => ({ error: said(e) }));
/** A node's refusal of an action for want of room in the batch it is making. The next has room. */
const full = (e: unknown) => /no room left|has all the names/.test(said(e));
/** How long a batch is waited for that the node has taken an action into. Whoever pays for the batches may give no more than one every four minutes (`purse.rs`). */
const PATIENCE = 300_000;
const wait = (ms: number) => new Promise(r => setTimeout(r, ms));
/** How often an action is made again whose batch others closed first. */
const TRIES = 12;
/** Do what is signed for one batch. When others closed that batch meanwhile it is made again for the next, and that is no fault of the action's: a proof takes a phone longer than a busy network
 *  a batch. When nobody closed it the refusal is of the action itself, and is said. */
export async function inItsBatch<T>(next: () => Promise<string>, after: (slot: string) => Promise<unknown>, act: () => Promise<T>, pause: (ms: number) => Promise<unknown> = wait): Promise<T> {
  for (let tries = 1; ; tries++) {
    const slot = await next();
    try { return await act(); } catch (e) {
      if (e instanceof Unanswered) throw e;
      const now = await failing(next()), moved = typeof now === "string" && now !== slot, late = /signature|Refused|nullifier|that batch of the hall has closed/.test((e as Error).message);
      if (full(e) && tries < 4) await after(slot);
      // The node shows an account as it was up to a second ago, and what was signed for that is no signature now.
      else if (late && !moved && tries < 4) { if (tries === 1) await pause(1_200); else await after(slot).catch(() => undefined); }
      else if (!moved || tries === (late ? TRIES : 4)) throw late && moved ? new Error("Other people's batches came first each time, so nothing was done. Try again in a moment.") : e;
    }
  }
}
/** A node that cannot say that an action came to nothing, and says that its own next batch refuses the signature. */
const refusedHere = (e: unknown) => e instanceof Unanswered && /Here it is refused: .*signature/.test(e.message);
/** Do what is signed for one batch, by accounts whose nonces are `nonces`. Several producers may have an action that one of them refuses, so it is signed again only while the accounts have the nonces that it
 *  was signed with the first time: whichever of the signatures runs uses them up, and then none of the others runs. Once they have moved, by it or by something else, it is not signed again. */
export async function atItsNonce<T>(next: () => Promise<string>, after: (slot: string) => Promise<unknown>, nonces: () => Promise<string>, make: () => Promise<Record<string, unknown>>, send: (act: Record<string, unknown>) => Promise<T>, pause: (ms: number) => Promise<unknown> = wait): Promise<T> {
  let first: string | undefined, told: Unanswered | undefined;
  try {
    return await inItsBatch(next, after, async () => {
      // Read before it is signed: nonces only grow, so what is the same after the signing was the same at it.
      first ??= await nonces();
      const act = await make();
      if (told && await nonces() !== first) throw told;
      try { return await send(act); } catch (e) {
        if (!refusedHere(e)) throw e;
        told = e as Unanswered;
        throw new Error(told.message);
      }
    }, pause);
  } catch (e) { throw told && !(e instanceof Unanswered) ? told : e; }
}
/** Batches after an action was handed in that may have it: each signature of a payment is good for so many slots, and it is signed once, once more when its last slot is over, and again when the
 *  account went on. */
const LOOKS = BigInt(AGAIN + 2) * SIGNED_FOR + 16n;
/** Activity is newest first. A late answer updates its own row in place. */
export const latestOrder = (entries: Entry[]) => entries.find((e): e is Entry & Required<Pick<Entry, "publicOrder">> => !!e.publicOrder);
/** Keep the last thirty, the last public order, and older actions the wallet still has to follow. */
export function kept(l: Entry[]): Entry[] {
  const last = latestOrder(l);
  return l.filter((e, i) => i < 30 || e === last || (e.lease && (e.status === "working" || e.status === "unconfirmed")) || (e.venuePayment && !e.venuePayment.settled) || (e.exit && !e.exit.claimed) || e.leaving || e.draft || (e.link && !e.link.taken) || (e.hall && !e.hall.taken) || (e.offer && !e.offer.gone) || (e.outbound && !e.outbound.closed && e.status !== "failed"));
}

/** Lamports in the account of a link by what `payment` finds there: `null` where no batch ever paid them. Only the seed gets them back, so while nobody can say, they are there. */
export async function stillIn(link: NonNullable<Entry["link"]>, payment: (seed: string) => Promise<string | null>): Promise<bigint | null> {
  const now = link.taken ? "0" : await failing(payment(link.seed));
  return now === null ? null : BigInt(typeof now === "object" ? link.lamports : now);
}

/** Who works the network: the wallet itself, or a page of ours that asks it through its Wallet Standard features. */
/** What a node reads in an act on a venue with rights: what of them and of money comes to the account `holder`, or goes, and what its holder signs for the slot. */
export type BearerQuote = {
  home: string; slot: string; message_hex: string; tx: string; holder: string; keys: string[];
  lamports: string; asset: string; amount: string;
  rights: { kind: string; asset: string; change: string; balance: string }[];
};

export interface Party {
  /** Of a page, the module without keys. */
  readonly core: Core;
  /** Where what was done is noted. It is sealed, and a locked wallet has none. */
  lists(): PageStore;
  readonly account: { address: string; publicKey: string } | undefined;
  network(): Promise<Network | undefined>;
  pins(): Promise<Record<string, unknown>>;
  /** Have the user approve a request, and get what it was signed or proved to. */
  approve(request: Record<string, unknown>): Promise<Record<string, unknown>>;
  /** Ask the owner what to do when a private flow order's wait has run out (wait on, trade now, or take it back). */
  askFlowWait?(details: { nonPublic: number; publicMaker: number; needed: number; expired: boolean }): Promise<"wait" | "trade_now" | "take_back" | null>;
  directoryQuote?(): Promise<import("./name-registration.ts").DirectoryQuote>;
  approveEvaluatedName?(request: Record<string, unknown>, exchange: BlindEvaluation): Promise<Record<string, unknown>>;
  holdings(of: ShieldedAccount): Promise<Holding[]>;
  /** The wallet's own claims in a market whose claims add up. */
  claims(of: Record<string, unknown>): Promise<Claim[]>;
  /** What the wallet's account is under on a network that takes one-time keys. */
  oneTimeKey(): Promise<string>;
  /** Whether `key` is the wallet's, of an account that has counted to `nonce`: its account goes on from the first to others. */
  holdsKey(key: string, nonce: string): Promise<boolean>;
  /** Note that the wallet has made that account, which was not there. */
  madeOneTime(): Promise<void>;
  /** A payment address of the wallet. */
  receive(nonce: bigint): Promise<string>;
  /** The studio's pieces among these that are the wallet's. */
  pieces(pieces: readonly SeenPiece[]): Promise<readonly Mine[]>;
}

/** Whether an operation may be in no batch: the node did not take it, or did not say. */
const untaken = (e: unknown) => e instanceof NotTaken || e instanceof Unanswered || e instanceof Unconfirmed;

const queued = (entry: Enqueued): Partial<Entry> => ({
  ...entry, status: "unconfirmed", detail: `Solana confirmed inbox entry ${entry.inboxSeq}. Its execution on Solana² is still unconfirmed.`,
});

export type LedgerOptions = {
  /** Let the open page show a journal write without waiting for a balance read. */
  onPublicOrder?: (entry: Entry) => void;
  /** For tests alone: sign acts on venues that no proof covers. */
  allowUnprovedVenues?: boolean;
};

/** Only `l1_proof` says that L1 is shown the venue's trades. Where a venue reports anything else, or nothing, the node takes no trade with it:
 * say so before the user signs. */
export function assertVenueProofMode(
  venue: string,
  mode: ProofMode | string | undefined,
  options?: LedgerOptions,
): void {
  if (options?.allowUnprovedVenues || mode === "l1_proof") return;
  throw new Error(`Refusing to submit to ${venue}: ${mode === undefined ? "the node does not report how it settles" : `venue reports proofMode "${mode}"`}.`);
}

export { venueMode };

/** What a private swap came to, as amounts that a page can write in SOL and in the token. */
export function settledSwap(sell: boolean, asset: string, escrow: bigint, received: bigint, returned: bigint): string {
  const token = "units of asset " + asset, [gave, got] = sell ? [token, "lamports"] : ["lamports", token];
  if (returned === escrow) return `Nothing was traded. All ${returned} ${gave} came back to your notes.`;
  return `You got ${received} ${got} for ${escrow - returned} ${gave}.` + (returned ? ` ${returned} ${gave} were not traded and came back to your notes.` : "");
}

export class Ledger {
  readonly wallet: Party;
  /** What this instance is at. An entry of an earlier one that still says so was cut short. */
  readonly #working = new Set<string>();
  #writes: Promise<unknown> = Promise.resolve();
  readonly #names: Names | (Pick<Names, "find"> & Partial<Pick<Names, "check">>);
  readonly #options: LedgerOptions;
  /** The lists while something is under way: what became of it is noted also when the wallet is locked meanwhile. */
  #held: PageStore | undefined;
  constructor(wallet: Party, names: Names | (Pick<Names, "find"> & Partial<Pick<Names, "check">>), options: LedgerOptions = {}) {
    this.wallet = wallet; this.#names = names; this.#options = options;
  }
  get #lists(): PageStore { return this.#held ?? this.wallet.lists(); }

  #requireProofVenue(venue: string, mode: ProofMode | undefined): void {
    assertVenueProofMode(venue, mode, this.#options);
  }

  async #actionMethod(n: Network, node: Node, state: NodeState) {
    const status = await node.status().catch(() => undefined);
    if (!sameDeployment(n, await this.wallet.network()) || !this.#checked(n, state)) return "unknown";
    return snapshotMethod(n, status, state);
  }

  async #requireAction(n: Network, node: Node, state: NodeState, venue: string, address: string | undefined,
    target?: VenueStatus, markets?: Markets, label = venue): Promise<void> {
    if (this.#options.allowUnprovedVenues) return;
    const method = await this.#actionMethod(n, node, state);
    if ((markets && (!state.slot || state.slot !== markets.slot)) ||
        actionReadiness(method, venue, address, target, state, ...(markets ? [markets] : [])) !== "available")
      throw new Error(`Refusing to submit to ${label}: no current proof support for this account.`);
  }

  async #sides(): Promise<{ n: Network; node: Node; solana: Solana }> {
    const n = await this.wallet.network();
    if (!n) throw new Error("No network is pinned.");
    const url = await privateNodeUrl(n);
    return { n, node: new Node(url), solana: new Solana(n.rpc, url) };
  }
  /** `me` is the wallet's Solana address. Its public account is under `under`, at `here`, which is made of that key: nobody makes another account there. */
  async #pinned(): Promise<{ n: Network; node: Node; solana: Solana; me: string; address: string; under: string; here: string }> {
    const a = this.wallet.account;
    if (!a) throw new Error("The wallet is locked.");
    const sides = await this.#sides(), under = await this.wallet.oneTimeKey();
    return { ...sides, me: a.publicKey, address: a.address, under, here: this.wallet.core.call<string>({ accountAt: { key: under } }) };
  }

  /** Direct V3 deposits, forced submissions, claims and frozen-vault recovery. */
  async custody(): Promise<CleanVault> {
    return new CleanVault(this.wallet, (await this.#sides()).n);
  }

  /** The address of the wallet's account in the ledger. */
  async here(): Promise<string> { return (await this.#pinned()).here; }

  /** What anybody's account holds, by the last header: `null` where there is none. It takes no wallet. */
  async holds(address: string): Promise<string | null> { return (await this.#account(address))?.lamports ?? null; }

  // --- What there is ---

  /** The node's state, if it is the one that the committee signed last. */
  #checked(n: Network, s: NodeState): Checked | null {
    if (!s.light) return null;
    const c = this.wallet.core.call<Checked>({ verifyLight: { anchor: n.anchor } }, unhex(s.light));
    if (c.postState !== s.commitment || BigInt(c.seq) + 1n !== BigInt(s.batches)) throw new Error("The node shows another state than the committee signed.");
    return c;
  }

  /** `keeps`: it is the wallet's own, and what was checked of it is kept for the day the network is gone. */
  /** What the wallet said of later keys. */
  readonly #later = new Map<string, Promise<boolean>>();
  async #account(address: string, keeps = false): Promise<Shown | null> {
    const { n, node } = await this.#sides();
    return this.#shown(n, address, await node.account(address), keeps);
  }

  async #shown(n: Network, address: string, a: NodeAccount | null, keeps = false): Promise<Shown | null> {
    const me = this.wallet.account?.publicKey;
    if (a === null) return null;
    const oneTime = me !== undefined ? await this.wallet.oneTimeKey() : undefined;
    const opening = a.escape.self ?? a.escape.signer ?? a.escape.one_time ?? a.escape.owner;
    if (!opening) throw new Error("The node does not open the account.");
    const shown = this.wallet.core.call<Shown>({ verifyAccount: { anchor: n.anchor, me, oneTime, account: { address, opening,
      held: a.owner_hex === null ? null : { owner: a.owner_hex, data: a.data_hex, number: a.number } } } }, unhex(a.package_hex));
    // The account at the address of the wallet's first key has another by now. This page's module has no keys, so the wallet says whether that is its own. If it cannot say, nobody says no.
    if (!shown.mine && oneTime !== undefined && shown.under !== null && shown.nonce !== null && address === this.wallet.core.call<string>({ accountAt: { key: oneTime } })) {
      // A key is of a thousand nonces, and the wallet takes a moment to make it.
      const { under, nonce } = shown, of = [n.vault, under, BigInt(nonce) / 1024n].join("/");
      const asked = this.#later.get(of) ?? this.wallet.holdsKey(under, nonce);
      this.#later.set(of, asked);
      shown.mine = await asked.catch(e => { this.#later.delete(of); throw e; });
    }
    // The account is good whether or not this browser has room to keep it.
    if (keeps) await this.#keepsWayOut(n.vault, address, a).catch(() => {});
    // What an account that left leaves behind: an address where nothing is.
    return shown.plain && shown.lamports === "0" ? null : shown;
  }

  async #keepsWayOut(vault: string, address: string, a: NodeAccount): Promise<void> {
    const now = withPage(await this.#lists.get("way-out") as WayOut | undefined, vault, address, a);
    if (now) await this.#lists.set("way-out", now);
  }
  /** What takes the wallet's account out of a frozen vault with nobody's help but Solana's, of the last batches that this wallet saw. */
  async wayOut(): Promise<WayOut | undefined> {
    const { n } = await this.#sides(), w = await this.#lists.get("way-out") as WayOut | undefined;
    return w?.vault === n.vault ? w : undefined;
  }

  /** Un-opened payment links saved in this wallet's activity journal (seeds stay local in browser storage). */
  async openLinks(): Promise<{ seed: string; lamports: string }[]> {
    const entries = await this.activity();
    return entries.flatMap(e => e.link && !e.link.taken ? [{ seed: e.link.seed, lamports: e.link.lamports }] : []);
  }

  /** The wallet's public account; or, on a network that runs Solana programs, its Solana account there. */
  async #own(): Promise<Shown | null> {
    const { n, me, here } = await this.#pinned();
    return await this.#account(here, true) ?? (n.solana === null ? null : await this.#account(me, true));
  }

  async #settled(n: Network, solana: Solana): Promise<{ settled: string; data: Uint8Array }> {
    const url = await privateNodeUrl(n);
    if (await behindRelays(url)) {
      const s = await verifiedWindow(this.wallet, n, new Node(url));
      return { settled: s.settled, data: unhex(s.vault_hex) };
    }
    const { vault } = this.wallet.core.call<{ vault: string }>({ places: { pins: await this.wallet.pins() } }), a = await solana.account(vault);
    if (!a || address32(a.owner) !== n.bridge) throw new Error("The pinned vault is not on this Solana.");
    if (a.data.length === CLEAN_VAULT_BYTES) {
      const { batchSeq } = this.wallet.core.call<{ batchSeq: string }>({ vaultV3: { pins: await this.wallet.pins() } }, a.data);
      return { settled: batchSeq, data: a.data };
    }
    return { settled: this.wallet.core.call<{ settled: string }>("vault", a.data).settled, data: a.data };
  }

  async overview(options?: { checkLinks?: LinkCheck }): Promise<Overview> {
    const { n, node, solana, address, here, me } = await this.#pinned();
    // What the ledger has does not wait for Solana. A public RPC can take a quarter of a minute to let a call through.
    const l1Promise = Promise.race([failing(Promise.all([solana.balance(address), this.#settled(n, solana)]).then(([b, v]) => ({ balance: String(b), settled: v.settled, clean: v.data.length === CLEAN_VAULT_BYTES }))),
      wait(2_500).then(() => ({ error: "Solana has not answered yet." }))]);
    const [s, account] = await Promise.all([node.state(), failing(this.#own())]);
    let batch: Overview["batch"];
    try { const c = this.#checked(n, s); batch = c && { seq: c.seq, postState: c.postState, signers: c.signers, soundnessBits: c.soundnessBits, bytes: s.light.length / 2 }; } catch (e) { batch = { error: said(e) }; }
    const good = !batch || !("error" in batch);
    const recordsWhole = typeof s.of?.recordsWhole === "boolean" ? s.of.recordsWhole : undefined;
    const notes = good && s.of ? await this.wallet.holdings(s.of).catch(e => {
      if (s.of?.recordsWhole === false && /Incomplete payment history/i.test(said(e))) return [];
      throw e;
    }) : [];
    const activity = good ? await this.#orders(true) : await this.activity();
    // An old approval can still open its credits after a handover. Only
    // current offers can enter the waiting/collection controls.
    const pin = activity.some(a => a.keeperPin) ? await this.#keeperPin() : undefined;
    const current = activity.filter(a => !a.keeperPin || a.keeperPin === pin);
    if (good) for (const a of activity) {
      if (a.status === "working" || !(a.offer || a.draft) || a.flowOutcome?.state === "credited" ||
          (a.flowOutcome && a.flowOutcome.root === s.commitment)) continue;
      try { await this.#readOrder(a); } catch { /* No new evidence. Keep any dated observation. */ }
    }
    const waiting = good ? this.#waiting(s, current) : [];
    if (good) {
      for (const a of activity) if (a.leaving && a.status !== "working") await this.#looks(node, s, a);
      // A window can shut without another batch. A cleared escrow still
      // takes precedence, even if its input has been spent.
      for (const w of waiting) {
        if (w.unknown) continue;
        const a = activity.find(a => a.id === w.id)!;
        if (a.flowOutcome) continue;
        const detail = a.keeperPin ? (w.over ? "The keeper reports this window closed. Check your notes before placing another order." : "The keeper lists this order in the clearing window.") :
          w.cleared && a.offer?.delegated ? "The keeper can collect. You can also collect the payout here." :
          w.cleared ? "The node lists this order for collection. Check the settled notes for confirmation." :
          w.opened ? "Your order was summed with others in a batch, and the sum paid none of them. Nothing was spent. Take the note back and offer it again." :
          w.over ? "The window has closed. Check the settled notes before placing another order." : "The encrypted order is waiting for a clearing batch.";
        if (a.status !== "done" || a.detail !== detail) {
          a.status = "done"; a.detail = detail;
          await this.#note(a.id, { status: a.status, detail });
        }
      }
      // The list may let go of an offer that no batch fills any more.
      for (const a of current) if (s.of && a.offer && !a.offer.gone && !a.flowOutcome && a.status === "done" && !waiting.some(w => w.id === a.id)) {
        if (a.keeperPin || a.offer.recovery) {
          // A spent input can belong to another order. Neither that nor
          // disappearance from the window identifies this order's payout.
          a.status = "unconfirmed";
          a.detail = "This order is no longer listed. Its payout is unconfirmed. Check the recipient’s notes.";
          await this.#note(a.id, { status: a.status, detail: a.detail });
          continue;
        }
        a.offer = { ...a.offer, gone: true };
        // The input may also have been spent elsewhere. Only a payout
        // receipt can tell the user that this particular order paid.
        if (a.offer.delegated) a.detail = "This order is no longer pending. Check the recipient’s notes.";
        await this.#note(a.id, { offer: a.offer, detail: a.detail });
      }
    }
    const linksPromise = this.#links(activity, options?.checkLinks ?? SHOWN_LINKS);
    const l1 = await l1Promise;
    // A relayed snapshot and a confirmed balance are not finalized history.
    // A roster advertises seats. A configured or active gateway, private
    // sync mirrors or an unanswered transport probe exclude a direct lookup.
    // A refresh while the signed order is still being sent cannot use a
    // finalized vault read. On restart, activity() marks it unconfirmed.
    const payments = activity.flatMap(a => {
      const p = a.venuePayment;
      if (!p || p.settled || a.status === "working" || a.status === "failed" || p.account !== here ||
        p.chain !== n.chain || (p.instance !== undefined && p.instance !== n.instance) || p.vault !== n.vault || p.bridge !== n.bridge || p.anchor !== n.anchor) return [];
      return [{ a, p }];
    });
    let raw: Uint8Array | undefined;
    if (payments.length && !n.onionGateway && !n.relays?.gateway && !n.syncMirrors?.length &&
        !("error" in l1) && !l1.clean && !(await behindRelays(node.url))) {
      const final = await failing(new Solana(n.rpc).account(base58(n.vault), "finalized"));
      if (final && !("error" in final) && final.owner === base58(n.bridge)) raw = final.data;
    }
    for (const { a, p } of payments) {
      const next = await failing((async (): Promise<Partial<Entry> | undefined> => {
        if (p.header && a.seq) {
          const observed = raw && this.wallet.core.call<string | null>({ settledDigest: { seq: a.seq } }, raw);
          if (!observed) return;
          if (observed === p.header) return { venuePayment: { ...p, settled: true } };
          // Another certified branch settled here. Look for this same order
          // again from its last finalized cursor, without signing or sending.
          const { header, ...pending } = p;
          return { status: "unconfirmed", seq: undefined, moved: undefined, venuePayment: pending,
            detail: "A different batch settled here. Checking the later batches for this order." };
        }
        if (batch && !("error" in batch)) return this.#readPayment(node, n, here, p, BigInt(batch.seq) + 1n, raw);
        return;
      })());
      if (next && !("error" in next)) {
        await this.#note(a.id, next, p.header);
        Object.assign(a, next);
      }
    }
    const exitsPromise = Promise.all(activity.filter(a => a.exit && a.seq).map(async (a): Promise<Exit> => {
      let settled = !!a.exit!.claimed, claimed = settled;
      if (!claimed && !("error" in l1)) {
        if (l1.clean && a.exit!.token) {
          const x = a.exit!, token = x.token!;
          const result = await failing(new CleanVault(this.wallet, n).tokenPayout(node, BigInt(a.seq!), x.index, token.mint));
          if (result && !("error" in result) && result.proof.recipient === x.to && result.proof.amount === BigInt(token.amount)) {
            settled = true;
            claimed = result.claimed;
          }
        } else if (BigInt(l1.settled) > BigInt(a.seq!)) {
          settled = true;
          claimed = await failing(l1.clean ? new CleanVault(this.wallet, n).claimed(BigInt(a.seq!), a.exit!.index)
            : this.#claim(a).then(x => x.claimed)) === true;
        }
      }
      // Somebody else had it paid, as the network's faucet does.
      if (claimed && !a.exit!.claimed) { a.exit = { ...a.exit!, claimed }; await this.#note(a.id, { exit: a.exit }); }
      return { id: a.id, seq: a.seq!, ...(a.exit!.token && { token: a.exit!.token }), to: a.exit!.to, lamports: a.exit!.lamports, settled, claimed, ofNote: a.exit!.ofNote === true };
    }));
    const scope = await leaseScope(n, here, me);
    for (const a of activity) {
      if (a.lease?.scope !== scope || a.status !== "unconfirmed" || this.#lookedForLease.has(a.id) || !batch || "error" in batch) continue;
      this.#lookedForLease.add(a.id);
      const next = await failing(this.checkName(a.id));
      if (!("error" in next)) Object.assign(a, next);
    }
    const [exits, links, savedNames] = await Promise.all([exitsPromise, linksPromise, this.#lists.get("names")]);
    const names = ((savedNames ?? []) as Remembered[]).flatMap(x => typeof x === "string" ? [x] : x.scope === scope ? [x.name] : []);
    return { names, network: { name: n.name, node: node.url }, batch, notes, ...(recordsWhole === undefined ? {} : { recordsWhole }), asset: s.of?.asset ?? null, told: (s.of?.exit as { legs?: boolean } | null | undefined)?.legs === true, pool: s.pool, account, solana: l1, exits, links, waiting, activity: activity.filter(a => !a.lease || a.lease.scope === scope) };
  }

  async #links(activity: Entry[], mode: LinkCheck): Promise<Payment[]> {
    const wanted = Array.isArray(mode) ? new Set(mode) : undefined;
    const cap = typeof mode === "number" ? mode : SHOWN_LINKS;
    let checkedOpen = 0;
    return (await Promise.all(activity.filter(a => a.link && a.status !== "working").map(async (a): Promise<Payment[]> => {
      const { seed, lamports, taken } = a.link!;
      if (taken) return [{ id: a.id, seed, lamports, taken: true }];
      if (a.status === "failed" && a.seq === undefined && mode !== "all" && !(wanted && wanted.has(a.id))) return [];
      const check = mode === "all" || (wanted ? wanted.has(a.id) : checkedOpen++ < cap);
      if (!check) {
        return [{ id: a.id, seed, lamports, ...(a.link!.tokens && { tokens: a.link!.tokens }), taken: false }];
      }
      const now = await stillIn(a.link!, s => this.payment(s));
      if (now === null) return [];
      if (now === 0n) await this.#note(a.id, { link: { ...a.link!, taken: true } });
      return [{ id: a.id, seed, lamports, ...(a.link!.tokens && { tokens: a.link!.tokens }), taken: now === 0n }];
    }))).flat();
  }

  /** Check open payment links against the ledger without waiting for Solana's RPC. */
  async checkLinks(mode: LinkCheck = SHOWN_LINKS): Promise<Payment[]> {
    return this.#links(await this.activity(), mode);
  }

  /** Include cleared escrows even after their inputs are spent or their order has expired. */
  #waiting(s: NodeState, activity: Entry[]): Waiting[] {
    const spent = new Set(s.of?.spent ?? []), liveWindow = s.of ? s.window : [];
    const there = new Map(liveWindow.map(w => [w.intent, w]));
    const active = liveWindow.filter(w => !w.shut && BigInt(w.until) >= BigInt(s.slot));
    const windowTotal = active.length;
    const windowPublicMaker = active.filter(w => w.crowd === "public_maker").length;
    const windowNonPublic = windowTotal - windowPublicMaker;
    const pending = new Set(s.pendingFlowSettles?.map(c => c.escrowCm)), inSum = new Set(s.openedNotes ?? []);
    const seen = new Set<string>(), nowMs = Date.now();
    return activity.flatMap(({ id, at, offer: o, status, keeperPin }) => {
      if (!o || o.gone || seen.has(o.intent)) return [];
      const cleared = !keeperPin && pending.has(o.intent), row = there.get(o.intent);
      const live = row?.until === o.until ? row : undefined;
      // A stale listing cannot identify this approval. A pending escrow
      // can still be collected independently of its former listing.
      if (keeperPin && (!s.light || !live)) return [];
      if (!cleared && !live && (o.recovery || row)) return [];
      const opened = !keeperPin && !cleared && (inSum.has(o.nullifier) || (!!o.secondNullifier && inSum.has(o.secondNullifier)));
      const over = !cleared && (opened || !!live?.shut || BigInt(live?.until ?? o.until) < BigInt(s.slot));
      const unknown = !cleared && !over && !live;
      if (!cleared && ((status !== "done" && !(status === "unconfirmed" && (live || opened))) || spent.has(o.nullifier) || (o.secondNullifier && spent.has(o.secondNullifier)) ||
        (over && !opened && BigInt(o.until) + WAITS <= BigInt(s.slot)))) return [];
      seen.add(o.intent);
      const tradeNow = o.tradeNow === true || live?.crowd === "trade_now";
      const waitUntilMs = !cleared && !opened && !unknown && !tradeNow ? (o.waitUntilMs ?? (at + FLOW_WAIT_ASK_MS)) : undefined;
      const waited = waitUntilMs !== undefined && (over || nowMs >= waitUntilMs);
      return [{ id, sell: o.sell, amount: o.amount, least: o.least, until: o.until, over, ...(unknown ? { unknown } : {}), ...(cleared ? { cleared } : {}), ...(opened ? { opened } : {}), ...(waited ? { waited } : {}), ...(waitUntilMs !== undefined && !waited ? { waitUntilMs } : {}), ...(tradeNow ? { tradeNow } : {}), windowTotal, windowNonPublic, windowPublicMaker }];
    });
  }

  /** Where the Solana account at `text` is, as each side says it. */
  async crossing(text: string): Promise<Crossing> {
    const { solana } = await this.#sides(), address = address32(text), pins = await this.wallet.pins();
    const places = this.wallet.core.call<{ shell: string }>({ places: { pins, account: address } });
    const [above, kept, ledger] = await Promise.all([solana.account(text.trim()), solana.account(places.shell), this.#account(address)]);
    const shell = kept?.data.length ? this.wallet.core.call<{ phase: string; owner: string; number: string }>({ shell: { pins, account: address } }, kept.data) : null;
    const where = ledger?.held || ledger?.plain ? "On Solana², as the committee's header has it."
      : shell?.phase === "home" ? "Back on Solana, for its program to fetch."
      : shell?.phase === "away" ? "Away from Solana: on its way in, or on its way home for somebody to land."
      : above ? "On Solana." : "Nowhere that either side shows.";
    return { where, shell, ledger, solana: above ? { owner: address32(above.owner), lamports: String(above.lamports), bytes: above.data.length } : null };
  }

  // --- What was done ---

  async activity(): Promise<Entry[]> {
    const l = (await this.#lists.get("activity") ?? []) as Entry[];
    return l.map(e => e.status === "working" && !this.#working.has(e.id) ? { ...e, status: "unconfirmed", detail: e.lease ? "Registration interrupted. Check the signed registration without paying again." : "The page closed before the result arrived. Check the account before trying again." } : e);
  }

  #note(id: string, change: Partial<Entry>, observedHeader?: string): Promise<void> {
    const write = async () => {
      const l = await this.activity(), at = l.findIndex(e => e.id === id);
      // A delayed read or failed POST in another tab cannot downgrade an exact receipt.
      const prior = l[at];
      if (prior?.lease && (prior.status === "done" || prior.status === "failed" ||
          (prior.seq && !change.seq) || (change.lease && (change.lease.tx !== prior.lease.tx ||
            (!change.seq && BigInt(change.lease.cursor ?? 0) < BigInt(prior.lease.cursor ?? 0)))))) return;
      const observed = prior?.flowOutcome, next = change.flowOutcome;
      if (observed && !next && observed.state === "credited" && (change.offer || change.status)) return;
      if (observed && next && (next.intent !== observed.intent || BigInt(next.settlements) < BigInt(observed.settlements) ||
          (next.settlements === observed.settlements && next.root !== observed.root) ||
          (observed.state === "credited" && next.state !== "credited"))) {
        throw new Error("The vault reading is stale or disagrees with the saved receipt.");
      }
      const saved = l[at]?.venuePayment;
      if (saved?.settled || (saved?.header && saved.header !== observedHeader)) return;
      if (saved && change.venuePayment && (saved.tx !== change.venuePayment.tx || (!change.venuePayment.header && BigInt(saved.from) > BigInt(change.venuePayment.from)))) return;
      if (at < 0) l.unshift({ id, at: Date.now(), title: "", status: "working", detail: "", ...change }); else l[at] = { ...l[at]!, ...change };
      await this.#lists.set("activity", kept(l));
      const order = latestOrder(l);
      // A view's rendering errors must not turn a successful write into a failed submission.
      if (order?.id === id && this.#options.onPublicOrder) queueMicrotask(() => this.#options.onPublicOrder?.(order));
    };
    // Separate tabs can otherwise overwrite each other's pending claims.
    const done = this.#writes.then(async () => {
      if (globalThis.navigator?.locks) await navigator.locks.request("solana2-wallet-activity", write);
      else await write();
    });
    this.#writes = done.catch(() => {});
    return done;
  }

  /** Do something that takes a while. The toolbar's page may close meanwhile: what became of it is in the list. */
  async #do(title: string, run: (id: string) => Promise<Partial<Entry>>, resume?: Entry): Promise<Entry> {
    const id = resume?.id ?? crypto.randomUUID();
    let done: Entry;
    let result: Partial<Entry> | undefined;
    this.#held ??= this.wallet.lists();
    this.#working.add(id);
    try {
      await this.#note(id, { title });
      result = await run(id);
      await this.#note(id, { status: "done", ...result });
      done = (await this.activity()).find(e => e.id === id)!;
      if (result.keeperPin) {
        if (!done?.offer || done.offer.intent !== result.offer?.intent) throw new Error("The order was not saved.");
        await this.#recorded(done);
      }
    } catch (e) {
      // If saving the result fails after POST, keep the signed receipt for read-only recovery.
      if ((resume || result?.keeperPin || result?.venuePayment) && !unconfirmed(e)) e = new Unconfirmed(said(e));
      await this.#note(id, unconfirmed(e) ? { status: "unconfirmed", detail: said(e) } :
        { status: "failed", detail: said(e), venuePayment: undefined }).catch(() => {});
      throw e;
    } finally { this.#working.delete(id); if (!this.#working.size) this.#held = undefined; }
    return done;
  }

  /** Until the node has batch `seq`: the state then, checked. */
  async #until(node: Node, n: Network, seq: bigint): Promise<NodeState> {
    for (let pause = 100, end = Date.now() + PATIENCE; ; await wait(pause), pause = Math.min(300, pause * 2)) {
      // The POST already returned a receipt. Losing this subsequent read
      // says nothing about whether that batch executed the action.
      const s = await node.state().catch(e => { throw new Unconfirmed(said(e)); });
      if (BigInt(s.batches) > seq) { this.#checked(n, s); return s; }
      if (Date.now() > end) throw new Unconfirmed("The node has not shown batch " + seq + " yet.");
    }
  }

  /** Until the account is shown as another device left it (`moved`), or the batch `slot` is over. The first alone is not enough where that device's batch is still open, nor the second where it is over
   *  already: a network that makes batches on demand makes none while everybody waits. */
  async #goesOn<T>(node: Node, slot: string | undefined, moved: () => Promise<T | undefined>): Promise<{ a: T | undefined; went: boolean }> {
    for (const end = Date.now() + PATIENCE; ;) {
      const next = await failing(node.next()), over = slot !== undefined && "slot" in next && next.slot !== slot, a = await moved();
      if (a !== undefined || over) return { a, went: true };
      if (Date.now() > end) return { a, went: false };
    }
  }
  /** Until `node` makes another batch than the one of slot `slot`: the slot of that. */
  async #after(node: Node, slot: string): Promise<string> {
    for (const end = Date.now() + 60_000; ; await wait(500)) {
      const next = await failing(node.next());
      if ("slot" in next && next.slot !== slot) return next.slot;
      if (Date.now() > end) throw new Error("The network is busy: its next batch is full. Try again in a minute.");
    }
  }

  /** What `look` finds once it is there. An answer that a node gave a moment ago is good for others for a second. */
  async #appears<T>(look: () => Promise<T | null | undefined>): Promise<T | null | undefined> {
    for (const end = Date.now() + 6_000; ; await wait(500)) {
      const x = await failing(look());
      if (x !== null && x !== undefined && !(typeof x === "object" && "error" in x)) return x;
      if (Date.now() > end) { if (x && typeof x === "object" && "error" in x) throw new Error(x.error); return x; }
    }
  }

  /** A note missing while a node has not synced every record (`recordsWhole === false`) means wait, not that the note is absent. */
  async #withNotes<T>(of: Record<string, unknown> | null | undefined, run: () => Promise<T>): Promise<T> {
    try { return await run(); } catch (e) {
      if (of?.recordsWhole === false && /no unspent note|across \d+ unspent notes|not in the tree|Incomplete payment history|need at least 2 unspent notes/i.test(said(e))) {
        throw new Error(PARTIAL_NOTES);
      }
      throw e;
    }
  }

  async #shielded(node: Node, n: Network): Promise<NodeState & { of: NonNullable<NodeState["of"]> }> {
    const s = await node.state();
    this.#checked(n, s);
    if (!s.of) throw new Error("This network has no shielded account.");
    return s as NodeState & { of: NonNullable<NodeState["of"]> };
  }

  // --- Launches ---

  /** The launches, and of each the pockets that are this wallet's. A pocket does not say whose it is; only the wallet knows. */
  async launches(): Promise<Launches> {
    const { node } = await this.#sides(), all = parseLaunches(await node.launches());
    if (!this.wallet.account) return all;
    return { ...all, venues: await Promise.all(all.venues.map(async v => {
      const { signer } = await this.#launchPlace(v.home, 0, "0");
      return { ...v, mine: await this.#mineOf(v, signer), byMe: v.creator === signer };
    })) };
  }
  /** Anybody can open a pocket that names this wallet's account. It is the wallet's where it closes into the wallet's notes. */
  async #mineOf(v: Launch, signer: string): Promise<LaunchPocket[]> {
    const mine = await Promise.all(v.pockets.map(async p => p.signer === signer && (p.parked || (await this.#launchPlace(v.home, p.index, p.opened)).exitKey === p.exitKey)));
    return v.pockets.filter((_, i) => mine[i]);
  }
  readonly #launchPlaces = new Map<string, Promise<LaunchPlace>>();
  #launchPlace(home: string, index: number, opened: string): Promise<LaunchPlace> {
    const of = [this.wallet.account?.address, home, index, opened].join("/");
    let p = this.#launchPlaces.get(of);
    if (!p) {
      p = this.wallet.approve({ launchPlace: { place: { home, index: String(index), opened } } }) as unknown as Promise<LaunchPlace>;
      this.#launchPlaces.set(of, p);
      p.catch(() => this.#launchPlaces.delete(of));
    }
    return p;
  }
  /** The launch after a refusal. The node may show what was before it for a moment more, so where nothing seems to have moved it is looked at again. */
  async #launchAfter(node: Node, home: string, nonce: string): Promise<Launch> {
    for (const end = Date.now() + 5_000; ; await wait(300)) {
      const v = await this.#launch(node, home);
      if (v.nonce !== nonce || Date.now() > end) return v;
    }
  }
  /** The launch as it is now. */
  async #launch(node: Node, home: string): Promise<Launch> {
    const v = parseLaunches(await node.launches()).venues.find(v => v.home === home);
    if (!v) throw new Error("The node does not know this launch.");
    return v;
  }

  /** The account that this wallet signs with in a launch, made where it is not there. Only trades of that launch are signed with it. */
  async #launchSigner(node: Node, n: Network, home: string): Promise<string> {
    const { signer, signerKey } = await this.#launchPlace(home, 0, "0");
    if (!await this.#account(signer)) {
      const { seq } = await node.submit({ kind: "create_account", vk: words(signerKey), commitment: words(PLAIN), number: new U64(0n), signer_pubkey_hex: null });
      await this.wallet.approve({ launchPlace: { place: { home, index: "0", opened: "0" }, made: true } });
      await this.#until(node, n, BigInt(seq));
    }
    return signer;
  }

  /** A launch with its creator's first pocket, of `first` lamports. `keeps` of the supply are the creator's, locked. */
  createLaunch(symbol: string, supply: bigint, goal: bigint, keeps: bigint, first: bigint): Promise<Entry> {
    return this.#do("Launch " + symbol, async () => {
      const { node, n } = await this.#pinned();
      for (let tries = 0; ; tries++) {
        const { next, venues, fee, epochSlots } = parseLaunches(await node.launches());
        if (venues.some(v => v.symbol === symbol)) throw new Error("There is a launch of " + symbol + " already.");
        if (!next) throw new Error("This network has all the launches that it has room for.");
        const home = next.home, signer = await this.#launchSigner(node, n, home), { of } = await this.#shielded(node, n), p = await this.#launchPlace(home, 0, "1");
        const epoch = String(BigInt((await node.next()).slot) / BigInt(epochSlots)), salt = hex(crypto.getRandomValues(new Uint8Array(32)));
        const spend = await this.#withNotes(of, () => this.wallet.approve({ launchFund: { of, place: { home, index: "0", opened: "1" }, symbol, number: String(next.number), epochSlots,
          new: { supply, goal, keeps, fee, epoch }, salt, amount: first } })) as { spend: string; change: unknown };
        try {
          const { seq } = await node.launch<{ seq: string }>("create", { number: next.number, home: words(home), nonce: 0, index: 0,
            operation: { op: "create", symbol, supply: new U64(supply), goal: new U64(goal), grant: new U64(keeps), creator: words(signer),
              first: { public_key: words(p.publicKey), salt: words(salt), owner: words(p.owner), exit_key: words(p.exitKey), amount: new U64(first) },
              pays: { spend_wire_hex: spend.spend, change: recorded(spend.change) } } });
          await this.#until(node, n, BigInt(seq));
          return { seq: String(seq), detail: symbol + " can be bought now." };
        } catch (e) {
          // Somebody else's launch may have taken the address. Then nothing was paid.
          const now = await this.#launch(node, home).catch(() => undefined);
          if (now?.creator === signer && now.symbol === symbol) return { detail: symbol + " can be bought now." };
          if (!now || e instanceof Unanswered || tries >= 3) throw e;
        }
      }
    });
  }

  /** Private notes into a new pocket of a launch, which this wallet trades from. */
  fundLaunch(home: string, amount: bigint): Promise<Entry> {
    return this.#do("Put money into a launch", async () => {
      const { node, n } = await this.#pinned();
      if (amount < 2n) throw new Error("Enter an amount.");
      const signer = await this.#launchSigner(node, n, home);
      for (let tries = 0; ; tries++) {
        const [v, { epochSlots }] = [await this.#launch(node, home), parseLaunches(await node.launches())], index = v.nextIndex;
        if (amount < BigInt(v.least)) throw new Error("A pocket of this launch holds " + v.least + " lamports or more.");
        if (index === null) throw new Error("All the pockets of this launch are taken.");
        const { of } = await this.#shielded(node, n), place = { home, index: String(index), opened: v.nonce }, salt = hex(crypto.getRandomValues(new Uint8Array(32)));
        const p = await this.#launchPlace(home, index, v.nonce);
        const spend = await this.#withNotes(of, () => this.wallet.approve({ launchFund: { of, place, symbol: v.symbol, number: String(v.number), epochSlots, before: v.commitment, salt, amount } })) as { spend: string; change: unknown };
        try {
          const { seq } = await node.launch<{ seq: string }>("session-open", { number: v.number, home: words(home), nonce: new U64(v.nonce), index,
            operation: { op: "open", public_key: words(p.publicKey), salt: words(salt), owner: words(p.owner), signer: words(signer), exit_key: words(p.exitKey),
              view: [v.nonce, 0n, 0n, 0n].map(x => new U64(x)), amount: new U64(amount), pays: { spend_wire_hex: spend.spend, change: recorded(spend.change) } } });
          await this.#until(node, n, BigInt(seq));
          return { seq: String(seq), detail: "It is in your pocket of " + v.symbol + "." };
        } catch (e) {
          const now = await this.#launchAfter(node, home, v.nonce);
          if (now.pockets.some(q => q.signer === signer && q.index === index && q.opened === v.nonce)) return { detail: "It is in your pocket of " + v.symbol + "." };
          // The proof is of the launch as it was. Somebody traded meanwhile, and nothing was taken.
          if (e instanceof Unanswered || now.nonce === v.nonce || tries >= 3) throw e;
        }
      }
    });
  }

  async #launchTurn(title: string, v: Launch, p: LaunchPocket, act: Record<string, unknown>, told: (was: bigint[], now: bigint[]) => string): Promise<Entry> {
    return this.#do(title, async () => {
      const { node, n } = await this.#pinned();
      const done = await this.wallet.approve({ launchTurn: { place: { home: v.home, index: String(p.index), opened: p.opened }, symbol: v.symbol, cash: p.cash, tokens: p.tokens, turns: p.turns, act } }) as { seq?: string; was: string[]; now: string[] };
      if (done.seq !== undefined) await this.#until(node, n, BigInt(done.seq));
      return { ...(done.seq === undefined ? {} : { seq: done.seq }), detail: told(done.was.map(BigInt), done.now.map(BigInt)) };
    });
  }
  /** `tokens` bought for at most `limit` lamports, or sold, when negative, for at least that. */
  tradeLaunch(v: Launch, p: LaunchPocket, tokens: bigint, limit: bigint): Promise<Entry> {
    return this.#launchTurn((tokens > 0n ? "Buy " : "Sell ") + v.symbol, v, p, { trade: { tokens: String(tokens), limit: String(limit) } },
      (was, now) => tokens > 0n ? `${now[1]! - was[1]!} ${v.symbol} for ${was[0]! - now[0]!} lamports.` : `${now[0]! - was[0]!} lamports for ${was[1]! - now[1]!} ${v.symbol}.`);
  }
  /** The creator's own tokens, when their time has come. */
  releaseLaunch(v: Launch, p: LaunchPocket): Promise<Entry> {
    return this.#launchTurn("Take the creator's " + v.symbol, v, p, { release: null }, (was, now) => `${now[1]! - was[1]!} ${v.symbol} are in your pocket.`);
  }
  /** Tokens that stayed behind when a pocket was emptied of its SOL, back into a pocket. */
  unparkLaunch(v: Launch, p: LaunchPocket): Promise<Entry> {
    return this.#launchTurn("Bring back " + v.symbol, v, p, { redeem: null }, (_, now) => `${now[1]} ${v.symbol} can be sold again.`);
  }
  /** All the SOL of a pocket into new private notes. Tokens in it stay in the launch, for this wallet alone. */
  leaveLaunch(v: Launch, p: LaunchPocket): Promise<Entry> {
    return this.#do("Take SOL out of " + v.symbol, async () => {
      const { node, n } = await this.#pinned();
      for (let tries = 0; ; tries++) {
        const now = await this.#launch(node, v.home), q = now.pockets.find(q => q.index === p.index && q.signer === p.signer && q.opened === p.opened);
        if (!q || q.parked) throw new Error("That pocket is empty already.");
        const out = await this.wallet.approve({ launchClose: { of: { place: { home: v.home, index: String(q.index), opened: q.opened }, cash: q.cash, tokens: q.tokens, asset: v.asset } } }) as { ticket: string[]; records: unknown[] };
        try {
          const { seq } = await node.launch<{ seq: string }>("session-close", { number: v.number, home: words(v.home), nonce: new U64(now.nonce), index: q.index,
            operation: { op: "close", session_cm: words(q.session), ticket: out.ticket.map(t => [...unhex(t)]), records: out.records.map(recorded) } });
          await this.#until(node, n, BigInt(seq));
          return { seq: String(seq), detail: q.cash + " lamports were paid into new private notes of yours." };
        } catch (e) {
          const after = await this.#launchAfter(node, v.home, now.nonce);
          if (!after.pockets.some(r => r.index === q.index && r.opened === q.opened && !r.parked)) return { detail: q.cash + " lamports were paid into new private notes of yours." };
          if (after.nonce === now.nonce || tries >= 3) throw e;
        }
      }
    });
  }

  // --- Shielded notes ---

  async quote(sell: boolean, amount: bigint, privateFlow = true): Promise<string> {
    const { node, n } = await this.#pinned();
    if (!privateFlow) return (await node.quote(sell, amount)).pays;
    const { pool, flowBuyLotFee } = await node.state();
    if (pool && n.flow && flowBuyLotFee === undefined) throw new Error("The node does not say what clearing a lot costs.");
    const q = pool && n.flow && flowQuote(n.flow, sell, amount, BigInt(flowBuyLotFee ?? "0"), BigInt(pool.lamports), BigInt(pool.tokens));
    if (!q) throw new Error("This amount must fund a whole lot at the current price.");
    return String(q.pays);
  }

  faucet(): Promise<Entry> {
    return this.#do("Test SOL from the faucet", async () => {
      const { node, me, here } = await this.#pinned();
      const before = BigInt((await this.#mine()).lamports), got = await node.lamports(here, me), given = BigInt(got.lamports);
      const paid = { signature: got.signature, moved: got.lamports, detail: BigInt(got.above) ? `And ${got.above} lamports on Devnet, for this wallet's fees there.` : "" };
      for (let pause = 200, end = Date.now() + PATIENCE; Date.now() < end; await wait(pause), pause = Math.min(1_000, pause * 2)) {
        const now = await failing(this.#account(here));
        if (now && !("error" in now) && BigInt(now.lamports) >= before + given) return { seq: now.seq, ...paid };
      }
      return { ...paid, detail: "Solana has it, and no batch has taken it in yet." };
    });
  }

  // If the page closed between /swap and the activity write, recover the
  // identifiers locally. Do not sign again or re-send anything to the node.
  async #orders(includeOld = false): Promise<Entry[]> {
    const entries = await this.activity();
    const pin = entries.some(a => a.keeperPin) ? await this.#keeperPin() : undefined;
    for (const a of entries) {
      if (a.keeperPin && a.keeperPin !== pin) continue;
      if (!a.draft || a.status === "working") continue;
      if (a.offer) { await this.#recorded(a); continue; }
      const r = await this.wallet.approve({ flowReceipt: { id: a.id } }).catch(() => undefined);
      // Another tab can see a draft while the signing wallet is still
      // preparing the proof. An empty receipt cannot retire that draft.
      if (!r) continue;
      if (!Object.keys(r).length && a.status === "failed") {
        await this.#note(a.id, { draft: undefined });
        a.draft = undefined;
        continue;
      }
      const hash = (v: unknown): v is string => typeof v === "string" && /^[0-9a-f]{64}$/.test(v);
      if (!hash(r.intent) || !hash(r.nullifier) || (r.secondNullifier !== undefined && !hash(r.secondNullifier)) ||
        typeof r.until !== "string" || !/^\d{1,20}$/.test(r.until)) continue;
      a.offer = { ...a.draft, recovery: "pending", intent: r.intent, nullifier: r.nullifier, until: r.until,
        ...(r.secondNullifier ? { secondNullifier: r.secondNullifier } : {}) };
      a.status = "unconfirmed";
      a.detail = "Recovered the signed order. Its outcome is unconfirmed.";
      await this.#note(a.id, { status: a.status, detail: a.detail, offer: a.offer });
      await this.#recorded(a);
    }
    return includeOld ? entries : entries.filter(a => !a.keeperPin || a.keeperPin === pin);
  }

  /** Check again, even after a later spend. A failed read never returns a cached balance. */
  async checkOrder(id: string): Promise<FlowOutcome> {
    const entry = (await this.#orders(true)).find(a => a.id === id);
    if (!entry || entry.status === "working") throw new Error("No saved order to check.");
    return this.#readOrder(entry);
  }

  async #readOrder(a: Entry): Promise<FlowOutcome> {
    const local = a.offer ?? a.draft;
    const r = await this.wallet.approve({ flowReceipt: { id: a.id, inspect: true } });
    const o = r.order as FlowTerms, outcome = r.outcome as FlowOutcome;
    if (!o || !outcome || !local || local.amount !== o.amount || local.sell !== o.sell || local.least !== o.least ||
        local.to !== o.to || !!local.recursiveSpend !== !!o.recursiveSpend || !!local.tradeNow !== o.tradeNow || !!local.delegated !== o.collectForMe ||
        a.keeperPin !== r.keeperPin || !!a.keeperPin !== o.useKeeper || typeof r.nullifier !== "string" ||
        (a.offer && (a.offer.intent !== outcome.intent || a.offer.until !== o.until ||
          a.offer.nullifier !== r.nullifier || a.offer.secondNullifier !== r.secondNullifier))) {
      throw new Error("Missing or mismatched order receipt.");
    }
    const offer = { ...local, until: o.until, intent: outcome.intent, nullifier: r.nullifier,
      ...(typeof r.secondNullifier === "string" ? { secondNullifier: r.secondNullifier } : {}), gone: outcome.state === "credited" };
    const status = outcome.state === "credited" || outcome.state === "entitled" ? "done" : "unconfirmed";
    const change: Partial<Entry> = { flowOutcome: outcome, offer, status, detail: describeFlow(outcome, o) };
    await this.#note(a.id, change);
    Object.assign(a, change);
    return outcome;
  }

  async #keeperPin(): Promise<string | undefined> {
    const n = await this.wallet.network(), account = this.wallet.account;
    return n?.flow && account ? flowPin(n, account.address) : undefined;
  }

  async #recorded(a: Entry): Promise<void> {
    // Keep the draft as a cleanup marker across a second interruption.
    try {
      if (a.keeperPin && !(await this.activity()).some(e => e.id === a.id && e.offer?.intent === a.offer?.intent)) return;
      await this.wallet.approve({ flowReceipt: { id: a.id, recorded: true, intent: a.offer?.intent } });
      await this.#note(a.id, { draft: undefined });
      a.draft = undefined;
    } catch { /* A later tab can finish the acknowledgement. */ }
  }

  /** `to` is a payment address of somebody else, who is paid instead of this wallet. */
  async swap(sell: boolean, amount: bigint, least: bigint, to?: string, useKeeper = false, opts?: { tradeNow?: boolean; replaceId?: string; recursiveSpend?: boolean }): Promise<Entry> {
    const submit = () => this.#swap(sell, amount, least, to, useKeeper, opts);
    // A click while the first submission is in flight cannot authorize a
    // retry of a timeout the user has not seen yet.
    if (!globalThis.navigator?.locks) return submit();
    return await navigator.locks.request("solana2-keeper-swap", { ifAvailable: true }, lock => {
      if (!lock) throw new Unconfirmed("A private order is already in progress.");
      return submit();
    });
  }

  async #swap(sell: boolean, amount: bigint, least: bigint, to: string | undefined, useKeeper: boolean, opts?: { tradeNow?: boolean; replaceId?: string; recursiveSpend?: boolean }): Promise<Entry> {
    const tradeNow = opts?.tradeNow === true, replaceId = opts?.replaceId, recursiveSpend = opts?.recursiveSpend === true;
    // Match the encrypted wallet journal before selecting or merging any
    // new inputs. All three collection modes can lose their first reply.
    const prior = !replaceId ? (await this.activity()).find(a => {
      const o = a.offer ?? a.draft;
      return o && !a.offer?.gone && !!(a.keeperPin || o.delegated || o.useKeeper) === useKeeper &&
        o.sell === sell && o.amount === String(amount) && o.least === String(least) && o.to === to && !!o.tradeNow === tradeNow;
    }) : undefined;
    let retry: Entry | undefined;
    if (prior) {
      if (prior.keeperPin && prior.keeperPin !== await this.#keeperPin()) throw new Unconfirmed("Return to the original network, keeper and epoch to check this order.");
      const previous = (await this.#orders()).find(a => a.id === prior.id);
      if (!previous || (previous.draft && !previous.offer)) throw new Unconfirmed("Check the original order in Activity.");
      if (previous.offer) {
        if (!!previous.offer.recursiveSpend !== recursiveSpend) throw new Unconfirmed("Different spend proof for this order.");
        // A listing observed on recovery can retire the bulky packet.
        // Its disappearance cannot authorize another spend. Keep using
        // the same compact receipt, including after expiry or a restart.
        if (previous.status === "done" || previous.offer.recovery === "listed") return previous;
        retry = previous;
      }
    }
    return this.#do(tradeNow ? "Private swap (trade now)" : "Private swap", async id => {
      const { node, n, address } = await this.#pinned();
      let s0 = await this.#shielded(node, n);
      await this.#requireAction(n, node, s0, "flowCurve", s0.of.account, s0.of);
      if (!n.flow) throw new Error("This network has no pinned flow epoch key and settlement keeper.");
      const needsKeeper = (s0.of.exit as { legs?: boolean } | null | undefined)?.legs === true;
      if (needsKeeper && !useKeeper) throw new Error("This vault requires a keeper. Choose keeper collection to share your order terms.");
      if (recursiveSpend && (this.#options.allowUnprovedVenues || s0.of.proofMode !== "l1_proof" ||
          (s0.of.exit as { legs?: boolean } | null)?.legs !== false)) {
        throw new Error("This account does not support recursive deferred orders.");
      }
      const keeperPin = needsKeeper ? await flowPin(n, address) : undefined;
      if (retry && retry.keeperPin !== keeperPin) throw new Unconfirmed("The original flow market changed.");
      const entries = await this.#orders();
      const replaced = replaceId ? entries.find(a => a.id === replaceId)?.offer : undefined;
      const avoid = entries.flatMap(a => a.offer && !a.offer.gone && a.id !== replaceId ? [a.offer.nullifier, ...(a.offer.secondNullifier ? [a.offer.secondNullifier] : [])] : []).concat(s0.openedNotes ?? []);
      const giveAsset = sell ? String(s0.of.asset) : "0";
      // Previously submitted orders can still recover after the window
      // closes. Only a fresh approval needs the producer's next proposal.
      const checkWindow = async () => {
        if (retry || !n.flow?.proofWindow) return;
        const stop = orderStop(n.flow.proofWindow, await node.next(), s0.batches);
        if (stop) throw new Error(stop);
      };
      await checkWindow();
      const starting = s0.batches;
      if (!retry) s0 = await this.#ensureCoverable(id, node, n, s0, giveAsset, amount, avoid);
      const delegated = useKeeper && !needsKeeper;
      const draft = { ...(recursiveSpend ? { recursiveSpend } : {}), ...(delegated ? { delegated } : {}), ...(useKeeper ? { useKeeper } : {}), ...(tradeNow ? { tradeNow } : {}), ...(to ? { to } : {}), sell, amount: String(amount), least: String(least) };
      await this.#note(id, { draft, ...(keeperPin ? { keeperPin } : {}) });
      if (!(await this.activity()).some(a => a.id === id && a.keeperPin === keeperPin &&
          a.draft && JSON.stringify(a.draft) === JSON.stringify(draft))) {
        throw new Error("The wallet could not save the order before submission.");
      }
      let p!: Record<string, unknown>;
      for (let merges = 0; ; merges++) {
        const { of } = s0;
        if (merges || s0.batches !== starting) await checkWindow();
        const baseUntil = BigInt(s0.slot) + WAITS;
        const until = replaced && BigInt(replaced.until) >= baseUntil ? BigInt(replaced.until) + 1n : baseUntil;
        try {
          p = await this.#withNotes(of, () => this.wallet.approve({ submitFlowOrder: { receiptId: id, receiptPin: keeperPin, retryIntent: retry?.offer?.intent, of, sell, amount, least, until, to, avoid, useKeeper: useKeeper && needsKeeper,
            ...(recursiveSpend ? { recursiveSpend } : {}), ...(delegated ? { collectForMe: true } : {}), ...(tradeNow ? { tradeNow: true } : {}) } }));
          break;
        } catch (e) {
          if (retry || avoid.length === 0 || merges >= 32 || !/merge notes (?:two at a time )?first/i.test(said(e))) throw e;
          const next = await this.#mergeOne(id, node, n, s0, giveAsset, avoid, `Merging notes (${merges + 1}) before sending…`);
          if (!next) throw e;
          s0 = next;
        }
      }
      const result = p.settled as { rolledBack?: boolean; withdrawn?: boolean; pendingSelfSettle?: boolean; unanswered?: boolean; closed?: boolean; shut?: boolean; waits?: boolean; price?: string; money?: string; goods?: string };
      const offer = { ...draft,
        ...(result?.unanswered ? { recovery: "pending" as const } : retry ? { recovery: "listed" as const } : {}),
        intent: String(p.spend).slice(192, 256), nullifier: String(p.nullifier),
        ...(typeof p.secondNullifier === "string" ? { secondNullifier: p.secondNullifier } : {}), until: String(p.until),
        ...(!tradeNow ? { waitUntilMs: Date.now() + FLOW_WAIT_ASK_MS } : {}) };
      if (!result || (keeperPin && result.pendingSelfSettle) || (retry && (retry.offer?.intent !== offer.intent ||
          retry.offer.until !== offer.until || retry.offer.nullifier !== offer.nullifier || retry.offer.secondNullifier !== offer.secondNullifier))) {
        throw new Unconfirmed("The wallet did not return a matching order receipt.");
      }
      if (replaceId && replaced && !result.unanswered && String(p.nullifier) === replaced.nullifier) {
        await this.#note(replaceId, { offer: { ...replaced, gone: true } });
      }
      const unmet = result.waits === false && !result.pendingSelfSettle && !result.money;
      const live = result.unanswered || result.shut || result.waits || result.pendingSelfSettle || unmet;
      // An acknowledgement can put an order in the window. It cannot
      // identify a credit or place this transaction in the current tip.
      const outcome = (): Partial<Entry> => {
        if (result.unanswered) return { status: "unconfirmed", offer, detail: "No confirmed batch for this order yet. Check settled notes in Activity. Do not submit the order again." };
        if (unmet && result.rolledBack) return { offer, status: "unconfirmed", detail: "The node reports that the trade was rolled back. Check settled notes before placing another order." };
        if (unmet && result.withdrawn) return { offer, status: "unconfirmed", detail: "The node reports that a note renewal withdrew this order. Check for the replacement note before placing another order." };
        if (result.shut || result.closed || unmet) return { offer, status: "unconfirmed", detail: "The node reports the order closed. Check settled notes before placing another order." };
        if (delegated && (result.waits || result.pendingSelfSettle)) return { offer, detail: "The keeper can collect both notes after clearing. You can also collect them yourself." };
        if (result.pendingSelfSettle) return { offer, detail: "The node lists this order for collection." };
        if (result.waits) return { offer, detail: useKeeper ? "The keeper lists the order for clearing." : "Waiting for clearing. Reopen this wallet here to collect both notes." };
        return { status: "unconfirmed", detail: "Check settled notes in Activity for both payouts. Do not submit the order again." };
      };
      if (keeperPin) return { keeperPin, offer, ...outcome() };
      await this.#note(id, { draft: undefined, offer: live ? offer : { ...offer, gone: true } });
      await this.wallet.approve({ flowReceipt: { id, recorded: true } }).catch(() => {});
      return outcome();
    }, retry);
  }

  /** Collect cleared orders unless the user chose a keeper. No additional approval is needed here because a settlement pays whom the approved order names, by the rule that
   *  the clearing is, and spends nothing. What fails stays where it is, for as long as it takes, and is tried again at the next call. */
  async collectOrders(): Promise<number> {
    if (this.#collecting) return 0;
    this.#collecting = true;
    let done = 0;
    try {
      const { node, n } = await this.#pinned();
      const activity = await this.#orders();
      const delegated = new Set(activity.filter(e => e.offer?.delegated).map(e => e.id));
      const cleared = this.#waiting(await this.#shielded(node, n), activity).filter(w => w.cleared && !delegated.has(w.id));
      for (const { id } of cleared) await this.settleFlow(id).then(() => { done++; }, () => {});
    } finally { this.#collecting = false; }
    return done;
  }
  #collecting = false;

  /** Keep waiting for 3 non-public orders. If the order's window already expired, submit a fresh `Private` order (with wallet approval). */
  async waitOnFlow(id: string): Promise<Entry> {
    const { node, n } = await this.#pinned(), s = await this.#shielded(node, n), entries = await this.#orders();
    const a = entries.find(e => e.id === id), o = a?.offer;
    if (!a || !o) throw new Error("That waiting offer is no longer recorded.");
    const w = this.#waiting(s, entries).find(x => x.id === id);
    if (!w || w.cleared) return a;
    if (!w.over) {
      const next = { ...o, waitUntilMs: Date.now() + FLOW_WAIT_ASK_MS };
      await this.#note(id, { offer: next });
      return { ...a, offer: next, detail: "Still waiting for 3 non-public orders." };
    }
    return this.swap(o.sell, BigInt(o.amount), BigInt(o.least), o.to, o.useKeeper === true || o.delegated === true, { tradeNow: false, replaceId: id, recursiveSpend: !!o.recursiveSpend });
  }

  /** Owner explicitly chose to trade now even with fewer than 3 non-public orders ("trade now though the others in the batch may work out your order"). */
  async tradeNowFlow(id: string): Promise<Entry> {
    const entries = await this.#orders();
    const o = entries.find(e => e.id === id)?.offer;
    if (!o) throw new Error("That waiting offer is no longer recorded.");
    return this.swap(o.sell, BigInt(o.amount), BigInt(o.least), o.to, o.useKeeper === true || o.delegated === true, { tradeNow: true, replaceId: id, recursiveSpend: !!o.recursiveSpend });
  }

  /** Ask the owner in the wallet's own window what to do when a private order's wait runs out: wait on, trade now, or take it back. Never falls back silently. */
  async decideWaitingFlow(id: string): Promise<Entry | undefined> {
    const { node, n } = await this.#pinned(), s = await this.#shielded(node, n), entries = await this.#orders();
    const w = this.#waiting(s, entries).find(x => x.id === id);
    if (!w || w.cleared || w.opened) return undefined;
    if (!this.wallet.askFlowWait) throw new Error("This wallet does not support interactive wait prompts; choose waitOnFlow, tradeNowFlow, or renew directly.");
    const choice = await this.wallet.askFlowWait({
      nonPublic: w.windowNonPublic ?? 0,
      publicMaker: w.windowPublicMaker ?? 0,
      needed: LEAST_PRIVATE_ORDERS,
      expired: w.over,
    });
    if (choice === "wait") return this.waitOnFlow(id);
    if (choice === "trade_now") return this.tradeNowFlow(id);
    if (choice === "take_back") return this.renew(id);
    return undefined;
  }

  /** Recreate an order from the sealed activity log and the current public clearing. */
  settleFlow(id: string): Promise<Entry> {
    return this.#do("Collect a private swap", async () => {
      const { node, n } = await this.#pinned(), state = await this.#shielded(node, n);
      const offer = (await this.activity()).find(a => a.id === id)?.offer;
      const clear = state.pendingFlowSettles?.find(c => c.escrowCm === offer?.intent);
      if (!offer || !clear) throw new Error("This order has no pending payout.");
      const { nullifier, secondNullifier, sell, amount, least, until, to } = offer;
      const { tick, price, size, kBuy, kSell } = clear;
      const packet = await this.wallet.approve({ settleFlowOrder: {
        of: state.of, nullifier, secondNullifier, sell, amount, least, until, to, tick: String(tick), price, size, kBuy, kSell,
      } });
      if (packet.escrowCm !== offer.intent || !packet.proof) throw new Error("The proof is for another order.");
      const receipt = await node.desk<{ money: string; goods: string }>("/flow-settle", packet);
      if (receipt.money !== (packet.moneyRecord as { commitment: string }).commitment ||
          receipt.goods !== (packet.goodsRecord as { commitment: string }).commitment) throw new Error("The node returned other payout notes.");
      const s = await this.#shielded(node, n);
      const checked = this.#checked(n, s);
      if (!checked || !Array.isArray(s.of.leaves) || ![receipt.money, receipt.goods].every(cm => (s.of.leaves as string[]).includes(cm))) {
        throw new Error("The wallet has not seen both payouts in a signed batch yet.");
      }
      return { detail: "Collection submitted. Check settled notes on the original order for independent confirmation." };
    });
  }

  /** Take the note of an offer that was not filled back, whatever the node does with the offer. */
  renew(id: string): Promise<Entry> {
    return this.#do("Offer taken back", async () => {
      const { node, n } = await this.#pinned(), { of } = await this.#shielded(node, n), offer = (await this.activity()).find(a => a.id === id)?.offer;
      if (!offer) throw new Error("There is no such offer.");
      const p = await this.#withNotes(of, () => this.wallet.approve({ shieldedRenew: { of, nullifier: offer.nullifier } }));
      await node.desk("/renew", { spend: p.spend, kept: p.payout, rest: p.change });
      const s = await this.#shielded(node, n);
      return { seq: this.#checked(n, s)!.seq, detail: `Your note of ${offer.amount} ${offer.sell ? "units of asset " + of.asset : "lamports"} or more is a new note, and no batch can fill the offer.` };
    });
  }

  /** The note of `lamports` that this wallet makes for the order from another chain with the nullifier `order`, before anything is paid: what the order's terms name. */
  orderNote(order: string, lamports: bigint): { commitment: string; ciphertext: string; body: string } {
    return this.wallet.core.call({ orderNote: { order, lamports: String(lamports) } });
  }

  /** The address of the wallet's public account, made now if there is none. It takes no SOL: an order's deposit can be the first that it has. */
  async opened(): Promise<string> {
    const here = await this.here();
    if (await this.#account(here) === null) await this.open();
    return here;
  }

  /** Lamports of the wallet's public account into a private note of its own. With `order`, the nullifier of an order from another chain, it is the note that `orderNote` gives. */
  shield(lamports: bigint, order?: string): Promise<Entry> {
    return this.#do("Paid into the private balance", async () => {
      const { node, n } = await this.#pinned(), a = await this.#mine(), { of } = await this.#shielded(node, n);
        const seq = await this.#update(a, lamports, FEE, { shield: { account: of.account, ...(order === undefined ? {} : { order }) } });
      return { seq: String(seq), moved: String(-(lamports + FEE)), detail: `Everybody sees that ${lamports} lamports went in. What you do with the note is private.` };
    });
  }

  /** Pay from the settled public account. An SPL inbox entry alone gives no spending authority. */
  shieldReturn(asset: bigint, tokens: bigint, change: bigint): Promise<Entry> {
    return this.#do("Paid call proceeds into the private balance", async () => {
      const { node, n } = await this.#pinned(), a = await this.#mine(), { of } = await this.#shielded(node, n);
      if (asset <= 0n || asset !== BigInt(of.asset)) throw new Error("The pool cannot take this return asset.");
      if (tokens <= 0n || change < 0n || tokens > BigInt(a.tokens) || change + FEE > BigInt(a.lamports)) throw new Error("The public account needs the proceeds, change and fee first.");
      const seq = await this.#update(a, change, FEE, { shieldReturn: { account: of.account, asset: String(asset), tokens: String(tokens) } });
      return { seq: String(seq), moved: String(-(change + FEE)), detail: `Shielded ${tokens} units of asset ${asset} and ${change} lamports.` };
    });
  }

  /** Solana opens an address with the least that an account there holds, or more. Less waits in the vault until something is at the address, for nobody who has the exit paid adds to it. With `at`, what is
   *  at that address counts. Of a note's exit it is not asked, for the question would tell the server whose address the wallet asks after: then `lamports` alone have to do. */
  async #opens(solana: Solana, lamports: bigint, at?: string): Promise<void> {
    const [least, has] = await Promise.all([solana.rent(0), at === undefined ? 0n : solana.balance(base58(at))]);
    if (has + lamports < least) throw new Error(at === undefined ? `Send ${least} lamports or more to Solana. A private payment does not ask what is at the address already, and Solana opens none with less.`
      : `Solana opens an address with ${least} lamports or more, and this one has ${has}. Send more, or bring some to it first.`);
  }

  async tabs(): Promise<SavedTab[]> {
    const tabs = (await this.#lists.get("payword") ?? []) as SavedTab[];
    return tabs.map(t => ({ ...t }));
  }

  async #saveTab(t: SavedTab) {
    const rest = (await this.tabs()).filter(x => x.commitment !== t.commitment);
    await this.#lists.set("payword", [t, ...rest]);
  }

  openTab(request: string, price: bigint, count: bigint, lifetime: bigint, asset = "0"): Promise<Entry> {
    return this.#do("Open streaming tab", async () => {
      const { node, n } = await this.#pinned(), s = await this.#shielded(node, n);
      if (!this.#checked(n, s) || !s.l1Proved || s.of.payWord !== true) throw new Error("This node has not advertised proof-settled tabs.");
      if (price < 1n || count < 1n || count > 16n || lifetime < 1n) throw new Error("Use a positive price and lifetime, and 1 to 16 ticks.");
      const recipient = tabRecipient(request), terms = { asset, deposit: String(price * count), unitPrice: String(price), maxTicks: String(count),
        expirySlot: String(BigInt(s.slot) + lifetime), payeeOwnerRoot: recipient.payeeOwnerRoot, refundNonce: tabNonce() };
      const p = await this.#withNotes(s.of, () => this.wallet.approve({ payWordOpen: { ...terms, of: s.of } }));
      const tab: SavedTab = { ...terms, k: "0", nonce: recipient.nonce, account: s.of.account, vault: n.vault,
        commitment: String(p.channelCommitment), payRoot: String(p.payRoot), chanSecret: String(p.chanSecret), saltIn: String(p.saltIn),
        payerRefundOwnerRoot: String(p.payerRefundOwner), refundAddress: String(p.refundAddress), refundCoins: String(p.refundCoins) };
      // Keep the refund witness even if submission succeeds and the response is lost.
      await this.#saveTab(tab);
      await node.desk("/payword-open", { spend: p.spend, changeRecord: p.change });
      const after = await this.#afterRenew(node, n, String(p.nullifier), tab.commitment);
      return { seq: this.#checked(n, after)!.seq, detail: "Channel funded. Release one tick at a time." };
    });
  }

  advanceTab(commitment: string): Promise<Entry> {
    return this.#do("Release payment tick", async () => {
      const t = (await this.tabs()).find(x => x.commitment === commitment);
      if (!t) throw new Error("No such tab.");
      const { node, n } = await this.#pinned(), s = await this.#shielded(node, n), k = String(BigInt(t.k) + 1n);
      if (!this.#checked(n, s)) throw new Error("Wait for a signed batch.");
      const p = await this.wallet.approve({ payWordTick: { ...closeFields(t, s, n.vault), k, authNonce: t.refundNonce } });
      if (typeof p.frame !== "string") throw new Error("The wallet returned no payment tick.");
      await this.#saveTab({ ...t, k, frame: p.frame });
      return { detail: `Tick ${k} issued. Send it privately to the recipient.` };
    });
  }

  closeTab(action: { token: string } | { refund: string }): Promise<Entry> {
    return this.#do("Close streaming tab", async () => {
      const refund = "refund" in action;
      const t = refund ? (await this.tabs()).find(x => x.commitment === action.refund) : readTick(action.token);
      if (!t) throw new Error("No such tab.");
      const { node, n } = await this.#pinned(), s = await this.#shielded(node, n);
      if (!this.#checked(n, s)) throw new Error("Wait for a signed batch.");
      const auth = refund && "refundNonce" in t ? { k: "0", authNonce: t.refundNonce } : { k: t.k, frame: t.frame, authNonce: t.nonce };
      const p = await this.wallet.approve({ payWordSettle: { ...closeFields(t, s, n.vault), ...auth } });
      await node.desk("/payword-settle", { settlement: p.settlement, payeeRecord: p.payeeRecord, refundRecord: p.refundRecord });
      const after = await this.#afterRenew(node, n, String(p.nullifier), String(refund ? p.refundCommitment : p.payeeCommitment));
      if (refund) await this.#lists.set("payword", (await this.tabs()).filter(x => x.commitment !== t.commitment));
      return { seq: this.#checked(n, after)!.seq, detail: refund ? "Deposit reclaimed." : "Payment settled in private notes." };
    });
  }

  /** Wait until the node's checked state reflects a submitted renewal (`nf` spent and `commitment` present).
   *  The public front caches `GET /state` for 1 s and light clients can lag the sequencer briefly, so reading
   *  once right after `POST /renew` could otherwise return the pre-renew notes and fail the next step. */
  async #afterRenew(
    node: Node, n: Network, nf: string | undefined, commitment: string | undefined,
  ): Promise<NodeState & { of: NonNullable<NodeState["of"]> }> {
    for (let pause = 150, end = Date.now() + PATIENCE; ; await wait(pause), pause = Math.min(500, pause * 2)) {
      const s = await this.#shielded(node, n).catch(e => { throw new Unconfirmed(said(e)); });
      const leaves = Array.isArray(s.of.leaves) ? s.of.leaves as string[] : [];
      const spent = nf !== undefined && s.of.spent.includes(nf);
      const made = commitment !== undefined && leaves.includes(commitment);
      const ready = (nf !== undefined && commitment !== undefined) ? (spent && made) : (spent || made);
      if (ready) return s;
      if (Date.now() > end) throw new Unconfirmed("The node has not shown the merged note yet.");
    }
  }

  /** Run one 2-in `/renew` merge avoiding `avoid` and wait until `/state` reflects it. Returns `null` if fewer than two free notes exist. */
  async #mergeOne(
    id: string, node: Node, n: Network, s: NodeState & { of: NonNullable<NodeState["of"]> },
    asset: string, avoid: readonly string[], detail: string | null,
  ): Promise<(NodeState & { of: NonNullable<NodeState["of"]> }) | null> {
    if (detail !== null) await this.#note(id, { detail });
    let p: Record<string, unknown>;
    try {
      p = await this.#withNotes(s.of, () => this.wallet.approve({ shieldedRenew: { of: s.of, asset, avoid } }));
    } catch (e) {
      if (said(e).includes(NEED_TWO_NOTES)) return null;
      throw e;
    }
    const receipt = await node.desk<{ commitment?: string }>("/renew", { spend: p.spend, kept: p.payout, rest: p.change });
    const nf = typeof p.nullifier === "string" ? p.nullifier : undefined;
    const cm = typeof receipt?.commitment === "string" ? receipt.commitment : (p.payout as { commitment?: string } | undefined)?.commitment;
    return this.#afterRenew(node, n, nf, cm);
  }

  /** Merge fragmented unspent notes of `asset` over `/renew` (`2-in / 3-out Op::Renew`, settled on L1).
   *  Stops once at most `targetNotes` notes remain (default 2 so the full balance fits one spend without serializing on a single change note). */
  mergeNotes(asset: string, targetNotes = 2): Promise<Entry> {
    return this.#do("Merged private notes", async id => {
      const { node, n } = await this.#pinned();
      const avoid = (await this.activity()).flatMap(a => a.offer && !a.offer.gone ? [a.offer.nullifier, ...(a.offer.secondNullifier ? [a.offer.secondNullifier] : [])] : []);
      let s = await this.#shielded(node, n), merges = 0;
      const start = (await this.#withNotes(s.of, () => this.wallet.holdings(s.of))).filter(h => !h.spent && h.asset === asset && BigInt(h.amount) > 0n).length;
      const planned = Math.max(0, start - targetNotes);
      for (; merges < 32; merges++) {
        const held = (await this.#withNotes(s.of, () => this.wallet.holdings(s.of))).filter(h => !h.spent && h.asset === asset && BigInt(h.amount) > 0n);
        if (held.length <= targetNotes || held.length < 2) break;
        const next = await this.#mergeOne(id, node, n, s, asset, avoid, planned > 0 ? `Merging ${merges + 1} of ${planned}…` : null);
        if (!next) break;
        s = next;
      }
      if (merges === 0) throw new Error(s.of.recordsWhole === false ? PARTIAL_NOTES : "Nothing to merge: fewer than two eligible notes of this asset.");
      return { seq: this.#checked(n, s)!.seq, detail: `Merged notes in ${merges} ${merges === 1 ? "step" : "steps"}.` };
    });
  }

  /** Where 3+ unspent notes cover `needed` but no 1 or 2 notes do, cascade 2-in `/renew` merges first so the subsequent spend succeeds on L1. */
  async #ensureCoverable(
    id: string, node: Node, n: Network, s0: NodeState & { of: NonNullable<NodeState["of"]> }, asset: string, needed: bigint, avoid: readonly string[],
  ): Promise<NodeState & { of: NonNullable<NodeState["of"]> }> {
    let s = s0;
    for (let step = 0; step < 32; step++) {
      const amounts = (await this.#withNotes(s.of, () => this.wallet.holdings(s.of)))
        .filter(h => !h.spent && h.asset === asset && BigInt(h.amount) > 0n)
        .map(h => BigInt(h.amount))
        .sort((a, b) => (a < b ? 1 : a > b ? -1 : 0));
      if (amounts.length <= 2) return s;
      const topTwo = (amounts[0] ?? 0n) + (amounts[1] ?? 0n);
      if (topTwo >= needed) return s;
      const total = amounts.reduce((acc, v) => acc + v, 0n);
      if (total < needed) return s;
      const next = await this.#mergeOne(id, node, n, s, asset, avoid, `Merging notes (${step + 1}) before sending…`);
      if (!next) return s;
      s = next;
    }
    return s;
  }

  /** Have the wallet approve a spend of `needed` lamports of its notes, and merge notes first where no two of them have as much.  */
  async #outOfNotes(
    id: string, node: Node, n: Network, s0: NodeState & { of: NonNullable<NodeState["of"]> }, needed: bigint,
    request: (of: NonNullable<NodeState["of"]>, avoid: string[]) => Record<string, unknown>,
    asset = "0",
  ): Promise<{ s: NodeState & { of: NonNullable<NodeState["of"]> }; p: Record<string, unknown> }> {
    const avoid = (await this.activity()).flatMap(a => a.offer && !a.offer.gone ? [a.offer.nullifier, ...(a.offer.secondNullifier ? [a.offer.secondNullifier] : [])] : []);
    let s = await this.#ensureCoverable(id, node, n, s0, asset, needed, avoid);
    for (let retry = 0; ; retry++) {
      try { return { s, p: await this.#withNotes(s.of, () => this.wallet.approve(request(s.of, avoid))) }; }
      catch (e) {
        if (avoid.length === 0 || retry >= 32 || !/merge notes (?:two at a time )?first/i.test(said(e))) throw e;
        const next = await this.#mergeOne(id, node, n, s, asset, avoid, `Merging notes (${retry + 1}) before sending…`);
        if (!next) throw e;
        s = next;
      }
    }
  }
  /** Confidential transfer, with an explicit u64 asset and base-unit amount. */
  payNote(asset: string, amount: bigint, address: string): Promise<Entry> {
    return this.#do("Send private notes", async id => {
      const { node, n } = await this.#pinned(), s = await this.#shielded(node, n);
      if (!/^(0|[1-9][0-9]{0,19})$/.test(asset) || BigInt(asset) >= 1n << 64n || amount <= 0n) throw new Error("Invalid asset or amount.");
      if (s.of.asset !== "0" && asset !== "0" && s.of.asset !== asset) throw new Error("This pool does not hold that asset.");
      const to = address.trim();
      if (!/^[0-9a-f]+$/i.test(to) || to.length % 2) throw new Error("Paste a shielded payment address.");
      const { p } = await this.#outOfNotes(id, node, n, s, amount, (of, avoid) => ({
        shieldedPay: { of, asset, lamports: String(amount), to, avoid },
      }), asset);
      const payout = p.payout as { commitment: string };
      await node.desk("/renew", { spend: p.spend, kept: payout, rest: p.change });
      const after = await this.#afterRenew(node, n, String(p.nullifier), payout.commitment);
      return { seq: this.#checked(n, after)!.seq, detail: `Sent ${amount} base units of asset ${asset}.` };
    });
  }

  /** Lamports of a note to an address on L1, without a word on whose they were. */
  exit(to: string, lamports: bigint): Promise<Entry> {
    return this.#do("Shielded exit", async id => {
      const { node, n, solana } = await this.#pinned(), at = address32(to);
      await this.#opens(solana, lamports);
      const { s, p } = await this.#outOfNotes(id, node, n, await this.#shielded(node, n), lamports + FEE,
        of => ({ shieldedExit: { of, to: at, lamports, fee: FEE } }));
      const { batches } = s;
      return this.#leaves(id, node, n, at, lamports, async () => {
        await node.desk("/exit", { to: at, lamports, fee: FEE, spend: p.spend, change: p.change });
        return BigInt(batches);
      }, true);
    });
  }

  /** Lock lamports of a note for a payment on an EVM chain. No key moves them from then on: they go to whoever has the receipt of exactly this payment in the contract at `delivery`, or, once a final
   *  block after `expiry` has none, into a new note of this wallet. What that takes is in the list before the node has the action. */
  payAbroad(o: { chainId: bigint; delivery: string; recipient: string; asset: string; amount: bigint; expiry: bigint; lamports: bigint }): Promise<Entry> {
    return this.#do("Locked for a payment on another chain", async id => {
      const { node, n } = await this.#pinned(), { of } = await this.#shielded(node, n), random = hex(crypto.getRandomValues(new Uint8Array(32)));
      const p = await this.#withNotes(of, () => this.wallet.approve({ reverseOrder: { of, ...o, fee: FEE, lockFee: FEE, random } })) as { spend: string; change: unknown; locked: Omit<Outbound, "asked"> };
      const asked = { chainId: String(o.chainId), delivery: o.delivery, recipient: o.recipient, asset: o.asset, amount: String(o.amount), expiry: String(o.expiry), lamports: String(o.lamports) };
      await this.#note(id, { outbound: { asked, ...p.locked } });
      const { seq } = await node.submit({ kind: "reverse_order_fund", terms_hex: p.locked.terms, salt: words(p.locked.salt), pays: { spend_wire_hex: p.spend, change: recorded(p.change) }, fee: new U64(FEE) });
      return { seq: String(seq), moved: String(-(o.lamports + FEE)), detail: "Whoever makes the payment has the lamports. If nobody does in time, they come back to you." };
    });
  }
  /** Where the lamports of `o` are by the last header: `none` before a batch has locked them, `locked`, or `closed` once they went on. */
  async abroad(o: Outbound): Promise<"none" | "locked" | "closed"> {
    const a = await this.#account(o.account);
    // Somebody may have sent lamports to the address before there was an account.
    return !a || a.commitment === null ? "none" : a.commitment === o.funded ? "locked" : "closed";
  }
  /** Take back what nobody paid for in time. The node and every other checks what the block shows; this wallet signs nothing, since the terms name its note. */
  takeBack(id: string, shown: Unpaid): Promise<Entry> {
    return this.#do("Taken back from a payment on another chain", async () => {
      const { node } = await this.#pinned(), o = (await this.activity()).find(a => a.id === id)?.outbound;
      if (!o) throw new Error("This wallet has no such order.");
      const { seq } = await node.submit({ kind: "reverse_order_settle", leg_hex: o.terms + unpaidMove(shown), refund: refundNote(o), record: recorded(o.record) });
      await this.#note(id, { outbound: { ...o, closed: true } });
      return { seq: String(seq), moved: o.back, detail: "It is a new private note of this wallet." };
    });
  }
  /** Note that an order's account has paid. */
  async settledAbroad(id: string): Promise<void> {
    const o = (await this.activity()).find(a => a.id === id)?.outbound;
    if (o && !o.closed) await this.#note(id, { outbound: { ...o, closed: true } });
  }

  /** Hand in the action `act`, which takes `lamports` to `to` on Solana and says the first batch that may have it; and find it there. */
  async #leaves(id: string, node: Node, n: Network, to: string, lamports: bigint, act: () => Promise<bigint | Enqueued>, ofNote = false, token?: TokenExit): Promise<Partial<Entry>> {
    const from = BigInt((await node.state()).batches);
    await this.#note(id, { leaving: { ...(token && { token }), to, lamports: String(lamports), from: String(from), until: String(from + LOOKS), ofNote } });
    // What was refused is not leaving. Left here it would be taken for the next one of the same amount to the same address.
    const seq = await act().catch(async e => { if (!unconfirmed(e) && !(e instanceof Unanswered)) await this.#note(id, { leaving: undefined }); throw e; });
    if (typeof seq !== "bigint") return queued(seq);
    const s = await node.state();
    this.#checked(n, s);
    const left = await this.#left(node, seq, BigInt(s.batches), to, lamports, ofNote, token);
    if (!left) throw new Unconfirmed("The wallet is still looking for the batch that pays this exit.");
    return left;
  }

  /** Look for what an entry says is leaving in the batches that came since the last look. One that none of them has was never taken by the node. */
  async #looks(node: Node, s: NodeState, a: Entry): Promise<void> {
    const { to, lamports, from, until, ofNote } = a.leaving!, now = BigInt(s.batches), end = now < BigInt(until) ? now : BigInt(until);
    const left = await failing(this.#left(node, BigInt(from), end, to, BigInt(lamports), ofNote, a.leaving!.token));
    if (left && "error" in left) return;
    const change: Partial<Entry> = left ? { status: "done", ...left } : { leaving: end === BigInt(until) ? undefined : { ...a.leaving!, from: String(end) } };
    Object.assign(a, change);
    await this.#note(a.id, change);
  }

  /** Find the exit in the batches from `from` to before `end`, by the headers. */
  async #left(node: Node, from: bigint, end: bigint, to: string, lamports: bigint, ofNote = false, token?: TokenExit): Promise<Partial<Entry> | null> {
    const known = new Set((await this.activity()).filter(a => a.exit).map(a => a.seq + "/" + a.exit!.index));
    for (let seq = from; seq < end; seq++) {
      const b = await node.batch(seq), paying = await this.#paying(b, to, token);
      const found = paying.find(x => BigInt(b.exits[x]!.lamports) === lamports && !known.has(seq + "/" + x));
      if (found !== undefined) return { seq: String(seq), moved: String(-(lamports + FEE)), exit: { ...(token && { token }), to, lamports: String(lamports), index: found, claimed: false, ...(ofNote ? { ofNote } : {}) }, leaving: undefined, detail: "" };
    }
    return null;
  }

  // --- The public account ---

  async #mine(appearing = false): Promise<Shown & { nonce: string; commitment: string }> {
    const { here } = await this.#pinned();
    const a = appearing ? await this.#appears(() => this.#account(here, true)) : await this.#account(here);
    if (!a || a.plain) throw new Error("Open the public account first.");
    if (!a.mine) throw new Error("The account has another key now than the wallet made it with.");
    return a as Shown & { nonce: string; commitment: string };
  }

  /** Make the account under the one-time key `under`: its batch, when the node has it.
   *  `create_account` is idempotent for the same address: if the node is stopping or restarting (`Unanswered`), retry until a receipt arrives;
   *  once a receipt arrives, never send again (only keep waiting); if a retry hits `Place` (already there or in the open batch), wait for the account and accept it only when it is `mine`. */
  async #make(node: Node, n: Network, under: string): Promise<number> {
    const address = this.wallet.core.call<string>({ accountAt: { key: under } });
    const make = { kind: "create_account", vk: words(under), commitment: words(PLAIN), number: new U64(0n), signer_pubkey_hex: null };
    const end = Date.now() + 90_000;
    const waitOpened = async (untilMs: number): Promise<number | undefined> => {
      for (let pause = 500; ; ) {
        const there = await failing(this.#account(address, true));
        if (there && !("error" in there)) {
          if (!there.plain && there.mine) {
            await this.wallet.madeOneTime();
            return Number(there.seq);
          }
          if (!there.plain && !there.mine) throw new Error("The account has another key now than the wallet made it with.");
        }
        if (Date.now() >= untilMs) return undefined;
        await wait(pause);
        pause = Math.min(2_000, pause * 2);
      }
    };
    for (let fullTries = 0, pause = 1_000, sent = false, receiptSeq: number | undefined; ; ) {
      let slot: string | undefined;
      try {
        if (receiptSeq !== undefined) {
          const got = await failing(this.#until(node, n, BigInt(receiptSeq)));
          if (!("error" in got)) {
            const there = await failing(this.#account(address, true));
            if (there && !("error" in there) && !there.plain && there.mine) return Number(there.seq);
            return receiptSeq;
          }
          const found = await waitOpened(Math.min(end, Date.now() + pause));
          if (found !== undefined) return found;
          if (Date.now() >= end) throw new Unconfirmed(got.error);
          pause = Math.min(4_000, pause * 2);
          continue;
        }
        if (sent) {
          const there = await failing(this.#account(address, true));
          if (there && !("error" in there)) {
            if (!there.plain && there.mine) {
              await this.wallet.madeOneTime();
              return Number(there.seq);
            }
            if (!there.plain && !there.mine) throw new Error("The account has another key now than the wallet made it with.");
          }
        }
        slot = (await node.next()).slot;
        sent = true;
        const { seq } = await node.submit(make);
        receiptSeq = seq;
        await this.wallet.madeOneTime();
        await this.#until(node, n, BigInt(seq));
        return seq;
      } catch (e) {
        if (sent && /\bPlace\b|already/i.test(said(e))) {
          const found = await waitOpened(end);
          if (found !== undefined) return found;
          throw e;
        }
        if (receiptSeq !== undefined) {
          if (Date.now() < end) {
            await wait(pause);
            pause = Math.min(4_000, pause * 2);
            continue;
          }
          throw e;
        }
        if (sent && e instanceof Unanswered) {
          const there = await failing(this.#account(address, true));
          if (there && !("error" in there)) {
            if (!there.plain && there.mine) {
              await this.wallet.madeOneTime();
              return Number(there.seq);
            }
            if (!there.plain && !there.mine) throw new Error("The account has another key now than the wallet made it with.");
          }
        }
        if (full(e)) {
          if (++fullTries === 5) throw e;
          if (slot !== undefined) await this.#after(node, slot);
          continue;
        }
        if (e instanceof Unanswered && Date.now() < end) {
          await wait(pause);
          pause = Math.min(4_000, pause * 2);
          continue;
        }
        throw e;
      }
    }
  }

  /** Make the wallet's account under its first one-time key. Lamports that came to its address first are in it. */
  open(): Promise<Entry> {
    return this.#do("Account opened", async () => {
      const { node, n, under } = await this.#pinned(), seq = await this.#make(node, n, under);
      await this.#mine(true);
      return { seq: String(seq), detail: "" };
    });
  }

  /** The faucet pays into an account that is there (Faucet::has_account), so the account is made first. A lost reply of either is never replayed. */
  async openAndFund(opened: () => void): Promise<Entry> {
    await this.open();
    opened();
    return this.faucet();
  }

  // --- Under one-time keys ---

  #batchHeader(n: Network, b: NodeBatch): Checked {
    const { package: light, data } = evidence(b);
    return this.wallet.core.call<Checked>({ verifyBatch: { anchor: n.anchor, light: light.length } }, concat([light, data]));
  }

  /** The first batch from `from` to before `end` that has one of the transactions `txs`, by what the committee signed. */
  async #having(node: Node, n: Network, txs: ReadonlySet<string>, from: bigint, end: bigint,
    inspect?: (head: Checked, tape: string, found: boolean, header: string) => boolean | void): Promise<bigint | undefined> {
    for (let seq = from; seq < end; seq++) {
      const b = await node.batch(seq), head = this.#batchHeader(n, b);
      if (head.seq !== String(seq)) throw new Error("The node shows another batch.");
      const found = transactions(b.data_hex).some(t => txs.has(t));
      if (inspect?.(head, b.data_hex, found, b.header_hex) !== false && found) return seq;
    }
    return undefined;
  }

  /** Have the wallet sign an update of its account, whose state is `at`, and hand it in: the batch that has it. `under` is the key of a payee's account that is made with it.
   *  It is done when a batch of the committee's has the transaction, and by no other sign: that an account went on may be somebody else's doing, who has the same link, or the same wallet elsewhere.
   *  It is signed once, with one one-time key, and good in every batch up to its last slot: until then it is sent again as it is, whether the door was busy or a batch went without it. It is signed
   *  anew when that slot is over, or when the account went on by something else, which makes the signature void: then with a one-time key that signed nothing. The ledger takes any later than the last
   *  it saw, and those between are void. The salt is of the payment and of the account as it was at the start, so all the tries are one transaction, and it is done once. */
  async #update(at: { nonce: string; commitment: string; under: string | null }, lamports: bigint, fee: bigint, what: Record<string, Record<string, unknown>>, under?: string, of?: Record<string, unknown>, to?: { address: string; what: Record<string, unknown> }, bound?: { salt: string; at(slot: string): ReturnType<typeof prepare> }, force?: (message: Uint8Array) => Promise<unknown>): Promise<bigint> {
    const { node, n } = await this.#pinned();
    const salt = bound?.salt ?? hex(new Uint8Array(await crypto.subtle.digest("SHA-256", new TextEncoder().encode(JSON.stringify([n.vault, at.nonce, String(lamports), String(fee), what])))));
    let choice = 0, now = at;
    type Payment = { amount: string; owner: string; salt: string; record: { commitment: string; ciphertext: string; body: string } };
    const place = what.deploy?.at as string | undefined;
    if (what.deploy) { const { at: _, ...rest } = what.deploy; what = { deploy: rest }; }
    const sign = async () => await this.wallet.approve({ update: { nonce: now.nonce, commitment: now.commitment, key: now.under, choice: String(choice), lamports, fee, maxFee: fee, what, until: force ? BigInt((await node.next()).slot) + FORCED_FOR : 0n, salt } }) as { auth: string[]; change: Change | null; from: string; to: string | null; until: string; tx: string; paid?: Payment | null; returned?: [string, Payment][] | null };
    let signed = await sign();
    // The wallet made the address of the program itself.
    if (place !== undefined && signed.to !== place) throw new Error("The node told another address for the program than it has. Nothing was sent.");
    const leave = what.leave as { to: string } | undefined, stays = words(PLAIN);
    // Of an agent's move the network makes the agent's part itself, and this account's is the other.
    const agent = (s: typeof signed) => ({ account: words(s.from), new_commitment: stays, auth_hex: s.auth.join(","), signer_pubkey_hex: null });
    // Preserve both orders. The signature commits to the note list, and each record goes with its corresponding leaf.
    const shield = (s: typeof signed, paid: [string, Payment][]) => ({
      kind: "shield", from: words(s.from), from_new_commitment: stays, fee: new U64(fee), auth_hex: s.auth.join(","), signer_pubkey_hex: null,
      notes: paid.map(([asset, p]) => ({ asset: new U64(asset), amount: new U64(p.amount), owner_hex: p.owner, salt_hex: p.salt })),
      records: paid.map(([, p]) => ({ commitment_hex: p.record.commitment, leaf_index: 0, ciphertext_hex: p.record.ciphertext, body_hex: p.record.body })),
    });
    const action = (s: typeof signed): Record<string, unknown> => {
      if (what.tokensOut) {
        const { mint, decimals, amount, to } = what.tokensOut;
        return { kind: "tokens_out", salt: words(salt), from: words(s.from), from_new_commitment: stays,
          mint_hex: mint, decimals: Number(decimals), amount: new U64(String(amount)), to_hex: to, fee: new U64(fee), auth_hex: s.auth.join(","), signer_pubkey_hex: null };
      }
      const pair = ((what.give ?? what.take)?.link as { tokens?: LinkTokens } | undefined)?.tokens;
      if (what.shieldReturn) {
        const paid = s.returned;
        if (!paid || paid.length !== (lamports === 0n ? 1 : 2) || paid[0]?.[0] !== what.shieldReturn.asset || paid[0]?.[1].amount !== what.shieldReturn.tokens ||
            (lamports !== 0n && (paid[1]?.[0] !== "0" || paid[1][1].amount !== String(lamports)))) throw new Error("The wallet did not return the approved notes.");
        return shield(s, paid);
      }
      return s.paid ? shield(s, [["0", s.paid]]) : of ? { ...of, salt: words(salt), auth_hex: s.auth.join(","), signer_pubkey_hex: null } : to ? { kind: "agent_move", address_hex: to.address, what: to.what, number: words(salt)[0], with: agent(s) } : { kind: "transfer_or_exit", salt: words(salt), from: words(s.from), from_new_commitment: stays, to: s.to === null ? null : words(s.to),
      to_new_commitment: s.to === null ? null : stays, to_new_vk: under === undefined ? null : words(under), exit_recipient_hex: leave?.to ?? null,
      lamports: new U64(lamports), asset: new U64(pair?.[0] ?? 0n), token_amount: new U64(pair?.[1] ?? 0n), fee: new U64(fee), auth_hex: s.auth.join(","), signer_pubkey_hex: null };
    };
    /** What was signed so far, and the first batch that was not looked through for it. */
    const txs = new Set([signed.tx]), started = Date.now();
    let from = BigInt((await node.next()).seq);
    const look = async () => {
      const s = await node.state(), end = BigInt(s.batches);
      this.#checked(n, s);
      const seq = await this.#having(node, n, txs, from, end);
      if (end > from) from = end;
      return seq;
    };
    // The link's account when it is no longer as it was signed for. Its holder's are the only signatures that move it, and this wallet's did not.
    const link = (what.take as { link: { nonce: string } } | undefined)?.link, taken = async () => { const a = await this.#account(signed.from); return !a || a.nonce === null || BigInt(a.nonce) > BigInt(link!.nonce) ? true : undefined; };
    /** The wallet's account, when it is not as it was signed for. The node shows it as it was up to a second ago. */
    const moved = async () => {
      await wait(1_200);
      const res = await failing(this.#account(link ? signed.to! : signed.from));
      const a = res && !("error" in res) ? res : null;
      if (a && !a.mine) throw new Error("The account has another key now than the wallet made it with.");
      return a && a.nonce !== null && a.commitment !== null && (a.nonce !== now.nonce || a.commitment !== now.commitment || a.under !== now.under) ? a as Shown & { nonce: string; commitment: string } : undefined;
    };
    /** The link's account went on. That may be by a copy of ours that was taken a moment ago: the batches are looked through once more before somebody else is said to have it. */
    const lost = async () => { const at = await look(); if (at !== undefined) return at; throw new Error(LOST); };
    // Through Solana's queue no node is asked for a place. A batch takes it in, and a later one opens it and runs it.
    if (force) {
      const open = new Error("Solana took it, and no batch has it yet.");
      // Where nobody says whether the last entry landed, the batches do.
      await force(inParts(actionJson(changed(signed.change, action(signed))))).catch(e => { if (!(e instanceof Unanswered)) throw e; });
      for (;;) {
        const at = await look().catch(e => { if (e instanceof Unanswered) return undefined; throw new Unconfirmed(said(e)); });
        if (at !== undefined) return at;
        const next = await node.next().catch(() => undefined);
        if (next && BigInt(next.slot) > BigInt(signed.until)) {
          await this.#until(node, n, BigInt(next.seq) - 1n);
          const last = await look();
          if (last !== undefined) return last;
          throw new Error("No batch ran this before its last slot, so nothing was done. What the entries lent on Solana comes back to your address there.");
        }
        if (!next && Date.now() > started + 1_800_000) throw new Unconfirmed(said(open));
        await wait(2_000);
      }
    }
    // `asked`: a node may have it, though it did not say so, or a batch went without it. While its slots last a copy may still be taken, so whoever gives up then does not say that nothing was done.
    for (let tries = 1, again = 0, passed = 0, over = false, asked = false; ; tries++) {
      let slot: string | undefined;
      try {
        slot = (await node.next()).slot;
        const proof = await bound?.at(slot);
        const { seq } = proof
          ? await node.reviewed("/improve", actionJson(changed(signed.change, proof.pair(signed.from, signed.auth.join(",")))))
          : await node.submit(changed(signed.change, action(signed)));
        asked = true;
        await this.#until(node, n, BigInt(seq));
        const at = await look();
        if (at !== undefined) return at;
        tries = 0;
        throw new Error("The batch went without it.");
      } catch (e) {
        const text = said(e), resign = async () => { signed = await sign(); txs.add(signed.tx); tries = 0; };
        if (e instanceof Unanswered) asked = true;
        if (TAKEN.test(text) || STALE_NONCE.test(text)) {
          if (link && await taken()) return await lost();
          const waitSlot = STALE_NONCE.test(text) && !link ? undefined : slot;
          const { a, went } = ++passed > AGAIN ? { a: undefined, went: false } : await this.#goesOn(node, waitSlot, moved);
          // By this transaction, or by another device's. The batches up to that state are looked through before it is signed again.
          if (a) await this.#until(node, n, BigInt(a.seq));
          const at = await look();
          if (at !== undefined) return at;
          if (link && await taken()) return await lost();
          if (!went) throw asked ? new Unconfirmed(ELSEWHERE) : new Error(ELSEWHERE);
          now = a ?? now;
          choice = a ? 0 : (choice + 1) % 16;
          await resign();
          continue;
        }
        if (full(e) && slot !== undefined) await this.#after(node, slot).catch(late => { throw asked ? new Unconfirmed(said(late)) : late; });
        // A batch that was made meanwhile may have it, and then nobody takes it again.
        if (asked && tries) await wait(4_000);
        const next = await failing(node.next());
        if ("slot" in next && BigInt(next.slot) > BigInt(signed.until)) {
          // Its last slot is over, so it is in one of the batches that were made by now, or in none ever.
          await this.#until(node, n, BigInt(next.seq) - 1n);
          const at = await look();
          if (at !== undefined) return at;
          if (link && await taken()) return await lost();
          if (over) throw new Error("No batch took this before its last slot, so nothing was done. Try again in a moment.");
          over = true; asked = false;
          now = await moved() ?? now;
          await resign();
          continue;
        }
        if (asked) { const at = await look(); if (at !== undefined) return at; }
        if (!(e instanceof Unanswered) && /signature|nonce|Refused/.test(text)) {
          if (link && await this.#appears(taken)) return await lost();
          const a = await moved();
          if (a) {
            // By this transaction, or by another. All the batches up to that state are looked through before it is signed again.
            await this.#until(node, n, BigInt(a.seq));
            const at = await look();
            if (at !== undefined) return at;
            if (++again > AGAIN) throw asked ? new Unconfirmed(ELSEWHERE) : new Error(ELSEWHERE);
            now = a;
            await resign();
            continue;
          }
        }
        if (!asked && !full(e) || tries > 15) throw asked && !(e instanceof Unanswered) ? new Unconfirmed(text) : e;
      }
    }
  }

  // --- Solana programs that anybody deploys ---

  /** Deploy the program whose file is `file`, for good. `of` is what the node said of it (`programCheck`). The wallet signs for these bytes: the SHA-256 is made here, and the price is of their length,
   *  so a node that told another name for them gets a payment that no batch takes. */
  deployProgram(file: Uint8Array<ArrayBuffer>, number: bigint, of: ProgramQuote): Promise<Entry> {
    return this.#do("Deployed a program", async () => {
      const digest = hex(new Uint8Array(await crypto.subtle.digest("SHA-256", file))), price = programPrice(file.length);
      if (of.file_hex !== digest || of.bytes !== file.length || of.price !== String(price)) throw new Error("The node answered about another file. Nothing was signed.");
      const a = await this.#mine(), name = of.name_hex;
      const seq = await this.#update(a, 0n, price, { deploy: { name, number: String(number), file: digest, bytes: String(file.length), at: of.address_hex } }, undefined,
        { kind: "deploy_program", elf_hex: hex(file), number: new U64(number), fee: new U64(price), payer: words(await this.here()), payer_new_commitment: words(PLAIN) });
      return { seq: String(seq), moved: String(-price), detail: base58(of.address_hex) };
    });
  }

  /** Send a program of the ledger one instruction. The wallet's Solana address signs and pays the fee out of what it has in the ledger. */
  callProgram(program: string, accounts: readonly CallAccount[], data: Uint8Array): Promise<Entry> {
    return this.#do("Called a program", async () => {
      const { n, node, me } = await this.#pinned();
      if (!n.solana) throw new Error("This network runs no Solana programs.");
      const there = await this.#account(me);
      if (!there || BigInt(there.lamports) < FEE) throw new Error("Your Solana address has no SOL in this ledger to pay for the call. Pay some in first.");
      const message = callMessage(n.solana, crypto.getRandomValues(new Uint8Array(8)), me, program, accounts, data);
      const signed = String((await this.wallet.approve({ transaction: { transaction: hex(concat([new Uint8Array([1]), new Uint8Array(64), message])) } })).signedTransaction);
      const { seq } = await this.#handIn(node, { kind: "message", message_hex: hex(message), signatures_hex: [signed.slice(2, 130)] });
      await this.#until(node, n, BigInt(seq));
      return { seq: String(seq), detail: "" };
    });
  }

  /** What is at an address of the ledger, held against the committee's header: `null` where nothing is. */
  async accountAt(address: string): Promise<Shown | null> { return this.#account(address); }

  /** Open only an empty floor. Consent to its funding is separate and
   * binds the exact amount, address and movement of this contract. */
  openFloor(p: Floor, funding: Funding): Promise<Entry> {
    return this.#do("Opened a payment floor", async () => {
      checkFunding(p, funding);
      const { n, node, here } = await this.#pinned();
      if (!n.proved || !n.oneTime || (await node.network()).provenTreasuries !== true)
        throw new Error("Choose a proof network with payment floors and a one-time account.");
      const account = await this.#mine();
      if (BigInt(account.lamports) < funding.principal + funding.bounty) throw new Error("Fund the account before opening this floor.");
      const { seq } = await node.reviewed("/submit", actionJson({ kind: "treasury_open", owner: here, flexible: false,
        unit: new U64(p.unit), share: new U64(p.share), rows: new U64(p.rows), number: new U64(p.number), reward: new U64(p.reward) }));
      const state = await this.#until(node, n, BigInt(seq));
      const c = state.provenContracts?.find(row => matches(row, here, p));
      if (!c || c.nonce !== "0" || c.first !== c.circuit) throw new Unconfirmed("The new floor has not appeared. Check the account before retrying.");
      return { seq: String(seq), detail: c.address };
    });
  }

  paymentFloor(address: string, p: Floor, fund?: Funding, first = false): Promise<Entry> {
    return this.#do(fund ? "Funded a payment floor" : "Released a payment", async () => {
      const { n, node, here } = await this.#pinned(), state = await node.state();
      this.#checked(n, state);
      const c = state.provenContracts?.find(row => row.address === address);
      if (!n.proved || !n.oneTime || !c || !matches(c, here, p)) throw new Error("The payment floor or owner changed.");
      // matches requires the direct l1_proof mode even on test networks.
      const amount = fund ? fund.principal + fund.bounty : BigInt(c.treasury!.cap);
      const account = await this.#mine();
      if (fund) {
        checkFunding(p, fund);
        if (first || c.nonce !== "0" || c.circuit !== c.first || c.released !== "0" || c.principal !== "0" || c.bounty !== "0" || amount > BigInt(account.lamports)) throw new Error("Check the empty floor and available balance.");
      } else if (amount > BigInt(c.principal)) throw new Error("There is no whole payment left.");
      const proof = await schedulePayment(async () => BigInt((await node.next()).slot),
        slot => prepare(node, c, fund, first, slot));
      const what = { [fund ? "fund" : "earn"]: { contract: address } };
      const seq = await this.#update(account, amount, 0n, what, undefined, undefined, undefined, proof);
      return { seq: String(seq), moved: String(fund ? -amount : amount), detail: address };
    });
  }

  /** Put the circuit `next` (its code in hex) in force in a treasury, for the prize of the rows it saves. The node proves it with a derivation of `Ratchets` that
   * names this account, which the treasury then pays: so nobody who sees it can be paid for it instead. */
  improveFloor(address: string, next: string): Promise<Entry> {
    return this.#do("Put a cheaper circuit in force", async () => {
      const { n, node, here } = await this.#pinned(), state = await node.state();
      this.#checked(n, state);
      const c = state.provenContracts?.find(row => row.address === address);
      if (!n.proved || !n.oneTime || !c?.treasury || c.proofMode !== "l1_proof") throw new Error("The treasury changed.");
      const prize = prizeFor(c, next);
      if (!prize) throw new Error("This circuit earns nothing here: it saves no rows, or the bounty is gone.");
      const account = await this.#mine();
      const proof = await schedulePayment(async () => BigInt((await node.next()).slot), slot => prepareImprove(node, c, next, here, slot));
      const seq = await this.#update(account, prize, 0n, { earn: { contract: address } }, undefined, undefined, undefined, proof);
      return { seq: String(seq), moved: String(prize), detail: address };
    });
  }

  // --- Contracts with a bounty ---

  async #contract(address: string): Promise<{ contract: Contract; n: Network; venueProofs: VenueSettlement[] | undefined }> {
    const { n, node } = await this.#pinned(), s = await node.state();
    this.#checked(n, s);
    const c = s.contracts?.find(c => c.address === address);
    if (!c) {
      if (s.provenContracts?.some(p => p.address === address)) {
        throw new Error("This contract settles by ClosingBook lane-18 proof (AcrossProof::Contract), not committee bounty_fund.");
      }
      throw new Error("The network has no such contract.");
    }
    return { contract: c, n, venueProofs: s.venueProofs };
  }

  /** Lamports of the wallet's account into a contract, for its owner to pay out or for whoever makes its circuit cheaper. */
  fund(contract: string, principal: bigint, bounty: bigint): Promise<Entry> {
    return this.#do("Paid into a contract", async () => {
      const { contract: c, venueProofs } = await this.#contract(contract);
      this.#requireProofVenue("bounty", venueMode(c.proofMode, venueProofs, contract, "bounty"));
      const a = await this.#mine();
      const seq = await this.#update(a, principal + bounty, FEE, { fund: { contract } }, undefined,
        { kind: "bounty_fund", address_hex: contract, principal: new U64(principal), bounty: new U64(bounty), fee: new U64(FEE), from: words(await this.here()), from_new_commitment: words(PLAIN) });
      return { seq: String(seq), moved: String(-(principal + bounty + FEE)), detail: "" };
    });
  }

  /** Offer a contract another circuit, with the certificate that it is an improvement, for the prize of the rows it saves. */
  improve(contract: string, next: { circuit: string; cost: bigint; certificate: string }): Promise<Entry> {
    return this.#do("Offered a contract a circuit", async () => {
      const { contract: c, venueProofs } = await this.#contract(contract);
      this.#requireProofVenue("bounty", venueMode(c.proofMode, venueProofs, contract, "bounty"));
      const a = await this.#mine();
      const saved = BigInt(c.cost) > next.cost ? BigInt(c.cost) - next.cost : 0n, whole = saved * BigInt(c.reward), prize = whole < BigInt(c.bounty) ? whole : BigInt(c.bounty);
      const action = { kind: "bounty_improve", address_hex: contract, next_circuit_code_hex: next.circuit, zolean_cert_hex: next.certificate, to: words(await this.here()), to_new_commitment: words(PLAIN) };
      // The network is asked first what it would say, so that nothing is signed for an offer that it does not take.
      const { why } = await (await this.#pinned()).node.judge(contract, next.circuit, next.certificate);
      if (why !== null) throw new Error("The contract does not take it: " + why);
      if (!prize) throw new Error("The contract's bounty is used up.");
      const seq = await this.#update(a, prize, 0n, { earn: { contract } }, undefined, action);
      return { seq: String(seq), moved: String(prize), detail: "" };
    });
  }

  /** Put another verifier in force in an account that pays for one of fewer steps. `next` is the verifier, the programs that take the states and proofs of the one
   * in force to it and back, and a certificate of each. The ledger runs the programs on the account's public state, and nobody signs. The second certificate names whoever found it: the account pays
   * them on Solana, whoever hands it in. */
  evolve(address: string, next: { bytes: string; steps: bigint; programs: string; certificate: string; finder: string; same: string }): Promise<Entry> {
    return this.#do("Improved a verifier", async () => {
      const { n, node } = await this.#pinned(), s = await node.state();
      this.#checked(n, s);
      const c = s.cells?.find(c => c.address === address);
      if (!c) throw new Error("The network has no such account.");
      if (!c.state) throw new Error("The state of this account is not public, and an improvement has to show it.");
      const saved = BigInt(c.by.steps) - next.steps, whole = saved > 0n ? saved * BigInt(c.reward) : 0n, prize = whole < BigInt(c.bounty) ? whole : BigInt(c.bounty);
      if (!prize) throw new Error("It pays nothing for this verifier.");
      const { why } = await node.judgeVerifier(address, next.bytes, next.certificate, { programs: next.programs, finder: next.finder, same: next.same });
      if (why !== null) throw new Error("The account does not take it: " + why);
      const le = (v: number, bytes: number) => Array.from({ length: bytes }, (_, i) => (v >>> (8 * i) & 255).toString(16).padStart(2, "0")).join("");
      const blob = (h: string) => le(h.length / 2, 4) + h;
      // `solana_squared::agile::Move::to_bytes` of an improvement: its certificates, and then the finder, the transaction's salt, and that the finder is paid on Solana.
      const salt = [...crypto.getRandomValues(new Uint8Array(32))].map(x => x.toString(16).padStart(2, "0")).join("");
      const move = "03" + next.bytes + next.programs + blob(next.certificate) + blob(next.same) + next.finder + salt + "00";
      const action = { kind: "agile_move", address_hex: address, salt: words(salt), move_hex: move, exits: [[next.finder, new U64(prize)]], fee: new U64(0n), other: null };
      const { seq } = await node.submit(action);
      await this.#until(node, n, BigInt(seq));
      return { seq: String(seq), moved: "0", detail: "" };
    });
  }

  // --- Agents that nobody has the key of ---

  async #agent(address: string): Promise<Agent> {
    const { node } = await this.#pinned(), a = (await node.agents()).find(a => a.address === address);
    if (!a) throw new Error("The network has no such agent.");
    return a;
  }

  /** A signed payment to the agent treasury, using the wallet's Fund deed. */
  fundAgent(agent: string, lamports: bigint): Promise<Entry> {
    return this.#do("Funded an agent", async () => {
      if (lamports <= 0n || lamports >= 1n << 62n) throw new Error("Choose a positive amount below the account limit.");
      const { n, node } = await this.#pinned(), state = await node.state();
      if (state.l1Proved !== true || actionReadiness(await this.#actionMethod(n, node, state), "agent", agent, undefined, state) !== "available")
        throw new Error("No current proof support for this agent.");
      const seq = await this.#update(await this.#mine(), lamports, 0n, { agent: { agent, deed: "fund" } },
        undefined, undefined, { address: agent, what: { move: "fund", lamports: new U64(lamports) } });
      return { seq: String(seq), moved: String(-lamports), detail: "" };
    });
  }

  /** Write to an agent. The fee is for whoever has the letter read. */
  mail(agent: string, letter: bigint[], fee: bigint): Promise<Entry> {
    return this.#do("Wrote to an agent", async () => {
      const seq = await this.#update(await this.#mine(), fee, 0n, { agent: { agent, deed: { mail: { words: letter.map(String) } } } }, undefined, undefined, { address: agent, what: { move: "mail", words: letter.map(w => new U64(w)), fee: new U64(fee) } });
      return { seq: String(seq), moved: String(-fee), detail: "" };
    });
  }

  /** Make the episode that is under way, for its letters' fees. What a network in the agent thought is proved by the producer that takes the action, and checked by the others. */
  crank(agent: string): Promise<Entry> {
    return this.#do("Ran an agent's episode", async () => {
      const a = await this.#mine(), { cut, next } = await this.#agent(agent);
      if (!cut || next !== "crank") throw new Error("Somebody was faster, or the block that draws for this episode is not there yet.");
      const reward = BigInt(cut.reward), seq = await this.#update(a, reward, 0n, { agent: { agent, deed: { crank: null } } }, undefined, undefined, { address: agent, what: { move: "crank" } });
      return { seq: String(seq), moved: String(reward), detail: "" };
    });
  }

  /** Take what an agent decided to pay this account. */
  collectFrom(agent: string): Promise<Entry> {
    return this.#do("Collected from an agent", async () => {
      const a = await this.#mine(), here = await this.here(), { dues } = await this.#agent(agent), place = dues.findIndex(d => d.way === "here" && d.to === here), due = dues[place];
      if (!due) throw new Error("The agent owes this account nothing.");
      const n = BigInt(due.lamports);
      const seq = await this.#update(a, n, 0n, { agent: { agent, deed: { collect: { place: String(place), last: due.last_slot } } } }, undefined, undefined, { address: agent, what: { move: "collect", place } });
      return { seq: String(seq), moved: String(n), detail: "" };
    });
  }

  /** Lamports in the account that a link's seed opens: `null` when no batch has made it. */
  async payment(seed: string): Promise<string | null> {
    return (await this.paymentAccount(seed))?.lamports ?? null;
  }

  async paymentAccount(seed: string) {
    const { address } = this.wallet.core.call<{ address: string }>({ link: { vault: (await this.#sides()).n.vault, seed } });
    return this.#account(address);
  }

  /** Pay whoever gets a link. The seed that opens it is in the list of what was done before anything is paid. */
  give(lamports: bigint, tokens?: LinkTokens): Promise<Entry> {
    return this.#do("Sent by link", async id => ({ seq: (await this.#given(id, lamports, tokens)).seq, moved: String(-(lamports + FEE)), detail: "" }));
  }

  /** Lamports into the account of a fresh seed: the seed, and the batch. */
  async #given(id: string, lamports: bigint, tokens?: LinkTokens): Promise<{ seed: string; seq: string }> {
    // A payment tried again at the same state of the account is into the same link, so that it is the same transaction.
    // In another network the account may stand at the same nonce, and whoever has the first link would open the second.
    const { vault } = (await this.#pinned()).n, a = await this.#mine(), kept = await this.#lists.get("link") as { vault: string; nonce: string; seed: string } | undefined;
    if (tokens && lamports <= 0n) throw new Error("Include SOL for the recipient’s fee.");
    if (tokens && (tokens[0] !== a.asset || BigInt(tokens[1]) <= 0n || BigInt(tokens[1]) > BigInt(a.tokens))) throw new Error("Insufficient token balance.");
    const seed = kept?.vault === vault && kept.nonce === a.nonce ? kept.seed : [...crypto.getRandomValues(new Uint8Array(32))].map(x => x.toString(16).padStart(2, "0")).join("");
    await this.#lists.set("link", { vault, nonce: a.nonce, seed });
    const to = this.wallet.core.call<{ address: string; key: string }>({ link: { vault, seed } });
    await this.#note(id, { link: { seed, lamports: String(lamports), taken: false, ...(tokens && { tokens }) } });
    const seq = await this.#update(a, lamports, FEE, { give: { link: { seed, nonce: "0", commitment: PLAIN_STATE, ...(tokens && { tokens }) } } }, to.key);
    await this.#note(id, { seq: String(seq) });
    // The batch has it. Whoever has the link may have been here already.
    await this.#appears(() => this.payment(seed));
    return { seed, seq: String(seq) };
  }

  /** Take what a link holds into the wallet's account, which is made first when there is none, by an action that nobody signs. The wallet signs for no account that is not there: a payment into one could
   *  miss its batch, and another device of the same wallet, which knows nothing of it, would sign with the same key. */
  take(seed: string): Promise<Entry> {
    return this.#do("Received by link", async () => {
      const { node, n } = await this.#pinned(), { address } = this.wallet.core.call<{ address: string }>({ link: { vault: n.vault, seed } });
      const from = await this.#account(address), at = await this.here(), there = async () => { const a = await this.#account(at); return a && !a.plain ? a : null; };
      if (!from || from.lamports === "0" || from.nonce === null || from.commitment === null) {
        throw new Error("Nothing is in this link. Somebody has taken it, or it was never paid.");
      }
      if (!await there()) {
        await this.#make(node, n, await this.wallet.oneTimeKey());
        await this.#appears(there);
      }
      const recipient = await this.#mine();
      if (from.tokens !== "0" && recipient.tokens !== "0" && from.asset !== recipient.asset)
        throw new Error("Move the other token out of your account before taking this payment.");
      const seq = await this.#update(recipient, BigInt(from.lamports), 0n, { take: { link: { seed, nonce: from.nonce, commitment: from.commitment, ...(from.tokens !== "0" && { tokens: [from.asset, from.tokens] }) } } });
      return { seq: String(seq), moved: from.lamports, detail: "" };
    });
  }

  /** SPL deposits and exits use the very same mint and decimals on both sides. */
  async #token(b: BridgedMint, amount: bigint) {
    const { n, here, node, me } = await this.#pinned(), account = await this.#mine();
    if (!n.oneTime || !n.proved || !n.bridgedMints?.some(x => x.mint === b.mint && x.decimals === b.decimals && x.asset === b.asset))
      throw new Error("This network has no such bridged mint.");
    if (amount <= 0n || amount >= 1n << 62n) throw new Error("Enter a positive token amount within the ledger limit.");
    if (account.tokens !== "0" && account.asset !== b.asset) throw new Error("This account already holds a different token.");
    return { n, here, node, me, account };
  }

  depositTokens(b: BridgedMint, amount: bigint): Promise<Entry> {
    return this.#do("Added SPL tokens", async () => {
      const { n, here, account } = await this.#token(b, amount);
      const expected = BigInt(account.tokens) + amount;
      if (expected >= 1n << 62n) throw new Error("The balance would exceed the ledger limit.");
      const vault = new CleanVault(this.wallet, n);
      const { signature, inboxSeq, inbox } = await vault.deposit(here, amount, b.mint, undefined, undefined, b.decimals);
      for (const end = Date.now() + 90_000; Date.now() < end; await wait(500)) {
        const now = await this.#account(here);
        if (now?.asset === b.asset && BigInt(now.tokens) === expected && BigInt((await vault.head()).consumedSeq) > BigInt(inboxSeq))
          return { seq: now.seq, signature, inboxSeq, inbox, detail: `${amount} base units deposited.` };
      }
      return { signature, inboxSeq, inbox, detail: "Solana accepted the deposit. Check the account before making another deposit." };
    });
  }

  withdrawTokens(b: BridgedMint, amount: bigint, address: string): Promise<Entry> {
    return this.#do("Sent SPL tokens to Solana", async id => {
      const { n, node, me, account } = await this.#token(b, amount);
      if (BigInt(account.tokens) < amount || BigInt(account.lamports) < FEE) throw new Error("The account needs the tokens and the SOL fee.");
      const to = address.trim() ? address32(address) : me, token = { mint: b.mint, decimals: b.decimals, amount: String(amount) };
      return this.#leaves(id, node, n, to, 0n, () => this.#update(account, 0n, FEE, { tokensOut: { ...token, decimals: String(b.decimals), to } }), false, token);
    });
  }

  /** Lamports from L1 into it, of the wallet's own address there or of `by`. Where nothing is yet, a network that runs Solana programs makes a Solana account of them. */
  deposit(lamports: bigint, by?: Payer): Promise<Entry> {
    return this.#do("Added from Solana", async id => {
      const { n, solana, me, here } = await this.#pinned(), at = await this.#own();
      const before = at?.plain || (at === null && n.solana !== null) ? at : await this.#mine(), to = before && !before.plain ? here : me;
      const signature = await this.#depositL1(n, solana, to, lamports, by);
      const total = BigInt(before?.lamports ?? 0) + lamports;
      const seq = await this.#depositCredit(id, signature, to, now => BigInt(now.lamports) >= total);
      return { seq, moved: String(lamports), signature, detail: "" };
    });
  }

  /** Send an associated token account into a proof vault. Its address is unchanged.
   * Read the signed opening of that account, not the balance of the user's SOL account. */
  depositToken(mint: string, source: TokenSource, send: (
    n: Network, payer: string, mint: string, sign: Payer["sign"], expected: bigint,
  ) => Promise<string>): Promise<Entry> {
    return this.#do("Bridged tokens from Solana", async id => {
      const { n, me } = await this.#pinned();
      if (!n.escape?.direct || !n.bridgedMints?.some(m => m.mint === mint)) throw new Error("This mint is not registered on the pinned network.");
      if (!acceptsTokenAccounts(n)) throw new Error("This network returns incoming token accounts to Solana. No deposit was sent.");
      const { amount, ata, program } = source;
      if (amount <= 0n) throw new Error("The token account is empty.");
      const before = await this.#mine();
      const signature = await send(n, me, mint, this.#self(me).sign, amount);
      const seq = await this.#depositCredit(id, signature, ata, now => {
        if (!now.held || BigInt(now.seq) <= BigInt(before.seq)) return false;
        const data = new Reader(now.held.data);
        if (now.held.owner !== program || data.left !== 165 || data.hex(32) !== mint || data.hex(32) !== me || data.u64() !== amount) {
          throw new Unconfirmed("The token account on Solana² differs from the one you sent.");
        }
        return true;
      });
      return { signature, seq, detail: `Moved ${amount} units of mint ${base58(mint)} in account ${base58(ata)}.` };
    });
  }

  /** A confirmed transfer belongs in Activity even if the page closes before
   * the next batch. Only verified credit can mark it done on Solana². */
  async #depositCredit(id: string, signature: string, at: string, matches: (a: Shown) => boolean): Promise<string> {
    await this.#note(id, { signature });
    for (const end = Date.now() + 90_000; Date.now() < end; await wait(500)) {
      const now = await this.#account(at).catch(e => {
        if (e instanceof Unanswered) return null;
        throw new Unconfirmed("Solana confirmed the transfer. " + said(e));
      });
      if (now && matches(now)) return now.seq;
    }
    throw new Unconfirmed("Solana confirmed the transfer. The wallet has not yet verified the deposit on Solana². If the network stops before it takes the deposit, use solana-squared reclaim.");
  }

  /** Pay lamports of `by`'s on L1 into anybody's account of the ledger. It takes no wallet of ours: the signature on Solana, once it landed. */
  async payIn(address: string, lamports: bigint, by: Payer): Promise<string> {
    const { n, solana } = await this.#sides(), to = address32(address), at = await this.#account(to);
    // An entry for an address without an account would make one that nobody has a key to.
    if (!at || at.nonce === null) throw new Error("No account of this network is at that address.");
    return this.#depositL1(n, solana, to, lamports, by);
  }

  async #depositL1(n: Network, solana: Solana, to: string, lamports: bigint, by?: Payer): Promise<string> {
    const pins = await this.wallet.pins(), entries = (data: Uint8Array) => this.wallet.core.call<{ deposits: string }>("vault", data).deposits;
    for (let tries = 1; ; tries++) {
      const { data } = await this.#settled(n, solana);
      if (data.length === CLEAN_VAULT_BYTES) return (await new CleanVault(this.wallet, n).deposit(to, lamports, undefined, undefined, by)).signature;
      const blockhash = address32(await solana.blockhash()), payer = by ?? this.#self((await this.#pinned()).me);
      const transaction = this.wallet.core.call<string>({ deposit: { pins, me: payer.publicKey, deposit: { to, lamports: String(lamports), blockhash } } }, data);
      try { return await this.#sendL1(solana, transaction, payer); } catch (e) {
        // A deposit names its number in the vault's queue. Solana refuses it, and moves nothing, when somebody else's took that number first: then it is made, and signed, for the next.
        if (e instanceof Unanswered || tries === 4 || !/^Solana(:| refused)/.test(said(e)) || entries((await this.#settled(n, solana)).data) === entries(data)) throw e;
      }
    }
  }

  #self(me: string): Payer {
    return { publicKey: me, sign: async transaction => String((await this.wallet.approve({ transaction: { transaction } })).signedTransaction) };
  }

  async #sendL1(solana: Solana, transaction: string, by: Payer): Promise<string> { return solana.send(unhex(await by.sign(transaction))); }

  // --- The other venues ---

  async #markets(node: Node): Promise<Markets> {
    const m = await node.markets();
    if (!m) throw new Error("This network has no such markets.");
    return m;
  }

  /** Read-only review. Signing independently fetches and checks its own row. */
  async checkSharedBook(anchor: string, state: NodeState, m: Markets, address: string) {
    const { node, n } = await this.#sides();
    if (n.anchor !== anchor) throw new Error("The wallet is on another network.");
    return this.#openShared(n, node, state, m, address);
  }

  async #openShared(n: Network, node: Node, state: NodeState, m: Markets, address: string) {
    const method = await this.#actionMethod(n, node, state);
    const book = m.books.find(b => b.address === address);
    if (book) {
      if (actionReadiness(method, "orderbook", address, book, state, m) !== "available")
        throw new Error("Shared book settlement is unavailable.");
      return verifySharedBook(this.wallet.core, n.anchor, node, state, m, address);
    }
    if (!canOpenBook(method, state, m, address, true) || m.books.some(b => b.shared) || (state.of && state.of.asset !== m.asset))
      throw new Error("Cannot open a book without current proof support.");
    sharedTerms(m, address);
  }

  /** The slot of the batch that an action goes into now, once the node shows the state that the batch is made from: what is signed for an older one is refused. */
  async #due(node: Node): Promise<string> {
    for (const end = Date.now() + 5_000; ; await wait(200)) {
      const { seq, slot } = await node.next(), s = await node.state();
      if (BigInt(s.batches) >= BigInt(seq) || Date.now() > end) return slot;
    }
  }
  /** Do something on a venue. `nonces`: those of the wallet's accounts that sign for it, when each of its signatures uses them up. */
  #venue<T>(node: Node, make: () => Promise<Record<string, unknown>>, nonces?: () => Promise<string>): Promise<T> {
    const next = () => this.#due(node), after = (slot: string) => this.#after(node, slot), send = (act: Record<string, unknown>) => node.market<T>(act);
    return nonces ? atItsNonce(next, after, nonces, make, send) : inItsBatch(next, after, async () => send(await make()));
  }
  /** The number of the last batch once the node shows the one that has what it was just answered for: that is under the one that the next action goes into, however many others
   *  were made since `slot`. */
  async #at(node: Node, n: Network, slot: string): Promise<{ seq: string }> {
    const next = await failing(node.next()), due = "slot" in next && BigInt(next.slot) - 1n > BigInt(slot) ? BigInt(next.slot) - 1n : BigInt(slot) + 1n;
    for (const end = Date.now() + 60_000; ; await wait(300)) {
      const s = await node.state();
      const head = this.#checked(n, s);
      if (head && BigInt(s.slot) >= due) return { seq: head.seq };
      if (Date.now() > end) throw new Unconfirmed("No signed batch has confirmed this operation yet.");
    }
  }

  /** An order to the pool with concentrated liquidity, or to the order book at `book`, filled whole or not at all. `limit` is a price of that venue. */
  trade(book: string | null, sell: boolean, amount: bigint, least: bigint, limit?: bigint, review?: Review): Promise<Entry> {
    const reviewed = review && { ...review, ...(review.floor && { floor: { ...review.floor } }) };
    return this.#do(book === null ? "Order to the pool" : "Order to a book", async id => {
      const { node, n } = await this.#pinned();
      const [m, before] = await Promise.all([this.#markets(node), node.state()]);
      const venue = book ?? m.clmm.address;
      const selected = book === null ? undefined : m.books.find(b => b.address === book);
      const targetVenue = book === null ? m.clmm : selected;
      // The pool is selected by null. Never let a new /markets response choose a different pool for a reviewed order.
      if (reviewed && (n.anchor !== reviewed.anchor || before.commitment !== reviewed.commitment ||
          before.slot !== reviewed.slot || m.slot !== reviewed.slot || m.asset !== reviewed.asset ||
          m.feeParts !== reviewed.feeParts || targetVenue?.address !== reviewed.address ||
          (reviewed.kind !== undefined && reviewed.kind !== quoteKind(targetVenue)) ||
          [m.clmm, ...m.books].filter(v => v?.address === venue).length !== 1)) {
        throw new Error("The market snapshot changed. Review the order again.");
      }
      await this.#requireAction(n, node, before, book === null ? "clmm" : "orderbook", targetVenue?.address, targetVenue, m);
      if (limit !== undefined && (limit < 0n || limit >= (1n << (book === null ? 128n : 64n)))) throw new Error("Price limit outside the venue's range.");
      if (selected?.shared && (selected.house !== false || selected.proofMode !== "l1_proof"))
        throw new Error("Shared book settlement is unavailable.");
      const checkedAt = selected?.shared || reviewed?.floor?.kind === "shared" ? before : undefined;
      if (checkedAt && (!reviewed?.kind || reviewed.sell !== sell || reviewed.give !== amount))
        throw new Error("Review the shared book, asset, side and amount again.");
      if ((checkedAt || reviewed?.floor) && this.#options.allowUnprovedVenues && await this.#actionMethod(n, node, before) !== "proof")
        throw new Error("Quote comparisons require a proof-settled network.");
      const comparison = reviewed?.floor
        ? await compareOrders(this.wallet.core, node, before, m, reviewed, reviewed.floor, sell, amount, least, limit, FEE) : undefined;
      // A refused quote or cancelled wallet prompt must leave the last sent order in place.
      const publicOrder: NonNullable<Entry["publicOrder"]> = {
        venue: book === null ? "clmm" : "book", address: venue, sell, amount: String(amount), asset: m.asset,
      };
      const action = { act: "order", venue: words(venue), sell, amount: new U64(amount), least: new U64(least), limit: limit === undefined ? null : String(limit) };
      if (book && selected?.house === false) {
        if (!selected.shared && ((reviewed?.sell !== undefined && reviewed.sell !== sell) ||
            (reviewed?.give !== undefined && reviewed.give !== amount) ||
            m.books.filter(b => b.address === book).length !== 1 || m.clmm?.address === book))
          throw new Error("The book snapshot changed. Review the order again.");
        if (limit === undefined) throw new Error("Give a price limit for the offer.");
        const paid = comparison && reviewed ? reviewed.pays : selected.shared
          ? await sharedQuote(this.wallet.core, node, before, m, reviewed!, book, sell, amount, limit, reviewed!.pays)
          : BigInt((await node.marketQuote<{ pays: string }>({ venue: "book", address: book, sell, amount: String(amount) })).pays);
        if (reviewed && paid !== reviewed.pays) throw new Error("The book quote changed. Review the order again.");
        if (paid < least) throw new Error("That offer does not pay your minimum.");
        const slip: BookSlip = [sell ? 3n : 2n, amount, least, paid, limit, 0n, 0n, 0n];
        if (selected.shared) return this.#postBook(id, node, n, "shared", venue, m.asset, slip, action, before,
          comparison ? comparison.minimum + comparison.gain :
            " Minimum on a fill was " + least + (sell ? " lamports." : " units of asset " + m.asset + "."), publicOrder);
        return this.#postBook(id, node, n, "personal", venue, m.asset, slip, action, before, comparison?.minimum, publicOrder);
      }
      const what = { order: { market: venue, asset: m.asset, sell, amount, least, limit: limit === undefined ? null : [BigInt.asUintN(64, limit), limit >> 64n] } };
      const got = await this.#signedVenue<{ paid: string; filled?: boolean; proof?: VenueProof }>(node, n, what, action, {
        checkedAt, sending: () => this.#note(id, { publicOrder }),
      });
      // The node already took the order. Neither an inconsistent payout nor a lost state read is a refusal.
      const paid = typeof got?.paid === "string" && /^\d{1,20}$/.test(got.paid) ? BigInt(got.paid) : undefined;
      if (paid === undefined || paid >= 1n << 64n || (got.filled !== undefined && got.filled !== (paid > 0n)) ||
          (paid > 0n && paid < least)) throw new Unconfirmed("The order's payout is unclear.");
      const { seq } = await this.#at(node, n, before.slot).catch(e => { throw unconfirmed(e) ? e : new Unconfirmed(said(e)); });
      const detail = paid > 0n ? `Filled: ${paid} ${sell ? "lamports" : "units of asset " + m.asset}.`
        : "Not filled. The venue could not meet your minimum for the full order. Only the fee was paid.";
      return { seq, ...(got.proof && { proof: got.proof }), detail: detail + (comparison?.minimum ?? "") };
    });
  }

  async #signedVenue<T>(
    node: Node,
    n: Network,
    what: Record<string, unknown>,
    action: Record<string, unknown>,
    opts: { lamports?: bigint; withSalt?: boolean; bid?: boolean; beforeOrder?: BeforeOrder; checkedAt?: NodeState | undefined; sending?: (() => Promise<void>) | undefined } = {},
  ): Promise<T> {
    const { here } = await this.#pinned();
    const salt = hex(crypto.getRandomValues(new Uint8Array(32)));
    let choice = 0, rotations = 0, retries = 0;
    for (;;) {
      const a = await this.#mine(), until = BigInt((await node.next()).slot) + GOOD_FOR;
      if (opts.checkedAt) {
        const now = await node.state(), prior = opts.checkedAt;
        if (now.slot !== prior.slot || now.batches !== prior.batches || now.commitment !== prior.commitment)
          throw new Error("The book snapshot changed. Review the order again.");
      }
      if (!sameDeployment(n, await this.wallet.network())) throw new Error("Network changed during order review.");
      const signed = await this.wallet.approve({
        update: {
          nonce: a.nonce, commitment: a.commitment, key: a.under, choice: String(choice),
          lamports: opts.lamports ?? 0n, fee: FEE, maxFee: FEE,
          what,
          until, salt,
        },
      }) as { from: string; to: string; tx: string; auth: string[]; uses?: { account: string; nonce: string; digest: string }[]; change: Change | null; until: string };
      if (signed.change !== null) {
        const changeSlot = (await node.next()).slot;
        try {
          const { seq } = await node.submit({ kind: "change_key", account: words(signed.change.account), next: words(signed.change.next), auth_hex: signed.change.auth, then: null });
          await this.#until(node, n, BigInt(seq));
        } catch (e) {
          if (TAKEN.test(said(e)) || STALE_NONCE.test(said(e))) {
            if (++retries < 4) {
              const waitSlot = STALE_NONCE.test(said(e)) ? undefined : changeSlot;
              const { a: movedAcc, went } = await this.#goesOn(node, waitSlot, async () => {
                await wait(1_200);
                const b = await failing(this.#mine());
                return !("error" in b) && (b.nonce !== a.nonce || b.under !== a.under) ? b : undefined;
              });
              if (!went) throw new Error(ELSEWHERE);
              choice = movedAcc ? 0 : (choice + 1) % 16;
              continue;
            }
            throw e instanceof Unanswered ? e : new Error(ELSEWHERE);
          }
          if (full(e) && ++retries < 4) { await this.#after(node, changeSlot); continue; }
          throw e;
        }
        choice = 0;
        retries = 0;
        if (!signed.auth.length) {
          if (++rotations < 4) continue;
          throw new Error("Could not sign the order after rotating the account key.");
        }
      }
      let once: { once?: U64 } = {};
      if ("listing" in what || "sharedListing" in what) {
        const used = signed.uses?.at(-1)?.nonce;
        if (used === undefined) throw new Error("The wallet did not record the nonce it signed for this listing.");
        once = { once: new U64(used) };
      }
      const bid = opts.bid ? { ...action, owner_key: words(here), fee: new U64(FEE), until: new U64(signed.until) } : null;
      if (bid) {
        const q = await node.marketQuote<{ tx: string; holder: string; home: string; message_hex: string; nonce: string;
          until: string; lamports: string; amount: string; rights: unknown[]; proofMode: string }>({ venue: "venue_order", order: bid });
        const last = signed.uses?.at(-1);
        if (!last || q.proofMode !== "l1_proof" || q.home !== action.address || q.holder !== here ||
          q.tx !== signed.tx || q.nonce !== last.nonce || q.message_hex !== last.digest || q.until !== signed.until ||
          BigInt(q.lamports) !== -(opts.lamports! + FEE) || q.amount !== "0" || q.rights.length !== 0)
          throw new Error("The partition bid changed. Check the book and review it again.");
      }
      const act = bid ? { act: "venue_order", order: bid, signature_hex: signed.auth[0] } : {
        ...action, ...once, owner_key: words(here), signer_pubkey_hex: "",
        fee: new U64(FEE),
        ...(opts.withSalt ? { salt: words(salt) } : { until: new U64(signed.until) }),
        signature_hex: signed.auth[0],
      };
      for (let sends = 1; ; sends++) {
        const slot = await this.#due(node);
        if (sends === 1 && opts.beforeOrder) {
          const leg = signed.uses?.at(-1), key = signed.change?.next ?? a.under;
          if (!leg || leg.account !== here || signed.from !== here || !key || signed.until !== String(until) ||
              !signed.auth[0] || !/^[0-9a-f]{64}$/.test(signed.tx)) throw new Error("The wallet did not sign this order.");
          await opts.beforeOrder(here, signed.to, key, signed.tx, leg.nonce, signed.until);
        }
        if (sends === 1 && opts.sending) await opts.sending();
        try { return await node.market<T>(act); } catch (e) {
          if (e instanceof Unanswered) throw new Unconfirmed(`This order may still fill in any batch up to slot ${signed.until} — wait until after slot ${signed.until} before placing another order.`);
          if (full(e) && sends < 4) { await this.#after(node, slot); continue; }
          const next = await failing(node.next()), late = /signature|Refused/.test(said(e));
          if (late && sends < 3 && "slot" in next && BigInt(next.slot) <= BigInt(signed.until)) {
            await wait(1_200);
            const cur = await this.#mine();
            // Do not resend if the account nonce already moved past what was signed (unless we just rotated it).
            if (signed.change === null && cur.nonce !== a.nonce) throw e;
            continue;
          }
          throw e;
        }
      }
    }
  }

  /** A later signed head alone says nothing about this order. Locate the wallet's
   * transaction on the checked tape and match the actual holder movement. For LP
   * locks and burns the transaction binds the holder and epoch rights. */
  async #venueFill(node: Node, n: Network, before: NodeState, tx: string, holder: string, venue: string,
    cash: bigint, asset: string, tokens: bigint, lpNonce?: bigint): Promise<string> {
    const issue = lpNonce !== undefined;
    try {
      const last = await this.#at(node, n, before.slot);
      const seq = await this.#having(node, n, new Set([tx]), BigInt(before.batches), BigInt(last.seq) + 1n, (_, data, found) => {
        if (!found) return;
        const matches = steps(data, key => this.wallet.core.call<string>({ accountAt: { key } })).filter(s => s.digest === tx);
        const items = matches[0]?.items ?? [], mine = items[issue ? 1 : 0], other = items[issue ? 0 : 1], fee = items.at(-1);
        if (matches.length !== 1 || venue === holder || mine?.is !== "leg" || mine.account !== holder || mine.signed === issue ||
            (issue && mine.nonce !== lpNonce) || mine.lamports !== cash || mine.asset !== asset || mine.amount !== tokens ||
            other?.is !== "leg" || other.account !== venue || other.signed || other.lamports !== -cash - FEE ||
            other.amount !== -tokens || (tokens !== 0n && other.asset !== asset) ||
            fee?.is !== "fee" || fee.lamports !== FEE || items.length !== (issue ? 6 : 3))
          throw new Error("The batch does not show the approved venue payment.");
      });
      if (seq === undefined) throw new Error("No checked batch contains this venue order yet.");
      return String(seq);
    } catch (e) {
      // Submission already returned. A missing or inconsistent read is not a refusal.
      throw unconfirmed(e) ? e : new Unconfirmed(said(e));
    }
  }

  /** Lots of the price ladder bought (`lots` above zero) or sold to it, from the public account. `net` is what the user read: the SOL that goes into the ladder, below zero where it pays out. */
  sweep(lots: bigint, net: bigint): Promise<Entry> {
    return this.#do(lots > 0n ? "Bought from the price ladder" : "Sold to the price ladder", async () => {
      const { node, n, here } = await this.#pinned(), before = await node.state();
      let tx = "";
      const prepare = async () => {
        const a = await this.#mine(), m = await this.#markets(node), d = m.darkLadder;
        await this.#requireAction(n, node, before, "darkLadder", d?.address, d, m);
        const q = await node.marketQuote<LadderClear & { current: DarkLadder }>({ venue: "dark_ladder", delta_lots: new U64(lots) });
        if (!d?.backed || q.current.address !== d.address || !q.certValid) throw new Error("This network has no price ladder that can trade.");
        // The signature is over these very amounts, so a ladder that moved since is not traded with.
        if (BigInt(q.netQuoteIntoVault) !== net) throw new Error("Somebody traded with the ladder first. Quote it again.");
        const cash = -net - FEE, tokens = BigInt(q.netBaseOut) * BigInt(d.lotSize);
        if (lots === 0n || net === 0n || tokens === 0n || (lots > 0n) !== (net > 0n) || (lots > 0n) !== (tokens > 0n)) {
          throw new Error("The ladder quote does not match this sweep.");
        }
        if (BigInt(a.lamports) + cash < 0n) throw new Error("Your public account has not enough SOL for this.");
        if ((a.asset === d.asset ? BigInt(a.tokens) : 0n) + tokens < 0n) throw new Error("Your public account has not enough of the token for this.");
        return { d, tokens };
      };
      const { d, tokens } = await prepare();
      const buy = lots > 0n;
      await this.#signedVenue(
        node,
        n,
        { sweep: { ladder: d.address, asset: d.asset, buy, tokens: buy ? tokens : -tokens } },
        {
          act: "dark_ladder_sweep",
          delta_lots: new U64(lots),
          max_quote: buy ? new U64(net) : null,
          min_quote: buy ? null : new U64(-net),
        },
        { lamports: buy ? net : -net, withSalt: true, beforeOrder: async (owner, _to, _key, digest) => {
          if (owner !== here) throw new Error("The account changed during the sweep.");
          tx = digest;
        } },
      );
      const seq = await this.#venueFill(node, n, before, tx, here, d.address, -net - FEE, d.asset, tokens);
      return { seq, moved: String(-net - FEE), detail: `${buy ? "Got" : "Gave"} ${buy ? tokens : -tokens} units of asset ${d.asset}.` };
    });
  }

  async #readPayment(node: Node, n: Network, account: string, p: VenuePayment, end: bigint, vault?: Uint8Array): Promise<Partial<Entry> | undefined> {
    if (n.vault !== p.vault || n.bridge !== p.bridge || n.anchor !== p.anchor || n.chain !== p.chain || (p.instance !== undefined && p.instance !== n.instance) || account !== p.account) return;
    let from = BigInt(p.from), result: Partial<Entry> | undefined, allFinal = true;
    const stop = end < from + 32n ? end : from + 32n;
    await this.#having(node, n, new Set([p.tx]), from, stop, (head, data, found) => {
      if (result) return;
      if (!/^[0-9a-f]{64}$/.test(head.digest)) throw new Error("No verified batch digest.");
      const observed = vault && this.wallet.core.call<string | null>({ settledDigest: { seq: head.seq } }, vault);
      if (observed && observed !== head.digest) {
        allFinal = false;
        return false;
      }
      const settled = observed === head.digest;
      if (found) {
        const batch = steps(data, key => this.wallet.core.call<string>({ accountAt: { key } }));
        const paid = p.margin ? marginDelta(batch, p, p.margin) : paymentDelta(batch, p, FEE);
        result = { status: "done", seq: head.seq, moved: String(paid), detail: p.detail, venuePayment: { ...p, header: head.digest, settled } };
      } else if (allFinal && settled) {
        from = BigInt(head.seq) + 1n;
        // The 16th word is the ledger slot before the batch (Batch::new).
        const startSlot = new DataView(unhex(data.slice(15 * 16, 16 * 16)).buffer).getBigUint64(0, true);
        if (startSlot > BigInt(p.until)) result = { status: "failed", detail: "The order expired without entering a settled batch.", venuePayment: undefined };
      } else allFinal = false;
    });
    return result ?? (from > BigInt(p.from) ? { venuePayment: { ...p, from: String(from) } } : undefined);
  }

  async #postPayment(id: string, node: Node, n: Network, venue: string, cost: bigint, detail: string,
    send: (before: BeforeOrder) => Promise<void>, movement?: { book: BookMovement; publicOrder: Entry["publicOrder"] } | "hall" | "dealer",
    margin?: VenuePayment["margin"]): Promise<Partial<Entry>> {
    const prior = this.#checked(n, await node.state());
    if (!prior) throw new Error("Wait for a signed batch before placing an order.");
    let payment: VenuePayment | undefined;
    await send(async (account, to, key, tx, nonce, until) => {
      if (to !== venue || account === venue) throw new Error("The signed venue changed.");
      const current = await this.wallet.network();
      if (!sameDeployment(n, current) || n.bridge !== current?.bridge || n.chain !== current?.chain || account !== await this.here())
        throw new Error("The wallet or network changed during the order.");
      const signed = { vault: n.vault, bridge: n.bridge, anchor: n.anchor, chain: n.chain, instance: n.instance, account, venue, tx,
        nonce, until, cost: String(cost), fee: margin?.fee ?? String(FEE), ...(margin ? { margin } : {}), from: String(BigInt(prior.seq) + 1n), detail };
      const p: VenuePayment = typeof movement === "string" ? { ...signed, cash: { kind: movement, key } }
        : movement ? { ...signed, ...movement.book, key } : signed;
      // Persist the signed receipt and its visible order together before POST.
      const publicOrder = typeof movement === "object" && movement.publicOrder;
      await this.#note(id, { venuePayment: p, ...(publicOrder && { publicOrder }) });
      payment = p;
    });
    if (!payment) throw new Unconfirmed("The wallet has no signed order record.");
    const p = payment as VenuePayment;
    try {
      const head = this.#checked(n, await node.state());
      const found = head && await this.#readPayment(node, n, p.account, p, BigInt(head.seq) + 1n);
      if (found?.seq) return found;
    } catch {
      // The POST was acknowledged. A lost or inconsistent read cannot justify sending it again.
    }
    return { status: "unconfirmed", venuePayment: p, detail: "Waiting for the signed transaction. Check Activity before placing another order." };
  }

  async #portfolio(intent: PortfolioIntent, prior?: PortfolioReview) {
    const { node, n, here } = await this.#pinned();
    if (!n.oneTime) throw new Error("Portfolio payments require a one-time wallet.");
    const [state, m, owner] = await Promise.all([node.state(), this.#markets(node), this.#mine()]);
    const method = await this.#actionMethod(n, node, state);
    const r = portfolioOrder(method, state, m, n.instance, here, owner, intent, prior?.expected.until);
    const fingerprint = JSON.stringify([n.vault, n.bridge, n.chain, n.anchor, r.fingerprint]);
    if (prior && prior.fingerprint !== fingerprint) throw new Error("The portfolio changed. Review it again.");
    if (intent.kind === "fund") {
      const other = await this.#account(intent.claimant);
      if (!other || other.plain || !other.under || other.seq !== owner.seq || other.commitment !== PLAIN_STATE)
        throw new Error("The claimant needs an open public one-time account on this network.");
    }
    checkFields(await node.marketQuote({ venue: "margin", order: r.order }), r.expected);
    if (!sameDeployment(n, await this.wallet.network()) || here !== await this.here())
      throw new Error("The portfolio wallet or network changed.");
    return { node, n, r, review: { intent, expected: r.expected, fingerprint } };
  }

  async previewPortfolio(request: PortfolioIntent): Promise<PortfolioReview> {
    return (await this.#portfolio(structuredClone(request))).review;
  }

  submitPortfolio(request: PortfolioReview): Promise<Entry> {
    const review = structuredClone(request), fund = review.intent.kind === "fund";
    return this.#do(fund ? "Fund a portfolio" : "Receive a portfolio payment", async id => {
      const { node, n, r } = await this.#portfolio(review.intent, review);
      checkFields(review.expected, { ...r.expected, slot: review.expected.slot });
      const q = r.expected, proof = marginPayment(r), cost = -BigInt(q.lamports) - BigInt(q.fee);
      const detail = fund ? "Locked " + q.posted + " lamports for " + base58(q.claimant) + ". Fee of " + q.fee + " lamports."
        : "Received " + q.lamports + " lamports from " + base58(q.home) + ". No fee.";
      return this.#postPayment(id, node, n, q.home, cost, detail, async before => {
        const signed = signedMargin(r, await this.wallet.approve(r.approval));
        if (!sameDeployment(n, await this.wallet.network()) || q.holder !== await this.here())
          throw new Error("The wallet or network changed during approval.");
        if (signed.change) {
          const c = signed.change;
          const { seq } = await node.submit({ kind: "change_key", account: words(c.account), next: words(c.next), auth_hex: c.auth, then: null });
          await this.#until(node, n, BigInt(seq));
          throw new Error("The wallet rotated its key. No portfolio payment was sent. Check the new key and review again.");
        }
        // Approval can span several batches. Require the same exact signed
        // request to remain admissible before recording and sending it once.
        await this.#portfolio(review.intent, review);
        await before(q.holder, q.home, proof.key, q.tx, q.nonce, q.until);
        try { await node.market(signed.action); }
        catch (e) {
          if (e instanceof Unanswered) throw new Unconfirmed("Check Activity before retrying. This payment may still enter a batch through slot " + q.until + ".");
          throw e;
        }
      }, undefined, proof);
    });
  }

  #postBook(id: string, node: Node, n: Network, kind: "personal" | "shared", venue: string, asset: string, slip: BookSlip,
    action: Record<string, unknown>, checkedAt: NodeState, comparison = "", publicOrder?: Entry["publicOrder"]) {
    if (!n.oneTime || n.proved === false) throw new Error("Order book settlement is unavailable.");
    const { what, cost, movement, detail } = bookOrder(kind, venue, asset, slip, FEE);
    const issuer = kind === "shared" ? " Shared book " + base58(venue) + " at slot " + checkedAt.slot + "." : "";
    return this.#postPayment(id, node, n, venue, cost, detail + issuer + comparison, async beforeOrder => {
      // A reply (even proof: true) cannot establish a fill or its batch.
      await this.#signedVenue(node, n, what, action, { beforeOrder, checkedAt });
    }, { book: movement, publicOrder });
  }

  /** The public hall is a separate account from both its issuer and the private note market. */
  hallBid(hall: string, mask: bigint, lots: bigint, limit: bigint): Promise<Entry> {
    return this.#do("Bid in a partition hall", async id => {
      const { node, n } = await this.#pinned(), m = await this.#markets(node);
      const listing = m.bearerPartitions?.find(p => p.hall?.address === hall), h = listing?.hall;
      const before = await node.state(), deposit = lots * limit;
      if (!h || !listing || !n.oneTime || !publicHallReady(await this.#actionMethod(n, node, before), before, m, listing))
        throw new Error("No proof-settled public hall at this address.");
      if (h.cleared || BigInt(before.slot) + 1n >= BigInt(h.closes) || h.orders.length >= h.maxOrders)
        throw new Error("This hall has no space for another bid.");
      if (mask < 1n || mask > 3n || lots <= 0n || limit <= 0n || deposit + FEE >= 1n << 62n ||
        BigInt((await this.#mine()).lamports) < deposit + FEE) throw new Error("Check the bid and available SOL.");
      const rows = h.orders.map(o => [...words(o.owner).map(w => String(w.n)), o.sell ? "1" : "0",
        String(o.mask), o.lots, o.limit, o.cash, ...o.units, "0"]);
      return this.#postPayment(id, node, n, hall, deposit, "The public hall holds " + String(lots) + " lots at up to " + String(limit) + " lamports per lot until clearing or expiry.", async beforeOrder => {
        const reply = await this.#signedVenue<{ address: string; proofMode: string }>(node, n, { hallBid: { hall, mask, lots, limit, rows } },
          { address: hall, number: new U64(BigInt(rows.length)), action: { do: "bid", mask: new U64(mask), lots: new U64(lots), limit: new U64(limit) } },
          { lamports: deposit, bid: true, beforeOrder });
        if (reply?.address !== hall || reply?.proofMode !== "l1_proof") throw new Unconfirmed("Check your bid before submitting another.");
      }, "hall");
    });
  }

  /** A one-time order changes one kind of a bound dealer's bearer balances. */
  dealerFill(name: string, issuer: string, kind: bigint, delta: bigint, cost: bigint): Promise<Entry> {
    return this.#do(name, async id => {
      const { node, n } = await this.#pinned(), m = await this.#markets(node);
      const market = m.claims.find(c => c.dealer?.address === issuer), d = market?.dealer;
      if (!market || !d || !n.oneTime || d.proofMode !== "l1_proof") throw new Error("No proof-settled dealer here.");
      await this.#requireAction(n, node, await node.state(), "scoringDealer", issuer, d, m);
      const buy = delta > 0n, amount = buy ? delta : -delta, net = buy ? cost : -cost;
      if (!amount || net <= 0n || kind < 0n || kind >= BigInt(d.inventory.length)) throw new Error("Invalid dealer quote.");
      if (BigInt((await this.#mine()).lamports) < cost + FEE) throw new Error("Not enough SOL for this purchase and fee.");
      const number = crypto.getRandomValues(new BigUint64Array(1))[0]!;
      const detail = String(amount) + " bearer units of leg " + String(kind + 1n) + (buy ? " received." : " returned.");
      return this.#postPayment(id, node, n, issuer, cost, detail, async beforeOrder => {
        const reply = await this.#signedVenue<{ dealer: string; netLamportsIntoDealer: string }>(node, n, { dealer: { issuer, number, kind, buy, units: amount } }, {
          act: "dealer_fill", market: words(market.of.address), number: new U64(number), kind: new U64(kind), units: new U64(delta), cost: new U64(cost),
        }, { lamports: net, beforeOrder });
        if (reply?.dealer !== issuer || reply.netLamportsIntoDealer !== String(cost)) throw new Unconfirmed("Check the dealer trade in Activity.");
      }, "dealer");
    });
  }

  /** An act on a venue that issues rights of its own: a dealer's claims, or shares of liquidity. `action` is what the node takes, but for who signs it; `check` holds the node's reading of it, which the
   *  signature is over, against what the user read. It is for the next batch, and is not signed for another: the prices may be others by then. */
  bearer(title: string, action: Record<string, unknown>, check: (q: BearerQuote) => BearerQuote, venueName?: string | undefined): Promise<Entry> {
    return this.#do(title, async () => {
      const { node, n, me, here } = await this.#pinned(), before = await node.state(), a = await this.#mine();
      const of = (signature: string) => ({ ...action, fee: new U64(FEE), salt: words(salt), payer: { account: { signer_pubkey_hex: me, signature_hex: signature } } });
      const salt = hex(crypto.getRandomValues(new Uint8Array(32))), q = check(await node.marketQuote<BearerQuote>({ venue: "bearer_trade", of: of("") }));
      const venue = venueName ?? (action.do === "dealer_trade" ? "scoringDealer" : "");
      await this.#requireAction(n, node, before, venue, q.home, undefined, undefined, venueName ?? "bearer");
      if (q.holder !== here || !q.keys.includes(here) || !q.keys.includes(q.home)) throw new Error("The node quoted this for another account.");
      const deltas = [{ asset: "0", delta: BigInt(q.lamports) }, { asset: q.asset, delta: BigInt(q.amount) }].filter(d => d.delta);
      if (BigInt(a.lamports) + BigInt(q.lamports) < 0n) throw new Error("Your public account has not enough SOL for this.");
      if ((a.asset === q.asset ? BigInt(a.tokens) : 0n) + BigInt(q.amount) < 0n) throw new Error("Your public account has not enough of the token for this.");
      const signed = await this.wallet.approve({ leg: { ledger: "step", scheme: "ed25519", under: { signer: { key: me } }, key: here + "00".repeat(18), nonce: a.nonce, slot: q.slot, state: { same: a.commitment }, deltas,
        rights: q.rights.map(r => ({ home: q.home, kind: r.kind, delta: r.change })), tx: { step: { salt, exits: [], keys: q.keys } } } });
      // The wallet made what it signs from what the user read. The node reads the same, or the two mean different things.
      if (signed.signedDigest !== q.message_hex) throw new Error("Somebody’s batch came first, so nothing was sent. Look at the price again.");
      await node.market({ act: "claims", of: of(String(signed.signature)) });
      const { seq } = await this.#at(node, n, before.slot);
      return { seq, moved: q.lamports, detail: "" };
    });
  }

  /** A proof-settled `MarketAct::VenueOrder` (AutopoieticVenue Lock/Burn/Tick/Endow/Trade/Residual or bearer partition) signed with the account's one-time key via `What::Venue`. */
  venueOrder(
    title: string,
    venueAddress: string,
    venueName: string,
    action: VenueOrderAction,
    check?: (q: VenueOrderQuote) => void,
  ): Promise<Entry> {
    return this.#do(title, async () => {
      const { node, n, here } = await this.#pinned(), before = await node.state(), m = await this.#markets(node);
      if (!n.oneTime) throw new Error("Proved venue orders require a one-time-key proof network.");
      const directVenue = venueName === "autopoieticVenue"
        ? m.autopoieticVenues?.find(v => v.address === venueAddress)
        : undefined;
      await this.#requireAction(n, node, before, venueName, venueName === "autopoieticVenue" ? directVenue?.address : venueAddress, directVenue, m);
      const wireAction = wireVenueAction(action);
      const salt = hex(crypto.getRandomValues(new Uint8Array(32)));
      let choice = 0, rotations = 0, retries = 0;
      for (;;) {
        const a = await this.#mine(), until = BigInt((await node.next()).slot) + GOOD_FOR;
        const number = crypto.getRandomValues(new BigUint64Array(1))[0]! || 1n;
        const order = {
          address: venueAddress,
          owner_key: words(here),
          number: new U64(number),
          fee: new U64(FEE),
          until: new U64(until),
          action: wireAction,
        };
        const q = await node.marketQuote<VenueOrderQuote>({ venue: "venue_order", order });
        if (q.proofMode !== "l1_proof") throw new Error("This venue order is not proved on this network.");
        if (q.home !== venueAddress || q.holder !== here || BigInt(q.until) !== until || q.nonce !== a.nonce) {
          throw new Error("The node quoted this venue order for a different account, slot or nonce.");
        }
        check?.(q);
        const cash = BigInt(q.lamports), asset = BigInt(q.asset), tokens = BigInt(q.amount);
        if (BigInt(a.lamports) + cash < 0n) throw new Error("Your public account has not enough SOL for this.");
        if ((a.asset === q.asset ? BigInt(a.tokens) : 0n) + tokens < 0n) {
          throw new Error("Your public account has not enough of the token for this.");
        }
        const rights: [bigint, bigint][] = q.rights
          .map(r => [BigInt(r.kind), BigInt(r.change)] as [bigint, bigint])
          .filter(([, d]) => d !== 0n)
          .sort(([aKind], [bKind]) => (aKind < bKind ? -1 : aKind > bKind ? 1 : 0));
        const lp = 1n << 62n;
        if (action.do === "lock" && (rights.length !== 1 || rights[0]![0] < lp || rights[0]![0] >= 2n * lp || rights[0]![1] !== action.shares || action.shares <= 0n))
          throw new Error("The quoted rights do not match this LP deposit.");
        if (action.do === "burn") {
          if (action.shares <= 0n || action.epoch < 0n || action.epoch >= lp || q.rights.length !== 1 ||
              rights.length !== 1 || rights[0]![0] !== lp + action.epoch || rights[0]![1] !== -action.shares)
            throw new Error("The quoted rights do not match this LP redemption.");
          if (BigInt(q.rights[0]!.balance) < action.shares)
            throw new Error("This account does not hold enough LP shares in that epoch.");
          if (!directVenue || cash < -FEE || tokens < 0n || (tokens !== 0n && q.asset !== directVenue.base))
            throw new Error("The quoted payout does not match this LP venue.");
        }
        const signed = await this.wallet.approve({
          update: {
            nonce: a.nonce, commitment: a.commitment, key: a.under, choice: String(choice),
            lamports: 0n, fee: FEE, maxFee: FEE,
            what: { venue: { venue: venueAddress, number, cash, asset, tokens, rights } },
            until, salt,
          },
        }) as { auth: string[]; tx: string; uses?: { nonce: string; digest: string }[]; change: Change | null; until: string };
        if (signed.change !== null) {
          const changeSlot = (await node.next()).slot;
          try {
            const { seq } = await node.submit({ kind: "change_key", account: words(signed.change.account), next: words(signed.change.next), auth_hex: signed.change.auth, then: null });
            await this.#until(node, n, BigInt(seq));
          } catch (e) {
            if (TAKEN.test(said(e)) || STALE_NONCE.test(said(e))) {
              if (++retries < 4) {
                const waitSlot = STALE_NONCE.test(said(e)) ? undefined : changeSlot;
                const { a: movedAcc, went } = await this.#goesOn(node, waitSlot, async () => {
                  await wait(1_200);
                  const b = await failing(this.#mine());
                  return !("error" in b) && (b.nonce !== a.nonce || b.under !== a.under) ? b : undefined;
                });
                if (!went) throw new Error(ELSEWHERE);
                choice = movedAcc ? 0 : (choice + 1) % 16;
                continue;
              }
              throw e instanceof Unanswered ? e : new Error(ELSEWHERE);
            }
            if (full(e) && ++retries < 4) { await this.#after(node, changeSlot); continue; }
            throw e;
          }
          choice = 0;
          retries = 0;
          if (!signed.auth.length) {
            if (++rotations < 4) continue;
            throw new Error("Could not sign the venue order after rotating the account key.");
          }
        }
        const signedDigest = signed.uses?.at(-1)?.digest;
        if (signed.tx !== q.tx || signedDigest !== q.message_hex) {
          throw new Error("Wallet digest did not match the quoted venue order. Refresh and try again.");
        }
        const act = { act: "venue_order", order, signature_hex: signed.auth[0] };
        for (let sends = 1; ; sends++) {
          const slot = await this.#due(node);
          try {
            await node.market(act);
            break;
          } catch (e) {
            if (e instanceof Unanswered) {
              throw new Unconfirmed(`This venue order may still fill up to slot ${signed.until} — wait until after slot ${signed.until} before retrying.`);
            }
            if (full(e) && sends < 4) { await this.#after(node, slot); continue; }
            const next = await failing(node.next()), late = /signature|Refused/.test(said(e));
            if (late && sends < 3 && "slot" in next && BigInt(next.slot) <= BigInt(signed.until)) {
              await wait(1_200);
              const cur = await this.#mine();
              if (signed.change === null && cur.nonce !== a.nonce) throw e;
              continue;
            }
            throw e;
          }
        }
        if (action.do === "lock" || action.do === "burn") {
          const seq = await this.#venueFill(node, n, before, signed.tx, here, venueAddress, cash, q.asset, tokens, BigInt(a.nonce));
          const shares = `${action.shares} LP share${action.shares === 1n ? "" : "s"}`;
          const detail = action.do === "lock" ? `Bought ${shares} in epoch ${rights[0]![0] - lp}.`
            : `Redeemed ${shares} from epoch ${action.epoch}. Net change of ${cash} lamports after a ${FEE}-lamport fee.` +
              (tokens ? ` Received ${tokens} units of asset ${asset}.` : "");
          return { seq, moved: q.lamports, detail };
        }
        const { seq } = await this.#at(node, n, before.slot);
        return { seq, moved: q.lamports, detail: "" };
      }
    });
  }

  /** Fund a cross-market `PolytopeMargin` collar escrow (`PolytopeCoverRecord`) on non-proof networks. Disabled on proof networks because `PolytopeEscrow` accounts never receive `L1Proof`. */
  polytopeCover(
    portfolio: {
      markets: readonly string[];
      coef: readonly (readonly bigint[])[];
      prompt: boolean;
      salt: string;
      destinations?: { claimant: { account: string } | { note: string }; refund: { account: string } | { note: string } };
    },
    quote: {
      posted: string;
      separableCollateral: string;
      savings: string;
      certHex: string;
      positionHex: string;
      bandsSets: string | null;
      bands4Proven: boolean;
      bandsProofHex: string | null;
    },
  ): Promise<Entry> {
    return this.#do("Funded polytope margin cover", async () => {
      const { node, n, me, here } = await this.#pinned(), before = await node.state(), m = await this.#markets(node);
      // Locking a new collar funds a legacy PolytopeEscrow key (solana-squared.vk.polytope-escrow/v1)
      // that never receives L1Proof. Refuse unconditionally on every proof-enforcing Ledger, even with
      // zero polytopeMargin rows or an l1_proof row belonging to another escrow.
      this.#requireProofVenue("polytopeMargin", "unproved");
      if (!portfolio.markets.length || portfolio.markets.length !== portfolio.coef.length) {
        throw new Error("Choose two to eight claim markets for a polytope cover.");
      }
      for (const addr of portfolio.markets) {
        const cm = m.claims.find(c => c.of.address === addr);
        if (!cm) throw new Error("One of the selected claim markets is unavailable.");
        this.#requireProofVenue("claims", venueMode(cm.proofMode, m.venueProofs, cm.of.address, "claims"));
      }
      const refund = portfolio.destinations?.refund;
      if (refund && (!("account" in refund) || refund.account.toLowerCase() !== me.toLowerCase())) {
        throw new Error("The refund destination must be your public account.");
      }
      const posted = BigInt(quote.posted), separable = BigInt(quote.separableCollateral);
      const bandsSets = quote.bandsSets === null ? null : BigInt(quote.bandsSets);
      const total = posted + FEE;
      const a0 = await this.#mine();
      if (BigInt(a0.lamports) < total) throw new Error("Your public account has not enough SOL for this collateral and fee.");
      const escrow = polytopeEscrow({
        owner: here,
        markets: portfolio.markets,
        posted,
        separableCollateral: separable,
        bandsSets,
        certHex: quote.certHex,
        positionHex: quote.positionHex,
      });
      const receiver = (r: { account: string } | { note: string }) =>
        "account" in r ? { account: { signer_pubkey_hex: r.account.toLowerCase() } } : { note: { payment_address_hex: r.note.toLowerCase() } };
      const destinations = portfolio.destinations
        ? { claimant: receiver(portfolio.destinations.claimant), refund: receiver(portfolio.destinations.refund) }
        : { claimant: { account: { signer_pubkey_hex: me } }, refund: { account: { signer_pubkey_hex: me } } };
      const got = await this.#venue<PolytopeCover>(node, async () => {
        const a = await this.#mine(), { slot } = await node.next();
        const signed = await this.wallet.approve({
          leg: {
            ledger: "step", scheme: "ed25519", under: { signer: { key: me } }, key: here + "00".repeat(18),
            nonce: a.nonce, slot, state: { same: a.commitment },
            deltas: [{ asset: "0", delta: -total }],
            tx: { step: { salt: portfolio.salt, exits: [], keys: [here, escrow.address] } },
          },
        });
        return {
          act: "claims",
          of: {
            do: "polytope_cover",
            markets: portfolio.markets.map(words),
            coef: portfolio.coef.map(row => row.map(v => new U64(v))),
            prompt: portfolio.prompt,
            posted: new U64(posted),
            cert_hex: quote.certHex.toLowerCase(),
            bands_proof_hex: quote.bandsProofHex === null ? null : quote.bandsProofHex.toLowerCase(),
            bands_sets: bandsSets === null ? null : new U64(bandsSets),
            destinations,
            salt: words(portfolio.salt),
            payer: { account: { signer_pubkey_hex: me, signature_hex: String(signed.signature) } },
            fee: new U64(FEE),
          },
        };
      }, async () => (await this.#mine()).nonce);
      const { seq } = await this.#at(node, n, before.slot);
      return { seq, moved: String(-total), detail: `Escrow ${got.escrow.slice(0, 12)}… locked ${quote.posted} lamports (saved ${quote.savings} lamports).` };
    });
  }

  /** Settle a matured `PolytopeCoverRecord` escrow — verifying every fresh quote amount against `preview` and bounding credits by `posted + extraLamportsReturned`. */
  polytopeSettle(escrowHex: string, preview: PolytopeSettlePreview, only?: "claim" | "refund" | undefined): Promise<Entry> {
    return this.#do(only ? `Settled polytope ${only} share` : "Settled polytope cover", async () => {
      const { node, n, me, here } = await this.#pinned(), before = await node.state(), m = await this.#markets(node);
      const cover = m.polytopeCovers?.find(c => c.escrow === escrowHex);
      if (!cover) throw new Error("No such polytope escrow on this network.");
      await this.#requireAction(n, node, before, "polytopeMargin", cover.escrow, cover, m);
      if (cover.settled) throw new Error("This polytope escrow is already settled.");
      if (cover.needsOpening || !cover.positionHex) throw new Error("This legacy escrow requires its original position opening to settle.");
      const escrow = polytopeEscrow({
        owner: cover.owner,
        markets: cover.markets,
        posted: BigInt(cover.posted),
        separableCollateral: BigInt(cover.separableCollateral),
        bandsSets: cover.bandsSets === null ? null : BigInt(cover.bandsSets),
        certDigest: cover.certDigest,
        positionHex: cover.positionHex,
      });
      if (escrow.address !== cover.escrow) throw new Error("Escrow preimage does not match the reported escrow address.");
      const a = await this.#mine();
      type SettleQuote = {
        escrow: string; slot: string; txHex: string; liabilityOwed: string; excessCollateralRefund: string;
        extraLamportsReturned: string; notes: string[]; closes?: boolean;
        accounts: { address: string; lamports: string; nonce: string; messageHex: string }[];
      };
      const q = await node.marketQuote<SettleQuote>({
        venue: "polytope_settle", escrow_hex: escrowHex, ...(only ? { only } : {}),
      });
      if (q.escrow !== escrowHex) throw new Error("The node quoted a different polytope escrow.");
      if (q.notes.length > 0) throw new Error("Shielded note credits in polytope settlement require the settlement client.");
      const liability = BigInt(q.liabilityOwed), refund = BigInt(q.excessCollateralRefund), extra = BigInt(q.extraLamportsReturned);
      if (liability !== BigInt(preview.liabilityOwed) || refund !== BigInt(preview.excessCollateralRefund) || extra !== BigInt(preview.extraLamportsReturned)) {
        throw new Error("Settlement amounts changed since preview. Preview settlement again.");
      }
      if (q.accounts.length !== preview.accounts.length || q.accounts.some((acc, i) =>
        acc.address !== preview.accounts[i]!.address || BigInt(acc.lamports) !== BigInt(preview.accounts[i]!.lamports))) {
        throw new Error("Settlement credits changed since preview. Preview settlement again.");
      }
      const ceiling = BigInt(cover.posted) + extra;
      const totalCredits = q.accounts.reduce((sum, acc) => sum + BigInt(acc.lamports), 0n);
      if (totalCredits > ceiling || liability + refund > ceiling) {
        throw new Error("Settlement credits exceed the escrow's posted collateral plus extra returned.");
      }
      if (q.accounts.some(acc => acc.address !== here)) {
        throw new Error(only ? "This share belongs to another account." : "Two distinct accounts are credited; settle your own share unilaterally.");
      }
      const closes = q.closes !== undefined ? q.closes : !(only && !cover.paidAlone);
      const planSalt = !closes && only
        ? polytopeHalfCommitment(escrow.commitment, liability, refund, only)
        : polytopeClosedCommitment(escrow.commitment, liability, refund, extra);
      const planKeys = [cover.escrow, ...cover.markets, ...q.accounts.map(acc => acc.address)];
      const receipts: { signer_pubkey_hex: string; signature_hex: string }[] = [];
      let received = 0n;
      for (const acc of q.accounts) {
        const credit = BigInt(acc.lamports);
        received += credit;
        const signed = await this.wallet.approve({
          leg: {
            ledger: "step", scheme: "ed25519", under: { signer: { key: me } }, key: here + "00".repeat(18),
            nonce: acc.nonce, slot: q.slot, state: { same: a.commitment },
            deltas: [{ asset: "0", delta: credit }],
            tx: { step: { salt: planSalt, exits: [], keys: planKeys } },
          },
        });
        if (signed.signedDigest !== acc.messageHex) {
          throw new Error("Settlement slot or receipt digest changed. Preview settlement again.");
        }
        receipts.push({ signer_pubkey_hex: me, signature_hex: String(signed.signature) });
      }
      await node.market<PolytopeCover>({
        act: "claims",
        of: { do: "polytope_settle", escrow_hex: escrowHex, receipts, ...(only ? { only } : {}) },
      });
      const { seq } = await this.#at(node, n, before.slot);
      return { seq, moved: String(received), detail: `Received ${received} lamports${only ? ` (${only} share)` : ""}.` };
    });
  }

  /** Personal offers use their own slot. Shared receipts keep a stable order number until collection. */
  rest(ask: boolean, price: bigint, qty: bigint, slot?: number, request?: { address: string; review: BookSnapshot; orderId?: string; collect?: Collection }): Promise<Entry> {
    const shared = request && { ...request, review: { ...request.review }, ...(request.collect && { collect: { ...request.collect } }) };
    return this.#do(qty ? "Offer in an order book" : "Offer taken out", async entry => {
      const { node, n, here } = await this.#pinned();
      const [before, m] = await Promise.all([node.state(), this.#markets(node)]);
      const book = shared ? m.books.find(b => b.shared && b.address === shared.address) : m.books.find(b => !b.shared && b.makers[0] === here);
      if (shared && !book && m.openSharedBook?.address !== shared.address) throw new Error("The shared book changed. Refresh your offers.");
      const mode = book ? book.proofMode : shared ? m.openSharedBook?.proofMode : m.ownBookProofMode;
      if (shared && (mode !== "l1_proof" || (book && book.house !== false))) throw new Error("Shared book settlement is unavailable.");
      if (book ? book.takersOnly : mode !== "l1_proof") {
        throw new Error("This proof-settled order book is taker-only and does not accept resting maker quotes.");
      }
      if (!book && !qty) throw new Error("You have no book with an offer.");
      const at = shared && !qty ? book?.slots.findIndex(s => s.orderId === shared.orderId && s.maker !== 0 && book.makers[s.maker - 1] === here) ?? -1
        : slot ?? (book ? book.slots.findIndex(s => s.maker === 0) : 0);
      if (shared && at < 0) throw new Error(qty ? "The shared book is full." : "This receipt is no longer yours to collect.");
      const id = shared ? BigInt(qty ? book?.nextOrderId ?? "1" : shared.orderId ?? "0") : 1n;
      if (id <= 0n || id >= 1n << 62n) throw new Error("Invalid order number.");
      const address = shared ? shared.address : book ? book.address : (await node.marketQuote<{ address: string }>({ venue: "own_book", maker: here })).address;
      const cost = (p: bigint, q: bigint) => (p * q + 999_999n) / 1_000_000n;
      if (shared) {
        const r = shared.review;
        if (!r || r.anchor !== n.anchor || r.slot !== before.slot || r.commitment !== before.commitment ||
            r.address !== address || r.asset !== m.asset || r.feeParts !== m.feeParts || r.opening !== !book)
          throw new Error("The shared book snapshot changed. Review your offer again.");
        const opened = await this.#openShared(n, node, before, m, address);
        if (slot !== undefined || (qty && (shared.orderId !== undefined || id >= (1n << 62n) - 1n)))
          throw new Error("Use the next available shared order number.");
        if (qty) {
          if (opened?.slots.some(s => s.qty !== "0" && s.ask !== ask && (ask ? BigInt(s.price) >= price : BigInt(s.price) <= price)))
            throw new Error("The offer would cross the book.");
          const p = opened?.reserves;
          const balance = !p ? 0n : ask ? BigInt(p.tokens) + BigInt(p.withheld) : BigInt(p.lamports) + BigInt(p.fees);
          if (price <= 0n || price >= 1n << 62n || qty < 0n || qty >= 1n << 62n || balance + (ask ? qty : cost(price, qty)) >= 1n << 62n)
            throw new Error("Offer outside the ledger range.");
          if ((ask && qty < BigInt(m.sharedMinimum!.base)) || price * qty < BigInt(m.sharedMinimum!.quote) * 1_000_000n)
            throw new Error("The deposit is below this shared book’s minimum.");
        }
      } else {
        if (book && (book.house !== false || book.makers.length !== 1 || m.books.filter(b => b.address === address).length !== 1) ||
            m.clmm?.address === address || m.openSharedBook?.address === address)
          throw new Error("The personal book changed. Refresh your offers.");
        if (book) await this.#requireAction(n, node, before, "orderbook", address, book, m);
        else if (!canOpenBook(await this.#actionMethod(n, node, before), before, m, address, false))
          throw new Error("Cannot open a book without current proof support.");
      }
      if (at < 0) throw new Error("Your book has eight offers, and room for no more. Take one out first.");
      const was = book?.slots[at];
      if (!shared && (!Number.isInteger(at) || at >= 8 || (!qty && was?.maker !== 1)))
        throw new Error("This personal offer is no longer available.");
      if (shared && !qty) {
        if (!was || !was.maker || !shared.orderId || price !== 0n ||
            m.books.filter(b => b.address === shared.address).length !== 1 || m.clmm?.address === shared.address ||
            book!.slots.filter(s => s.maker && s.orderId === shared.orderId).length !== 1)
          throw new Error("No unique receipt for this offer. Refresh your offers.");
        requireCollection(was, here, m.asset, FEE, shared.collect);
      }
      const { cash: oldCash, tokens: oldTokens } = was ? offerReturns(was) : { cash: 0n, tokens: 0n };
      const cash = oldCash - (ask ? 0n : cost(price, qty));
      const tokens = oldTokens - (ask ? qty : 0n);
      if ([cash, tokens].some(v => v <= -(1n << 62n) || v >= 1n << 62n)) throw new Error("Offer outside the ledger range.");
      const slip: BookSlip = [ask ? 7n : 6n, price, qty, shared ? 0n : BigInt(at), id, BigInt.asUintN(64, cash), BigInt.asUintN(64, tokens), 0n];
      const action = { act: "quote", book: words(address), slot: shared ? new U64(id) : at, ask, price: new U64(price), qty: new U64(qty) };
      return this.#postBook(entry, node, n, shared ? "shared" : "personal", address, m.asset, slip, action, before);
    });
  }

  /** The hall as a request names it, once the ledger's account at its address is under the key that these numbers make. */
  async #hall(m: Markets): Promise<{ at: string; stores: string[]; hall: Markets["hall"]["market"] }> {
    const { market: hall, address: at, stores } = m.hall, key = this.wallet.core.call<string>({ hallKey: { hall } }), there = await this.#account(at);
    if (there?.under !== key) throw new Error("The node tells of another hall than the ledger has.");
    return { at, stores, hall };
  }
  #holding(number: string): string { return this.wallet.core.call<string>({ holding: { number, me: this.wallet.account!.publicKey } }); }
  async #nonce(number: string): Promise<string> { return (await this.#account(this.#holding(number)))?.nonce ?? "0"; }

  /** What the wallet has of each good of the hall. */
  async goods(): Promise<{ asset: string; name: string; amount: string }[]> {
    const { node } = await this.#pinned(), m = await this.#markets(node);
    return Promise.all(m.hall.market.goods.map(async g => ({ ...g, amount: (await this.#account(this.#holding(g.asset)))?.tokens ?? "0" })));
  }

  /** An order of the hall for the goods from `first` to `last`, at most `lots` of each, at `limit` times the hall's level for one of each. `note`: a shielded note pays. */
  basket(sell: boolean, [first, last]: [number, number], limit: bigint, lots: bigint, note = false): Promise<Entry> {
    return this.#do(sell ? "Sale in the hall" : "Order in the hall", async () => {
      const { node, n, me } = await this.#pinned(), m0 = await this.#markets(node);
      const before = await node.state();
      await this.#requireAction(n, node, before, "hall", m0.hall.address, m0.hall, m0);
      const of = await this.#hall(m0);
      const from = sell ? m0.hall.market.goods.slice(first, last + 1).map(g => g.asset) : note ? [] : ["0"], fee = sell ? 0n : FEE;
      const salt = [...crypto.getRandomValues(new Uint8Array(24))].map(x => x.toString(16).padStart(2, "0")).join("");
      if (!sell && !note) await this.#mine();
      const got = await this.#venue<{ deposit: string; batch: string; closes: string }>(node, async () => {
        const [nonces, { slot }] = await Promise.all([Promise.all(from.map(a => this.#nonce(a))), node.next()]), batch = (BigInt(slot) - BigInt(of.hall.start)) / BigInt(of.hall.open);
        const basket = { ...of, batch, limit, lots, sell, first, last, salt, fee, nonces, slot };
        const s = note
          ? await (async () => { const sh = (await this.#shielded(node, n)).of; return this.#withNotes(sh, () => this.wallet.approve({ shieldedBasket: { of: sh, basket } })); })()
          : await this.wallet.approve({ basket });
        return { note: note ? { spend_wire_hex: s.spend, change: recorded(s.change) } : null, act: "basket", signer_pubkey_hex: me, batch: new U64(batch), limit: new U64(limit), lots: new U64(lots), sell, basket: [first, last], salt_hex: salt, fee: new U64(fee), signatures: note ? [] : s.signatures };
      });
      const { seq } = await this.#at(node, n, before.slot);
      return { seq, hall: { deposit: got.deposit, batch: got.batch, taken: false }, detail: `It is in batch ${got.batch} of the hall, which closes at slot ${got.closes}.` };
    });
  }

  /** The same order of the hall, which nobody reads until no other can come into its batch. It is sent in the last slot of a batch's window; where nobody waits for that, the ledger is
   *  asked to go on to it. */
  sealedBasket(sell: boolean, [first, last]: [number, number], limit: bigint, lots: bigint): Promise<Entry> {
    return this.#do(sell ? "Sealed sale in the hall" : "Sealed order in the hall", async () => {
      const { node, n } = await this.#pinned(), m0 = await this.#markets(node);
      const before = await node.state();
      await this.#requireAction(n, node, before, "hall", m0.hall.address, m0.hall, m0);
      const of = await this.#hall(m0), { open: every, start } = of.hall;
      await this.#mine();
      // The accounts of all goods are looked up whatever the order is: the look-ups come right before it, and would tell the node its side and its bundle.
      const goods = m0.hall.market.goods.map(g => g.asset);
      const salt = [...crypto.getRandomValues(new Uint8Array(24))].map(x => x.toString(16).padStart(2, "0")).join("");
      const window = (slot: bigint) => { const batch = (slot - BigInt(start)) / BigInt(every); return { batch, closes: (batch + 1n) * BigInt(every) + BigInt(start) }; };
      let called = -1n;
      for (const end = Date.now() + 180_000; ; await wait(150)) {
        if (Date.now() > end) throw new Error("No round took the order. Nothing was sent: try again, or send it unsealed.");
        const next = await failing(node.next());
        if (!("slot" in next)) continue;
        const w = window(BigInt(next.slot));
        if (BigInt(next.slot) + 1n !== w.closes) {
          if (called !== w.batch) { await node.market({ act: "call" }).then(() => { called = w.batch; }, () => undefined); }
          continue;
        }
        // Between two batches nobody can say what the next one follows.
        const k = await failing(node.slotKeys());
        if (!("lane_hex" in k) || BigInt(k.slot) + 1n !== window(BigInt(k.slot)).closes) continue;
        if (k.mode === "lattice_tibe" || !k.sealers || !k.columns) {
          throw new Error("Sealed hall baskets on Lattice TIBE networks use offline SSQTIBE1 order sealing (`sealTibe`) with 0 `.reg` columns.");
        }
        const [paid, nonces] = await Promise.all([this.#nonce("0"), Promise.all(goods.map(a => this.#nonce(a)))]), { batch } = window(BigInt(k.slot));
        const basket = { ...of, batch, limit, lots, sell, first, last, salt, fee: 0n, nonces: sell ? nonces.slice(first, last + 1) : [String(BigInt(paid) + 1n)], slot: String(k.slot) };
        if (k.hall_bytes == null || k.hall_bits == null) throw new Error("Missing sealed basket dimensions.");
        const quote = await node.feeQuote(k.hall_bytes, k.hall_bits, true);
        const { byte, bit, margin } = k.prices;
        if (BigInt(quote.batch) !== BigInt(next.seq) || byte !== quote.prices.byte || bit !== quote.prices.bit || margin !== quote.prices.margin) continue;
        const s = await this.wallet.approve({ sealedBasket: { basket, sealers: k.sealers, lane: k.lane_hex, anchor: k.anchor_hex, pair: k.pair, columns: k.columns.map(c => ({ member: c.member, key: c.key_hex, path: c.path_hex })),
          prices: { byte: String(byte), bit: String(bit), margin: String(margin) }, bits: String(k.hall_bits), maxFee: quote.max_fee,
          quote: { bytes: quote.bytes, traceBits: quote.trace_bits, fee: quote.fee, reserve: quote.void_reserve }, nonce: paid } }) as { lane: string; order: string; deposit: string };
        try { await node.submit({ kind: "submit_blind_order", lane_hex: s.lane, order_wire_hex: s.order }); } catch (e) {
          // Never silently re-seal after exclusion or a missed round: under single-use GGM tickets an excluded ticket stays sealed,
          // while a lane-bound blind order must not be re-submitted automatically without explicit user approval.
          if (e instanceof Unanswered) throw e;
          throw new Error("The sealed order was not admitted for that round and was not re-sealed automatically: " + (e as Error).message);
        }
        const { seq } = await this.#at(node, n, before.slot), there = await this.#appears(async () => {
          const h = (await node.markets())?.hall, is = (l: { deposit: string }[]) => l.some(d => d.deposit === s.deposit);
          return h && (is(h.waiting) || is(h.ended) || h.resolved.some(r => is(r.orders))) ? true : undefined;
        });
        if (!there) throw new Error("The order was opened, and the ledger did not run it: the account had changed. Its fee was paid.");
        return { seq, hall: { deposit: s.deposit, batch: String(batch), taken: false }, detail: `It was opened when batch ${batch} of the hall closed.` };
      }
    });
  }

  /** The orders of this wallet that the hall is done with. */
  async done(): Promise<Markets["hall"]["ended"]> {
    const { node, me } = await this.#pinned();
    return (await this.#markets(node)).hall.ended.filter(d => d.owner === me);
  }

  /** Take out what the wallet's orders of the hall came to: the goods, each into an account of its own, and the SOL. */
  collect(): Promise<Entry> {
    return this.#do("Taken out of the hall", async () => {
      const { node, n, me } = await this.#pinned(), of = await this.#hall(await this.#markets(node)), before = await node.state();
      let taken: string[] = [];
      const got = await this.#venue<{ takes: { asset: string; amount: string }[] }>(node, async () => {
        const mine = (await this.done()).slice(0, 16), sum = new Map<string, bigint>(), { slot } = await node.next();
        if (!mine.length) throw new Error("Nothing of yours is in the hall that is done.");
        for (const t of mine.flatMap(d => d.takes)) sum.set(t.asset, (sum.get(t.asset) ?? 0n) + BigInt(t.amount));
        taken = mine.map(d => d.deposit);
        const by = [...sum].sort((a, b) => BigInt(a[0]) < BigInt(b[0]) ? -1 : 1);
        const takes = await Promise.all(by.map(async ([asset, amount]) => ({ asset, amount: String(amount), deposits: mine.filter(d => d.takes.some(t => t.asset === asset)).map(d => d.deposit), nonce: await this.#nonce(asset) })));
        // Two for each asset: that it leaves the hall, and that the account takes it.
        const { signatures: s } = await this.wallet.approve({ collect: { ...of, takes, slot } }) as { signatures: string[] };
        return { act: "collect", signer_pubkey_hex: me, deposits: taken, takes: takes.map((t, i) => ({ asset: new U64(t.asset), leave_hex: s[2 * i], to_hex: s[2 * i + 1] })) };
      });
      for (const a of (await this.activity()).filter(a => a.hall && taken.includes(a.hall.deposit))) await this.#note(a.id, { hall: { ...a.hall!, taken: true } });
      const { seq } = await this.#at(node, n, before.slot), name = (a: string) => of.hall.goods.find(g => g.asset === a)?.name;
      return { seq, detail: got.takes.map(t => t.asset === "0" ? `${t.amount} lamports` : `${t.amount} of ${name(t.asset) ?? "asset " + t.asset}`).join(", ") + "." };
    });
  }

  // --- Claims ---

  /** A market of claims as a request names it, with everybody's notes, once the ledger's account at its address is under the key that these numbers make. */
  async #claims(node: Node, address: string, acts?: Network): Promise<Record<string, unknown>> {
    const markets = await this.#markets(node), m = markets.claims.find(c => c.of.address === address);
    if (!m) throw new Error("The node has no such market.");
    if (acts) await this.#requireAction(acts, node, await node.state(), "claims", address, m, markets);
    const { leaves, spent, records } = await node.marketQuote<Record<string, unknown>>({ venue: "claim_notes", address });
    const of = { ...m.of, leaves, spent, records }, there = await this.#account(address);
    this.#checkMarket(of, there);
    return of;
  }
  #checkMarket(terms: Markets["claims"][number]["of"], there: Shown | null) {
    // The account key depends on the terms alone. Leave the history for the wallet that reads it.
    const of = { ...terms, leaves: [], spent: [], records: [] };
    if (there?.under !== this.wallet.core.call<string>({ claimsKey: { of } })) throw new Error("The node tells of another market than the ledger has.");
  }

  /** Reuse the terms already on the page, verifying every account separately.
   * A market that has disappeared does not hide the other balances. */
  async claimsInMany(terms: Markets["claims"][number]["of"][]): Promise<PromiseSettledResult<Claim[]>[]> {
    const { node, n } = await this.#pinned();
    const rows = await node.standings(terms.map(t => t.address));
    return Promise.allSettled(terms.map(async (market, i) => {
      const row = rows[i];
      if (!row || row.address !== market.address) throw new Error("The node did not return this market.");
      this.#checkMarket(market, await this.#shown(n, market.address, row.account));
      const { leaves, spent, records } = row.notes;
      return this.wallet.claims({ ...market, leaves, spent, records });
    }));
  }
  /** What this wallet has in the market at `address`: its notes, each of one leg. */
  async claimsIn(address: string): Promise<Claim[]> {
    const { node } = await this.#pinned();
    return this.wallet.claims(await this.#claims(node, address));
  }
  /** An act on a market of claims: `ask` is what the wallet shows and proves, and `make` what the node is sent of its answer. `signs`: the public account signs for it, and not notes alone. */
  #onClaims(title: string, address: string, ask: (of: Record<string, unknown>, at: { nonce: string; slot: string }) => Promise<Record<string, unknown>>, make: (s: ClaimProofs, me: string) => Record<string, unknown>,
    detail: (told: { lamports?: string } | null) => string, signs: boolean, checkVenueProof = false): Promise<Entry> {
    return this.#do(title, async () => {
      const { node, n, me } = await this.#pinned(), before = await node.state();
      const told = await this.#venue<{ lamports?: string } | null>(node, async () => {
        const of = await this.#claims(node, address, checkVenueProof ? n : undefined), [nonce, { slot }] = await Promise.all([this.#nonce("0"), node.next()]);
        const req = await ask(of, { nonce, slot });
        const fromNote = (req.claimsSplit as { from?: { note?: { recordsWhole?: boolean } } } | undefined)?.from?.note
          ?? (req.claimsOrder as { from?: { note?: { recordsWhole?: boolean } } } | undefined)?.from?.note;
        const partial = of.recordsWhole === false || fromNote?.recordsWhole === false ? { recordsWhole: false } : undefined;
        const s = await this.#withNotes(partial, () => this.wallet.approve(req)) as unknown as ClaimProofs;
        return { act: "claims", of: { market: words(address), ...make(s, me) } };
      }, signs ? () => this.#nonce("0") : undefined);
      const { seq } = await this.#at(node, n, before.slot);
      return { seq, detail: detail(told) };
    });
  }
  /** Open a market of claims on the pool's price. Its first slot is `ahead` of the next batch, and `at` is told its address. Nobody signs for it, and it costs nothing. */
  openClaims(of: ClaimsToOpen, ahead: bigint, at: (address: string) => void): Promise<Entry> {
    return this.#do("Market opened", async () => {
      const { node, n } = await this.#pinned();
      // The node takes no act on a market there but a trade that its proof covers, and opening one is none.
      if (!this.#options.allowUnprovedVenues) throw new Error("This network settles by proofs, and they do not cover markets of claims yet, so none can be opened.");
      const before = await node.state();
      const { address_hex } = await this.#venue<{ address_hex: string }>(node, async () => {
        const from = BigInt((await node.next()).slot) + ahead, { every, count, asks } = of.watch;
        const watch = { from: new U64(from), every: new U64(every), count, ...asks };
        return { act: "claims", of: { do: "open", of: { ...of, q: new U64(of.q), watch, deadline: new U64(from + every * BigInt(count) + CLAIMS_WAIT) } } };
      });
      const { seq } = await this.#at(node, n, before.slot);
      at(address_hex);
      return { seq, detail: `"${of.name}" is open to everybody.` };
    });
  }
  /** Pay for sets of claims and have a note of each leg, or let the payment address in its place of `to` have it. `note`: a shielded note pays. */
  async claimSets(address: string, sets: bigint, to: (string | null)[], note = false): Promise<Entry> {
    if (!note) await this.#mine();
    const random = [...crypto.getRandomValues(new Uint8Array(32))].map(x => x.toString(16).padStart(2, "0")).join("");
    return this.#onClaims("Sets of claims", address, async (of, at) => {
      const { node, n } = await this.#pinned();
      return { claimsSplit: { of, sets, to, fee: FEE, random, from: note ? { note: (await this.#shielded(node, n)).of } : { account: at } } };
    }, (s, me) => ({ do: "split", of: [{ market: words(address), sets: new U64(sets), records: s.records.map(recorded), proof_hex: s.proofs?.[0], nonce: new U64(s.nonce) }], fee: new U64(FEE),
      payer: note ? { note: { spend_wire_hex: s.proofs?.[1], change: recorded(s.change) } } : { account: { signer_pubkey_hex: me, signature_hex: s.signatures[0] } } }),
    () => `${sets} of each leg. The ledger does not show whose they are.`, !note, true);
  }
  /** Give back as many of each leg, for what the sets cost. */
  claimBack(address: string, sets: bigint): Promise<Entry> {
    return this.#onClaims("Sets given back", address, async (of, at) => ({ claimsMerge: { of, sets, fee: FEE, at } }),
      (s, me) => ({ do: "merge", sets: new U64(sets), spends_hex: s.proofs, records: s.records.map(recorded), fee: new U64(FEE), to: { account: { signer_pubkey_hex: me, signature_hex: s.signatures[0] } } }),
      t => `${t?.lamports} lamports came back.`, true);
  }
  /** Redeem some of a leg for what it is paid at the market's number, or at none when nobody said one. */
  claimPaid(address: string, leg: number, amount: bigint, number: string | null): Promise<Entry> {
    return this.#onClaims("Claim redeemed", address, async (of, at) => ({ claimsRedeem: { of, leg, amount, number, fee: FEE, at } }),
      (s, me) => ({ do: "redeem", of: [{ market: words(address), notes: [{ leg, amount: new U64(amount), spend_hex: s.proofs?.[0] }], records: s.records.map(recorded) }], fee: new U64(FEE), to: { account: { signer_pubkey_hex: me, signature_hex: s.signatures[0] } } }),
      t => `${t?.lamports} lamports.`, true);
  }
  /** Pay some of a leg to somebody's payment address. */
  claimTo(address: string, leg: number, amount: bigint, to: string): Promise<Entry> {
    return this.#onClaims("Claim paid on", address, async of => ({ claimsPay: { of, leg, amount, to } }),
      s => ({ do: "pay", spend_hex: s.proofs?.[0], records: s.records.map(recorded) }), () => "Whoever has the address finds it. The ledger shows neither which leg it was nor how much.", false, true);
  }
  /** An order in the market's hall for the legs from `first` to `last`: `lots` of each at most, at `limit` of its levels for one of each together. `note`: a shielded note pays for a purchase. */
  async claimOrder(address: string, sell: boolean, [first, last]: [number, number], limit: bigint, lots: bigint, note = false): Promise<Entry> {
    if (!sell && !note) await this.#mine();
    const salt = [...crypto.getRandomValues(new Uint8Array(24))].map(x => x.toString(16).padStart(2, "0")).join("");
    let batch = 0n;
    return this.#onClaims(sell ? "Claims for sale" : "Order for claims", address, async (of, at) => {
      const { node, n } = await this.#pinned(), hall = of.hall as { start: string; open: string } | null;
      if (!hall) throw new Error("The legs of this market are not traded.");
      batch = (BigInt(at.slot) - BigInt(hall.start)) / BigInt(hall.open);
      return { claimsOrder: { of, sell, first, last, batch, limit, lots, salt, fee: sell ? 0n : FEE, from: sell ? null : note ? { note: (await this.#shielded(node, n)).of } : { account: at } } };
    }, (s, me) => ({ do: sell ? "offer" : "bid", batch: new U64(batch), limit: new U64(limit), lots: new U64(lots), basket: [first, last], salt_hex: salt, owner_hex: me,
      ...(sell ? { spends_hex: s.proofs, records: s.records.map(recorded) }
        : { fee: new U64(FEE), payer: note ? { note: { spend_wire_hex: s.proofs?.[0], change: recorded(s.change) } } : { account: { signer_pubkey_hex: me, signature_hex: s.signatures[0] } } }) }),
    () => `It is in batch ${batch} of this market's hall.`, !sell && !note, true);
  }
  /** Take out what an order of the hall came to: its lamports, and its legs as notes of this wallet. */
  claimTake(address: string, d: ClaimsEnded): Promise<Entry> {
    const random = [...crypto.getRandomValues(new Uint8Array(32))].map(x => x.toString(16).padStart(2, "0")).join(""), pays = BigInt(d.lamports), fee = pays > FEE ? FEE : 0n;
    // The legs are signed: of what the node says of each only these two.
    const legs = d.legs.map(({ leg, amount }) => ({ leg, amount }));
    return this.#onClaims("Claims taken out", address, async (of, at) => ({ claimsTake: { of, deposit: d.deposit, lamports: d.lamports, legs, fee, random, at } }),
      (s, me) => ({ do: "take", deposit_hex: d.deposit, records: s.records.map(recorded), proof_hex: s.proofs?.[0] ?? null, to: pays ? { account: { signer_pubkey_hex: me, signature_hex: s.signatures[1] } } : null,
        fee: new U64(fee), signature_hex: s.signatures[0] }), () => "The lamports are in your account, and the claims in notes that only this wallet reads.", !!pays);
  }

  /** Lamports of the public account to an address on L1, the wallet's own unless there is another. `through`: by Solana's queue, sealed, where the network's operators do not take it. Then `by`, or the
   * wallet's own address there, pays for the entries and lends their rent, and `told` hears how far it is. */
  withdraw(lamports: bigint, address?: string, through?: { by?: Payer; told?: (step: string) => void }): Promise<Entry> {
    return this.#do(through ? "Withdrawn through Solana’s queue" : "Sent to Solana", async id => {
      const { node, n, solana, me } = await this.#pinned(), to = address?.trim() ? address32(address) : me;
      await this.#opens(solana, lamports, to);
      const a = await this.#mine();
      const force = through && (async (message: Uint8Array) => {
        const at = await new CleanVault(this.wallet, n).force(message, through.by, through.told);
        await this.#note(id, { signature: at.signature });
        through.told?.("Posted on Solana. Waiting for its window to end");
      });
      return this.#leaves(id, node, n, to, lamports, () => this.#update(a, lamports, FEE, { leave: { to } }, undefined, undefined, undefined, undefined, force));
    });
  }

  /** Whether an action can go through Solana's queue: the network's vault takes entries, and names the members' keys that they are sealed to. */
  async forces(): Promise<boolean> {
    const { n, solana } = await this.#sides();
    if (!n.members?.length || (await this.#settled(n, solana)).data.length !== CLEAN_VAULT_BYTES) return false;
    const head = await new CleanVault(this.wallet, n).head();
    return !head.frozen && !/^0*$/.test(head.epochEncKeyHash);
  }

  // --- Names ---

  /** Who has `name`. `null`: nobody, as the directory shows. `undefined`: no name was ever registered here, as the node says. */
  async find(name: string): Promise<Found | null | undefined> {
    const { n, node } = await this.#sides(), found = await this.#names.find(name.includes("/") ? name : named(name), this.wallet.core, node, n);
    // What the user has seen of a name they saved is kept: an older state of it is not taken later.
    if (found?.petname && "pins" in this.#names) await this.#keep(this.#names.pins());
    return found;
  }

  // Only the standalone wallet manages the book here. The embedded wallet owns it in its naming worker.
  get #book(): Names {
    if (!("open" in this.#names)) throw new Error("Use the wallet’s contact list.");
    return this.#names;
  }
  /** Where that wallet keeps the book: its own store, which has records of any name. */
  get #contacts(): Store { return this.#lists as Store; }
  async #keep(b: Promise<{ pins: Pin[]; book: Book }>): Promise<Pin[]> {
    const { pins, book } = await b;
    await this.#contacts.set("people", book);
    return pins;
  }
  /** The people the user saved. This reads the book, and is called before any other look into it. */
  async people(): Promise<Pin[]> { return (await this.#book.open(await this.#contacts.get("people") as Book | undefined)).pins; }
  /** Save whoever was found last under what the user calls them. */
  save(petname: string, again = false): Promise<Pin[]> { return this.#keep(this.#book.pin(petname, again)); }
  forget(petname: string): Promise<Pin[]> { return this.#keep(this.#book.unpin(petname)); }

  // On restart a working entry is an interrupted submission. Check it once
  // on opening this wallet. The names page can request another read later.
  readonly #lookedForLease = new Set<string>();

  async #currentLease(n: Network, scope: string, route?: string): Promise<void> {
    const now = await this.#pinned();
    if (!sameDeployment(n, now.n) || (route !== undefined && route !== now.node.url) || scope !== await leaseScope(now.n, now.here, now.me))
      throw new Error("Return to the original wallet and network to check this registration.");
  }

  async #readLease(entry: Entry, retry: boolean): Promise<Partial<Entry>> {
    const { n, node, here, me } = await this.#pinned(), p = entry.lease!, name = entry.name!;
    // Keep only a signed header from this payment scan. Never reuse a lookup or its opening.
    let scanned: { seq: string; digest: string; header: string } | undefined;
    let seq = entry.seq, owner: ReturnType<typeof leaseOwner>, cursor = BigInt(p.cursor ?? p.from);
    for (let attempt = 0; attempt < (retry ? 3 : 1); attempt++) {
      if (attempt) await wait(500);
      await this.#currentLease(n, p.scope, node.url);
      try {
        const head = this.#checked(n, await node.state());
        if (!head || !/^[0-9a-f]{64}$/.test(head.digest) || BigInt(head.seq) < BigInt(p.from)) continue;
        if (!seq) {
          const end = BigInt(head.seq) + 1n, stop = end < cursor + 32n ? end : cursor + 32n;
          const at = await this.#having(node, n, new Set([p.tx]), cursor, stop, (batch, data, found, header) => {
            if (batch.seq === head.seq && batch.digest !== head.digest) throw new Error("The batch changed.");
            if (batch.seq === head.seq) scanned = { seq: batch.seq, digest: batch.digest, header };
            return found && paidLease(p, here, data, key => this.wallet.core.call<string>({ accountAt: { key } }));
          });
          if (at !== undefined) seq = String(at);
          else if (stop > cursor) cursor = stop;
          // No reason to ask the directory between pages of the same scan.
          if (!seq && stop < end) continue;
        }
        // Check the lookup's own opening and handle under the signed header.
        // The node's sequence label alone cannot date a directory snapshot.
        await this.#currentLease(n, p.scope, node.url);
        const found = await this.#names.find(name, this.wallet.core, node, n);
        const r = found?.receipt;
        // A genuine receipt from the payment batch can predate a transfer.
        // The directory may have advanced since state(), never gone back.
        if (!found || !r || !this.#names.check || BigInt(r.batch) < BigInt(head.seq) ||
            (seq && BigInt(r.batch) < BigInt(seq)) || BigInt(r.batch) + 1n < cursor) continue;
        let header: string, at = head;
        if (r.batch === head.seq && scanned?.seq === r.batch && scanned.digest === head.digest) {
          header = scanned.header;
        } else {
          const batch = await node.batch(BigInt(r.batch));
          if (r.batch !== head.seq) at = this.#batchHeader(n, batch);
          header = batch.header_hex;
        }
        const checked = await this.#names.check(header, r.bytes);
        if (at.seq !== r.batch || checked.batch !== at.seq || checked.instance !== n.instance || checked.header !== at.digest) break;
        // The private lookup and receipt check can span a transfer. Require a
        // fresh signed head, even if we already verified the payment batch.
        await this.#currentLease(n, p.scope, node.url);
        const latest = this.#checked(n, await node.state());
        if (!latest || latest.seq !== r.batch) continue;
        if (latest.digest !== at.digest) break;
        owner = leaseOwner(p, name, here, me, found, checked);
        break;
      } catch { /* A stale snapshot or unavailable batch leaves the signed receipt pending. */ }
    }
    await this.#currentLease(n, p.scope, node.url);
    const payment = seq ? { seq, moved: String(-BigInt(p.price)) } : {};
    if (owner === "ours" && seq) {
      await this.#remember(name, p.scope);
      return { status: "done", ...payment, detail: `Registered @${name}.` };
    }
    const record = owner === "another" ? `The directory shows another owner for @${name}.`
      : owner === "changed" ? `The record for @${name} differs from the one you signed.`
      : owner === "ours" ? `The directory shows @${name} belongs to this wallet.`
      : `The directory has not confirmed @${name} for this wallet.`;
    const paid = seq ? `Batch ${seq} includes your lease payment.` : "Your lease payment is unconfirmed.";
    return { status: "unconfirmed", ...payment, lease: { ...p, cursor: String(cursor), occupied: !!owner || !!p.occupied },
      detail: `${record} ${paid} Check the registration again without signing.` };
  }

  /** Read only. Never repeat the evaluation for signing, payment approval or submission. */
  async checkName(id: string): Promise<Entry> {
    const entry = (await this.activity()).find(x => x.id === id);
    if (!entry?.lease || entry.status !== "unconfirmed") throw new Error("No pending registration.");
    const next = await this.#readLease(entry, false);
    await this.#note(id, next);
    const saved = (await this.activity()).find(x => x.id === id)!;
    if (saved.seq) await saveLeasePacket(this.#lists, id).catch(() => {});
    return saved;
  }

  /** Only an explicit choice on the original network can use these same bytes. */
  async nameInbox(id: string): Promise<Upload> {
    const { n } = await this.#pinned(), entry = (await this.activity()).find(x => x.id === id);
    if (!entry?.lease || entry.status !== "unconfirmed" || entry.seq || entry.lease.occupied)
      throw new Error("Check the registration before using the inbox.");
    const op = await leasePacket(this.#lists, id);
    if (!op) throw new Error("No saved inbox packet.");
    await this.#currentLease(n, entry.lease.scope);
    return registrationUpload(op);
  }

  /** Register a name for the wallet's account, or change its record. The owner signs it with ML-DSA-44 inside `names-wasm`, and a global handle's lease is paid by the same transaction. */
  takeName(text: string, opts: TakeNameV2Options): Promise<Entry> {
    const parsed = namedV2(text, opts), name = parsed.name;
    return this.#do("Directory registration", async id => {
      const { node, n, here: address, me } = await this.#pinned(), scope = await leaseScope(n, address, me);
      const mode = opts.mode ?? "scoped_public";
      if (mode !== "scoped_secret") await this.#note(id, { name });
      const [info, s0, status] = await Promise.all([node.namesV2(), node.state(), node.status().catch(() => undefined)]);
      const ready = registrationReadiness(snapshotMethod(n, status, s0), s0, info);
      if (!info.v2) throw new Error("This network has no directory v2 setup.");
      if (!this.#checked(n, s0) || ready !== "available")
        throw new Error("Refusing to submit to directoryV2 without a current proof for this account.");
      const recordSeq = opts.recordSeq !== undefined ? BigInt(opts.recordSeq) : 1n;
      if (recordSeq < 1n) throw new Error("Directory v2 record sequence must be at least 1.");
      const global = mode === "global_handle" && recordSeq === 1n;
      const evaluation = opts.evaluation && parsed.origin && !opts.evaluation.origin ? { ...opts.evaluation, origin: parsed.origin } : opts.evaluation;
      if (global && (await this.activity()).some(a => a.name === name && a.lease?.scope === scope &&
          (a.status === "unconfirmed" || a.status === "working")))
        throw new Error("Check the saved registration for this name before approving another payment.");
      if (global && !evaluation) throw new Error("Global handles require a blind committee evaluation.");
      if (evaluation && (opts.nameKey || opts.encKey || !["global_handle", "web_attested"].includes(mode) ||
          evaluation.committee !== info.v2.toprfKeyCommit || !this.wallet.approveEvaluatedName))
        throw new Error("This wallet or committee cannot perform the requested evaluation.");
      if (mode !== "web_attested" && opts.proveWeb) throw new Error("Only web profiles require a transcript.");
      const parseLease = (terms: NodeNamesV2["lease"]) => {
        if (!terms || [terms.lamports, terms.slots].some(v => typeof v === "number" && !Number.isSafeInteger(v)) ||
            !Array.isArray(terms.treasury) || terms.treasury.length !== 32 ||
            terms.treasury.some(x => !Number.isInteger(Number(x)) || Number(x) < 0 || Number(x) > 255))
          throw new Error("Directory fee, treasury or duration differs from the approved lease.");
        const treasury = hex(Uint8Array.from(terms.treasury.map(Number)));
        const lamports = BigInt(String(terms.lamports)), slots = BigInt(String(terms.slots));
        if (lamports <= 0n || lamports >= (1n << 62n) || slots <= 0n || treasury === "00".repeat(32))
          throw new Error("Directory fee, treasury or duration differs from the approved lease.");
        return { treasury, lamports, slots };
      };
      const checkQuote = async () => {
        if (!evaluation || !("automatic" in evaluation)) return undefined;
        const q = await this.wallet.directoryQuote?.();
        if (!q || q.committee !== evaluation.committee)
          throw new Error("The certified directory terms changed. Review the lease again.");
        return q;
      };
      const quote = await checkQuote();
      const directLease = global ? parseLease(info.v2.lease) : undefined;
      if (directLease && quote && (directLease.treasury !== quote.treasury || directLease.lamports !== BigInt(quote.lamports) || directLease.slots !== BigInt(quote.slots)))
        throw new Error("The certified directory terms changed. Review the lease again.");
      const now = BigInt(quote?.slot ?? s0.slot);
      const expiry = opts.expiry !== undefined ? BigInt(opts.expiry) : now + (directLease?.slots ?? 10_000n);
      const validateLease = (terms: NodeNamesV2["lease"], slot: bigint) => {
        const expected = directLease;
        if (!expected) return;
        const parsedTerms = parseLease(terms);
        if (parsedTerms.treasury !== expected.treasury || parsedTerms.lamports !== expected.lamports ||
            parsedTerms.slots !== expected.slots || expiry <= slot || expiry - slot > expected.slots)
          throw new Error("Directory fee, treasury or duration differs from the approved lease.");
      };
      validateLease(info.v2.lease, now);
      if (directLease) {
        const account = await this.#mine();
        if (BigInt(account.lamports) < directLease.lamports)
          throw new Error(`Your Solana² account needs at least ${directLease.lamports} lamports to pay the directory lease.`);
      }
      const meta: Record<string, unknown> = {
        slot: String(opts.slot ?? quote?.nextSlot ?? info.v2.nextSlot),
        expiry: String(expiry),
        recordSeq: String(recordSeq),
        ...(info.v2.toprfKeyCommit ? { toprfKeyCommit: info.v2.toprfKeyCommit } : {}),
        ...(opts.poolHome ? { poolHome: opts.poolHome } : s0.of ? { poolHome: s0.of.account } : {}),
        ...(opts.mode ? { mode: opts.mode } : {}),
        ...(opts.salt ? { salt: opts.salt } : {}),
        ...(opts.nameKey ? { nameKey: opts.nameKey } : {}),
        ...(opts.encKey ? { encKey: opts.encKey } : {}),
        ...(opts.slots ? { slots: opts.slots } : {}),
      };
      const request = { name: { name, account: address, replaces: recordSeq > 1n ? String(recordSeq - 1n) : null,
        ...(parsed.origin ? { origin: parsed.origin } : {}), v2: meta } };
      if (!sameDeployment(n, await this.wallet.network())) throw new Error("Network changed during registration.");
      const approved = evaluation ? await this.wallet.approveEvaluatedName!(request, evaluation) : await this.wallet.approve(request);
      const signed = approved.v2 as { record: string; signature: string; principalPin: string; nameKey: string;
        attestation?: string | null; statement?: string | null;
        webChallenge?: string | null; webTag?: string | null } | undefined;
      if (!signed?.record || !signed?.signature) throw new Error("Directory v2 owner signing produced no record.");
      if (directLease) {
        if (!signed.attestation || !/^[0-9a-f]+$/.test(signed.attestation)) throw new Error("The global handle attestation is missing.");
        if (!signed.statement || !/^[0-9a-f]{100}$/.test(signed.statement)) throw new Error("The directory statement for lease payment is missing.");
        if (!/^[0-9a-f]{64}$/.test(signed.principalPin) || !/^[0-9a-f]{100}$/.test(signed.nameKey))
          throw new Error("The signed directory identity is missing.");
        await this.#currentLease(n, scope);
        const paySaltSeed = hex(crypto.getRandomValues(new Uint8Array(32)));
        const a = await this.#mine();
        if (BigInt(a.lamports) < directLease.lamports)
          throw new Error(`Your Solana² account needs at least ${directLease.lamports} lamports to pay the directory lease.`);
        await this.#currentLease(n, scope);
        const paid = await this.wallet.approve({
          update: {
            nonce: a.nonce, commitment: a.commitment, key: a.under, choice: "0",
            lamports: directLease.lamports, fee: 0n, maxFee: 0n,
            what: { directoryLease: { directory: info.key_hex, treasury: directLease.treasury, statement: signed.statement } },
            until: 0n, salt: paySaltSeed,
          },
        }) as { auth: string[]; change: Change | null; from: string; until: string; tx: string; uses?: { account: string; nonce: string }[] };
        const use = paid?.uses?.at(-1), key = paid?.change?.next ?? a.under;
        if (!paid?.auth?.[0] || paid.from !== address || !paid.until || !/^[0-9a-f]{64}$/.test(paid.tx) ||
            use?.account !== address || !key || !/^\d+$/.test(use.nonce))
          throw new Error("The wallet did not sign the directory lease payment.");
        const lease_payment: LeasePayment = {
          payer: paid.from, pay_salt_seed: paySaltSeed, auth: paid.auth,
          ...(paid.change ? { change: { next: paid.change.next, auth: paid.change.auth } } : {}),
          until: new U64(paid.until),
        };
        const op: NameV2Op = { op: "register", record: signed.record, signature: signed.signature, attestation: signed.attestation, lease_payment };
        const prior = this.#checked(n, await node.state());
        if (!prior) throw new Error("Wait for a checked batch before registering.");
        const lease: Lease = { scope, principalPin: signed.principalPin, nameKey: signed.nameKey, expiry: String(expiry),
          directory: info.key_hex, treasury: directLease.treasury, price: String(directLease.lamports),
          tx: paid.tx, nonce: use.nonce, key, until: paid.until, from: String(BigInt(prior.seq) + 1n) };
        await this.#currentLease(n, scope);
        const operation = actionJson(op);
        await saveLeasePacket(this.#lists, id, operation);
        let entry: Entry | undefined;
        try {
          await this.#note(id, { lease });
          const saved = (await this.activity()).find(x => x.id === id);
          if (!saved || saved.name !== name || JSON.stringify(saved.lease) !== JSON.stringify(lease))
            throw new Error("Could not save the signed lease receipt. Nothing was sent.");
          await this.#currentLease(n, scope);
          entry = saved;
          // A reply is a hint only. Never repeat even a key rollover after an unanswered write.
          await node.submitNameV2(op);
        } catch (error) {
          if (!entry || !untaken(error)) {
            await saveLeasePacket(this.#lists, id).catch(() => {});
            if (!entry) throw error;
            throw new Error(/KeyTaken/.test(said(error)) ? `The node refused @${name} (KeyTaken).` : "The node refused this registration.");
          }
        }
        this.#lookedForLease.add(id);
        try {
          const result = await this.#readLease(entry, true);
          await this.#note(id, result);
          if (result.seq) await saveLeasePacket(this.#lists, id).catch(() => {});
          else if (!result.lease?.occupied && opts.offerInbox) opts.offerInbox(await this.nameInbox(id));
          return result;
        } catch {
          return { status: "unconfirmed", detail: "Check this registration in the original wallet and network. No new payment is needed to check." };
        }
      }
      let attestation = opts.proof ?? null;
      if (mode === "web_attested" && opts.proveWeb) {
        if (!signed.webChallenge) throw new Error("The sealed profile has no challenge.");
        attestation = await opts.proveWeb(signed.webChallenge, signed.record, signed.webTag ?? undefined);
      }
      if (mode === "web_attested" && !attestation) throw new Error("A verified web transcript is required.");
      if (mode === "scoped_public" || mode === "scoped_secret") {
        if (attestation !== null) throw new Error("A scoped name uses only the wallet’s own proof.");
      }
      const op: NameV2Op = { op: "register", record: signed.record, signature: signed.signature, attestation };
      let seq: number;
      try { ({ seq } = await node.submitNameV2(op)); }
      catch (error) {
        if (recordSeq === 1n && untaken(error)) opts.offerInbox?.(registrationUpload(actionJson(op)));
        throw error;
      }
      await this.#until(node, n, BigInt(seq));
      // Its owner finds it again by the whole path, which is what they give to whoever is to mount it.
      if (mode === "scoped_public") await this.#remember(signed.principalPin + "/" + name);
      // Scoped rows are not bare handles. A batch receipt alone also
      // does not establish that its directory contains this row.
      return { seq: String(seq), detail: mode === "scoped_public"
        ? `Submitted @${signed.principalPin}/${name} to the directory.` : "Submitted a directory record." };
    });
  }

  async #remember(name: string, scope?: string): Promise<void> {
    const saved = (await this.#lists.get("names") ?? []) as Remembered[];
    if (saved.some(x => typeof x === "string" ? x === name : x.name === name && x.scope === scope)) return;
    await this.#lists.set("names", [...saved, scope ? { name, scope } : name]);
  }

  /** Hand in what is for no batch in particular, until one has room for it. What may have run is not handed in again. */
  async #handIn(node: Node, action: Record<string, unknown>): Promise<{ seq: number }> {
    for (let tries = 1; ; tries++) {
      try { return await node.submit(action); } catch (e) { if (tries === 8 || !(full(e) || e instanceof NotTaken)) throw e; await wait(2_000); }
    }
  }

  /** Pay whoever has a name, who was looked up and shown to the user as `to`, a private note at the address in their record. It is theirs when its batch settles, and they find it among their
   *  notes. Who paid whom and how much, nobody else sees. What the private balance lacks is moved there from the public account first, and everybody sees that amount go in. */
  pay(to: Found, lamports: bigint): Promise<Entry> {
    return this.#do(`Sent to @${to.name}`, async id => {
      if (lamports <= 0n) throw new Error("Enter an amount.");
      // As they are now: the user may have looked some time ago.
      const now = await this.find(to.name);
      if (!now || now.owner !== to.owner || now.payment !== to.payment || !now.payment) throw new Error(`@${to.name} has changed since you looked. Look again before you pay.`);
      if (now.warning) throw new Error(now.warning);
      const payment = now.payment;
      await this.#note(id, { name: to.name, owner: to.owner });
      const { node, n } = await this.#pinned();
      const has = async (s: NodeState & { of: NonNullable<NodeState["of"]> }) =>
        (await this.#withNotes(s.of, () => this.wallet.holdings(s.of))).filter(h => !h.spent && h.asset === "0").reduce((sum, h) => sum + BigInt(h.amount), 0n);
      let s = await this.#shielded(node, n);
      const lacks = lamports - await has(s);
      if (lacks > 0n) {
        await this.#note(id, { detail: "Moving SOL into your private balance first…" });
        await this.#update(await this.#mine(), lacks, FEE, { shield: { account: s.of.account } });
        await this.#appears(async () => { s = await this.#shielded(node, n); return await has(s) >= lamports ? true : null; });
      }
      const { p } = await this.#outOfNotes(id, node, n, s, lamports, (of, avoid) => ({ shieldedPay: { of, to: payment, name: to.name, lamports, avoid } }));
      await node.desk("/renew", { spend: p.spend, kept: p.payout, rest: p.change });
      const after = await this.#afterRenew(node, n, p.nullifier as string, (p.payout as { commitment: string }).commitment);
      return { seq: this.#checked(n, after)!.seq, ...(lacks > 0n ? { moved: String(-(lacks + FEE)) } : {}), detail: "A private payment. Only the two of you can read it." };
    });
  }

  // --- The studio's pieces ---

  /** Every piece, with what the wallet has of its own. `mine` false asks no wallet. */
  async pieces(studio: Pieces, mine = true): Promise<Held[]> {
    const { n, node } = await this.#sides(), all = await studio.all(this.wallet.core, node, n);
    const own = mine && all.length ? await this.wallet.pieces(all.map(p => ({ number: String(p.number), record: p.record, envelope: p.envelope }))) : [];
    return all.map(p => ({ ...p, mine: own.find(m => m.number === String(p.number)) ?? null }));
  }

  /** Prove the piece of `secret` on this device and mint it: to a new address of the wallet, or to `to`. The node gets the proof and the picture, encrypted unless `shown`. */
  mint(studio: Pieces, secret: Secret, shown: boolean, to: string | undefined, told: (p: Proved<{ process: string; proofBytes: number }>) => void): Promise<Entry> {
    return this.#do("Minted a piece", async () => {
      const { node, n } = await this.#pinned(), { process } = await studio.draw(secret);
      if ((await this.pieces(studio, false)).some(p => p.process === process)) throw new Error("This seed with these settings has a piece already. Draw another picture.");
      const made = await studio.mint(secret, shown, to ?? await this.wallet.receive(crypto.getRandomValues(new BigUint64Array(1))[0]!), await studio.at(node, n));
      told(made);
      let given = made.blob, wordProof: string | undefined;
      if (given.length >= 12 && new TextDecoder().decode(given.subarray(0, 8)) === "SSQMVW01") {
        const givenLen = new DataView(given.buffer, given.byteOffset + 8, 4).getUint32(0, true);
        if (givenLen === 0 || 12 + givenLen >= given.length) throw new Error("Incomplete piece mint proof.");
        wordProof = hex(given.subarray(12 + givenLen));
        given = given.subarray(12, 12 + givenLen);
      }
      const seq = await this.#placed(node, n, studio, given, all => all.some(p => p.process === made.ok.process), wordProof);
      return { ...(seq === undefined ? {} : { seq }), detail: "Proved on this device." };
    });
  }

  /** Hand in a mint or a move until a batch has it, which `there` tells by the pieces. One that was handed in twice, for want of an answer, is refused the second time. */
  async #placed(node: Node, n: Network, studio: Pieces, given: Uint8Array, there: (all: readonly Held[]) => boolean, wordProof?: string): Promise<string | undefined> {
    if (!wordProof) throw new Error("The Studio proof is missing. Please try again.");
    let seq: number | undefined;
    try {
      ({ seq } = await this.#handIn(node, { kind: "piece", given_hex: hex(given), word_proof_hex: wordProof }));
      await this.#until(node, n, BigInt(seq));
    } catch (e) { if (!there(await this.pieces(studio, false).catch(() => []))) throw e; }
    if (!there(await this.pieces(studio, false))) throw new Error("The batch went without the piece. Try again.");
    return seq === undefined ? undefined : String(seq);
  }

  /** Give a piece to the holder of the payment address `to`. */
  handOn(studio: Pieces, p: Held, to: string, whom: string): Promise<Entry> {
    return this.#do(`Gave piece ${p.number} to ${whom}`, async () => {
      const { node, n } = await this.#pinned(), { level } = await studio.at(node, n);
      const { spend, wordProof } = await this.wallet.approve({ piece: { piece: { number: String(p.number), record: p.record, envelope: p.envelope }, to, level: String(level) } });
      const seq = await this.#placed(node, n, studio, unhex(String(spend)), all => all.some(q => q.number === p.number && q.moves === p.moves + 1), typeof wordProof === "string" ? wordProof : undefined);
      return { ...(seq === undefined ? {} : { seq }), detail: "" };
    });
  }

  // --- Claims on L1 ---

  /** The numbers of the exits of `b` that pay `to`. */
  async #paying(b: NodeBatch, to: string, token?: TokenExit): Promise<number[]> {
    // An exit of tokens is no lamports to anybody.
    const paying = this.wallet.core.call<number[]>({ exits: { pins: await this.wallet.pins(), of: this.#exits(b), to } });
    // The same WASM call verified the whole exit list against the pinned header.
    if (token) return b.exits.flatMap((x, i) => x.recipient_hex === to && x.kind === 5 + token.decimals * 256 &&
      x.what_hex === token.mint && x.tokens === token.amount ? [i] : []);
    return paying.filter(i => b.exits[i]!.tokens == null);
  }
  #exits(b: NodeBatch) { return { header: b.header_hex, exits: b.exits.map(x => ({ to: x.recipient_hex, lamports: x.tokens ?? x.lamports, kind: String(x.kind), data: x.what_hex })) }; }

  /** The records at batch `seq` and at those before it, `count` in all and the nearest first, of the node's answer that names no batch. `undefined` where the wallet asks Solana itself, or the batch is
   *  no relays are configured. Older positions need another authenticated window. */
  async #records(n: Network, node: Node, seq: bigint, count: number): Promise<(Uint8Array | undefined)[] | undefined> {
    if (!await behindRelays(node.url)) return undefined;
    const s = await verifiedWindow(this.wallet, n, node), first = seq >= BigInt(count) ? seq - BigInt(count) + 1n : 0n;
    if (first < BigInt(s.from) || seq >= BigInt(s.settled)) throw new Error("Batch outside the verified L1 window.");
    const at = new Map(s.records.map(r => [String(BigInt(r.seq)), unhex(r.data_hex)]));
    return Array.from({ length: Number(seq - first) + 1 }, (_, i) => at.get(String(seq - BigInt(i))));
  }

  /** The batches that Solana settled at once with that of an exit, the record of what they pay, and whether the exit is claimed. The record is at the first of them and is closed when all is paid, so where
   *  the nearest one there is has other batches, or there is none, the exit is. */
  async #claim(a: Entry): Promise<{ of: unknown[]; record: Uint8Array; claimed: boolean }> {
    const { n, node, solana } = await this.#pinned(), pins = await this.wallet.pins(), seq = BigInt(a.seq!);
    const { records } = this.wallet.core.call<{ records: string[] }>({ places: { pins, seq: a.seq } });
    const there = await this.#records(n, node, seq, records.length) ?? (await solana.accounts(records)).map(r => r?.data);
    const back = there.findIndex(r => r !== undefined), of: unknown[] = [], record = there[back] ?? new Uint8Array();
    if (back < 0) return { of, record, claimed: true };
    for (let n = seq - BigInt(back); of.length < records.length; n++) {
      of.push(this.#exits(await node.batch(n)));
      if (this.wallet.core.call<boolean>({ whole: { of: { of } } }, record)) return { of, record, claimed: n < seq || this.wallet.core.call<boolean>({ claimed: { pins, of: { of }, seq: a.seq, index: a.exit!.index } }, record) };
    }
    throw new Error("The node has other batches than Solana settled.");
  }

  /** Have L1 pay an exit to the address that it names. Whoever asks, `by` or the wallet, pays the fee of a transaction and gets nothing by it. */
  claim(id: string, by?: Payer): Promise<Entry> {
    return this.#do("Paid out on Solana", async () => {
      const a = (await this.activity()).find(e => e.id === id), { n, solana, me, node } = await this.#pinned();
      if (!a?.exit || a.seq === undefined) throw new Error("There is no such exit.");
      const vault = await this.#settled(n, solana);
      const clean = vault.data.length === CLEAN_VAULT_BYTES;
      if (!(clean && a.exit.token) && BigInt(vault.settled) <= BigInt(a.seq)) throw new Error("Its batch is not settled on Solana yet.");
      if (clean) {
        const client = new CleanVault(this.wallet, n), seq = BigInt(a.seq), x = a.exit;
        if (x.claimed) return { seq: a.seq, detail: "It was paid already." };
        const token = x.token;
        const payout = token ? await client.tokenPayout(node, seq, x.index, token.mint) : undefined;
        if (token && !payout) throw new Unconfirmed("No unique token payout is visible in the Solana vault yet.");
        if (payout && (payout.proof.recipient !== x.to || payout.proof.amount !== BigInt(token!.amount))) throw new Error("The exit has changed.");
        if (!(payout?.claimed ?? await client.claimed(seq, x.index))) {
          const proof = payout?.proof ?? valueExitProof(n.vault, seq, (await node.batch(seq)).exits, x.index);
          if (proof.recipient !== x.to || proof.amount !== BigInt(token?.amount ?? x.lamports)) throw new Error("The exit has changed.");
          const signature = await client.claimExit(proof, undefined, by);
          await this.#note(id, { exit: { ...x, claimed: true } });
          return { seq: a.seq, signature, detail: token ? token.amount + " base units arrived on Solana." : x.lamports + " lamports arrived at the address on Solana." };
        }
        await this.#note(id, { exit: { ...x, claimed: true } });
        return { seq: a.seq, detail: "It was paid already." };
      }
      if (a.exit.token) throw new Error("SPL withdrawals require a proof vault.");
      const { of, record, claimed } = await this.#claim(a);
      if (!claimed) {
        const [has, least] = await Promise.all([solana.balance(base58(a.exit.to)), solana.rent(0)]);
        if (has + BigInt(a.exit.lamports) < least) throw new Error(`Solana opens an address with ${least} lamports or more, and this one has ${has}. Send some to it, and then have the ${a.exit.lamports} paid out: they wait for it.`);
        const blockhash = address32(await solana.blockhash()), payer = by ?? this.#self(me);
        const signature = await this.#sendL1(solana, this.wallet.core.call<string>({ claim: { pins: await this.wallet.pins(), me: payer.publicKey, claim: { of: { of }, seq: a.seq, index: a.exit.index, blockhash } } }, record), payer);
        await this.#note(id, { exit: { ...a.exit, claimed: true } });
        return { seq: a.seq, signature, detail: `${a.exit.lamports} lamports arrived at the address on Solana.` };
      }
      await this.#note(id, { exit: { ...a.exit, claimed: true } });
      return { seq: a.seq, detail: "It was paid already." };
    });
  }
}

/** Options for registering or updating a directory v2 living record. */
export type TakeNameV2Options = {
  /** Use independently pinned parameters, a rate ticket and the blind seat transport. */
  evaluation?: BlindEvaluation;
  /** Explicit fee approval for initial global registration. Save the public
   * packets before posting so an interrupted upload can be reconciled. */
  /** The signed operation did not get an answer: it can go in by Solana's inbox. */
  offerInbox?(upload: Upload): void;
  /** Evidence for a non-scoped registration. Scoped records carry their own opening. */
  proof?: string;
  /** Publish this challenge on the profile and prove the resulting HTTPS GET. */
  proveWeb?: (challenge: string, record: string, webTag?: string) => Promise<string>;
  /** Override target slot index (defaults to `GET /names/v2`'s `v2.nextSlot`). */
  slot?: bigint | string;
  /** Expiry defaults to the approved lease term, otherwise 10,000 slots. */
  expiry?: bigint | string;
  /** Record sequence (`1` for initial registration, `> 1` for ML-DSA-44 owner update). */
  recordSeq?: bigint | string;
  mode?: "scoped_public" | "scoped_secret" | "global_handle" | "web_attested";
  salt?: string;
  nameKey?: string;
  encKey?: string;
  poolHome?: string;
  /** What the record has beside what the wallet writes itself: the names under it, an agent, custody. An update that leaves one out takes it out. */
  slots?: Written[];
};

/** Slots after its last one in which a market can still be settled, before each leg is paid an even part. */
const CLAIMS_WAIT = 2_000n;
/** A market of claims that somebody opens (`ClaimsConfig` of the node). */
export type ClaimsToOpen = { name: string; reads: "tokens_for_sol" | "lamports_for_token"; legs: string[]; q: bigint;
  shape: { kind: "ranges"; cuts: U64[] } | { kind: "loan"; unit: U64; owed: U64[] };
  watch: { every: bigint; count: number; asks: { of: "last" | "mean" } | { of: "touches"; up: boolean; level: U64 } } };
/** What the wallet answers to an act on such a market: the records of what it makes, and the proofs in the order that the act has them. */
type ClaimProofs = { records: unknown[]; nonce: string; signatures: string[]; change: unknown; proofs?: string[] };
/** A note's record as the node's own actions have it. */
const recorded = (r: unknown) => { const x = r as { commitment: string; ciphertext: string; body: string } | null | undefined; return x ? { commitment_hex: x.commitment, leaf_index: 0, ciphertext_hex: x.ciphertext, body_hex: x.body } : null; };

const refundNote = (o: Outbound) => ({ asset: new U64(0n), amount: new U64(o.back), owner_hex: o.owner, salt_hex: o.noteSalt });
const u32 = (n: number) => { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, n, true); return hex(b); };
const part = (h: string) => u32(h.length / 2) + h, nodesOf = (l: readonly string[]) => u32(l.length) + l.map(part).join("");
/** `reverse_order::Move::Unpaid` as `ReverseLeg::to_bytes` writes it after the terms. */
export const unpaidMove = (u: Unpaid): string => "02" + part(u.header) + nodesOf(u.account) + nodesOf(u.storage);
/** The request by which a solver, or anybody who runs `crosschain-solver`, pays an order, and the one by which they send its lamports back to this wallet's note. Neither opens anything else. */
export const deliverRequest = (o: Outbound) => actionJson({ kind: "deliver", terms_hex: o.terms });
export const refundRequest = (o: Outbound) => actionJson({ kind: "refund", terms_hex: o.terms, note: refundNote(o), record: recorded(o.record) });

/** Check on this device that a batch of the hall was cleared as the node says: no other fills are worth more, and no lower prices clear. */
export const checkResult = (run: Prove, goods: number, r: HallResult): Promise<{ primal: string; dual: string; gains: string[]; back: string[][] }> =>
  interchain(run, { verifyClearing: { of: { goods, prices: r.prices, least: r.least.map(([kind, at]) => ({ kind, at })),
    orders: r.orders.map(({ sell, basket: [first, last], limit, lots, fill }) => ({ sell, first, last, limit, lots, fill })) } } }, new Uint8Array());
