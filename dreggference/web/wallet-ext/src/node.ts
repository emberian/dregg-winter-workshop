// SPDX-License-Identifier: AGPL-3.0-or-later
// A node of a SolanaSquared network, and a Solana RPC, over HTTP. What they answer is data: what it is worth is for `ledger.ts` to
// find out with the wallet's module. A node that is reached through relays (`solana-squared onion-gateway`) has the gateway's URL here.
import type { NodeDesk, NodeTree } from "./credentials.ts";
import { lightPackage, type Published } from "./tape.ts";
import { readState } from "./record-history.ts";
import { concat, encode, hex, unhex } from "./wire.ts";

/** For how many slots after the next one a one-time key signs. A batch is a slot. Whichever batch up to the last of them takes the action, one key signed it once: so what waited at the
 *  door, or missed its batch, is sent again as it is (`GOOD_FOR` in the node's journey.rs). */
export const SIGNED_FOR = 64n;
/** The same of what goes through Solana's queue: a window that comes, one that ends, Solana's finality, and the members' keys. */
export const FORCED_FOR = 2_000n;
/** How long a node may take: an action is answered when its batch is certified. */
const LOOK = 20_000, ACT = 300_000;

/** A page's or a person's base URL: https, or this machine. */
export function baseUrl(text: unknown, what: string): string {
  const u = typeof text === "string" && URL.canParse(text.trim()) ? new URL(text.trim()) : undefined;
  if (!u || u.username || u.password || !(u.protocol === "https:" || (u.protocol === "http:" && ["localhost", "127.0.0.1", "[::1]"].includes(u.hostname)))) throw new Error("The " + what + " is not an https URL.");
  return u.href.replace(/\/+$/, "");
}

/** What a node's answer begins with when it cannot say that the action came to nothing (`MAY_HAVE_RUN` in the node's sequencer.rs): another node may have it, or a batch that this one did not see. */
const MAY_HAVE_RUN = "it may have run";

/** Something that says nothing of the request itself: it was let through by nobody, or nobody knows what became of it. */
export class Unanswered extends Error {}

/** What is sent was turned away before the node saw it: whoever serves the node takes no more from this address for now. The same bytes may be sent again. */
export class NotTaken extends Error {}

/** A write for which the node cannot rule out execution. Preserve the
 * distinction across extension boundaries that carry only error text. */
export class Unconfirmed extends Unanswered {
  constructor(why: string) { super("Submission unconfirmed. Check the account or batch history before trying again. " + why); }
}
export function unconfirmed(e: unknown): boolean {
  return e instanceof Unconfirmed || (e instanceof Error && /^(Submission unconfirmed\.|(?:The node: )?it may have run\b)/i.test(e.message));
}
export class RetryTicket extends Error {}
function refusal(why: string): Error {
  if (why.includes("Nothing in it ran") && why.endsWith("seal it to another ticket") ||
      why.includes("It is in no batch: send it again"))
    return new RetryTicket("This ticket did not run. Review and submit again to request a fresh ticket.");
  if (why.endsWith("seal it to another ticket")) return new Unconfirmed("If the request did not run, review and submit again to seal it to a fresh ticket.");
  if (why.endsWith("send it again")) return new Error("The node could not include this request. Review it and try again.");
  return new Error("The node: " + why);
}

/** What a node says of the ledger while it has not yet taken in the batch that L1 has just settled (`core.rs`, `lacks_state`). A moment later it answers. */
const NOT_YET = /the state of this ledger yet: ask again$/;

type SwapRoute = { path: "/swap" | "/swap/keeper"; vault: string | undefined };

function hasNoTradeFlag(value: unknown): boolean {
  return !!value && typeof value === "object" && ("rolledBack" in value || "withdrawn" in value);
}

// A transport success without a complete order result leaves the packet live.
export function swapResult(value: unknown): boolean {
  if (!value || typeof value !== "object" || Array.isArray(value)) return false;
  const r = value as Record<string, unknown>;
  if (["pending", "error", "taken", "receipt"].some(k => k in r)) return false;
  const commitment = (v: unknown) => typeof v === "string" && /^[0-9a-f]{64}$/.test(v);
  // Both flags are terminal reports about the order. Neither can
  // accompany a resting order, a payment or the other flag.
  if (hasNoTradeFlag(r)) return r.waits === false && r.met === false && Object.keys(r).length === 3 &&
    (r.rolledBack === true || r.withdrawn === true);
  if ("waits" in r) return !("money" in r || "goods" in r || "pendingSelfSettle" in r) &&
    (r.waits === true && (r.met === undefined || r.met === false) || r.waits === false && r.met === false);
  if ("pendingSelfSettle" in r) return r.pendingSelfSettle === true && !("money" in r || "goods" in r) &&
    (r.escrowCm === undefined || commitment(r.escrowCm));
  return commitment(r.money) && commitment(r.goods) && r.money !== r.goods;
}

/** Match the producer's SSQSWAP1 framing locally. The wallet never
 * transmits a receipt, even when a gateway has lost its reply. */
async function checkSwapReply(route: SwapRoute, body: string, status: number, v: Record<string, unknown>) {
  if ((status >= 200 && status < 300 && status !== 200) || "pending" in v)
    throw new Unanswered("The order has no confirmed reply yet.");
  if (status === 200 && ("error" in v || !swapResult(v.ok)))
    throw new Unanswered("The node did not return a complete order result.");
  // Older nodes returned an unwrapped result. Withdrawal and rollback
  // arrived after receipt binding and cannot use that fallback.
  if (!("receipt" in v || "state" in v || "seq" in v) && !hasNoTradeFlag(v.ok)) return;
  const included = status === 200 && v.state === "included" &&
    typeof v.seq === "string" && /^(0|[1-9][0-9]{0,19})$/.test(v.seq) && BigInt(v.seq) < (1n << 64n);
  const rejected = status === 400 && v.state === "rejected" && typeof v.error === "string" && !("ok" in v);
  const mismatch = new Unanswered("The receipt does not match the submitted order.");
  if ((!included && !rejected) || !route.vault || !/^[0-9a-f]{64}$/.test(route.vault)) throw mismatch;
  const enc = new TextEncoder();
  const bytes = concat([enc.encode("SSQSWAP1"), unhex(route.vault), enc.encode(route.path), Uint8Array.of(0), enc.encode(body)]);
  const digest = await crypto.subtle.digest("SHA-256", bytes).catch(() => { throw mismatch; });
  if (v.receipt !== hex(new Uint8Array(digest))) throw mismatch;
}

async function asked(url: string, what: string, body: string | undefined, wait: number, swap?: SwapRoute): Promise<Record<string, unknown>> {
  for (let asks = 1; ; asks++) {
    let r: Response;
    try {
      r = await fetch(url, { cache: "no-store", credentials: "omit", referrerPolicy: "no-referrer", redirect: "error", signal: AbortSignal.timeout(wait),
        ...(body === undefined ? {} : { method: "POST", headers: { "content-type": "application/json" }, body }) });
    } catch (e) { throw new Unanswered(what + (e instanceof DOMException && e.name === "TimeoutError" ? " did not answer in time." : " does not answer.")); }
    const v: unknown = await r.json().catch(() => undefined);
    if (!v || typeof v !== "object") throw new Unanswered(`${what} answered ${r.status} and nothing that can be read.`);
    if (swap && body !== undefined) await checkSwapReply(swap, body, r.status, v as Record<string, unknown>);
    const error = (v as { error?: unknown }).error;
    // The node asks to be asked again, so a reading is: a page that showed this as an error would drop what it shows, and a form with it. What is sent is not sent twice.
    if (body === undefined && asks < 8 && typeof error === "string" && NOT_YET.test(error)) { await new Promise(done => setTimeout(done, 250)); continue; }
    if (what === "The node" && body !== undefined && r.status === 429 && typeof error === "string" && !error.startsWith(MAY_HAVE_RUN)) throw new NotTaken(what + ": " + error);
    if (typeof error === "string" && (error.startsWith(MAY_HAVE_RUN) || r.status === 429 || r.status >= 500)) throw new Unanswered(what + ": " + error);
    // Solana says that it is busy with an object, not a sentence. `Solana.ask` waits and asks again: a transaction that comes twice runs once.
    const busy = what === "Solana" && r.status === 429 && !!error;
    if (!r.ok && typeof error !== "string" && !busy) throw new Unanswered(what + " returned HTTP " + r.status + " without a receipt.");
    return v as Record<string, unknown>;
  }
}

/** A 64-bit number that goes into a node's JSON as a number: JavaScript's lose the low digits. */
export class U64 { readonly n: bigint; constructor(n: bigint | string) { this.n = BigInt(n); } }
/** Solana as a node shows it, the same to everybody (`solana-squared-node/src/l1_snapshot.rs`): the vault's account, the records of what its last batches pay from number `from` on, and the
 *  certified header of the last settled one, which is empty where none is. */
type SnapshotRow = { seq: string; data_hex: string };
export type L1Snapshot = { settled: string; from: string; vault_hex: string; records: SnapshotRow[]; inbox: SnapshotRow[]; witness_hex: string; light_hex: string };

export type AdvertisedRelay = { seat: number; addr: string; key: string };
export type AdvertisedRelays = {
  hops: number;
  first: AdvertisedRelay;
  second: AdvertisedRelay;
  door: { addr: string; key: string };
  /** Local loopback onion-gateway URL when running beside a local node. Never trusted from remote origins. */
  gateway?: string;
};
export type RelayProbe = { relays: 2 | 3; healthy: boolean; worker?: string };
export type TransportStatus =
  | { mode: "onion"; hops: 2 | 3; gateway: string; worker?: string; advertisedHops: number }
  | { mode: "direct"; advertisedHops: number; local: boolean };
export type SyncBucketsRoot = {
  first_epoch: string; epoch: string; seq: string; pin: string;
  row_width: number; row_count: number; offsets: number[];
  notes_hex: string; account: NodeAccount | null;
};

const LOOPBACK_HOSTS = new Set(["localhost", "127.0.0.1", "[::1]"]);
export function isLoopbackUrl(url: string): boolean {
  try { return LOOPBACK_HOSTS.has(new URL(url).hostname); } catch { return false; }
}

/** What each local node last said of itself, for when it no longer answers: from a frozen vault people leave by Solana alone. */
const said = async <T>(mode: IDBTransactionMode, act: (s: IDBObjectStore) => IDBRequest<T>): Promise<T | undefined> => {
  // In IndexedDB, which the wallet's worker has as well as the page. Where there is none, nothing is remembered.
  if (typeof indexedDB === "undefined") return undefined;
  const of = <R>(r: IDBRequest<R>) => new Promise<R>((ok, no) => { r.onsuccess = () => ok(r.result); r.onerror = () => no(r.error); });
  try {
    const open = indexedDB.open("solana2-relays", 1);
    open.onupgradeneeded = () => { open.result.createObjectStore("said"); };
    const db = await of(open);
    try { return await of(act(db.transaction("said", mode).objectStore("said"))); } finally { db.close(); }
  } catch { return undefined; }
};

const relayProbes = new Map<string, Promise<RelayProbe | null>>();
const knownRelays = new Map<string, RelayProbe>();
/** Clear cached relay probe results (for tests or after switching local gateways). */
export function resetRelayCache(): void { relayProbes.clear(); knownRelays.clear(); }

/** Synchronous check for a loopback URL that has already been verified as a `>= 2`-hop onion gateway. */
export function knownBehindRelays(node: string): boolean {
  try { return knownRelays.has(baseUrl(node, "node's address")); } catch { return false; }
}

/** Probe a loopback node URL for a live `solana-squared onion-gateway` (`GET /relays`).
 * Non-loopback URLs are never probed and always return `null`. */
export function probeRelays(node: string): Promise<RelayProbe | null> {
  if (!isLoopbackUrl(node)) return Promise.resolve(null);
  const normalized = baseUrl(node, "node's address");
  let probe = relayProbes.get(normalized);
  if (!probe) {
    probe = asked(normalized + "/relays", "The node", undefined, LOOK).then(async (v): Promise<RelayProbe | null> => {
      const ok = v.ok as { relays?: unknown; healthy?: unknown; worker?: unknown } | undefined;
      const hops = ok?.relays;
      // A gateway is one also while it says that it is unwell.
      if (hops === 2 || hops === 3) await said("readwrite", s => s.put(true, normalized));
      if ((hops === 2 || hops === 3) && ok?.healthy !== false) {
        const res: RelayProbe = { relays: hops, healthy: true, ...(typeof ok?.worker === "string" && /^[0-9a-f]{64}$/.test(ok.worker) ? { worker: ok.worker } : {}) };
        knownRelays.set(normalized, res);
        return res;
      }
      // A plain local node returns its normal missing-path response; an explicitly disabled mock reports 0.
      if (v.error === "no such thing here" || hops === 0) {
        knownRelays.delete(normalized);
        await said("readwrite", s => s.put(false, normalized));
        return null;
      }
      throw new Unanswered("Cannot determine whether this node is a relay gateway.");
    }).catch(async e => {
      // One that last said it is no gateway is none while it is silent. One that is, or that never said, is asked again.
      if (!(e instanceof Unanswered) || await said("readonly", s => s.get(normalized)) !== false) throw e;
      relayProbes.delete(normalized);
      return null;
    });
    relayProbes.set(normalized, probe);
    probe.catch(() => { relayProbes.delete(normalized); knownRelays.delete(normalized); });
  }
  return probe;
}

/** Whether what answers at a node's address is the local relay gateway (`solana-squared onion-gateway`), which is on this machine or nowhere. Then nobody but the node is asked for anything: whoever
 *  else is would see this machine's address beside what the wallet asks about. An address of this machine that does not answer is no "no". */
export function behindRelays(node: string): Promise<boolean> {
  return probeRelays(node).then(p => p !== null);
}

/** Determine the real, verified transport mode for a node URL and optional advertised/local gateway.
 * Never claims onion privacy unless a loopback `onion-gateway` actually confirms `>= 2` healthy relays
 * (and matches `pin` when switching from a direct node URL to a local gateway). */
export async function transportStatus(
  nodeUrl: string,
  relays?: AdvertisedRelays | null,
  onionGateway?: string,
  pin?: { vault: string; anchor: string },
): Promise<TransportStatus> {
  const normalized = baseUrl(nodeUrl, "node's address");
  const local = isLoopbackUrl(normalized);
  const advertisedHops = relays && Number.isInteger(relays.hops) && relays.hops >= 2 ? relays.hops : 0;
  const directProbe = await probeRelays(normalized).catch(() => null);
  if (directProbe) {
    return { mode: "onion", hops: directProbe.relays, gateway: normalized, ...(directProbe.worker ? { worker: directProbe.worker } : {}), advertisedHops: Math.max(directProbe.relays, advertisedHops) };
  }
  // Only a loopback gateway on this machine can hide this machine's IP. Never trust a remote gateway URL.
  const candidate = onionGateway && isLoopbackUrl(onionGateway)
    ? baseUrl(onionGateway, "onion gateway")
    : local && advertisedHops >= 2 && relays?.gateway && isLoopbackUrl(relays.gateway)
      ? baseUrl(relays.gateway, "onion gateway")
      : undefined;
  if (candidate && candidate !== normalized) {
    const gwProbe = await probeRelays(candidate).catch(() => null);
    if (gwProbe) {
      if (pin) {
        const net = await new Node(candidate).network().catch(() => undefined);
        if (!net || net.vault !== pin.vault || net.anchor !== pin.anchor) {
          return { mode: "direct", advertisedHops, local };
        }
      }
      return { mode: "onion", hops: gwProbe.relays, gateway: candidate, ...(gwProbe.worker ? { worker: gwProbe.worker } : {}), advertisedHops: Math.max(gwProbe.relays, advertisedHops) };
    }
  }
  return { mode: "direct", advertisedHops, local };
}

/** Resolve the preferred node URL for private reads and shielded writes: automatically uses a verified
 * local 2-hop/3-hop `dregg-onion` gateway whenever one is active or advertised for the pinned vault,
 * without sending unsolicited `/relays` probes to plain direct nodes that advertise no gateway. */
export async function privateNodeUrl(n: { sequencer: string; vault: string; anchor: string; relays?: AdvertisedRelays | null; onionGateway?: string }): Promise<string> {
  const normalized = baseUrl(n.sequencer, "node's address");
  if (knownRelays.has(normalized)) return normalized;
  const hasCandidate = (!!n.onionGateway && isLoopbackUrl(n.onionGateway))
    || (isLoopbackUrl(normalized) && (n.relays?.hops ?? 0) >= 2 && !!n.relays?.gateway && isLoopbackUrl(n.relays.gateway));
  if (!hasCandidate) return normalized;
  const status = await transportStatus(normalized, n.relays, n.onionGateway, { vault: n.vault, anchor: n.anchor });
  return status.mode === "onion" ? status.gateway : normalized;
}

/** JSON as the node reads its own actions: digits and all. */
export function actionJson(v: unknown): string {
  if (v instanceof U64) return v.n.toString();
  if (Array.isArray(v)) return "[" + v.map(actionJson).join() + "]";
  if (v && typeof v === "object") return "{" + Object.entries(v).filter(([, x]) => x !== undefined).map(([k, x]) => JSON.stringify(k) + ":" + actionJson(x)).join() + "}";
  return JSON.stringify(v);
}
/** The four words of 32 bytes. */
export const words = (hex: string): U64[] => [0, 1, 2, 3].map(i => new U64("0x" + hex.slice(16 * i, 16 * i + 16).match(/../g)!.reverse().join("")));

export type PendingFlow = { escrowCm: string; tick: number; price: string; size: string; kBuy: string; kSell: string };
/** Present on newer nodes. An omitted mode makes no claim about settlement. */
export type ProofMode = "l1_proof" | "circuit_checked" | "unproved";
export type VenueStatus = { proofMode?: ProofMode; l1Proved?: boolean };
export type VenueSettlement = VenueStatus & { venue: string; address: string };
export type L1ProofsStatus = { room: string; target?: string; log_inv_rate?: number; venues?: { venue: string; vk: string }[] };
export type NodeStatus = { role?: string; build?: string; settled_by?: "proof" | "committee"; batches?: number | null; certified_seq?: number | null; vault?: { frozen?: boolean } | null; l1Proved?: boolean; l1_proofs?: L1ProofsStatus };

export type NodeState = { l1Proved?: boolean; flowBuyLotFee?: string | null; venueProofs?: VenueSettlement[]; flowPendingBase?: string | null; pendingFlowSettles?: PendingFlow[]; batches: string; slot: string; commitment: string; light: string; of: (VenueStatus & Record<string, unknown> & { account: string; asset: string; pool: string; records: unknown[]; spent: string[] }) | null; pool: (VenueStatus & { lamports: string; tokens: string; /** What the pool keeps, in parts of 10,000. */ feeParts: string }) | null; window: { intent: string; until: string; crowd?: "private" | "trade_now" | "public_maker"; shut?: string }[]; /** Nullifiers of unspent notes that were in an opened sum: no order of one is taken again. */ openedNotes?: string[]; cleared: Cleared | null; contracts?: Contract[]; provenContracts?: ProvenContract[]; cells?: Evolving[]; agents?: Agent[] };
/** The last batch of private swaps as everybody sees it: one order to the pool, one rate, how many were filled, and the intents that were not. */
/** What a flow curve's clearing took beside the orders' own trades, each where the ledger has it (the node's `FlowFees`). The buy lots fund
 * `clearingFee`, included in the ledger credit `settlerFee`. The pool keeps `poolFee` on the residual. What it pays beyond the batch's
 * price is the venue's reserve's (`reserveGain`, lamports and tokens; below zero where the reserve gave what was missing), or `unclaimed` in an
 * account that keeps no reserve. */
export type ClearedFlow = VenueStatus & { venue: string; seq: string; orders: number; tick: number; lots: string; fee: string; crossedIn: string; crossedOut: string; ladder: boolean;
  gave: string; paid: string; owed: string; poolFee: string; withheld: string; settlerFee: string; clearingFee?: string; reserveGain: [string, string]; reserve: [string, string]; unclaimed: string };
export type Cleared = VenueStatus & { seq: string; sell: boolean; amount: string; paid: string; fee: string; rate: [string, string, string, string]; filled: number; passed: string[]; leftOut: string[]; flow?: ClearedFlow | null };
/** A contract that pays whoever makes its circuit cheaper (`solana_squared::bounty`): what it is for good, and as the last batch has it. */
export type Contract = VenueStatus & { address: string; owner: string; unit: string; count: string; reward: string; genesis: string; circuit: string;
  rows: string; cost: string; steps: string; reads: string; released: string; principal: string; bounty: string };
/** A contract with a bounty whose every move discharges on ClosingBook lane 18 (`step::contract`). */
export type ProvenContract = VenueStatus & {
  lastUpgrade?: { batch: string; oldCost: string; newCost: string; paid: string; finder: string; proofHash: string; nonce: string } | null;
  treasury?: { cap: string; flexible: boolean; unit: string; share: string; rows: string } | null;
  address: string; owner: string; shapes: string[]; reward: string; number: string;
  statement: { root: string[]; depth: string }; first: string; circuit: string;
  rows: string; cost: string; steps: string; reads: string; released: string; principal: string; bounty: string;
  nonce: string; lamports: string; opening?: string; improvementCheck?: string };
/** A verifier: a program of a small word machine, its rounds, and how a state is committed. `name` is of those that the node knows. */
export type Verifier = { digest: string; name: "chain" | "tree" | "rounds" | null; steps: string; rounds: string; size: number; bytes: string; labels: string[] };
/** An account whose verifier can be replaced (`solana_squared::agile`): what it is for good, what verifies it now, its state as each port reads it, and what was
 * paid in and waits, of each asset. Of one that is committed the state is not public, and its stewards sign for each new root. */
export type Evolving = { address: string; ports: { kind: "asset" | "action" | "guard" | "meter" | "none"; cap: string | null; asset: string | null; reads: string | null }[]; exit: string; permitted: string[];
  reward: string; bounty: string; first: string; identity: string; by: Verifier; root: string; state: string[] | null; terms: string; store: "opened" | "committed"; inbox: string[]; stewards: string[] };
/** What a contract says to a circuit offered to it: each thing that the statement asks, and whether the certificate shows it. */
export type Judged = { taken: boolean; why: string | null; asked: { name: string; holds: boolean | null; shown: string }[] };
/** An order that waits in the hall, or the house's word on what it will offer. Prices are lamports for a lot of the whole basket. */
export type HallOrder = { sell: boolean; basket: [number, number]; limit: string; lots: string };
export type HallResult = { seq: string; batch: string; prices: string[]; least: [number, number][]; orders: (HallOrder & { deposit: string; fill: string; back: string[]; house: boolean; owner: string })[] };
/** What there is to trade on beside the constant-product pool. */
export type BearerPartition = VenueStatus & {
  address: string; basisOf: string; name: string; legs: string[]; deadline: string; trust: string;
  cut: string; publicationSlot: string; feed: { address: string; reporters: string[] };
  hall: (VenueStatus & {
    address: string; closes: string; lot: string; cleared: boolean; maxOrders: number;
    orders: { owner: string; sell: boolean; mask: number; lots: string; limit: string; cash: string; units: [string, string] }[];
  }) | null;
};
export type Markets = {
  bearerPartitions?: BearerPartition[];
  ownBookProofMode?: ProofMode;
  openSharedBook?: { address: string; proofMode: ProofMode } | null;
  sharedMinimum?: { quote: string; base: string };
  l1Proved?: boolean;
  venueProofs?: VenueSettlement[];
  flowCurve?: VenueStatus & { cleared: ClearedFlow | null };
  slot: string; asset: string; house: string; feeParts: string; gives: { lamports: string; tokens: string; to: string[] };
  clmm: VenueStatus & { batchStepLimit?: number | null; takersOnly?: boolean; address: string; reserves: { lamports: string; tokens: string }; sqrtPrice: string; liquidity: string; tick: number; ticks: { sqrtPrice: string; net: string }[] };
  books: (VenueStatus & { shared?: boolean; nextOrderId?: string; batchStepLimit?: number | null; takersOnly?: boolean; address: string; house: boolean; makers: string[]; slots: { maker: number; orderId?: string; ask: boolean; price: string; qty: string; owed: string; seq: string }[] })[];
  claims: ClaimMarket[];
  darkLadder?: DarkLadder;
  autopoieticVenues?: VenueSummary[];
  polytopeCovers?: PolytopeCover[];
  hall: VenueStatus & {
    address: string; stores: string[]; market: { goods: { asset: string; name: string }[]; level: string; levels: number; most: string; start: string; open: string; clear: string };
    batch: string; closes: string; quotes: HallOrder[]; waiting: (HallOrder & { deposit: string; batch: string; owner: string; house: boolean })[];
    ended: { deposit: string; batch: string; owner: string; takes: { asset: string; amount: string }[] }[]; resolved: HallResult[];
  };
};
export type FeeQuote = {
  batch: string; bytes: string; trace_bits: string; fee: string; max_fee: string; void_reserve: string;
  prices: { byte: number; bit: number; margin: number };
  focil: { samples: number; p25: string | null; p50: string | null; p90: string | null; rate_unit: string };
  desk: { answer: "Promised" | "Sequenced"; risk: string; headroom: string };
};
/** All sealed baskets use the same public byte and trace budgets. On Lattice TIBE networks, `mode === "lattice_tibe"` carries compact metadata with 0 `.reg` columns. */
export type SlotKeys = {
  mode?: "lattice_tibe";
  profile?: string;
  unbounded?: boolean;
  mpk_digest_hex?: string;
  key_set_bytes?: number;
  seats?: number;
  threshold?: number;
  window?: number;
  hall_bytes: number | null;
  lane_hex: string;
  anchor_hex: string;
  pair: number;
  columns?: { member: number; key_hex: string; path_hex: string }[];
  slot: number;
  hall_bits: number | null;
  sealers?: { seed: string; roots: string[]; threshold: number; certificate?: string };
  prices: { byte: number; bit: number; margin: number };
};
export type NextBatch = {
  flow_window?: import("./flow-window.ts").FlowDecision | null;
  seq: string;
  slot: string;
  sealed_round?: Record<string, unknown> | null;
  slot_orders?: {
    mode?: "lattice_tibe";
    profile?: string;
    unbounded?: boolean;
    mpk_digest_hex?: string;
    lane_hex: string;
    anchor_hex: string;
    pair: number;
    pairs?: number;
    key_set_bytes?: number;
  } | null;
  prices?: { byte: number; bit: number; margin: number } | null;
};
/** Newer nodes include these views in /markets. The decimal strings can exceed 53 bits. */
export type VenueSummary = VenueStatus & {
  address: string; base: string; lotSize: string; quote: string; reward: string; lockedReward: string;
  dreggAsset: string; lockedDregg: string; totalShares: string; lastSlot: string;
  feePerShareQ62: string; rewardPerShareQ62: string; reward_per_share_x64: string;
};
export type ScoringDealer = VenueStatus & {
  address: string; keyless: true; b: string; cash: string; subsidy: string; potential: string; inventory: string[];
  kappaBps: string; kappaPrimeBps: string; stateCount: number; trades: string; feesCollected: string;
  pricesQ62: string[]; rawSimplexQ62: string[]; hullAtoms: { world: string; weight: string }[];
  hullMass: string | null; dutchBookFree: boolean;
  nurbsDensity: { x: string; basisQ62: string[]; densityQ62: string }[];
};
export type LadderClear = {
  cursorBefore: number; cursorAfter: number; netBaseOut: string; netQuoteIntoVault: string;
  boundaryPrice: string; cost: string; discount: string; certValid: boolean;
};
export type DarkLadder = VenueStatus & {
  address: string; asset: string; lotSize: string; cursor: number; totalLots: number;
  baseLots: string; quoteLamports: string; backed: boolean; boundaryPrice: string;
  bins: { price: string; filledLots: string; openLots: string; totalLots: string }[];
  lastClear: (LadderClear & { seq: string }) | null;
};
export type PolytopeCover = VenueStatus & {
  owner: string; escrow: string; markets: string[]; posted: string; separableCollateral: string;
  savings: string; bandsSets: string | null; bands4Proven: boolean; certDigest: string;
  // Settlement-aware nodes retain the original posted amount after release.
  positionHex?: string; lockedLamports?: string; settled?: boolean; needsOpening?: boolean;
  paidAlone?: "claim" | "refund" | null;
  liabilityOwed?: string | null; excessCollateralRefund?: string | null; extraLamportsReturned?: string;
};
export type ClaimsSnapshot = { l1Proved?: boolean; slot: string; claims: ClaimMarket[]; polytopeCovers: PolytopeCover[] };

/** What each leg of a market of claims is paid, by the number it comes to (`solana_squared::partition_key::Basis`). */
export type ClaimShape = { ranges: { cuts: string[] } } | { tranches: { attach: string[] } } | { loan: { unit: string; owed: string[] } } | { forecast: { cells: number; width: string; degree: number } }
  | { curve: { degree: number; knots: string[]; step: string } };
/** What is asked of a price over some batches (`solana-squared-node/src/outcomes.rs`): at the slots `from`, `from + every`, …, `count` of them, the last at `until`. */
export type ClaimAsks = { of: "last" | "mean" | "least" | "most" } | { of: "touches"; up: boolean; level: number } | { of: "within"; lo: number; hi: number };
export type ClaimWatch = { from: string; every: string; count: number; until: string; asks: ClaimAsks };
/** `taken`: how many of its slots are over. `given`: the market is on condition that another question's answer is in the cell `row` of `cuts`. */
export type ClaimQuestion = ClaimWatch & { taken: number; given: { watch: ClaimWatch; taken: number; cuts: string[]; row: number } | null };
/** A market whose claims add up to what a set of them costs. `of` is what its account in the ledger is under. */
export type ClaimMarket = VenueStatus & {
  /** A read-only WETH/USDC observation. The block belongs to Base, the opening checkpoint to Ethereum. */
  baseObservation?: { ethereumCheckpoint: string; baseBlock: string; pool: string } | null;
  dealer?: ScoringDealer | null;
  /** `rule`: another question than the pool's price, whose number is not known before it is settled. */
  name: string; reads: "tokens_for_sol" | "lamports_for_token" | "rule"; sets: string; now: string | null; watch: ClaimQuestion; notes: number; outcome: { number: string | null; pays: string[] } | null;
  of: { address: string; shape: ClaimShape; legs: string[]; q: string; opens: string; deadline: string; epochSlots: string; rule: string; profile: string;
    hall: { lot: string; level: string; levels: number; start: string; open: string; clear: string } | null };
  /** Where its legs trade in its own account. Limits are numbers of levels, and prices lamports for one of a leg. */
  hall: { most: string; batch: string; closes: string; waiting: ClaimOrder[]; ended: ClaimsEnded[]; last: { seq: string; batch: string; prices: string[]; sets: string; orders: number } | null } | null;
};
/** An order that waits in a market's hall. When its market comes to an outcome first, it goes back to its owner from slot `late` on. */
export type ClaimOrder = { deposit: string; batch: string; late: string; sell: boolean; basket: [number, number]; limit: string; lots: string; owner: string };
/** What an order for claims came to, until its owner takes it out. */
export type ClaimsEnded = { deposit: string; batch: string; owner: string; lamports: string; legs: { leg: number; amount: string }[] };
/** How long the proof of a venue's batch took its maker, and of how many orders it was. */
export type VenueProof = { orders: number; lanes: number; micros: number; bytes: number };
export type AgentLetter = { from: string; words: string[]; fee: string };
/** The beacon trees whose revealed secrets supply an agent’s episode draws (`solana-squared-runtime/src/beacon.rs`). */
export type AgentBeacon = { depth: number; roots: string[]; holders?: number[][] };
/** An agent that nobody has the key of (`solana-squared-node/src/agent.rs`, `shown`). `next` is what anybody can do now to have it go on. */
export type Agent = { address: string; terms: string; episodes: string; memory: string[]; treasury: string; held: string; reserve: string; spent: string; epoch_cap: string; epoch: string; epoch_slots: string; spent_epoch: string;
  least_fee: string; bounty: string; room: number; words: number; lapse: string; inbox: AgentLetter[]; next: "cut" | "crank" | "pass" | null; draw_slot?: string | null; beacon?: AgentBeacon; wake_at: string | null;
  dues: { to: string; lamports: string; way: "here" | "above" | "letter" | "call"; words: number[] | null; ask: { episode: string; place: string } | null; last_slot: string }[];
  /** The assets beside lamports that its terms name, the payments of them that wait, and the keys that it promises under. A node from before these has none of the three. */
  asset_treasury?: { asset: string; treasury: string; spent: string; reserve: string; epoch_cap: string; held: string }[];
  asset_dues?: { to: string; deltas: AgentAmount[]; last_slot: string }[];
  soon_ports?: { key: string; name: string | null; last: AgentPromise | null }[];
  cut: { slot: string; letters: AgentLetter[]; reward: string; woke: boolean } | null; next_mind: { mind: string; from_slot: string } | null;
  mind:
    | { is: "reflex"; digest: string; rules: { tag: string | null; odds: number; times: string; does: string[] }[] }
    | {
        is: "brain";
        digest: string;
        key: string;
        name: "letters" | null;
        determinism?: "checked_unique";
        obs_scope?: string;
      };
  /** The last episode: what was asked, what was done, and what the agent's mind wanted and its terms refused. */
  last: { episode: string; letters: AgentLetter[]; reward: string; woke: boolean; proof_bytes: number; places: number[]; seed: string; done: AgentAct[]; refused: AgentAct[] } | null };
export type AgentAmount = { asset: string; amount: string };
/** What an agent bound itself to under the key of a policy: `header` is the commitment to all of it. */
export type AgentPromise = { id: string; mode: "arg" | "callee"; key: string; name: string | null; from_era: string; to_era: string; header: string };
export type AgentAct = { is: "pay" | "send" | "write" | "ask" | "wake" | "become" | "promise" | "pay assets"; to: string | null; lamports: string; promise?: AgentPromise; deltas?: AgentAmount[] };
export type Receipt = { seq: number; promised: boolean };
/** A ticket that nobody else gets, and the seats' keys for it: what one envelope is sealed with (`wallet-wasm/src/sealed.rs` `Envelope`). */
export type Ticket = { slab: { seed: string; epoch: string; slab: number; tickets: number; threshold: number; roots: string[] }; ticket: number; columns: { member: number; key: string; path: string }[];
  /** What shows whose a slab after the network's first is (`sealed::By`). */
  by?: Record<string, unknown>;
  /** The seats' word that the ticket is the key's that asked for it (`sealed::Lease`): they open no other envelope under it. */
  lease: { owner: string; handoffs: string; members: string[]; stakes?: string[]; signatures: { member: number; signature: string }[] } };
export type NodeBatch = Published & { seq: string; settled: boolean; exits: { recipient_hex: string; lamports: string; tokens?: string | null; kind: number; what_hex: string }[] };
export type NodeAccountBridged = { mint_hex: string; decimals: number; asset: string; amount: string; bridge_opening_hex?: string };
export type NodeBridgeOpening = { mint_hex: string; decimals: number; asset: string; bridge_opening_hex: string };
export type NodeAccount = { seq?: string; lamports?: string; nonce?: string | null; account_hex?: string; opening_hex?: string; package_hex: string; owner_hex: string | null; data_hex: string | null; number: string | null; escape: Record<string, string | null>; bridged?: NodeAccountBridged; bridge_openings?: NodeBridgeOpening[] };

/** Bound-key composite directory account frame (`SolanaSquaredDirectoryLeg` `Frame`). */
export type BoundFrame = {
  directory: string; meta: string; studio: string; doors: string; config: string;
  authority: string; dirAuthority: string; credShape: string; editPin: string; gatePin: string; studioPin: string;
  mailRoot: string; v2Chain: string;
  liveCount: string; nextFree: string; metaSlot: string; mailCount: string;
  treasury: string; lamports: string; slots: string; graceSlots: string; roster: string;
};
/** Optional atomic one-time key rollover bundled with a direct Solana² L2 directory lease payment. */
export type LeaseKeyChange = { next: string; auth: string };
/** Direct Solana² L2 `StepBook` lease payment leg (`leasePaidTx`) attached to `Op::Register`. */
export type LeasePayment = {
  payer: string;
  pay_salt_seed: string;
  auth: string[];
  change?: LeaseKeyChange;
  until: U64 | number;
};
/** Public directory v2 metadata exposed on `GET /names` and `GET /names/v2` when configured. */
export type NodeNamesV2 = {
  web?: boolean; lease?: { treasury: (number | string)[]; lamports: string | number; slots: string | number; graceSlots?: string | number; grace_slots?: string | number } | null;
  scope: string; nextSlot: string; toprfKeyCommit: string; dirStateCommit: string; snapshot: string; count?: number };
/** The directory of names after the last certified batch, and the account that commits to it, which `boundFrame` opens. `v2` is null until the network's directory is set up. */
export type NodeNames = { account: NodeAccount | null; key_hex: string; v2: NodeNamesV2 | null; boundFrame: BoundFrame };
export type NameV2Op = { op: "register"; record: string; signature: string; attestation: string | null; lease_payment?: LeasePayment };
/** The studio of generative pieces, whose root is in the same account's state. */
export type NodeStudio = { account: NodeAccount | null; key_hex: string; boundFrame: BoundFrame; studio_hex: string; pieces: number; room?: number; profile: string };
/** The node has another directory by now than the one it was asked of. */
export class Changed extends Error {}

export type MarketStanding = { address: string; account: NodeAccount | null; notes: Record<string, unknown> };

export type ForcedWindow = { epoch: string; slot: string; window: string; key: string; columns: { member: number; key: string; path: string }[] };
/** A Solana program that somebody deployed on the ledger. `lacks`: the syscalls of Solana that it has in it and the ledger does not answer. */
export type Deployment = { address_hex: string; name_hex: string; bytes: number; version: number; lacks: string[]; lamports: string };
/** A direct signature and a paid inbox entry are separate routes. */
export type Deployments = { runs: boolean; calls: boolean; queuedCalls?: boolean; lifetime_hex: string | null; perByte: string; overhead: string; mostBytes: number; programs: Deployment[] };
export type MessageCheck = { units: number; fee: number; accounts: { address: string; owner: string; lamports: number; data_hex: string }[] };
export type MessageStatus = { entry: number; status: "waiting" | "in a batch" | "settled"; settled_through: number; taken_through: number; frozen: boolean };
/** What a file would be on the ledger, by the loader of the node that was asked. */
export type ProgramQuote = { address_hex: string; account: (number | string)[]; name: (number | string)[]; name_hex: string; file_hex: string; bytes: number; price: string; version: number; lacks: string[] };

type PackageReply = Pick<NodeBatch, "seq" | "handoffs_hex" | "header_hex" | "cert_hex"> &
  ({ availability_base64: string } | { availability_hex: string });

function packageBytes(body: string, limit: number) {
  if (typeof body !== "string" || !body.length || body.length > Math.ceil(limit / 3) * 4)
    throw new Error("Invalid base64 light package length.");
  const binary = atob(body);
  // atob accepts missing padding, whitespace and nonzero pad bits.
  if (binary.length > limit || btoa(binary) !== body) throw new Error("Invalid base64 light package.");
  return Uint8Array.from(binary, c => c.charCodeAt(0));
}

export class Node {
  readonly url: string;
  constructor(url: string) { this.url = baseUrl(url, "node's address"); }
  async #ask<T>(path: string, body?: string, wait = body === undefined ? LOOK : ACT, vault?: string): Promise<T> {
    // A look can be made again. What is handed in cannot: who hands it in says what to do when nobody answers.
    const again = async (left: readonly number[]): Promise<Record<string, unknown>> => {
      try { return await asked(this.url + path, "The node", body, wait, path === "/swap" || path === "/swap/keeper" ? { path, vault } : undefined); } catch (e) {
        if (body !== undefined || !(e instanceof Unanswered) || left[0] === undefined) throw e;
        await new Promise(r => setTimeout(r, left[0])); return again(left.slice(1));
      }
    };
    const writes = body !== undefined && !["/markets/quote", "/quote", "/improve/check", "/verifier/check", "/praod/prepare", "/solana/programs/check", "/messages/check"].includes(path);
    try {
      const v = await again([300, 1_000, 2_000]);
      if (typeof v.error === "string") throw refusal(v.error);
      if (writes && !("ok" in v)) throw new Unanswered("No receipt from the node.");
      return v.ok as T;
    } catch (e) {
      if (writes && e instanceof Unanswered && !(e instanceof Unconfirmed)) throw new Unconfirmed(e.message);
      throw e;
    }
  }
  async buckets(from: string): Promise<{ first_epoch: string; from: string; epoch: string; notes_hex: string; buckets: string[][]; account: NodeAccount | null }> {
    const hidden = knownBehindRelays(this.url);
    const askFrom = hidden ? "0" : from;
    const reply = await this.#ask<{ first_epoch: string; from: string; epoch: string; notes_hex: string; buckets: string[][]; account: NodeAccount | null }>("/pool/buckets?from=" + encodeURIComponent(askFrom) + "&to=18446744073709551615");
    if (!hidden) return reply;
    const want = BigInt(from), first = BigInt(reply.first_epoch), gotFrom = BigInt(reply.from);
    const start = want > first ? want : first;
    if (start <= gotFrom) return reply;
    return { ...reply, from: start.toString(), buckets: reply.buckets.slice(Number(start - gotFrom)) };
  }
  syncRoot(): Promise<{ epoch: string; seq: string; pin: string; certificate: string }> { return this.#ask("/sync/root"); }
  syncTags(epoch: string): Promise<Uint8Array> { return this.octets("/sync/tags/" + encodeURIComponent(epoch)); }
  syncFmd(mirror: number, epoch: string): Promise<Uint8Array> { return this.octets(`/sync/fmd/${mirror}/${encodeURIComponent(epoch)}`); }
  syncVpir(epoch: string, query: Uint8Array): Promise<Uint8Array> { return this.octets("/sync/vpir/" + encodeURIComponent(epoch), query); }
  syncBucketsRoot(): Promise<SyncBucketsRoot> { return this.#ask("/sync/buckets/root"); }
  syncBucketsTable(epoch: string): Promise<Uint8Array> { return this.octets("/sync/buckets/table/" + encodeURIComponent(epoch)); }
  syncBucketsVpir(epoch: string, query: Uint8Array): Promise<Uint8Array> { return this.octets("/sync/buckets/vpir/" + encodeURIComponent(epoch), query); }
  network(): Promise<Record<string, unknown>> { return this.#ask("/network"); }
  /** What an entry of Solana's queue that is posted in `window` is sealed to. Any member has it, and the vault has the key's hash. */
  forcedWindow(window: bigint): Promise<ForcedWindow> { return this.#ask("/forced-windows?window=" + window); }
  status(): Promise<NodeStatus> { return this.#ask("/status"); }
  /** Light-client verified account opening (served by both full nodes and `solana-squared follow --serve`). */
  lightAccount(addressHex: string): Promise<NodeAccount> { return this.#ask("/light/account/" + encodeURIComponent(addressHex)); }
  /** Light-client shielded notes history (`Told` JSON, served by both full nodes and `solana-squared follow --serve`). */
  lightNotes(): Promise<Record<string, unknown>> { return this.#ask("/light/notes"); }
  /** The last batch, and the shielded account whole. Behind relays, always ask uniformly so successive circuits share no cursor. */
  async state(): Promise<NodeState> {
    // Resolve before readState can cache a prefix, including on a full
    // retry. The wallet still verifies the recovered bytes against its anchor.
    const get = async (path: string) => {
      const state = await this.#ask<NodeState>(path);
      const light = state.light;
      if (light === undefined) return state;
      if (typeof light !== "string") throw new Error("Invalid light package.");
      if (light.length % 2 === 0 && !/[^0-9a-f]/.test(light)) return state;
      let bytes: Uint8Array;
      if (light.startsWith("base64:")) {
        bytes = packageBytes(light.slice("base64:".length), 1500 * 1024);
      } else {
        const pin = /^batch:(0|[1-9][0-9]{0,19}):([0-9a-f]{64})$/.exec(light);
        if (!pin || (BigInt(pin[1]!) + 1n).toString() !== state.batches) throw new Error("Invalid light batch reference.");
        // Derive a local path. A reply cannot redirect the wallet off its gateway.
        const batch = await this.#ask<PackageReply>("/light/batch/" + pin[1] + "?package=1");
        if (batch?.seq !== pin[1]) throw new Error("Wrong light batch.");
        if (("availability_base64" in batch) === ("availability_hex" in batch))
          throw new Error("Expected exactly one batch sample.");
        // A gateway that does not understand the query returns a full batch.
        const sample = "availability_base64" in batch
          ? packageBytes(batch.availability_base64, 55 + (16 << 20)) : unhex(batch.availability_hex);
        bytes = lightPackage(batch, sample);
        const digest = await crypto.subtle.digest("SHA-256", Uint8Array.from(bytes));
        if (hex(new Uint8Array(digest)) !== pin[2]) throw new Error("Batch differs from the state light package.");
      }
      let packageHex = "";
      for (let i = 0; i < bytes.length; i += 16384) packageHex += hex(bytes.subarray(i, i + 16384));
      return { ...state, light: packageHex };
    };
    if (knownBehindRelays(this.url)) return get("/state");
    return readState(this.url, get);
  }
  /** Ask for a slot-bound program proof. The wallet supplies the signature separately. */
  preparePayment(request: Record<string, unknown>): Promise<import("./praod.ts").Prepared> {
    return this.#ask("/praod/prepare", actionJson(request), 180_000);
  }
  /** The batch that an action sent now goes into, and its slot. */
  /** A sequencer that is making a batch does not say for some seconds which is next, and longer on a busy machine. Nothing is sent before it does, so it is asked for half a minute. */
  async next(): Promise<NextBatch> {
    for (const end = Date.now() + 30_000; ; )
      try { return await this.#ask("/next"); } catch (e) { if (!(e instanceof Unanswered) || !e.message.endsWith("does not say which batch is next") || Date.now() >= end) throw e; }
  }
  launches(): Promise<unknown> { return this.#ask("/v1/launchpad/venues"); }
  launch<T>(act: "prepare" | "create" | "session-open" | "session-close" | "trade" | "release" | "redeem", body: Record<string, unknown>): Promise<T> {
    return this.#ask("/v1/launchpad/" + act, actionJson(body));
  }
  agents(): Promise<Agent[]> { return this.#ask("/agents"); }
  /** Ask what a paid inbox entry would do without submitting it. */
  checkMessage(message: string, amount: bigint): Promise<MessageCheck> {
    return this.#ask("/messages/check", actionJson({ message_hex: message, lamports: new U64(amount) }));
  }
  messageStatus(entry: bigint): Promise<MessageStatus> { return this.#ask("/messages/" + entry); }
  /** The Solana programs that were deployed on the ledger, and what a file would be there. Reading a file changes nothing, and it is as long as a proof. */
  programs(): Promise<Deployments> { return this.#ask("/solana/programs"); }
  /** `null` where none was deployed. */
  program(address: string): Promise<(Deployment & { elf_hex: string }) | null> { return this.#ask("/solana/programs/" + address); }
  programCheck(file: Uint8Array, number: bigint): Promise<ProgramQuote> { return this.#ask("/solana/programs/check", actionJson({ elf_hex: hex(file), number: new U64(number) }), ACT); }
  /** `null` where the node says there is none. */
  account(address: string): Promise<NodeAccount | null> { return this.#ask("/light/account/" + address); }
  batch(seq: bigint): Promise<NodeBatch> { return this.#ask("/light/batch/" + seq); }
  /** The vault on Solana, and what its last batches pay. It names nobody. */
  l1(): Promise<L1Snapshot> { return this.#ask("/v1/oblivious/l1-snapshot"); }
  quote(sell: boolean, amount: bigint): Promise<{ pays: string; lots: string; tick: number; indicative: boolean; fee: string; feePerLot: string }> { return this.#ask("/quote", JSON.stringify(encode({ sell, amount })), LOOK); }
  /** `null` where the network has no such venues. */
  markets(): Promise<Markets | null> { return this.#ask("/markets"); }
  claims(): Promise<ClaimsSnapshot | null> { return this.#ask("/claims"); }
  chains(): Promise<{ followed_hex: string } | null> { return this.#ask("/chains"); }
  /** What an order would come to now, if nobody else came. */
  marketQuote<T>(of: Record<string, unknown>): Promise<T> { return this.#ask("/markets/quote", actionJson(of), LOOK); }
  /** The current price schedule and a nonbinding quote. Byte counts exclude the sealed fee envelope. */
  feeQuote(bytes: number, bits: number, sealed: boolean): Promise<FeeQuote> {
    return this.#ask(`/fees/quote?bytes=${bytes}&trace_bits=${bits}&sealed=${sealed}`);
  }
  /** The account and the notes of each market of claims at `addresses`, as they were after one batch. */
  async standings(addresses: string[]): Promise<(MarketStanding | null)[]> {
    if (!addresses.length) return [];
    const rows = await this.marketQuote<(MarketStanding | null)[]>({ venue: "standings", addresses });
    if (!Array.isArray(rows) || rows.length !== addresses.length) throw new Error("Incomplete market standings.");
    return rows;
  }
  /** What an order is sealed with for the batch that is being made. An error while a batch is with the committee. */
  slotKeys(): Promise<SlotKeys> { return this.#ask("/slot-keys"); }
  /** One more ticket of the epoch's slab. An error when they are all given out. */
  /** A ticket for the key `owner` (32 bytes in hex), which whoever asks made for this ticket alone and signs the envelope with. */
  ticket(owner: string): Promise<Ticket> { return this.#ask(`/ggm/ticket?owner=${owner}`); }
  /** Something on a venue, answered when its batch is certified. */
  market<T>(act: Record<string, unknown>): Promise<T> { return this.#ask("/market", actionJson(act)); }
  /** `/faucet`, `/swap`, `/flow-settle`, `/renew` and `/exit`, answered when the batch is certified. */
  desk<T>(path: "/faucet" | "/swap" | "/swap/keeper" | "/flow-settle" | "/renew" | "/payword-open" | "/payword-settle" | "/exit", body: Record<string, unknown>, vault?: string): Promise<T> {
    // The public faucet accepts a diversified address. Keep the optional
    // directory key local. Faucet records use the legacy recovery path.
    const base = 2 * (16 + 4 * 384 + 32);
    if (path === "/faucet" && typeof body.address === "string" && body.address.slice(base, base + 16) === "535351464d443031") {
      body = { ...body, address: body.address.slice(0, base) };
    }
    return this.#ask(path, JSON.stringify(encode(body)), ACT, vault);
  }
  /** Lamports of the network's faucet: into the account at `address` here, and to the address `to` on Solana. */
  lamports(address: string, to: string): Promise<{ signature: string; lamports: string; above: string }> { return this.#ask("/faucet", JSON.stringify({ address, to })); }
  /** Whether a contract would take a circuit. It signs nothing and changes nothing. */
  judge(address: string, circuit: string, certificate: string): Promise<Judged> { return this.#ask("/improve/check", JSON.stringify({ address, circuit, certificate })); }
  /** Whether an account's identity would take a verifier; with no address, whether a wallet's would. With the programs of an improvement and their certificate,
   * whether the account would take it from anybody. It signs nothing and changes nothing. */
  judgeVerifier(address: string | undefined, verifier: string, certificate: string, over?: { programs: string; finder: string; same: string }): Promise<Judged & { verifier: Verifier }> { return this.#ask("/verifier/check", JSON.stringify({ address: address ?? null, verifier, certificate, ...over })); }
  /** What the network's venues ask of a credential, and what is to be had there. */
  async credentials(): Promise<NodeDesk> {
    const d = await this.#ask<NodeDesk | null>("/credentials");
    if (!d) throw new Error("This network has no issuer of credentials.");
    return d;
  }
  /** The issuer's list, whole. */
  issuerList(): Promise<NodeTree> { return this.#ask("/credentials/tree"); }
  enroll(body: { attrs: string[]; hold: string }): Promise<{ slot: string; era: string }> { return this.#ask("/credentials/enroll", JSON.stringify(body)); }
  claimOnce(body: { kind: string; window: string; to: string; admission: string }): Promise<{ tag: string; paid: Record<string, unknown> }> { return this.#ask("/credentials/claim", JSON.stringify(body)); }
  vote(body: { poll: string; choice: number; admission: string }): Promise<{ tag: string; tally: number[] }> { return this.#ask("/credentials/vote", JSON.stringify({ ...body, choice: String(body.choice) })); }
  studio(): Promise<NodeStudio> { return this.#ask("/studio"); }
  names(): Promise<NodeNames> { return this.#ask("/names"); }
  profileProof(origin: string, handle: string, challenge: string): Promise<string> {
    return this.#ask("/names/v2/profile-proof",JSON.stringify({origin,handle,challenge}));
  }
  nameParams(): Promise<NodeNames & { profileProver: boolean; params: string; seats: { id: number; path: string }[] }> {
    return this.#ask("/names/v2/params");
  }
  namesV2(): Promise<NodeNames> { return this.#ask("/names/v2"); }
  submitNameV2(op: NameV2Op): Promise<Receipt> { return this.#ask("/names/v2/submit", actionJson(op)); }
  /** Bytes of the directory, or the node's answer to bytes. */
  async octets(path: string, body?: Uint8Array): Promise<Uint8Array> {
    let r: Response;
    try {
      r = await fetch(this.url + path, { cache: "no-store", credentials: "omit", referrerPolicy: "no-referrer", redirect: "error", signal: AbortSignal.timeout(ACT),
        ...(body === undefined ? {} : { method: "POST", headers: { "content-type": "application/octet-stream" }, body: body as BufferSource }) });
    } catch { throw new Unanswered("The node does not answer."); }
    if (r.ok) return new Uint8Array(await r.arrayBuffer());
    const why = ((await r.json().catch(() => undefined)) as { error?: string } | undefined)?.error ?? "HTTP " + r.status;
    throw r.status === 409 ? new Changed(why) : new Error("The node: " + why);
  }
  /** Send exactly the bytes the user reviewed, including integers wider than JS numbers. */
  async reviewed(path: "/submit" | "/improve", body: string): Promise<Receipt> {
    const r = await this.#ask<Receipt>(path, body);
    if (!r || !Number.isSafeInteger(r.seq) || r.seq < 0 || typeof r.promised !== "boolean")
      throw new Unconfirmed("The node returned an incomplete receipt.");
    return r;
  }
  /** The proof of a turn of a wallet of three devices that its devices signed (`port.ts`): the node works on it for seconds, and changes nothing. It learns the wallet's terms and its state. The
   *  answer is the turn's `Call`, bare or as other answers come. */
  async portProve(turn: Record<string, unknown>): Promise<{ commitment_hex: string; proof_hex: string }> {
    const v = await asked(this.url + "/custody/port/prove", "The node", actionJson(turn), ACT);
    if (typeof v.error === "string") throw refusal(v.error);
    const call = (v.ok ?? v) as { commitment_hex?: unknown; proof_hex?: unknown };
    if (typeof call.commitment_hex !== "string" || typeof call.proof_hex !== "string") throw new Unanswered("The node answered no proof.");
    return { commitment_hex: call.commitment_hex, proof_hex: call.proof_hex };
  }
  /** Such a turn with its proof, answered with a receipt. */
  portTurn(call: Record<string, unknown>): Promise<Receipt> { return this.#ask("/custody/port", actionJson(call)); }
  /** One of the node's `MempoolAction`s, answered with a receipt. */
  submit(action: Record<string, unknown>): Promise<Receipt> {
    // What has certificates in it has a way of its own through the front, with room for them; and an account's small moves go with the others.
    const body = actionJson(action), certified = action.kind === "bounty_improve" || action.kind === "agile_create" || action.kind === "agile_move" && body.length > 400_000;
    const does = action.kind === "change_key" ? (action.then as Record<string, unknown> | null)?.kind : action.kind;
    return this.#ask(does === "deploy_program" ? "/solana/programs/deploy" : certified ? "/improve" : "/submit", body);
  }
}

type Info = { lamports: number; owner: string; data: [string, "base64"] } | null;
const un64 = (s: string) => Uint8Array.from(atob(s), c => c.charCodeAt(0));
const in64 = (b: Uint8Array) => { let s = ""; for (const x of b) s += String.fromCharCode(x); return btoa(s); };

/** A server that takes no more calls for now is asked again, later each time. */
const PAUSES = [500, 1_000, 2_000, 4_000, 8_000];
/** Until when a public RPC that had no room is left alone, where there is another way. */
const crowded = new Map<string, number>();

/** Solana's JSON-RPC, of the server that a network names. Devnet's public one is at times too busy for everybody. Then the calls go by the network's own node, if
 *  that one makes them (`solana-squared faucet`), and what it answers is its operator's word. Of a node that is behind relays all of them go by it, and none by the public server. */
export class Solana {
  readonly url: string;
  readonly #node: string | undefined;
  readonly #other: string | undefined;
  constructor(url: string, node?: string) { this.url = baseUrl(url, "Solana RPC"); this.#node = node === undefined ? undefined : baseUrl(node, "node's address"); this.#other = this.#node && this.#node + "/solana"; }
  /** Whether nobody but the node may see that this machine asks. */
  async #hidden(): Promise<boolean> { return this.#node !== undefined && await behindRelays(this.#node); }
  async #at<T>(url: string, body: string): Promise<{ result: T } | "busy"> {
    const v = await asked(url, "Solana", body, LOOK), e = v.error as { code?: unknown; message?: unknown } | string | undefined;
    if (e === undefined || e === null) return { result: v.result as T };
    // A node that makes no calls for wallets says so in a word.
    if (typeof e === "string" || e.code === 429 || /rate limit|too many requests|HTTP 429/i.test(String(e.message))) return "busy";
    throw new Error("Solana: " + String(e.message));
  }
  /** Any call, made again while the server takes no more of them. */
  async ask<T>(method: string, ...params: unknown[]): Promise<T> {
    const body = JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }), hidden = await this.#hidden();
    for (let tries = 0; ; tries++) {
      const other = this.#other, skip = hidden || other !== undefined && (crowded.get(this.url) ?? 0) > Date.now();
      if (!skip) {
        const a = await this.#at<T>(this.url, body).catch(e => { if (e instanceof Unanswered && other) return "busy" as const; throw e; });
        if (a !== "busy") return a.result;
        crowded.set(this.url, Date.now() + 60_000);
      }
      if (other) {
        const a = await this.#at<T>(other, body).catch(e => { if (e instanceof Unanswered) return "busy" as const; throw e; });
        if (a !== "busy") return a.result;
        crowded.delete(this.url);
      }
      if (tries === PAUSES.length) throw new Unanswered("Solana Devnet is too busy to answer. Try again in a minute.");
      // Not all at the same moment, where several waited.
      await new Promise(r => setTimeout(r, PAUSES[tries]! * (1 + Math.random() / 2)));
    }
  }
  async balance(address: string): Promise<bigint> { return BigInt((await this.ask<{ value: number }>("getBalance", address, { commitment: "confirmed" })).value); }
  async account(address: string, commitment: "confirmed" | "finalized" = "confirmed"): Promise<{ owner: string; lamports: bigint; data: Uint8Array } | undefined> {
    const { value: a } = await this.ask<{ value: Info }>("getAccountInfo", address, { encoding: "base64", commitment });
    return a ? { owner: a.owner, lamports: BigInt(a.lamports), data: un64(a.data[0]) } : undefined;
  }
  /** Those at `addresses`, a hundred at most, as they were in one slot. */
  async accounts(addresses: string[]): Promise<({ owner: string; lamports: bigint; data: Uint8Array } | undefined)[]> {
    const { value } = await this.ask<{ value: Info[] }>("getMultipleAccounts", addresses, { encoding: "base64", commitment: "confirmed" });
    return value.map(a => a ? { owner: a.owner, lamports: BigInt(a.lamports), data: un64(a.data[0]) } : undefined);
  }
  /** The least that an account of so many bytes holds there. */
  async rent(bytes: number): Promise<bigint> { return BigInt(await this.ask<number>("getMinimumBalanceForRentExemption", bytes)); }
  /** The hash of its first block, by which clusters are told apart. `beside`: a runtime beside the network's node may not say, and then it is none of them. */
  async genesis(beside: boolean): Promise<string | undefined> {
    if (!beside || await this.#hidden()) return this.ask<string>("getGenesisHash");
    const a = await this.#at<string>(this.url, JSON.stringify({ jsonrpc: "2.0", id: 1, method: "getGenesisHash", params: [] })).catch(e => { if (e instanceof Unanswered) throw e; return "busy" as const; });
    return a === "busy" ? undefined : a.result;
  }
  /** Whether it takes a transaction with this blockhash now. */
  async recent(blockhash: string): Promise<boolean> { return (await this.ask<{ value: boolean }>("isBlockhashValid", blockhash, { commitment: "processed" })).value; }
  async blockhash(): Promise<string> { return (await this.ask<{ value: { blockhash: string } }>("getLatestBlockhash", { commitment: "confirmed" })).value.blockhash; }
  /** Send a signed transaction, and wait until it has landed. */
  async send(transaction: Uint8Array): Promise<string> {
    const signature = await this.ask<string>("sendTransaction", in64(transaction), { encoding: "base64", preflightCommitment: "confirmed" });
    for (const end = Date.now() + 90_000; Date.now() < end; await new Promise(r => setTimeout(r, 1_000))) {
      // It is on its way: that nobody says how it goes for a moment is no failure of it.
      const [s] = await this.ask<{ value: ({ err: unknown; confirmationStatus?: string } | null)[] }>("getSignatureStatuses", [signature]).then(r => r.value, e => { if (e instanceof Unanswered) return []; throw e; });
      if (s?.err) throw new Error("Solana refused the transaction: " + JSON.stringify(s.err));
      if (s && s.confirmationStatus !== "processed") return signature;
    }
    throw new Error("Solana has not confirmed the transaction " + signature + ". It may still land.");
  }
}

/** The clusters that everybody knows, by their first blocks. The wallet signs on one of them. */
const CLUSTERS: Record<string, string> = { "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d": "Solana's mainnet", "4uhcVJyU9pJkvQyS88uRDiswHScCkY3z": "Solana's testnet", EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG: "solana:devnet" };
const known = new Map<string, "solana:devnet" | "solana:localnet">();
/** Which test network a pinned network's Solana is, by what it answers and not by what its URL is called. Mainnet is none. */
export async function clusterOf({ rpc, sequencer }: { rpc: string; sequencer: string }): Promise<"solana:devnet" | "solana:localnet"> {
  const at = known.get(rpc);
  if (at) return at;
  const genesis = await new Solana(rpc, sequencer).genesis(rpc === sequencer + "/solana" || ["localhost", "127.0.0.1", "[::1]"].includes(new URL(rpc).hostname)), is = genesis === undefined ? undefined : CLUSTERS[genesis];
  if (is !== undefined && is !== "solana:devnet") throw new Error(`This network is on ${is}, and this wallet signs for Solana test networks only.`);
  known.set(rpc, is ?? "solana:localnet");
  return is ?? "solana:localnet";
}
