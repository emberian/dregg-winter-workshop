// SPDX-License-Identifier: AGPL-3.0-or-later
// What a ledger keeps beside accounts that pay: the shielded account, pools, order books, the hall, markets of claims, contracts, verifiers that can be
// replaced, agents, the directory, a ledger inside this one. Each lives in an account of the ledger. Here they are one list by address, with the accounts
// that each one names, so that any page can say of an address what it is and what else is its. A kind of thing that the ledger gets is added here once.
// All of it is the node's word. What an account holds is checked where it is shown.
import { createMemo, createResource, createRoot, createSignal } from "solid-js";
export { venueSettlement } from "./lib/settlement";
import type { VenueStatus, VenueSummary, DarkLadder, PolytopeCover, ScoringDealer, Agent, ClaimMarket, Contract, Evolving, Markets, NodeNames, NodeState, NodeStudio } from "../wallet-ext/src/node";
import { directoryProof, type DirectoryService } from "./lib/directory_proof";
import { type Chain, type ProofTask, type ProofWork, type Status, type WindowOrder, asked } from "./chain";
import type { NodeDesk } from "../wallet-ext/src/credentials";
import { Reader, base58, said, count, decimal, short, sol, some, token } from "./format";
import type { RootBook } from "./lib/clearing";
import type { EvmAccount, EvmView } from "./lib/kernel_evm";

import type { Treasury } from "./lib/ledger_objects";
import type { Kept } from "../wallet-ext/src/port";

export type KernelContract = Pick<Contract, "proofMode" | "address" | "owner" | "reward" | "principal" | "bounty"> & {
  slbc: string; slrn: string; given: string; number: string;
  weights: { mul: string; and: string; shifted: string; shout: string };
  kind: "kernel"; sponsor: string; weight: string | null; maxNodes: string; maxSteps: string;
};

/** A ledger that settles in this one, as `GET /layers` shows it. */
export type Child = { number: number; address: string; batches: string; lamports: string; commitment: string; accounts: number; chain: string; waiting: number };
type Layers = { child: Child | null; holder: string };
/** /state can also include the separate pool for one-time keys (guide/trading). */
type ProvedPool = VenueStatus & { account: string; asset: string; feeParts: string; lamports: string; tokens: string };

export function usableReserves(pool: NodeState["pool"] | undefined) {
  if (!pool || !/^\d+$/.test(pool.lamports) || !/^\d+$/.test(pool.tokens)) return;
  const lamports = BigInt(pool.lamports), tokens = BigInt(pool.tokens);
  return lamports > 0n && tokens > 0n ? { lamports, tokens } : undefined;
}

export type Thing =
  | { kind: "notes"; address: string; of: NonNullable<NodeState["of"]>; cleared: NodeState["cleared"]; waiting: number }
  | { kind: "pool"; address: string; holds: NodeState["pool"]; asset: string }
  | { kind: "proved"; address: string; holds: ProvedPool }
  | { kind: "clmm"; address: string; of: Markets["clmm"]; asset: string }
  | { kind: "book"; address: string; of: Markets["books"][number] }
  | { kind: "hall"; address: string; of: Markets["hall"] }
  | { kind: "store"; address: string; hall: string; good: { asset: string; name: string } }
  | { kind: "claims"; address: string; of: ClaimMarket }
  | { kind: "dark-ladder"; address: string; of: DarkLadder }
  | { kind: "autopoietic-venue"; address: string; of: VenueSummary }
  | { kind: "scoring-dealer"; address: string; of: ScoringDealer; market: string; legs: string[] }
  | { kind: "polytope-margin"; address: string; of: PolytopeCover }
  | { kind: "evm"; address: string; of: EvmAccount }
  | { kind: "kernel"; address: string; of: KernelContract }
  | { kind: "treasury"; address: string; of: Treasury }
  | { kind: "devices"; address: string; of: Kept }
  | { kind: "contract"; address: string; of: Contract }
  | { kind: "identity"; address: string; of: Evolving }
  | { kind: "agent"; address: string; of: Agent }
  | { kind: "directory"; address: string; names: NodeNames | null; studio: NodeStudio | null }
  | { kind: "child"; address: string; of: Child; holder: string };
export type Kind = Thing["kind"];

/** A kind by its names, what it is in a sentence, and the page where somebody acts on it. */
export const KINDS: Record<Kind, { one: string; many: string; is: string; place: "markets" | "apps" | "network"; guide: string }> = {
  notes: { one: "Private swap", many: "Private swaps", is: "This account records commitments to private notes. It does not identify their owners.", place: "markets", guide: "trading" },
  pool: { one: "Public pool", many: "Public pool", is: "The ratio of these reserves gives the current price.", place: "markets", guide: "trading" },
  proved: { one: "Pool for one-time keys", many: "Pool for one-time keys", is: "This pool takes orders signed with one-time keys.", place: "markets", guide: "trading" },
  clmm: { one: "Concentrated pool", many: "Concentrated pool", is: "Each range supplies liquidity between its lower and upper prices.", place: "markets", guide: "trading" },
  book: { one: "Order book", many: "Order books", is: "Orders fill against offers in this book.", place: "markets", guide: "trading" },
  hall: { one: "Bundle hall", many: "Bundle hall", is: "Each batch clears orders for bundles at a single price per good.", place: "markets", guide: "trading" },
  store: { one: "Store account", many: "Store accounts", is: "The bundle hall holds one of its goods in this account.", place: "network", guide: "trading" },
  claims: { one: "Claim market", many: "Claim markets", is: "The outcome determines how the cost of a set is divided among its claims.", place: "markets", guide: "trading" },
  "dark-ladder": { one: "DarkLadder", many: "DarkLadder", is: "Depth is grouped by price. A sweep moves the boundary between filled and open lots.", place: "markets", guide: "http-api/clearing-venues" },
  "autopoietic-venue": { one: "Autopoietic venue", many: "Autopoietic venues", is: "This self-funding venue issues epoch LP shares and funds thin depth, finality relayers, circuit supercompilation, and batch keepers.", place: "markets", guide: "http-api/clearing-venues" },
  "scoring-dealer": { one: "Scoring dealer", many: "Scoring dealers", is: "The dealer prices a basket against its current inventory.", place: "markets", guide: "http-api/clearing-venues" },
  "polytope-margin": { one: "Polytope margin", many: "Polytope margin escrows", is: "One escrow covers a position across several claim markets.", place: "markets", guide: "http-api/clearing-venues" },
  evm: { one: "EVM account", many: "EVM accounts", is: "Each step changes a token state committed by an Ethereum state root.", place: "apps", guide: "http-api/evm-accounts" },
  kernel: { one: "Kernel bounty", many: "Kernel bounties", is: "The sponsor rewards a lower measured cost for the same computation.", place: "apps", guide: "replaceable-verifiers" },
  devices: { one: "Wallet of three devices", many: "Wallets of three devices", is: "One device pays a little, two pay more and all three pay anything, to one address on Solana. Its terms never change.", place: "network", guide: "http-api/a-wallet-of-three-devices" },
  treasury: { one: "Treasury", many: "Treasuries", is: "The owner authorizes payments under a circuit admitted for the account’s permanent floor.", place: "apps", guide: "replaceable-verifiers" },
  contract: { one: "Bounty contract", many: "Bounty contracts", is: "The bounty pays for a cheaper circuit that does the same work.", place: "apps", guide: "replaceable-verifiers" },
  identity: { one: "Account with a replaceable verifier", many: "Accounts with a replaceable verifier", is: "A new verifier must preserve the terms of the account.", place: "apps", guide: "replaceable-verifiers" },
  agent: { one: "Agent", many: "Agents", is: "The terms of this account govern how the agent can spend.", place: "apps", guide: "http-api/agents" },
  directory: { one: "Directory", many: "Directory", is: "Registered names and pieces minted in the studio.", place: "network", guide: "user-manual" },
  child: { one: "Ledger inside this one", many: "Ledgers inside this one", is: "A child ledger settles here with its own proof.", place: "apps", guide: "ledgers" },
};

/** The canonical address belongs to the object, regardless of which list or search found it. */
export function objectHref(t: Thing): string {
  if (KINDS[t.kind].place === "network") return "#/network/account/" + base58(t.address);
  return "#/" + KINDS[t.kind].place + "/" + t.kind + "/" + base58(t.address);
}

export const PLACES = { "": "Overview", you: "You", markets: "Markets", apps: "Apps", network: "Network", docs: "Docs" } as const;
export type Place = keyof typeof PLACES;
export const families = Object.keys(PLACES) as Place[];
export const kinds = Object.keys(KINDS) as Kind[];

/** Records with no independent ledger account. Route to the owner that publishes the record.
 * Private holdings never enter the public address map. */
export const RECORDS = {
  account: ["Account", "network/accounts"], batch: ["Batch", "network/batches"], transaction: ["Transaction", "network/batches"],
  deposit: ["Deposit", "network/moves"], withdrawal: ["Withdrawal", "network/moves"], vault: ["Solana vault", "network/vault"],
  proof: ["Batch proof", "network/provers"], prover: ["Prover", "network/provers"], producer: ["Producer", "network/participants"],
  committee: ["Committee", "network/participants"], staker: ["Staker", "network/participants"], sealed: ["Sealed order", "network/sealed"],
  slab: ["Ticket slabs", "network/sealed"], window: ["Private order window", "network/sealed"],
  job: ["Proof jobs", "network/provers"], door: ["Credential doors", "apps/credentials"],
  chain: ["Followed chain", "network/chains"], node: ["Node", "network/node"],
  wallet: ["Wallet", "you"], note: ["Private note", "you/notes"], link: ["Payment link", "you/pay"],
  rootBook: ["RootBook", "markets/root-book"], blindCombinatorial: ["BlindCombinatorial", "markets/root-book"],
  range: ["Liquidity range", "markets/clmm"], offer: ["Offer", "markets/book"], order: ["Bundle order", "markets/hall"],
  claim: ["Claim", "markets/claims"], interchain: ["Interchain", "network/chains"],
  name: ["Names", "apps/names"], piece: ["Studio", "apps/studio"], issuer: ["Issuer", "apps/credentials"],
  credential: ["Credentials", "apps/credentials"], poll: ["Poll", "apps/credentials"], gate: ["Withdrawal policy", "apps/gate"],
  letter: ["Letter", "apps/agent"], episode: ["Episode", "apps/agent"],
} as const;

/** What a thing is called in a list that has its address beside it. */
export function label(t: Thing): string {
  switch (t.kind) {
    case "book": return t.of.house ? "House order book" : "Maker order book";
    case "store": return t.good.name + " store";
    case "claims": return t.of.name;
    case "contract": return "Bounty contract";
    case "identity": return "Replaceable verifier";
    case "agent": return "Agent";
    case "child": return "Child ledger " + t.of.number;
    case "devices": return t.of.name || KINDS.devices.one;
    default: return KINDS[t.kind].one;
  }
}
/** What a thing is called where nothing else says which one it is: with its address, where there may be several of its name. */
export function nameOf(t: Thing): string {
  const several = t.kind === "devices" || t.kind === "treasury" || t.kind === "evm" || t.kind === "polytope-margin" || t.kind === "scoring-dealer" || t.kind === "autopoietic-venue" || t.kind === "kernel" || t.kind === "contract" || t.kind === "identity" || t.kind === "agent" || t.kind === "book" && !t.of.house;
  return several ? (t.kind === "book" ? "Order book" : label(t)) + " " + short(base58(t.address), 5, 4) : label(t);
}

/** Where it stands, in a line. */
export function standing(t: Thing): string {
  switch (t.kind) {
    case "notes": {
      const n = Array.isArray(t.of.leaves) ? some(t.of.leaves.length, "note") : "Note count unavailable";
      return `${n}, ${count(t.of.spent.length)} spent, ${some(t.waiting, "offer")} waiting`;
    }
    case "proved":
    case "pool": return t.holds && usableReserves(t.holds) ? `${sol(t.holds.lamports)} and ${token(t.holds.tokens)}` : "Reserves unavailable";
    case "clmm": return t.of.takersOnly ? "Fixed liquidity (taker-only)" : `${some(t.of.ranges.length, "range")} from ${some(new Set(t.of.ranges.map(r => r.owner)).size, "owner")}`;
    case "book": return `${some(t.of.slots.filter(s => s.maker !== 0 && s.qty !== "0").length, "offer")} from ${some(t.of.makers.length, "maker")}`;
    case "hall": return `${some(t.of.market.goods.length, "good")}, ${some(t.of.waiting.length, "order")} waiting, batch ${t.of.batch}`;
    case "store": return "Asset " + t.good.asset;
    case "claims": return t.of.outcome ? "Ended" : t.of.hall ? `Open, ${some(t.of.hall.waiting.length, "order")} waiting` : "Awaiting outcome";
    case "dark-ladder": return t.of.backed ? some(t.of.totalLots, "lot") + ", " + t.of.baseLots + " open" : "Backing unavailable";
    case "autopoietic-venue": return `${count(BigInt(t.of.totalShares))} LP shares, ${decimal(BigInt(t.of.lockedDregg), 6)} $DREGG locked`;
    case "scoring-dealer": return t.of.trades + " trades, " + sol(t.of.cash) + " cash";
    case "polytope-margin": return t.of.settled ? "Settled" : t.of.lockedLamports ? sol(t.of.lockedLamports) + " locked" : sol(t.of.posted) + " posted";
    case "evm": return "Chain " + t.of.chain + ", asset " + t.of.asset + ", step " + t.of.seq;
    case "kernel": return sol(t.of.bounty) + " remaining, " + (t.of.weight === null ? "weight unavailable" : "weight " + count(BigInt(t.of.weight)));
    case "devices": return "Pays " + short(base58(t.of.terms.payee), 5, 4) + " on Solana, by one, two or three devices";
    case "treasury": return "One signer, floor " + short(t.of.floor);
    case "contract": return `${sol(t.of.bounty)} remaining, ${count(BigInt(t.of.cost))} rows`;
    case "identity": return t.of.store === "opened" ? "Its state is public" : "Its state is committed";
    case "agent": return `${some(Number(t.of.episodes), "episode")}, ${some(t.of.inbox.length, "letter")} waiting`;
    case "directory": return [t.names && some(t.names.names, "name"), t.studio && some(t.studio.pieces, "piece")].filter(Boolean).join(", ");
    case "child": return `${some(Number(t.of.batches), "batch", "batches")}, ${some(t.of.accounts, "account")}`;
  }
}

/** An account that a thing names, and as what. `more` says which of several. */
export type Ref = { address: string; as: string; more?: string };
/** The accounts that a thing names. */
export function refs(t: Thing): Ref[] {
  switch (t.kind) {
    case "clmm": return t.of.ranges.map(r => ({ address: r.owner, as: "Owner of a range", more: "range " + r.id }));
    case "book": return t.of.makers.map(m => ({ address: m, as: "Maker" }));
    case "hall": return [...t.of.waiting.map(o => ({ address: o.owner, as: "Order that waits", more: "batch " + o.batch })), ...t.of.ended.map(o => ({ address: o.owner, as: "Order to take out", more: "batch " + o.batch })),
      ...t.of.resolved.flatMap(r => r.orders.map(o => ({ address: o.owner, as: "Order that was met", more: "batch " + r.batch })))];
    case "store": return [{ address: t.hall, as: "Its hall" }];
    case "claims": return [...(t.of.hall?.waiting ?? []).map(o => ({ address: o.owner, as: "Order that waits", more: "batch " + o.batch })), ...(t.of.hall?.ended ?? []).map(o => ({ address: o.owner, as: "Order to take out", more: "batch " + o.batch }))];
    case "scoring-dealer": return [{ address: t.market, as: "Claim market" }];
    case "polytope-margin": return [{ address: t.of.owner, as: "Owner" }, ...t.of.markets.map(address => ({ address, as: "Covered market" }))];
    case "kernel": return [{ address: t.of.owner, as: "Owner" }, { address: t.of.sponsor, as: "Sponsor" }];
    case "treasury": return [{ address: t.of.owner, as: "Owner and signer" }];
    case "contract": return [{ address: t.of.owner, as: "Owner" }];
    case "agent": return [...t.of.dues.map(d => ({ address: d.to, as: "Owed by the agent" })), ...t.of.inbox.map(l => ({ address: l.from, as: "Wrote to it" }))];
    case "child": return [{ address: t.holder, as: "Holder of its accounts here" }];
    default: return [];
  }
}

/** What a source of the list is called to somebody whom it did not answer. */
type Source = "the markets" | "the directory" | "the studio" | "the ledgers inside";
export type Directory = ReturnType<typeof make>;

function make(chain: Chain) {
  type Got = { network: ReturnType<Chain["network"]>; things: Thing[]; markets: (Markets & { rootBook?: RootBook }) | null; house: string | null; silent: Source[] };
  const [got, { refetch }] = createResource(() => chain.network() && chain.state() ? chain.url() + " " + chain.state()!.batches : undefined, async (): Promise<Got> => {
    const network = chain.network(), node = chain.node(), s = chain.state()!, runs = chain.runs(), silent: Source[] = [], things: Thing[] = [];
    const from = <T,>(has: boolean, ask: () => Promise<T>, what: Source): Promise<T | null> => has ? ask().catch(() => { silent.push(what); return null; }) : Promise.resolve(null);
    const [markets, names, studio, layers] = await Promise.all([from(runs.markets, () => node.markets() as Promise<(Markets & { rootBook?: RootBook }) | null>, "the markets"), from(runs.names, () => node.names(), "the directory"),
      from(runs.studio, () => node.studio(), "the studio"), from(runs.layers, () => asked<Layers>(node, "/layers"), "the ledgers inside")]);
    if (s.of) {
      things.push({ kind: "notes", address: s.of.account, of: s.of, cleared: s.cleared, waiting: s.window.length });
      things.push({ kind: "pool", address: s.of.pool.slice(0, 64), holds: s.pool, asset: s.of.asset });
    }
    const proved = (s as NodeState & { provedPool?: ProvedPool | null }).provedPool;
    if (proved) things.push({ kind: "proved", address: proved.account, holds: proved });
    if (markets) {
      things.push({ kind: "clmm", address: markets.clmm.address, of: markets.clmm, asset: markets.asset });
      for (const b of markets.books) things.push({ kind: "book", address: b.address, of: b });
      things.push({ kind: "hall", address: markets.hall.address, of: markets.hall });
      markets.hall.market.goods.forEach((good, i) => { const at = markets.hall.stores[i]; if (at) things.push({ kind: "store", address: at, hall: markets.hall.address, good }); });
      if (markets.darkLadder) things.push({ kind: "dark-ladder", address: markets.darkLadder.address, of: markets.darkLadder });
      for (const venue of markets.autopoieticVenues ?? []) things.push({ kind: "autopoietic-venue", address: venue.address, of: venue });
      for (const c of markets.claims) {
        things.push({ kind: "claims", address: c.of.address, of: c });
        if (c.dealer) things.push({ kind: "scoring-dealer", address: c.dealer.address, of: c.dealer, market: c.of.address, legs: c.of.legs });
      }
      for (const cover of markets.polytopeCovers ?? []) things.push({ kind: "polytope-margin", address: cover.escrow, of: cover });
    }
    for (const c of (s.contracts ?? []) as (Contract | KernelContract)[]) {
      if ("kind" in c && c.kind === "kernel") things.push({ kind: "kernel", address: c.address, of: c });
      else if ("cost" in c) things.push({ kind: "contract", address: c.address, of: c });
    }
    for (const c of s.provenContracts ?? []) {
      things.push({
        kind: "contract",
        address: c.address,
        of: {
          proofMode: c.proofMode ?? "l1_proof", l1Proved: c.l1Proved ?? true,
          address: c.address, owner: c.owner, unit: c.treasury?.unit ?? "0", count: c.treasury ? String(BigInt(c.treasury.share) * BigInt(c.treasury.rows)) : "0", reward: c.reward,
          genesis: c.first, circuit: c.circuit, rows: c.rows, cost: c.cost, steps: c.steps, reads: c.reads,
          released: c.released, principal: c.principal, bounty: c.bounty,
        },
      });
    }
    for (const c of s.cells ?? []) things.push({ kind: "identity", address: c.address, of: c });
    for (const a of s.agents ?? []) things.push({ kind: "agent", address: a.address, of: a });
    const key = names?.key_hex ?? studio?.key_hex;
    if (key) things.push({ kind: "directory", address: key, names, studio });
    if (layers?.child) things.push({ kind: "child", address: layers.child.address, of: layers.child, holder: layers.holder });
    return { network, things, markets, house: markets?.house ?? null, silent };
  });
  // Earlier fronts do not serve /evm. Never delay unrelated account pages on it.
  const [evmData, { refetch: refreshEvm }] = createResource(
    () => chain.network() && chain.state() ? chain.url() + "/" + chain.state()!.batches : undefined,
    async () => ({ network: chain.network(), view: await asked<EvmView>(chain.node(), "/evm").catch(() => null) }),
  );
  const evm = () => evmData.latest?.network === chain.network() ? evmData.latest?.view : undefined;
  // The issuer can be unavailable while the account index is complete.
  const [desk, { refetch: refreshIssuer }] = createResource(
    () => chain.network() && chain.runs().credentials && chain.state() ? chain.url() + "/" + chain.state()!.batches : undefined,
    async (_, { value }: { value: { network: ReturnType<Chain["network"]>; result: NodeDesk | { error: string } } | undefined }) => {
      const network = chain.network();
      // One reading that fails leaves what was read last: a page that is emptied for it loses the visitor's form, and what came of a vote or a claim.
      try { return { network, result: await chain.node().credentials() }; }
      catch (e) { return value?.network === network && value && !("error" in value.result) ? value : { network, result: { error: said(e) } }; }
    },
  );
  const issuerResult = () => desk.latest?.network === chain.network() ? desk.latest?.result : undefined;
  const issuer = () => { const d = issuerResult(); return d && !("error" in d) ? d : undefined; };
  // Keep the current list across batches, never across node switches or reconnects.
  const current = () => got.latest?.network === chain.network() ? got.latest : undefined;
  // /state does not enumerate Vault descriptors. Keep only descriptors
  // matched to checked account openings in this tab and on this connection.
  const [known, setKnown] = createSignal<{ network: ReturnType<Chain["network"]>; entries: Treasury[] }>();
  const treasuries = () => known()?.network === chain.network() ? known()?.entries ?? [] : [];
  function rememberTreasury(of: Treasury) {
    setKnown({ network: chain.network(), entries: [...treasuries().filter(t => t.address !== of.address), of] });
  }
  // Nor does it list wallets of three devices: a wallet's terms are with its devices. These are the ones that the wallet in this browser keeps.
  const [kept, setKept] = createSignal<{ network: ReturnType<Chain["network"]>; entries: readonly Kept[] }>();
  const wallets = () => kept()?.network === chain.network() ? kept()?.entries ?? [] : [];
  function rememberWallets(entries: readonly Kept[]) {
    setKept({ network: chain.network(), entries });
  }
  const all = createMemo<Thing[]>(() => [
    ...wallets().map(of => ({ kind: "devices" as const, address: of.address, of })),
    ...treasuries().map(of => ({ kind: "treasury" as const, address: of.address, of })),
    ...current()?.things ?? [],
    ...(evm()?.accounts ?? []).map(of => ({ kind: "evm" as const, address: of.address, of })),
  ]);
  const by = createMemo(() => new Map(all().map(t => [t.address, t])));
  const named = createMemo(() => {
    const m = new Map<string, { thing: Thing; ref: Ref }[]>();
    for (const thing of all()) for (const ref of refs(thing)) {
      const entries = m.get(ref.address);
      if (entries) entries.push({ thing, ref });
      else m.set(ref.address, [{ thing, ref }]);
    }
    return m;
  });
  return {
    /** Every thing, in the order of `KINDS`. */
    all, rememberTreasury, rememberWallets, markets: () => current()?.markets, evm, refreshEvm, issuer, issuerResult, refreshIssuer, issuerLoading: () => desk.loading,
    /** Whether the list was read at all yet. */
    read: () => current() !== undefined,
    loading: () => got.loading,
    retry: () => void refetch(),
    /** What did not answer when it was asked: of those nothing is known, which is not that there is none. */
    silent: () => current()?.silent ?? [],
    /** The thing that lives at an address in hex. */
    at: (address: string) => by().get(address),
    /** Where an address is named by things, and as what. */
    held: (address: string) => named().get(address) ?? [],
    /** The account that the network makes its markets with. */
    house: () => current()?.house ?? null,
  };
}

const made = new WeakMap<Chain, Directory>();
let last: Directory | undefined;
/** The things of the network that a page reads, read again when it has a new batch. */
export function directory(chain: Chain): Directory {
  let d = made.get(chain);
  if (!d) made.set(chain, d = createRoot(() => make(chain)));
  return last = d;
}
/** These services share a single account. The presence of a read endpoint
 * or a proof for another service on that account does not authorize writes. */
export function directoryWrite(chain: Chain, venue: DirectoryService): boolean {
  if (!chain.runs().proved || chain.status()?.settled_by !== "proof") return false;
  const account = directory(chain).all().find(t => t.kind === "directory");
  return directoryProof(chain.state(), account?.address, venue);
}

/** What an address is called, where the list has been read and knows it. A page has one network. */
export function accountHref(address: string): string {
  const item = last?.at(address);
  return item ? objectHref(item) : "#/network/account/" + base58(address);
}
export function called(address: string): string | undefined {
  const t = last?.at(address);
  return t ? nameOf(t) : last?.house() === address ? "The house" : undefined;
}

/** Read only on the Chains page or for a chain search. The reply contains full histories. */
export async function chainHeads(chain: Chain) {
  const network = chain.network(), data = await asked<{ followed_hex: string } | null>(chain.node(), "/chains");
  return { network, rows: data ? followed(data.followed_hex) : [] };
}

export type RecordSpan = { id: string; chain: string; parents?: number;
  finality?: { slot: bigint; committee: string; next?: string }; genesis?: string; recorded: number; newest?: bigint; hash?: string };

/** Display the heights and hashes the node reports, without asserting finality.
 * Mirrors Followed::write (chains.rs), Light::write (chain_heads.rs) and
 * Blocks/Slots::write (market_evidence.rs). Skip large tables instead of retaining each record. */
export function followed(hex: string): RecordSpan[] {
  const r = new Reader(hex), spans: RecordSpan[] = [];
  const check = (valid: boolean) => { if (!valid) throw new Error("Unrecognized chain record format."); };
  const present = () => { const tag = r.u8(); check(tag <= 1); return tag === 1; };
  for (let remaining = r.u32(); remaining > 0; remaining--) {
    const id = r.u64(), length = r.u32(), recorded = r.u32();
    const chain = id === 1n ? "Ethereum" : id === 8453n ? "Base" : id === 4663n ? "Robinhood Chain" : "EVM chain " + id;
    check(length === 4 + recorded * 72);
    const span: RecordSpan = { id: "evm-" + id, chain, recorded };
    if (recorded) {
      r.take((recorded - 1) * 72);
      span.newest = r.u64(); span.hash = r.hex(32);
      r.take(32);
    }
    span.parents = r.u32();
    r.take(span.parents * 40);
    if (present()) {
      span.finality = { slot: r.u64(), committee: r.hex(32) };
      if (present()) span.finality.next = r.hex(32);
    }
    spans.push(span);
  }
  for (let remaining = r.u32(); remaining > 0; remaining--) {
    const genesis = base58(r.hex(32)), length = r.u32(), end = r.at + length;
    const span: RecordSpan = { id: "solana-" + genesis, chain: "Solana", genesis, recorded: r.u32() };
    for (let i = 0; i < span.recorded; ++i) {
      const n = r.u32();
      if (i + 1 === span.recorded) {
        check(n >= 48 && new TextDecoder().decode(r.take(8)) === "SOLANCH2");
        span.newest = r.u64();
        span.hash = base58(r.hex(32));
        r.take(n - 48);
      } else r.take(n);
    }
    check(r.at === end);
    spans.push(span);
  }
  check(!r.left);
  return spans;
}

/** Public records belong to an endpoint, never to an invented ledger address. */
export type ProofJob = ProofTask & { work?: ProofWork };
export type Slab = { slab: number; epoch?: string; registered?: number; given?: number; wanted: boolean };
export const doors = ["faucet", "poll", "pool"] as const;
export type Door = typeof doors[number];
export const doorNames = { faucet: "Faucet", poll: "Poll", pool: "Gated pool" };
export type PublicRecord =
  | { kind: "job"; of: ProofJob }
  | { kind: "prover"; id: number }
  | { kind: "slab"; of: Slab }
  | { kind: "order"; of: WindowOrder }
  | { kind: "chain"; of: RecordSpan }
  | { kind: "door"; id: Door }
  | { kind: "issuer"; of: NodeDesk };

const jobNames: Record<string, string> = {
  committee: "Committee proof", alone: "Single batch", child: "Batch for folding",
  fold: "Combine proofs", root: "Root proof",
};
const jobId = (j: ProofTask) => [j.what, j.first, j.last].join("-");
export function recordLink(t: PublicRecord): { text: string; href: string } {
  switch (t.kind) {
    case "job": return { text: jobNames[t.of.what] ?? t.of.what, href: "#/network/provers/job/" + jobId(t.of) };
    case "prover": return { text: "Prover " + t.id, href: "#/network/provers/peer/" + t.id };
    case "slab": return { text: "Slab " + t.of.slab, href: "#/network/sealed/slab/" + t.of.slab };
    case "order": return { text: "Private order " + short(t.of.intent), href: "#/network/sealed/order/" + t.of.intent };
    case "chain": return { text: t.of.chain, href: "#/network/chains/" + t.of.id };
    case "door": return { text: doorNames[t.id], href: "#/apps/credentials/" + t.id };
    case "issuer": return { text: "Issuer era " + t.of.era, href: "#/apps/credentials/era/" + t.of.era };
  }
}

/** A lease can also occur in the last request. Only count a given task once. */
export function proofJobs(status: Status | undefined): ProofJob[] {
  const jobs = new Map<string, ProofJob>();
  for (const work of status?.proving ?? []) jobs.set(jobId(work), { ...work, work });
  for (const task of status?.to_prove ?? []) if (!jobs.has(jobId(task))) jobs.set(jobId(task), task);
  return [...jobs.values()];
}

export function ticketSlabs(status: Status | undefined, pinned: boolean): Slab[] {
  const t = status?.ticket_slabs;
  const rows = new Map<number, Slab>();
  if (pinned || t) rows.set(0, { slab: 0, wanted: false, ...(t && { given: t.first_given }) });
  for (const s of t?.slabs ?? []) rows.set(s.slab, { ...s, wanted: false });
  for (const s of t?.wanted ?? []) rows.set(s.slab, { ...rows.get(s.slab), ...s, wanted: true });
  return [...rows.values()];
}
