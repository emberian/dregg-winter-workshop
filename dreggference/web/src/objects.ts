// SPDX-License-Identifier: AGPL-3.0-or-later
// What a ledger keeps beside accounts that pay: the shielded account, pools, order books, the hall, markets of claims, contracts, verifiers that can be
// replaced, agents, the directory, a ledger inside this one. Each lives in an account of the ledger. Here they are one list by address, with the accounts
// that each one names, so that any page can say of an address what it is and what else is its. A kind of thing that the ledger gets is added here once.
// All of it is the node's word. What an account holds is checked where it is shown.
import { createMemo, createResource, createRoot } from "solid-js";
import type { Agent, ClaimMarket, Contract, Evolving, Markets, NodeNames, NodeState, NodeStudio } from "../wallet-ext/src/node";
import { type Chain, asked } from "./chain";
import { base58, count, short, sol, some, token } from "./format";

/** A ledger that settles in this one, as `GET /layers` shows it. */
export type Child = { number: number; address: string; batches: string; lamports: string; commitment: string; accounts: number; chain: string; waiting: number };
type Layers = { child: Child | null; holder: string };
/** /state can also include the separate pool for one-time keys (guide/trading). */
type ProvedPool = { account: string; asset: string; feeParts: string; lamports: string; tokens: string };

export type Thing =
  | { kind: "notes"; address: string; of: NonNullable<NodeState["of"]>; cleared: NodeState["cleared"]; waiting: number }
  | { kind: "pool"; address: string; holds: { lamports: string; tokens: string } | null; asset: string }
  | { kind: "proved"; address: string; holds: ProvedPool }
  | { kind: "clmm"; address: string; of: Markets["clmm"]; asset: string }
  | { kind: "book"; address: string; of: Markets["books"][number] }
  | { kind: "hall"; address: string; of: Markets["hall"] }
  | { kind: "store"; address: string; hall: string; good: { asset: string; name: string } }
  | { kind: "claims"; address: string; of: ClaimMarket }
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
  proved: { one: "Pool for one-time keys", many: "Pool for one-time keys", is: "The batch proof includes the proof of orders in this pool.", place: "markets", guide: "trading" },
  clmm: { one: "Concentrated pool", many: "Concentrated pool", is: "Each range supplies liquidity between its lower and upper prices.", place: "markets", guide: "trading" },
  book: { one: "Order book", many: "Order books", is: "Orders fill against offers in this book.", place: "markets", guide: "trading" },
  hall: { one: "Bundle hall", many: "Bundle hall", is: "Each batch clears orders for bundles at a single price per good.", place: "markets", guide: "trading" },
  store: { one: "Store account", many: "Store accounts", is: "The bundle hall holds one of its goods in this account.", place: "network", guide: "trading" },
  claims: { one: "Claim market", many: "Claim markets", is: "The outcome determines how the cost of a set is divided among its claims.", place: "markets", guide: "trading" },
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
  chain: ["Followed chain", "network/chains"], node: ["Node", "network/node"],
  wallet: ["Wallet", "you"], note: ["Private note", "you/notes"], link: ["Payment link", "you/pay"],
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
    default: return KINDS[t.kind].one;
  }
}
/** What a thing is called where nothing else says which one it is: with its address, where there may be several of its name. */
export function nameOf(t: Thing): string {
  const several = t.kind === "contract" || t.kind === "identity" || t.kind === "agent" || t.kind === "book" && !t.of.house;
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
    case "pool": return t.holds ? `${sol(t.holds.lamports)} and ${token(t.holds.tokens)}` : "Reserves unavailable";
    case "clmm": return `${some(t.of.ranges.length, "range")} from ${some(new Set(t.of.ranges.map(r => r.owner)).size, "owner")}`;
    case "book": return `${some(t.of.slots.filter(s => s.maker !== 0 && s.qty !== "0").length, "offer")} from ${some(t.of.makers.length, "maker")}`;
    case "hall": return `${some(t.of.market.goods.length, "good")}, ${some(t.of.waiting.length, "order")} waiting, batch ${t.of.batch}`;
    case "store": return "Asset " + t.good.asset;
    case "claims": return t.of.outcome ? "Settled" : t.of.hall ? `Open, ${some(t.of.hall.waiting.length, "order")} waiting` : "Awaiting outcome";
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
  type Got = { network: ReturnType<Chain["network"]>; things: Thing[]; house: string | null; silent: Source[] };
  const [got, { refetch }] = createResource(() => chain.network() && chain.state() ? chain.url() + " " + chain.state()!.batches : undefined, async (): Promise<Got> => {
    const network = chain.network(), node = chain.node(), s = chain.state()!, runs = chain.runs(), silent: Source[] = [], things: Thing[] = [];
    const from = <T,>(has: boolean, ask: () => Promise<T>, what: Source): Promise<T | null> => has ? ask().catch(() => { silent.push(what); return null; }) : Promise.resolve(null);
    const [markets, names, studio, layers] = await Promise.all([from(runs.markets, () => node.markets(), "the markets"), from(runs.names, () => node.names(), "the directory"),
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
      for (const c of markets.claims) things.push({ kind: "claims", address: c.of.address, of: c });
    }
    for (const c of s.contracts ?? []) things.push({ kind: "contract", address: c.address, of: c });
    for (const c of s.cells ?? []) things.push({ kind: "identity", address: c.address, of: c });
    for (const a of s.agents ?? []) things.push({ kind: "agent", address: a.address, of: a });
    const key = names?.key_hex ?? studio?.key_hex;
    if (key) things.push({ kind: "directory", address: key, names, studio });
    if (layers?.child) things.push({ kind: "child", address: layers.child.address, of: layers.child, holder: layers.holder });
    return { network, things, house: markets?.house ?? null, silent };
  });
  // Keep the current list across batches, never across node switches or reconnects.
  const current = () => got.latest?.network === chain.network() ? got.latest : undefined;
  const all = () => current()?.things ?? [];
  const by = createMemo(() => new Map(all().map(t => [t.address, t])));
  const named = createMemo(() => { const m = new Map<string, { thing: Thing; ref: Ref }[]>(); for (const thing of all()) for (const ref of refs(thing)) m.set(ref.address, [...m.get(ref.address) ?? [], { thing, ref }]); return m; });
  return {
    /** Every thing, in the order of `KINDS`. */
    all,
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
/** What an address is called, where the list has been read and knows it. A page has one network. */
export function called(address: string): string | undefined {
  const t = last?.at(address);
  return t ? nameOf(t) : last?.house() === address ? "The house" : undefined;
}
