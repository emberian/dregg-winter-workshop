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

export type Thing =
  | { kind: "notes"; address: string; of: NonNullable<NodeState["of"]>; cleared: NodeState["cleared"]; waiting: number }
  | { kind: "pool"; address: string; holds: { lamports: string; tokens: string } | null; asset: string }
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
export const KINDS: Record<Kind, { one: string; many: string; is: string; at: string; act: string }> = {
  notes: { one: "Shielded account", many: "Shielded account", is: "Every private note is a leaf of this one account. Who holds which is not in it.", at: "cash", act: "Swap privately" },
  pool: { one: "Public pool", many: "Public pool", is: "SOL and the token at one price, which each trade moves.", at: "cash", act: "Swap" },
  clmm: { one: "Concentrated pool", many: "Concentrated pool", is: "Liquidity that its owners put between two prices each.", at: "markets", act: "Trade or add a range" },
  book: { one: "Order book", many: "Order books", is: "Offers of its makers at their prices, taken from the best one on.", at: "markets", act: "Take or leave an offer" },
  hall: { one: "Hall of baskets", many: "Hall of baskets", is: "Orders on bundles of goods, which meet at one price a good in each batch of the hall.", at: "markets", act: "Order a bundle" },
  store: { one: "Store of the hall", many: "Stores of the hall", is: "Where the hall keeps one of its goods.", at: "markets", act: "Order a bundle" },
  claims: { one: "Market of claims", many: "Markets of claims", is: "Claims that add up to what a set of them costs, paid by a number that the ledger reads.", at: "claims", act: "Buy or sell a claim" },
  contract: { one: "Contract with a bounty", many: "Contracts with a bounty", is: "It pays whoever shows a cheaper circuit for what it does.", at: "optimize", act: "Offer an improvement" },
  identity: { one: "Account with a replaceable verifier", many: "Accounts with a replaceable verifier", is: "Its verifier can be replaced by one that a proof shows to keep its terms.", at: "optimize", act: "Offer a verifier" },
  agent: { one: "Agent", many: "Agents", is: "An account whose key is its terms. Nobody holds a secret of it.", at: "agents", act: "Write to it" },
  directory: { one: "Directory", many: "Directory", is: "The names that people took, and the generative pieces that were minted.", at: "names", act: "Take a name" },
  child: { one: "Ledger inside this one", many: "Ledgers inside this one", is: "A ledger of its own that settles here by its own proof.", at: "layers", act: "Send an account down" },
};

/** What a thing is called in a list that has its address beside it. */
export function label(t: Thing): string {
  switch (t.kind) {
    case "book": return t.of.house ? "The house's order book" : "A maker's order book";
    case "store": return "Store of " + t.good.name;
    case "claims": return t.of.name;
    case "contract": return "Contract";
    case "identity": return "Replaceable verifier";
    case "agent": return "Agent";
    case "child": return "Ledger " + t.of.number + " inside this one";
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
    case "notes": return `${some((t.of as { leaves?: unknown[] }).leaves?.length ?? 0, "note")}, ${count(t.of.spent.length)} spent, ${some(t.waiting, "offer")} waiting`;
    case "pool": return t.holds ? `${sol(t.holds.lamports)} and ${token(t.holds.tokens)}` : "Empty";
    case "clmm": return `${some(t.of.ranges.length, "range")} of ${some(new Set(t.of.ranges.map(r => r.owner)).size, "owner")}`;
    case "book": return `${some(t.of.slots.filter(s => s.maker !== 0 && s.qty !== "0").length, "offer")} of ${some(t.of.makers.length, "maker")}`;
    case "hall": return `${some(t.of.market.goods.length, "good")}, ${some(t.of.waiting.length, "order")} waiting, batch ${t.of.batch}`;
    case "store": return t.good.name;
    case "claims": return t.of.outcome ? "Over" : `Open, ${some(t.of.hall?.waiting.length ?? 0, "order")} waiting`;
    case "contract": return `${sol(t.of.bounty)} of bounty left, ${count(BigInt(t.of.cost))} rows now`;
    case "identity": return t.of.store === "opened" ? "Its state is public" : "Its state is committed";
    case "agent": return `${some(Number(t.of.episodes), "episode")}, ${some(t.of.inbox.length, "letter")} waiting`;
    case "directory": return `${some(t.names?.names ?? 0, "name")}, ${some(t.studio?.pieces ?? 0, "piece")}`;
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
  type Got = { things: Thing[]; house: string | null; silent: Source[] };
  const [got] = createResource(() => chain.network() && chain.state() ? chain.url() + " " + chain.state()!.batches : undefined, async (): Promise<Got> => {
    const node = chain.node(), s = chain.state()!, runs = chain.runs(), silent: Source[] = [], things: Thing[] = [];
    const from = <T,>(has: boolean, ask: () => Promise<T>, what: Source): Promise<T | null> => has ? ask().catch(() => { silent.push(what); return null; }) : Promise.resolve(null);
    const [markets, names, studio, layers] = await Promise.all([from(runs.markets, () => node.markets(), "the markets"), from(runs.names, () => node.names(), "the directory"),
      from(runs.studio, () => node.studio(), "the studio"), from(runs.layers, () => asked<Layers>(node, "/layers"), "the ledgers inside")]);
    if (s.of) {
      things.push({ kind: "notes", address: s.of.account, of: s.of, cleared: s.cleared, waiting: s.window.length });
      things.push({ kind: "pool", address: s.of.pool.slice(0, 64), holds: s.pool, asset: s.of.asset });
    }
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
    return { things, house: markets?.house ?? null, silent };
  });
  const all = () => got.latest?.things ?? [];
  const by = createMemo(() => new Map(all().map(t => [t.address, t])));
  const named = createMemo(() => { const m = new Map<string, { thing: Thing; ref: Ref }[]>(); for (const thing of all()) for (const ref of refs(thing)) m.set(ref.address, [...m.get(ref.address) ?? [], { thing, ref }]); return m; });
  return {
    /** Every thing, in the order of `KINDS`. */
    all,
    /** Whether the list was read at all yet. */
    read: () => got.latest !== undefined,
    /** What did not answer when it was asked: of those nothing is known, which is not that there is none. */
    silent: () => got.latest?.silent ?? [],
    /** The thing that lives at an address in hex. */
    at: (address: string) => by().get(address),
    /** Where an address is named by things, and as what. */
    held: (address: string) => named().get(address) ?? [],
    /** The account that the network makes its markets with. */
    house: () => got.latest?.house ?? null,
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
