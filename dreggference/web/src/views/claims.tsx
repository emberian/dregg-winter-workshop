// SPDX-License-Identifier: AGPL-3.0-or-later
// Markets whose claims add up: a loan nobody can be liquidated of, a price in tranches, ranges, and a forecast.
import { For, Show, createMemo, createResource, createSignal } from "solid-js";
import { OpenLink, PartitionOpen } from "./partition_open";
import { Dealer } from "./market_instruments";
import type { Chain } from "../chain";
import { TOKEN, TOKEN_PLACES, base58, count, decimal, said, sol, some, token, units } from "../format";
import { recordQuoteMs } from "../lens";
import { MarketClient } from "../lib/node";
import { unprovedNotice } from "../lib/settlement";
import { quoteCombinatorialHallLocal } from "../quoting";
import type { Session } from "../session";
import type { ClaimsToOpen } from "../../wallet-ext/src/ledger";
import type { Claim } from "../../wallet-ext/src/wallet";
import { type ClaimMarket, type ClaimOrder, type ClaimWatch, type ClaimsEnded, type Markets, U64 } from "../../wallet-ext/src/node";
import { Bar, Choice, Facts, Field, Go, Panel, Rows, TheoremChip, bad, doing, good } from "../ui";

const number = (m: ClaimMarket, n: string | bigint) => m.reads === "rule" ? count(BigInt(n)) : m.reads === "tokens_for_sol" ? `${token(n)} for one SOL` : `${sol(n)} for one ${TOKEN}`;
/** What kind of market it is, in a sentence. */
const about = (m: ClaimMarket) => {
  const s = m.of.shape;
  if ("loan" in s) return `Lenders are paid first from each set’s ${sol(m.of.q)} collateral, up to ${token(s.loan.owed.at(-1)!)} in total. The borrower gets the remainder.`;
  if ("tranches" in s) return "Legs pay in order, starting with the lowest tranche.";
  if ("ranges" in s) return "The leg matching the outcome receives the whole set price.";
  return "The legs nearest the final value share the payout.";
};
/** Numbers to show the legs at: around the one now, and where the market's own points are. */
const points = (m: ClaimMarket) => {
  if (m.watch.given) return m.of.legs.map((_, i) => BigInt(i));
  if (m.watch.asks.of === "touches") return [0n, 1n];
  const s = m.of.shape, now = BigInt(m.now ?? 0), own = "curve" in s ? [...new Set(s.curve.knots)].map(BigInt) : "loan" in s ? [] : "tranches" in s ? s.tranches.attach.map(BigInt) : "ranges" in s ? s.ranges.cuts.map(BigInt) : [];
  const all = own.length ? [...own.map(c => c * 99n / 100n), own.at(-1)! * 101n / 100n, now] : [40n, 60n, 80n, 100n, 125n, 160n].map(p => now * p / 100n);
  return [...new Set(all.map(String))].map(BigInt).sort((a, b) => a < b ? -1 : 1);
};

/** What a market's number says: a price, an answer, how often, or on condition of another question the leg that is paid. */
const came = (m: ClaimMarket, n: string | bigint) => m.watch.given ? m.of.legs[Number(n)] ?? "" : m.watch.asks.of === "touches" ? (BigInt(n) ? "Reached" : "Missed") : m.watch.asks.of === "within" ? `${n} times` : number(m, n);
/** A question about the price, in words. */
function asks(m: ClaimMarket, w: ClaimWatch): string {
  const when = w.count === 1 ? `at slot ${w.from}` : `from slot ${w.from} to ${w.until}, ${w.every === "1" ? "every slot" : `every ${w.every} slots`}`, a = w.asks;
  return a.of === "touches" ? `Price ${a.up ? "at or above" : "at or below"} ${number(m, BigInt(a.level))} ${when}`
    : a.of === "within" ? `Number of prices between ${number(m, BigInt(a.lo))} and ${number(m, BigInt(a.hi))} ${when}`
    : m.reads === "rule" ? `Value of the market rule ${when}`
    : `${{ last: "Last price", mean: "Average price", least: "Lowest price", most: "Highest price" }[a.of]} ${when}`;
}

export function ClaimsView(p: { closed: boolean; refresh: () => void; chain: Chain; session: Session; of: Markets; ready: boolean; address: string | null; at: string }) {
  const select = (address: string) => { location.hash = "#/markets/claims/" + base58(address); };
  if (p.address === null) return p.closed
    ? <PartitionOpen chain={p.chain} of={p.of} refresh={p.refresh} />
    : <Open session={p.session} of={p.of} opened={select} />;
  if (p.at.startsWith("hall/")) return <OpenLink chain={p.chain} of={p.of} />;
  const market = () => p.of.claims.find(c => c.of.address === p.address);
  const leg = () => {
    const match = /^(?:(?:leg|claim)\/)?(\d+)$/.exec(p.at);
    if (!match) return;
    const i = Number(match[1]);
    return market()?.of.legs[i] !== undefined ? i : undefined;
  };
  return <Show when={market()} fallback={<p class="empty" role="status">This claim market is unavailable.</p>}>
    {m => <Show when={!p.at || leg() !== undefined} fallback={
      <p class="empty">This leg is unavailable. <a href={"#/markets/claims/" + base58(m().of.address)}>View all legs</a></p>
    }>
      <OpenLink chain={p.chain} of={p.of} />
      <Show when={"curve" in m().of.shape || !!m().dealer}>
        <Dealer desk={{ chain: p.chain, session: p.session, get all() { return p.of; }, get claim() { return m().of.address; }, refresh: p.refresh }} market={m()} />
      </Show>
      <One closed={p.closed} chain={p.chain} session={p.session} of={m()} ready={p.ready} slot={BigInt(p.of.slot)} leg={leg()} />
    </Show>}
  </Show>;
}

/** A market of one's own on the pool's price. */
function Open(p: { session: Session; of: Markets; opened: (address: string) => void }) {
  type Kind = "touch" | "ranges" | "loan";
  const now = () => { const r = BigInt(p.of.clmm.sqrtPrice); return r ? (1_000_000_000n << 128n) / (r * r) : 0n; };
  const near = (percent: bigint) => decimal(now() * percent / 100n / 10_000n, TOKEN_PLACES - 4).replaceAll(",", "");
  const [kind, setKind] = createSignal<Kind>("touch"), [name, setName] = createSignal(""), [level, setLevel] = createSignal(near(95n)), [cuts, setCuts] = createSignal([90n, 100n, 110n].map(near).join(", "));
  const [owed, setOwed] = createSignal([6n, 8n].map(near).join(", ")), [price, setPrice] = createSignal("0.1"), [ahead, setAhead] = createSignal("10"), [times, setTimes] = createSignal("10"), [every, setEvery] = createSignal("1");
  const whole = (text: string, what: string, least: bigint, most: bigint) => { const n = units(text, 0); if (n === undefined || n < least || n > most) throw new Error(`${what}: a whole number from ${least} to ${most}.`); return n; };
  /** Amounts of the token, each over the one before. */
  const rising = (text: string, what: string) => {
    const l = text.split(",").map(x => units(x.trim(), TOKEN_PLACES));
    if (!l.length || l.length > 8 || l.some((n, i) => !n || i > 0 && n <= l[i - 1]!)) throw new Error(`${what}: up to eight amounts with commas between, each over the one before.`);
    return l as bigint[];
  };
  const made = (): ClaimsToOpen => {
    const q = units(price(), 9), watch = { every: whole(every(), "Slots between", 1n, 1_000n), count: Number(whole(times(), "How many batches", 1n, 64n)) };
    if (!q || q > 100_000_000_000n) throw new Error("Enter a set price above zero and up to 100 SOL.");
    const of = (title: string, legs: string[], shape: ClaimsToOpen["shape"], asks: ClaimsToOpen["watch"]["asks"]): ClaimsToOpen => {
      const named = name().trim() || title;
      if (new TextEncoder().encode(named).length > 48) throw new Error("Use a shorter name (48 UTF-8 bytes at most).");
      return { name: named, reads: "tokens_for_sol", legs, q, shape, watch: { ...watch, asks } };
    };
    if (kind() === "touch") {
      const at = units(level(), TOKEN_PLACES);
      if (!at || at === now()) throw new Error("Choose a positive price above or below the current price.");
      return of(`Whether SOL is ever at ${token(at)}`, ["It is not", "It is"], { kind: "ranges", cuts: [new U64(1n)] }, { of: "touches", up: at > now(), level: new U64(at) });
    }
    if (kind() === "ranges") {
      const l = rising(cuts(), "The prices"), t = l.map(x => decimal(x, TOKEN_PLACES));
      return of("Where the price is", [`Under ${t[0]}`, ...t.slice(1).map((x, i) => `${t[i]} to ${x}`), `${t.at(-1)} and over`], { kind: "ranges", cuts: l.map(x => new U64(x)) }, { of: "mean" });
    }
    const l = rising(owed(), "What is owed");
    return of("A loan on SOL", [...l.map((_, i) => l.length === 1 ? "Lender" : `Lender ${i + 1}`), "Borrower"], { kind: "loan", unit: new U64(1_000_000_000n), owed: l.map(x => new U64(x)) }, { of: "mean" });
  };
  const open = doing(async () => {
    const of = made(), start = whole(ahead(), "Begins after", 3n, 10_000n);
    let at = "";
    const said = await p.session.act(l => l.openClaims(of, start, a => { at = a; }));
    if (at) p.opened(at);
    return said;
  });
  return <div class="columns">
    <Panel title="Market terms" note="Anyone can trade in the market you create. Opening it is free.">
      <div class="form" onInput={open.clear}>
        <Choice name="Market type" of={[["touch", "Price target"], ["ranges", "Price ranges"], ["loan", "Loan on SOL"]]} value={kind()} set={setKind} />
        <Show when={kind() === "touch"}><Field name="Target price of SOL" unit={TOKEN} value={level()} set={setLevel} numeric help="Choose a target above or below the current price." /></Show>
        <Show when={kind() === "ranges"}><Field name="Price boundaries" unit={TOKEN} value={cuts()} set={setCuts} help="Separate prices with commas, lowest to highest." /></Show>
        <Show when={kind() === "loan"}><Field name="Cumulative debt per set" unit={TOKEN} value={owed()} set={setOwed} help="Enter the debt to the first lender, then the first two together, and so on. Separate amounts with commas." /></Show>
        <Field name="Set price" unit="SOL" value={price()} set={setPrice} numeric />
        <div class="pair"><Field name="Start after" unit="batches" value={ahead()} set={setAhead} numeric /><Field name="Observations" unit="batches" value={times()} set={setTimes} numeric /></div>
        <Field name="Slots between observations" value={every()} set={setEvery} numeric help={kind() === "touch" ? "The market ends as soon as an observation reaches or passes the target." : "The market settles at the average of all observed prices."} />
        <Field name="Market name (optional)" value={name()} set={setName} />
        <Show when={p.session.me()} fallback={<p class="empty"><a href="#/you">Open a wallet</a> to create this market.</p>}><Go of={open} name="Open market" busy="Opening market…" /></Show>
      </div>
    </Panel>
    <div class="stack">
      <Panel title="Settlement" note="Each node reads the concentrated pool’s price from the ledger at the slots you choose. A single trade can move that price.">
        <Facts of={[
          ["Price source", <a href={"#/markets/clmm/" + base58(p.of.clmm.address)}>Concentrated pool</a>],
          ["Current price", now() ? token(now()) + " per SOL" : "Unavailable"],
          ["Price per set", units(price(), 9) ? sol(units(price(), 9)!) : "Enter a price"],
        ]} />
        <p class="fine">{kind() === "loan" ? "The set backs the loan. Lenders are paid first, then the borrower receives any remaining collateral." : "A set includes one claim on every outcome. The winning claim receives the whole set price."} <a href="#/docs/markets">Settlement rules</a></p>
      </Panel>
    </div>
  </div>;
}

function One(p: { closed: boolean; chain: Chain; session: Session; of: ClaimMarket; ready: boolean; slot: bigint; leg: number | undefined }) {
  const m = () => p.of, address = () => m().of.address, over = () => m().outcome !== null;
  /** Batches until the last one that it looks at. One is made when somebody sends something, and not by the clock. */
  const left = () => { const last = [m().watch, ...(m().watch.given ? [m().watch.given!.watch] : [])].reduce((a, w) => BigInt(w.until) > a ? BigInt(w.until) : a, 0n) - p.slot; return last > 0n ? last : 0n; };
  const early = () => m().watch.asks.of === "touches" && !m().watch.given;
  // Each batch replaces the market object, even when none of its notes changed.
  // Avoid restarting a long scan for every unrelated batch. A new wallet, vault
  // or market must never inherit the previous scan, including during a refresh.
  const source = createMemo(() => {
    const owner = p.session.me()?.publicKey, network = p.chain.network();
    if (!owner || !network) return;
    return { owner, network, market: address(), notes: m().notes, sets: m().sets, over: over() };
  }, undefined, { equals: (a, b) => a?.owner === b?.owner && a?.network === b?.network &&
    a?.market === b?.market && a?.notes === b?.notes && a?.sets === b?.sets && a?.over === b?.over });
  const [mine, { refetch }] = createResource(source, async key => {
    try { return { key, claims: await p.session.ledger().claimsIn(key.market) }; }
    catch (e) { return { key, error: said(e) }; }
  });
  const held = () => {
    const l = mine.latest, now = source();
    return l && now && l.key.owner === now.owner && l.key.network === now.network && l.key.market === now.market ? l : undefined;
  };
  const legs = createMemo(() => { const l = good(held())?.claims ?? []; return m().of.legs.map((name, leg) => ({ name, leg, notes: l.filter((c: Claim) => c.leg === leg).map((c: Claim) => BigInt(c.amount)) })); });
  const most = (l: readonly bigint[]) => l.reduce((a, b) => b > a ? b : a, 0n), sum = (l: readonly bigint[]) => l.reduce((a, b) => a + b, 0n);
  // A whole set comes of one note of each leg.
  const whole = () => legs().reduce<bigint | undefined>((a, l) => { const n = most(l.notes); return a === undefined || n < a ? n : a; }, undefined) ?? 0n;
  const [table, { refetch: retryPayouts }] = createResource(() => ({ address: address(), at: points(m()) }), q => p.chain.node().marketQuote<{ pays: string[][] }>({ venue: "claims", address: q.address, at: q.at.map(x => new U64(x)) }).then(r => ({ at: q.at, pays: r.pays })).catch(e => ({ error: (e as Error).message })));

  const [sets, setSets] = createSignal("1"), [from, setFrom] = createSignal<"open" | "note">("open");
  const many = () => { const n = units(sets(), 0); return n && n < 1_000_000n ? n : undefined; };
  /** Whether the public account has less than the sets cost with the fee. */
  const short = () => { const a = good(p.session.view()?.account), n = many(); return from() === "open" && !!n && !!a && BigInt(a.lamports) < n * BigInt(m().of.q) + 5_000n; };
  const make = doing(async () => {
    const n = many();
    if (!n) throw new Error("Enter a whole number of sets.");
    const said = await p.session.act(l => l.claimSets(address(), n, m().of.legs.map(() => null), from() === "note"));
    setSets("1"); void refetch(); return said;
  });
  const [back, setBack] = createSignal("1");
  const giveBack = doing(async () => {
    const n = units(back(), 0);
    if (!n || n > whole()) throw new Error(`You can give back up to ${some(Number(whole()), "set")}.`);
    try { return await p.session.act(l => l.claimBack(address(), n)); }
    finally { await refetch(); }
  });

  return <div class="columns">
    <div class="stack">
      <Panel title="Settlement terms">
        <Facts of={[
          ["Rule", asks(m(), m().watch)],
          ...(m().watch.given ? [["Condition", `${asks(m(), m().watch.given!.watch)}. Otherwise the last leg receives the set price.`] as [string, string]] : []),
          ...(m().outcome ? [["Outcome", m().outcome!.number === null ? "Deadline missed. Each leg gets an equal share." : came(m(), m().outcome!.number!)] as [string, string]] : []),
          ["Current value", m().now === null ? "Unknown until settlement" : number(m(), m().now!)],
          ["Price per set", sol(m().of.q)],
        ]} />
        <Show when={!over()}><p class="fine">
          {left() === 0n ? "Waiting for settlement." : <>Last observation in {some(Number(left()), "batch", "batches")}{early() ? ", sooner if the target is reached" : ""}. Batches advance with activity.</>}
          {" "}<a href="#/docs/markets">How settlement works</a>
        </p></Show>
      </Panel>
      <Show when={p.leg !== undefined}>
        <p>Selected leg <strong>{m().of.legs[p.leg!]}</strong>. <a href={"#/markets/claims/" + base58(address())}>View all legs</a></p>
      </Show>
      <Panel title="Payout per leg" note={about(m())}>
        <Show when={bad(table.latest)}>{e => <p class="outcome" data-is="failed" role="alert">
          Could not load payout scenarios. {e()} <button type="button" class="text" disabled={table.loading} onClick={() => void retryPayouts()}>Try again</button>
        </p>}</Show>
        <Show when={table.loading && !table.latest && !over()}><p class="empty" role="status">Loading payouts…</p></Show>
        <Show when={m().outcome || good(table.latest)}>
          <div class="scroll"><table classList={{ stacks: m().of.legs.length > 2 }}>
            <thead><tr><th>Outcome</th><For each={m().of.legs}>{(l, i) =>
              <th class="n"><a href={"#/markets/claims/" + base58(address()) + "/leg/" + i()}>{l}</a></th>
            }</For></tr></thead>
            <tbody>
              <Show when={m().outcome}>{o => <tr data-here>
                <td data-name="Outcome">Actual</td><For each={o().pays}>{(x, i) => <td data-name={m().of.legs[i()]} class="n">{sol(x)}</td>}</For>
              </tr>}</Show>
              <For each={good(table.latest)?.pays}>{(row, i) => <tr>
                <td data-name="Outcome">{came(m(), good(table.latest)!.at[i()]!)}</td><For each={row}>{(x, j) => <td data-name={m().of.legs[j()]} class="n">{sol(x)}</td>}</For>
              </tr>}</For>
            </tbody>
          </table></div>
        </Show>
      </Panel>
    </div>
    <div class="stack">
      <Show when={m().of.hall && m().hall}><Trade closed={p.closed} slot={p.slot} leg={p.leg} chain={p.chain} session={p.session} of={m()} ready={p.ready} over={over()} done={() => void refetch()} /></Show>
      <Show when={!p.closed && !over()}><Panel title="Make sets" note="Each set gives you one claim on every leg. Return a complete set for its original price, even after settlement.">
        <div class="form">
          <Field name="Number of sets" value={sets()} set={setSets} numeric />
          <Choice name="Pay from" of={[["open", "Your account"], ["note", "A private note"]]} value={from()} set={setFrom} />
          <p class="fine">{from() === "note" ? "Everybody sees that sets were made, and neither who paid nor who has the legs." : "Everybody sees that your account paid for sets, and not who has the legs."} The proof is made on this device.</p>
          <Show when={many()}>{n => <p class="quote">Total <b>{sol(n() * BigInt(m().of.q))}</b> plus a 0.000005 SOL fee.</p>}</Show>
          <Show when={p.ready || (from() === "note" && p.session.me())} fallback={<p class="empty"><a href="#/you">Open your account</a> first.</p>}><Go of={make} name={short() ? "Not enough SOL" : "Make sets"} busy="Proving on this device…" disabled={short()} /></Show>
        </div>
      </Panel></Show>
      <Panel title="Your claims" note="Only this wallet can read whose they are, until you redeem one.">
        <Show when={p.session.me()} fallback={<p class="empty"><a href="#/you">Open your wallet</a> to see your claims.</p>}>
          <Show when={!bad(held())} fallback={<p class="outcome" data-is="failed" role="alert">{bad(held())} <button type="button" class="text" disabled={mine.loading} onClick={() => void refetch()}>Try again</button></p>}>
            <Show when={legs().some(l => l.notes.length && (p.leg === undefined || p.leg === l.leg))} fallback={<p class="empty">{mine.loading ? "Looking through the notes…" : "No matching claims in this wallet."}</p>}>
              <ul class="log"><Rows each={legs().filter(l => l.notes.length && (p.leg === undefined || p.leg === l.leg))} by={l => String(l.leg)}>{l => <Leg closed={p.closed} session={p.session} of={m()} leg={l.leg} name={l.name} has={sum(l.notes)} most={most(l.notes)} reading={mine.loading || giveBack.state().is === "busy"} done={() => void refetch()} />}</Rows></ul>
              <Show when={!p.closed && !over()}><p class="fine">The ledger ends the market {left() === 0n ? "with one of the next batches" : `after ${some(Number(left()), "more batch", "more batches")}`}. Then you can redeem them here.</p></Show>
              <Show when={!p.closed && whole() > 0n}><div class="form"><Field name={`Give sets back, up to ${count(whole())}`} value={back()} set={setBack} numeric /><Go of={giveBack} name={`Give back for ${sol(m().of.q)} each`} busy="Proving on this device…" disabled={mine.loading} quiet /></div></Show>
            </Show>
          </Show>
        </Show>
      </Panel>
    </div>
  </div>;
}

/** `partition_hall::MOST_SETS`. */
const MOST_SETS = 1n << 20n;
/** Orders for the legs, and for legs that are next to each other, at one price a leg (PartitionHall Walrasian clearing). */
function Trade(p: { closed: boolean; slot: bigint; chain: Chain; session: Session; of: ClaimMarket; ready: boolean; over: boolean; leg: number | undefined; done: () => void }) {
  const terms = () => p.of.of.hall!, hall = () => p.of.hall!, legs = () => p.of.of.legs, me = () => p.session.me()?.publicKey, level = () => BigInt(terms().level);
  const setQ = () => BigInt(p.of.of.q);
  const named = ([a, b]: readonly [number, number]) => legs().slice(a, b + 1).join(" + ");
  // All legs together are a set, which anybody makes and gives back at its price.
  const runs = () => legs().flatMap((_, a) => legs().slice(a).map((_, i) => [a, a + i] as const)).filter(([a, b]) => b - a + 1 < legs().length).sort((x, y) => (x[1] - x[0]) - (y[1] - y[0]));
  const [sell, setSell] = createSignal(false), [what, setWhat] = createSignal(p.leg === undefined ? "0-0" : `${p.leg}-${p.leg}`), [lots, setLots] = createSignal("1"), [limit, setLimit] = createSignal("50"), [note, setNote] = createSignal(false);
  const basket = () => { const [a, b] = what().split("-").map(Number); return [a!, b!] as [number, number]; }, noted = () => note() && !sell();
  const many = () => { const x = units(lots(), 0); return x && x <= BigInt(hall().most) ? x : undefined; }, at = () => { const x = units(limit(), 0); return x && x < BigInt(terms().levels) ? x : undefined; };
  const slotsLeft = () => {
    const closes = BigInt(hall().closes);
    return closes > p.slot ? closes - p.slot : 0n;
  };
  const localClaimQuote = createMemo(() => {
    const n = many(), l = at();
    if (!n || !l || p.over) return undefined;
    const h = hall(), lotSize = BigInt(terms().lot);
    if (lotSize <= 0n) return undefined;
    const resting = h.waiting.filter(w => w.batch === h.batch).map(w => ({
      sell: w.sell,
      basket: w.basket,
      limitLamports: BigInt(w.limit) * level(),
      lots: BigInt(w.lots),
    }));
    // Each lot of the venue makes or takes back `lotSize` sets, and it does up to as many of either as `partition_hall::market` says. A bound of the sets
    // there are would never be met by claims that exist, and where it was it would move the prices off a set's.
    const res = quoteCombinatorialHallLocal(
      legs().length,
      [{ sell: sell(), basket: basket(), limitLamports: l * level(), lots: n, isCandidate: true }, ...resting],
      { setPriceLamports: setQ() * lotSize, maxSets: MOST_SETS, preSets: MOST_SETS },
    );
    recordQuoteMs(res.quoteMs);
    return res;
  });
  const [nodeQuote, setNodeQuote] = createSignal<{ key: string; prices: string[]; filled: string; orders: number }>();
  const quoteKey = () => JSON.stringify([p.chain.url(), p.of.of.address, hall().batch, hall().waiting.length, sell(), what(), lots(), limit()]);
  const checkNodeQuote = doing(async () => {
    const n = many(), l = at(), key = quoteKey();
    if (!n || !l) throw new Error("Enter a valid quantity and limit first.");
    const res = await new MarketClient(p.chain.node()).claimHall(p.of.of.address, basket(), sell(), l, n);
    if (quoteKey() === key) setNodeQuote({ key, ...res });
    return `Node quote: ${count(BigInt(res.filled))} of ${count(n)} filled across ${some(res.orders, "order")}.`;
  });
  const pricePrefix = createMemo(() => {
    const prefix = [0n];
    for (const price of localClaimQuote()?.pricesLamports ?? []) prefix.push(prefix[prefix.length - 1]! + price);
    return prefix;
  });
  const slicePrice = ([a, b]: readonly [number, number]) => {
    const prefix = pricePrefix();
    return b + 1 < prefix.length ? prefix[b + 1]! - prefix[a]! : undefined;
  };
  const pctOfSet = (lamports: bigint) => {
    const q = setQ();
    return q > 0n ? decimal(lamports * 10000n / q, 2) + "%" : "–";
  };
  const displayPrices = createMemo(() => {
    const local = localClaimQuote()?.pricesLamports;
    if (local?.length === legs().length) return { label: "Estimated clearing", prices: local };
    const last = hall().last?.prices;
    if (last?.length === legs().length) return { label: "Last cleared", prices: last.map(BigInt) };
    return undefined;
  });
  const place = doing(async () => {
    const n = many(), l = at();
    if (!n) throw new Error(`Enter a whole number from 1 to ${hall().most}.`);
    if (!l) throw new Error(`Enter a whole number of hundredths of a set, up to ${terms().levels - 1}.`);
    const said = await p.session.act(x => x.claimOrder(p.of.of.address, sell(), basket(), l, n, noted()));
    p.done(); return said;
  });
  const order = (o: ClaimOrder) => `${o.sell ? "Sell" : "Buy"} ${o.lots} of ${named(o.basket)}, ${o.sell ? "from" : "up to"} ${sol(BigInt(o.limit) * level())} each`;
  const mine = () => hall().ended.filter(d => d.owner === me());
  const say = () => {
    const got = localClaimQuote();
    if (!many()) return `Enter a quantity from 1 to ${hall().most}.`;
    if (!at()) return `Enter a whole percentage from 1 to ${terms().levels - 1}.`;
    if (!got) return "Quote unavailable.";
    return got.candidateFilledLots === 0n ? "No fill at this limit with the current orders."
      : <>Estimated fill <b>{count(got.candidateFilledLots)} of {count(many()!)}</b> at <b>{sol(got.candidateBundlePriceLamports)}</b> each ({pctOfSet(got.candidateBundlePriceLamports)})</>;
  };
  return <Panel class="market-desk hall-desk" title={p.over ? "PartitionHall — final orders" : "PartitionHall — combinatorial trading"}
    side={<Show when={!p.over}><small>Batch {hall().batch} · {slotsLeft() === 0n ? "resolving next batch" : `${some(Number(slotsLeft()), "slot")} to close (slot ${hall().closes})`}</small></Show>}
    note={p.over ? "Trading has closed." : `Walrasian batch clearing: one price per outcome leg across all interval bundles, summing to ${sol(setQ())} per complete set.`}>
    <Show when={displayPrices()}>{dp =>
      <div class="prob-strip" aria-label={dp().label + " outcome prices"}>
        <div class="desk-line"><strong>{dp().label} prices</strong><span>Sum {sol(dp().prices.reduce((a, b) => a + b, 0n))}</span></div>
        <For each={legs()}>{(name, i) => {
          const price = () => dp().prices[i()] ?? 0n;
          const share = () => setQ() > 0n ? Number(price() * 1000n / setQ()) / 1000 : 0;
          return <div class="prob-row">
            <span>{name}</span>
            <Bar of={Math.max(0, Math.min(1, share()))} />
            <span class="n">{sol(price())} ({pctOfSet(price())})</span>
          </div>;
        }}</For>
      </div>
    }</Show>
    <Show when={p.closed && !p.over}><p class="fine" role="status">{unprovedNotice("trading in this PartitionHall")}</p></Show>
    <Show when={!p.over && !p.closed}>
      <div class="form" onInput={place.clear}>
        <Choice name="Side" of={[["buy", "Buy"], ["sell", "Sell"]]} value={sell() ? "sell" : "buy"} set={v => setSell(v === "sell")} />
        <Show when={p.leg === undefined} fallback={<p>Leg <strong>{named(basket())}</strong></p>}>
        <Show when={legs().length > 3} fallback={<Choice name="Legs" of={runs().map(r => [r.join("-"), named(r)] as const)} value={what()} set={setWhat} />}>
          <label class="field">Legs
            <select onChange={e => setWhat(e.currentTarget.value)}>
              <For each={runs()}>{r => <option value={r.join("-")} selected={what() === r.join("-")}>{r[1] - r[0] > 1 ? legs()[r[0]] + " through " + legs()[r[1]] : named(r)}</option>}</For>
            </select>
            <Show when={basket()[1] > basket()[0]}><small>{named(basket())}</small></Show>
          </label>
        </Show>
        </Show>
        <div class="pair"><Field name="Quantity" value={lots()} set={setLots} numeric /><Field name={sell() ? "Minimum price each" : "Maximum price each"} unit="% of set" value={limit()} set={setLimit} numeric /></div>
        <Show when={!sell()}><Choice name="Pay from" of={[["open", "Your account"], ["note", "A private note"]]} value={note() ? "note" : "open"} set={v => setNote(v === "note")} /></Show>
        <p class="quote" role="status">{say()}</p>
        <Go of={checkNodeQuote} name="Verify quote with node" disabled={!many() || !at() || p.chain.link().is !== "up"} quiet />
        <Show when={nodeQuote()?.key === quoteKey() && nodeQuote()}>{nq =>
          <Facts of={[
            ["Node estimated fill", `${count(BigInt(nq().filled))} of ${count(many() ?? 0n)}`],
            ["Orders in batch", String(nq().orders)],
            ["Node clearing prices", nq().prices.map((x, i) => `${legs()[i]}: ${sol(x)}`).join(" · ")],
          ]} />
        }</Show>
        <Show when={localClaimQuote()}>{q => <>
          <details class="chapter">
            <summary>Compare combinatorial slices</summary>
            <p class="fine">Select any interval slice to update your order.</p>
            <div class="scroll">
              <table>
                <thead><tr><th>Outcome slice</th><th class="n">Price</th><th class="n">% of set</th></tr></thead>
                <tbody><For each={runs()}>{r => {
                  const pr = () => slicePrice(r);
                  return <tr>
                    <td><button type="button" aria-pressed={what() === r.join("-")} onClick={() => setWhat(r.join("-"))}>{named(r)}</button></td>
                    <td class="n">{pr() !== undefined ? sol(pr()!) : "–"}</td>
                    <td class="n">{pr() !== undefined ? pctOfSet(pr()!) : "–"}</td>
                  </tr>;
                }}</For></tbody>
              </table>
            </div>
          </details>
          <details>
            <summary>Walrasian duality check</summary>
            <Facts of={[
              ["Primal surplus", sol(q().primalSurplusLamports)],
              ["Dual upper bound", sol(q().dualUpperBoundLamports)],
              ["KKT gap", sol(q().kktGapLamports)],
            ]} />
            <div class="theorem-chips">
              <TheoremChip name="walrasian_certificate_sound" path="panzk/lean/PanZk/Bushel/UnimodularClearing.lean" />
              <TheoremChip name="interval_complete_set_tu" path="panzk/lean/PanZk/Bushel/UnimodularClearing.lean" />
            </div>
          </details>
        </>}</Show>
        <Show when={many() && at()}><p class="fine">
          {sell() ? <>Minimum <b>{sol(at()! * level())}</b> per fill. Collect unsold claims after clearing.</>
            : <>Maximum <b>{sol(many()! * at()! * level())}</b> plus a 0.000005 SOL fee. Collect unused funds after clearing.</>}
          <Show when={!sell() && at()! > 100n}> A whole set costs less than your limit and includes every leg.</Show>
        </p></Show>
        <p class="fine">Your order and wallet key are public. {sell() ? "The notes you sell stay private." : note() ? "Others cannot see which note paid." : "Who holds the resulting notes stays private."}</p>
        <Show when={p.ready || (noted() && me())} fallback={<p class="empty"><a href="#/you">Open your account</a> first.</p>}><Go of={place} name="Place the order" disabled={!many() || !at()} busy={sell() || note() ? "Proving on this device…" : "Placing your order…"} /></Show>
      </div>
    </Show>
    <Show when={hall().waiting.length}>
      <h3>Waiting orders ({count(hall().waiting.length)})</h3>
      <ul class="log"><For each={hall().waiting}>{w => <li><strong>{order(w)}</strong><span>{w.owner === me() ? "yours, " : ""}{p.over ? `goes back from slot ${w.late}` : `batch ${w.batch}`}</span></li>}</For></ul>
    </Show>
    <Show when={!p.closed && mine().length}>
      <h3>Matched claims to collect</h3>
      <ul class="log"><Rows each={mine()} by={d => d.deposit}>{d => <Ended session={p.session} of={p.of} end={d} done={p.done} />}</Rows></ul>
    </Show>
    <Show when={hall().last}>{r => <>
      <h3>Last Walrasian clearing in <a href={"#/network/batch/" + r().seq}>batch {r().seq}</a></h3>
      <p class="fine">{some(r().orders, "order")} cleared in hall batch {r().batch}. {r().sets === "0" ? "No new sets minted or merged." : r().sets.startsWith("-") ? `${some(-Number(r().sets), "set")} merged back into collateral.` : `${some(Number(r().sets), "set")} minted by the set facility.`}</p>
      <div class="scroll"><table class="stacks">
        <thead><tr><th>Outcome</th><th class="n">Cleared price</th><th class="n">% of set</th></tr></thead>
        <tbody><For each={legs()}>{(name, i) => <tr>
          <td data-name="Outcome">{name}</td>
          <td data-name="Cleared price" class="n">{r().prices[i()] !== undefined ? sol(r().prices[i()]!) : "–"}</td>
          <td data-name="% of set" class="n">{r().prices[i()] !== undefined ? pctOfSet(BigInt(r().prices[i()]!)) : "–"}</td>
        </tr>}</For></tbody>
      </table></div>
    </>}</Show>
  </Panel>;
}

/** What an order of this wallet came to. */
function Ended(p: { session: Session; of: ClaimMarket; end: ClaimsEnded; done: () => void }) {
  const take = doing(async () => { const said = await p.session.act(l => l.claimTake(p.of.of.address, p.end)); p.done(); return said; });
  const parts = () => [...(p.end.lamports === "0" ? [] : [sol(p.end.lamports)]), ...p.end.legs.map(x => `${x.amount} of ${p.of.of.legs[x.leg]}`)].join(", ");
  return <li><strong>{parts()}</strong><span>batch {p.end.batch}</span><Go of={take} name="Take it out" busy={p.end.legs.length ? "Proving on this device…" : "Taking it out…"} quiet /></li>;
}

/** What the wallet has of one leg, and what can be done with it. A payment is of one note. */
function Leg(p: { closed: boolean; session: Session; of: ClaimMarket; leg: number; name: string; has: bigint; most: bigint; reading: boolean; done: () => void }) {
  const each = () => p.of.outcome ? BigInt(p.of.outcome.pays[p.leg] ?? "0") : undefined;
  const [to, setTo] = createSignal(""), [amount, setAmount] = createSignal("1");
  const redeem = doing(async () => { const said = await p.session.act(l => l.claimPaid(p.of.of.address, p.leg, p.most, p.of.outcome!.number)); p.done(); return said; });
  const pay = doing(async () => {
    const n = units(amount(), 0);
    if (!n || n > p.most) throw new Error(`One payment takes up to ${count(p.most)}.`);
    if (!/^[0-9a-f]+$/i.test(to().trim())) throw new Error("Enter a payment address. The recipient can create one under You, Notes, Receive.");
    const said = await p.session.act(l => l.claimTo(p.of.of.address, p.leg, n, to().trim().toLowerCase())); p.done(); return said;
  });
  return <li><strong>{count(p.has)} of {p.name}</strong>
    <Show when={each() !== undefined}><span>{each() ? `worth ${sol(p.has * each()!)}` : "paid nothing"}</span>
      <Show when={!p.closed && each()}><Go of={redeem} name={`Redeem ${count(p.most)}`} busy="Proving on this device…" disabled={p.reading} /><p class="fine">Redeeming pays your account, so everybody sees that it held {count(p.most)} of {p.name}.</p></Show></Show>
    <Show when={!p.closed}><details><summary>Send claims</summary><div class="form"><Field name="How many" value={amount()} set={setAmount} numeric /><Field name="Payment address" value={to()} set={setTo} area />
      <Go of={pay} name="Send claims" disabled={p.reading} busy="Proving on this device…" quiet /><p class="fine">The ledger shows neither which leg it was, how many, nor to whom.</p></div></details></Show></li>;
}
