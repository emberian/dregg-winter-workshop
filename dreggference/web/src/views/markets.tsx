// SPDX-License-Identifier: AGPL-3.0-or-later
// The hall where orders on bundles of goods meet at one price a good, the pool with concentrated liquidity, and the order books.
import { For, Match, Show, Switch, createMemo, createResource, createSignal } from "solid-js";
import { type Chain, checker } from "../chain";
import { TOKEN, count, decimal, dial, ms, short, size, sol, some, token, units } from "../format";
import { recordQuoteMs } from "../lens";
import { quoteClmmSwapLocal, quoteCombinatorialHallLocal, quoteOrderbookLocal } from "../quoting";
import type { Session } from "../session";
import { checkResult } from "../../wallet-ext/src/ledger";
import type { HallOrder, HallResult, Markets as All, VenueProof } from "../../wallet-ext/src/node";
import { Bar, Choice, Facts, Field, Go, Lines, Panel, Rows, Sum, Tabs, Turn, bad, doing, good } from "../ui";
import { Activity } from "./cash";
import { Ranges, priceOf, rootOf } from "./ranges";
import { ClaimsView } from "./claims";

type Venue = "hall" | "pool" | "book" | "claims";
type Hall = All["hall"];

const names = (h: Hall, [a, b]: readonly [number, number]) => h.market.goods.slice(a, b + 1).map(g => g.name);
const bundle = (h: Hall, b: readonly [number, number]) => names(h, b).join(" + ");
/** What a price vector makes of a basket. */
const cost = (prices: readonly string[], [a, b]: readonly [number, number]) => prices.slice(a, b + 1).reduce((s, p) => s + BigInt(p), 0n);

export function Markets(p: { chain: Chain; session: Session; venue?: Venue; embedded?: boolean }) {
  const { chain, session } = p, [venue, setVenue] = createSignal<Venue>(p.venue ?? "hall");
  const [all, { refetch }] = createResource(() => chain.state()?.batches, () => chain.node().markets().catch(e => ({ error: (e as Error).message })));
  // What there was stays on the page while the next answer comes.
  const m = createMemo<All | undefined>(had => { const a = all.latest; return a && !("error" in a) ? a : had; });
  const account = () => good(session.view()?.account), ready = () => { const a = account(); return a && !a.plain ? a : undefined; };
  const [goods] = createResource(() => ready() && m() ? [chain.state()?.batches, session.me()?.address] : undefined, () => session.ledger().goods().catch(() => undefined));
  const funded = () => { const a = m(); return a !== undefined && here.latest !== undefined && a.gives.to.includes(here.latest); };
  const [here] = createResource(() => session.me()?.address, () => session.accountKey());
  const gift = doing(async () => { if (!session.me()) await session.start("new"); const said = await session.act(l => l.gift()); void refetch(); return said; });
  return <>
    <Show when={p.embedded} fallback={<h1>Markets</h1>}><h2 class="part">Markets</h2></Show>
    <Switch>
      <Match when={all.latest === null}><p class="lead">This network has no markets. A network has them from its first batch, and one that Solana checks by a proof alone cannot take their orders yet. <a href="#/node">Read another node</a>.</p></Match>
      <Match when={!m()}><p class="empty" role="status">{bad(all.latest) ?? "Reading the markets…"}</p></Match>
      <Match when={m()}>{x => <>
        <p class="lead">Test tokens on a test network: nothing here is worth anything. Everybody sees these orders and the accounts they come from, but for sealed ones in the hall, which open when their batch closes. In a <a href="#/cash">private swap</a> only the nodes that make the batch see your offer.</p>
        <Panel title="Your account" class="purse" side={<Show when={ready() && !funded()}><Go of={gift} name="Get test money" quiet /></Show>}>
          <Show when={ready()} fallback={<><p class="empty">Take {sol(x().gives.lamports)} and {token(x().gives.tokens)} of test money, and trade. It opens a wallet in this browser if you have none.</p><Go of={gift} name="Get test money" busy="Opening your account…" /></>}>
            {a => <Facts of={[["SOL", sol(a().lamports)], [TOKEN, a().asset === x().asset ? token(a().tokens) : token(0n)], ...(goods.latest ?? []).filter(g => g.amount !== "0").map(g => [g.name, count(BigInt(g.amount))] as [string, string])]} />}
          </Show>
        </Panel>
        <div class="pick-venue"><Tabs name="Market" of={[["hall", "Bundle hall"], ["pool", "Concentrated pool"], ["book", "Order books"], ...(x().claims?.length ? [["claims", "Claims and loans"] as const] : [])]} value={venue()} set={setVenue} /></div>
        <Switch>
          <Match when={venue() === "hall"}><HallView chain={chain} session={session} of={x()} ready={ready() !== undefined} /></Match>
          <Match when={venue() === "pool"}><PoolView chain={chain} session={session} of={x()} ready={ready() !== undefined} /></Match>
          <Match when={venue() === "claims" && x().claims?.length}><ClaimsView chain={chain} session={session} of={x()} ready={ready() !== undefined} /></Match>
          <Match when={venue() === "book"}><BookView chain={chain} session={session} of={x()} ready={ready() !== undefined} here={here.latest} /></Match>
        </Switch>
      </>}</Match>
    </Switch>
  </>;
}

// --- The hall ---

function HallView(p: { chain: Chain; session: Session; of: All; ready: boolean }) {
  const hall = () => p.of.hall, goods = () => hall().market.goods, level = () => BigInt(hall().market.level);
  const [sell, setSell] = createSignal(false), [what, setWhat] = createSignal(`0-${p.of.hall.market.goods.length - 1}`), [lots, setLots] = createSignal("2"), [limit, setLimit] = createSignal("0.075");
  // A bundle is of neighbours in the list: with those, one price a good always exists.
  const runs = () => goods().flatMap((_, a) => goods().slice(a).map((_, i) => [a, a + i] as const)).sort((x, y) => (x[1] - x[0]) - (y[1] - y[0]));
  const basket = createMemo<[number, number]>(() => { const [a, b] = what().split("-").map(Number); return [a!, b!]; });
  const many = () => { const n = units(lots(), 0); return n && n <= BigInt(hall().market.most) ? n : undefined; };
  /** The limit as the hall takes it: a number of its levels. */
  const levels = () => { const n = units(limit(), 9); return n && n % level() === 0n && n / level() < BigInt(hall().market.levels) ? n / level() : undefined; };
  // Whether orders are sealed here is the network's to say, before there is a wallet. They are paid from the open account: whoever checks notes at the door of the pool could
  // not look at a sealed payment.
  const seals = () => p.chain.network()?.sealers != null;
  /** Who could read a sealed order before its time: whoever has enough of the keys. The network lists the holders' keys and not who they are. */
  const early = () => { const s = p.chain.status()?.sealed; return s ? ` Any ${s.threshold} of the ${s.seats} keys open it, and this page cannot tell whether one person holds that many.` : ""; };
  const [private_, setPrivate] = createSignal(false), [shut, setShut] = createSignal(true), closed = () => shut() && seals(), pays = () => private_() && !sell() && !closed();
  const localHallQuote = createMemo(() => {
    const n = many(), l = levels();
    if (!n || !l) return undefined;
    const resting = (hall().waiting.length ? hall().waiting : hall().quotes).map(o => ({
      sell: o.sell,
      basket: o.basket,
      limitLamports: BigInt(o.limit),
      lots: BigInt(o.lots),
    }));
    const res = quoteCombinatorialHallLocal(
      goods().length,
      [...resting, { sell: sell(), basket: basket(), limitLamports: l * level(), lots: n, isCandidate: true }],
    );
    recordQuoteMs(res.quoteMs);
    return res;
  });
  const place = doing(async () => {
    const n = many(), l = levels();
    if (!n) throw new Error(`Enter a whole number from 1 to ${hall().market.most}.`);
    if (!l) throw new Error(`Prices go in steps of ${sol(level())}, up to ${sol(level() * BigInt(hall().market.levels - 1))}.`);
    return p.session.act(x => closed() ? x.sealedBasket(sell(), basket(), l, n) : x.basket(sell(), basket(), l, n, pays()));
  });
  const mine = () => hall().ended.filter(d => d.owner === p.session.me()?.publicKey), waits = () => hall().waiting.filter(d => d.owner === p.session.me()?.publicKey);
  const take = doing(() => p.session.act(x => x.collect()));
  const left = () => Math.max(0, Number(hall().closes) - Number(p.of.slot));
  const say = () => {
    const got = localHallQuote(), n = many(), l = levels();
    if (!n || !l || !got) return "Enter how many, and your limit.";
    const each_ = got.candidateBundlePriceLamports, some_ = got.candidateFilledLots;
    return some_ === 0n ? <>With what is in the hall now, this order would get nothing. Prices would be {got.pricesLamports.map((x, i) => `${goods()[i]!.name} ${sol(x)}`).join(", ")}.</>
      : <>With what is in the hall now, {some_ === n ? "all" : `${some_} of ${n}`} would {sell() ? "sell" : "be filled"} at <b>{sol(each_)}</b> each (quoted locally in {got.quoteMs.toFixed(3)} ms, 0 bytes sent).</>;
  };
  return <div class="columns">
    <Panel title="Place an order" class="wide" note="Buy a bundle and you get every good in it, or nothing. Sell one and all of it goes, or nothing. Orders for bundles and for single goods are cleared together, and everybody in the batch has the same price for the same good.">
      <div class="form">
        <Choice name="Side" of={[["buy", "Buy"], ["sell", "Sell"]]} value={sell() ? "sell" : "buy"} set={v => setSell(v === "sell")} />
        <Choice name="What" of={runs().map(r => [r.join("-"), bundle(hall(), r)] as const)} value={what()} set={setWhat} />
        <div class="pair"><Field name={basket()[0] === basket()[1] ? "How many" : "How many bundles"} value={lots()} set={setLots} numeric />
          <Field name={sell() ? "Take at least, for each" : "Pay at most, for each"} unit="SOL" value={limit()} set={setLimit} numeric /></div>
        <Show when={seals()}><Choice name="Who can read it" of={[["shut", "Sealed until the batch closes"], ["open", "Everybody at once"]]} value={shut() ? "shut" : "open"} set={v => setShut(v === "shut")} /></Show>
        <Show when={closed()}><p class="fine">Your order is encrypted on this device and goes in the last slot of the batch. The network's producers open it together, when no other order can come in. Until then everybody sees only that your account sent one: not what it buys or sells, how much, or at what limit. Whoever makes that batch can leave your order out, and can then read it like the others.{early()}</p></Show>
        <Show when={!sell() && !closed()}><Choice name="Pay from" of={[["open", "Your account"], ["note", "A private note"]]} value={private_() ? "note" : "open"} set={v => setPrivate(v === "note")} /></Show>
        <Show when={pays()}><p class="fine">A proof made on this device pays from one of your <a href="#/cash">private notes</a>. Everybody sees the order and that the goods are for your account, and not which note paid.</p></Show>
        <p class="quote" role="status">{say()}</p>
        <Show when={many() && levels()}><p class="fine">{sell() ? `Your ${many()} of ${names(hall(), basket()).join(" and ")} are held until the batch is cleared. What is not sold comes back${basket()[0] === basket()[1] ? "" : ". A good of a sold bundle that nobody wanted comes back too, and you keep the bundle's price"}.`
          : <>The most this can cost is <b>{sol(many()! * levels()! * level())}</b> and a fee of 0.000005 SOL. It is held until the batch is cleared, and what the prices leave comes back.</>}</p></Show>
        <Show when={p.ready || (pays() && p.session.me())} fallback={<p class="empty">Get test money first.</p>}><Go of={place} name="Place the order" busy={closed() ? "Waiting for the batch to close…" : pays() ? "Proving on this device…" : "Placing your order…"} /></Show>
      </div>
    </Panel>
    <div class="stack">
      <Show when={mine().length}><Panel title="Yours to take out">
        <ul class="log"><For each={mine()}>{d => <li><strong>{d.takes.map(t => t.asset === "0" ? sol(t.amount) : `${t.amount} ${goods().find(g => g.asset === t.asset)?.name ?? t.asset}`).join(", ") || "Nothing"}</strong><span>batch {d.batch}</span></li>}</For></ul>
        <Go of={take} name="Take it out" />
      </Panel></Show>
      <Panel title={`Batch ${hall().batch}`} side={<small>closes in {some(left(), "slot")}</small>}
        note={hall().waiting.length ? "A slot is one batch of the ledger. While somebody waits, the ledger goes on by itself." : "Nobody waits. The clock of the hall goes on with the next order."}>
        <Show when={waits().length}><p class="fine">{some(waits().length, "order")} of yours {waits().length === 1 ? "is" : "are"} in the hall.</p></Show>
        <Orders hall={hall()} of={hall().waiting.length ? hall().waiting : hall().quotes.map(q => ({ ...q, house: true }))} me={p.session.me()?.publicKey} />
        <Show when={!hall().waiting.length}><p class="fine">These are the house's offers. It puts them into the same batch as your order, signed as yours is.</p></Show>
      </Panel>
      <Activity session={p.session} />
    </div>
    <Panel title="Cleared batches" class="full">
      <Show when={hall().resolved.length} fallback={<p class="empty">No batch of the hall has been cleared yet. Place the first order.</p>}>
        <For each={hall().resolved}>{(r, i) => <Outcome hall={hall()} of={r} open={i() === 0} me={p.session.me()?.publicKey} />}</For>
      </Show>
    </Panel>
  </div>;
}

function Orders(p: { hall: Hall; of: (HallOrder & { house: boolean; owner?: string })[]; me?: string | undefined }) {
  return <div class="scroll"><table class="orders"><thead><tr><th>Order</th><th class="n">Up to</th><th class="n">Limit, each</th><th>Whose</th></tr></thead>
    <tbody><For each={p.of}>{o => <tr><td>{o.sell ? "Sell" : "Buy"} {bundle(p.hall, o.basket)}</td><td class="n">{o.lots}</td><td class="n">{sol(o.limit)}</td><td>{o.house ? "house" : o.owner === p.me ? "you" : short(o.owner ?? "", 6, 4)}</td></tr>}</For></tbody></table></div>;
}

/** A cleared batch, and what this browser finds when it checks it. */
function Outcome(p: { hall: Hall; of: HallResult; open: boolean; me?: string | undefined }) {
  const goods = () => p.hall.market.goods;
  const [check] = createResource(() => p.of.seq, async () => { try { const c = await checker(), at = performance.now(); return { ...checkResult(c, goods().length, p.of), took: performance.now() - at }; } catch (e) { return { error: (e as Error).message }; } });
  // Goods of a sold bundle that nobody wanted: their price is zero, and the seller has them back.
  const returned = (o: HallResult["orders"][number]) => { const l = o.back.flatMap((n, i) => n === "0" ? [] : [`${n} ${goods()[o.basket[0] + i]?.name}`]); return l.length ? `, and has back ${l.join(" and ")}` : ""; };
  const got = (o: HallResult["orders"][number]) => o.sell ? BigInt(o.lots) - BigInt(o.fill) : BigInt(o.fill);
  return <details class="cleared" open={p.open}>
    <summary>Batch {p.of.batch}: {p.of.prices.map((x, i) => `${goods()[i]?.name} ${sol(x)}`).join(", ")}</summary>
    <div class="scroll"><table class="orders"><thead><tr><th>Order</th><th class="n">Limit, each</th><th class="n">Price, each</th><th class="n">Filled</th><th class="n">Better than its limit by</th><th>Whose</th></tr></thead>
      <tbody><For each={p.of.orders}>{o => <tr><td>{o.sell ? "Sell" : "Buy"} {bundle(p.hall, o.basket)}</td><td class="n">{sol(o.limit)}</td><td class="n">{sol(cost(p.of.prices, o.basket))}</td>
        <td class="n">{String(got(o))} of {o.lots}{returned(o)}</td><td class="n">{saved(o, p.of.prices, got(o))}</td><td>{o.house ? "house" : o.owner === p.me ? "you" : short(o.owner, 6, 4)}</td></tr>}</For></tbody></table></div>
    <Switch>
      <Match when={bad(check())}>{e => <p class="outcome" data-is="failed" role="alert">This page does not accept the result. {e()}</p>}</Match>
      <Match when={good(check())}>{c => <>
        <p class="fine">Checked in this browser in {ms(c().took)}. By the limits of these orders, the fills and what the sellers keep are worth {sol(c().primal)} to them. That is not the size of the trade. The prices show that nothing could be worth more: that sum, made from the prices alone, is {sol(c().dual)}. No lower prices clear the batch. If two orders tie at the price, whoever made the batch chose between them.</p>
        <details><summary>The certificate</summary><Facts of={[
          ["Worth of the fills", `${count(BigInt(c().primal))} lamports`], ["Bound from the prices", `${count(BigInt(c().dual))} lamports`],
          ["Prices", p.of.prices.map(x => count(BigInt(x))).join(", ") + " lamports"],
          ["Why no lower price", p.of.least.map(([kind, at]) => kind === 0 ? `${goods()[at]?.name} is free` : kind === 2 ? `order ${at + 1} would want more` : kind === 3 ? `order ${at + 1} would give up what it has at a higher price` : "nothing is left over").join("; ")],
          ["Ledger's batch", <a href={"#/ledger/" + p.of.seq}>{p.of.seq}</a>]]} /></details>
      </>}</Match>
    </Switch>
  </details>;
}
/** What an order's price was better than its limit by, over all that was filled. */
function saved(o: HallResult["orders"][number], prices: readonly string[], filled: bigint): string {
  const d = (cost(prices, o.basket) - BigInt(o.limit)) * (o.sell ? 1n : -1n);
  return filled ? sol(d * filled) : "–";
}

// --- The pool ---

function PoolView(p: { chain: Chain; session: Session; of: All; ready: boolean }) {
  const pool = () => p.of.clmm, now = () => priceOf(pool().sqrtPrice);
  const ranges = () => { let l = 0n; return pool().ticks.slice(0, -1).map((t, i) => { l += BigInt(t.net); return { from: priceOf(t.sqrtPrice), to: priceOf(pool().ticks[i + 1]!.sqrtPrice), liquidity: l, here: i === pool().tick }; }); };
  // The two ends of all prices are ticks too, and beyond the outermost ranges there is nothing.
  const shown = () => ranges().filter((r, i, l) => r.liquidity > 0n || r.here || (i !== 0 && i !== l.length - 1));
  const most = () => shown().reduce((a, r) => r.liquidity > a ? r.liquidity : a, 1n);
  return <div class="columns">
    <Panel title="Trade with the pool" class="wide" note={`One SOL is ${decimal(10n ** 15n / now(), 6)} ${TOKEN} here. Most of the pool's money is near that price, so a trade moves it less than in a plain pool of the same size.`}>
      <Order chain={p.chain} session={p.session} ready={p.ready} all={p.of} book={null} mid={now()} feeParts={p.of.feeParts} />
    </Panel>
    <div class="stack">
      <Ranges chain={p.chain} session={p.session} of={p.of} ready={p.ready} />
      <Panel title="Where the liquidity is" note={<>Prices in SOL for one {TOKEN}. The pool holds {sol(pool().reserves.lamports)} and {token(pool().reserves.tokens)} for {pool().ranges.length === 1 ? "one range" : `${pool().ranges.length} ranges`}, the house's and everybody else's. A trade's fee goes to the ranges that the price was in.</>}>
        <div class="scroll"><table><thead><tr><th>From</th><th>To</th><th>Against the thickest</th></tr></thead><tbody><For each={shown()}>{r => <tr data-here={r.here || undefined}>
          <td>{decimal(r.from, 9)}</td><td>{decimal(r.to, 9)}</td><td>{String(r.liquidity * 100n / most())}%{r.here ? ", the price is here" : ""}</td></tr>}</For></tbody></table></div>
      </Panel>
      <Speed session={p.session} />
      <Activity session={p.session} />
    </div>
  </div>;
}

/** An order that is filled whole or not at all, quoted locally in `< 0.03 ms`. */
function Order(p: { chain: Chain; session: Session; ready: boolean; all: All; book: string | null; mid: bigint; feeParts: string }) {
  const [sell, setSell] = createSignal(false), [amount, setAmount] = createSignal("1"), [slack, setSlack] = createSignal("0.5"), [limit, setLimit] = createSignal("");
  const give = createMemo(() => units(amount(), sell() ? 6 : 9) || undefined), below = () => { const n = units(slack(), 2); return n !== undefined && n < 10_000n ? n : undefined; };
  const q = createMemo(() => {
    const n = give();
    if (!n) return undefined;
    const lim = limit().trim() ? units(limit(), 9) : undefined;
    if (p.book === null) {
      const res = quoteClmmSwapLocal({
        sqrtPriceQ64: BigInt(p.all.clmm.sqrtPrice),
        activeTick: p.all.clmm.tick,
        ticks: p.all.clmm.ticks,
        feePartsBps: BigInt(p.feeParts),
        sellTokens: sell(),
        giveAtoms: n,
      });
      recordQuoteMs(res.quoteMs);
      return { pays: res.paysAtoms, crosses: res.crosses };
    }
    const b = p.all.books.find(x => x.address === p.book) ?? p.all.books[0]!;
    const res = quoteOrderbookLocal({
      slots: b.slots,
      feePartsBps: BigInt(p.feeParts),
      sellTokens: sell(),
      giveAtoms: n,
      ...(lim !== undefined ? { limitPriceLamports: lim } : {}),
    });
    recordQuoteMs(res.quoteMs);
    return { pays: res.paysAtoms, crosses: res.crosses };
  });
  const pays = () => q()?.pays, least = () => pays() !== undefined && pays()! > 0n && below() !== undefined ? pays()! * (10_000n - below()!) / 10_000n : undefined;
  const out = (n: bigint) => sell() ? sol(n) : token(n);
  const go = doing(async () => {
    const n = give(), at = limit().trim() ? units(limit(), 9) : undefined;
    if (!n) throw new Error("Enter an amount above zero.");
    if (below() === undefined) throw new Error("Say how much less you accept, under 100%.");
    if (limit().trim() && !at) throw new Error(`The limit is an amount of SOL for one ${TOKEN}.`);
    const l = least() ?? 1n;
    return p.session.act(x => x.trade(p.book, sell(), n, l, at === undefined ? undefined : p.book === null ? rootOf(at) : at));
  });
  const gives = () => sell() ? TOKEN : "SOL", gets = () => sell() ? "SOL" : TOKEN;
  const has = () => { const a = good(p.session.view()?.account); return p.ready && a ? BigInt(sell() ? a.tokens : a.lamports) : undefined; };
  const rate = () => { const n = give(), got = pays(); if (!n || !got || got <= 0n) return; const [coins, usd] = sell() ? [Number(got) / 1e9, Number(n) / 1e6] : [Number(n) / 1e9, Number(got) / 1e6]; return usd / coins; };
  const turn = () => { const got = pays(); setSell(!sell()); setLimit(""); if (got) setAmount(decimal(got, sell() ? 6 : 9).replaceAll(",", "")); };
  const [setting, setSetting] = createSignal(false);
  return <div class="form" onInput={go.clear}>
    <div class="sums"><Sum name="You give" label="Give" of={gives()} value={amount()} set={setAmount} places={sell() ? 6 : 9} most={has()} has={has() === undefined ? undefined : dial(has()!, sell() ? 6 : 9) + " " + gives()} />
      <Turn turn={turn} /><Sum name="You get" of={gets()} value={pays() === undefined ? "" : decimal(pays()!, sell() ? 9 : 6)} /></div>
    <Lines of={[
      rate() !== undefined && ["Price", `1 SOL = ${rate()!.toFixed(2)} ${TOKEN}`],
      ["You get at least", <>{least() === undefined ? "–" : out(least()!)} <button type="button" class="text" aria-expanded={setting()} onClick={() => setSetting(!setting())}>{slack() || "0"}% less</button></>],
      !!q()?.crosses && ["Goes through", some(q()!.crosses, p.book === null ? "range" : "offer")],
      ["Fee", `${decimal(BigInt(p.feeParts), 2)}% to the ${p.book === null ? "pool" : "book"}, in the amount above, and 0.000005 SOL to the network`]]} />
    <Show when={setting()}><div class="slack"><Choice name="Accept at most this much less" of={[["0.1", "0.1%"], ["0.5", "0.5%"], ["1", "1%"], ["3", "3%"]]} value={slack()} set={setSlack} /><Field name="Accept at most this much less" unit="%" value={slack()} set={setSlack} numeric />
      <Field name={sell() ? "Do not take the price under (optional)" : "Do not take the price over (optional)"} unit={`SOL for one ${TOKEN}`} value={limit()} set={setLimit} numeric help={`The price is ${decimal(p.mid, 9)} now.`} /></div></Show>
    <Show when={p.ready} fallback={<p class="empty">Get test money first.</p>}><Go of={go} name="Place the order" busy="Waiting for the batch…" /></Show>
    <p class="fine">It is filled whole in the next batch, or not at all. The network's fee is paid either way.</p>
  </div>;
}

// --- The books ---

function BookView(p: { chain: Chain; session: Session; of: All; ready: boolean; here: string | undefined }) {
  const [at, setAt] = createSignal(p.of.books.find(b => b.house)?.address ?? ""), book = () => p.of.books.find(b => b.address === at()) ?? p.of.books[0]!;
  const own = () => p.of.books.find(b => p.here !== undefined && b.makers[0] === p.here);
  const side = (ask: boolean) => book().slots.map((s, i) => ({ ...s, i })).filter(s => s.maker !== 0 && s.qty !== "0" && s.ask === ask).sort((a, b) => Number(BigInt(ask ? a.price : b.price) - BigInt(ask ? b.price : a.price)) || Number(a.seq) - Number(b.seq));
  const deepest = () => Math.max(1, ...[...side(true), ...side(false)].map(s => Number(s.qty)));
  const mid = () => { const a = side(true)[0], b = side(false)[0]; return a && b ? (BigInt(a.price) + BigInt(b.price)) / 2n : BigInt((a ?? b)?.price ?? priceOf(p.of.clmm.sqrtPrice)); };
  const name = (b: All["books"][number]) => b.house ? "The house's" : b.address === own()?.address ? "Yours" : short(b.address, 6, 4);
  return <div class="columns">
    <div class="wide">
      <Panel title="Take an offer" note="Your order goes through the offers from the best price on, and among equal prices the oldest first. The proof of the batch shows that none was passed over.">
        <Show when={p.of.books.length > 1}><Choice name="Book" of={p.of.books.map(b => [b.address, name(b)] as const)} value={book().address} set={setAt} /></Show>
        <Order chain={p.chain} session={p.session} ready={p.ready} all={p.of} book={book().address} mid={mid()} feeParts={p.of.feeParts} />
      </Panel>
      <Panel title="Leave an offer of your own" note="An offer rests in a book until somebody takes it or you take it out. A book has eight places and takes offers of its own makers alone, so your first offer opens a book of yours. Others see it above and can take from it.">
        <Rest session={p.session} ready={p.ready} own={own()} mid={mid()} />
      </Panel>
    </div>
    <div class="stack">
      <Panel title={name(book()) + " offers"} side={<small>SOL for one {TOKEN}</small>}>
        <Show when={side(true).length + side(false).length} fallback={<p class="empty">Nothing is offered in this book.</p>}>
          <div class="scroll"><table><thead><tr><th>Offer</th><th class="n">Price</th><th class="n">{TOKEN}</th><th><span class="unseen">Beside the largest</span></th></tr></thead><tbody>
            <For each={side(true).reverse()}>{s => <tr><td data-tone="bad">Sells {TOKEN}</td><td class="n">{decimal(BigInt(s.price), 9)}</td><td class="n">{decimal(BigInt(s.qty), 6)}</td><td><Bar of={Number(s.qty) / deepest()} tone="bad" /></td></tr>}</For>
            <For each={side(false)}>{s => <tr><td data-tone="good">Buys {TOKEN}</td><td class="n">{decimal(BigInt(s.price), 9)}</td><td class="n">{decimal(BigInt(s.qty), 6)}</td><td><Bar of={Number(s.qty) / deepest()} tone="good" /></td></tr>}</For>
          </tbody></table></div>
        </Show>
      </Panel>
      <Speed session={p.session} />
      <Activity session={p.session} />
    </div>
  </div>;
}

function Rest(p: { session: Session; ready: boolean; own: All["books"][number] | undefined; mid: bigint }) {
  const [ask, setAsk] = createSignal(true), [qty, setQty] = createSignal("50"), [price, setPrice] = createSignal(decimal(p.mid * 101n / 100n, 9));
  const parts = () => ({ q: units(qty(), 6) || undefined, at: units(price(), 9) || undefined });
  const holds = () => { const { q, at } = parts(); return q && at ? ask() ? token(q) : sol((q * at + 999_999n) / 1_000_000n) : undefined; };
  const go = doing(async () => { const { q, at } = parts(); if (!q || !at) throw new Error("Enter an amount and a price above zero."); return p.session.act(x => x.rest(ask(), at, q)); });
  const mine = () => p.own?.slots.map((s, i) => ({ ...s, i })).filter(s => s.maker !== 0) ?? [];
  const back = (i: number) => doing(() => p.session.act(x => x.rest(true, 0n, 0n, i)));
  return <div class="form">
    <Choice name="Side" of={[["ask", "Sell " + TOKEN], ["bid", "Buy " + TOKEN]]} value={ask() ? "ask" : "bid"} set={v => setAsk(v === "ask")} />
    <div class="pair"><Field name="Amount" unit={TOKEN} value={qty()} set={setQty} numeric /><Field name="Price" unit={`SOL for one ${TOKEN}`} value={price()} set={setPrice} numeric /></div>
    <Show when={holds()}>{h => <p class="fine">The book holds {h()} of yours until then.</p>}</Show>
    <Show when={p.ready} fallback={<p class="empty">Get test money first.</p>}><Go of={go} name="Leave the offer" busy="Waiting for the batch…" /></Show>
    <Show when={mine().length}><ul class="log"><Rows each={mine()} by={s => `${s.i}/${s.seq}`}>{s => { const b = back(s.i); return <li><strong>{s.ask ? "Sells" : "Buys"} {token(s.qty)} at {decimal(BigInt(s.price), 9)}</strong><span>place {s.i + 1}</span>
      <p>{s.owed === "0" ? "Nobody has taken any of it." : `Paid for what was taken: ${s.ask ? sol(s.owed) : token(s.owed)}.`}</p><Go of={b} name="Take it out" quiet /></li>; }}</Rows></ul></Show>
  </div>;
}

// --- How fast ---

/** The proof of the last batch that this wallet was in, and what was measured of large ones. */
function Speed(p: { session: Session }) {
  const last = () => p.session.view()?.activity.find(a => a.proof)?.proof as VenueProof | undefined;
  return <Panel title="One proof for everybody's orders" note="A venue's account moves once a batch. One proof shows what the venue did with every order, so an order more costs little.">
    <Show when={last()}>{l => <p class="fine">Your last batch: {some(l().orders, "order")}, proved in {ms(l().micros / 1000)}, {size(l().bytes)}. A small batch pays for the fixed part of the proof alone.</p>}</Show>
    <div class="scroll"><table><thead><tr><th>Proving time for each order</th><th class="n"></th><th>Measured on</th></tr></thead><tbody>
      <tr><td>The concentrated pool, 1,024 orders together</td><td class="n">0.70 ms</td><td>eight threads</td></tr>
      <tr><td>An order book, 1,024 together</td><td class="n">0.38 ms</td><td>eight threads</td></tr>
      <tr><td>A plain pool, 1,024 together</td><td class="n">0.56 ms</td><td>one core</td></tr>
      <tr><td>One swap with a plain pool as a Solana program, all 52,495 instructions</td><td class="n">3,743 ms</td><td>one core</td></tr></tbody></table></div>
    <p class="fine">On a desktop processor in December 2026, at the setting this network uses. The eight-thread runs shared the machine with other work. A batch here takes at most 64 orders a venue, so an order costs more than in these runs of 1,024, which the program bench_proof_fission in the repository makes again. Beside the venue's proof the ledger proves each trader's own account: about 25 ms for each order on one core, which is by far the larger part.</p>
  </Panel>;
}
