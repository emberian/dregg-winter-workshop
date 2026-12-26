// SPDX-License-Identifier: AGPL-3.0-or-later
// The hall where orders on bundles of goods meet at one price a good, the pool with concentrated liquidity, and the order books.
import { For, type JSX, Match, Show, Switch, createMemo, createResource, createSignal, onCleanup } from "solid-js";
import { type Chain, checker } from "../chain";
import { TOKEN, base58, count, decimal, dial, ms, said, short, size, sol, some, token, units } from "../format";
import { lens, recordQuoteMs } from "../lens";
import { quoteClmmSwapLocal, quoteCombinatorialHallLocal, quoteOrderbookLocal } from "../quoting";
import type { Session } from "../session";
import { checkResult } from "../../wallet-ext/src/ledger";
import type { HallOrder, HallResult, Markets as All, VenueProof } from "../../wallet-ext/src/node";
import { AgentIntentHook, Bar, Choice, TheoremChip, Facts, Field, Go, Lines, Panel, Rows, Sum, Tabs, Turn, bad, doing, good } from "../ui";
import { Activity } from "./cash";
import { Ranges, priceOf, rootOf } from "./ranges";
import { ClaimsView } from "./claims";

type Venue = "hall" | "pool" | "book" | "claims";
type Hall = All["hall"];

const names = (h: Hall, [a, b]: readonly [number, number]) => h.market.goods.slice(a, b + 1).map(g => g.name);
const bundle = (h: Hall, b: readonly [number, number]) => names(h, b).join(" + ");
/** What a price vector makes of a basket. */
const cost = (prices: readonly (string | bigint)[], [a, b]: readonly [number, number]) => prices.slice(a, b + 1).reduce<bigint>((s, p) => s + BigInt(p), 0n);

export function Markets(p: {
  chain: Chain; session: Session; venue?: Venue; at?: string;
  tools?: (venue: Venue, data: () => All) => JSX.Element;
}) {
  const { chain, session } = p;
  const venue = createMemo<Venue>(() => {
    if (p.venue === "claims") return "claims";
    if (p.at === "book" || p.at?.startsWith("book/")) return "book";
    return p.at === "pool" ? "pool" : p.venue ?? "hall";
  });
  const request = createMemo(() => {
    const network = chain.network(), batches = chain.state()?.batches;
    return network && batches && chain.runs().markets ? { network, url: chain.url(), batches } : undefined;
  });
  const [all, { refetch }] = createResource(request, async key => ({
    key, result: await chain.node().markets().catch(e => ({ error: said(e) })),
  }));
  // Preserve drafts during a refresh of this node only. A failed or empty answer removes the venue.
  const result = () => {
    const source = request(), latest = all.latest;
    return source && latest && latest.key.network === source.network && latest.key.url === source.url ? latest.result : undefined;
  };
  const m = () => good(result()) ?? undefined;
  const refreshing = () => all.loading || request()?.batches !== all.latest?.key.batches;
  const account = () => good(session.view()?.account), ready = () => { const a = account(); return a && !a.plain ? a : undefined; };
  const [goods] = createResource(() => ready() && m() ? [chain.state()?.batches, session.me()?.address] : undefined, () => session.ledger().goods().catch(() => undefined));
  const funded = () => { const a = m(); return a !== undefined && here.latest !== undefined && a.gives.to.includes(here.latest); };
  const [here] = createResource(() => session.me()?.address, () => session.accountKey());
  const gift = doing(async () => { if (!session.me()) await session.start("new"); const said = await session.act(l => l.gift()); void refetch(); return said; });
  return <>
    <div class="market-head">
      <h1>{venue() === "claims" ? "Claims and loans" : "Markets"}</h1>
      <Show when={venue() !== "claims"}>
        <Tabs name="Market" of={[["hall", "Bundle hall"], ["pool", "Concentrated pool"], ["book", "Order books"]]}
          value={venue()} set={v => { location.hash = v === "hall" ? "#/markets" : "#/markets/" + v; }} />
      </Show>
    </div>
    <Show when={bad(result())}>{error => <p class="banner" role="alert">
      Could not load markets. {error()}{" "}
      <button type="button" class="text" disabled={all.loading} onClick={() => void refetch()}>Try again</button>
    </p>}</Show>
    <Switch>
      <Match when={result() === null || (chain.network() && !chain.runs().markets)}>
        <p class="empty" role="status">{chain.network()?.name ?? "This network"} has no markets. <a href="#/node">Choose another node</a></p>
      </Match>
      <Match when={!m() && !bad(result())}><p class="empty" role="status">Loading markets…</p></Match>
      <Match when={m()}>{x => <>
        <Show when={refreshing()}><p role="status">Updating markets. Orders are paused.</p></Show>
        <div inert={refreshing()}>
        <section class="market-account" aria-label="Your account">
          <Show when={ready()} fallback={
            <p>Trade with {sol(x().gives.lamports)} and {token(x().gives.tokens)} in test funds. <Show when={!session.me()}>This opens a wallet in your browser.</Show></p>
          }>
            {a => <div class="purse"><Facts of={[["SOL", sol(a().lamports)], [TOKEN, a().asset === x().asset ? token(a().tokens) : token(0n)], ...(goods.latest ?? []).filter(g => g.amount !== "0").map(g => [g.name, count(BigInt(g.amount))] as [string, string])]} /></div>}
          </Show>
          <Show when={!funded()}><Go of={gift} name="Get test money" busy="Getting test funds…" quiet /></Show>
        </section>
        {p.tools?.(venue(), x)}
        <Switch>
          <Match when={venue() === "hall"}><HallView chain={chain} session={session} of={x()} ready={ready() !== undefined} /></Match>
          <Match when={venue() === "pool"}><PoolView chain={chain} session={session} of={x()} ready={ready() !== undefined} /></Match>
          <Match when={venue() === "claims"}><ClaimsView chain={chain} session={session} of={x()} ready={ready() !== undefined} at={p.at ?? ""} /></Match>
          <Match when={venue() === "book"}><BookView chain={chain} session={session} of={x()} ready={ready() !== undefined} here={here.latest} at={p.at?.slice(5) ?? ""} /></Match>
        </Switch>
        </div>
      </>}</Match>
    </Switch>
  </>;
}

function Inspect(p: { address: string }) {
  return <a class="fine" href={"#/ledger/account/" + base58(p.address)}>View in Explorer</a>;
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
  const canSeal = () => p.chain.network()?.sealers != null;
  /** Who could read a sealed order before its time: whoever has enough of the keys. The network lists the holders' keys and not who they are. */
  const early = () => { const s = p.chain.status()?.sealed; return s ? ` Any ${s.threshold} of the ${s.seats} keys open it, and this page cannot tell whether one person holds that many.` : ""; };
  const [private_, setPrivate] = createSignal(false), [shut, setShut] = createSignal(canSeal());
  const closed = () => shut() && canSeal(), unavailable = () => shut() && !canSeal();
  const pays = () => private_() && !sell() && !shut();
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
    if (unavailable()) throw new Error("This network cannot seal orders. Choose Public to continue.");
    if (!n) throw new Error(`Enter a whole number from 1 to ${hall().market.most}.`);
    if (!l) throw new Error(`Prices go in steps of ${sol(level())}, up to ${sol(level() * BigInt(hall().market.levels - 1))}.`);
    return p.session.act(x => closed() ? x.sealedBasket(sell(), basket(), l, n) : x.basket(sell(), basket(), l, n, pays()));
  });
  const mine = () => hall().ended.filter(d => d.owner === p.session.me()?.publicKey), waits = () => hall().waiting.filter(d => d.owner === p.session.me()?.publicKey);
  const take = doing(() => p.session.act(x => x.collect()));
  const left = () => Math.max(0, Number(hall().closes) - Number(p.of.slot));
  const say = () => {
    const got = localHallQuote(), n = many(), l = levels();
    if (!n) return `Enter a whole number from 1 to ${hall().market.most}.`;
    if (!l) return `Enter a multiple of ${sol(level())}, up to ${sol(level() * BigInt(hall().market.levels - 1))}.`;
    if (!got) return "Quote unavailable.";
    const each_ = got.candidateBundlePriceLamports, some_ = got.candidateFilledLots;
    return some_ === 0n ? <>No fill at this limit. Estimated prices are {got.pricesLamports.map((x, i) => `${goods()[i]!.name} ${sol(x)}`).join(", ")}.</>
      : <>Estimated fill <b>{count(some_)} of {count(n)}</b> at <b>{sol(each_)}</b> each</>;
  };
  return <div class="columns">
    <Panel title="Place an order" side={<Inspect address={hall().address} />} note="Buy or sell goods together. Each good clears at one price across all bundles in the batch.">
      <div class="form">
        <Choice name="Side" of={[["buy", "Buy"], ["sell", "Sell"]]} value={sell() ? "sell" : "buy"} set={v => setSell(v === "sell")} />
        <Choice name="Goods to trade" of={runs().map(r => [r.join("-"), bundle(hall(), r)] as const)} value={what()} set={setWhat} />
        <div class="pair"><Field name={basket()[0] === basket()[1] ? "How many" : "How many bundles"} value={lots()} set={setLots} numeric />
          <Field name={sell() ? "Minimum price each" : "Maximum price each"} unit="SOL" value={limit()} set={setLimit} numeric /></div>
        <Show when={canSeal() || shut()}><Choice name="Who can read it" of={[["shut", "Slot-encrypted until close"], ["open", "Public"]]} value={shut() ? "shut" : "open"} set={v => setShut(v === "shut")} /></Show>
        <Show when={unavailable()}><p role="alert">This network cannot seal orders. Choose Public to continue.</p></Show>
        <Show when={closed()}><p class="fine">Your order is encrypted on this device. Everyone can see your account. The committee opens the order in the last slot, even if the producer excludes it from the batch.{early()}</p></Show>
        <Show when={!sell() && !shut()}><Choice name="Pay from" of={[["open", "Your account"], ["note", "A private note"]]} value={private_() ? "note" : "open"} set={v => setPrivate(v === "note")} /></Show>
        <Show when={!shut()}><p class="fine">Your order and account are public. <Show when={pays()}>Others cannot see which <a href="#/cash">private note</a> paid.</Show></p></Show>
        <p class="quote" role="status">{say()}</p>
        <Show when={localHallQuote()}>{q => <>
          <details class="chapter" open={lens() === "verify"}>
            <summary>Compare bundle prices</summary>
            <p class="fine">Estimates use the current orders and your selection. Choose a bundle to recalculate.</p>
            <div class="scroll">
              <table>
                <thead><tr><th>Bundle</th><th class="n">Estimated price</th></tr></thead>
                <tbody><For each={runs()}>{r =>
                  <tr>
                    <td><button type="button" aria-pressed={what() === r.join("-")}
                      onClick={() => setWhat(r.join("-"))}>{bundle(hall(), r)}</button></td>
                    <td class="n">{sol(cost(q().pricesLamports, r))}</td>
                  </tr>}
                </For></tbody>
              </table>
            </div>
            <Show when={lens() === "verify"}>
              <Facts of={[
                ["Surplus", sol(q().primalSurplusLamports)],
                ["Upper bound", sol(q().dualUpperBoundLamports)],
                ["Optimality gap", sol(q().kktGapLamports)],
                ["Residuals", q().strandResiduals.map(String).join(", ")],
              ]} />
              <div class="theorem-chips">
                <TheoremChip name="walrasian_certificate_sound" path="panzk/lean/PanZk/Bushel/UnimodularClearing.lean" />
                <TheoremChip name="orders_weak_duality_le" path="panzk/lean/PanZk/Bushel/UnimodularClearing.lean" />
                <TheoremChip name="interval_complete_set_tu" path="panzk/lean/PanZk/Bushel/UnimodularClearing.lean" />
              </div>
            </Show>
          </details>
          <Show when={lens() === "wire" && !unavailable()}>
            <AgentIntentHook intent="solana2.combinatorial_hall.basket_order"
              schema={{
                type: "object",
                required: ["sell", "basket", "lots", "limitLevels", "sealed", "note"],
                properties: {
                  sell: { type: "boolean", const: sell() },
                  basket: { type: "array", const: basket() },
                  lots: { type: "string", const: String(many()) },
                  limitLevels: { type: "string", const: String(levels()) },
                  sealed: { type: "boolean", const: closed() },
                  note: { type: "boolean", const: pays() },
                },
              }}
              cli={`curl -sS "${p.chain.url()}/markets"`}
              sdk={closed()
                ? `await session.act(l => l.sealedBasket(${sell()}, [${basket()}], ${levels()}n, ${many()}n));`
                : `await session.act(l => l.basket(${sell()}, [${basket()}], ${levels()}n, ${many()}n, ${pays()}));`}
            />
          </Show>
        </>}</Show>
        <Show when={many() && levels()}><p class="fine">
          {sell() ? <>The hall holds {count(many()!)} of each selected good. Collect unsold goods after clearing.</>
            : <>The hall holds up to <b>{sol(many()! * levels()! * level())}</b>. Collect your goods and change after clearing.</>}
          {closed() ? " Sealing costs an additional fee." : sell() ? "" : " The network fee is 0.000005 SOL."}
        </p></Show>
        <Show when={p.ready || (pays() && p.session.me())} fallback={<p class="empty">Get test money first.</p>}><Go of={place} name={shut() ? "Place slot-encrypted order" : "Place public order"} disabled={!many() || !levels() || unavailable()} busy={closed() ? "Waiting for the batch to close…" : pays() ? "Proving on this device…" : "Placing your order…"} /></Show>
      </div>
    </Panel>
    <div class="stack">
      <Show when={mine().length}><Panel title="Yours to take out">
        <ul class="log"><For each={mine()}>{d => <li><strong>{d.takes.map(t => t.asset === "0" ? sol(t.amount) : `${t.amount} ${goods().find(g => g.asset === t.asset)?.name ?? t.asset}`).join(", ") || "Nothing"}</strong><span>batch {d.batch}</span></li>}</For></ul>
        <Go of={take} name="Take it out" />
      </Panel></Show>
      <Panel title={`Batch ${hall().batch}`} side={<small>Closes in {some(left(), "slot")}</small>}
        note={hall().waiting.length ? "Open orders" : hall().quotes.length ? "House offers for the next order" : "No orders or offers in this batch."}>
        <Show when={waits().length}><p class="fine">{some(waits().length, "order")} of yours {waits().length === 1 ? "is" : "are"} in the hall.</p></Show>
        <Show when={hall().waiting.length || hall().quotes.length}>
          <Orders hall={hall()} of={hall().waiting.length ? hall().waiting : hall().quotes.map(q => ({ ...q, house: true }))} me={p.session.me()?.publicKey} />
        </Show>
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
  return <div class="scroll"><table class="orders stacks">
    <thead><tr><th>Order</th><th class="n">Quantity</th><th class="n">Limit each</th><th>Trader</th></tr></thead>
    <tbody><For each={p.of}>{o => <tr>
      <td data-name="Order"><span data-tone={o.sell ? "bad" : "good"}>{o.sell ? "Sell" : "Buy"}</span> {bundle(p.hall, o.basket)}</td>
      <td data-name="Quantity" class="n">{count(BigInt(o.lots))}</td><td data-name="Limit each" class="n">{sol(o.limit)}</td>
      <td data-name="Trader">{o.house ? "House" : o.owner === p.me ? "You" : short(base58(o.owner ?? ""))}</td>
    </tr>}</For></tbody>
  </table></div>;
}

/** A cleared batch, and what this browser finds when it checks it. */
function Outcome(p: { hall: Hall; of: HallResult; open: boolean; me?: string | undefined }) {
  const goods = () => p.hall.market.goods;
  const [check] = createResource(() => p.of.seq, async () => { try { const c = await checker(), at = performance.now(); return { ...checkResult(c, goods().length, p.of), took: performance.now() - at }; } catch (e) { return { error: (e as Error).message }; } });
  // Goods of a sold bundle that nobody wanted: their price is zero, and the seller has them back.
  const returned = (o: HallResult["orders"][number]) => { const l = o.back.flatMap((n, i) => n === "0" ? [] : [`${n} ${goods()[o.basket[0] + i]?.name}`]); return l.length ? `, and has back ${l.join(" and ")}` : ""; };
  const got = (o: HallResult["orders"][number]) => o.sell ? BigInt(o.lots) - BigInt(o.fill) : BigInt(o.fill);
  return <details class="cleared" open={p.open}>
    <summary>Batch {p.of.batch} ({some(p.of.orders.length, "order")})</summary>
    <p class="fine">{p.of.prices.map((x, i) => `${goods()[i]?.name} ${sol(x)}`).join(", ")}</p>
    <div class="scroll"><table class="orders stacks">
      <thead><tr><th>Order</th><th class="n">Limit each</th><th class="n">Price each</th><th class="n">Filled</th><th class="n">Price improvement</th><th>Trader</th></tr></thead>
      <tbody><For each={p.of.orders}>{o => <tr>
        <td data-name="Order"><span data-tone={o.sell ? "bad" : "good"}>{o.sell ? "Sell" : "Buy"}</span> {bundle(p.hall, o.basket)}</td>
        <td data-name="Limit each" class="n">{sol(o.limit)}</td><td data-name="Price each" class="n">{sol(cost(p.of.prices, o.basket))}</td>
        <td data-name="Filled" class="n">{count(got(o))} of {count(BigInt(o.lots))}{returned(o)}</td>
        <td data-name="Price improvement" class="n">{saved(o, p.of.prices, got(o))}</td>
        <td data-name="Trader">{o.house ? "House" : o.owner === p.me ? "You" : short(base58(o.owner))}</td>
      </tr>}</For></tbody>
    </table></div>
    <Switch>
      <Match when={bad(check())}>{e => <p class="outcome" data-is="failed" role="alert">This page does not accept the result. {e()}</p>}</Match>
      <Match when={good(check())}>{c => <>
        <p class="fine">Checked in this browser in {ms(c().took)}. No lower prices clear the batch. <a href={"#/ledger/" + p.of.seq}>View ledger batch {p.of.seq}</a></p>
        <details><summary>The certificate</summary>
          <p class="fine">The value at the order limits matches the bound from the prices. This includes goods the sellers kept. The batch producer breaks ties.</p>
          <Facts of={[
          ["Worth of the fills", `${count(BigInt(c().primal))} lamports`], ["Bound from the prices", `${count(BigInt(c().dual))} lamports`],
          ["Prices", p.of.prices.map(x => count(BigInt(x))).join(", ") + " lamports"],
          ["Why no lower price", p.of.least.map(([kind, at]) => kind === 0 ? `${goods()[at]?.name} is free` : kind === 2 ? `order ${at + 1} would want more` : kind === 3 ? `order ${at + 1} would give up what it has at a higher price` : "nothing is left over").join("; ")],
        ]} /></details>
      </>}</Match>
    </Switch>
  </details>;
}
/** What an order's price was better than its limit by, over all that was filled. */
function saved(o: HallResult["orders"][number], prices: readonly (string | bigint)[], filled: bigint): string {
  const d = (cost(prices, o.basket) - BigInt(o.limit)) * (o.sell ? 1n : -1n);
  return filled ? sol(d * filled) : "–";
}

// --- The pool ---

function PoolView(p: { chain: Chain; session: Session; of: All; ready: boolean }) {
  const pool = () => p.of.clmm, now = () => priceOf(pool().sqrtPrice);
  const ranges = createMemo(() => {
    const { ticks, tick } = pool();
    let liquidity = 0n;
    return ticks.slice(0, -1).map((t, i) => {
      liquidity += BigInt(t.net);
      return { from: priceOf(t.sqrtPrice), to: priceOf(ticks[i + 1]!.sqrtPrice), liquidity, here: i === tick };
    });
  });
  // The two ends of all prices are ticks too, and beyond the outermost ranges there is nothing.
  const shown = createMemo(() => ranges().filter((r, i, l) => r.liquidity > 0n || r.here || (i !== 0 && i !== l.length - 1)));
  const most = createMemo(() => shown().reduce((a, r) => r.liquidity > a ? r.liquidity : a, 1n));
  return <div class="columns">
    <div class="stack">
      <Panel title="Trade with the pool" side={<Inspect address={pool().address} />} note="Orders and liquidity ranges are public.">
        <Show when={now() && BigInt(pool().liquidity)} fallback={<p class="empty">No liquidity at the current price. Add a range to enable trading here.</p>}>
          <Order chain={p.chain} session={p.session} ready={p.ready} all={p.of} book={null} mid={now()} feeParts={p.of.feeParts} />
        </Show>
      </Panel>
      <Panel title="Liquidity by price" note={<>The pool holds {sol(pool().reserves.lamports)} and {token(pool().reserves.tokens)} across {some(pool().ranges.length, "range")}. Prices are in SOL per {TOKEN}.</>}>
        <div class="scroll"><table><thead><tr><th>From</th><th>To</th><th>Relative liquidity</th></tr></thead>
          <tbody><For each={shown()}>{r => <tr data-here={r.here || undefined}>
            <td>{decimal(r.from, 9)}</td><td>{decimal(r.to, 9)}</td>
            <td><Bar of={Number(r.liquidity) / Number(most())} />{String(r.liquidity * 100n / most())}%{r.here ? " (current)" : ""}</td>
          </tr>}</For></tbody>
        </table></div>
      </Panel>
    </div>
    <div class="stack">
      <Ranges chain={p.chain} session={p.session} of={p.of} ready={p.ready} />
      <Speed session={p.session} />
      <Activity session={p.session} />
    </div>
  </div>;
}

/** An order that is filled whole or not at all, estimated locally. */
function Order(p: { chain: Chain; session: Session; ready: boolean; all: All; book: string | null; mid: bigint; feeParts: string }) {
  const [sell, setSell] = createSignal(false), [amount, setAmount] = createSignal("1"), [slack, setSlack] = createSignal("0.5"), [limit, setLimit] = createSignal("");
  let mounted = true;
  onCleanup(() => { mounted = false; });
  const give = createMemo(() => units(amount(), sell() ? 6 : 9) || undefined), below = () => { const n = units(slack(), 2); return n !== undefined && n < 10_000n ? n : undefined; };
  // A sell has a floor: rounding the square root down could admit a price below it.
  const venueLimit = (price: bigint) => {
    if (p.book !== null) return price;
    const root = rootOf(price);
    return sell() && root * root * 1_000_000n < (price << 128n) ? root + 1n : root;
  };
  const q = createMemo(() => {
    const n = give();
    const fee = BigInt(p.feeParts), sellSide = sell();
    if (!n || n >= (1n << 62n) || fee < 0n || fee > 10_000n) return undefined;
    const lim = limit().trim() ? units(limit(), 9) : undefined;
    if (limit().trim() && !lim) return undefined;
    if (p.book === null) {
      const res = quoteClmmSwapLocal({
        sqrtPriceQ64: BigInt(p.all.clmm.sqrtPrice),
        activeTick: p.all.clmm.tick,
        ticks: p.all.clmm.ticks,
        liquidity: BigInt(p.all.clmm.liquidity),
        reserves: p.all.clmm.reserves,
        ...(lim !== undefined ? { limitSqrtPriceQ64: venueLimit(lim) } : {}),
        feePartsBps: fee,
        sellTokens: sellSide,
        giveAtoms: n,
      });
      recordQuoteMs(res.quoteMs);
      return res.paysAtoms > 0n ? { pays: res.paysAtoms, crosses: res.crosses } : undefined;
    }
    const b = p.all.books.find(x => x.address === p.book);
    if (!b) return undefined;
    const res = quoteOrderbookLocal({
      slots: b.slots,
      feePartsBps: fee,
      sellTokens: sellSide,
      giveAtoms: n,
      ...(lim !== undefined ? { limitPriceLamports: lim } : {}),
    });
    recordQuoteMs(res.quoteMs);
    return res.paysAtoms > 0n ? { pays: res.paysAtoms, crosses: res.crosses } : undefined;
  });
  const pays = () => q()?.pays, least = () => {
    const got = pays(), tolerance = below();
    return got && tolerance !== undefined ? (got * (10_000n - tolerance) + 9_999n) / 10_000n : undefined;
  };
  const out = (n: bigint) => sell() ? sol(n) : token(n);
  const go = doing(async () => {
    const n = give(), at = limit().trim() ? units(limit(), 9) : undefined;
    if (!n) throw new Error("Enter an amount above zero.");
    if (below() === undefined) throw new Error("Say how much less you accept, under 100%.");
    if (limit().trim() && !at) throw new Error(`The limit is an amount of SOL for one ${TOKEN}.`);
    const l = least();
    if (!l) throw new Error("No whole fill at this amount and limit.");
    // The snapshot omits the venue's accumulated fee balances. Check that it can still take this order.
    const ledger = p.session.ledger(), book = p.book, sale = sell(), quoted = q(), batches = p.chain.state()?.batches;
    const bound = at === undefined ? undefined : venueLimit(at);
    const venue = book === null ? { venue: "clmm" } : { venue: "book", address: book };
    const answer = await p.chain.node().marketQuote<{ pays: string }>({ ...venue, sell: sale, amount: String(n) });
    if (!mounted || ledger !== p.session.ledger() || batches !== p.chain.state()?.batches || quoted !== q() || l !== least() ||
        !quoted || BigInt(answer.pays) !== quoted.pays) throw new Error("The order or quote changed. Review it again.");
    return p.session.act(x => x.trade(book, sale, n, l, bound));
  });
  const gives = () => sell() ? TOKEN : "SOL", gets = () => sell() ? "SOL" : TOKEN;
  const has = () => { const a = good(p.session.view()?.account); return p.ready && a ? BigInt(sell() ? a.tokens : a.lamports) : undefined; };
  const rate = () => { const n = give(), got = pays(); if (!n || !got || got <= 0n) return; const [coins, usd] = sell() ? [Number(got) / 1e9, Number(n) / 1e6] : [Number(n) / 1e9, Number(got) / 1e6]; return usd / coins; };
  const turn = () => { const got = pays(); setSell(!sell()); setLimit(""); if (got) setAmount(decimal(got, sell() ? 6 : 9).replaceAll(",", "")); };
  const [setting, setSetting] = createSignal(false);
  return <div class="form" onInput={go.clear}>
    <div class="sums"><Sum name="You give" label="Give" of={gives()} value={amount()} set={setAmount} places={sell() ? 6 : 9} most={has()} has={has() === undefined ? undefined : dial(has()!, sell() ? 6 : 9) + " " + gives()} />
      <Turn turn={turn} /><Sum name="Estimated receipt" of={gets()} value={!pays() ? "–" : decimal(pays()!, sell() ? 9 : 6)} /></div>
    <Show when={give() && !pays()}><p class="fine" role="status">No matching quote for this amount and limit.</p></Show>
    <Lines of={[
      rate() !== undefined && ["Price", `1 SOL = ${rate()!.toFixed(2)} ${TOKEN}`],
      ["You get at least", <>{least() === undefined ? "–" : out(least()!)} <button type="button" class="text" aria-expanded={setting()} onClick={() => setSetting(!setting())}>{slack() || "0"}% less</button></>],
      !!q()?.crosses && ["Goes through", some(q()!.crosses, p.book === null ? "range" : "offer")],
      ["Trading fee", `${decimal(BigInt(p.feeParts), 2)}% (included)`],
      ["Network fee", "0.000005 SOL"]]} />
    <Show when={setting()}><div class="slack"><Choice name="Accept at most this much less" of={[["0.1", "0.1%"], ["0.5", "0.5%"], ["1", "1%"], ["3", "3%"]]} value={slack()} set={setSlack} /><Field name="Accept at most this much less" unit="%" value={slack()} set={setSlack} numeric />
      <Field name={sell() ? "Do not take the price under (optional)" : "Do not take the price over (optional)"} unit={`SOL/${TOKEN}`} value={limit()} set={setLimit} numeric help={`Reference price ${decimal(p.mid, 9)} SOL/${TOKEN}`} /></div></Show>
    <Show when={p.ready} fallback={<p class="empty">Get test money first.</p>}><Go of={go} disabled={!least()} name="Place the order" busy="Waiting for the batch…" /></Show>
    <p class="fine">The order must fill in full. You pay the network fee even if it does not fill.</p>
  </div>;
}

// --- The books ---

function BookView(p: { chain: Chain; session: Session; of: All; ready: boolean; here: string | undefined; at: string }) {
  const book = () => p.at ? p.of.books.find(b => b.address === p.at) : p.of.books.find(b => b.house) ?? p.of.books[0];
  const name = (b: All["books"][number]) => b.house ? "House" : p.here && b.makers[0] === p.here ? "Your book" : short(base58(b.address));
  return <>
    <Show when={p.of.books.length}>
      <label class="field market-select">Order book
        <select onChange={e => { location.hash = "#/markets/book/" + e.currentTarget.value; }}>
          <Show when={!book()}><option disabled selected>Choose a book</option></Show>
          <For each={p.of.books}>{b => <option value={b.address} selected={book()?.address === b.address}>{name(b)}</option>}</For>
        </select>
      </label>
    </Show>
    <Show when={book()?.address} keyed fallback={
      <p class="empty" role="status">{p.of.books.length ? "That book is no longer available. Select another book." : "There are no order books on this network."}</p>
    }>{address => <Offers chain={p.chain} session={p.session} of={p.of} ready={p.ready} book={p.of.books.find(b => b.address === address)!} here={p.here} />}</Show>
  </>;
}

function Offers(p: { chain: Chain; session: Session; of: All; ready: boolean; here: string | undefined; book: All["books"][number] }) {
  const book = () => p.book;
  const own = () => p.of.books.find(b => p.here !== undefined && b.makers[0] === p.here);
  const side = (ask: boolean) => book().slots.map((s, i) => ({ ...s, i })).filter(s => s.maker !== 0 && s.qty !== "0" && s.ask === ask).sort((a, b) => Number(BigInt(ask ? a.price : b.price) - BigInt(ask ? b.price : a.price)) || Number(a.seq) - Number(b.seq));
  const deepest = () => Math.max(1, ...[...side(true), ...side(false)].map(s => Number(s.qty)));
  const mid = () => { const a = side(true)[0], b = side(false)[0]; return a && b ? (BigInt(a.price) + BigInt(b.price)) / 2n : BigInt((a ?? b)?.price ?? priceOf(p.of.clmm.sqrtPrice)); };
  return <div class="columns">
    <div class="stack">
      <Panel title="Take an offer" side={<Inspect address={book().address} />} note="Orders are public. The best price fills first, then the oldest offer at that price.">
        <Order chain={p.chain} session={p.session} ready={p.ready} all={p.of} book={book().address} mid={mid()} feeParts={p.of.feeParts} />
      </Panel>
      <Panel title="Leave an offer of your own" note="Your first offer opens your own book. You can leave up to eight offers until they fill or you withdraw them.">
        <Rest session={p.session} ready={p.ready} own={own()} mid={mid()} />
      </Panel>
    </div>
    <div class="stack">
      <Panel title="Open offers" side={<small>SOL for one {TOKEN}</small>}>
        <Show when={side(true).length + side(false).length} fallback={<p class="empty">No open offers in this book.</p>}>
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
    <div class="pair"><Field name="Amount" unit={TOKEN} value={qty()} set={setQty} numeric /><Field name="Price" unit={`SOL/${TOKEN}`} value={price()} set={setPrice} numeric /></div>
    <Show when={holds()}>{h => <p class="fine">The book holds {h()} until the offer fills or you withdraw it.</p>}</Show>
    <Show when={p.ready} fallback={<p class="empty">Get test money first.</p>}><Go of={go} name="Leave the offer" disabled={!holds()} busy="Waiting for the batch…" /></Show>
    <Show when={mine().length}><ul class="log"><Rows each={mine()} by={s => `${s.i}/${s.seq}`}>{s => { const b = back(s.i); return <li><strong>{s.ask ? "Sells" : "Buys"} {token(s.qty)} at {decimal(BigInt(s.price), 9)}</strong><span>place {s.i + 1}</span>
      <p>{s.owed === "0" ? "Nobody has taken any of it." : `Paid for what was taken: ${s.ask ? sol(s.owed) : token(s.owed)}.`}</p><Go of={b} name="Take it out" quiet /></li>; }}</Rows></ul></Show>
  </div>;
}

/** Timing of the latest venue proof returned to this wallet. */
function Speed(p: { session: Session }) {
  const last = () => p.session.view()?.activity.find(a => a.proof)?.proof as VenueProof | undefined;
  return <Show when={last()}>{l => <Panel title="Latest venue proof">
    <Facts of={[["Orders", count(l().orders)], ["Proving time", ms(l().micros / 1000)], ["Proof size", size(l().bytes)]]} />
  </Panel>}</Show>;
}
