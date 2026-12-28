// SPDX-License-Identifier: AGPL-3.0-or-later
// The hall where orders on bundles of goods meet at one price a good, the pool with concentrated liquidity, and the order books.
import { For, type JSX, Match, Show, Switch, createMemo, createResource, createSignal, onCleanup } from "solid-js";
import type { Chain } from "../chain";
import { inWorker, type Prove } from "../../wallet-ext/src/prover";
import { TOKEN, base58, count, decimal, ms, plainly, said, short, sol, some, token, units } from "../format";
import { recordQuoteMs } from "../lens";
import { matchingHallOrders, priceOf, quoteCombinatorialHallLocal } from "../quoting";
import { ORDER_FEE, captureFloor, priceWithFloor, publicQuotes, type PublicQuote, type QuoteFloor } from "../lib/public_quotes";
import { canOpenBook, publicHallReady } from "../../wallet-ext/src/readiness";
import { actionMethod, marketReady } from "../lib/settlement";
import type { Session } from "../session";
import { collection, offerReturns } from "../../wallet-ext/src/book-receipt";
import { checkResult, latestOrder } from "../../wallet-ext/src/ledger";
import type { HallOrder, HallResult, Markets as All } from "../../wallet-ext/src/node";
import { AgentIntentHook, Bar, Choice, TheoremChip, Facts, Field, Go, Lines, Outcome as ActionOutcome, Panel, Rows, Sum, Turn, bad, doing, good } from "../ui";
import { hallLink, matchesHall } from "../lib/partition_open";
import { isPortfolioMarket } from "../../wallet-ext/src/portfolio";
import { ClaimsView } from "./claims";
import { PortfolioPage } from "./portfolio";
import { MarketInstruments } from "./market_instruments";
import { WayOut } from "./way_out";

type Hall = All["hall"];

const names = (h: Hall, [a, b]: readonly [number, number]) => h.market.goods.slice(a, b + 1).map(g => g.name);
const bundle = (h: Hall, b: readonly [number, number]) => names(h, b).join(" + ");
/** What a price vector makes of a basket. */
const cost = (prices: readonly (string | bigint)[], [a, b]: readonly [number, number]) => prices.slice(a, b + 1).reduce<bigint>((s, p) => s + BigInt(p), 0n);

export function Markets(p: {
  chain: Chain; session: Session; kind: string; address: string; at: string;
  tools: (data: () => All) => JSX.Element;
}) {
  const { chain, session, kind, address, at } = p;
  const request = createMemo(() => {
    const network = chain.network(), batches = chain.state()?.batches;
    return network && batches && chain.runs().markets ? { network, url: chain.url(), batches } : undefined;
  });
  const [all, { refetch }] = createResource(request, async key => ({
    key, result: await chain.node().markets().catch(e => ({ error: said(e) })),
  }));
  // A transient read failure keeps this node’s draft visible but inert. An
  // authoritative absence, a network change or a different URL clears it.
  const result = () => {
    const source = request(), latest = all.latest;
    return source && latest && latest.key.network === source.network && latest.key.url === source.url ? latest.result : undefined;
  };
  const snapshot = createMemo<{ source: NonNullable<ReturnType<typeof request>>; data: All } | undefined>(previous => {
    const source = request(), data = result();
    if (!source || data === null) return;
    if (bad(data)) return previous?.source.network === source.network && previous.source.url === source.url ? previous : undefined;
    const value = good(data);
    return value ? { source, data: value } : undefined;
  });
  const m = () => snapshot()?.data;
  const refreshing = () => !!bad(result()) || all.loading || request()?.batches !== all.latest?.key.batches;
  const observation = () => {
    const market = kind === "claims" && m()?.claims.find(c => c.of.address === address);
    return market && market.baseObservation ? { market, feed: market.baseObservation } : undefined;
  };
  // No fallback to a different book, claim market, or pool when an address
  // disappears. Keep the form bound to this exact selection on batch refresh.
  const available = (a: All) => {
    switch (kind) {
      case "portfolio":
      case "new": return true;
      case "clmm": return a.clmm.address === address;
      case "book": return a.books.some(b => b.address === address);
      case "claims": return a.claims.some(c => c.of.address === address);
      case "hall": return a.hall.address === address;
      default: return false;
    }
  };
  // During a refresh the old draft stays mounted inside the inert section.
  // Only the current account and operation can reopen it after the reply.
  const closed = createMemo((previous: boolean) => {
    const a = m();
    if (!a) return true;
    if (refreshing()) return previous;
    switch (kind) {
      case "hall": return !marketReady(chain, a, "hall", address, a.hall);
      case "clmm": return !marketReady(chain, a, "clmm", address, a.clmm);
      case "book": return !marketReady(chain, a, "orderbook", address, a.books.find(b => b.address === address));
      case "claims": return !marketReady(chain, a, "claims", address, a.claims.find(c => c.of.address === address));
      default: return true;
    }
  }, true);
  const publicHalls = (a: All) => {
    const s = chain.state();
    if (kind !== "claims" || !s || !chain.network()?.oneTime) return [];
    return (a.bearerPartitions ?? []).filter(v => v.basisOf === address &&
      publicHallReady(actionMethod(chain), s, a, v) && matchesHall(at, v.hall!.address)).map(v => v.hall!.address);
  };
  const tools = (a: All) => kind !== "new" && (
    !!a.darkLadder
    || (a.autopoieticVenues?.length ?? 0) > 0
    || (a.bearerPartitions?.length ?? 0) > 0
    || (a.polytopeCovers?.length ?? 0) > 0
    || a.claims.some(c => !!c.dealer)
    || a.claims.filter(c => !c.outcome).length >= 2
  );
  const ready = () => { const a = good(session.view()?.account); return a?.mine && !a.plain ? a : undefined; };
  const wallet = () => session.me()?.address;
  // A wallet that is set to another network has an address here and no ledger, which throws before there is a promise to catch.
  const [key] = createResource(wallet, async owner => {
    try { return { owner, address: await session.accountKey() }; } catch { return { owner, address: undefined }; }
  });
  const here = () => key.latest?.owner === wallet() ? key.latest?.address : undefined;
  const [goods] = createResource(() => (kind === "hall") && ready() && m() && wallet() ? { owner: wallet(), batch: chain.state()?.batches } : undefined,
    async ({ owner }) => {
      try { return { owner, list: await session.ledger().goods() }; } catch { return { owner, list: undefined }; }
    });
  const holdings = () => goods.latest?.owner === wallet() ? goods.latest?.list ?? [] : [];
  const lastOrder = () => (kind === "clmm" || kind === "book") && <LastOrder session={session} />;
  return <>
    <Show when={!m() || !available(m()!)}>{lastOrder()}</Show>
    <Show when={bad(result())}>{error => <p class="banner" role="alert">
      Could not load markets. {error()}{" "}
      <button type="button" class="text" disabled={all.loading} onClick={() => void refetch()}>Try again</button>
    </p>}</Show>
    <Switch>
      <Match when={result() === null || (chain.network() && !chain.runs().markets)}>
        <p class="empty" role="status">{chain.network()?.name ?? "This network"} has no markets. <a href="#/network/node">Choose another node</a></p>
      </Match>
      <Match when={!m() && !bad(result())}><p class="empty" role="status">Loading market actions…</p></Match>
      <Match when={m() && !available(m()!)}>
        <p class="empty" role="status">This venue is unavailable. <a href="#/markets">View current markets</a></p>
      </Match>
      <Match when={kind === "portfolio" && m()}>{x =>
        <PortfolioPage address={address} desk={{ chain, session, claim: undefined, get all() { return x(); },
          get refreshing() { return refreshing(); }, refresh: () => void refetch() }} />
      }</Match>
      <Match when={observation()} keyed>{({ market, feed }) => <>
        <Show when={refreshing()}><p role="status">Showing the last observation reported by this node.</p></Show>
        <div class="columns">
          <Panel title="WETH/USDC on Base" note="This feed records a price for one block. It holds no funds and takes no orders.">
            <Facts of={[
              ["Base block", count(BigInt(feed.baseBlock))],
              ["USDC per WETH", market.outcome === null ? "Awaiting settlement" : market.outcome.number === null
                ? "No price settled by the deadline" : decimal(BigInt(market.outcome.number), 6)],
              ["Opening slot", count(BigInt(market.of.opens))],
              ["Deadline slot", count(BigInt(market.of.deadline))],
              ["Pool on Base", <code>0x{feed.pool}</code>],
              ["Ethereum checkpoint", <code>0x{feed.ethereumCheckpoint}</code>],
            ]} />
          </Panel>
          <Panel title="Outcome weights" note={`The weights add up to ${count(BigInt(market.of.q))}. A missed deadline splits them evenly, with rounding.`}>
            <Facts of={market.of.legs.map((label, i): [string, string] =>
              [label, market.outcome ? count(BigInt(market.outcome.pays[i]!)) : "Pending"])} />
          </Panel>
        </div>
      </>}</Match>
      <Match when={m()}>{x => <>
        <Show when={refreshing()}><p role="status">{bad(result()) ? "Showing the last market snapshot." : "Updating markets."} Orders are paused.</p></Show>
        <div inert={refreshing()}>
        <Show when={kind !== "new"}><section class="market-account" aria-label="Your account">
          <Show when={ready()} fallback={<p>Open and fund your account to trade here. <a href="#/you">Open your account</a></p>}>
            {a => <div class="purse"><Facts of={[["SOL", sol(a().lamports)], [TOKEN, a().asset === x().asset ? token(a().tokens) : token(0n)], ...holdings().filter(g => g.amount !== "0").map(g => [g.name, count(BigInt(g.amount))] as [string, string])]} /></div>}
          </Show>
          <WayOut session={session} into="trade" />
        </section></Show>
        <For each={publicHalls(x())}>{id => <PublicBid session={session} all={x()} id={id} ready={!!ready()} />}</For>
        <Show when={kind === "claims" && at.startsWith("hall/") && !publicHalls(x()).length}>
          <p class="notice" role="status">This public hall is unavailable on the current network.</p>
        </Show>
        <Show when={closed() && kind !== "new" && !at.startsWith("hall/")}><p class="notice" role="status">
          <Show when={kind === "claims" && x().claims.some(c => c.of.address === address && c.dealer &&
            marketReady(chain, x(), "scoringDealer", c.dealer.address, c.dealer))}
            fallback={<>{kind === "claims" ? "Private claim orders are unavailable here." : "Trading needs current proof support for this account."} <a href="#/markets/notes">Trade where you can</a></>}>
            Choose Dealer to buy or sell public bearer claims. Private claims and private orders are unavailable here.
          </Show>
        </p></Show>
        <MarketInstruments enabled={tools(x())} chain={chain} session={session} all={x()} otherTabs={lastOrder()} claim={kind === "claims" ? address : undefined}
          hallRoute={kind === "claims" && at.startsWith("hall/") ? at : undefined} refreshing={refreshing()} refresh={() => void refetch()}>
        <Switch>
          <Match when={kind === "hall"}>
            <HallView chain={chain} session={session} of={x()} closed={closed()} ready={!!ready()} at={at} />
          </Match>
          <Match when={kind === "clmm"}>
            <PoolView fresh={!refreshing()} chain={chain} session={session} of={x()} closed={closed()} ready={!!ready()} at={at} />
          </Match>
          <Match when={kind === "claims" || kind === "new"}>
            <ClaimsView closed={closed()} refresh={() => void refetch()} chain={chain} session={session} of={x()} ready={!!ready()} address={kind === "new" ? null : address} at={at} />
          </Match>
          <Match when={kind === "book"}>
            <Offers fresh={!refreshing()} chain={chain} session={session} of={x()} closed={closed()} ready={!!ready()} here={here()} at={at}
              book={x().books.find(b => b.address === address)!} />
          </Match>
        </Switch>
        </MarketInstruments>
        {p.tools(x)}
        </div>
      </>}</Match>
    </Switch>
  </>;
}

// --- The hall ---

function HallView(p: { chain: Chain; session: Session; of: All; closed: boolean; ready: boolean; at: string }) {
  // One on-demand public certificate reader shared by all outcomes on this page.
  const reader = inWorker(() => new Worker(new URL("../prover.worker.ts", import.meta.url), { type: "module" }));
  onCleanup(() => { void reader.close(); });
  const hall = () => p.of.hall, goods = () => hall().market.goods, level = () => BigInt(hall().market.level);
  const initial = `0-${goods().length - 1}`;
  const [sell, setSell] = createSignal(false), [what, setWhat] = createSignal(initial), [lots, setLots] = createSignal("2"), [limit, setLimit] = createSignal("0.075");
  // A bundle is of neighbours in the list: with those, one price a good always exists.
  const runs = () => goods().flatMap((_, a) => goods().slice(a).map((_, i) => [a, a + i] as const)).sort((x, y) => (x[1] - x[0]) - (y[1] - y[0]));
  const basket = createMemo<[number, number]>(() => { const [a, b] = what().split("-").map(Number); return [a!, b!]; });
  const many = () => { const n = units(lots(), 0); return n && n <= BigInt(hall().market.most) ? n : undefined; };
  /** The limit as the hall takes it: a number of its levels. */
  const levels = () => {
    const n = units(limit(), 9), step = level();
    return n && step > 0n && n % step === 0n && n / step < BigInt(hall().market.levels) ? n / step : undefined;
  };
  // Whether orders are sealed here is the network's to say, before there is a wallet. They are paid from the open account: whoever checks notes at the door of the pool could
  // not look at a sealed payment.
  const canSeal = () => p.chain.network()?.sealers != null || p.chain.network()?.tibeMasterPk != null;
  /** Who could read a sealed order before its time: whoever has enough of the keys. The network lists the holders' keys and not who they are. */
  const early = () => { const s = p.chain.status()?.sealed; return s ? ` Any ${s.threshold} of the ${s.seats} keys open it, and this page cannot tell whether one person holds that many.` : ""; };
  const [private_, setPrivate] = createSignal(false), [shut, setShut] = createSignal(canSeal());
  const closed = () => shut() && canSeal(), unavailable = () => shut() && !canSeal();
  const pays = () => private_() && !sell() && !shut();
  const matching = createMemo(() => matchingHallOrders(hall()));
  const localHallQuote = createMemo(() => {
    const n = many(), l = levels();
    if (!n || !l) return undefined;
    const resting = matching().map(o => ({
      sell: o.sell,
      basket: o.basket,
      limitLamports: BigInt(o.limit),
      lots: BigInt(o.lots),
    }));
    const res = quoteCombinatorialHallLocal(
      goods().length,
      [{ sell: sell(), basket: basket(), limitLamports: l * level(), lots: n, isCandidate: true }, ...resting],
    );
    recordQuoteMs(res.quoteMs);
    return res;
  });
  const pricePrefix = createMemo(() => {
    const prefix = [0n];
    for (const price of localHallQuote()?.pricesLamports ?? []) prefix.push(prefix[prefix.length - 1]! + price);
    return prefix;
  });
  const estimate = ([a, b]: readonly [number, number]) => {
    const prefix = pricePrefix();
    return b + 1 < prefix.length ? sol(prefix[b + 1]! - prefix[a]!) : "–";
  };
  const place = doing(async () => {
    const n = many(), l = levels();
    if (unavailable()) throw new Error("This network cannot seal orders. Choose Public to continue.");
    if (!n) throw new Error(`Enter a whole number from 1 to ${hall().market.most}.`);
    if (level() <= 0n) throw new Error("The hall has no positive price step.");
    if (!l) throw new Error(`Prices go in steps of ${sol(level())}, up to ${sol(level() * BigInt(hall().market.levels - 1))}.`);
    return p.session.act(x => closed() ? x.sealedBasket(sell(), basket(), l, n) : x.basket(sell(), basket(), l, n, pays()));
  });
  const mine = () => hall().ended.filter(d => d.owner === p.session.me()?.publicKey), waits = () => hall().waiting.filter(d => d.owner === p.session.me()?.publicKey);
  const take = doing(() => p.session.act(x => x.collect()));
  const left = () => Math.max(0, Number(hall().closes) - Number(p.of.slot));
  const say = () => {
    const got = localHallQuote(), n = many(), l = levels();
    if (!n) return `Enter a whole number from 1 to ${hall().market.most}.`;
    if (level() <= 0n) return "The hall has no positive price step.";
    if (!l) return `Enter a multiple of ${sol(level())}, up to ${sol(level() * BigInt(hall().market.levels - 1))}.`;
    if (!got) return "Quote unavailable.";
    const each_ = got.candidateBundlePriceLamports, some_ = got.candidateFilledLots;
    return some_ === 0n ? <>No fill at this limit. Estimated prices are {got.pricesLamports.map((x, i) => `${goods()[i]!.name} ${sol(x)}`).join(", ")}.</>
      : <>Estimated fill <b>{count(some_)} of {count(n)}</b> at <b>{sol(each_)}</b> each</>;
  };
  return <div class="columns">
    <Show when={p.at.startsWith("order/")}>
      <Panel title="Selected order" class="full" side={<a href={"#/markets/hall/" + base58(hall().address)}>All orders</a>}>
        <Show when={hall().waiting.find(o => o.deposit === p.at.slice(6))} fallback={
          <Show when={hall().ended.find(o => o.deposit === p.at.slice(6))} fallback={<p class="empty">The hall no longer lists this deposit.</p>}>
            {o => <p>Batch {o().batch} has cleared. {o().owner === p.session.me()?.publicKey ? "Collect this order with the others below." : "Only the owner can collect."}</p>}
          </Show>
        }>
          {o => <Orders hall={hall()} of={[o()]} me={p.session.me()?.publicKey} />}
        </Show>
      </Panel>
    </Show>
    <Show when={!p.closed}><Panel title="Place an order" note="Buy or sell goods together. Each good clears at one price across all bundles in the batch.">
      <div class="form">
        <Choice name="Side" of={[["buy", "Buy"], ["sell", "Sell"]]} value={sell() ? "sell" : "buy"} set={v => setSell(v === "sell")} />
        <Choice name="Goods to trade" of={runs().map(r => [r.join("-"), bundle(hall(), r)] as const)} value={what()} set={setWhat} />
        <div class="pair"><Field name={basket()[0] === basket()[1] ? "How many" : "How many bundles"} value={lots()} set={setLots} numeric />
          <Field name={sell() ? "Minimum price each" : "Maximum price each"} unit="SOL" value={limit()} set={setLimit} numeric /></div>
        <Show when={canSeal() || shut()}><Choice name="Who can read it" of={[["shut", "Slot-encrypted until close"], ["open", "Public"]]} value={shut() ? "shut" : "open"} set={v => setShut(v === "shut")} /></Show>
        <Show when={unavailable()}><p role="alert">This network cannot seal orders. Choose Public to continue.</p></Show>
        <Show when={closed()}><p class="fine">Your order is encrypted on this device. Everyone can see your account. The committee opens the order in the last slot, even if the producer excludes it from the batch.{early()}</p></Show>
        <Show when={!sell() && !shut()}><Choice name="Pay from" of={[["open", "Your account"], ["note", "A private note"]]} value={private_() ? "note" : "open"} set={v => setPrivate(v === "note")} /></Show>
        <Show when={!shut()}><p class="fine">Your order and account are public. <Show when={pays()}>Others cannot see which <a href="#/you/notes">private note</a> paid.</Show></p></Show>
        <p class="quote" role="status">{say()}</p>
        <Show when={localHallQuote()}>{q => <>
          <details class="chapter">
            <summary>Compare bundle prices</summary>
            <p class="fine">Estimates use the current orders and your selection. Choose a bundle to recalculate.</p>
            <div class="scroll">
              <table>
                <thead><tr><th>Bundle</th><th class="n">Estimated price</th></tr></thead>
                <tbody><For each={runs()}>{r =>
                  <tr>
                    <td><button type="button" aria-pressed={what() === r.join("-")}
                      onClick={() => setWhat(r.join("-"))}>{bundle(hall(), r)}</button></td>
                    <td class="n">{estimate(r)}</td>
                  </tr>}
                </For></tbody>
              </table>
            </div>
          </details>
          <details>
            <summary>Check the estimated prices</summary>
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
          </details>
          <Show when={!unavailable()}><details>
            <summary>Submit through the wallet API</summary>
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
          </details></Show>
        </>}</Show>
        <Show when={many() && levels()}><p class="fine">
          {sell() ? <>The hall holds {count(many()!)} of each selected good. Collect unsold goods after clearing.</>
            : <>The hall holds up to <b>{sol(many()! * levels()! * level())}</b>. Collect your goods and change after clearing.</>}
          {closed() ? " Sealing costs an additional fee." : sell() ? "" : " The network fee is 0.000005 SOL."}
        </p></Show>
        <Show when={p.ready || (pays() && p.session.me())} fallback={<p class="empty"><a href="#/you">Open your account</a> first.</p>}><Go of={place} name={shut() ? "Place slot-encrypted order" : "Place public order"} disabled={!many() || !levels() || unavailable()} busy={closed() ? "Waiting for the batch to close…" : pays() ? "Proving on this device…" : "Placing your order…"} /></Show>
      </div>
    </Panel></Show>
    <div class="stack">
      <Show when={!p.closed && mine().length}><Panel title="Collect from this hall">
        <ul class="log"><For each={mine()}>{d => <li><strong>{d.takes.map(t => t.asset === "0" ? sol(t.amount) : `${t.amount} ${goods().find(g => g.asset === t.asset)?.name ?? t.asset}`).join(", ") || "Nothing"}</strong><span>batch {d.batch}</span></li>}</For></ul>
        <Go of={take} name="Collect all" />
      </Panel></Show>
      <Panel title={`Batch ${hall().batch}`} side={<small>Closes in {some(left(), "slot")}</small>}
        note={!matching().length ? "No matching orders in this batch." : hall().waiting.length ? "Open orders" : "House offers for the next order"}>
        <Show when={waits().length}><p class="fine">{some(waits().length, "order")} of yours {waits().length === 1 ? "is" : "are"} in the hall.</p></Show>
        <Show when={matching().length}>
          <Orders hall={hall()} of={matching()} me={p.session.me()?.publicKey} />
        </Show>
      </Panel>
      <Panel title="Store accounts">
        <Facts of={goods().map((g, i) => {
          const address = hall().stores[i];
          return [g.name, address ? <a class="who" href={"#/network/account/" + base58(address)}>{short(base58(address))}</a> : "Unavailable"];
        })} />
      </Panel>
    </div>
    <Panel title="Clearing results" class="full">
      <Show when={hall().resolved.length} fallback={<p class="empty">No batch of the hall has been cleared yet.</p>}>
        <For each={hall().resolved}>{(r, i) => <Outcome reader={reader} hall={hall()} of={r} open={p.at ? p.at === "batch/" + r.batch || p.at === r.batch : i() === 0} me={p.session.me()?.publicKey} />}</For>
      </Show>
    </Panel>
  </div>;
}

function Orders(p: { hall: Hall; of: (HallOrder & { house: boolean; owner?: string; deposit?: string })[]; me?: string | undefined }) {
  return <div class="scroll"><table class="orders stacks">
    <thead><tr><th>Order</th><th class="n">Quantity</th><th class="n">Limit each</th><th>Trader</th></tr></thead>
    <tbody><For each={p.of}>{o => <tr>
      <td data-name="Order"><span data-tone={o.sell ? "bad" : "good"}>{o.sell ? "Sell" : "Buy"}</span>{" "}
        <Show when={o.deposit} fallback={bundle(p.hall, o.basket)}>{d =>
          <a href={"#/markets/hall/" + base58(p.hall.address) + "/order/" + d()}>{bundle(p.hall, o.basket)}</a>
        }</Show>
      </td>
      <td data-name="Quantity" class="n">{count(BigInt(o.lots))}</td><td data-name="Limit each" class="n">{sol(o.limit)}</td>
      <td data-name="Trader">{o.house ? "House" : o.owner === p.me ? "You" : short(base58(o.owner ?? ""))}</td>
    </tr>}</For></tbody>
  </table></div>;
}

/** A cleared batch, and what this browser finds when it checks it. */
function Outcome(p: { reader: Prove; hall: Hall; of: HallResult; open: boolean; me?: string | undefined }) {
  const goods = () => p.hall.market.goods;
  const [check] = createResource(() => p.of.seq, async () => { try { const at = performance.now(); return { ...await checkResult(p.reader, goods().length, p.of), took: performance.now() - at }; } catch (e) { return { error: (e as Error).message }; } });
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
        <p class="fine">Checked in this browser in {ms(c().took)}. No lower prices clear the batch. <a href={"#/network/batch/" + p.of.seq}>View ledger batch {p.of.seq}</a></p>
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

// One account read per public snapshot, shared by both sides of a
// comparison and by all the maker's receipts. A late result stays with
// its original market object, network and header.
function bookCheck(p: { chain: Chain; session: Session; of: All; fresh: boolean }) {
  const key = createMemo(() => {
    const m = p.of, state = p.chain.state(), network = p.chain.network();
    const existing = m.books.find(b => b.shared), address = existing?.address ?? m.openSharedBook?.address;
    if (p.fresh && address && state && network && state.slot === m.slot)
      return { m, state, network, address, launch: !existing };
  });
  const [read] = createResource(key, async source => {
    try {
      const { state, network, address, m } = source;
      const ledger = await p.session.anyLedger();
      await ledger.checkSharedBook(network.anchor, state, m, address);
      const review = { address, opening: source.launch, anchor: network.anchor, slot: state.slot, commitment: state.commitment, asset: m.asset, feeParts: m.feeParts };
      return { source, review };
    } catch (e) { return { source, issue: said(e) }; }
  });
  return (address: string) => {
    const source = key(), result = read.latest;
    if (!source || source.address !== address || result?.source !== source)
      return { issue: "Checking the shared book…", review: undefined };
    return { issue: result.issue, review: result.review };
  };
}
type BookCheck = ReturnType<typeof bookCheck>;

function BookStatus(p: { check: BookCheck; address: string; launch?: boolean }) {
  const result = () => p.check(p.address);
  return <div class="fine" role="status">
    <Show when={result().review} fallback={<p>{result().issue} Shared orders are paused.</p>}>{r => <>
      <p>{p.launch ? "Checked the opening address, trading fee and minimum deposits. The first offer creates the account."
        : "Checked the offers, posting nonces and reserves against the signed state at slot " + r().slot + "."}</p>
      <p>Shared book <span class="mono" style={{ "overflow-wrap": "anywhere" }}>{base58(r().address)}</span> · Asset {r().asset}</p>
    </>}</Show>
  </div>;
}

function PoolView(p: { fresh: boolean; chain: Chain; session: Session; of: All; closed: boolean; ready: boolean; at: string }) {
  const check = bookCheck(p);
  const pool = () => p.of.clmm, now = () => priceOf(pool().sqrtPrice), opened = onceOpen(p);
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
      <Show when={opened()} fallback={<LastOrder session={p.session} />}>
        <Order check={check} chain={p.chain} session={p.session} ready={p.ready} fresh={p.fresh} all={p.of} book={null} mid={now()} />
      </Show>
      <Panel title="Liquidity by price" note={<>The pool holds {sol(pool().reserves.lamports)} and {token(pool().reserves.tokens)} across fixed liquidity. Prices are in SOL per {TOKEN}.</>}>
        <div class="scroll"><table><thead><tr><th>From</th><th>To</th><th>Relative liquidity</th></tr></thead>
          <tbody><For each={shown()}>{r => <tr data-here={r.here || undefined}>
            <td>{decimal(r.from, 9)}</td><td>{decimal(r.to, 9)}</td>
            <td><Bar of={Number(r.liquidity) / Number(most())} />{String(r.liquidity * 100n / most())}%{r.here ? " (current)" : ""}</td>
          </tr>}</For></tbody>
        </table></div>
      </Panel>
    </div>
  </div>;
}

/** Whether the market has been open since the page showed it. For a moment after each batch it is not, until the light client has the batch too. The order's form stays through that with what
 * came of the order: it takes none without a current quote. */
const onceOpen = (p: { closed: boolean }) => createMemo<boolean>(was => was || !p.closed, false);

/** The most recent public order in this wallet's Activity, even if its
 * original quote, selected offer or entire venue has since disappeared. */
const lastPublicOrder = (session: Session) => session.me() && latestOrder(session.view()?.activity ?? []);
function LastOrder(p: { session: Session }) {
  return <Show when={lastPublicOrder(p.session)}>{entry => {
    const order = () => entry().publicOrder, address = () => base58(order().address);
    return <div aria-label="Last public order" role="group">
      <small>Last order · {order().sell ? token(order().amount) : sol(order().amount)} to{" "}
        <a href={"#/markets/" + order().venue + "/" + address()}>{order().venue === "clmm" ? "pool" : "book"} {short(address())}</a>
        <Show when={entry().seq}>{seq => <> · As of <a href={"#/network/batch/" + seq()}>batch {seq()}</a></>}</Show>
        <Show when={entry().status === "unconfirmed"}> · <strong>Unconfirmed</strong></Show>
      </small>
      <p class="outcome" data-is={entry().status} role={entry().status === "failed" ? "alert" : "status"}>
        {entry().status === "working" ? "Sending order. Waiting for the batch…" : plainly(entry().detail, order().asset)}
      </p>
    </div>;
  }}</Show>;
}

/** One public order. Only an explicit review changes the selected venue. */
function Order(p: { check: BookCheck; chain: Chain; session: Session; ready: boolean; fresh: boolean; all: All; book: string | null; mid: bigint; offer?: All["books"][number]["slots"][number] | undefined }) {
  const initial = p.book ?? p.all.clmm.address, asset = p.all.asset;
  const [sell, setSell] = createSignal(p.offer ? !p.offer.ask : false);
  const [amount, setAmount] = createSignal(""), [slack, setSlack] = createSignal("0.5");
  const [limit, setLimit] = createSignal(p.offer && !p.all.books.find(b => b.address === p.book)?.takersOnly
    ? decimal(BigInt(p.offer.price), 9).replaceAll(",", "") : "");
  const [setting, setSetting] = createSignal(!!p.offer);
  const [review, setReview] = createSignal<{ address: string; venue: PublicQuote["venue"]; snapshot: All }>();
  const draft = createMemo(() => ({
    sell: sell(), give: units(amount(), sell() ? 6 : 9) ?? 0n, tolerance: units(slack(), 2) ?? -1n,
    limit: limit().trim() ? units(limit(), 9) ?? 0n : undefined,
  }));
  const quotes = createMemo(() => {
    const m = p.all, state = p.chain.state();
    const slot = p.fresh && p.chain.link().is === "up" ? state?.slot : undefined;
    return publicQuotes(m, { ...draft(), slot, asset: state?.of && state.of.asset !== asset ? "" : asset },
      (kind, v) => marketReady(p.chain, m, kind, v.address, v));
  });
  const selected = (r: PublicQuote) => r.address === (review()?.address ?? initial) &&
    r.venue === (review()?.venue ?? (p.book === null ? "clmm" : "book"));
  const row = createMemo(() => quotes().find(selected));
  const [comparison, setComparison] = createSignal<{ floor: QuoteFloor; snapshot: All; name: string }>();
  const current = createMemo(() => {
    const saved = comparison();
    if (!saved) return true;
    const f = saved.floor, d = draft();
    return saved.snapshot === p.all && f.give === d.give && f.sell === d.sell && f.limit === d.limit &&
      f.tolerance === d.tolerance && f.address !== row()?.address &&
      quotes().some(r => r.address === f.address && r.kind === f.kind && r.fill?.pays === f.pays);
  });
  const terms = createMemo(() => current() ? priceWithFloor(row(), comparison()?.floor) : undefined);
  const shared = () => row()?.kind === "shared" ? row()?.address :
    comparison()?.floor.kind === "shared" ? comparison()?.floor.address : undefined;
  const blocked = () => !terms() || terms()!.short || (!!shared() && !p.check(shared()!).review);
  const expired = () => !!review() && review()!.snapshot !== p.all;
  const q = createMemo(() => {
    const fill = row()?.fill;
    if (fill) recordQuoteMs(fill.quoteMs);
    return fill;
  });
  const out = (n: bigint) => sell() ? sol(n) : token(n);
  const label = (r: PublicQuote) => r.name + " " + short(/^[0-9a-f]{64}$/.test(r.address) ? base58(r.address) : "—");
  const account = () => p.ready ? good(p.session.view()?.account) : undefined;
  const has = () => {
    const a = account();
    if (!a) return;
    const cash = BigInt(a.lamports);
    return sell() ? (a.asset === asset ? BigInt(a.tokens) : 0n) : cash > ORDER_FEE ? cash - ORDER_FEE : 0n;
  };
  const funds = () => {
    const a = account();
    if (!a) return "Open your account first.";
    if (BigInt(a.lamports) < ORDER_FEE) return "You need SOL for the network fee.";
    if (draft().give > has()!) return sell() ? `Not enough ${TOKEN} for this order.` : "Not enough SOL for the order and network fee.";
  };
  let mounted = true;
  onCleanup(() => { mounted = false; });
  const go = doing(async () => {
    const r = row(), input = draft(), m = p.all, network = p.chain.network(), state = p.chain.state();
    const saved = comparison(), price = terms();
    if (!price || blocked() || !r?.fill || !network || !state || expired() || funds()) throw new Error(funds() ?? "Review a current quote first.");
    const { address, fill } = r, ledger = p.session.ledger(), choice = review();
    const book = r.venue === "book" ? address : null;
    const venue = book === null ? { venue: "clmm" } : { venue: "book", address: book };
    // The wallet separately checks any comparison before signing the chosen order.
    const answer = await p.chain.node().marketQuote<{ pays: string; crosses: number; proofSteps: number | null }>(
      { ...venue, sell: input.sell, amount: String(input.give) });
    if (!mounted || ledger !== p.session.ledger() || network !== p.chain.network() || state.commitment !== p.chain.state()?.commitment || state.slot !== p.chain.state()?.slot ||
        m !== p.all || input !== draft() || choice !== review() || saved !== comparison() || blocked() || !row()?.fill || funds() ||
        answer.pays !== String(fill.pays) || answer.crosses !== fill.crosses ||
        (answer.proofSteps !== null && answer.proofSteps !== fill.steps)) {
      throw new Error("The order or quote changed. Review it again.");
    }
    const prior = lastPublicOrder(p.session)?.id;
    try {
      await p.session.actEntry(x => x.trade(book, input.sell, input.give, price.least, fill.bound, {
        kind: r.kind, sell: input.sell, give: input.give, ...(saved && { floor: saved.floor }),
        anchor: network.anchor, commitment: state.commitment, slot: m.slot, asset, feeParts: m.feeParts, address, pays: fill.pays,
      }));
    } catch (e) {
      // Only pre-submission errors belong to the draft. Once sent, Activity
      // records even a refusal or a lost reply, and can revise it later.
      if (mounted && p.session.me() && ledger === p.session.ledger() && lastPublicOrder(p.session)?.id === prior) throw e;
    }
  });
  const choose = (r: PublicQuote) => {
    if (!r.fill || !quotes().includes(r) || go.state().is === "busy") return;
    go.clear();
    setReview({ address: r.address, venue: r.venue, snapshot: p.all });
  };
  const compare = (r: PublicQuote) => {
    if (!r.fill || selected(r) || !quotes().includes(r) || go.state().is === "busy") return;
    go.clear();
    const floor = captureFloor(r, { ...draft(), slot: p.all.slot, asset });
    setComparison({ floor, snapshot: p.all, name: label(r) });
  };
  const gives = () => sell() ? TOKEN : "SOL", gets = () => sell() ? "SOL" : TOKEN;
  const rate = () => {
    const n = draft().give, got = q()?.pays;
    if (!got || !n) return;
    return sell() ? Number(n) * 1000 / Number(got) : Number(got) * 1000 / Number(n);
  };
  const turn = () => { const got = q()?.pays; setSell(!sell()); setLimit(""); if (got) setAmount(decimal(got, sell() ? 6 : 9).replaceAll(",", "")); };
  const original = () => (review()?.address ?? initial) === initial;
  const previous = () => lastPublicOrder(p.session)?.status;
  return <Panel title={original() ? (p.book === null ? "Trade with the pool" : "Trade with this book") : "Review public order"}
    note={row()?.venue === "clmm" ? "Orders are public. The pool’s liquidity is fixed." : "Orders are public. The best price fills first, then the oldest offer at that price."}>
    <Show when={original() && p.offer}>{s => <p class="note">Selected offer {s().ask ? "sells" : "buys"} {token(s().qty)} at {sol(s().price)} each. Your order trades against the entire book.</p>}</Show>
    <div class="form" onInput={go.clear}>
      <div class="sums"><Sum name="You give" label="Give" of={gives()} value={amount()} set={setAmount} places={sell() ? 6 : 9} most={has()} has={has() === undefined ? undefined : decimal(has()!, sell() ? 6 : 9) + " " + gives() + " available"} />
        <Turn turn={turn} /><Sum name="Estimated receipt" of={gets()} value={q() ? decimal(q()!.pays, sell() ? 9 : 6) : "–"} /></div>
      <Show when={!q()}><p class="fine" role="status">{row()?.reason ?? "Your selected venue is no longer available."}</p></Show>
      <Lines of={[
        ["Venue", row() ? label(row()!) : "Unavailable"],
        rate() !== undefined && ["Price", `1 SOL = ${rate()!.toFixed(2)} ${TOKEN}`],
        ["You get at least", <>{terms() ? out(terms()!.least) : "–"} <button type="button" class="text" aria-expanded={setting()} onClick={() => setSetting(!setting())}>{slack() || "0"}% less</button></>],
        !!q() && ["Goes through", some(q()!.steps, row()?.venue === "clmm" ? "range" : "offer")],
        !!q()?.bound && [sell() ? "Price floor" : "Price ceiling", sol(draft().limit ?? q()!.bound!) + "/" + TOKEN],
        !!q() && ["Trading fee", `${sol(q()!.fee)} (${decimal(BigInt(p.all.feeParts), 2)}%, included)`],
        ["Network fee", sol(ORDER_FEE) + " separately"]]} />
      <Show when={setting()}><div class="slack"><Choice name="Accept at most this much less" of={[["0.1", "0.1%"], ["0.5", "0.5%"], ["1", "1%"], ["3", "3%"]]} value={slack()} set={setSlack} /><Field name="Accept at most this much less" unit="%" value={slack()} set={setSlack} numeric />
        <Show when={!row()?.takersOnly || limit()}><Field name={sell() ? "Do not take the price under (optional)" : "Do not take the price over (optional)"} unit={`SOL/${TOKEN}`} value={limit()} set={setLimit} numeric help={original() ? `Reference price ${decimal(p.mid, 9)} SOL/${TOKEN}` : undefined} /></Show></div></Show>
      <details>
        <summary>Compare public quotes · slot {p.all.slot}</summary>
        <p class="fine">{p.chain.network()?.name} · {sell() ? token(draft().give) : sol(draft().give)} in. Estimates include trading fees. The network fee is separate. No price is reserved.</p>
        <ul class="log"><For each={quotes()}>{r => <li>
          <strong>{label(r)}</strong>
          <Show when={r.fill} fallback={<p>{r.reason}</p>}>{fill => <>
            <p>{out(fill().pays)} · minimum {out(fill().least)}</p>
            <Show when={!selected(r) || expired()} fallback={<small>Selected</small>}>
              <button type="button" class="text" disabled={go.state().is === "busy"} onClick={() => choose(r)}>Review {label(r)}</button>
            </Show>
            <Show when={!selected(r) && (comparison()?.floor.address !== r.address || !current())}>
              {" "}<button type="button" class="text" disabled={go.state().is === "busy"} onClick={() => compare(r)}>Use {label(r)} as minimum</button>
            </Show>
          </>}</Show>
        </li>}</For></ul>
      </details>
      <Show when={comparison()}>{saved => <div class="fine" role="status">
        <p>{saved().name} quoted {saved().floor.sell ? sol(saved().floor.pays) : token(saved().floor.pays)} at slot {saved().floor.slot}.</p>
        <Show when={current()} fallback={<p>Compare again or remove this minimum before placing the order.</p>}>
          <Show when={terms()}>{price => <p>{price().short
            ? "This order falls short by " + out(-price().difference!) + ". Choose another venue or change the minimum."
            : price().difference === 0n ? "Both quotes pay the same amount."
              : "Estimated extra receipt of " + out(price().difference!) + "."}</p>}</Show>
          <p>Your limit uses the higher of this quote and your usual minimum. Only the selected order will be sent.</p>
        </Show>
        <button type="button" class="text" disabled={go.state().is === "busy"} onClick={() => { go.clear(); setComparison(undefined); }}>Remove comparison</button>
      </div>}</Show>
      <Show when={shared()}>{address => <>
        <BookStatus check={p.check} address={address()} />
        <Show when={terms()}>{price => <p>A full fill must pay at least <strong>{out(price().least)}</strong>. No price is reserved.</p>}</Show>
      </>}</Show>
      <Show when={expired() && q()}><p role="status">The snapshot changed. <button type="button" class="text" onClick={() => choose(row()!)}>Review current quote</button></p></Show>
      <Show when={p.ready} fallback={<><LastOrder session={p.session} /><p class="empty"><a href="#/you">Open your account</a> first.</p></>}>
        <Show when={q() && funds()}><p class="fine" role="status">{funds()}</p></Show>
        <Show when={previous() === "unconfirmed"}>
          <p class="fine" role="status">Your last order may still fill. A new order would be a separate trade.</p>
        </Show>
        <Go of={go} disabled={blocked() || expired() || !!funds() || previous() === "working"}
          name={previous() === "unconfirmed" ? "Place a separate order" : "Place the order"} busy="Placing the order…">
          <LastOrder session={p.session} />
        </Go>
        <ActionOutcome of={go} />
      </Show>
      <p class="fine">The order must fill in full. You pay the network fee even if it does not fill.</p>
    </div>
  </Panel>;
}

// --- The books ---

function Offers(p: { fresh: boolean; chain: Chain; session: Session; of: All; closed: boolean; ready: boolean; here: string | undefined; book: All["books"][number]; at: string }) {
  const check = bookCheck(p);
  const book = () => p.book;
  const own = () => p.of.books.find(b => !b.shared && p.here !== undefined && b.makers[0] === p.here);
  // The house's book is for takers alone where proofs settle. Books of the accounts' own are another circuit, and the node says whether it has it.
  const posts = () => book().shared || own()?.address === book().address
    ? !book().takersOnly
    : !!own() || p.of.ownBookProofMode === "l1_proof";
  const side = (ask: boolean) => book().slots.map((s, i) => ({ ...s, i })).filter(s => s.maker !== 0 && s.qty !== "0" && s.ask === ask).sort((a, b) => Number(BigInt(ask ? a.price : b.price) - BigInt(ask ? b.price : a.price)) || Number(a.seq) - Number(b.seq));
  const mid = () => { const a = side(true)[0], b = side(false)[0]; return a && b ? (BigInt(a.price) + BigInt(b.price)) / 2n : BigInt((a ?? b)?.price ?? priceOf(p.of.clmm.sqrtPrice)); };
  const offer = () => {
    const match = /^(?:offer\/)?(\d+)(?:\/(\d+))?$/.exec(p.at);
    if (!match) return;
    const slot = book().slots[Number(match[1])];
    if (!slot?.maker || slot.qty === "0" || (match[2] && slot.seq !== match[2])) return;
    return slot;
  };
  const url = () => "#/markets/book/" + base58(book().address), opened = onceOpen(p);
  const receipt = () => book().shared && p.at.startsWith("collect/") ? p.at.slice(8) : undefined;
  const shared = () => p.of.books.find(b => b.shared && b.address !== book().address);
  return <div class="columns">
    <Show when={receipt() !== undefined}>
      <Panel title="Collect an offer" note="Collecting also cancels any unfilled part.">
        <Show when={p.ready && p.here} fallback={<p>Open the wallet that posted the offer.</p>}>{here =>
          <Show when={!p.closed && book().slots.find(s => s.maker && s.orderId === receipt() && book().makers[s.maker - 1] === here())}
            fallback={<p>This wallet has no available collection for that offer.</p>}>{s =>
            <ul class="log"><OfferReturn check={check} session={p.session} slot={s()} book={book().address} here={here()} asset={p.of.asset} /></ul>
          }</Show>}
        </Show>
        <a href={url()}>View the book</a>
      </Panel>
    </Show>
    <Show when={opened() && receipt() === undefined} fallback={<LastOrder session={p.session} />}>
      <Show when={!p.at || offer()} fallback={<><LastOrder session={p.session} /><p class="empty">This offer is unavailable. <a href={url()}>View all offers</a></p></>}>
        <Order check={check} chain={p.chain} session={p.session} ready={p.ready} fresh={p.fresh} all={p.of} book={book().address} offer={offer()} mid={mid()} />
      </Show>
    </Show>
    <Show when={book().house && shared()}>{b =>
      <Panel title="Shared order book"><a href={"#/markets/book/" + base58(b().address)}>View offers and collect proceeds</a></Panel>
    }</Show>
    <Show when={!p.closed && book().house && p.ready && p.of.openSharedBook &&
      canOpenBook(actionMethod(p.chain), p.chain.state(), p.of, p.of.openSharedBook.address, true) && p.of.openSharedBook}>{at =>
      <Panel title="Start the shared book" note="Your offer opens one book for everyone trading this pair.">
        <Rest check={check} session={p.session} ready={p.ready} own={undefined} mid={mid()} shared={at().address} here={p.here} minimum={p.of.sharedMinimum} />
      </Panel>}
    </Show>
    <Show when={!p.closed && receipt() === undefined}><Switch>
      <Match when={!posts()}><Panel title="Taker-only book"><p class="empty">This proof-settled order book settles taker orders only and does not accept resting maker offers.</p></Panel></Match>
      <Match when={!p.session.me()}><Panel title="Post offers"><p class="empty"><a href="#/you">Open your wallet</a> to post offers in your own book.</p></Panel></Match>
      <Match when={!p.here}><p class="empty">Your order book address is unavailable.</p></Match>
      <Match when={book().shared}>
        <Panel title="Shared offers" note="One trade can fill up to three makers. If the payout changes, request a new quote before signing.">
          <p class="fine">{book().slots.filter(s => s.maker !== 0).length} of {book().slots.length} places in use. A filled order keeps its place until its maker collects. When full, the book still accepts trades and withdrawals.</p>
          <Rest check={check} asset={p.of.asset} session={p.session} ready={p.ready} own={book()} mid={mid()} shared={book().address} here={p.here} minimum={p.of.sharedMinimum} />
        </Panel>
      </Match>
      <Match when={own() && own()!.address !== book().address}>
        <Panel title="Your offers"><p><a href={"#/markets/book/" + base58(own()!.address)}>Open your book</a> to post or withdraw an offer.</p></Panel>
      </Match>
      <Match when={true}>
        <Panel title={own() ? "Post an offer" : "Open your own book"}
          note={own() ? "Offers stay here until they fill or you withdraw them." : "Your first offer opens a separate book under your account."}>
          <Rest session={p.session} ready={p.ready} own={own()} mid={mid()} />
        </Panel>
      </Match>
    </Switch></Show>
  </div>;
}

type Offer = All["books"][number]["slots"][number];
function OfferReturn(p: { check: BookCheck; session: Session; slot: Offer; index?: number; book: string; here: string; asset: string }) {
  const amounts = () => offerReturns(p.slot);
  const collect = doing(() => {
    // Copy every displayed term now, before waiting for the wallet. Rows
    // update in place while the click is being handled.
    const review = p.check(p.book).review;
    if (!review) throw new Error("Check the offer again before collecting.");
    const shared = { address: p.book, review, orderId: p.slot.orderId!,
      collect: collection(p.slot, p.here, p.asset, ORDER_FEE) };
    return p.session.act(x => x.rest(true, 0n, 0n, undefined, shared));
  });
  return <li>
    <strong>{p.slot.ask ? "Sells" : "Buys"} {token(p.slot.qty)} at {sol(p.slot.price)}</strong>
    <p>Offer #{p.slot.orderId} · {p.slot.owed === "0" ? "Unfilled" : p.slot.qty === "0" ? "Filled" : "Partly filled"}</p>
    <Show when={p.index !== undefined && p.slot.qty !== "0"}>
      <a href={"#/markets/book/" + base58(p.book) + "/offer/" + p.index + "/" + p.slot.seq}>View offer</a>
    </Show>
    <Lines of={[
      ["Returned before fees", sol(amounts().cash) + " + " + token(amounts().tokens)],
      ["Network fee", sol(ORDER_FEE)],
      ["Balance change", sol(amounts().cash - ORDER_FEE) + " + " + token(amounts().tokens)],
    ]} />
    <Show when={p.index === undefined}><BookStatus check={p.check} address={p.book} /></Show>
    <p class="fine" style={{ "overflow-wrap": "anywhere" }}>Maker {base58(p.here)}</p>
    <Go of={collect} name={p.slot.qty === "0" ? "Collect proceeds" : "Cancel and collect"} quiet disabled={!p.check(p.book).review || !p.slot.orderId || p.slot.orderId === "0"} />
  </li>;
}

function Rest(p: { check?: BookCheck; asset?: string; shared?: string; minimum?: All["sharedMinimum"]; here?: string | undefined; session: Session; ready: boolean; own: All["books"][number] | undefined; mid: bigint }) {
  const [ask, setAsk] = createSignal(true), [qty, setQty] = createSignal("50"), [price, setPrice] = createSignal(decimal(p.mid * 101n / 100n, 9));
  const parts = () => ({ q: units(qty(), 6) || undefined, at: units(price(), 9) || undefined });
  const full = () => !!p.shared && p.own?.slots.every(s => s.maker !== 0);
  const checked = () => p.shared ? p.check?.(p.shared).review : undefined;
  const minimum = () => {
    const at = parts().at;
    if (!p.shared || !at || !checked()) return 0n;
    const unitsByPrice = (BigInt(p.minimum!.quote) * 1_000_000n + at - 1n) / at;
    const unitsBySide = ask() ? BigInt(p.minimum!.base) : 0n;
    return unitsByPrice > unitsBySide ? unitsByPrice : unitsBySide;
  };
  const holds = () => { const { q, at } = parts(); return q && at ? ask() ? token(q) : sol((q * at + 999_999n) / 1_000_000n) : undefined; };
  const go = doing(async () => {
    const { q, at } = parts(), side = ask(), address = p.shared, review = checked();
    if (!q || !at) throw new Error("Enter an amount and a price above zero.");
    if (address && !review) throw new Error("Wait for the shared book to be checked.");
    return p.session.act(x => x.rest(side, at, q, undefined, address && review ? { address, review } : undefined));
  });
  const mine = () => p.own?.slots.map((s, i) => ({ ...s, i })).filter(s => s.maker !== 0 && (!p.shared || p.own?.makers[s.maker - 1] === p.here)) ?? [];
  const back = (i: number) => doing(() => p.session.act(x => x.rest(true, 0n, 0n, i)));
  return <div class="form">
    <Choice name="Side" of={[["ask", "Sell " + TOKEN], ["bid", "Buy " + TOKEN]]} value={ask() ? "ask" : "bid"} set={v => setAsk(v === "ask")} />
    <div class="pair"><Field name="Amount" unit={TOKEN} value={qty()} set={setQty} numeric /><Field name="Price" unit={`SOL/${TOKEN}`} value={price()} set={setPrice} numeric /></div>
    <Show when={p.shared}><BookStatus check={p.check!} address={p.shared!} launch={!p.own} /></Show>
    <Show when={checked()}><p class="fine">New orders must be worth at least {sol(BigInt(p.minimum!.quote))}. An ask must offer at least {token(BigInt(p.minimum!.base))}. Smaller remainders can still trade or be withdrawn.</p>
      <Show when={minimum() > 0n}><p class="fine">At this price the minimum order is {token(minimum())}. A lower price requires a larger quantity.</p></Show></Show>
    <Show when={holds()}>{h => <p class="fine">The book holds {h()} until the offer fills or you withdraw it. If this network stops for good before then, nothing takes it out yet.</p>}</Show>
    <Show when={p.ready} fallback={<p class="empty"><a href="#/you">Open your account</a> first.</p>}><Go of={go} name={full() ? "Book full" : "Leave the offer"} disabled={(!!p.shared && !checked()) || !holds() || !!full() || (parts().q ?? 0n) < minimum()} busy="Waiting for the batch…" /></Show>
    <Show when={mine().length}><ul class="log"><Rows each={mine()} by={s => `${s.i}/${s.seq}`}>{s => {
      if (p.shared) return <OfferReturn check={p.check!} session={p.session} slot={s} index={s.i} book={p.shared} here={p.here!} asset={p.asset!} />;
      const b = back(s.i); return <li>
      <strong>{s.ask ? "Sells" : "Buys"} {token(s.qty)} at {sol(s.price)}</strong>
      <Show when={s.qty !== "0"}>
        <a href={"#/markets/book/" + base58(p.own!.address) + "/offer/" + s.i + "/" + s.seq}>Offer {s.i + 1}</a>
      </Show>
      <p>{s.owed === "0" ? "Nobody has taken any of it." : `Paid for what was taken: ${s.ask ? sol(s.owed) : token(s.owed)}.`}</p><Go of={b} name="Take it out" quiet /></li>; }}</Rows></ul></Show>
  </div>;
}

/** The binary issuer and its public hall are separate registrations from the source market's notes. */
function PublicBid(p: { session: Session; all: All; id: string; ready: boolean }) {
  const v = () => p.all.bearerPartitions!.find(b => b.hall?.address === p.id)!;
  const hall = () => v().hall!, [lots, size] = createSignal("1"), [price, limit] = createSignal(""), [mask, choose] = createSignal("1");
  const open = () => !hall().cleared && hall().orders.length < hall().maxOrders && BigInt(p.all.slot) + 1n < BigInt(hall().closes);
  const cost = () => {
    return (units(price(), 9) ?? 0n) * (units(lots(), 0) ?? 0n);
  };
  const send = doing(() => p.session.act(l => l.hallBid(p.id, BigInt(mask()), units(lots(), 0) ?? 0n, units(price(), 9) ?? 0n)));
  const terms = () => { const row = v(); return isPortfolioMarket(row) ? row : undefined; };
  return <Panel title="Public partition hall">
    <Show when={terms()}>{row => <>
      <h3>{row().name}</h3>
      <Facts of={[["Issuer", base58(row().address)], ["Set price", sol(row().q)], ["Cutoff", row().cut]]} />
      <a href={hallLink(row().basisOf, p.id)}>Link to this hall</a>
    </>}</Show>
    <Facts of={[["Hall", base58(p.id)], ["Orders", hall().orders.length], ["Closes at slot", hall().closes], ["Expiry slot", v().deadline]]} />
    <p>The node reports L1 proof support for public bids. Check your receipt after submitting. The outcome depends on a reported value at slot {v().publicationSlot}.</p>
    <p>{v().trust}</p>
    <details><summary>Feed and reporter accounts</summary>
      <Facts of={[["Feed", base58(v().feed.address)], ...v().feed.reporters.map((key, i) => ["Reporter " + (i + 1), base58(key)] as [string, string])]} />
    </details>
    <Show when={open()} fallback={<p>This batch takes no more orders.</p>}>
      <label>Claims to buy<select value={mask()} onChange={e => choose(e.currentTarget.value)}>
        <option value="1">{v().legs[0]} (below {v().cut})</option><option value="2">{v().legs[1]} ({v().cut} or above)</option><option value="3">Both claims</option>
      </select></label>
      <Field name="Lots to bid" value={lots()} set={size} numeric />
      <Field name="SOL per lot" value={price()} set={limit} numeric />
      <p>Deposit {sol(cost())} plus a 0.000005 SOL fee. The order and account are public. The hall holds this deposit until clearing or expiry. Collecting the result requires a separate order.</p>
      <Go of={send} name="Place public bid" busy="Placing bid…" disabled={!p.ready || cost() <= 0n} />
    </Show>
  </Panel>;
}
