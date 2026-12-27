// SPDX-License-Identifier: AGPL-3.0-or-later
import "./clearing.css";
import { download } from "./protocol_actions";
import { ErrorBoundary, For, type JSX, Show, createMemo, createResource, createSignal, onCleanup } from "solid-js";
import type { PolytopeSettlePreview, VenueOrderAction, VenueOrderQuote } from "../../wallet-ext/src/ledger";
import type { ClaimMarket, Markets, PolytopeCover } from "../../wallet-ext/src/node";
import { U64, actionJson, words } from "../../wallet-ext/src/node";
import { address32, hex, unhex } from "../../wallet-ext/src/wire";
import { checker, type Chain } from "../chain";
import type { Session } from "../session";
import { isCoverVerified, settlementLabel, unprovedNotice, venueProofMode, venueTakesActs } from "../lib/settlement";
import { base58, count, decimal, money, said, short, sol } from "../format";
import { MarketClient, signingRequest, type MarketOrder, type Portfolio, type SettlementQuote, type SettlementShare } from "../lib/node";
import { type DealerQuote, type Fill, Q62, dealerGrid, dealerHull, densityQ62, foundingSubsidy, prepareDealer, projectedPrices, splineBasis, uint } from "../lib/q3_protocols";
import { actionFee, bearerAction, type BearerOrder, type BearerQuote, checkBearer, endowOrder, liveOpening, lpOrder, readGauge, relayerBountyOrder, type GaugeReply, followedHeads, gaugeAt, tickGaugeOrder, venuePrizeAction, venueSnapshot } from "../lib/venue";
import { Bar, Choice, Copy, CopyButton, Facts, Field, Go, Outcome, Panel, Rows, bad, doing, good } from "../ui";

type Desk = {
  chain: Chain; all: Markets;
  claim: string | undefined; refresh: () => void;
  /** The visitor's wallet, which signs what the ledger's plain legs can say. */
  session: Session;
};
const fresh = () => hex(crypto.getRandomValues(new Uint8Array(32)));
function attempt<T>(read: () => T) {
  try { return read(); } catch (e) { return { error: said(e) }; }
}
const percent = (v: bigint) => decimal(v * 100000n / Q62, 3) + "%";
const amount = (n: bigint) => n < 0n ? "Receive " + sol(-n) : "Pay " + sol(n);
const provedNetwork = (desk: Desk) => desk.chain.runs().proved || desk.chain.status()?.settled_by === "proof";
const venueProofs = (desk: Desk) => desk.all.venueProofs?.length ? desk.all.venueProofs : desk.chain.state()?.venueProofs;
const canActOn = (desk: Desk, direct: unknown, address?: string, venue?: string, l1Proved?: boolean) =>
  venueTakesActs(provedNetwork(desk), direct, venueProofs(desk), address, venue, l1Proved);

export function MarketInstruments(p: Desk & { enabled: boolean; children: JSX.Element }) {
  const [selected, setTab] = createSignal("trade");
  const tab = () => selected() === "dealer" && (!market() || "curve" in market()!.of.shape) ? "trade" : selected();
  const market = () => p.all.claims.find(m => m.of.address === p.claim);
  return <div class="market-desk">
    <Show when={p.enabled}><nav class="switch desk-tabs" aria-label="Market tools">
      <button type="button" aria-pressed={tab() === "trade"} onClick={() => setTab("trade")}>Trade</button>
      <Show when={market() && !("curve" in market()!.of.shape)}>
        <button type="button" aria-pressed={tab() === "dealer"} onClick={() => setTab("dealer")}>Dealer</button>
      </Show>
      <button type="button" aria-pressed={tab() === "depth"} onClick={() => setTab("depth")}>Price ladder</button>
      <button type="button" aria-pressed={tab() === "liquidity"} onClick={() => setTab("liquidity")}>Liquidity &amp; rewards</button>
      <button type="button" aria-pressed={tab() === "margin"} onClick={() => setTab("margin")}>Portfolio margin</button>
    </nav></Show>
    <div hidden={tab() !== "trade"}>{p.children}</div>
    <ErrorBoundary fallback={<p class="notice">The node’s market data could not be read.</p>}>
      <Show when={tab() === "dealer" && market()}>{m => <Dealer desk={p} market={m()} />}</Show>
      <Show when={tab() === "depth"}><div class="columns"><Ladder desk={p} /><Show when={p.all.darkLadder?.backed && canActOn(p, p.all.darkLadder.proofMode, p.all.darkLadder.address, "darkLadder", p.all.darkLadder.l1Proved)}><Sweep desk={p} /></Show></div></Show>
      <Show when={tab() === "liquidity"}><LiveGauge desk={p} /><FeedPanel desk={p} /></Show>
      <Show when={tab() === "margin"}><Margin desk={p} /></Show>
    </ErrorBoundary>
  </div>;
}

function publicKey(input: string) {
  const s = input.trim();
  return /^[a-f0-9]{64}$/i.test(s) ? s.toLowerCase() : address32(s);
}

// No signing key enters this page. A compatible account signer reviews the
// action and independently reconstructs the next-slot bearer signing message.
/** An act of the visitor's wallet on a venue. It is of the panel and not of the form: the batch that does it changes the quote, and with it the form is made again, which would lose what came of the act
 *  and let it be pressed a second time while it is under way. */
type DealerFillLedger = {
  dealerFill?: (name: string, issuer: string, kind: bigint, delta: bigint, cost: bigint) => Promise<unknown>;
};

/** Apply exact BigInt basis-point slippage tolerance to a dealer net lamports quote. */
function dealerBounds(net: bigint, slippageBps: bigint): { maxCost: bigint; minPayout: bigint } {
  if (net > 0n) {
    return { maxCost: (net * (10_000n + slippageBps) + 9_999n) / 10_000n, minPayout: 0n };
  }
  if (net < 0n) {
    const payout = -net;
    return { maxCost: 0n, minPayout: payout * (10_000n - slippageBps) / 10_000n };
  }
  return { maxCost: 0n, minPayout: 0n };
}

function checkVenueOrderQuote(q: VenueOrderQuote, order: BearerOrder) {
  if (q.home !== order.home || q.lamports !== String(order.cash - actionFee) ||
      q.amount !== String(order.token?.amount ?? 0n) || (order.token && q.asset !== order.token.asset)) {
    throw new Error("The node's venue_order quote does not match the reviewed amounts.");
  }
  const changes = order.changes.filter(c => c.delta !== 0n);
  if (q.rights.length !== changes.length || !changes.every(c =>
      q.rights.some(r => r.kind === String(c.kind) && r.change === String(c.delta)))) {
    throw new Error("The node's venue_order quote does not match the reviewed bearer rights.");
  }
  for (const r of q.rights) {
    if (BigInt(r.balance) + BigInt(r.change) < 0n) {
      throw new Error("This account does not hold enough bearer units.");
    }
  }
}

function acts(desk: Desk) {
  let next: { name: string; order: BearerOrder; venueName?: string; venueOrder?: VenueOrderAction } | undefined;
  const of = doing(async () => {
    const { name, order, venueName, venueOrder } = next!;
    if (desk.chain.network()?.oneTime && venueOrder) {
      await desk.session.act(l => l.venueOrder(name, order.home, venueName ?? "autopoieticVenue", venueOrder, q => checkVenueOrderQuote(q, order)));
      desk.refresh();
      return "Done. It is in your public account.";
    }
    if (desk.chain.network()?.oneTime && order.action.do === "dealer_trade") {
      const l = desk.session.ledger() as unknown as DealerFillLedger;
      if (typeof l.dealerFill === "function") {
        const changes = order.changes.filter(c => c.delta !== 0n);
        if (changes.length !== 1) throw new Error("Choose one leg per order on this one-time dealer route.");
        const { kind, delta } = changes[0]!;
        await desk.session.act(() => l.dealerFill!(name, order.home, kind, delta, -order.cash) as never);
        desk.refresh();
        return "Done. It is in your public account.";
      }
    }
    await desk.session.act(l => l.bearer(name, order.action, q => checkBearer(q, order), venueName));
    desk.refresh();
    return "Done. It is in your public account.";
  });
  return {
    of,
    start: (name: string, order: BearerOrder, venueName?: string, venueOrder?: VenueOrderAction) => {
      if (of.state().is !== "busy") {
        next = { name, order, ...(venueName ? { venueName } : {}), ...(venueOrder ? { venueOrder } : {}) };
        void of.start();
      }
    },
  };
}
function Bearer(p: { desk: Desk; by: ReturnType<typeof acts>; order: BearerOrder; label: string; name: string; venueName?: string | undefined; venueOrder?: VenueOrderAction | undefined; account?: [() => string, (s: string) => void] }) {
  const [key, setKey] = p.account ?? createSignal("");
  const [sig, setSig] = createSignal("");
  const [salt, setSalt] = createSignal(fresh());
  const [review, setReview] = createSignal<{ id: string; quote: BearerQuote; draft: string }>();
  const id = () => actionJson([p.desk.chain.url(), p.desk.chain.state()?.batches ?? "", p.desk.all.slot,
    p.order.slot, p.order.home, p.order.action, key(), salt()]);
  const online = () => p.desk.chain.link().is === "up" && !p.desk.chain.status()?.vault?.frozen;
  const current = () => review()?.id === id() ? review() : undefined;
  let active = true;
  onCleanup(() => { active = false; });
  const prepare = async () => {
    const order = p.order, me = publicKey(key()), of = bearerAction(order, me, salt());
    const [raw, core, { subAsset }] = await Promise.all([
      p.desk.chain.node().marketQuote<BearerQuote>({ venue: "bearer_trade", of }), checker(), import("../interchain_atomic"),
    ]);
    const q = checkBearer(raw, order);
    if (q.holder !== core.call<string>({ holding: { number: "0", me } }) ||
        q.rights.some(r => r.asset !== String(subAsset(unhex(order.home), uint(r.kind)))))
      throw new Error("The quoted account or bearer asset does not match this order.");
    return q;
  };
  const ask = doing(async () => {
    setReview(); setSig(""); send.clear();
    const before = id(), quote = await prepare();
    if (!active || before !== id()) throw new Error("The order changed. Request a fresh review.");
    const draft = actionJson({ act: "claims", of: bearerAction(p.order, publicKey(key()), salt()) });
    setReview({ id: before, quote, draft });
  });
  const send = doing(async () => {
    const r = current(), signature = sig().trim().toLowerCase();
    if (!r || !signature) throw new Error("Review and sign this order first.");
    const of = bearerAction(p.order, publicKey(key()), salt(), signature);
    const latest = await prepare();
    if (!active || !online() || current() !== r || sig().trim().toLowerCase() !== signature ||
        latest.message_hex !== r.quote.message_hex || latest.holder !== r.quote.holder || latest.tx !== r.quote.tx)
      throw new Error("The account, quote or slot changed. Review again.");
    setReview(); setSalt(fresh()); setSig("");
    const receipt = await p.desk.chain.node().market<{ home?: string; dealer?: string }>({ act: "claims", of });
    p.desk.refresh();
    if ((receipt.home ?? receipt.dealer) !== latest.home) throw new Error("Unexpected receipt. Check your account before retrying.");
    return "Action accepted by the node.";
  });
  const session = p.desk.session, own = () => { const a = good(session.view()?.account); return a?.mine && !session.elsewhere() ? a : undefined; };
  const busy = () => p.by.of.state().is === "busy";
  const exceeds = () => [p.order.cash, p.order.cash - actionFee, p.order.token?.amount ?? 0n].some(v => v <= -Q62 || v >= Q62);
  return <Show when={!exceeds()} fallback={<p role="alert">Reduce the quantity. The transfer including the fee exceeds the ledger limit.</p>}>
    <Show when={own()} fallback={<p class="empty"><a href="#/you">Open your public account</a> to do this with it.</p>}>
      <p class="fine">With your public account, for a network fee of {sol(actionFee)}. Everybody can see it.</p>
      <button type="button" class="primary" disabled={!online() || busy()} aria-busy={busy()} onClick={() => p.by.start(p.name, p.order, p.venueName, p.venueOrder)}>{busy() ? "Sending…" : p.name}</button>
    </Show>
    <Show when={!p.desk.chain.network()?.oneTime || (p.order.action.do !== "dealer_trade" && !p.venueOrder)}><details class="desk-sign"><summary>{p.label}</summary>
    <p class="fine">An external signer is required. The node sees your public account and order. Network fee {sol(actionFee)}.</p>
    <Field name="Account public key" value={key()} set={s => { setKey(s); setReview(); ask.clear(); send.clear(); }} />
    <Go of={ask} name="Check account and quote" disabled={!key() || !online() || send.state().is === "busy"} />
    <Show when={review() && !current()}><p role="status">The order or batch changed. Check the quote again.</p></Show>
    <Show when={current()}>{r => <>
      <Facts of={[["Slot", r().quote.slot], ["Holder", <Copy text={base58(r().quote.holder)} what="holder" />],
        ["SOL change with fee", sol(r().quote.lamports)], ["Token change", money(r().quote.asset, r().quote.amount, p.desk.all.asset)]]} />
      <For each={r().quote.rights}>{right => <p class="fine">Asset {right.asset} held {count(BigInt(right.balance))}, change {count(BigInt(right.change))}</p>}</For>
      <CopyButton name="Copy action for signer" text={r().draft} />
      <p class="fine">Have the signer verify the action and derive the ledger message independently. Never enter a private key.</p>
      <Field name="Detached signature (hex)" value={sig()} set={setSig} />
    </>}</Show>
    <Go of={send} name="Submit signed order" disabled={!online() || !current() || !sig()} />
  </details></Show></Show>;
}

// These actions have no Cipherclerk approval method yet. Let a signer review the
// exact request and return detached leg signatures. Never ask for a signing key.
function Sign(p: { desk: Desk; order: MarketOrder }) {
  let active = true;
  onCleanup(() => { active = false; });
  const [salt, setSalt] = createSignal(fresh());
  const [sig, setSig] = createSignal(""), [lp, setLp] = createSignal("");
  const [external, setKey] = createSignal(""), [owner, setOwner] = createSignal("");
  const key = () => {
    const refund = p.order.kind === "polytope_cover" && p.order.portfolio.destinations?.refund;
    return refund && "account" in refund ? refund.account : external();
  };
  const ladder = () => p.order.kind.startsWith("dark_ladder_");
  const tap = () => p.order.kind === "dark_ladder_tap_out";
  const account = () => ({ publicKey: publicKey(key()), owner: ladder() ? publicKey(owner()) : "", fee: 5000n,
    salt: p.order.kind === "polytope_cover" ? p.order.portfolio.salt : salt() });
  const request = createMemo(() => key() && (!ladder() || owner()) ? attempt(() => signingRequest(p.order, account())) : undefined);
  const [reviewed, review] = createSignal("");
  const context = () => JSON.stringify([p.desk.chain.url(), p.desk.chain.state()?.batches, good(request())]);
  const online = () => p.desk.chain.link().is === "up" && !p.desk.chain.status()?.vault?.frozen;
  const send = doing(async () => {
    const order = p.order, from = account(), client = new MarketClient(p.desk.chain.node());
    const id = reviewed(), approval = { account: sig().trim(), ...(tap() && { lp: lp().trim() }) };
    if (!id || id !== context()) throw new Error("Review the current request first.");
    if (order.kind === "dealer_trade") {
      const q = await client.dealer(order.market, order.fill);
      if (BigInt(q.netLamportsIntoDealer) !== order.net) throw new Error("The node’s price changed. Review a new quote.");
    }
    if (order.kind === "dark_ladder_sweep") {
      const q = await client.ladder(order.delta);
      if (!q.certValid || !q.current.backed || q.current.address !== p.desk.all.darkLadder?.address ||
          BigInt(q.netQuoteIntoVault) !== order.net) throw new Error("The ladder changed. Request a new quote.");
    }
    if (!active || !online() || id !== context() || reviewed() !== id || client.node.url !== p.desk.chain.node().url ||
        approval.account !== sig().trim() || (tap() && approval.lp !== lp().trim()))
      throw new Error("The account, batch or order changed.");
    await client.submit(order, from, approval);
    setSalt(fresh()); review(""); setSig(""); setLp(""); p.desk.refresh();
    return "The node accepted the action.";
  });
  return <details><summary>Review and submit with an external signer</summary>
    <p class="fine">Network fee {sol(5000n)}. Use a funded public account. The browser wallet cannot sign this action. Never enter a private key.</p>
    <Show when={p.order.kind !== "polytope_cover"} fallback={<Copy text={key()} what="funding public key" />}>
      <Field name="Signer public key" value={key()} set={setKey} />
    </Show>
    <Show when={ladder()}><Field name="Owner account address" value={owner()} set={setOwner} /></Show>
    <Show when={bad(request())}>{e => <p role="alert">{e()}</p>}</Show>
    <Show when={good(request())}>{raw => <>
      <Facts of={[["Node", p.desk.chain.url()], ["Action", <Copy text={raw()} what="unsigned market action" />]]} />
      <p class="fine">Use a compatible signer to check the action and sign its ledger leg for the next batch. Signing the JSON text will not authorize a trade.</p>
      <button type="button" disabled={send.state().is === "busy"} onClick={() => { setSig(""); setLp(""); review(context()); send.clear(); }}>Enter signatures for this request</button>
      <Show when={reviewed() && reviewed() !== context()}><p role="status">The batch or action changed. Review it again.</p></Show>
      <Show when={reviewed() === context()}>
        <Field name="Account signature (hex)" value={sig()} set={setSig} />
        <Show when={tap()}><Field name="Liquidity owner’s signature (hex)" value={lp()} set={setLp} /></Show>
      </Show>
      <Go of={send} name="Submit signed action" disabled={!online() || reviewed() !== context() || !sig() || (tap() && !lp())} />
    </>}</Show>
  </details>;
}

export function Dealer(p: { desk: Desk; market: ClaimMarket }) {
  const act = acts(p.desk);
  const [leg, select] = createSignal(0), [buy, setBuy] = createSignal(false);
  const [completeSet, setCompleteSet] = createSignal(false);
  const [qty, setQty] = createSignal(""), [depth, setDepth] = createSignal("");
  const [slippageBps, setSlippageBps] = createSignal("50");
  const [nodeQuote, setNodeQuote] = createSignal<{ key: string; q: DealerQuote }>();
  const m = () => p.market, d = () => m().dealer;
  const canSeed = () => canActOn(p.desk, m().proofMode, m().of.address, "claims", m().l1Proved);
  const grid = createMemo(() => dealerGrid(m().of, d()?.stateCount));
  const calc = createMemo(() => d() ? attempt(() => prepareDealer(d()!, grid().states)) : undefined);
  const seed = createMemo(() => attempt(() => {
    if (m().outcome || m().dealer !== null) throw new Error("Funding is unavailable.");
    const b = uint(depth(), Q62);
    return { kind: "seed_dealer" as const, b, subsidy: foundingSubsidy(b, grid().states.length),
      market: m().of.address, kappa: 12n, kappaPrime: 18n };
  }));
  const slip = () => BigInt(slippageBps());
  const preview = createMemo(() => attempt(() => {
    if (m().outcome) throw new Error("This market has settled.");
    const n = uint(qty(), Q62 - 1n);
    if (!n || !d()) throw new Error("Enter a positive number of claims.");
    const legs = m().of.legs;
    const lots = legs.map((_, i) => completeSet() || i === leg() ? n : 0n), zero = legs.map(() => 0n);
    const fill = buy() ? { receive: zero, deliver: lots } : { receive: lots, deliver: zero };
    const price = good(calc());
    if (!price) throw new Error(bad(calc()) ?? "Dealer unavailable.");
    const quote = price(fill);
    const net = BigInt(quote.netLamportsIntoDealer);
    const bounds = dealerBounds(net, slip());
    const order = basketOrder(m(), p.desk.all.slot, fill, net, slip());
    return { fill, quote, net, bounds, order };
  }));
  const nqKey = () => JSON.stringify([p.desk.chain.url(), m().of.address, d()?.trades, p.desk.all.slot, leg(), buy(), completeSet(), qty(), slippageBps()]);
  const fetchNodeQuote = doing(async () => {
    const pv = good(preview()), key = nqKey();
    if (!pv) throw new Error("Enter a valid quantity first.");
    const q = await new MarketClient(p.desk.chain.node()).dealer(m().of.address, pv.fill);
    if (nqKey() === key) setNodeQuote({ key, q });
    if (BigInt(q.netLamportsIntoDealer) !== pv.net) {
      throw new Error("Node quote differs from local snapshot; refresh before submitting.");
    }
    return `Node confirmed ${amount(BigInt(q.netLamportsIntoDealer))} (fee ${sol(q.fee)}).`;
  });
  const fillCompleteSetRedeem = () => {
    setCompleteSet(true);
    setBuy(false);
    if (!qty().trim()) setQty(m().of.q);
  };
  return <ErrorBoundary fallback={<p role="alert">The dealer terms are unavailable for this market.</p>}>
    <Show when={grid().spline && m().of.address} keyed>
      {_address => <Curve desk={p.desk} market={m()} grid={grid()} />}
    </Show>
    <Show when={!grid().spline || !d()}>
    <Panel class="market-desk" title="Scoring dealer" side={<small>Exact Q62 quote</small>}>
    <Outcome of={act.of} />
    <Show when={d()} fallback={<Show when={m().dealer === null && !m().outcome} fallback={<p class="empty">{m().dealer === undefined ? "This node does not publish dealer state." : "This market has settled."}</p>}>
      <p>No dealer has been funded here. The founding subsidy covers all {grid().states.length} outcomes, including failure.</p>
      <Show when={canSeed()} fallback={<p class="fine" role="status">{unprovedNotice("funding a dealer")}</p>}>
        <Field name="Liquidity parameter b" value={depth()} set={setDepth} numeric unit="lamports" />
        <Show when={depth() && bad(seed())}>{e => <p role="alert">{e()}</p>}</Show>
        <Show when={good(seed())}>{s => <>
          <Facts of={[["Founding deposit", sol(s().subsidy)], ["Dispersion / span", "12 / 18 bps"]]} />
          <Sign desk={p.desk} order={s()} />
        </>}</Show>
      </Show>
    </Show>}>{dealer => {
      const canTrade = () => canActOn(p.desk, dealer().proofMode, dealer().address, "scoringDealer", dealer().l1Proved);
      return <>
      <p class="fine">{settlementLabel(dealer().proofMode, dealer().l1Proved)}</p>
      <Facts of={[["Dealer", <Copy text={base58(dealer().address)} what="dealer address" />],
        ["Cash / subsidy", sol(dealer().cash) + " / " + sol(dealer().subsidy)],
        ["Trades / fees", dealer().trades + " / " + sol(dealer().feesCollected)],
        ["Dispersion / span", dealer().kappaBps + " / " + dealer().kappaPrimeBps + " bps"]]} />
      <Show when={dealer().pricesQ62.length === m().of.legs.length}>
        <div class="prob-strip" aria-label="Implied outcome probabilities">
          <div class="desk-line"><strong>Implied probabilities (Q62)</strong><span>{dealer().dutchBookFree ? "Dutch-book free" : "Unverified hull"}</span></div>
          <For each={m().of.legs}>{(name, i) => {
            const pQ62 = () => BigInt(dealer().pricesQ62[i()] ?? "0");
            const share = () => Number(pQ62() * 1000n / Q62) / 1000;
            return <div class="prob-row">
              <button type="button" class="text" aria-pressed={!completeSet() && leg() === i()}
                onClick={() => { setCompleteSet(false); select(i()); }}>{name}</button>
              <Bar of={Math.max(0, Math.min(1, share()))} />
              <span class="n">{percent(pQ62())} · inv {count(BigInt(dealer().inventory[i()] ?? "0"))}</span>
            </div>;
          }}</For>
        </div>
      </Show>
      <label class="field">Claim<select value={completeSet() ? "all" : String(leg())} onChange={e => {
        if (e.currentTarget.value === "all") setCompleteSet(true);
        else { setCompleteSet(false); select(Number(e.currentTarget.value)); }
      }}>
        <For each={m().of.legs}>{(name, i) => <option value={String(i())}>{name}</option>}</For>
        <option value="all">Complete set (all {m().of.legs.length} outcomes)</option>
      </select></label>
      <Show when={!completeSet()}>
        <Facts of={[["In inventory", dealer().inventory[leg()]], ["Projected weight", dealer().pricesQ62[leg()] !== undefined
          ? percent(BigInt(dealer().pricesQ62[leg()]!)) : "Unavailable"]]} />
      </Show>
      <Show when={!m().outcome} fallback={<p class="empty">This market has settled.</p>}>
        <Show when={canTrade()} fallback={<p class="fine" role="status">{unprovedNotice("trading on this venue")}</p>}>
          <Choice name="Trade direction" of={[["sell", "Sell to dealer"], ["buy", "Buy from dealer"]]} value={buy() ? "buy" : "sell"} set={v => setBuy(v === "buy")} />
          <Field name="Claim units" value={qty()} set={setQty} numeric />
          <Choice name="Slippage tolerance" of={[["0", "0%"], ["50", "0.5%"], ["100", "1%"], ["300", "3%"]]} value={slippageBps()} set={setSlippageBps} />
          <p class="fine">Selling requires bearer units in your signing account. Review the quoted fee before submitting.</p>
          <Show when={qty() && bad(preview())}>{e => <p role="status">{e()}</p>}</Show>
          <Show when={good(preview())}>{q => <>
            <Facts of={[
              ["Quoted dealer fee", sol(q().quote.fee)],
              ["Before network fee", amount(-q().order.cash)],
              [buy() ? "Worst-case cost (max_cost)" : "Minimum payout (min_payout)", sol(buy() ? q().bounds.maxCost : q().bounds.minPayout)],
              ...(!completeSet() ? [["Inventory after", q().quote.inventoryAfter[leg()]] as [string, string]] : []),
            ]} />
            <Show when={completeSet()}><p class="dealer-payout">Complete set. Quoted fee: {sol(q().quote.fee)}.</p></Show>
            <div class="desk-actions-row">
              <Go of={fetchNodeQuote} name="Verify quote with node" disabled={p.desk.chain.link().is !== "up"} quiet />
              <Show when={!completeSet() || buy()}>
                <button type="button" onClick={fillCompleteSetRedeem}>Fill complete set redeem</button>
              </Show>
            </div>
            <Show when={nodeQuote()?.key === nqKey() && nodeQuote()}>{nq =>
              <p class="fine">Node quote verified: debit {sol(nq().q.debit)}, fee {sol(nq().q.fee)}, net {amount(BigInt(nq().q.netLamportsIntoDealer))}.</p>
            }</Show>
            <Bearer desk={p.desk} by={act} order={q().order} venueName="scoringDealer"
              name={completeSet() && !buy() ? "Redeem complete set" : buy() ? "Buy from the dealer" : "Sell to the dealer"} label="Sign elsewhere" />
          </>}</Show>
        </Show>
      </Show>
    </>; }}</Show>
  </Panel></Show></ErrorBoundary>;
}

type Grid = ReturnType<typeof dealerGrid>;
const strategies = ["Range", "Bull Collar", "Tail Hedge", "Smooth Forecast", "Complete set"] as const;
type Strategy = typeof strategies[number];
function preset(n: number, strategy: Strategy) {
  return Array.from({ length: n }, (_, i) => {
    const t = i / (n - 1);
    switch (strategy) {
      case "Range": return Math.abs(t - 0.5) <= Math.max(.21, .5 / (n - 1)) ? 90 : 0;
      case "Bull Collar": return Math.round(10 + 75 * Math.min(1, Math.max(0, (t - .2) / .5)));
      case "Tail Hedge": return Math.round(100 * Math.pow(1 - t, 3));
      case "Smooth Forecast": return Math.round(95 * Math.exp(-12 * (t - .56) ** 2));
      case "Complete set": return 100;
    }
  });
}

function basketOrder(market: ClaimMarket, slot: string, fill: Fill, net: bigint, slippageBps = 0n): BearerOrder {
  const amounts = (v: bigint[]) => v.map(n => new U64(n));
  const { maxCost, minPayout } = dealerBounds(net, slippageBps);
  return {
    home: market.dealer!.address, cash: -net, slot: String(BigInt(slot) + 1n),
    changes: fill.deliver.map((n, i) => ({ kind: BigInt(i), delta: n - fill.receive[i]! })),
    action: { do: "dealer_trade", market: words(market.of.address), receive: amounts(fill.receive), deliver: amounts(fill.deliver),
      max_cost: new U64(maxCost), min_payout: new U64(minPayout) },
  };
}

/** The market fixes knots and settlement ticks. Edit the basket, never the contract. */
function Curve(p: { desk: Desk; market: ClaimMarket; grid: Grid }) {
  const act = acts(p.desk);
  const m = () => p.market, d = () => m().dealer, names = () => m().of.legs;
  const canTrade = () => { const dealer = d(); return !!dealer && canActOn(p.desk, dealer.proofMode, dealer.address, "scoringDealer", dealer.l1Proved); };
  const [strategy, setStrategy] = createSignal<Strategy | undefined>("Smooth Forecast");
  const [weights, setWeights] = createSignal(preset(names().length, "Smooth Forecast"));
  const [size, setSize] = createSignal(String(d()?.b ?? m().of.q));
  const [side, setSide] = createSignal<"buy" | "sell">("buy");
  const [slippageBps, setSlippageBps] = createSignal("50");
  const [nodeQuote, setNodeQuote] = createSignal<{ key: string; q: DealerQuote }>();
  const [position, move] = createSignal(Math.floor(p.grid.samples.length / 2));
  const [selected, select] = createSignal(Math.floor(names().length / 2));
  const last = () => p.grid.samples.length - 1, at = () => Math.min(last(), position());
  const scale = createMemo(() => attempt(() => {
    const n = uint(size(), Q62 - 1n);
    if (!n) throw new Error("Enter a positive basket size.");
    return n;
  }));
  const lots = createMemo(() => weights().map(w => BigInt(w) * (good(scale()) ?? 0n) / 100n));
  const amounts = createMemo(() => {
    const pay = (row: bigint[]) => row.reduce((s, x, i) => s + x * lots()[i]!, 0n) / BigInt(m().of.q);
    const ticks = p.grid.samples.map(s => pay(s.payout)), failure = pay(p.grid.failure);
    return { ticks, failure, max: ticks.reduce((a, b) => a > b ? a : b, failure) };
  });
  const pricer = createMemo(() => d() ? attempt(() => prepareDealer(d()!, p.grid.states)) : undefined);
  const certified = createMemo(() => !!d() && dealerHull(d()!, p.grid));
  const slip = () => BigInt(slippageBps());
  // Scrubbing back over a handle revisits the same integer baskets. Keep
  // one drag's worth of exact local results, scoped to this dealer and side.
  // A signed review always requests a fresh quote from the node.
  const prices = createMemo(() => {
    const calc = good(pricer());
    if (!calc) return;
    const recent = new Map<string, DealerQuote>();
    return (fill: Fill) => {
      const key = fill.deliver.join(",") + "/" + fill.receive.join(","), hit = recent.get(key);
      if (hit) return { q: hit, cached: true };
      const q = calc(fill);
      if (recent.size >= 128) recent.delete(recent.keys().next().value!);
      recent.set(key, q);
      return { q, cached: false };
    };
  });
  const preview = createMemo(() => {
    const price = prices();
    if (!price || !good(scale()) || m().outcome) return;
    return attempt(() => {
      const n = lots(), zero = n.map(() => 0n);
      if (!n.some(Boolean)) throw new Error("Raise a weight or increase the basket size.");
      const fill = side() === "buy" ? { receive: zero, deliver: n } : { receive: n, deliver: zero };
      const start = performance.now(), { q, cached } = price(fill), ms = performance.now() - start;
      const net = BigInt(q.netLamportsIntoDealer);
      const bounds = dealerBounds(net, slip());
      return { fill, q, cached, ms, net, bounds, order: basketOrder(m(), p.desk.all.slot, fill, net, slip()) };
    });
  });
  const trade = () => good(preview());
  const nqKey = () => JSON.stringify([p.desk.chain.url(), m().of.address, d()?.trades, p.desk.all.slot, side(), weights(), size(), slippageBps()]);
  const verifyNode = doing(async () => {
    const t = trade(), key = nqKey();
    if (!t) throw new Error("Build a valid payoff basket first.");
    const q = await new MarketClient(p.desk.chain.node()).dealer(m().of.address, t.fill);
    if (nqKey() === key) setNodeQuote({ key, q });
    if (BigInt(q.netLamportsIntoDealer) !== t.net) {
      throw new Error("Node quote changed since snapshot; refresh before trading.");
    }
    return `Node quote verified: ${amount(BigInt(q.netLamportsIntoDealer))}.`;
  });
  const fillCompleteSetRedeem = () => {
    setStrategy("Complete set");
    setWeights(preset(names().length, "Complete set"));
    setSide("sell");
  };
  const density = createMemo(() => {
    if (!certified()) return;
    const q = trade()?.q;
    return q ? projectedPrices(p.grid, BigInt(d()!.b), q.inventoryAfter.map(BigInt)) : d()!.pricesQ62.map(BigInt);
  });
  const smooth = createMemo(() => {
    const { knots, degree } = p.grid.spline!, steps = 160n, k = knots.map(n => n * steps);
    const lo = knots[degree]!, span = knots[names().length]! - lo;
    return Array.from({ length: Number(steps) + 1 }, (_, i) => splineBasis(k, degree, lo * steps + span * BigInt(i)));
  });
  const x = (i: number) => 12 + 576 * i / last();
  const y = (n: bigint) => 212 - Number(n * 19200n / (good(scale()) ?? 1n)) / 100;
  const payoff = createMemo(() => amounts().ticks.map((v, i) => (i ? "H" + x(i) + "V" : "M12 ") + y(v)).join(""));
  const guide = createMemo(() => {
    const n = lots();
    return smooth().map((row, i) => (12 + i * 576 / 160) + "," +
      y(row.reduce((s, w, j) => s + w * n[j]!, 0n) >> 62n)).join(" ");
  });
  const projected = createMemo(() => {
    const prices = density();
    if (!prices) return;
    const points = smooth().map(r => densityQ62(r, prices));
    const peak = points.reduce((a, b) => a > b ? a : b, 1n);
    return { peak, line: points.map((v, i) => (12 + i * 576 / 160) + "," + (212 - Number(v * 17400n / peak) / 100)).join(" ") };
  });
  const outcome = (i: number) => decimal(p.grid.samples[i]!.x, m().reads === "tokens_for_sol" ? 6 : m().reads === "lamports_for_token" ? 9 : 0);
  const edit = (i: number, w: number) => {
    select(i);
    const n = Math.max(0, Math.min(100, Math.round(w)));
    if (n === weights()[i]) return;
    setStrategy(undefined); setWeights(prev => prev.map((v, j) => i === j ? n : v));
  };
  let frame = 0;
  onCleanup(() => cancelAnimationFrame(frame));
  const drag = (i: number, e: PointerEvent & { currentTarget: SVGSVGElement }) => {
    const box = e.currentTarget.getBoundingClientRect(), w = 100 * (box.bottom - e.clientY) / box.height;
    cancelAnimationFrame(frame);
    frame = requestAnimationFrame(() => edit(i, w));
  };
  const point = (e: PointerEvent & { currentTarget: SVGSVGElement }) => {
    const b = e.currentTarget.getBoundingClientRect();
    move(Math.max(0, Math.min(last(), Math.round(((e.clientX - b.left) * 600 / b.width - 12) * last() / 576))));
  };
  return <Panel class="market-desk curve-desk" title="Continuous Payoff Curve" side={<small>Degree {p.grid.spline!.degree} B-spline</small>}>
    <Show when={d()}>{dealer => <p class="fine">{settlementLabel(dealer().proofMode, dealer().l1Proved)}</p>}</Show>
    <div class="desk-split">
      <div>
        <div class="choice strategies" role="group" aria-label="Payoff strategy">
          <For each={strategies}>{name => <button type="button" aria-pressed={strategy() === name}
            onClick={() => { cancelAnimationFrame(frame); setStrategy(name); setWeights(preset(names().length, name)); }}>{name}</button>}</For>
        </div>
        <div class="curve-key">
          <span class="dealer-payout">{side() === "sell" ? "Expiry sold" : "Expiry"} {sol(amounts().ticks[at()]!)}</span>
          <Show when={density()}>{v => <span class="dealer-density">{trade() ? "Projected" : "Current"} density {percent(densityQ62(p.grid.samples[at()]!.basis, v()))}</span>}</Show>
        </div>
        <svg viewBox="0 0 600 224" class="payoff-plot" role="img" aria-label="Stepped expiry payout and implied density. Use the outcome slider for exact values."
            onPointerMove={point} onPointerDown={point}>
          <path d="M12 20H588 M12 68H588 M12 116H588 M12 164H588 M12 212H588" stroke="var(--line)" fill="none" />
          <path d={payoff() + "V212H12Z"} fill="var(--good)" opacity=".10" />
          <polyline points={guide()} fill="none" stroke="var(--good)" stroke-width="2.5" />
          <path d={payoff()} stroke="var(--good)" fill="none" stroke-width="1.25" opacity=".75" />
          <Show when={projected()}>{v => <polyline points={v().line} fill="none" stroke="var(--wait)" stroke-width="2.5" stroke-dasharray="7 3" />}</Show>
          <line x1={x(at())} x2={x(at())} y1="14" y2="212" stroke="var(--muted)" stroke-dasharray="4 4" />
          <circle cx={x(at())} cy={y(amounts().ticks[at()]!)} r="5" fill="var(--good)" stroke="var(--panel)" stroke-width="2" />
        </svg>
        <div class="curve-axis"><span>{outcome(0)}</span><strong>Outcome {outcome(at())}</strong><span>{outcome(last())}</span></div>
        <input type="range" min="0" max={last()} value={at()} aria-label="Settlement value" aria-valuetext={outcome(at())}
          class="dealer-position" onInput={e => move(e.currentTarget.valueAsNumber)} />
        <div class="curve-axis"><strong>Leg weights</strong><span>{names()[selected()]} &nbsp; {weights()[selected()]}%</span></div>
        <div class="weight-bars"><For each={names()}>{(name, i) =>
          <svg class="weight" role="slider" tabindex="0" aria-label={name + " weight"} aria-orientation="vertical"
            aria-valuemin="0" aria-valuemax="100" aria-valuenow={weights()[i()]} aria-valuetext={weights()[i()] + "%"}
            data-selected={i() === selected()} onFocus={() => select(i())}
            onPointerDown={e => { e.currentTarget.setPointerCapture(e.pointerId); drag(i(), e); }}
            onPointerMove={e => { if (e.currentTarget.hasPointerCapture(e.pointerId)) drag(i(), e); }}
            onKeyDown={e => {
              const w = weights()[i()]!, step = e.shiftKey ? 10 : 1;
              const next: Record<string, number> = { ArrowUp: w + step, ArrowDown: w - step, ArrowRight: w + step, ArrowLeft: w - step, Home: 0, End: 100 };
              if (next[e.key] !== undefined) { e.preventDefault(); cancelAnimationFrame(frame); edit(i(), next[e.key]!); }
            }}>
            <title>{name} {weights()[i()]}%</title>
            <rect width="100%" height="100%" rx="3" fill="var(--well)" />
            <rect y={100 - weights()[i()]! + "%"} height={weights()[i()] + "%"} width="100%" fill="currentColor" opacity=".35" />
            <line x1="0" x2="100%" y1={100 - weights()[i()]! + "%"} y2={100 - weights()[i()]! + "%"} stroke="currentColor" stroke-width="4" />
          </svg>
        }</For></div>
        <p class="fine">Drag a bar or use the arrow keys. The smooth line follows the fixed knots. The steps show actual settlement ticks.
          <Show when={projected()}>{v => <> The density scale peaks at {percent(v().peak)}.</>}</Show></p>
        <div class="knot-strip" aria-label="B-spline knots and implied Q62 leg probabilities">
          <span>Knots:</span>
          <For each={[...new Set(p.grid.spline!.knots.map(String))]}>{k =>
            <span class="knot-pill">{decimal(BigInt(k), m().reads === "tokens_for_sol" ? 6 : m().reads === "lamports_for_token" ? 9 : 0)}</span>
          }</For>
        </div>
        <Show when={d()?.pricesQ62.length === names().length}>
          <div class="knot-strip" aria-label="Exact Q62 leg probabilities">
            <span>Q62 weights:</span>
            <For each={names()}>{(name, i) =>
              <span class="knot-pill">{name}: {percent(BigInt(d()!.pricesQ62[i()]!))}</span>
            }</For>
          </div>
        </Show>
      </div>
      <div class="curve-ticket">
        <Outcome of={act.of} />
        <Choice name="Basket direction" of={[["buy", "Buy basket"], ["sell", "Sell basket"]]} value={side()} set={setSide} />
        <Field name="Units at 100% weight" numeric value={size()} set={setSize} />
        <Choice name="Slippage tolerance" of={[["0", "0%"], ["50", "0.5%"], ["100", "1%"], ["300", "3%"]]} value={slippageBps()} set={setSlippageBps} />
        <Show when={bad(scale()) ?? bad(pricer()) ?? bad(preview())}>{e => <p role="status">{e()}</p>}</Show>
        <Show when={trade()}>{t => <>
          <p class="desk-total">{amount(t().net)}</p>
          <small>{t().cached ? "Cached" : "Local"} Q62 quote in {t().ms < .01 ? "under 0.01" : t().ms.toFixed(2)} ms, before network fee</small>
          <Facts of={[
            ["Quoted dealer fee", sol(t().q.fee)],
            [side() === "buy" ? "Worst-case cost (max_cost)" : "Minimum payout (min_payout)", sol(side() === "buy" ? t().bounds.maxCost : t().bounds.minPayout)],
            [side() === "sell" ? "Max payout sold" : "Maximum payout", sol(amounts().max)],
            [side() === "sell" ? "Failure payout sold" : "Failure payout", sol(amounts().failure)],
          ]} />
          <Show when={lots().every(n => n === lots()[0])}><p class="dealer-payout">Complete set. Quoted fee: {sol(t().q.fee)}.</p></Show>
          <div class="desk-actions-row">
            <Go of={verifyNode} name="Verify quote with node" disabled={p.desk.chain.link().is !== "up"} quiet />
            <Show when={canTrade() && certified()}>
              <button type="button" onClick={fillCompleteSetRedeem}>Fill complete set redeem</button>
            </Show>
          </div>
          <Show when={nodeQuote()?.key === nqKey() && nodeQuote()}>{nq =>
            <p class="fine">Node quote verified: debit {sol(nq().q.debit)}, fee {sol(nq().q.fee)}, net {amount(BigInt(nq().q.netLamportsIntoDealer))}.</p>
          }</Show>
        </>}</Show>
        <Show when={d()} fallback={<p class="fine">Payoff preview only. No dealer quote is available.</p>}>
          <p class="fine" classList={{ "dealer-payout": certified() }}>{certified()
            ? "Carathéodory hull verified at current prices (" + d()!.hullAtoms.length + " support points)."
            : "Current hull unverified. Density and basket orders paused."}</p>
          <p class="fine">Payouts model the basket at expiry. A dealer trade moves public bearer units, separate from private claim notes.</p>
          <Show when={canTrade()} fallback={<p class="fine" role="status">{unprovedNotice("trading on this venue")}</p>}>
            <Show when={certified() && trade()}>{t => <Bearer desk={p.desk} by={act} order={t().order} venueName="scoringDealer" name={side() === "buy" ? "Buy this basket" : "Sell this basket"} label="Sign elsewhere" />}</Show>
          </Show>
          <Show when={m().outcome}><p>This market has settled. The chart shows hypothetical payoffs.</p></Show>
        </Show>
        <details><summary>Basket by leg</summary><Facts of={names().map((name, i) => [name, count(lots()[i]!)])} /></details>
      </div>
    </div>
  </Panel>;
}

export function Sweep(p: { desk: Desk }) {
  const [lots, setLots] = createSignal(""), [buy, setBuy] = createSignal(true);
  const [quote, setQuote] = createSignal<{ id: string; delta: bigint; net: bigint; after: number }>();
  // A quote is of the ladder as it stands: where its cursor is and what its bins hold. A batch that left both as they were leaves the quote good, and on a busy network one
  // comes every few seconds. What is signed has the cost or the payout of the quote for its bound.
  const stands = () => { const d = p.desk.all.darkLadder; return d && [d.address, d.cursor, d.bins]; };
  const id = () => JSON.stringify([p.desk.chain.url(), stands(), buy(), lots()]);
  const ask = doing(async () => {
    setQuote(undefined);
    const key = id(), d = p.desk.all.darkLadder, n = uint(lots(), 4096n);
    if (!d?.backed || !n || n > BigInt(buy() ? d.totalLots - d.cursor : d.cursor))
      throw new Error("Choose a quantity within the available depth.");
    const delta = buy() ? n : -n;
    const q = await new MarketClient(p.desk.chain.node()).ladder(delta);
    const net = BigInt(q.netQuoteIntoVault);
    if (id() !== key || !q.certValid || !q.current.backed || q.current.address !== d.address ||
        q.cursorBefore !== d.cursor || q.cursorAfter !== d.cursor + Number(delta) || net * delta <= 0n)
      throw new Error("No matching quote for this ladder. Refresh the depth.");
    setQuote({ id: key, delta, net, after: q.cursorAfter });
  });
  const session = p.desk.session, account = () => { const a = good(session.view()?.account); return a?.mine && !session.elsewhere() ? a : undefined; };
  const trade = doing(async () => {
    const q = quote();
    if (!q || q.id !== id()) throw new Error("Quote the sweep again.");
    const told = await session.act(l => l.sweep(q.delta, q.net));
    setQuote(undefined); p.desk.refresh();
    return "Done. " + told;
  });
  const canAct = () => { const d = p.desk.all.darkLadder; return !!d && canActOn(p.desk, d.proofMode, d.address, "darkLadder", d.l1Proved); };
  return <Panel title="Sweep lots">
    <Show when={canAct()} fallback={<p class="fine" role="status">Trading on this venue requires an L1 proof on this network.</p>}>
      <Choice name="Sweep direction" of={[["buy", "Buy base"], ["sell", "Sell base"]]} value={buy() ? "buy" : "sell"}
        set={v => { setBuy(v === "buy"); ask.clear(); trade.clear(); setQuote(undefined); }} />
      <Field name="Lots to sweep" value={lots()} set={v => { setLots(v); ask.clear(); trade.clear(); setQuote(undefined); }} numeric />
      <Go of={ask} name="Quote sweep" disabled={!lots() || p.desk.chain.link().is !== "up"} />
      <Show when={quote()?.id === id() && quote()}>{q => <>
        <Facts of={[[buy() ? "Maximum cost" : "Minimum payout", sol(buy() ? q().net : -q().net)], ["Cursor after", q().after]]} />
        <Show when={account()} fallback={<p class="empty"><a href="#/you">Open your public account</a> to trade with it.</p>}>
          <p class="fine">From your public account, for a network fee of {sol(actionFee)}. Everybody can see it.</p>
        </Show>
        <Show when={!provedNetwork(p.desk)}>
          <Sign desk={p.desk} order={{ kind: "dark_ladder_sweep", delta: q().delta, net: q().net }} />
        </Show>
      </>}</Show>
      <Show when={account()}><Go of={trade} name={buy() ? "Buy these lots" : "Sell these lots"} busy="Trading…" disabled={quote()?.id !== id()} /></Show>
    </Show>
  </Panel>;
}

export function Ladder(p: { desk: Desk }) {
  const [mode, setMode] = createSignal<"post" | "one" | "all">("post");
  const [price, setPrice] = createSignal(""), [lots, setLots] = createSignal("1");
  const ladder = () => p.desk.all.darkLadder;
  const canSweep = () => { const d = ladder(); return !!d && canActOn(p.desk, d.proofMode, d.address, "darkLadder", d.l1Proved); };
  const canPost = () => !provedNetwork(p.desk) && canSweep();
  const preview = createMemo(() => attempt(() => {
    const d = ladder()!;
    if (mode() === "all") return { order: { kind: "dark_ladder_tap_out" as const, price: null }, note: "Withdraw every lot belonging to the signer." };
    const at = uint(price());
    if (!at) throw new Error("Choose a positive price.");
    if (mode() === "one") {
      if (!d.bins.some(b => BigInt(b.price) === at)) throw new Error("No bin at this price.");
      return { order: { kind: "dark_ladder_tap_out" as const, price: at }, note: "Withdraw one of your lots at this price." };
    }
    const n = uint(lots(), 4096n);
    if (!n || n + BigInt(d.totalLots) > 4096n) throw new Error("Choose a quantity that fits the ladder.");
    const filled = d.bins.filter(b => b.filledLots !== "0").at(-1);
    const deposit = filled && at < BigInt(filled.price) ? sol(uint(at * n, Q62 - 1n))
      : count(uint(n * BigInt(d.lotSize), Q62 - 1n)) + " units of asset " + d.asset;
    return { order: { kind: "dark_ladder_post" as const, price: at, lots: n }, note: "Deposit " + deposit + " at the current cursor." };
  }));
  const depth = createMemo(() => {
    const d = ladder();
    let end = 0, peak = 1;
    const bins = (d?.bins ?? []).map(b => {
      const start = end;
      end += Number(b.totalLots);
      peak = Math.max(peak, Number(b.openLots), Number(b.filledLots));
      return { ...b, start, end };
    });
    return { bins: bins.reverse(), peak };
  });
  const width = (n: string) => 100 * Number(n) / depth().peak;
  const pick = (at: string, action: "post" | "one") => {
    setPrice(at); setMode(action);
    if (action === "post" && !lots()) setLots("1");
  };
  return <Panel class="market-desk" title="Shielded Price Ladder" side={<small>DarkLadder</small>}>
    <Show when={ladder()} fallback={<p class="empty">No ladder reported. <a href="#/network/node">Choose another node</a></p>}>{d => <>
      <p class="fine">{settlementLabel(d().proofMode, d().l1Proved)}</p>
      <div class="desk-line"><strong>Clearing cursor {d().cursor} / {d().totalLots}</strong><span>{fmt(d().lotSize)} base units per lot</span></div>
      <Show when={d().bins.length} fallback={<p class="empty">{canPost() ? "No resting lots. Deposit the first bin below." : "No resting lots."}</p>}>
        <div class="rungs" role="group" aria-label="Depth in lots">
          <div class="rung headings"><span>Bid lots</span><span>Price (SOL)</span><span>Ask lots</span><span>{canPost() ? "LP" : ""}</span></div>
          <Rows each={depth().bins} by={b => b.price}>{b => {
            const boundary = () => d().cursor === b.end || (d().cursor > b.start && d().cursor < b.end) || (!d().cursor && !b.start);
            const cells = () => <>
              <span class="bid"><svg aria-hidden="true"><rect x={100 - width(b.filledLots) + "%"} width={width(b.filledLots) + "%"} height="100%" /></svg>{b.filledLots}</span>
              <strong>{decimal(BigInt(b.price), 9)}<Show when={boundary()}><small>{!d().cursor ? "Cursor below" :
                d().cursor === b.end ? "Cursor above" : "At cursor"}</small></Show></strong>
              <span class="ask"><svg aria-hidden="true"><rect width={width(b.openLots) + "%"} height="100%" /></svg>{b.openLots}</span>
            </>;
            return <div class="rung" classList={{ boundary: boundary() }}>
              <Show when={canPost()} fallback={<><div class="pick-rung">{cells()}</div><span /></>}>
                <button class="pick-rung" type="button" aria-pressed={price() === b.price && mode() === "post"}
                    aria-label={"Post at " + sol(b.price) + ", " + b.filledLots + " bid lots, " + b.openLots + " ask lots"}
                    disabled={!d().backed} onClick={() => pick(b.price, "post")}>
                  {cells()}
                </button>
                <button type="button" class="tap" aria-pressed={mode() === "one" && price() === b.price} disabled={!d().backed}
                  aria-label={"Tap out one lot at " + sol(b.price)} onClick={() => pick(b.price, "one")}>Tap out</button>
              </Show>
            </div>;
          }}</Rows>
        </div>
        <p class="fine">{canPost() ? "Select a price to post a limit lot. " : ""}Filled lots hold quote for bids. Open lots hold base for asks.</p>
      </Show>
      <Show when={canPost()} fallback={<p class="fine" role="status">{canSweep() ? "The L1 batch proof covers sweeps only. Posting and tapping out are not available on this network." : "Trading on this venue requires an L1 proof on this network."}</p>}>
        <Show when={d().backed} fallback={<p role="alert">Insufficient backing. Actions paused.</p>}>
          <Choice name="Liquidity action" of={[["post", "Post limit"], ["one", "Tap out one"], ["all", "Exit all"]]} value={mode()} set={setMode} />
          <div class="pair">
            <Show when={mode() !== "all"}><Field name="Price per lot" unit="lamports" value={price()} set={setPrice} numeric /></Show>
            <Show when={mode() === "post"}><Field name="Lots" value={lots()} set={setLots} numeric /></Show>
          </div>
          <Show when={price() && bad(preview())}>{e => <p role="status">{e()}</p>}</Show>
          <Show when={good(preview())}>{s => <><p>{s().note}</p>
            <Show when={mode() !== "post"}><p class="fine">A withdrawal requires account and LP signatures. Only the owner can withdraw.</p></Show>
            <Sign desk={p.desk} order={s().order} />
          </>}</Show>
        </Show>
      </Show>
      <details><summary>Vault and last clear</summary>
        <Facts of={[["Vault", <Copy text={base58(d().address)} what="ladder address" />], ["Base asset", d().asset],
          ["Base / quote", d().baseLots + " lots / " + sol(d().quoteLamports)], ["Boundary", sol(d().boundaryPrice)]]} />
        <Show when={d().lastClear}>{c => <p class="fine">Batch {c().seq} moved the cursor from {c().cursorBefore} to {c().cursorAfter}. Net into vault {sol(c().netQuoteIntoVault)}.</p>}</Show>
      </details>
    </>}</Show>
  </Panel>;
}

export function Cover(p: { desk: Desk; cover: PolytopeCover; expanded?: boolean }) {
  const v = () => p.cover;
  const [share, setShare] = createSignal<"both" | SettlementShare>("both");
  const [plan, setPlan] = createSignal<{ key: string; only?: SettlementShare; data: SettlementQuote }>();
  const coverMode = () => venueProofMode(v().proofMode, venueProofs(p.desk), v().escrow, "polytopeMargin");
  const verifiedCover = () => isCoverVerified(coverMode(), v().bands4Proven, provedNetwork(p.desk));
  const canSettle = () => canActOn(p.desk, v().proofMode, v().escrow, "polytopeMargin", v().l1Proved);
  const allResolved = () => v().markets.every(a => !!p.desk.all.claims.find(m => m.of.address === a)?.outcome);
  const own = () => { const a = good(p.desk.session.view()?.account); return a?.mine && !p.desk.session.elsewhere() ? a : undefined; };
  const onlyArg = (): SettlementShare | undefined => {
    const s = share();
    return s === "both" ? undefined : s;
  };
  const key = () => JSON.stringify([p.desk.chain.url(), v().escrow, p.desk.all.slot, share()]);
  const quote = doing(async () => {
    const id = key(), only = onlyArg();
    setPlan(undefined);
    const data = await new MarketClient(p.desk.chain.node()).settlement(v().escrow, undefined, only);
    if (id !== key() || data.escrow !== v().escrow) throw new Error("The escrow or batch changed.");
    setPlan({ key: id, ...(only ? { only } : {}), data });
  });
  const release = doing(async () => {
    const shown = plan();
    if (!shown || shown.key !== key()) throw new Error("Preview settlement before signing.");
    const preview: PolytopeSettlePreview = {
      liabilityOwed: shown.data.liabilityOwed,
      excessCollateralRefund: shown.data.excessCollateralRefund,
      extraLamportsReturned: shown.data.extraLamportsReturned,
      accounts: shown.data.accounts.map(a => ({ address: a.address, lamports: a.lamports })),
    };
    const detail = await p.desk.session.act(l => l.polytopeSettle(v().escrow, preview, shown.only));
    setPlan(undefined);
    p.desk.refresh();
    return detail;
  });
  const savingsPct = () => {
    const sep = BigInt(v().separableCollateral), sav = BigInt(v().savings);
    return sep > 0n ? decimal(sav * 10_000n / sep, 2) + "%" : "0%";
  };
  return <details open={p.expanded}>
    <summary>{v().settled ? "Settled" : sol(v().lockedLamports ?? v().posted) + " locked"} across {v().markets.length} markets
      <small class="under">{settlementLabel(coverMode(), v().l1Proved)}</small>
    </summary>
    <Show when={verifiedCover()} fallback={
      <div class="floor-callout unproved">
        <strong>Unproved cover</strong>
        <span class="fine">bands4 vertex coverage is not verified on this escrow ({settlementLabel(coverMode(), v().l1Proved)}).</span>
      </div>
    }>
      <div class="floor-callout">
        <strong>Covers every listed outcome in full. It cannot be liquidated.</strong>
        <span class="fine">Collateral floor {sol(v().posted)} vs {sol(v().separableCollateral)} standalone ({savingsPct()} saved · {v().bandsSets} bands4 sets).</span>
      </div>
    </Show>
    <Facts of={[["Escrow", <a href={"#/network/account/" + base58(v().escrow)}>{short(base58(v().escrow))}</a>],
      ["Owner", <Copy text={base58(v().owner)} what="cover owner" />], ["Originally posted", sol(v().posted)],
      ["Separate collateral", sol(v().separableCollateral)], ["Saved", `${sol(v().savings)} (${savingsPct()})`],
      ["Certificate", <Copy text={v().certDigest} what="certificate digest" />],
      ["Four-band proof", v().bands4Proven ? v().bandsSets + " sets" : "None"]]} />
    <For each={v().markets}>{a => <p><a href={"#/markets/claims/" + base58(a)}>{p.desk.all.claims.find(c => c.of.address === a)?.name ?? short(base58(a))}</a></p>}</For>
    <Show when={v().settled}>
      <Facts of={[["Liability paid", sol(v().liabilityOwed!)], ["Refund", sol(v().excessCollateralRefund!)],
        ["Extra returned", sol(v().extraLamportsReturned!)]]} />
    </Show>
    <Show when={!v().settled && v().paidAlone}>{side =>
      <p class="fine">{side() === "claim" ? "The claim was paid unilaterally. Only the refund remains." : "The refund was paid unilaterally. Only the claim remains."}</p>
    }</Show>
    <Show when={!v().settled && v().needsOpening}><p class="fine">Settlement requires the original coefficients, prompt setting and salt.</p></Show>
    <Show when={v().settled === false && v().needsOpening === false}>
      <Outcome of={release} />
      <Choice name="Maturity settlement mode" of={[
        ["both", "Settle full escrow"],
        ...(!v().paidAlone || v().paidAlone === "refund" ? [["claim", "Claim share only (unilateral)"] as const] : []),
        ...(!v().paidAlone || v().paidAlone === "claim" ? [["refund", "Refund share only (unilateral)"] as const] : []),
      ]} value={share()} set={val => { setShare(val as "both" | SettlementShare); setPlan(undefined); }} />
      <Go of={quote} name="Preview settlement" quiet disabled={!allResolved()} />
      <Show when={!allResolved()}><p class="fine">Waiting for every covered market to reach maturity.</p></Show>
      <Show when={plan()?.key === key() && plan()?.data}>{q => <>
        <Facts of={[["Next slot", q().slot], ["Liability", sol(q().liabilityOwed)], ["Refund", sol(q().excessCollateralRefund)],
          ["Extra returned", sol(q().extraLamportsReturned)], ["Account credits", q().accounts.length], ["Notes", q().notes.length],
          ["Closes escrow", q().closes === false ? "No (other share stays locked)" : "Yes"]]} />
        <Show when={canSettle()} fallback={<p class="fine" role="status">{unprovedNotice("settling this polytope escrow")}</p>}>
          <Show when={own()} fallback={<p class="empty"><a href="#/you">Open your public account</a> to sign your settlement receipt.</p>}>
            <Go of={release} name={share() === "claim" ? "Claim my share (unilateral)" : share() === "refund" ? "Take my refund (unilateral)" : "Settle cover"} busy="Settling escrow…" />
          </Show>
        </Show>
      </>}</Show>
    </Show>
  </details>;
}

export function validUnits(value: string, signed = false) {
  return (signed ? /^-?\d{1,10}$/ : /^\d{1,10}$/).test(value) && Math.abs(Number(value)) <= 2147483647;
}

export function Stepper(p: { label: string; value: string; change: (n: string) => void; signed?: boolean }) {
  const valid = () => validUnits(p.value, p.signed);
  const step = (delta: number) => p.change(String((valid() ? Number(p.value) : 0) + delta));
  return <div class="desk-step" role="group" aria-label={p.label}>
    <button type="button" disabled={Number(p.value) <= (p.signed ? -2147483647 : 0)}
      aria-label={"Decrease " + p.label} onClick={() => step(-1)}>−</button>
    <input type="text" inputmode={p.signed ? "text" : "numeric"} value={p.value} aria-label={p.label}
      aria-invalid={!valid()} onFocus={e => e.currentTarget.select()} onInput={e => p.change(e.currentTarget.value)}
      onBlur={() => { if (p.value === "") p.change("0"); }} />
    <button type="button" disabled={Number(p.value) >= 2147483647} aria-label={"Increase " + p.label} onClick={() => step(1)}>+</button>
  </div>;
}

type Selection = { market: ClaimMarket; coef: number[] };
const separate = (row: Selection) => BigInt(-Math.min(0, ...row.coef)) * BigInt(row.market.of.q);
function Scenarios(p: { desk: Desk; rows: Selection[] }) {
  const key = createMemo(() => JSON.stringify([p.desk.chain.url(), p.rows.map(r => [r.market.of.address, r.market.now])]));
  const [table, { refetch }] = createResource(key, async id => {
    try {
      const results = await Promise.all(p.rows.map(async ({ market: m }) => {
        const shape = m.of.shape, k = m.of.legs.length, q = uint(m.of.q);
        const high = m.watch.given ? BigInt(k - 1) : m.watch.asks.of === "touches" ? 1n :
          m.watch.asks.of === "within" ? BigInt(m.watch.count) :
          "curve" in shape ? uint(shape.curve.knots[k]!) : "ranges" in shape ? uint(shape.ranges.cuts.at(-1)!) :
          "tranches" in shape ? q : "forecast" in shape ? uint(shape.forecast.width) * BigInt(shape.forecast.cells) : uint(m.now ?? "0") * 2n;
        const low = "curve" in shape ? uint(shape.curve.knots[shape.curve.degree]!) : 0n;
        const at = [low, (low + high) / 2n, uint(high)];
        const { pays } = await p.desk.chain.node().marketQuote<{ pays: string[][] }>({
          venue: "claims", address: m.of.address, at: at.map(x => new U64(x)),
        });
        if (pays.length !== at.length || pays.some(r => r.length !== k || r.reduce((a, n) => a + uint(n), 0n) !== q))
          throw new Error("The settlement rows do not match the market.");
        return { at, pay: [...pays.map(r => r.map(BigInt)), dealerGrid(m.of).failure] };
      }));
      return { id, results };
    } catch (e) { return { id, error: said(e) }; }
  });
  const data = () => table()?.id === key() ? table() : undefined;
  const matrix = createMemo(() => data()?.results?.map((r, i) => {
    const { market, coef } = p.rows[i]!;
    return { market, at: r.at, pay: r.pay.map(row => row.reduce((s, n, j) => s + n * BigInt(coef[j]!), 0n)) };
  }));
  const titles = ["Low", "Mid", "High", "Failure"];
  return <div>
    <h3>Scenario payoffs in lamports</h3>
    <Show when={data()?.error}>{e => <p role="alert">{e()} <button class="text" type="button" onClick={() => void refetch()}>Retry scenarios</button></p>}</Show>
    <Show when={table.loading}><p role="status">Reading settlement rows…</p></Show>
    <Show when={matrix()}>{rows => <>
      <div class="scroll"><table class="scenario">
        <thead><tr><th>Market</th><For each={titles}>{s => <th class="n">{s}</th>}</For></tr></thead>
        <tbody><For each={rows()}>{r => <tr><th scope="row">{r.market.name}</th>
          <For each={r.pay}>{(v,j) => <td data-name={titles[j()]} class="n" classList={{ "debit": v < 0n, "credit": v > 0n }}>{count(v)}</td>}</For>
        </tr>}</For>
        <tr><th scope="row">Net</th><For each={[0,1,2,3]}>{i => <td data-name={titles[i]} class="n">{count(rows().reduce((s, r) => s + r.pay[i]!, 0n))}</td>}</For></tr></tbody>
      </table></div>
      <details><summary>Scenario inputs</summary>
        <For each={rows()}>{r => <p class="fine">{r.market.name} (raw units) {r.at.map(fmt).join(" / ")}</p>}</For>
      </details>
      <p class="fine">These examples vary each market’s outcome separately. The node checks which outcomes can occur together when it prices the cover.</p>
    </>}</Show>
  </div>;
}

export function Margin(p: { desk: Desk; hideCovers?: boolean }) {
  const [rows, setRows] = createSignal<Record<string, string[]>>({});
  const [payer, setPayer] = createSignal(""), [claimant, setClaimant] = createSignal("");
  const [prompt, setPrompt] = createSignal(true), [bands, setBands] = createSignal(true);
  const markets = () => p.desk.all.claims.filter(m => !m.outcome);
  const own = () => { const a = good(p.desk.session.view()?.account); return a?.mine && !p.desk.session.elsewhere() ? a : undefined; };
  const myPubkey = () => p.desk.session.me()?.publicKey ?? "";
  const invalid = () => markets().some(m => rows()[m.of.address]?.some(n => !validUnits(n, true)));
  const active = createMemo(() => markets().filter(m => rows()[m.of.address]).map(m => ({
    market: m, coef: rows()[m.of.address]!.map(n => validUnits(n, true) ? Number(n) : 0),
  })));
  const standalone = () => active().reduce((s, r) => s + separate(r), 0n);
  const [enabled, enable] = createSignal(false);
  const applyCollarPreset = (kind: "collar" | "spread" | "clear") => {
    if (kind === "clear") { setRows({}); enable(false); return; }
    const pair = markets().slice(0, 2);
    if (pair.length < 2) return;
    const next: Record<string, string[]> = {};
    pair.forEach((m, idx) => {
      const k = m.of.legs.length;
      if (kind === "collar") {
        next[m.of.address] = Array.from({ length: k }, (_, i) => i === 0 ? (idx === 0 ? "1" : "-1") : i === k - 1 ? (idx === 0 ? "-1" : "1") : "0");
      } else {
        next[m.of.address] = Array.from({ length: k }, (_, i) => i === 0 ? (idx === 0 ? "-1" : "1") : i === 1 ? (idx === 0 ? "1" : "-1") : "0");
      }
    });
    setRows(next);
    setBands(true);
    enable(true);
  };
  const effectiveRefund = () => payer().trim() ? publicKey(payer()) : myPubkey();
  const key = createMemo(() => JSON.stringify([p.desk.chain.url(), p.desk.all.slot, active().map(r => [r.market.of.address, r.coef]),
    prompt(), bands(), payer(), claimant(), myPubkey()]));
  const ready = () => !invalid() && active().length >= 2 && active().length <= 8 && active().some(r => r.coef.some(Boolean));
  const [answer, { refetch }] = createResource(() => enabled() && ready() && key(), async id => {
    try {
      await new Promise(resolve => setTimeout(resolve, 240));
      if (id !== key() || !enabled()) return;
      const refund = payer().trim() ? publicKey(payer()) : myPubkey();
      const to = claimant().trim() ? publicKey(claimant()) : refund;
      if (to && !refund) throw new Error("Enter the refund account’s public key first.");
      const portfolio: Portfolio = { markets: active().map(r => r.market.of.address), coef: active().map(r => r.coef.map(BigInt)),
        prompt: prompt(), salt: fresh(), ...(refund && { destinations: { claimant: { account: to }, refund: { account: refund } } }) };
      const separate = standalone();
      const quote = await new MarketClient(p.desk.chain.node()).margin(portfolio, bands());
      if (bands() && (!quote.marginProof?.proofHex || !Number.isSafeInteger(quote.marginProof.facets) || quote.marginProof.facets < 1))
        throw new Error("The node did not return the requested margin proof.");
      const posted = uint(quote.posted);
      if (uint(quote.separableCollateral) !== separate || uint(quote.savings) !== (posted < separate ? separate - posted : 0n))
        throw new Error("The margin totals do not match this portfolio.");
      return { id, result: { portfolio, quote } };
    } catch (e) { return { id, error: said(e) }; }
  });
  const current = () => enabled() && ready() && answer()?.id === key() ? answer() : undefined;
  // Locking a new collar creates a legacy PolytopeEscrow account whose verifying key never receives L1Proof.
  // Keep locking disabled on every proof network until the runtime issues covers under the registered margin key.
  const canLock = () => !provedNetwork(p.desk);
  const fundCollar = doing(async () => {
    const res = current()?.result;
    if (!res) throw new Error("Calculate a live margin quote first.");
    const detail = await p.desk.session.act(l => l.polytopeCover(res.portfolio, res.quote));
    p.desk.refresh();
    return detail;
  });
  return <Panel class="market-desk margin-desk" title="Cross-Market Portfolio Margin" side={<small>{active().length} of 8 markets · bands4 collars</small>}>
    <Show when={!p.hideCovers && p.desk.all.polytopeCovers}>{covers =>
      <Rows each={covers()} by={v => v.escrow}>{v => <Cover desk={p.desk} cover={v} />}</Rows>
    }</Show>
    <Show when={markets().length >= 2} fallback={<p class="empty">A new cover requires two open claim markets.</p>}>
      <div class="preset-row" role="group" aria-label="Collar presets">
        <button type="button" onClick={() => applyCollarPreset("collar")}>Build bands4 collar</button>
        <button type="button" onClick={() => applyCollarPreset("spread")}>Build cross-market spread</button>
        <Show when={active().length > 0}><button type="button" onClick={() => applyCollarPreset("clear")}>Clear</button></Show>
      </div>
      <div class="desk-split">
        <div>
          <p class="fine">Choose two to eight markets. Positive units are long, negative units are short.</p>
          <Rows each={markets()} by={m => m.of.address}>{m => {
            const address = m.of.address;
            const row = () => rows()[address];
            return <div class="margin-market">
              <label><input type="checkbox" checked={!!row()} disabled={!row() && active().length >= 8} onChange={e => {
                const next = { ...rows() };
                if (e.currentTarget.checked) next[address] = m.of.legs.map(() => "0");
                else delete next[address];
                setRows(next);
              }} /> {m.name}</label>
              <Show when={row()}>{r => <>
                <For each={m.of.legs}>{(name, i) => <div class="desk-line">
                  <span>{name}</span><Stepper label={m.name + ", " + name} signed value={r()[i()]!}
                    change={n => setRows(prev => ({ ...prev, [address]: r().map((v,j) => i() === j ? n : v) }))} />
                </div>}</For>
                <Show when={r().every(n => validUnits(n, true))} fallback={<p role="alert">Use whole units between −2,147,483,647 and 2,147,483,647.</p>}>
                  <p class="fine">Standalone {sol(separate({market: m, coef: r().map(Number)}))}</p>
                </Show>
              </>}</Show>
            </div>;
          }}</Rows>
        </div>
        <div>
          <Show when={!invalid() && active().length}><Scenarios desk={p.desk} rows={active()} /></Show>
          <h3>Collateral floor</h3>
          <div class="desk-line"><span>Standalone (separable)</span><strong>{invalid() ? "Check units" : sol(standalone())}</strong></div>
          <Show when={current()?.result}>{v => <>
            <div class="desk-line"><span>Polytope collateral floor</span><strong>{sol(v().quote.posted)}</strong></div>
            <div class="desk-line dealer-payout"><span>Capital saved</span><strong>{sol(v().quote.savings)}{standalone() > 0n ? ` (${decimal(BigInt(v().quote.savings) * 10_000n / standalone(), 2)}%)` : ""}</strong></div>
            <Show when={v().quote.bands4Proven && v().quote.marginProof} fallback={
              <div class="floor-callout unproved">
                <strong>Unproved collateral quote</strong>
                <span class="fine">Enable the bands4 proof below to generate a vertex-coverage certificate before locking funds.</span>
              </div>
            }>{proof => <>
              <div class="floor-callout" classList={{ unproved: !canLock() }}>
                <strong>{canLock()
                  ? "bands4 quote verified — covers every listed outcome in full. It cannot be liquidated."
                  : "bands4 collateral proof quote (locking not yet proved on this network)"}</strong>
                <span class="fine">{proof().facets} inequalities · {proof().thresholds} thresholds · {v().quote.bandsSets} bands4 sets. Quote only; deposit not yet confirmed.</span>
              </div>
              <button type="button" class="text" onClick={() => download("margin-quote.json", JSON.stringify({
                portfolio: v().portfolio, quote: v().quote,
              }, (_, n) => typeof n === "bigint" ? String(n) : n, 2))}>Download quote and proof</button>
            </>}</Show>
            <Show when={standalone() > 0n}>
              <svg class="saving" width="100%" height="10" viewBox="0 0 100 10" preserveAspectRatio="none" aria-hidden="true">
                <rect width="100%" height="10" fill="var(--good)" />
                <rect width={Number(BigInt(v().quote.posted) * 10000n / standalone()) / 100} height="10" fill="var(--muted)" />
              </svg>
            </Show>
          </>}</Show>
          <div class="form">
            <label><input type="checkbox" checked={prompt()} onChange={e => setPrompt(e.currentTarget.checked)} /> Cover prompt payments</label>
            <label><input type="checkbox" checked={bands()} onChange={e => setBands(e.currentTarget.checked)} /> Include a proof of the collateral calculation (bands4)</label>
            <p class="fine">Live quotes send the selected positions and any account keys to the node after each edit.</p>
            <button type="button" classList={{ primary: !enabled() }} disabled={!ready() && !enabled()}
              onClick={() => enable(!enabled())}>{enabled() ? "Pause live quotes" : "Calculate live margin"}</button>
            <Show when={answer.loading && enabled()}><p role="status">Calculating cover…</p></Show>
            <Show when={current()?.error}>{e => <p role="alert">{e()} <button type="button" class="text" onClick={() => void refetch()}>Retry quote</button></p>}</Show>
            <Show when={canLock()} fallback={<p class="fine" role="status">{unprovedNotice("locking portfolio collateral")}</p>}>
              <Outcome of={fundCollar} />
              <Show when={own() && current()?.result}>{v => <>
                <p class="fine">SOL stays locked until every market resolves, then either party can settle unilaterally at maturity. Network fee {sol(actionFee)}.</p>
                <Facts of={[["Position", <Copy text={v().quote.positionHex} what="position commitment" />]]} />
                <Go of={fundCollar} name="Fund collar cover" busy="Locking collateral…" disabled={!effectiveRefund()} />
              </>}</Show>
              <Show when={!own()}><p class="empty"><a href="#/you">Open your public account</a> to fund this collar cover directly.</p></Show>
              <details><summary>Lock collateral with an external signer</summary>
                <Field name="Funding and refund public key" value={payer()} set={setPayer} />
                <Field name="Claimant public key" value={claimant()} set={setClaimant} help="Leave blank to use the same account. Both accounts must exist." />
                <Show when={current()?.result}>{v => <Show when={v().portfolio.destinations}>
                  <p class="fine">SOL stays locked until every market resolves. Each credited account signs a receipt at settlement.</p>
                  <Facts of={[["Position", <Copy text={v().quote.positionHex} what="position commitment" />]]} />
                  <Sign desk={p.desk} order={{ kind: "polytope_cover", portfolio: v().portfolio, quote: v().quote }} />
                </Show>}</Show>
              </details>
            </Show>
          </div>
        </div>
      </div>
    </Show>
  </Panel>;
}

function Gauge(p: { name: string; amount: string; used: string; limit: string; caption: string }) {
  const ratio = () => {
    const total = BigInt(p.limit), n = BigInt(p.used);
    return total ? Math.min(100, Number(n * 10000n / total) / 100) : 0;
  };
  return <div class="dependency">
    <div class="desk-line"><strong>{p.name}</strong><span>{p.amount}</span></div>
    <svg aria-hidden="true" width="100%" height="6"><rect width="100%" height="6" rx="3" fill="var(--well)" />
      <rect width={ratio() + "%"} height="6" rx="3" fill="currentColor" /></svg>
    <small>{p.caption}</small>
  </div>;
}

const fmt = (s: string | bigint) => count(BigInt(s));
function Gauges(p: { g: GaugeReply }) {
  const g = () => p.g;
  const reward = () => g().venue.reward === g().venue.dreggAsset ? "$DREGG" : "asset " + g().venue.reward;
  const quote = () => g().venue.quote === "0" ? "lamports" : "units of asset " + g().venue.quote;
  const best = createMemo(() => g().feeds.reduce<GaugeReply["feeds"][number] | undefined>((a, f) =>
    !a || BigInt(f.claimable ?? 0) > BigInt(a.claimable ?? 0) ? f : a, undefined));
  return <div>
    <p class="fine">{settlementLabel(g().venue.proofMode, g().venue.l1Proved)}</p>
    <div class="desk-line"><strong>Epoch {fmt(g().epoch)}</strong><span>Next slot {fmt(g().quoteSlot)}</span></div>
    <Facts of={[["Locked $DREGG", fmt(g().venue.lockedDregg)], ["Reward asset", reward()],
      ["Available this epoch", fmt(g().room) + " / " + fmt(g().epochCap)]]} />
    <Gauge name="Thin-pair LP stream" amount={fmt(g().liquidityPerSlot) + " per slot"}
      used={g().venue.totalShares} limit={g().target} caption={fmt(g().venue.totalShares) + " shares against a target of " + fmt(g().target)} />
    <Gauge name="Finality relayer bounty" amount={best()?.claimable != null ? fmt(best()!.claimable!) + " at best tip" : "No payable tip"}
      used={best()?.claimable ?? "0"} limit={best()?.fullRefresh ?? "0"}
      caption={best() ? "Up to " + fmt(best()!.fullRefresh) + " for a full refresh of this feed" : "No watched feeds"} />
    <For each={g().feeds}>{f => <p class="fine">{f.source.kind} {short(f.source.account)} at {fmt(f.block)}.
      {f.finalizedTip === null ? " Waiting for finality." : " Finalized " + fmt(f.finalizedTip) + "."}
      {f.claimable === null ? " No payable advance." : " Proof pays " + fmt(f.claimable) + "."}</p>}</For>
    <p class="fine">Liquidity and cross-chain updates draw from the same {reward()} budget. Each quote assumes it goes first.</p>
    <Gauge name="Circuit optimization jackpot" amount={fmt(g().proverPot) + " " + quote()}
      used={g().compileBps} limit="10000" caption={decimal(BigInt(g().compileBps), 2) + "% of fees fund the prize. Up to " + fmt(g().proverPerWeight) + " per weight saved."} />
    <Gauge name="Batch keeper rebate" amount={fmt(g().keeperCap) + " " + quote() + " max"}
      used={g().keeperBps} limit="10000" caption={decimal(BigInt(g().keeperBps), 2) + "% of fees fund the rebate. " + fmt(g().keeperPot) + " in reserve, limited by the trade fee."} />
  </div>;
}

export function LiveGauge(p: { desk: Desk; initialAddress?: string | undefined }) {
  const act = acts(p.desk);
  const account = createSignal("");
  const [selected, select] = createSignal(p.initialAddress ?? "");
  const [epoch, setEpoch] = createSignal("");
  const [shares, setShares] = createSignal("1");
  const [mode, setMode] = createSignal<"deposit" | "exit">("deposit");
  const [start, setStart] = createSignal("0");
  const [endowAmt, setEndowAmt] = createSignal("1000000");
  const [relayFeed, setRelayFeed] = createSignal("0");
  const [relayShown, setRelayShown] = createSignal("");
  const [relayQuoted, setRelayQuoted] = createSignal<GaugeReply>();
  const [slbcHex, setSlbcHex] = createSignal("");
  const [slrnHex, setSlrnHex] = createSignal("");
  const [certHex, setCertHex] = createSignal("");
  const [finderHex, setFinderHex] = createSignal("");
  const venues = () => p.desk.all.autopoieticVenues ?? [];
  const address = () => selected() || venues()[0]?.address;
  const context = createMemo(() => {
    const at = address();
    return at && venues().some(v => v.address === at)
      ? { address: at, slot: p.desk.all.slot, url: p.desk.chain.url() } : undefined;
  });
  const [live, { refetch }] = createResource(context, async key => {
    try {
      const g = readGauge(await p.desk.chain.node().marketQuote({ venue: "autopoietic_venue", address: key.address, opening: true }), key.address);
      if (g.slot !== key.slot) throw new Error("The market snapshot changed. Refresh to quote this slot.");
      return { key, result: g };
    } catch (e) { return { key, result: { error: said(e) } }; }
  });
  const result = () => live.latest?.key === context() ? live.latest?.result : undefined;
  const gauge = () => good(result());
  const cohort = () => epoch() || gauge()?.cohorts[0]?.epoch;
  const request = createMemo(() => {
    const g = gauge(), c = cohort();
    if (mode() !== "exit" || !g || !c) return;
    const row = g.cohorts.find(x => x.epoch === c);
    return attempt(() => {
      if (!row) throw new Error("Select a current cohort.");
      const n = uint(shares(), BigInt(row.shares));
      if (!n) throw new Error("Enter a positive share count.");
      return { address: g.venue.address, slot: g.slot, epoch: BigInt(c), shares: n };
    });
  });
  const [exit] = createResource(() => good(request()), async key => {
    try {
      // A typing pause avoids sending a request for every digit. A new
      // snapshot invalidates both the request and any displayed quote.
      await new Promise(resolve => setTimeout(resolve, 250));
      if (good(request()) !== key) return;
      const g = await new MarketClient(p.desk.chain.node()).gauge(key.address, { position: { epoch: key.epoch, shares: key.shares } });
      if (g.slot !== key.slot) throw new Error("The market snapshot changed. Refresh to quote this slot.");
      return { key, result: g };
    } catch (e) { return { key, result: { error: said(e) } }; }
  });
  const quote = () => exit()?.key === good(request()) ? exit()?.result : undefined;
  const opening = createMemo(() => gauge() ? attempt(() => liveOpening(gauge()!)) : undefined);
  const draft = createMemo(() => {
    const burn = mode() === "exit", g = burn ? good(quote()) : gauge(), v = good(opening());
    if (!g || !v || (burn && !g.position?.unlocked)) return;
    return attempt(() => lpOrder(g, v, uint(shares()), burn, Number(uint(start(), BigInt(v.key.prices.length)))));
  });
  const tickDraft = createMemo(() => {
    const g = gauge(), v = good(opening());
    return g && v ? attempt(() => tickGaugeOrder(g, v)) : undefined;
  });
  const endowDraft = createMemo(() => {
    const g = gauge(), v = good(opening());
    return g && v && endowAmt().trim() ? attempt(() => endowOrder(g, v, uint(endowAmt()))) : undefined;
  });
  const quoteRelayTip = doing(async () => {
    const g = gauge(), idx = Number(relayFeed()), f = g?.feeds[idx];
    if (!g || !f || f.finalizedTip === null) throw new Error("No finalized tip is available to quote on this feed.");
    const reply = await new MarketClient(p.desk.chain.node()).gauge(g.venue.address, { tip: { feed: idx, block: BigInt(f.finalizedTip) } });
    setRelayQuoted(reply);
    return `Quoted feed ${idx} at block ${fmt(f.finalizedTip)}: ${fmt(reply.relayer?.amount ?? "0")} reward units.`;
  });
  const relayDraft = createMemo(() => {
    const rq = relayQuoted(), v = good(opening()), g = gauge();
    if (!rq?.relayer || !v || !g || rq.slot !== g.slot || !relayShown().trim()) return;
    return attempt(() => relayerBountyOrder(rq, v, rq.relayer!.feed, BigInt(rq.relayer!.block), relayShown()));
  });
  const prizeAct = doing(async () => {
    const v = good(opening());
    if (!v) throw new Error("Venue opening is unavailable.");
    const finder = finderHex().trim() ? publicKey(finderHex()) : p.desk.session.me()?.publicKey ?? "";
    const req = venuePrizeAction(v, slbcHex(), slrnHex(), certHex(), finder, fresh());
    const res = await p.desk.chain.node().market<{ prize?: string }>(req);
    p.desk.refresh();
    void refetch();
    return `Upgrade accepted; prize ${res.prize ?? "0"} queued to Solana.`;
  });
  const asset = (id: string) => id === "0" ? "lamports" : id === gauge()?.venue.dreggAsset ? "$DREGG" : "asset " + id;
  const perShare = (s: string) => decimal(BigInt(s) * 1000000n / Q62, 6);
  const deltaPerShare = (now: string, startQ62: string) => {
    const a = BigInt(now), b = BigInt(startQ62);
    return decimal((a > b ? a - b : 0n) * 1000000n / Q62, 6);
  };
  const canAct = () => { const g = gauge(); return !!g && canActOn(p.desk, g.venue.proofMode, g.venue.address, "autopoieticVenue", g.venue.l1Proved); };
  const isProvedNet = () => provedNetwork(p.desk);
  const lpVenueOrder = (): VenueOrderAction | undefined => {
    const v = good(draft()), op = good(opening());
    if (!v || !op) return undefined;
    const n = uint(shares());
    if (mode() === "exit") return { do: "burn", epoch: v.epoch, shares: n };
    return { do: "lock", shares: n, open_at: op.vault.depth === 0n ? Number(uint(start(), BigInt(op.key.prices.length))) : null };
  };
  const endowVenueOrder = (): VenueOrderAction | undefined => {
    if (!endowAmt().trim()) return undefined;
    const amt = good(attempt(() => uint(endowAmt())));
    return amt && amt > 0n ? { do: "endow", amount: amt } : undefined;
  };
  const own = () => { const a = good(p.desk.session.view()?.account); return a?.mine && !p.desk.session.elsewhere() ? a : undefined; };
  return <Panel class="market-desk lp-desk" title="$DREGG Liquidity & Dependency Gauges"
      side={<button type="button" class="text" disabled={live.loading} onClick={() => { p.desk.refresh(); void refetch(); }}>Refresh</button>}>
    <Show when={venues().length} fallback={<p class="empty">{p.desk.all.autopoieticVenues
      ? "No self-funding venues have opened here." : "This node does not publish venue gauges."}</p>}>
      <Show when={venues().length > 1 || !context()}>
        <label class="field">Liquidity venue<select value={address()} onChange={e => { select(e.currentTarget.value); account[1](""); setEpoch(""); setShares("1"); setStart("0"); setRelayQuoted(undefined); }}>
          <option value="" disabled>Select venue</option>
          <For each={venues()}>{v => <option value={v.address}>Assets {v.base} / {v.quote} ({short(base58(v.address))})</option>}</For>
        </select></label>
      </Show>
      <Show when={live.loading}><p role="status">Updating rewards…</p></Show>
      <Show when={bad(result())}>{e => <p role="alert">{e()}</p>}</Show>
      <Outcome of={act.of} />
      <Show when={gauge()}>{g => <>
        <div class="desk-split">
        <div>
          <Gauges g={g()} />
          <Show when={canAct()} fallback={<p class="fine" role="status">{unprovedNotice("claiming or funding dependency streams")}</p>}>
            <div class="gauge-arm-form">
              <h3>Dependency stream actions</h3>
              <div class="desk-actions-row">
                <Show when={own() && good(tickDraft())}>{td =>
                  <button type="button" disabled={act.of.state().is === "busy"}
                    onClick={() => act.start("Ticked autopoietic gauge", td(), "autopoieticVenue", { do: "tick" })}>
                    Tick gauge &amp; flush LP stream
                  </button>
                }</Show>
              </div>
              <details class="chapter">
                <summary>Endow reverse-Dutch reward pool</summary>
                <Field name={`Endowment (${asset(g().venue.reward)})`} numeric value={endowAmt()} set={setEndowAmt} />
                <Show when={bad(endowDraft())}>{e => <p role="alert">{e()}</p>}</Show>
                <Show when={good(endowDraft())}>{ed =>
                  <Bearer desk={p.desk} by={act} account={account} order={ed()} venueName="autopoieticVenue" venueOrder={endowVenueOrder()} name="Endow reward pool" label="Sign endowment elsewhere" />
                }</Show>
              </details>
              <Show when={g().feeds.length > 0}>
                <details class="chapter">
                  <summary>Claim finality relayer bounty</summary>
                  <label class="field">Watched feed<select value={relayFeed()} onChange={e => { setRelayFeed(e.currentTarget.value); setRelayQuoted(undefined); }}>
                    <For each={g().feeds}>{(f, i) => <option value={String(i())}>Feed {i()}: {f.source.kind} {short(f.source.account)} ({f.claimable !== null ? fmt(f.claimable) + " payable" : "no payable tip"})</option>}</For>
                  </select></label>
                  <Go of={quoteRelayTip} name="Quote relayer tip" quiet disabled={g().feeds[Number(relayFeed())]?.finalizedTip == null} />
                  <Show when={relayQuoted()?.relayer}>{rel => <>
                    <Facts of={[["Tip block", fmt(rel().block)], ["Bounty payout", `${fmt(rel().amount)} ${asset(g().venue.reward)}`]]} />
                    <Show when={!isProvedNet()} fallback={
                      <p class="fine" role="status">Not yet proved on this network — finality relayer bounties are not supported by the current general_autopoietic proof key.</p>
                    }>
                      <Field name="Chain state opening (Shown hex)" value={relayShown()} set={setRelayShown} area />
                      <Show when={bad(relayDraft())}>{e => <p role="alert">{e()}</p>}</Show>
                      <Show when={good(relayDraft())}>{rd =>
                        <Bearer desk={p.desk} by={act} account={account} order={rd()} venueName="autopoieticVenue" name="Claim relayer bounty" label="Sign relayer claim elsewhere" />
                      }</Show>
                    </Show>
                  </>}</Show>
                </details>
              </Show>
              <details class="chapter">
                <summary>Claim circuit supercompilation jackpot ({fmt(g().proverPot)} {asset(g().venue.quote)})</summary>
                <Show when={!isProvedNet()} fallback={
                  <p class="fine" role="status">Not yet proved on this network — circuit supercompilation jackpots are not supported by the current general_autopoietic proof key.</p>
                }>
                  <p class="fine">Submit a strictly lower-weight (SLBC, SLRN) upgrade and certificate. Permissionless L1 payout to the named finder.</p>
                  <Field name="Finder public key (hex or base58)" value={finderHex()} set={setFinderHex} help="Defaults to your open wallet public key." />
                  <Field name="SLBC circuit bytes (hex)" value={slbcHex()} set={setSlbcHex} area />
                  <Field name="SLRN schedule bytes (hex)" value={slrnHex()} set={setSlrnHex} area />
                  <Field name="Upgrade certificate (hex)" value={certHex()} set={setCertHex} area />
                  <Go of={prizeAct} name="Submit supercompile upgrade" busy="Submitting upgrade…" disabled={!slbcHex().trim() || !slrnHex().trim() || !certHex().trim()} />
                </Show>
              </details>
            </div>
          </Show>
        </div>
        <div>
          <h3>LP shares</h3>
          <p class="fine">This venue issues epoch-tagged bearer shares (<code>lpSubAsset(home, epoch)</code>) to your public account. The node sees the holder and the order.</p>
          <p class="fine"><strong>Frozen exit notice:</strong> On a frozen vault, LP bearer exit covers only SOL reserves and SOL fees; base token reserves and non-SOL token rewards are excluded from frozen exit.</p>
          <Show when={!canAct()}><p class="fine" role="status">{unprovedNotice("trading LP shares on this venue")}</p></Show>
          <Choice name="Share action" of={[["deposit", "Deposit"], ["exit", "Exit shares"]]} value={mode()} set={setMode} />
          <Show when={mode() === "exit"} fallback={<>
            <p class="fine">Shares issued in epoch {g().epoch} unlock at slot {fmt((BigInt(g().epoch) + 1n) * BigInt(g().epochSlots))} ({fmt((BigInt(g().epoch) + 1n) * BigInt(g().epochSlots) - BigInt(g().quoteSlot))} slots from next slot).</p>
            <Show when={good(opening())?.vault.depth === 0n}>
              <Field name="Opening cursor" numeric value={start()} set={setStart} help={"Choose 0 to " + good(opening())!.key.prices.length + " filled bins."} />
            </Show>
          </>}>
            <Show when={g().cohorts.length} fallback={<p class="empty">No outstanding shares.</p>}>
              <label class="field">Issue epoch<select value={cohort()} onChange={e => setEpoch(e.currentTarget.value)}>
                <For each={g().cohorts}>{c => <option value={c.epoch}>Epoch {c.epoch} ({fmt(c.shares)} shares)</option>}</For>
              </select></label>
              <small>Review checks the bearer balance for this epoch.</small>
            </Show>
          </Show>
          <Field name={mode() === "exit" ? "Shares to redeem" : "Shares to mint"} numeric value={shares()} set={setShares} />
          <Show when={bad(request()) ?? bad(quote()) ?? bad(opening()) ?? bad(draft())}>{e => <p role="alert">{e()}</p>}</Show>
          <Show when={mode() === "exit" && exit.loading}><p role="status">Quoting shares…</p></Show>
          <Show when={good(quote())?.position}>{x => <>
            <p class="lp-unlock">{x().unlocked ? "Redeemable" : "Locked until epoch " + fmt(BigInt(x().epoch) + 1n)}</p>
            <Facts of={[["Base lots / quote units", fmt(x().baseLots) + " / " + fmt(x().quote)],
              ["Claimable fees", fmt(x().claimableFees)], ["Claimable patronage", fmt(x().claimableReward)]]} />
            <For each={x().claims}>{c => <p>Asset {c.asset} pays {fmt(c.amount)} units</p>}</For>
          </>}</Show>
          <Show when={good(draft())}>{v => <>
            <Show when={mode() === "deposit"}>
              <Facts of={[["Base lots", fmt(v().baseLots)], ["Quote units", fmt(v().quote)], ["Fee buy-in", fmt(v().fees)], ["Patronage buy-in", fmt(v().patronage)]]} />
            </Show>
            <p class="desk-line"><strong>{mode() === "deposit" ? "You deposit" : "You receive"}</strong>
              <span>{sol(v().order.cash < 0n ? -v().order.cash : v().order.cash)}
                <Show when={v().order.token}>{t => <> + {fmt(t().amount < 0n ? -t().amount : t().amount)} of {asset(t().asset)}</>}</Show></span></p>
            <Show when={canAct()}>
              <Bearer desk={p.desk} by={act} account={account} order={v().order} venueName="autopoieticVenue" venueOrder={lpVenueOrder()} name={mode() === "exit" ? "Exit these shares" : "Buy these shares"} label="Sign elsewhere" />
            </Show>
          </>}</Show>
          <h3>Accrued per share</h3>
          <Facts of={[["Fees (" + asset(g().venue.quote) + ")", perShare(g().venue.feePerShareQ62)],
            ["Patronage (" + asset(g().venue.reward) + ")", perShare(g().rewardPerShareQ62)]]} />
          <details><summary>Venue and exact accumulators</summary>
            <Facts of={[["Venue", <Copy text={base58(g().venue.address)} what="venue address" />],
              ["Base asset / units per lot", g().venue.base + " / " + g().venue.lotSize],
              ["Fee / reward pots", fmt(g().feePot) + " / " + fmt(g().rewardPot)], ["Locked reward asset", fmt(g().venue.lockedReward)],
              ["Fees × 2⁶²", g().venue.feePerShareQ62], ["Patronage × 2⁶²", g().rewardPerShareQ62], ["Patronage × 2⁶⁴", g().reward_per_share_x64]]} />
          </details>
        </div>
        </div>
        <Show when={g().cohorts.length > 0}>
          <div class="cohort-section">
            <h3>Epoch cohorts (<code>lpSubAsset</code>)</h3>
            <div class="scroll"><table class="cohort-table stacks">
              <thead><tr><th>Epoch</th><th>Sub-asset</th><th class="n">Shares</th><th>Status</th><th class="n">Fee Δ/share</th><th class="n">Patronage Δ/share</th></tr></thead>
              <tbody><For each={g().cohorts}>{c => {
                const ep = BigInt(c.epoch), curEp = BigInt(g().epoch), unlockSlot = (ep + 1n) * BigInt(g().epochSlots);
                const rem = unlockSlot > BigInt(g().quoteSlot) ? unlockSlot - BigInt(g().quoteSlot) : 0n;
                return <tr>
                  <td data-name="Epoch">{c.epoch}</td>
                  <td data-name="Sub-asset"><Copy text={c.asset} what="LP cohort sub-asset" head={6} tail={4} /></td>
                  <td data-name="Shares" class="n">{fmt(c.shares)}</td>
                  <td data-name="Status">{ep < curEp ? `Unlocked (epoch ${fmt(ep + 1n)}+)` : `Locked (${fmt(rem)} slots)`}</td>
                  <td data-name="Fee Δ/share" class="n">{deltaPerShare(g().venue.feePerShareQ62, c.feeStartQ62)}</td>
                  <td data-name="Patronage Δ/share" class="n">{deltaPerShare(g().rewardPerShareQ62, c.rewardStartQ62)}</td>
                </tr>;
              }}</For></tbody>
            </table></div>
          </div>
        </Show>
      </>}</Show>
    </Show>
  </Panel>;
}

export function FeedPanel(p: { desk: Desk }) {
  const [raw, setRaw] = createSignal("");
  const [heads, { refetch }] = createResource(() => p.desk.chain.url(), async () => {
    try {
      const v = await new MarketClient(p.desk.chain.node()).chains();
      return v && followedHeads(v);
    } catch (e) { return { error: said(e) }; }
  });
  const snapshot = createMemo(() => raw().trim() ? attempt(() => venueSnapshot(raw().trim())) : undefined);
  const status = createMemo(() => {
    const v = good(snapshot());
    return v && attempt(() => gaugeAt(v, BigInt(p.desk.all.slot)));
  });
  return <Panel title="Feed relayers" side={<button type="button" class="text" disabled={heads.loading} onClick={() => void refetch()}>Refresh</button>}>
    <Show when={!heads.loading} fallback={<p role="status">Reading chain heads…</p>}>
      <Show when={bad(heads())}>{e => <p role="alert">{e()}</p>}</Show>
      <Show when={good(heads())?.length} fallback={<Show when={!bad(heads())}><p class="empty">No followed chain heads reported.</p></Show>}>
        <Facts of={(good(heads()) ?? []).map(h => [h.kind === "Solana" ? "Solana " + short(h.chain) :
          h.chain === "1" ? "Ethereum" : h.chain === "8453" ? "Base" : "EVM " + h.chain,
          h.height === null ? "Waiting" : (h.kind === "Solana" ? "Slot " : "Block ") + count(h.height)])} />
      </Show>
    </Show>
    <details><summary>Inspect an offline venue export</summary>
      <label class="field">Load a file locally<input type="file" accept=".json,.txt" onChange={async e => {
        const file = e.currentTarget.files?.[0];
        if (file) setRaw(await file.text());
      }} /></label>
      <p class="fine">Load a JSON or text export to inspect a pre-trade snapshot locally. An export cannot establish a live balance.</p>
      <Show when={bad(snapshot()) ?? bad(status())}>{e => <p role="alert">{e()}</p>}</Show>
      <Show when={good(snapshot())}>{v => <>
        <Facts of={[["Snapshot slot", count(v().gauge.lastSlot)], ["Depth", count(v().vault.depth) + " shares"],
          ["Fees / incentives", count(v().vault.feePot) + " / " + count(v().vault.incPot)],
          ["LP / circuit / keeper", [v().key.lpBps, v().key.compileBps, v().key.keeperBps].map(n => decimal(n, 2) + "%").join(" / ")],
          ["Quote / reward asset", String(v().key.quote) + " / " + String(v().key.reward)]]} />
        <Show when={good(status())}>{g => <>
          <p class="fine">At slot {p.desk.all.slot}, up to {count(g().room)} reward units remain in this snapshot. Liquidity earns up to {count(g().liquidity)} per slot.</p>
          <For each={g().feeds} fallback={<p>No watched feeds.</p>}>{f =>
            <p>{f.kind} {short(f.chain)} · {short(f.account)} · head {count(f.block)} · {count(f.stale)} slots old · up to {count(f.bounty)} for a full refresh</p>
          }</For>
        </>}</Show>
      </>}</Show>
    </details>
  </Panel>;
}
