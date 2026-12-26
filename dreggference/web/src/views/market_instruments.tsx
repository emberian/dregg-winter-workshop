// SPDX-License-Identifier: AGPL-3.0-or-later
import "./clearing.css";
import { ErrorBoundary, For, Show, createMemo, createResource, createSignal, onCleanup } from "solid-js";
import type { ClaimMarket, Markets, PolytopeCover } from "../../wallet-ext/src/node";
import { hex } from "../../wallet-ext/src/wire";
import type { Chain } from "../chain";
import { base58, count, decimal, said, short, sol } from "../format";
import { MarketClient, signingRequest, type MarketOrder, type MarginQuote, type Portfolio, type SettlementQuote } from "../lib/node";
import { Q62, dealerGrid, densityQ62, foundingSubsidy, quoteDealer, splineBasis, uint } from "../lib/q3_protocols";
import { followedHeads, gaugeAt, venueSnapshot } from "../lib/venue";
import { Choice, Copy, Facts, Field, Go, Panel, Rows, bad, doing, good } from "../ui";

type Desk = {
  chain: Chain; all: Markets;
  claim: string | undefined; refresh: () => void;
};
const fresh = () => hex(crypto.getRandomValues(new Uint8Array(32)));
function attempt<T>(read: () => T) {
  try { return read(); } catch (e) { return { error: said(e) }; }
}
const percent = (v: bigint) => decimal(v * 100000n / Q62, 3) + "%";
const amount = (n: bigint) => n < 0n ? "Receive " + sol(-n) : "Pay " + sol(n);

export function MarketInstruments(p: Desk) {
  const market = () => p.all.claims.find(m => m.of.address === p.claim);
  return <div class="columns">
    <ErrorBoundary fallback={<p class="notice">The node’s market data could not be read.</p>}>
      <Show when={market()} fallback={<Ladder desk={p} />}>{m => <Dealer desk={p} market={m()} />}</Show>
      <div class="stack">
        <LiveGauge desk={p} />
        <FeedPanel desk={p} />
        <Show when={p.claim}><Margin desk={p} /></Show>
      </div>
    </ErrorBoundary>
  </div>;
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
  const account = () => ({ publicKey: key().trim(), owner: owner().trim(), fee: 5000n,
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
      <Field name="Signer public key (32 bytes, hex)" value={key()} set={setKey} />
    </Show>
    <Show when={ladder()}><Field name="Owner account address (32 bytes, hex)" value={owner()} set={setOwner} /></Show>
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
  const [leg, select] = createSignal(0), [buy, setBuy] = createSignal(false);
  const [qty, setQty] = createSignal(""), [depth, setDepth] = createSignal("");
  const m = () => p.market, d = () => m().dealer;
  const grid = createMemo(() => dealerGrid(m().of));
  const seed = createMemo(() => attempt(() => {
    if (m().outcome || m().dealer !== null) throw new Error("Funding is unavailable.");
    const b = uint(depth(), Q62);
    return { kind: "seed_dealer" as const, b, subsidy: foundingSubsidy(b, grid().states.length),
      market: m().of.address, kappa: 12n, kappaPrime: 18n };
  }));
  const preview = createMemo(() => attempt(() => {
    if (m().outcome) throw new Error("This market has settled.");
    const n = uint(qty(), Q62 - 1n);
    if (!n || !d()) throw new Error("Enter a positive number of claims.");
    const legs = m().of.legs, lots = legs.map((_, i) => i === leg() ? n : 0n), zero = legs.map(() => 0n);
    const fill = buy() ? { receive: zero, deliver: lots } : { receive: lots, deliver: zero };
    const quote = quoteDealer(d()!, grid().states, fill);
    const order = { kind: "dealer_trade" as const, fill, market: m().of.address, net: BigInt(quote.netLamportsIntoDealer) };
    return { quote, order };
  }));
  return <Panel title="Scoring dealer" side={<small>Q62 · local quote</small>}>
    <Show when={d()} fallback={<Show when={m().dealer === null && !m().outcome} fallback={<p class="empty">{m().dealer === undefined ? "This node does not publish dealer state." : "This market has settled."}</p>}>
      <p>No dealer has been funded here. The founding subsidy covers all {grid().states.length} outcomes, including failure.</p>
      <Field name="Liquidity parameter b" value={depth()} set={setDepth} numeric unit="lamports" />
      <Show when={depth() && bad(seed())}>{e => <p role="alert">{e()}</p>}</Show>
      <Show when={good(seed())}>{s => <>
        <Facts of={[["Founding deposit", sol(s().subsidy)], ["Dispersion / span", "12 / 18 bps"]]} />
        <Sign desk={p.desk} order={s()} />
      </>}</Show>
    </Show>}>{dealer => <>
      <Facts of={[["Dealer", <Copy text={base58(dealer().address)} what="dealer address" />],
        ["Cash / subsidy", sol(dealer().cash) + " / " + sol(dealer().subsidy)],
        ["Trades / fees", dealer().trades + " / " + sol(dealer().feesCollected)],
        ["Dispersion / span", dealer().kappaBps + " / " + dealer().kappaPrimeBps + " bps"]]} />
      <label class="field">Claim<select value={leg()} onChange={e => select(Number(e.currentTarget.value))}>
        <For each={m().of.legs}>{(name, i) => <option value={i()}>{name}</option>}</For>
      </select></label>
      <Show when={grid().samples.length && dealer().nurbsDensity.length && dealer().pricesQ62.length === m().of.legs.length}>
        <Curve grid={grid()} leg={leg()} q={BigInt(m().of.q)} prices={dealer().pricesQ62} />
      </Show>
      <Facts of={[["In inventory", dealer().inventory[leg()]], ["Projected weight", dealer().pricesQ62[leg()] !== undefined
        ? percent(BigInt(dealer().pricesQ62[leg()]!)) : "Unavailable"]]} />
      <Show when={!m().outcome} fallback={<p class="empty">This market has settled.</p>}>
        <Choice name="Trade direction" of={[["sell", "Sell to dealer"], ["buy", "Buy from dealer"]]} value={buy() ? "buy" : "sell"} set={v => setBuy(v === "buy")} />
        <Field name="Claim units" value={qty()} set={setQty} numeric />
        <p class="fine">One public claim asset per trade. To sell, the public account must already hold that asset. Private claim notes cannot pay for this order.</p>
        <Show when={qty() && bad(preview())}>{e => <p role="status">{e()}</p>}</Show>
        <Show when={good(preview())}>{q => <>
          <Facts of={[["Dealer fee", sol(q().quote.fee)], ["Before network fee", amount(q().order.net)],
            ["Inventory after", q().quote.inventoryAfter[leg()]]]} />
          <Sign desk={p.desk} order={q().order} />
        </>}</Show>
      </Show>
    </>}</Show>
  </Panel>;
}

function Curve(p: { grid: ReturnType<typeof dealerGrid>; prices: string[]; leg: number; q: bigint }) {
  const [position, move] = createSignal(0);
  const rows = createMemo(() => {
    const prices = p.prices.map(BigInt);
    return p.grid.samples.map(s => ({ x: s.x, density: densityQ62(s.basis, prices), payout: s.payout[p.leg]! }));
  });
  const last = () => rows().length - 1, at = () => Math.min(last(), position()), point = () => rows()[at()]!;
  const x = (i: number) => 8 + 384 * i / last();
  const y = (n: bigint, scale: bigint) => 144 - Number(13600n * n / scale) / 100;
  const density = createMemo(() => {
    // Sample between ticks on an integer grid. Settlement remains a staircase.
    const { degree, knots } = p.grid.spline!, prices = p.prices.map(BigInt);
    const steps = last() * Math.ceil(192 / last()), scaled = knots.map(n => n * BigInt(steps));
    const left = knots[degree]!, span = knots[prices.length]! - left;
    return Array.from({ length: steps + 1 }, (_, i) => {
      const basis = splineBasis(scaled, degree, scaled[degree]! + span * BigInt(i));
      return (8 + 384 * i / steps) + "," + y(densityQ62(basis, prices), Q62);
    }).join(" ");
  });
  const payoff = createMemo(() => rows().map((r, i) => (i ? x(i) + "," + y(rows()[i - 1]!.payout, p.q) + " " : "") + x(i) + "," + y(r.payout, p.q)).join(" "));
  return <div>
    <svg viewBox="0 0 400 154" width="100%" role="img" aria-label="B-spline density and the selected claim’s stepped payout as a share of a set"
      onPointerMove={e => {
        const b = e.currentTarget.getBoundingClientRect();
        move(Math.max(0, Math.round(((e.clientX - b.left) * 400 / b.width - 8) / 384 * last())));
      }}>
      <path d="M8 8H392 M8 76H392 M8 144H392" stroke="var(--line)" />
      <polyline points={density()} fill="none" stroke="var(--blue)" stroke-width="2.5" />
      <polyline points={payoff()} fill="none" stroke="var(--good)" stroke-width="2" />
      <line x1={x(at())} x2={x(at())} y1={8} y2={144} stroke="currentColor" stroke-dasharray="3 3" />
      <circle cx={x(at())} cy={y(point().density, Q62)} r="4" fill="var(--blue)" />
    </svg>
    <input type="range" min="0" max={last()} value={at()} aria-label="Settlement value" aria-valuetext={String(point().x)}
      class="dealer-position" onInput={e => move(e.currentTarget.valueAsNumber)} />
    <p class="fine">At {count(point().x)} · <span class="dealer-density">Density {percent(point().density)}</span> ·{" "}
      <span class="dealer-payout">Payout {sol(point().payout)}</span>. Failure pays {sol(p.grid.failure[p.leg]!)}.</p>
  </div>;
}

export function Sweep(p: { desk: Desk }) {
  const [lots, setLots] = createSignal(""), [buy, setBuy] = createSignal(true);
  const [quote, setQuote] = createSignal<{ id: string; delta: bigint; net: bigint; after: number }>();
  const id = () => JSON.stringify([p.desk.chain.url(), p.desk.all.slot, p.desk.all.darkLadder?.address, buy(), lots()]);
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
  return <Panel title="Sweep lots">
    <Choice name="Sweep direction" of={[["buy", "Buy base"], ["sell", "Sell base"]]} value={buy() ? "buy" : "sell"}
      set={v => { setBuy(v === "buy"); ask.clear(); setQuote(undefined); }} />
    <Field name="Lots to sweep" value={lots()} set={v => { setLots(v); ask.clear(); setQuote(undefined); }} numeric />
    <Go of={ask} name="Quote sweep" disabled={!lots() || p.desk.chain.link().is !== "up"} />
    <Show when={quote()?.id === id() && quote()}>{q => <>
      <Facts of={[[buy() ? "Maximum cost" : "Minimum payout", sol(buy() ? q().net : -q().net)], ["Cursor after", q().after]]} />
      <Sign desk={p.desk} order={{ kind: "dark_ladder_sweep", delta: q().delta, net: q().net }} />
    </>}</Show>
  </Panel>;
}

export function Ladder(p: { desk: Desk }) {
  const [mode, setMode] = createSignal<"post" | "one" | "all">("post");
  const [price, setPrice] = createSignal(""), [lots, setLots] = createSignal("");
  const ladder = () => p.desk.all.darkLadder;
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
  return <Panel title="Reversible liquidity ladder" side={<small>Indicative depth</small>}>
    <Show when={ladder()} fallback={<p class="empty">This node reports no ladder. <a href="#/network/node">Choose another node</a></p>}>{d => <>
      <Facts of={[["Vault", <Copy text={base58(d().address)} what="ladder address" />],
        ["Cursor", d().cursor + " of " + d().totalLots], ["Base / quote", d().baseLots + " lots / " + sol(d().quoteLamports)],
        ["Lot size", d().lotSize + " units of asset " + d().asset], ["Boundary", sol(d().boundaryPrice)]]} />
      <Show when={d().bins.length} fallback={<p class="empty">No resting lots. Deposit the first bin below.</p>}>
        <div class="scroll ladder-depth"><table class="orders">
          <thead><tr><th>Per lot</th><th class="n">Filled</th><th class="n">Open</th><th>Depth</th></tr></thead>
          <tbody><Rows each={d().bins} by={b => b.price}>{b => <tr>
            <td><button type="button" aria-pressed={price() === b.price} onClick={() => setPrice(b.price)}>{sol(b.price)}</button></td>
            <td class="n">{b.filledLots}</td><td class="n">{b.openLots}</td>
            <td><svg viewBox="0 0 100 12" width="80" aria-hidden="true">
              <rect width={100 * Number(b.totalLots) / d().totalLots} height="12" fill="var(--good)" />
              <rect width={100 * Number(b.filledLots) / d().totalLots} height="12" fill="var(--blue)" />
            </svg></td></tr>}</Rows></tbody>
        </table></div>
      </Show>
      <Show when={d().lastClear}>{c => <p class="fine">Last clear at batch {c().seq} moved the cursor from {c().cursorBefore} to {c().cursorAfter}. Net into vault {sol(c().netQuoteIntoVault)}.</p>}</Show>
      <Show when={d().backed} fallback={<p role="alert">The node reports insufficient backing. Actions paused.</p>}>
        <Choice name="Liquidity action" of={[["post", "Deposit"], ["one", "Tap out one"], ["all", "Exit all"]]} value={mode()} set={setMode} />
        <Show when={mode() !== "all"}><Field name="Price per lot" unit="lamports" value={price()} set={setPrice} numeric /></Show>
        <Show when={mode() === "post"}><Field name="Lots" value={lots()} set={setLots} numeric /></Show>
        <p class="fine">Depth is public. Only the owner can withdraw a lot. Filled lots return quote and open lots return base.</p>
        <Show when={price() && bad(preview())}>{e => <p role="status">{e()}</p>}</Show>
        <Show when={good(preview())}>{s => <><p>{s().note}</p><Sign desk={p.desk} order={s().order} /></>}</Show>
      </Show>
    </>}</Show>
  </Panel>;
}

export function Cover(p: { desk: Desk; cover: PolytopeCover; expanded?: boolean }) {
  const v = () => p.cover;
  const [plan, setPlan] = createSignal<{ key: string; data: SettlementQuote }>();
  const key = () => JSON.stringify([p.desk.chain.url(), v().escrow, p.desk.all.slot]);
  const quote = doing(async () => {
    const id = key();
    setPlan(undefined);
    const data = await new MarketClient(p.desk.chain.node()).settlement(v().escrow);
    if (id !== key() || data.escrow !== v().escrow) throw new Error("The escrow or batch changed.");
    setPlan({ key: id, data });
  });
  return <details open={p.expanded}>
    <summary>{v().settled ? "Settled" : sol(v().lockedLamports ?? v().posted) + " locked"} across {v().markets.length} markets</summary>
    <Facts of={[["Escrow", <a href={"#/network/account/" + base58(v().escrow)}>{short(base58(v().escrow))}</a>],
      ["Owner", <Copy text={base58(v().owner)} what="cover owner" />], ["Originally posted", sol(v().posted)],
      ["Separate collateral", sol(v().separableCollateral)], ["Saved", sol(v().savings)],
      ["Certificate", <Copy text={v().certDigest} what="certificate digest" />],
      ["Four-band proof", v().bands4Proven ? v().bandsSets + " sets" : "None"]]} />
    <For each={v().markets}>{a => <p><a href={"#/markets/claims/" + base58(a)}>{p.desk.all.claims.find(c => c.of.address === a)?.name ?? short(base58(a))}</a></p>}</For>
    <Show when={v().settled}>
      <Facts of={[["Liability paid", sol(v().liabilityOwed!)], ["Refund", sol(v().excessCollateralRefund!)],
        ["Extra returned", sol(v().extraLamportsReturned!)]]} />
    </Show>
    <Show when={!v().settled && v().paidAlone}>{side =>
      <p class="fine">{side() === "claim" ? "The claim was paid. Only the refund remains." : "The refund was paid. Only the claim remains."}</p>
    }</Show>
    <Show when={!v().settled && v().needsOpening}><p class="fine">Settlement requires the original coefficients, prompt setting and salt.</p></Show>
    <Show when={v().settled === false && v().needsOpening === false}>
      <Go of={quote} name="Preview settlement" quiet disabled={v().markets.some(a => !p.desk.all.claims.find(m => m.of.address === a)?.outcome)} />
      <Show when={plan()?.key === key() && plan()?.data}>{q => <>
        <Facts of={[["Next slot", q().slot], ["Liability", sol(q().liabilityOwed)], ["Refund", sol(q().excessCollateralRefund)],
          ["Extra returned", sol(q().extraLamportsReturned)], ["Account credits", q().accounts.length], ["Notes", q().notes.length]]} />
        <p class="fine">To release funds, use the settlement client. Each account must sign its own credit for that slot.</p>
      </>}</Show>
    </Show>
  </details>;
}

function Margin(p: { desk: Desk }) {
  const [rows, setRows] = createSignal<Record<string, string>>({});
  const [payer, setPayer] = createSignal(""), [claimant, setClaimant] = createSignal("");
  const [prompt, setPrompt] = createSignal(true), [bands, setBands] = createSignal(false);
  const [answer, setAnswer] = createSignal<{ portfolio: Portfolio; quote: MarginQuote; key: string }>();
  const key = () => JSON.stringify([rows(), prompt(), bands(), payer(), claimant(), p.desk.chain.url()]);
  const selected = () => Object.entries(rows()).filter(([, row]) => row.trim());
  const current = () => {
    const v = answer();
    if (v?.key === key() && v.portfolio.markets.every(a => p.desk.all.claims.some(c => c.of.address === a && !c.outcome))) return v;
  };
  const quote = doing(async () => {
    setAnswer(undefined);
    const id = key(), entries = selected();
    if (entries.length < 2 || entries.length > 8) throw new Error("Select two to eight open markets.");
    const coef = entries.map(([a, row]) => {
      const c = p.desk.all.claims.find(m => m.of.address === a && !m.outcome);
      const fields = row.split(",").map(s => s.trim());
      if (!c || fields.length !== c.of.legs.length || fields.some(x => !/^-?\d{1,19}$/.test(x)))
        throw new Error("Supply one signed integer for each leg of each open market.");
      return fields.map(BigInt);
    });
    const refund = payer().trim(), to = claimant().trim() || refund;
    if (to && !refund) throw new Error("Enter the refund account’s public key first.");
    const portfolio: Portfolio = { markets: entries.map(([a]) => a), coef, prompt: prompt(), salt: fresh(),
      ...(refund && { destinations: { claimant: { account: to }, refund: { account: refund } } }) };
    const result = await new MarketClient(p.desk.chain.node()).margin(portfolio, bands());
    if (id === key()) setAnswer({ key: id, portfolio, quote: result });
  });
  return <Panel title="Portfolio margin">
    <Show when={p.desk.all.polytopeCovers} fallback={<p class="empty">This node does not publish collateral covers.</p>}>{covers => <>
      <Show when={!covers().length}><p class="empty">No locked portfolio covers reported.</p></Show>
      <Rows each={covers()} by={v => v.escrow}>{v => <Cover desk={p.desk} cover={v} />}</Rows>
      <details><summary>Quote a multi-market cover</summary>
        <p class="fine">Enter signed units in leg order, separated by commas. Leave other markets blank. The node sees the selected positions and checks which outcomes can happen together.</p>
        <div class="form">
          <Rows each={p.desk.all.claims.filter(m => !m.outcome)} by={m => m.of.address}>{m =>
            <Field name={m.name} help={m.of.legs.join(", ")} value={rows()[m.of.address] ?? ""}
              set={v => setRows(prev => ({ ...prev, [m.of.address]: v }))} />
          }</Rows>
          <label><input type="checkbox" checked={prompt()} onChange={e => setPrompt(e.currentTarget.checked)} /> Cover prompt payments</label>
          <label><input type="checkbox" checked={bands()} onChange={e => setBands(e.currentTarget.checked)} /> Request a four-band proof</label>
          <Field name="Funding and refund public key (hex)" value={payer()} set={setPayer} help="Optional for a quote. Required to lock funds." />
          <Field name="Claimant public key (hex)" value={claimant()} set={setClaimant} help="Leave blank to pay the same public account. Both accounts must exist." />
          <Go of={quote} name="Calculate required margin" disabled={selected().length < 2} quiet />
        </div>
        <Show when={current()}>{v => <>
          <Facts of={[["To lock", sol(v().quote.posted)], ["Separately", sol(v().quote.separableCollateral)], ["Saved", sol(v().quote.savings)]]} />
          <Show when={v().portfolio.destinations}>
            <p class="fine">This locks SOL until every market resolves. The settlement client needs a signed receipt from each credited account.</p>
            <Facts of={[["Position", <Copy text={v().quote.positionHex} what="position commitment" />]]} />
            <Sign desk={p.desk} order={{ kind: "polytope_cover", portfolio: v().portfolio, quote: v().quote }} />
          </Show>
        </>}</Show>
      </details>
    </>}</Show>
  </Panel>;
}

function LiveGauge(p: { desk: Desk }) {
  const [selected, select] = createSignal("");
  const [epoch, setEpoch] = createSignal("");
  const [shares, setShares] = createSignal("1");
  const venues = () => p.desk.all.autopoieticVenues ?? [];
  const address = () => selected() || venues()[0]?.address;
  const context = createMemo(() => {
    const at = address();
    return at && venues().some(v => v.address === at)
      ? { address: at, slot: p.desk.all.slot, url: p.desk.chain.url() } : undefined;
  });
  const [live, { refetch }] = createResource(context, async key => {
    try {
      const g = await new MarketClient(p.desk.chain.node()).gauge(key.address);
      if (BigInt(g.slot) < BigInt(key.slot)) throw new Error("The quote is behind the market snapshot.");
      return { key, result: g };
    } catch (e) { return { key, result: { error: said(e) } }; }
  });
  const result = () => live.latest?.key === context() ? live.latest?.result : undefined;
  const gauge = () => good(result());
  const cohort = () => epoch() || gauge()?.cohorts[0]?.epoch;
  const request = createMemo(() => {
    const g = gauge(), c = cohort();
    if (!g || !c) return;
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
      if (BigInt(g.slot) < BigInt(key.slot)) throw new Error("The quote is behind the market snapshot.");
      return { key, result: g };
    } catch (e) { return { key, result: { error: said(e) } }; }
  });
  const quote = () => exit()?.key === good(request()) ? exit()?.result : undefined;
  const fmt = (s: string) => count(BigInt(s));
  return <Panel title="Liquidity rewards" side={<button type="button" class="text" disabled={live.loading} onClick={() => void refetch()}>Refresh</button>}>
    <Show when={venues().length} fallback={<p class="empty">{p.desk.all.autopoieticVenues
      ? "No self-funding venues have opened here." : "This node does not publish venue gauges."}</p>}>
      <Show when={venues().length > 1 || !context()}>
        <label class="field">Venue<select value={address()} onChange={e => { select(e.currentTarget.value); setEpoch(""); setShares("1"); }}>
          <For each={venues()}>{v => <option value={v.address}>{short(base58(v.address))} · assets {v.base} / {v.quote}</option>}</For>
        </select></label>
      </Show>
      <Show when={live.loading}><p role="status">Updating the gauge…</p></Show>
      <Show when={bad(result())}>{e => <p role="alert">{e()}</p>}</Show>
      <Show when={gauge()}>{g => <>
        <Facts of={[["Venue", <Copy text={base58(g().venue.address)} what="venue address" />],
          ["Shares", fmt(g().venue.totalShares)], ["Locked $DREGG", fmt(g().venue.lockedDregg) + " units"],
          ["Reward asset", g().venue.reward], ["Locked in reward asset", fmt(g().venue.lockedReward)],
          ["Quote asset", g().venue.quote], ["Next slot", fmt(g().quoteSlot)],
          ["LP fees / rewards", fmt(g().feePot) + " / " + fmt(g().rewardPot)],
          ["Rewards per share × 2⁶⁴", <Copy text={g().reward_per_share_x64} what="reward accumulator" />],
          ["Reward budget left", fmt(g().room)], ["Liquidity per slot", fmt(g().liquidityPerSlot)],
          ["Prover per weight saved", fmt(g().proverPerWeight)], ["Batch keeper limit", fmt(g().keeperCap)]]} />
        <p class="fine">Fees, prover and keeper payments use quote units. Liquidity and feed rewards share one reward budget. Each quote assumes it goes first in the next slot.</p>
        <For each={g().feeds}>{f => <p>{f.source.kind} · {short(f.source.account)} · head {fmt(f.block)}
          {f.finalizedTip === null ? " · waiting for finality" : " · finalized " + fmt(f.finalizedTip)}
          {f.claimable === null ? " · no payable update" : " · " + fmt(f.claimable) + " units for proof of this tip"}
          {" · up to " + fmt(f.fullRefresh) + " for a full refresh"}</p>}</For>
        <Show when={g().cohorts.length}>
          <label class="field">LP cohort<select value={cohort()} onChange={e => setEpoch(e.currentTarget.value)}>
            <For each={g().cohorts}>{c => <option value={c.epoch}>Epoch {c.epoch} · {fmt(c.shares)} shares</option>}</For>
          </select></label>
          <Field name="Shares to redeem" numeric value={shares()} set={setShares}
            help="The node sees the share count and epoch. This quote does not check ownership." />
          <Show when={bad(request()) ?? bad(quote())}>{e => <p role="alert">{e()}</p>}</Show>
          <Show when={exit.loading}><p role="status">Quoting shares…</p></Show>
          <Show when={good(quote())}>{out => <Show when={out().position}>{x => <>
            <p>{x().unlocked ? "Redeemable" : "Locked until the next epoch"} · slot {fmt(out().quoteSlot)}</p>
            <Facts of={[["Base lots / quote units", fmt(x().baseLots) + " / " + fmt(x().quote)],
              ["Claimable fees", fmt(x().claimableFees)], ["Claimable rewards", fmt(x().claimableReward)]]} />
            <For each={x().claims}>{c => <p>Asset {c.asset} · {fmt(c.amount)} units</p>}</For>
          </>}</Show>}</Show>
        </Show>
      </>}</Show>
    </Show>
  </Panel>;
}

function FeedPanel(p: { desk: Desk }) {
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
      <Field name="Venue leg (hex or JSON with next_leg_hex or opening)" area value={raw()} set={setRaw}
        help="Reads the pre-trade snapshot locally. This does not verify a proof or establish a live balance." />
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
