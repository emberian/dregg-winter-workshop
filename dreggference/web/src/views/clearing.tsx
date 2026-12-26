// SPDX-License-Identifier: AGPL-3.0-or-later
import { ErrorBoundary, For, createSignal, Match, Show, Switch } from "solid-js";
import { hex } from "../../wallet-ext/src/wire";
import { count } from "../format";
import type { Chain } from "../chain";
import type { Session } from "../session";
import { type EscrowQuote, type RootBook, channels, rootClear, rootLots, rootOrder } from "../lib/clearing";
import { settlementLabel } from "../lib/settlement";
import { directory, KINDS, type Kind } from "../objects";
import { Copy, Facts, Panel } from "../ui";
import { Dispatch, Input } from "./dispatch";
import { Incomplete } from "./explorer/things";
import { Cover, Dealer, Ladder, LiveGauge, Margin, Stepper, Sweep, validUnits } from "./market_instruments";

const fmtLots = (n: string) => count(BigInt(n));
function Book(p: { chain: Chain; book: RootBook; goods: string[] }) {
  const b = () => p.book;
  const scope = () => JSON.stringify([b().venue, b().cash, b().assets, b().channels, b().tiers]);
  const names = () => channels(b(), p.goods);
  const [lots, setLots] = createSignal<string[]>(Array(b().channels * b().tiers).fill("0"));
  const [channel, choose] = createSignal(0);
  const owner = hex(crypto.getRandomValues(new Uint8Array(32)));
  const packed = () => lots().join(" ");
  const total = (i: number) => lots().slice(i * b().tiers, (i + 1) * b().tiers).reduce((s, n) => s + Number(n), 0);
  const selected = () => names().map((name, i) => ({ name, i, n: total(i) })).filter(r => r.n);
  const invalid = () => lots().findIndex(n => !validUnits(n));
  const change = (i: number, n: string) => setLots(prev => prev.map((v, j) => j === i ? n : v));
  const reviewScope = () => scope() + "/" + packed();
  return <div class="bundle-desk">
    <p class="banner news" role="note"><strong>Practice queue.</strong> No assets move and nothing leaves your account. The node checks and clears orders of a random example owner, and sees their lots, cash and goods.</p>
    <div class="columns">
      <Panel title="Build a bundle" side={<small>{b().channels} channels</small>}>
        <Dispatch chain={p.chain} name="practice order" disabled={invalid() >= 0} scope={reviewScope()} prepare={async f => {
          const book = b(), order = rootLots(book, f);
          const quote = await p.chain.node().marketQuote<EscrowQuote>({ venue: "root_book", lots: order });
          const request = rootOrder(book, f, order, quote);
          return { request, facts: [["Example owner", <Copy text={request.owner_hex} what="example owner" />],
            ["Cash required", fmtLots(quote.requiredCash)],
            ...quote.requiredGoods.map((n, i) => [p.goods[i] ?? "Asset " + (i + 1), fmtLots(n)] as [string, string])] };
        }}>
          <input type="hidden" name="owner_hex" value={owner} />
          <input type="hidden" name="lots" value={packed()} />
          <label class="field">Channel
            <select value={channel()} onChange={e => choose(Number(e.currentTarget.value))}>
              <For each={names()}>{(name, i) => <option value={i()}>{name}</option>}</For>
            </select>
          </label>
          <div class="tier-grid">
            <For each={Array.from({ length: b().tiers }, (_, i) => i)}>{i => {
              const index = () => channel() * b().tiers + i;
              return <div><span>Tier {i + 1}</span>
                <Stepper label={"Tier " + (i + 1) + " lots"} value={lots()[index()]!} change={n => change(index(), n)} />
              </div>;
            }}</For>
          </div>
          <div class="desk-line"><strong>Bundle</strong><button type="button" class="text" disabled={!selected().length && invalid() < 0}
            onClick={() => setLots(lots().map(() => "0"))}>Clear lots</button></div>
          <Show when={invalid() < 0} fallback={<p role="alert">{names()[Math.floor(invalid() / b().tiers)]} needs whole lots from 0 to 2,147,483,647.</p>}>
          <Show when={selected().length} fallback={<p class="fine">Add lots to one or more channels. Review checks cash and goods with the node.</p>}>
            <For each={selected()}>{row => <div class="desk-line">
              <button type="button" class="text" onClick={() => choose(row.i)}>{row.name}</button>
              <span>{lots().slice(row.i * b().tiers, (row.i + 1) * b().tiers).map(n => count(Number(n))).join(" / ")} ({count(row.n)} {row.n === 1 ? "lot" : "lots"})</span>
            </div>}</For>
          </Show>
          </Show>
        </Dispatch>
      </Panel>
      <div class="stack">
        <Panel title="RootBook queue">
          <p class="fine">{settlementLabel(b().queueProofMode ?? b().proofMode)}</p>
          <Facts of={[["Venue ID", <Copy text={b().venue} what="venue ID" />], ["Cash asset", <Copy text={b().cash} what="cash asset" />],
            ["Channels", b().channels], ["Tiers per channel", b().tiers], ["Queued orders", b().queuedOrders]]} />
          <details><summary>Asset order</summary>
            <ol><For each={b().assets}>{a => <li><Copy text={a} what="asset ID" /></li>}</For></ol>
          </details>
          <Show when={b().queuedOrders > 0} fallback={<p class="empty">No orders to clear.</p>}>
            <Dispatch chain={p.chain} name="practice clear" scope={scope() + "/" + b().queuedOrders} prepare={f => {
              const request = rootClear(f);
              return { request, facts: [["Scope", "All orders in the queue when the node runs the clear"], ["Currently queued", b().queuedOrders]] };
            }}>
              <div class="pair"><Input name="scale" label="Price scale" initial="100" />
                <Input name="search_budget" label="Search budget" initial="4096" help="1 to 4,096" /></div>
            </Dispatch>
          </Show>
        </Panel>
        <Show when={b().lastClear}>{c => <Panel title="Last clear">
          <p class="fine">{settlementLabel(c().proofMode)}</p>
          <Facts of={[["Batch", <a href={"#/network/batch/" + c().seq}>{c().seq}</a>], ["Orders", c().orders],
            ["Prices in asset order", c().pricesNum.map(n => n + "/" + c().pricesDenom).join(", ")], ["Fills by tier", c().fills.join(", ")]]} />
        </Panel>}</Show>
        <a href="#/docs/http-api/clearing-venues">How clearing works</a>
      </div>
    </div>
  </div>;
}

export function Clearing(p: { chain: Chain; session: Session; kind: string; address?: string }) {
  const dir = directory(p.chain), all = () => dir.markets();
  const item = () => p.address ? dir.at(p.address) : undefined;
  const claim = () => { const t = item(); return t?.kind === "scoring-dealer" ? t.market : undefined; };
  const desk = { chain: p.chain, session: p.session, get all() { return all()!; }, get claim() { return claim(); }, refresh: dir.retry };
  const root = () => p.kind === "root-book" || p.kind === "blind-combinatorial";
  return <ErrorBoundary fallback={<p role="alert">The node’s clearing data could not be read.</p>}>
    <Show when={p.address} fallback={<>
      <nav class="crumbs"><a href="#/markets">Markets</a></nav>
      <h1>{root() ? "RootBook" : KINDS[p.kind as Kind].many}</h1>
      <Show when={dir.read()} fallback={<p role="status">Reading markets…</p>}>
        <Show when={!dir.silent().includes("the markets")} fallback={<Incomplete chain={p.chain} />}>
          <Show when={root() && (all()?.rootBook?.queueIndicative ?? all()?.rootBook?.indicative) && all()?.rootBook} fallback={<p role="status">Inactive on this network.</p>}>
            {book => <>
              <Show when={JSON.stringify([book().venue, book().assets, book().channels, book().tiers])} keyed>
                {_identity => <Book chain={p.chain} book={book()} goods={all()!.hall.market.goods.map(g => g.name)} />}
              </Show>
            </>}
          </Show>
          <Show when={all() && (root() || p.kind === "polytope-margin")}><Margin desk={desk} /></Show>
          <Show when={all() && p.kind === "dark-ladder"}><LiveGauge desk={desk} /></Show>
        </Show>
      </Show>
    </>}>
      <Switch>
        <Match when={p.kind === "dark-ladder" && all()?.darkLadder}>
          <div class="columns"><Ladder desk={desk} /><Show when={all()?.darkLadder?.backed}><Sweep desk={desk} /></Show></div>
          <LiveGauge desk={desk} />
        </Match>
        <Match when={all()?.claims.find(m => m.of.address === claim())}>{m => <Dealer desk={desk} market={m()} />}</Match>
        <Match when={all()?.polytopeCovers?.find(v => v.escrow === p.address)}>{c =>
          <><Panel title="Collateral and settlement"><Cover desk={desk} cover={c()} expanded /></Panel><Margin desk={desk} hideCovers /></>}
        </Match>
      </Switch>
    </Show>
  </ErrorBoundary>;
}
