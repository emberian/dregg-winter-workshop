// SPDX-License-Identifier: AGPL-3.0-or-later
import { ErrorBoundary, For, Match, Show, Switch } from "solid-js";
import type { Chain } from "../chain";
import { type EscrowQuote, type RootBook, rootClear, rootLots, rootOrder } from "../lib/clearing";
import { directory, KINDS, type Kind } from "../objects";
import { Copy, Facts, Panel } from "../ui";
import { Dispatch, Input } from "./dispatch";
import { Incomplete } from "./explorer/things";
import { Cover, Dealer, Ladder, Sweep } from "./market_instruments";

function Book(p: { chain: Chain; book: RootBook }) {
  const b = () => p.book;
  const scope = () => JSON.stringify([b().venue, b().cash, b().assets, b().channels, b().tiers]);
  return <>
    <p>BlindCombinatorial uses this indicative queue. The node sees your order and example amounts in the clear. No assets move.</p>
    <div class="columns">
      <Panel title="Queue an order">
        <Dispatch chain={p.chain} name="order" scope={scope()} prepare={async f => {
          const book = b(), lots = rootLots(book, f);
          const quote = await p.chain.node().marketQuote<EscrowQuote>({ venue: "root_book", lots });
          const request = rootOrder(book, f, lots, quote);
          return { request, facts: [["Owner", <Copy text={request.owner_hex} what="example owner" />],
            ["Cash required", quote.requiredCash], ["Goods required in asset order", quote.requiredGoods.join(", ")],
            ["Salts", "Fresh 24-byte example salts"]] };
        }}>
          <Input name="owner_hex" label="Example owner root" help="32 bytes in hex. Use a public example." />
          <Input name="lots" label="Lots by channel" area help={"Enter " + b().channels * b().tiers +
            " whole numbers, separated by spaces. List all " + b().tiers + " tiers of each channel in order. Use zero to skip a tier."} />
          <p class="fine">Review requests a cash and goods quote from the node.</p>
        </Dispatch>
      </Panel>
      <div class="stack">
        <Panel title="RootBook queue">
          <Facts of={[["Venue ID", <Copy text={b().venue} what="venue ID" />], ["Cash asset", <Copy text={b().cash} what="cash asset" />],
            ["Channels", b().channels], ["Tiers per channel", b().tiers], ["Queued orders", b().queuedOrders]]} />
          <details><summary>Asset order</summary>
            <ol><For each={b().assets}>{a => <li><Copy text={a} what="asset ID" /></li>}</For></ol>
          </details>
          <Show when={b().queuedOrders > 0} fallback={<p class="empty">No orders to clear.</p>}>
            <Dispatch chain={p.chain} name="clear" scope={scope() + "/" + b().queuedOrders} prepare={f => {
              const request = rootClear(f);
              return { request, facts: [["Scope", "All orders in the queue when the node runs the clear"], ["Currently queued", b().queuedOrders]] };
            }}>
              <div class="pair"><Input name="scale" label="Price scale" initial="100" />
                <Input name="search_budget" label="Search budget" initial="4096" help="1 to 4,096" /></div>
            </Dispatch>
          </Show>
        </Panel>
        <Show when={b().lastClear}>{c => <Panel title="Last indicative clear">
          <Facts of={[["Batch", <a href={"#/network/batch/" + c().seq}>{c().seq}</a>], ["Orders", c().orders],
            ["Prices in asset order", c().pricesNum.map(n => n + "/" + c().pricesDenom).join(", ")], ["Fills by tier", c().fills.join(", ")]]} />
        </Panel>}</Show>
        <a href="#/docs/http-api/clearing-venues">How clearing works</a>
      </div>
    </div>
  </>;
}

export function Clearing(p: { chain: Chain; kind: string; address?: string }) {
  const dir = directory(p.chain), all = () => dir.markets();
  const item = () => p.address ? dir.at(p.address) : undefined;
  const claim = () => { const t = item(); return t?.kind === "scoring-dealer" ? t.market : undefined; };
  const desk = { chain: p.chain, get all() { return all()!; }, get claim() { return claim(); }, refresh: dir.retry };
  const root = () => p.kind === "root-book" || p.kind === "blind-combinatorial";
  return <ErrorBoundary fallback={<p role="alert">The node’s clearing data could not be read.</p>}>
    <Show when={p.address} fallback={<>
      <nav class="crumbs"><a href="#/markets">Markets</a></nav>
      <h1>{root() ? "RootBook" : KINDS[p.kind as Kind].many}</h1>
      <Show when={dir.read()} fallback={<p role="status">Reading markets…</p>}>
        <Show when={!dir.silent().includes("the markets")} fallback={<Incomplete chain={p.chain} />}>
          <Show when={root() && all()?.rootBook?.indicative && all()?.rootBook} fallback={<p role="status">Inactive on this network.</p>}>
            {book => <Book chain={p.chain} book={book()} />}
          </Show>
        </Show>
      </Show>
    </>}>
      <Switch>
        <Match when={p.kind === "dark-ladder" && all()?.darkLadder}>
          <div class="columns"><Ladder desk={desk} /><Show when={all()?.darkLadder?.backed}><Sweep desk={desk} /></Show></div>
        </Match>
        <Match when={all()?.claims.find(m => m.of.address === claim())}>{m => <Dealer desk={desk} market={m()} />}</Match>
        <Match when={all()?.polytopeCovers?.find(v => v.escrow === p.address)}>{c =>
          <Panel title="Collateral and settlement"><Cover desk={desk} cover={c()} expanded /></Panel>}
        </Match>
      </Switch>
    </Show>
  </ErrorBoundary>;
}
